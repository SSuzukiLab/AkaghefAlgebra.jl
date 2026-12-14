abstract type AbstractHopfAlgProvider end

struct StructureTensor{A<:AbstractArray}
    operator::Symbol
    basis_id::Symbol
    data::A
    nin::Int
    nout::Int
    convention::Symbol
    metadata::Dict{String,Any}
end

function StructureTensor(operator::Symbol, basis_id::Symbol, data::AbstractArray,
                         nin::Integer, nout::Integer;
                         convention::Symbol=:inputs_then_outputs,
                         metadata=Dict{String,Any}())
    convention === :inputs_then_outputs ||
        throw(ArgumentError("v0.1 supports only :inputs_then_outputs"))
    ndims(data) == nin + nout || throw(ArgumentError(
        "structure tensor rank $(ndims(data)) does not match $(nin)+$(nout)"))
    return StructureTensor(
        operator,
        basis_id,
        data,
        Int(nin),
        Int(nout),
        convention,
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

struct TableHopfProvider <: AbstractHopfAlgProvider
    basis_name::Symbol
    dimension::Int
    tensors::OrderedDict{Symbol,StructureTensor}
    metadata::Dict{String,Any}
end

function TableHopfProvider(basis_name::Symbol, dimension::Integer;
                           tensors=OrderedDict{Symbol,StructureTensor}(),
                           metadata=Dict{String,Any}())
    dimension > 0 || throw(ArgumentError("basis dimension must be positive"))
    table = OrderedDict{Symbol,StructureTensor}()
    for (name, tensor) in pairs(tensors)
        Symbol(name) == tensor.operator || throw(ArgumentError(
            "tensor table key $(name) differs from tensor operator $(tensor.operator)"))
        tensor.basis_id == basis_name || throw(ArgumentError(
            "structure tensor basis $(tensor.basis_id) differs from provider basis $(basis_name)"))
        table[Symbol(name)] = tensor
    end
    return TableHopfProvider(
        basis_name,
        Int(dimension),
        table,
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

basis_id(provider::TableHopfProvider) = provider.basis_name
basis_dimension(provider::TableHopfProvider) = provider.dimension
has_structure_tensor(provider::TableHopfProvider, op::Symbol) = haskey(provider.tensors, op)

function structure_tensor(provider::TableHopfProvider, op::Symbol)
    has_structure_tensor(provider, op) || throw(KeyError(op))
    return provider.tensors[op]
end

"""
    component(tensor, input_indices, output_indices)

Read a basis-dependent structure coefficient using the hard contract
`inputs_then_outputs`.

Examples:

- `M[i,j,k]` is the coefficient `M^k_{ij}`;
- `Delta[k,i,j]` is `Delta^{ij}_k`;
- `S[i,j]` is `S^j_i`.

The tensor IR never stores these numbers. They are provided only after a basis
has been selected.
"""
function component(tensor::StructureTensor,
                   input_indices::AbstractVector{<:Integer},
                   output_indices::AbstractVector{<:Integer})
    length(input_indices) == tensor.nin || throw(ArgumentError("wrong number of input indices"))
    length(output_indices) == tensor.nout || throw(ArgumentError("wrong number of output indices"))
    axes = Tuple(vcat(Int.(input_indices), Int.(output_indices)))
    return tensor.data[axes...]
end

function validate_provider(provider::AbstractHopfAlgProvider,
                           registry::OperatorRegistry=standard_hopf_registry())
    diagnostics = Diagnostic[]
    d = basis_dimension(provider)
    d > 0 || push!(diagnostics, Diagnostic(
        :invalid_basis_dimension, :error, "basis dimension must be positive"))

    for (name, spec) in registry.specs
        has_structure_tensor(provider, name) || continue
        tensor = structure_tensor(provider, name)
        tensor.operator == name || push!(diagnostics, Diagnostic(
            :provider_operator_mismatch, :error,
            "structure tensor operator does not match registry key",
            location=String(name),
        ))
        tensor.basis_id == basis_id(provider) || push!(diagnostics, Diagnostic(
            :provider_basis_mismatch, :error,
            "structure tensor basis differs from provider basis",
            location=String(name),
        ))
        tensor.nin == spec.nin && tensor.nout == spec.nout || push!(diagnostics, Diagnostic(
            :provider_arity_mismatch, :error,
            "structure tensor arity differs from operator registry",
            location=String(name),
        ))
        all(size(tensor.data, axis) == d for axis in 1:ndims(tensor.data)) ||
            push!(diagnostics, Diagnostic(
                :provider_dimension_mismatch, :error,
                "every structure-tensor axis must have the provider basis dimension",
                location=String(name),
                context=Dict("shape" => collect(size(tensor.data)), "dimension" => d),
            ))
    end
    return diagnostics
end


"""
    change_basis(provider, change_of_basis, new_basis_id; metadata=Dict())

Return a new table provider whose structure tensors are expressed in a new
ordered basis. Columns of `change_of_basis` are the new basis vectors written
in the old basis:

```text
f_a = sum_i e_i * change_of_basis[i,a].
```

For an operator `T : V^⊗nin -> V^⊗nout`, old input indices are transformed by
`change_of_basis`, while old output indices are transformed by its inverse.
The stored axis convention remains `inputs_then_outputs`.

This operation changes basis-dependent Alg data only. It never mutates or
re-hashes a `TensorDiagram`.
"""
function change_basis(provider::TableHopfProvider,
                      change_of_basis::AbstractMatrix,
                      new_basis_id::Symbol;
                      metadata=Dict{String,Any}())
    d = basis_dimension(provider)
    size(change_of_basis) == (d, d) || throw(ArgumentError(
        "change-of-basis matrix must have shape ($(d), $(d))"))

    matrix = Matrix(change_of_basis)
    inverse_matrix = try
        inv(matrix)
    catch err
        throw(ArgumentError(
            "change-of-basis matrix must be invertible: $(sprint(showerror, err))"))
    end

    transformed = OrderedDict{Symbol,StructureTensor}()
    for (name, tensor) in provider.tensors
        rank = tensor.nin + tensor.nout
        dimensions = ntuple(_ -> d, rank)
        T = promote_type(eltype(tensor.data), eltype(matrix), eltype(inverse_matrix))
        data = zeros(T, dimensions)
        ranges = ntuple(_ -> 1:d, rank)

        for new_indices in Iterators.product(ranges...)
            value = zero(T)
            for old_indices in Iterators.product(ranges...)
                coefficient = convert(T, tensor.data[old_indices...])
                for axis in 1:tensor.nin
                    coefficient *= matrix[old_indices[axis], new_indices[axis]]
                end
                for output_number in 1:tensor.nout
                    axis = tensor.nin + output_number
                    coefficient *= inverse_matrix[new_indices[axis], old_indices[axis]]
                end
                value += coefficient
            end
            data[new_indices...] = value
        end

        transformed[name] = StructureTensor(
            name,
            new_basis_id,
            data,
            tensor.nin,
            tensor.nout;
            convention=tensor.convention,
            metadata=merge(
                copy(tensor.metadata),
                Dict{String,Any}(
                    "basis_changed_from" => String(basis_id(provider)),
                    "basis_change_orientation" => "columns_new_basis_in_old_basis",
                ),
            ),
        )
    end

    provider_metadata = merge(
        copy(provider.metadata),
        Dict{String,Any}(
            "basis_changed_from" => String(basis_id(provider)),
            "basis_change_orientation" => "columns_new_basis_in_old_basis",
        ),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
    return TableHopfProvider(
        new_basis_id,
        d;
        tensors=transformed,
        metadata=provider_metadata,
    )
end
