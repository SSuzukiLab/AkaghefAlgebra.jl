"""
    cyclic_group_algebra_provider(n; basis_name=Symbol("C\$(n)_group_basis"))

Return exact integer structure tensors for the group algebra of the cyclic group
`C_n` in the ordered group-element basis `e_0, ..., e_{n-1}`.

The arrays obey the package-wide hard convention `inputs_then_outputs`:

- `M[i,j,k] = M^k_{ij}`;
- `Delta[k,i,j] = Delta^{ij}_k`;
- `S[i,j] = S^j_i`;
- `Eta[j] = eta^j`;
- `Epsilon[i] = epsilon_i`.

This provider is a validation fixture and an adapter example. Existing Hopf
algebra implementations should implement `AbstractHopfAlgProvider` directly or
normalize their arrays once at the provider boundary.
"""
function cyclic_group_algebra_provider(n::Integer;
                                       basis_name::Symbol=Symbol("C$(n)_group_basis"))
    n > 0 || throw(ArgumentError("cyclic group order must be positive"))
    d = Int(n)

    multiplication = zeros(Int, d, d, d)
    coproduct = zeros(Int, d, d, d)
    antipode = zeros(Int, d, d)
    unit = zeros(Int, d)
    counit = ones(Int, d)

    for i in 1:d, j in 1:d
        k = mod((i - 1) + (j - 1), d) + 1
        multiplication[i, j, k] = 1
    end
    for k in 1:d
        coproduct[k, k, k] = 1
        inverse_index = mod(-(k - 1), d) + 1
        antipode[k, inverse_index] = 1
    end
    unit[1] = 1

    tensors = OrderedDict{Symbol,StructureTensor}(
        :M => StructureTensor(:M, basis_name, multiplication, 2, 1),
        :Delta => StructureTensor(:Delta, basis_name, coproduct, 1, 2),
        :S => StructureTensor(:S, basis_name, antipode, 1, 1),
        :Eta => StructureTensor(:Eta, basis_name, unit, 0, 1),
        :Epsilon => StructureTensor(:Epsilon, basis_name, counit, 1, 0),
    )
    return TableHopfProvider(
        basis_name, d; tensors=tensors,
        metadata=Dict(
            "algebra" => "group algebra of cyclic group C_$(d)",
            "basis" => "ordered group elements e_0,...,e_$(d-1)",
            "purpose" => "exact Hopf-axiom regression fixture",
        ),
    )
end

"""
    sweedler_h4_provider(; basis_name=:sweedler_h4_basis)

The exact four-dimensional Sweedler Hopf algebra over `Rational{Int}` in the
ordered basis `(1,g,x,gx)`, with `g^2=1`, `x^2=0`, `xg=-gx` and
`Delta(x)=1⊗x+x⊗g`.  It is both noncommutative and non-involutive:
`S^2(x)=-x`.  This makes it a registration diagnostic rather than theorem
evidence.
"""
function sweedler_h4_provider(; basis_name::Symbol=:sweedler_h4_basis)
    T = Rational{Int}
    d = 4
    multiplication = zeros(T, d, d, d)
    coproduct = zeros(T, d, d, d)
    antipode = zeros(T, d, d)
    unit = zeros(T, d)
    counit = zeros(T, d)

    # Basis indices: 1, g, x, y=gx.
    products = Dict(
        (1, 1) => (1, 1), (1, 2) => (2, 1), (1, 3) => (3, 1), (1, 4) => (4, 1),
        (2, 1) => (2, 1), (2, 2) => (1, 1), (2, 3) => (4, 1), (2, 4) => (3, 1),
        (3, 1) => (3, 1), (3, 2) => (4, -1),
        (4, 1) => (4, 1), (4, 2) => (3, -1),
    )
    for ((i, j), (k, coefficient)) in products
        multiplication[i, j, k] = coefficient
    end

    coproduct[1, 1, 1] = 1                 # Delta(1)
    coproduct[2, 2, 2] = 1                 # Delta(g)
    coproduct[3, 1, 3] = 1                 # Delta(x)=1⊗x+x⊗g
    coproduct[3, 3, 2] = 1
    coproduct[4, 2, 4] = 1                 # Delta(gx)=g⊗gx+gx⊗1
    coproduct[4, 4, 1] = 1

    antipode[1, 1] = 1
    antipode[2, 2] = 1
    antipode[3, 4] = 1                     # S(x)=gx
    antipode[4, 3] = -1                    # S(gx)=-x
    unit[1] = 1
    counit[1] = 1
    counit[2] = 1

    tensors = OrderedDict{Symbol,StructureTensor}(
        :M => StructureTensor(:M, basis_name, multiplication, 2, 1),
        :Delta => StructureTensor(:Delta, basis_name, coproduct, 1, 2),
        :S => StructureTensor(:S, basis_name, antipode, 1, 1),
        :Eta => StructureTensor(:Eta, basis_name, unit, 0, 1),
        :Epsilon => StructureTensor(:Epsilon, basis_name, counit, 1, 0),
    )
    return TableHopfProvider(basis_name, d; tensors=tensors,
        metadata=Dict(
            "algebra" => "Sweedler four-dimensional Hopf algebra H4",
            "basis" => "(1,g,x,gx)",
            "noncommutative" => true,
            "noninvolutive_antipode" => true,
            "purpose" => "exact proof-rule registration diagnostic",
        ))
end
