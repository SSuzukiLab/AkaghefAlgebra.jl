struct DirectedEdge
    id::Symbol
    from::OwnerRef
    to::OwnerRef
    object::Symbol
    metadata::Dict{String,Any}
end

function DirectedEdge(id::Symbol, from::OwnerRef, to::OwnerRef;
                      object::Symbol=:U,
                      metadata=Dict{String,Any}())
    return DirectedEdge(
        id,
        from,
        to,
        object,
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

mutable struct TensorVertex
    id::Symbol
    operator::Symbol
    cyclic_incidence::Vector{EdgeEndRef}
    metadata::Dict{String,Any}
end

function TensorVertex(id::Symbol, operator::Symbol;
                      cyclic_incidence::Vector{EdgeEndRef}=EdgeEndRef[],
                      metadata=Dict{String,Any}())
    return TensorVertex(
        id,
        operator,
        copy(cyclic_incidence),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

mutable struct OuterBoundary
    id::Symbol
    cyclic_incidence::Vector{EdgeEndRef}
    metadata::Dict{String,Any}
end

function OuterBoundary(id::Symbol=:outer;
                       cyclic_incidence::Vector{EdgeEndRef}=EdgeEndRef[],
                       metadata=Dict{String,Any}())
    return OuterBoundary(
        id,
        copy(cyclic_incidence),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

mutable struct TensorDiagram
    id::Symbol
    registry::OperatorRegistry
    vertices::OrderedDict{Symbol,TensorVertex}
    boundaries::OrderedDict{Symbol,OuterBoundary}
    edges::OrderedDict{Symbol,DirectedEdge}
    metadata::Dict{String,Any}
end

function new_diagram(id::Symbol;
                     registry::OperatorRegistry=standard_hopf_registry(),
                     outer_boundary::Bool=true,
                     metadata=Dict{String,Any}())
    boundaries = OrderedDict{Symbol,OuterBoundary}()
    outer_boundary && (boundaries[:outer] = OuterBoundary(:outer))
    return TensorDiagram(
        id,
        deepcopy(registry),
        OrderedDict{Symbol,TensorVertex}(),
        boundaries,
        OrderedDict{Symbol,DirectedEdge}(),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

clone_diagram(diagram::TensorDiagram) = deepcopy(diagram)

function add_vertex!(diagram::TensorDiagram, id::Symbol, operator::Symbol;
                     metadata=Dict{String,Any}())
    haskey(diagram.vertices, id) &&
        throw(ArgumentError("vertex $(id) already exists"))
    haskey(diagram.boundaries, id) &&
        throw(ArgumentError("owner id $(id) is already used by a boundary"))
    has_operator(diagram.registry, operator) || throw(KeyError(operator))
    diagram.vertices[id] = TensorVertex(id, operator; metadata=metadata)
    return id
end

function add_boundary!(diagram::TensorDiagram, id::Symbol;
                       metadata=Dict{String,Any}())
    haskey(diagram.boundaries, id) &&
        throw(ArgumentError("boundary $(id) already exists"))
    haskey(diagram.vertices, id) &&
        throw(ArgumentError("owner id $(id) is already used by a vertex"))
    diagram.boundaries[id] = OuterBoundary(id; metadata=metadata)
    return id
end

function _owner_exists(diagram::TensorDiagram, owner::OwnerRef)
    return owner.kind === VertexOwner ? haskey(diagram.vertices, owner.id) :
           haskey(diagram.boundaries, owner.id)
end

function add_edge!(diagram::TensorDiagram, id::Symbol,
                   from::OwnerRef, to::OwnerRef;
                   object::Symbol=:U,
                   metadata=Dict{String,Any}())
    haskey(diagram.edges, id) && throw(ArgumentError("edge $(id) already exists"))
    _owner_exists(diagram, from) || throw(ArgumentError("unknown source owner $(from)"))
    _owner_exists(diagram, to) || throw(ArgumentError("unknown target owner $(to)"))
    diagram.edges[id] = DirectedEdge(id, from, to;
        object=object, metadata=metadata)
    return id
end

function set_cyclic_incidence!(diagram::TensorDiagram, vertex_id::Symbol,
                               incidence::Vector{EdgeEndRef})
    haskey(diagram.vertices, vertex_id) || throw(KeyError(vertex_id))
    diagram.vertices[vertex_id].cyclic_incidence = copy(incidence)
    return diagram
end

function set_boundary_cycle!(diagram::TensorDiagram, boundary_id::Symbol,
                             incidence::Vector{EdgeEndRef})
    haskey(diagram.boundaries, boundary_id) || throw(KeyError(boundary_id))
    diagram.boundaries[boundary_id].cyclic_incidence = copy(incidence)
    return diagram
end

vertex(diagram::TensorDiagram, id::Symbol) = diagram.vertices[id]
boundary(diagram::TensorDiagram, id::Symbol=:outer) = diagram.boundaries[id]
edge(diagram::TensorDiagram, id::Symbol) = diagram.edges[id]

function owner_of(diagram::TensorDiagram, ref::EdgeEndRef)
    e = edge(diagram, ref.edge)
    return ref.side === FromEnd ? e.from : e.to
end

function incident_ends(diagram::TensorDiagram, owner::OwnerRef)
    ends = EdgeEndRef[]
    for e in values(diagram.edges)
        e.from == owner && push!(ends, from_end(e.id))
        e.to == owner && push!(ends, to_end(e.id))
    end
    return ends
end

function _canonical_metadata(metadata::AbstractDict)
    result = OrderedDict{String,Any}()
    entries = sort!(collect(pairs(metadata)); by=pair -> string(first(pair)))
    for (raw_key, value) in entries
        key = string(raw_key)
        result[key] = value isa AbstractDict ? _canonical_metadata(value) :
                      value isa AbstractVector ? [_canonical_value(x) for x in value] :
                      _canonical_value(value)
    end
    return result
end

_canonical_value(x::Symbol) = String(x)
_canonical_value(x::OwnerRef) = owner_string(x)
_canonical_value(x::EdgeEndRef) = edge_end_string(x)
_canonical_value(x::AbstractDict) = _canonical_metadata(x)
_canonical_value(x::AbstractVector) = [_canonical_value(v) for v in x]
_canonical_value(x) = x

function semantic_dict(diagram::TensorDiagram)
    operators = Any[]
    for spec in values(diagram.registry.specs)
        push!(operators, OrderedDict(
            "name" => String(spec.name),
            "nin" => spec.nin,
            "nout" => spec.nout,
            "input_objects" => String.(spec.input_objects),
            "output_objects" => String.(spec.output_objects),
            "component_symbol" => spec.component_symbol,
            "leg_order_policy" => String(spec.leg_order_policy),
        ))
    end

    vertices = Any[]
    for v in values(diagram.vertices)
        push!(vertices, OrderedDict(
            "id" => String(v.id),
            "operator" => String(v.operator),
            "cyclic_incidence" => edge_end_string.(v.cyclic_incidence),
            "metadata" => _canonical_metadata(v.metadata),
        ))
    end

    boundaries = Any[]
    for b in values(diagram.boundaries)
        push!(boundaries, OrderedDict(
            "id" => String(b.id),
            "cyclic_incidence" => edge_end_string.(b.cyclic_incidence),
            "metadata" => _canonical_metadata(b.metadata),
        ))
    end

    edges = Any[]
    for e in values(diagram.edges)
        push!(edges, OrderedDict(
            "id" => String(e.id),
            "from" => owner_string(e.from),
            "to" => owner_string(e.to),
            "object" => String(e.object),
            "metadata" => _canonical_metadata(e.metadata),
        ))
    end

    return OrderedDict(
        "schema" => "hopf-diagram-as-code/tensor-ir/1",
        "id" => String(diagram.id),
        "cycle_orientation" => String(CYCLE_ORIENTATION),
        "operators" => operators,
        "vertices" => vertices,
        "boundaries" => boundaries,
        "edges" => edges,
        "metadata" => _canonical_metadata(diagram.metadata),
    )
end

semantic_hash(diagram::TensorDiagram) = bytes2hex(sha256(JSON3.write(semantic_dict(diagram))))
