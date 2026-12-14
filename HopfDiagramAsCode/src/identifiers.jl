@enum EndSide::UInt8 FromEnd=0 ToEnd=1
@enum OwnerKind::UInt8 VertexOwner=0 BoundaryOwner=1

struct OwnerRef
    kind::OwnerKind
    id::Symbol
end

vertex_owner(id::Symbol) = OwnerRef(VertexOwner, id)
boundary_owner(id::Symbol=:outer) = OwnerRef(BoundaryOwner, id)

struct EdgeEndRef
    edge::Symbol
    side::EndSide
end

from_end(edge::Symbol) = EdgeEndRef(edge, FromEnd)
to_end(edge::Symbol) = EdgeEndRef(edge, ToEnd)

Base.:(==)(a::OwnerRef, b::OwnerRef) = a.kind === b.kind && a.id === b.id
Base.isequal(a::OwnerRef, b::OwnerRef) = a == b
Base.hash(owner::OwnerRef, h::UInt) = hash((owner.kind, owner.id), h)

Base.:(==)(a::EdgeEndRef, b::EdgeEndRef) = a.edge === b.edge && a.side === b.side
Base.isequal(a::EdgeEndRef, b::EdgeEndRef) = a == b
Base.hash(ref::EdgeEndRef, h::UInt) = hash((ref.edge, ref.side), h)

function edge_end_string(ref::EdgeEndRef)
    suffix = ref.side === FromEnd ? "from" : "to"
    return string(ref.edge, ".", suffix)
end

function parse_edge_end(value::AbstractString)
    pieces = split(String(value), '.'; limit=2)
    length(pieces) == 2 ||
        throw(ArgumentError("edge-end id must have the form <edge>.from or <edge>.to"))
    edge_id = Symbol(pieces[1])
    side = pieces[2] == "from" ? FromEnd :
           pieces[2] == "to" ? ToEnd :
           throw(ArgumentError("unknown edge-end side $(pieces[2])"))
    return EdgeEndRef(edge_id, side)
end

Base.string(ref::EdgeEndRef) = edge_end_string(ref)
Base.show(io::IO, ref::EdgeEndRef) = print(io, edge_end_string(ref))

function owner_string(owner::OwnerRef)
    prefix = owner.kind === VertexOwner ? "vertex" : "boundary"
    return string(prefix, ":", owner.id)
end

Base.show(io::IO, owner::OwnerRef) = print(io, owner_string(owner))
