struct Point2
    x::Float64
    y::Float64
end

Point2(x::Real, y::Real) = Point2(Float64(x), Float64(y))

Base.:(==)(a::Point2, b::Point2) = a.x == b.x && a.y == b.y
Base.isequal(a::Point2, b::Point2) = isequal(a.x, b.x) && isequal(a.y, b.y)
Base.hash(p::Point2, h::UInt) = hash((p.x, p.y), h)

struct Box2
    xmin::Float64
    ymin::Float64
    xmax::Float64
    ymax::Float64
end

struct LayoutConfig
    rank_gap::Float64
    lane_gap::Float64
    boundary_gap::Float64
    node_width::Float64
    node_height::Float64
    long_edge_bend::Float64
    boundary_mode::Symbol
end

function LayoutConfig(; rank_gap::Real=2.4,
                      lane_gap::Real=1.35,
                      boundary_gap::Real=1.3,
                      node_width::Real=0.52,
                      node_height::Real=0.50,
                      long_edge_bend::Real=0.85,
                      boundary_mode::Symbol=:flow)
    boundary_mode in (:flow, :cyclic_circle) || throw(ArgumentError(
        "boundary_mode must be :flow or :cyclic_circle"))
    return LayoutConfig(
        Float64(rank_gap), Float64(lane_gap), Float64(boundary_gap),
        Float64(node_width), Float64(node_height),
        Float64(long_edge_bend), boundary_mode,
    )
end

struct DiagramGeometry
    tensor_ir_hash::String
    vertex_centers::OrderedDict{Symbol,Point2}
    boundary_points::OrderedDict{EdgeEndRef,Point2}
    edge_end_points::OrderedDict{EdgeEndRef,Point2}
    ranks::OrderedDict{Symbol,Int}
    bounds::Box2
    config::LayoutConfig
    diagnostics::Vector{Diagnostic}
end

function _vertex_graph(diagram::TensorDiagram)
    predecessors = Dict(v.id => Symbol[] for v in values(diagram.vertices))
    successors = Dict(v.id => Symbol[] for v in values(diagram.vertices))
    for e in values(diagram.edges)
        if e.from.kind === VertexOwner && e.to.kind === VertexOwner
            push!(successors[e.from.id], e.to.id)
            push!(predecessors[e.to.id], e.from.id)
        end
    end
    for values_ in (values(predecessors), values(successors))
        for list in values_
            sort!(unique!(list); by=String)
        end
    end
    return predecessors, successors
end

function _topological_ranks(diagram::TensorDiagram)
    predecessors, successors = _vertex_graph(diagram)
    indegree = Dict(v => length(predecessors[v]) for v in keys(predecessors))
    queue = sort!([v for v in keys(indegree) if indegree[v] == 0]; by=String)
    order = Symbol[]
    ranks = Dict(v => 0 for v in keys(indegree))

    while !isempty(queue)
        v = popfirst!(queue)
        push!(order, v)
        for w in successors[v]
            ranks[w] = max(ranks[w], ranks[v] + 1)
            indegree[w] -= 1
            if indegree[w] == 0
                push!(queue, w)
                sort!(queue; by=String)
            end
        end
    end

    if length(order) != length(diagram.vertices)
        throw(ArgumentError(
            "v0.1 deterministic axiom renderer supports directed-acyclic internal graphs only; trace/cycle layout is deferred"))
    end
    return order, ranks, predecessors, successors
end

function _flow_boundary_points(diagram::TensorDiagram, boundary_id::Symbol,
                               x_left::Float64, x_right::Float64,
                               gap::Float64)
    order = boundary_leg_order(diagram, boundary_id)
    points = OrderedDict{EdgeEndRef,Point2}()

    nin = length(order.inputs)
    for (i, ref) in enumerate(order.inputs)
        # First input lies on the true-left side. Remaining inputs follow downward.
        y = -Float64(i - 1) * gap
        points[ref] = Point2(x_left, y)
    end

    nout = length(order.outputs)
    for (i, ref) in enumerate(order.outputs)
        # Codomain order is top-to-bottom on the right side.
        y = -Float64(i - 1) * gap
        points[ref] = Point2(x_right, y)
    end

    # Diagrams with only inputs or only outputs still receive deterministic points.
    if nin == 0 && nout > 0
        for (i, ref) in enumerate(order.outputs)
            points[ref] = Point2(x_right, -Float64(i - 1) * gap)
        end
    elseif nout == 0 && nin > 0
        for (i, ref) in enumerate(order.inputs)
            points[ref] = Point2(x_left, -Float64(i - 1) * gap)
        end
    end

    return points
end

function _cyclic_circle_points(diagram::TensorDiagram, boundary_id::Symbol,
                               center::Point2, rx::Float64, ry::Float64)
    b = boundary(diagram, boundary_id)
    points = OrderedDict{EdgeEndRef,Point2}()
    n = length(b.cyclic_incidence)
    n == 0 && return points

    # First boundary edge end is exactly the west anchor. Following entries are
    # placed in the stored CCW cyclic order. No tensorand claim is inferred from
    # the absolute angle.
    for (i, ref) in enumerate(b.cyclic_incidence)
        theta = pi + 2pi * Float64(i - 1) / Float64(n)
        points[ref] = Point2(center.x + rx * cos(theta), center.y + ry * sin(theta))
    end
    return points
end

function boundary_anchor_points(diagram::TensorDiagram,
                                config::LayoutConfig=LayoutConfig();
                                boundary_id::Symbol=:outer,
                                maxrank::Int=0)
    isempty(diagram.boundaries) && return OrderedDict{EdgeEndRef,Point2}()
    x_left = 0.0
    x_right = Float64(maxrank + 2) * config.rank_gap

    if config.boundary_mode === :flow
        return _flow_boundary_points(
            diagram, boundary_id, x_left, x_right, config.boundary_gap)
    end

    center = Point2((x_left + x_right) / 2, 0.0)
    rx = max((x_right - x_left) / 2, config.rank_gap)
    ry = max(config.boundary_gap * max(length(boundary(diagram, boundary_id).cyclic_incidence), 2) / 3, 1.2)
    return _cyclic_circle_points(diagram, boundary_id, center, rx, ry)
end

function _boundary_y_for_edge(diagram::TensorDiagram,
                              points::AbstractDict{EdgeEndRef,Point2},
                              edge_id::Symbol)
    for ref in (from_end(edge_id), to_end(edge_id))
        haskey(points, ref) && return points[ref].y
    end
    return nothing
end

function _initial_vertex_y(diagram::TensorDiagram,
                           topological_order::Vector{Symbol},
                           predecessors,
                           boundary_points,
                           ranks,
                           config::LayoutConfig)
    y = Dict{Symbol,Float64}()

    for v in topological_order
        evidence = Float64[]
        for e in values(diagram.edges)
            e.to == vertex_owner(v) || continue
            if e.from.kind === BoundaryOwner
                value = _boundary_y_for_edge(diagram, boundary_points, e.id)
                !isnothing(value) && push!(evidence, value)
            elseif haskey(y, e.from.id)
                push!(evidence, y[e.from.id])
            end
        end
        y[v] = isempty(evidence) ? 0.0 : sum(evidence) / length(evidence)
    end

    # Backward information places nullary sources and balances forks.
    for v in reverse(topological_order)
        evidence = Float64[]
        for e in values(diagram.edges)
            e.from == vertex_owner(v) || continue
            if e.to.kind === BoundaryOwner
                value = _boundary_y_for_edge(diagram, boundary_points, e.id)
                !isnothing(value) && push!(evidence, value)
            elseif haskey(y, e.to.id)
                push!(evidence, y[e.to.id])
            end
        end
        if !isempty(evidence)
            target = sum(evidence) / length(evidence)
            y[v] = 0.5 * y[v] + 0.5 * target
        end
    end

    # Deterministic separation inside each rank.
    grouped = Dict{Int,Vector{Symbol}}()
    for v in topological_order
        push!(get!(grouped, ranks[v], Symbol[]), v)
    end
    for rank in sort!(collect(keys(grouped)))
        vertices = grouped[rank]
        sort!(vertices; by=v -> (-y[v], String(v)))
        if length(vertices) > 1
            center = sum(y[v] for v in vertices) / length(vertices)
            for (i, v) in enumerate(vertices)
                y[v] = center + ((length(vertices) + 1) / 2 - i) * config.lane_gap
            end
        end
    end
    return y
end

function _port_offsets(count::Int, height::Float64)
    count == 0 && return Float64[]
    count == 1 && return [0.0]
    span = min(height * 0.76, 0.34 * (count - 1))
    return collect(range(span / 2, -span / 2; length=count))
end

function _edge_end_points(diagram::TensorDiagram,
                          centers::OrderedDict{Symbol,Point2},
                          boundary_points::OrderedDict{EdgeEndRef,Point2},
                          config::LayoutConfig)
    points = OrderedDict{EdgeEndRef,Point2}()
    for (ref, p) in boundary_points
        points[ref] = p
    end

    for v in values(diagram.vertices)
        center = centers[v.id]
        order = local_leg_order(diagram, v.id)
        input_offsets = _port_offsets(length(order.inputs), config.node_height)
        # On the right side, the CCW order runs from bottom to top. Reversing
        # the geometric offsets is therefore required to realize the stored
        # cyclic incidence rather than merely the input/output arity.
        output_offsets = reverse(_port_offsets(length(order.outputs), config.node_height))
        for (i, ref) in enumerate(order.inputs)
            points[ref] = Point2(center.x - config.node_width / 2, center.y + input_offsets[i])
        end
        for (i, ref) in enumerate(order.outputs)
            points[ref] = Point2(center.x + config.node_width / 2, center.y + output_offsets[i])
        end
    end
    return points
end

function _geometry_bounds(centers, boundary_points, config::LayoutConfig,
                          maxrank::Int)
    points = Point2[]
    append!(points, values(centers))
    append!(points, values(boundary_points))
    isempty(points) && return Box2(-1.0, -1.0, 1.0, 1.0)
    base_margin = max(config.node_width, config.node_height) + 0.75
    # Long internal edges may bend vertically beyond every node and boundary
    # anchor. Reserve a deterministic conservative margin so native SVG output
    # cannot clip its own Bézier controls.
    curve_margin = config.long_edge_bend * max(maxrank - 1, 0)
    horizontal_margin = base_margin
    vertical_margin = base_margin + curve_margin
    return Box2(
        minimum(p.x for p in points) - horizontal_margin,
        minimum(p.y for p in points) - vertical_margin,
        maximum(p.x for p in points) + horizontal_margin,
        maximum(p.y for p in points) + vertical_margin,
    )
end

function layout_diagram(diagram::TensorDiagram,
                        config::LayoutConfig=LayoutConfig();
                        boundary_id::Symbol=:outer)
    assert_valid(diagram)
    order, raw_ranks, predecessors, successors = _topological_ranks(diagram)
    maxrank = isempty(raw_ranks) ? 0 : maximum(values(raw_ranks))
    boundary_points = boundary_anchor_points(
        diagram, config; boundary_id=boundary_id, maxrank=maxrank)
    y = _initial_vertex_y(
        diagram, order, predecessors, boundary_points, raw_ranks, config)

    centers = OrderedDict{Symbol,Point2}()
    ranks = OrderedDict{Symbol,Int}()
    for v in sort!(collect(keys(diagram.vertices)); by=String)
        rank = raw_ranks[v]
        centers[v] = Point2((rank + 1) * config.rank_gap, y[v])
        ranks[v] = rank
    end

    edge_end_points = _edge_end_points(diagram, centers, boundary_points, config)
    bounds = _geometry_bounds(centers, boundary_points, config, maxrank)
    return DiagramGeometry(
        semantic_hash(diagram), centers, boundary_points, edge_end_points,
        ranks, bounds, config, Diagnostic[],
    )
end


function cyclically_equal(a::AbstractVector, b::AbstractVector)
    length(a) == length(b) || return false
    isempty(a) && return true
    for start in eachindex(b)
        all(a[i] == b[mod1(start + i - 1, length(b))] for i in eachindex(a)) &&
            return true
    end
    return false
end

function geometric_cyclic_incidence(diagram::TensorDiagram,
                                    geometry::DiagramGeometry,
                                    vertex_id::Symbol)
    center = geometry.vertex_centers[vertex_id]
    refs = incident_ends(diagram, vertex_owner(vertex_id))
    angle(ref) = mod2pi(atan(
        geometry.edge_end_points[ref].y - center.y,
        geometry.edge_end_points[ref].x - center.x,
    ))
    sort!(refs; by=angle)
    return refs
end


"""
    geometric_boundary_cycle(diagram, geometry, boundary_id=:outer)

Recover the counterclockwise cyclic order of open edge ends from a
`cyclic_circle` geometry.  The returned list is defined only up to cyclic
shift; use `cyclically_equal` when comparing it with the stored boundary
cycle.  This function is a semantic debug check, not a source of Tensor-IR
data.
"""
function geometric_boundary_cycle(diagram::TensorDiagram,
                                   geometry::DiagramGeometry,
                                   boundary_id::Symbol=:outer)
    b = boundary(diagram, boundary_id)
    refs = copy(b.cyclic_incidence)
    isempty(refs) && return refs
    points = [geometry.boundary_points[ref] for ref in refs]
    center = Point2(
        sum(p.x for p in points) / length(points),
        sum(p.y for p in points) / length(points),
    )
    angle(ref) = mod2pi(atan(
        geometry.boundary_points[ref].y - center.y,
        geometry.boundary_points[ref].x - center.x,
    ))
    sort!(refs; by=angle)
    return refs
end

function validate_geometry(diagram::TensorDiagram, geometry::DiagramGeometry;
                           boundary_id::Symbol=:outer, atol::Real=1e-8)
    diagnostics = Diagnostic[]
    geometry.tensor_ir_hash == semantic_hash(diagram) || push!(diagnostics, Diagnostic(
        :stale_geometry, :error,
        "geometry was generated from a different tensor IR hash"))

    for v in values(diagram.vertices)
        actual = geometric_cyclic_incidence(diagram, geometry, v.id)
        cyclically_equal(v.cyclic_incidence, actual) || push!(diagnostics, Diagnostic(
            :geometry_cyclic_incidence_mismatch, :error,
            "rendered edge-end positions do not realize the stored CCW cyclic incidence",
            location=String(v.id),
            context=Dict(
                "expected" => edge_end_string.(v.cyclic_incidence),
                "actual" => edge_end_string.(actual),
            ),
        ))
    end

    if !isempty(diagram.boundaries) && haskey(diagram.boundaries, boundary_id)
        order = boundary_leg_order(diagram, boundary_id)
        if geometry.config.boundary_mode === :flow
            input_points = [geometry.boundary_points[ref] for ref in order.inputs]
            output_points = [geometry.boundary_points[ref] for ref in order.outputs]
            if !isempty(input_points) && !isempty(output_points)
                maximum(p.x for p in input_points) < minimum(p.x for p in output_points) ||
                    push!(diagnostics, Diagnostic(
                        :geometry_flow_direction, :error,
                        "flow view must place open inputs left of open outputs",
                        location=String(boundary_id),
                    ))
            end
            all(input_points[i].y >= input_points[i+1].y - atol
                for i in 1:max(length(input_points)-1, 0)) || push!(diagnostics, Diagnostic(
                    :geometry_input_order, :error,
                    "flow-view input order must be top-to-bottom",
                    location=String(boundary_id),
                ))
            all(output_points[i].y >= output_points[i+1].y - atol
                for i in 1:max(length(output_points)-1, 0)) || push!(diagnostics, Diagnostic(
                    :geometry_output_order, :error,
                    "flow-view output order must be top-to-bottom",
                    location=String(boundary_id),
                ))
        elseif geometry.config.boundary_mode === :cyclic_circle
            cycle = boundary(diagram, boundary_id).cyclic_incidence
            if !isempty(cycle)
                first_point = geometry.boundary_points[first(cycle)]
                xs = [geometry.boundary_points[ref].x for ref in cycle]
                approximately_west = first_point.x <= minimum(xs) + atol
                approximately_west || push!(diagnostics, Diagnostic(
                    :geometry_boundary_anchor, :error,
                    "first open edge-end must be the west anchor in cyclic-circle view",
                    location=String(boundary_id),
                ))
                actual_cycle = geometric_boundary_cycle(
                    diagram, geometry, boundary_id)
                cyclically_equal(cycle, actual_cycle) || push!(diagnostics, Diagnostic(
                    :geometry_boundary_cycle_mismatch, :error,
                    "cyclic-circle geometry does not realize the stored outer-boundary cycle",
                    location=String(boundary_id),
                    context=Dict(
                        "expected" => edge_end_string.(cycle),
                        "actual" => edge_end_string.(actual_cycle),
                    ),
                ))
            end
        end
    end
    return diagnostics
end
