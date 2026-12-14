struct RTSliceStep
    kind::Symbol
    position::Int
    sign::Symbol
    turn::Symbol
    lower::Tuple{Vararg{Symbol}}
end

struct RTProgram
    source::Vector{Symbol}
    steps::Vector{RTSliceStep}
end

struct KasselTensorRelation
    id::String
    lhs::TensorDiagram
    rhs::TensorDiagram
    locator::String
    assumption_category::Symbol
    source_program::RTProgram
    target_program::RTProgram
end

"""The interval connectivity and bead tensor of a sliced oriented tangle.

Endpoints are `(:source, i)` or `(:target, i)`.  Each pair is ordered from
the orientation's incoming to outgoing endpoint.  The tensor has one `D`
output per pair, in the same order.  Closed components are excluded here.
"""
struct UniversalTangleValue
    connectivity::Vector{Tuple{Tuple{Symbol,Int},Tuple{Symbol,Int}}}
    beads::TensorDiagram
end

_rt_object(direction::Symbol) = direction === :up ? :V :
    direction === :down ? :Vstar : throw(ArgumentError("unknown direction $direction"))

function area2_tangle_registry()
    registry = area2_algebra_registry()
    specs = (
        OperatorSpec(:Unpack_D, 1, 2; input_objects=[:D], output_objects=[:A, :U],
            latex_label="\\operatorname{unpack}_D",
            component_symbol="\\operatorname{unpack}_D",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Action_V, 2, 1; input_objects=[:D, :V], output_objects=[:V],
            latex_label="\\rho_V", component_symbol="\\rho_V",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Action_Vstar, 2, 1; input_objects=[:D, :Vstar],
            output_objects=[:Vstar], latex_label="\\rho_{V^*}",
            component_symbol="\\rho_{V^*}", leg_order_policy=:explicit_ports),
        OperatorSpec(:CupLeft_V, 0, 2; output_objects=[:V, :Vstar],
            latex_label="\\operatorname{coev}_L", component_symbol="\\operatorname{coev}_L",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:CupRight_V, 0, 2; output_objects=[:Vstar, :V],
            latex_label="\\operatorname{coev}_R", component_symbol="\\operatorname{coev}_R",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:CapLeft_V, 2, 0; input_objects=[:Vstar, :V],
            latex_label="\\operatorname{ev}_L", component_symbol="\\operatorname{ev}_L",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:CapRight_V, 2, 0; input_objects=[:V, :Vstar],
            latex_label="\\operatorname{ev}_R", component_symbol="\\operatorname{ev}_R",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Mul_D, 2, 1; input_objects=[:D, :D], output_objects=[:D],
            latex_label="m_D", component_symbol="m_D", leg_order_policy=:explicit_ports),
        OperatorSpec(:Delta_D, 1, 2; input_objects=[:D], output_objects=[:D, :D],
            latex_label="\\Delta_D", component_symbol="\\Delta_D",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Epsilon_D, 1, 0; input_objects=[:D],
            latex_label="\\varepsilon_D", component_symbol="\\varepsilon_D"),
        OperatorSpec(:Eta_D, 0, 1; output_objects=[:D],
            latex_label="1_D", component_symbol="1_D"),
        OperatorSpec(:Antipode_D, 1, 1; input_objects=[:D], output_objects=[:D],
            latex_label="S_D", component_symbol="S_D"),
        OperatorSpec(:AntipodeInv_D, 1, 1; input_objects=[:D], output_objects=[:D],
            latex_label="S_D^{-1}", component_symbol="S_D^{-1}"),
        OperatorSpec(:TurnTransport_D, 1, 1; input_objects=[:D], output_objects=[:D],
            latex_label="T_D", component_symbol="T_D"),
        OperatorSpec(:Kappa_D, 0, 1; output_objects=[:D],
            latex_label="\\kappa", component_symbol="\\kappa"),
        OperatorSpec(:KappaInv_D, 0, 1; output_objects=[:D],
            latex_label="\\kappa^{-1}", component_symbol="\\kappa^{-1}"),
    )
    foreach(spec -> register!(registry, spec), specs)
    for sign in (:positive, :negative), left in (:V, :Vstar), right in (:V, :Vstar)
        name = Symbol(sign === :positive ? "CrossPos_" : "CrossNeg_", left, "_", right)
        register!(registry, OperatorSpec(name, 2, 2;
            input_objects=[left, right], output_objects=[right, left],
            latex_label=sign === :positive ? "c" : "c^{-1}",
            component_symbol=String(name), leg_order_policy=:explicit_ports))
    end
    return registry
end

"""Compile Habiro's §7.3 bead placement into a typed `D^⊗r` diagram.

Crossing beads come from the canonical coevaluation in `_rt_r_element`.
The `:right` cup/cap contributes κ/κ⁻¹.  κ is a named pivotal grouplike
assumption with S_D²=Ad_κ; Hab06, Fig. placing3 gives the placement in the
ribbon specialization κ=u v⁻¹.  No ribbon element is needed for turns. Upward
crossing strands apply `S_D` (Fig. placing4).  We traverse each interval in
its orientation, then reverse the bead list before left-to-right multiplication,
exactly as in Hab06 (7.3), equation (48).  This function constructs the value;
it does not assert invariance under the tangle relations.
"""
function universal_tangle_value(program::RTProgram)
    registry = area2_tangle_registry()
    adjacency = Dict{Int,Vector{Int}}()
    endpoints = Dict{Int,Tuple{Symbol,Int}}()
    beads_at = Dict{Int,Tuple{Int,Int,Symbol}}()
    generators = TensorDiagram[]
    next_node = Ref(0)
    function node!()
        next_node[] += 1
        adjacency[next_node[]] = Int[]
        return next_node[]
    end
    function join!(a::Int, b::Int)
        push!(adjacency[a], b)
        push!(adjacency[b], a)
    end
    current = copy(program.source)
    active = Int[]
    for (i, _) in enumerate(current)
        n = node!()
        endpoints[n] = (:source, i)
        push!(active, n)
    end
    for (index, step) in enumerate(program.steps)
        source, target = _rt_signature(step)
        k = length(source)
        upper = k == 0 ? length(current) + 1 : length(current) - k + 1
        1 <= step.position <= upper || throw(ArgumentError(
            "step $index position $(step.position) outside 1:$upper"))
        k == 0 || current[step.position:(step.position+k-1)] == source ||
            throw(ArgumentError("step $index has incorrect oriented input"))
        before = active[1:(step.position-1)]
        after = active[(step.position+k):end]
        if step.kind === :crossing
            step.sign in (:positive, :negative) || throw(ArgumentError("invalid crossing sign"))
            crossing = _rt_r_element(registry; inverse=step.sign === :negative)
            # Hab06 Fig. placing3 puts α on the strand ending upper left
            # (lower right), β on the other; its negative crossing puts
            # bar-α/bar-β on lower left/right, respectively.
            leg_for_lower = step.sign === :positive ? (2, 1) : (1, 2)
            direction_for_leg = (source[findfirst(==(1), leg_for_lower)],
                                 source[findfirst(==(2), leg_for_lower)])
            up_actions = TensorDiagram[direction === :up ?
                _area2_gen(registry, :TurnTransport_D) : identity_diagram([:D])
                for direction in direction_for_leg]
            crossing = compose_diagrams(crossing, tensor_diagrams(up_actions...))
            push!(generators, crossing)
            gi = length(generators)
            left, right = node!(), node!()
            join!(active[step.position], left)
            join!(active[step.position+1], right)
            beads_at[left] = (gi, leg_for_lower[1], source[1])
            beads_at[right] = (gi, leg_for_lower[2], source[2])
            active = vcat(before, [right, left], after)
        elseif step.kind === :virtual_crossing
            active = vcat(before, [active[step.position+1],
                                   active[step.position]], after)
        elseif step.kind === :cup
            turn = node!()
            if step.turn === :right
                push!(generators, _area2_gen(registry, :Kappa_D))
                beads_at[turn] = (length(generators), 1, :turn)
            end
            active = vcat(before, [turn, turn], after)
        elseif step.kind === :cap
            turn = node!()
            join!(active[step.position], turn)
            join!(active[step.position+1], turn)
            if step.turn === :right
                push!(generators, _area2_gen(registry, :KappaInv_D))
                beads_at[turn] = (length(generators), 1, :turn)
            end
            active = vcat(before, after)
        elseif step.kind === :identity
            # The strand's active frontier is unchanged.
        else
            throw(ArgumentError("unknown RT step kind $(step.kind)"))
        end
        current = vcat(current[1:(step.position-1)], target,
            current[(step.position+k):end])
    end
    for (i, n) in enumerate(active)
        terminal = node!()
        endpoints[terminal] = (:target, i)
        join!(n, terminal)
    end
    for (n, links) in adjacency
        expected = haskey(endpoints, n) ? 1 : 2
        length(links) == expected || throw(ArgumentError(
            "non-interval strand graph at node $n: degree $(length(links))"))
    end
    incoming = sort([n for n in keys(endpoints)
        if (endpoints[n][1] === :source && program.source[endpoints[n][2]] === :up) ||
           (endpoints[n][1] === :target && current[endpoints[n][2]] === :down)];
        by=n -> (endpoints[n][1] === :source ? 0 : 1, endpoints[n][2]))
    connectivity = Tuple{Tuple{Symbol,Int},Tuple{Symbol,Int}}[]
    component_beads = Vector{Tuple{Int,Int}}[]
    visited = Set{Int}()
    for start in incoming
        start in visited && continue
        path = Int[start]
        previous = 0
        at = start
        while true
            push!(visited, at)
            choices = [n for n in adjacency[at] if n != previous]
            isempty(choices) && break
            length(choices) == 1 || throw(ArgumentError("branched strand graph"))
            previous, at = at, only(choices)
            at in visited && throw(ArgumentError("closed or cyclic component"))
            push!(path, at)
        end
        haskey(endpoints, at) || throw(ArgumentError("component has no terminal endpoint"))
        push!(connectivity, (endpoints[start], endpoints[at]))
        push!(component_beads, [(beads_at[n][1], beads_at[n][2])
            for n in reverse(path) if haskey(beads_at, n)])
    end
    length(visited) == length(adjacency) || throw(ArgumentError(
        "closed components require a quantum-trace target"))
    source_diagram = isempty(generators) ? nothing : tensor_diagrams(generators...)
    source_legs = Tuple{Int,Int}[]
    for (gi, generator) in enumerate(generators)
        for leg in 1:last(diagram_arity(generator))
            push!(source_legs, (gi, leg))
        end
    end
    ordered = reduce(vcat, component_beads; init=Tuple{Int,Int}[])
    length(ordered) == length(source_legs) || throw(ArgumentError(
        "bead placement did not consume each crossing/turn leg exactly once"))
    length(unique(ordered)) == length(ordered) || throw(ArgumentError("duplicate bead leg"))
    result = if isempty(source_legs) && isempty(connectivity)
        identity_diagram(Symbol[])
    elseif isempty(source_legs)
        tensor_diagrams([_area2_gen(registry, :Eta_D) for _ in connectivity]...)
    else
        positions = [findfirst(==(leg), source_legs) for leg in ordered]
        any(isnothing, positions) && throw(ArgumentError("missing bead leg"))
        permutation = _area2_perm(Int.(positions), fill(:D, length(positions)))
        arranged = compose_diagrams(source_diagram, permutation)
        factors = TensorDiagram[]
        for word in component_beads
            if isempty(word)
                push!(factors, _area2_gen(registry, :Eta_D))
            else
                fold = identity_diagram([:D])
                for _ in 2:length(word)
                    fold = compose_diagrams(tensor_diagrams(fold,
                        identity_diagram([:D])), _area2_gen(registry, :Mul_D))
                end
                push!(factors, fold)
            end
        end
        compose_diagrams(arranged, tensor_diagrams(factors...))
    end
    result.id = :universal_tangle_beads
    assert_valid(result)
    return UniversalTangleValue(connectivity, result)
end

"""Check a proposed `(P,J)` against the fixed Hab06 placement convention."""
function check_universal_bead_placement(program::RTProgram,
                                        proposed::UniversalTangleValue)
    expected = universal_tangle_value(program)
    proposed.connectivity == expected.connectivity ||
        return (valid=false, reason=:connectivity_mismatch)
    isempty(validate_diagram(proposed.beads)) ||
        return (valid=false, reason=:invalid_bead_diagram)
    diagram_isomorphic(proposed.beads, expected.beads) ||
        return (valid=false, reason=:bead_placement_mismatch)
    return (valid=true, reason=:matches_convention)
end

function _rt_signature(step::RTSliceStep)
    step.kind === :identity && return (collect(step.lower), collect(step.lower))
    step.kind in (:crossing, :virtual_crossing) &&
        return (collect(step.lower), reverse(collect(step.lower)))
    step.kind === :cup && return (Symbol[], step.turn === :left ? [:up, :down] : [:down, :up])
    step.kind === :cap && return (step.turn === :left ? [:down, :up] : [:up, :down], Symbol[])
    throw(ArgumentError("unknown RT step kind $(step.kind)"))
end

function _rt_generator(step::RTSliceStep, registry)
    if step.kind === :identity
        return identity_diagram(Symbol[_rt_object(first(step.lower))])
    elseif step.kind === :cup
        return _area2_gen(registry, step.turn === :left ? :CupLeft_V : :CupRight_V)
    elseif step.kind === :cap
        return _area2_gen(registry, step.turn === :left ? :CapLeft_V : :CapRight_V)
    elseif step.kind === :crossing
        objects = _rt_object.(collect(step.lower))
        return rt_crossing_diagram(objects[1], objects[2], step.sign)
    elseif step.kind === :virtual_crossing
        objects = _rt_object.(collect(step.lower))
        return _area2_perm([2, 1], objects)
    end
    throw(ArgumentError("unknown RT step kind $(step.kind)"))
end


function _rt_action(registry, object::Symbol)
    object === :V && return _area2_gen(registry, :Action_V)
    object === :Vstar && return _area2_gen(registry, :Action_Vstar)
    throw(ArgumentError("RT actions are registered only for V and Vstar"))
end

function _rt_r_element(registry; inverse::Bool=false)
    coev = _area2_gen(registry, :Coev_UA)
    u_leg = inverse ? compose_diagrams(_area2_gen(registry, :S),
        _area2_gen(registry, :Embed_U)) : _area2_gen(registry, :Embed_U)
    return compose_diagrams(coev,
        tensor_diagrams(u_leg, _area2_gen(registry, :Embed_A));
        id=inverse ? :R_inverse_canonical : :R_canonical)
end

"""RT crossing assignment from the canonical R element, not an assumed crossing atom."""
function rt_crossing_diagram(left::Symbol, right::Symbol, sign::Symbol)
    left in (:V, :Vstar) && right in (:V, :Vstar) ||
        throw(ArgumentError("crossing colors must be V or Vstar"))
    sign in (:positive, :negative) || throw(ArgumentError("crossing sign must be positive or negative"))
    registry = area2_tangle_registry()
    if sign === :positive
        with_r = tensor_diagrams(_rt_r_element(registry),
            identity_diagram([left]), identity_diagram([right]))
        arrange = _area2_perm([1, 3, 2, 4], [:D, :D, left, right])
        act = tensor_diagrams(_rt_action(registry, left), _rt_action(registry, right))
        swap = _area2_perm([2, 1], [left, right])
        return compose_diagrams(with_r, arrange, act, swap; id=:rt_crossing_positive)
    end
    swap = _area2_perm([2, 1], [left, right])
    with_r_inverse = tensor_diagrams(_rt_r_element(registry; inverse=true),
        identity_diagram([right]), identity_diagram([left]))
    arrange = _area2_perm([1, 3, 2, 4], [:D, :D, right, left])
    act = tensor_diagrams(_rt_action(registry, right), _rt_action(registry, left))
    return compose_diagrams(swap, with_r_inverse, arrange, act;
        id=:rt_crossing_negative)
end

function _lower_rt_program(program::RTProgram; id::Symbol=:rt_program)
    registry = area2_tangle_registry()
    current_word = copy(program.source)
    diagram = identity_diagram(Symbol[_rt_object(x) for x in current_word]; id=id)
    for (index, step) in enumerate(program.steps)
        source, target = _rt_signature(step)
        width = length(current_word)
        k = length(source)
        upper = k == 0 ? width + 1 : width - k + 1
        1 <= step.position <= upper || throw(ArgumentError(
            "step $index position $(step.position) outside 1:$upper"))
        if k > 0
            actual = current_word[step.position:(step.position + k - 1)]
            actual == source || throw(ArgumentError(
                "step $index expects $source at $(step.position), got $actual"))
        end
        before = current_word[1:(step.position - 1)]
        after_start = step.position + k
        after = after_start <= width ? current_word[after_start:end] : Symbol[]
        local_diagram = _rt_generator(step, registry)
        layer_parts = TensorDiagram[]
        !isempty(before) && push!(layer_parts,
            identity_diagram(Symbol[_rt_object(x) for x in before]))
        push!(layer_parts, local_diagram)
        !isempty(after) && push!(layer_parts,
            identity_diagram(Symbol[_rt_object(x) for x in after]))
        layer = tensor_diagrams(layer_parts...; id=Symbol(:slice_, index))
        diagram = compose_diagrams(diagram, layer; id=id)
        current_word = vcat(before, target, after)
    end
    diagram.id = id
    assert_valid(diagram)
    return diagram
end

_rt_identity(direction::Symbol) = RTProgram([direction], RTSliceStep[])
_rt_identity_pair(a::Symbol, b::Symbol) = RTProgram([a, b], RTSliceStep[])

function _token_step(token::Symbol, position::Int, sign::Symbol)
    token === :down && return RTSliceStep(:identity, position, :none, :none, (:up,))
    token === :up && return RTSliceStep(:identity, position, :none, :none, (:down,))
    token === :cup && return RTSliceStep(:cup, position, :none, :left, ())
    token === :cup_r && return RTSliceStep(:cup, position, :none, :right, ())
    token === :cap && return RTSliceStep(:cap, position, :none, :left, ())
    token === :cap_r && return RTSliceStep(:cap, position, :none, :right, ())
    token === :x && return RTSliceStep(:crossing, position, sign, :none, (:up, :up))
    throw(ArgumentError("unknown Kassel token $token"))
end

function _rt_factor(tokens::Tuple; sign::Symbol=:positive)
    source = Symbol[]
    target = Symbol[]
    raw = RTSliceStep[]
    cursor = 0
    for token in tokens
        step = _token_step(token, cursor + 1, sign)
        sin, sout = _rt_signature(step)
        append!(source, sin)
        append!(target, sout)
        push!(raw, step)
        cursor += length(sout)
    end
    return (source=source, target=target, steps=raw)
end

function _rt_diagram(displayed_factors::Tuple; sign::Symbol=:positive)
    factors = [_rt_factor(factor; sign=sign) for factor in reverse(displayed_factors)]
    current = copy(first(factors).source)
    source = copy(current)
    steps = RTSliceStep[]
    for factor in factors
        factor.source == current || throw(ArgumentError("ill-typed Kassel factor word"))
        append!(steps, factor.steps)
        current = copy(factor.target)
    end
    return RTProgram(source, steps)
end

function _rt_mixed_diagram(displayed_factors)
    factors = [_rt_factor(factor; sign=sign)
               for (factor, sign) in reverse(displayed_factors)]
    current = copy(first(factors).source)
    source = copy(current)
    steps = RTSliceStep[]
    for factor in factors
        factor.source == current || throw(ArgumentError("ill-typed mixed Kassel word"))
        append!(steps, factor.steps)
        current = copy(factor.target)
    end
    return RTProgram(source, steps)
end

function _kassel_programs()
    result = OrderedDict{String,Tuple{RTProgram,RTProgram,Symbol}}()
    result["2.1a"] = (_rt_diagram(((:down, :cap), (:cup, :down))), _rt_identity(:up), :isotopy)
    result["2.1b"] = (_rt_diagram(((:cap_r, :down), (:down, :cup_r))), _rt_identity(:up), :isotopy)
    result["2.2a"] = (_rt_diagram(((:up, :cap_r), (:cup_r, :up))), _rt_identity(:down), :isotopy)
    result["2.2b"] = (_rt_diagram(((:cap, :up), (:up, :cup))), _rt_identity(:down), :isotopy)
    for sign in (:positive, :negative)
        suffix = sign === :positive ? "+" : "-"
        result["2.3" * suffix] = (_rt_diagram((( :cap, :up, :up),
            (:up, :cap, :down, :up, :up), (:up, :up, :x, :up, :up),
            (:up, :up, :down, :cup, :up), (:up, :up, :cup)); sign=sign),
            _rt_diagram(((:up, :up, :cap_r), (:up, :up, :down, :cap_r, :up),
            (:up, :up, :x, :up, :up), (:up, :cup_r, :down, :up, :up),
            (:cup_r, :up, :up)); sign=sign), :isotopy)
        opposite = sign === :positive ? :negative : :positive
        result["2.4" * suffix] = (_rt_mixed_diagram((((:x,), sign), ((:x,), opposite))),
            _rt_identity_pair(:up, :up), :RII)
        result["2.6" * suffix] = (_rt_diagram(((:down, :cap_r), (:x, :up),
            (:down, :cup)); sign=sign), _rt_identity(:up), :ordinary_RI_identity_twist)
        result["2.7" * suffix] = (_rt_mixed_diagram((((:cap, :down, :up), sign),
            ((:up, :x, :up), opposite), ((:up, :down, :cup), sign),
            ((:up, :down, :cap_r), sign), ((:up, :x, :up), sign),
            ((:cup_r, :down, :up), sign))), _rt_identity_pair(:up, :down), :RII)
        result["2.8" * suffix] = (_rt_mixed_diagram((((:up, :down, :cap_r), sign),
            ((:up, :x, :up), sign), ((:cup_r, :down, :up), sign),
            ((:cap, :down, :up), sign), ((:up, :x, :up), opposite),
            ((:up, :down, :cup), sign))), _rt_identity_pair(:down, :up), :RII)
    end
    result["2.5"] = (_rt_diagram(((:x, :down), (:down, :x), (:x, :down)); sign=:positive),
        _rt_diagram(((:down, :x), (:x, :down), (:down, :x)); sign=:positive), :RIII)
    return result
end

function _program_from_json(raw)
    source = Symbol[Symbol(String(x)) for x in raw["source"]]
    steps = RTSliceStep[]
    for item in raw["steps"]
        kind = Symbol(String(item["kind"]))
        position = Int(item["position"])
        if kind === :crossing
            sign = String(item["vertex"]) == "+" ? :positive : :negative
            lower = Tuple(Symbol(String(x)) for x in item["lower"])
            push!(steps, RTSliceStep(kind, position, sign, :none, lower))
        elseif kind in (:cup, :cap)
            push!(steps, RTSliceStep(kind, position, :none,
                Symbol(String(item["direction"])), ()))
        else
            throw(ArgumentError("unsupported frozen quarter-turn step $kind"))
        end
    end
    return RTProgram(source, steps)
end

# Frozen input shipped with the package; its origin and digest are in data/README.md.
const QUARTER_TURN_SOURCE = normpath(joinpath(@__DIR__, "..", "data",
                                              "260922_crossing-quarter-turn.json"))

function _quarter_turn_programs()
    path = QUARTER_TURN_SOURCE
    isfile(path) || throw(ArgumentError("frozen quarter-turn source missing: $path"))
    root = JSON3.read(read(path, String))
    return _program_from_json(root["left"]), _program_from_json(root["right"]), path
end

function _structural_programs()
    identity_lhs = RTProgram([:up], [
        RTSliceStep(:identity, 1, :none, :none, (:up,)),
        RTSliceStep(:cup, 2, :none, :left, ()),
    ])
    identity_rhs = RTProgram([:up], [
        RTSliceStep(:cup, 2, :none, :left, ()),
    ])
    interchange_lhs = RTProgram(Symbol[], [
        RTSliceStep(:cup, 1, :none, :left, ()),
        RTSliceStep(:cup, 3, :none, :right, ()),
    ])
    interchange_rhs = RTProgram(Symbol[], [
        RTSliceStep(:cup, 1, :none, :right, ()),
        RTSliceStep(:cup, 1, :none, :left, ()),
    ])
    return identity_lhs, identity_rhs, interchange_lhs, interchange_rhs
end

"""Programmatic typed Tensor-IR translation of the PJ260911 relation catalog."""
function area2_kassel_relations()
    relations = OrderedDict{String,KasselTensorRelation}()
    for (key, (lhs_program, rhs_program, category)) in _kassel_programs()
        lhs = _lower_rt_program(lhs_program; id=Symbol("kassel_", replace(key, "." => "_"), "_lhs"))
        rhs = _lower_rt_program(rhs_program; id=Symbol("kassel_", replace(key, "." => "_"), "_rhs"))
        relations[key] = KasselTensorRelation(key, lhs, rhs,
            "Kas95 Theorem XII.2.2, relation $key, ^kas95-sec-1008; figures p0309",
            category, lhs_program, rhs_program)
    end
    left, right, _ = _quarter_turn_programs()
    relations["quarter-turn"] = KasselTensorRelation("quarter-turn",
        _lower_rt_program(left; id=:quarter_turn_lhs),
        _lower_rt_program(right; id=:quarter_turn_rhs),
        "PJ260911 frozen source 260922_crossing-quarter-turn.json", :derived_orientation,
        left, right)
    identity_lhs, identity_rhs, interchange_lhs, interchange_rhs = _structural_programs()
    relations["identity"] = KasselTensorRelation("identity",
        _lower_rt_program(identity_lhs; id=:identity_insertion_lhs),
        _lower_rt_program(identity_rhs; id=:identity_insertion_rhs),
        "Kassel XII.1 strict tensor identity representative", :identity,
        identity_lhs, identity_rhs)
    relations["interchange"] = KasselTensorRelation("interchange",
        _lower_rt_program(interchange_lhs; id=:height_interchange_lhs),
        _lower_rt_program(interchange_rhs; id=:height_interchange_rhs),
        "Kassel XII.1 strict tensor interchange representative", :interchange,
        interchange_lhs, interchange_rhs)
    return relations
end


"""Conservative dual action and pivotal right cup/cap on the *same* Vstar.

CupLeft_V = coev_V and CapLeft_V = ev_V are the primitive left duality.
Kas95 XIV.2, Example 1, (2.7): (a.f)(v) = f(S_D(a).v).
With K = rho_V(kappa), define c_R = flip (K^-1 tensor id) c_L and
e_R = e_L flip (K tensor id). These are the transported right duality of
XIV.2 (2.9)--(2.10) under the named S_D^2 = Ad_kappa assumption.
The definitions require no equation; their snake proofs use the inverse
clauses of that assumption, the module laws, and the left dual triangles.
"""
function _area2_module_duality_definitions()
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    v = identity_diagram([:V])
    f = identity_diagram([:Vstar])
    action = gen(:Action_V)
    cup = gen(:CupLeft_V)
    cap = gen(:CapLeft_V)
    k = compose_diagrams(tensor_diagrams(gen(:Kappa_D), v), action)
    kinv = compose_diagrams(tensor_diagrams(gen(:KappaInv_D), v), action)
    transpose_action = compose_diagrams(
        tensor_diagrams(gen(:Antipode_D), f, cup),
        _area2_perm([2, 1, 3, 4], [:D, :Vstar, :V, :Vstar]),
        tensor_diagrams(f, action, f), tensor_diagrams(cap, f))
    return OrderedDict(
        :transpose_Action_Vstar => (gen(:Action_Vstar), transpose_action),
        :pivotal_CupRight_V => (gen(:CupRight_V), compose_diagrams(cup,
            tensor_diagrams(kinv, f), _area2_perm([2, 1], [:V, :Vstar]))),
        :pivotal_CapRight_V => (gen(:CapRight_V), compose_diagrams(
            tensor_diagrams(k, f), _area2_perm([2, 1], [:V, :Vstar]), cap)),
    )
end

function _area2_register_module_duality!(registry::ProofRuleRegistry)
    # Register every new operator before an equation can mention it.
    for (id, (lhs, rhs)) in _area2_module_duality_definitions()
        register_declared_equation!(registry, id, lhs, rhs; role=:definition)
    end
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    v = identity_diagram([:V])
    f = identity_diagram([:Vstar])
    d = identity_diagram([:D])
    action = gen(:Action_V)
    cup, cap = gen(:CupLeft_V), gen(:CapLeft_V)
    # Exactly the owner-authorized primitives: V is a D-module and
    # (Vstar, ev_V, coev_V) is a left dual. No right-duality axiom.
    # Build the triangles independently of the catalog lowering, so a
    # lowering convention error cannot silently change a primitive axiom.
    axioms = OrderedDict(
        :module_V_unit => (compose_diagrams(tensor_diagrams(gen(:Eta_D), v),
            action), v),
        :module_V_associativity => (compose_diagrams(
            tensor_diagrams(d, action), action), compose_diagrams(
            tensor_diagrams(gen(:Mul_D), v), action)),
        :left_dual_triangle_V => (compose_diagrams(tensor_diagrams(cup, v),
            tensor_diagrams(v, cap)), v),
        :left_dual_triangle_Vstar => (compose_diagrams(tensor_diagrams(f, cup),
            tensor_diagrams(cap, f)), f),
    )
    for (id, (lhs, rhs)) in axioms
        register_declared_equation!(registry, id, lhs, rhs; role=:axiom)
    end
    area2_register_pivotal_assumptions!(registry)
    _area2_dual_action_evaluation_certificate!(registry)
    return registry
end

"""Replayed snake, identity-insertion, and height-interchange certificates."""
function area2_isotopy_certificates()
    relations = area2_kassel_relations()
    # The action is over the already defined double product/unit/antipode.
    # Only their conservative coordinate definitions are needed here; the
    # separate bead-identity derivations are not premises of these snakes.
    registry = _area2_register_packed_double!(area2_dual_basis_registry())
    _area2_register_module_duality!(registry)
    snake_rules = OrderedDict(
        "2.1a" => :snake_left_V,
        "2.1b" => :snake_right_V,
        "2.2a" => :snake_right_Vstar,
        "2.2b" => :snake_left_Vstar,
    )
    proofs = OrderedDict{String,ProofCertificate}()
    for (key, id) in snake_rules
        relation = relations[key]
        inverse = key == "2.1b" ? :pivotal_kappa_inverse_left :
                  key == "2.2a" ? :pivotal_kappa_inverse_right : nothing
        assumptions = inverse === nothing ? () : (inverse,)
        builder = ProofBuilder(Symbol("kassel_", replace(key, "." => "_")),
            relation.lhs, relation.rhs; assumptions=assumptions)
        steps = key == "2.1a" ? (:left_dual_triangle_V,) :
                key == "2.2b" ? (:left_dual_triangle_Vstar,) :
                key == "2.1b" ? (:pivotal_CupRight_V, :pivotal_CapRight_V,
                    :left_dual_triangle_V, :module_V_associativity, inverse,
                    :module_V_unit) :
                (:pivotal_CupRight_V, :pivotal_CapRight_V,
                    :module_V_associativity, inverse, :module_V_unit,
                    :left_dual_triangle_Vstar)
        for step in steps
            _area2_apply_first!(builder, registry, step)
        end
        proof = with_certificate_metadata(certificate(builder); kind="derived",
            source="Kas95 XIV.2 Definition 2.1 (2.1), Example 1 (2.7)--(2.10); named pivotal kappa assumption",
            evidence_status="proved/agent")
        register_derived_rule!(registry, id, relation.lhs, relation.rhs, proof)
        proofs[key] = proof
    end
    for key in ("identity", "interchange")
        relation = relations[key]
        proof = ProofCertificate(Symbol(key), clone_diagram(relation.lhs),
            clone_diagram(relation.rhs), (), ProofStep[])
        result = replay_certificate(proof, registry)
        result.valid || error("structural $key certificate failed: $(result.reason)")
        proofs[key] = proof
    end
    return registry, proofs
end

"""
    kassel_catalog_correspondence(; kassel_source, base) -> Dict

Record which external Kassel diagram source `kassel_source` the typed relations
of [`area2_kassel_relations`](@ref) correspond to: its SHA-256, the SHA-256 of
the frozen quarter-turn source shipped in `data/`, and the boundary-object
signature and equivalence hashes of every relation. Paths in the result are
relative to `base`. The caller supplies both paths; the package reads no file
outside itself.
"""
function kassel_catalog_correspondence(; kassel_source::AbstractString,
                                       base::AbstractString)
    source = normpath(kassel_source)
    isfile(source) || throw(ArgumentError("Kassel diagram source missing: $source"))
    _, _, quarter = _quarter_turn_programs()
    relations = area2_kassel_relations()
    return Dict(
        "source_path" => relpath(source, base),
        "source_sha256" => bytes2hex(sha256(read(source))),
        "quarter_turn_path" => relpath(quarter, base),
        "quarter_turn_sha256" => bytes2hex(sha256(read(quarter))),
        "relations" => [Dict(
            "id" => key,
            "lhs_hash" => diagram_equivalence_hash(value.lhs),
            "rhs_hash" => diagram_equivalence_hash(value.rhs),
            "input_objects" => String.(first(diagram_boundary_objects(value.lhs))),
            "output_objects" => String.(last(diagram_boundary_objects(value.lhs))),
            "locator" => value.locator,
        ) for (key, value) in relations],
    )
end
