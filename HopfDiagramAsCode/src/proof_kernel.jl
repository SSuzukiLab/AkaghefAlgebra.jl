struct RuleRegistrationError <: DiagramError
    reason::Symbol
    message::String
end
Base.showerror(io::IO, error::RuleRegistrationError) =
    print(io, "proof-rule registration failed [", error.reason, "]: ", error.message)

struct ProofRule
    id::Symbol
    lhs::TensorDiagram
    rhs::TensorDiagram
    kind::Symbol
    required_assumptions::Tuple{Vararg{Symbol}}
    fingerprint::String
    certificate::Any
end

struct RuleNumericCheck
    provider::Symbol
    applicable::Bool
    holds::Bool
    reason::Symbol
end

mutable struct ProofRuleRegistry
    rules::OrderedDict{Symbol,ProofRule}
    providers::Vector{AbstractHopfAlgProvider}
    numeric_checks::OrderedDict{Symbol,Vector{RuleNumericCheck}}
end

ProofRuleRegistry(; providers::Vector{<:AbstractHopfAlgProvider}=
    AbstractHopfAlgProvider[cyclic_group_algebra_provider(2), sweedler_h4_provider()]) =
    ProofRuleRegistry(OrderedDict{Symbol,ProofRule}(),
        AbstractHopfAlgProvider[providers...],
        OrderedDict{Symbol,Vector{RuleNumericCheck}}())

struct ProofStep
    rule_id::Symbol
    direction::Symbol
    location::DiagramMatch
    before_hash::String
    after_hash::String
end

struct ProofCertificate
    theorem::Symbol
    initial::TensorDiagram
    expected_final::TensorDiagram
    declared_assumptions::Tuple{Vararg{Symbol}}
    steps::Vector{ProofStep}
    metadata::Dict{String,Any}
end

ProofCertificate(theorem::Symbol, initial::TensorDiagram,
                 expected_final::TensorDiagram,
                 declared_assumptions::Tuple{Vararg{Symbol}},
                 steps::Vector{ProofStep}) =
    ProofCertificate(theorem, initial, expected_final,
        declared_assumptions, steps, Dict{String,Any}())

function with_certificate_metadata(proof::ProofCertificate; kwargs...)
    metadata = deepcopy(proof.metadata)
    for (key, value) in kwargs
        metadata[String(key)] = value
    end
    return ProofCertificate(proof.theorem, proof.initial, proof.expected_final,
        proof.declared_assumptions, proof.steps, metadata)
end

struct ReplayResult
    valid::Bool
    reason::Symbol
    message::String
    states::Vector{TensorDiagram}
    failed_step::Union{Nothing,Int}
end

mutable struct ProofBuilder
    theorem::Symbol
    initial::TensorDiagram
    current::TensorDiagram
    expected_final::TensorDiagram
    declared_assumptions::Tuple{Vararg{Symbol}}
    steps::Vector{ProofStep}
    states::Vector{TensorDiagram}
end

function ProofBuilder(theorem::Symbol, initial::TensorDiagram,
                      expected_final::TensorDiagram;
                      assumptions=Symbol[])
    ProofBuilder(theorem, clone_diagram(initial), clone_diagram(initial),
        clone_diagram(expected_final), Tuple(Symbol.(assumptions)), ProofStep[],
        TensorDiagram[clone_diagram(initial)])
end

certificate(builder::ProofBuilder) = ProofCertificate(builder.theorem,
    clone_diagram(builder.initial), clone_diagram(builder.expected_final),
    builder.declared_assumptions, copy(builder.steps))

function _rule_fingerprint(id::Symbol, lhs::TensorDiagram, rhs::TensorDiagram,
                           kind::Symbol, assumptions)
    payload = join((String(id), String(kind), diagram_equivalence_hash(lhs),
                    diagram_equivalence_hash(rhs), join(sort!(String.(collect(assumptions))), ",")),
                   "|")
    return bytes2hex(sha256(payload))
end

function _rule_equation(rule::ProofRule)
    DiagramEquation(rule.id, document(clone_diagram(rule.lhs)),
        document(clone_diagram(rule.rhs)); category=:proof_rule,
        formula="", source="proof rule numeric diagnostic")
end

function _provider_satisfies(registry::ProofRuleRegistry,
                             provider::AbstractHopfAlgProvider,
                             assumption::Symbol)
    haskey(registry.rules, assumption) || return false
    rule = registry.rules[assumption]
    rule.kind === :assumption || return false
    return evaluate_equation(_rule_equation(rule), provider).holds
end

function _numeric_checks(registry::ProofRuleRegistry, rule::ProofRule)
    reports = RuleNumericCheck[]
    for provider in registry.providers
        provider_name = basis_id(provider)
        applicable = all(assumption ->
            _provider_satisfies(registry, provider, assumption),
            rule.required_assumptions)
        if !applicable
            push!(reports, RuleNumericCheck(provider_name, false, false,
                :assumption_not_satisfied))
            continue
        end
        holds = try
            evaluate_equation(_rule_equation(rule), provider).holds
        catch
            false
        end
        push!(reports, RuleNumericCheck(provider_name, true, holds,
            holds ? :equal : :numeric_mismatch))
    end
    return reports
end

"""Run the exact provider gate used at registration without trusting the rule."""
function check_rule_registration(registry::ProofRuleRegistry, id::Symbol,
                                 lhs::TensorDiagram, rhs::TensorDiagram;
                                 assumptions=Symbol[])
    required = Tuple(Symbol.(assumptions))
    rule = ProofRule(id, clone_diagram(lhs), clone_diagram(rhs), :candidate,
        required, _rule_fingerprint(id, lhs, rhs, :candidate, required), nothing)
    reports = _numeric_checks(registry, rule)
    if any(report -> report.applicable && !report.holds, reports)
        failed = join(String(report.provider) for report in reports
                      if report.applicable && !report.holds, ", ")
        throw(RuleRegistrationError(:numeric_check_failed,
            "candidate $(id) differs on provider(s): $failed"))
    end
    return reports
end

"""
Rule kinds and what the kernel checks before trusting each one.

- `:base`, `:axiom`: primitive axioms, trusted by listing; `trusted_base` shows them.
- `:assumption`: a named hypothesis; every use must be declared.
- `:definition`: conservative; the left side is one generator of an operator that
  occurs in no earlier rule and not in its own right side.
- `:type_isomorphism`: two fresh operators declared mutually inverse.
- `:quotient_relation`: a coequalizer relation `L;π = R;π` for a projection π that
  no earlier rule mentions outside that projection's coequalizer relations;
  the raw sides are kept.
- `:quotient_definition`: `π;X = F` for a fresh X, admitted only with replayed
  certificates `L;F = R;F` for every relation of π.
- `:derived`: admitted only with a replayed certificate.
- `:unproved`: an asserted identity that is neither primitive nor conservative.
  It is debt: usable, but listed by `trusted_base` and pinned by a test.
"""
const RULE_KINDS = (:base, :axiom, :assumption, :definition, :type_isomorphism,
    :quotient_relation, :quotient_definition, :derived, :unproved)

_diagram_operators(diagram::TensorDiagram) =
    Set{Symbol}(v.operator for v in values(diagram.vertices))

function _operators_in_rules(registry::ProofRuleRegistry; exclude=())
    used = Set{Symbol}()
    for rule in values(registry.rules)
        rule.kind in exclude && continue
        union!(used, _diagram_operators(rule.lhs), _diagram_operators(rule.rhs))
    end
    used
end

"""`nothing` when `lhs = rhs` is a conservative definition in `registry`."""
function definition_violation(registry::ProofRuleRegistry, lhs::TensorDiagram,
                              rhs::TensorDiagram)
    length(lhs.vertices) == 1 ||
        return "definition left side must be exactly one generator"
    op = only(_diagram_operators(lhs))
    diagram_isomorphic(lhs, generator_diagram(op; registry=lhs.registry)) ||
        return "definition left side is not the bare generator $(op)"
    op in _diagram_operators(rhs) && return "$(op) occurs in its own definition"
    op in _operators_in_rules(registry) &&
        return "$(op) already occurs in an earlier rule"
    return nothing
end

function _type_isomorphism_violation(registry::ProofRuleRegistry, rule::ProofRule)
    inputs, outputs = diagram_boundary_objects(rule.rhs)
    inputs == outputs && diagram_isomorphic(rule.rhs, identity_diagram(inputs)) ||
        return "type isomorphism right side must be an ordered identity"
    ops = _diagram_operators(rule.lhs)
    length(ops) == 2 && length(rule.lhs.vertices) == 2 ||
        return "type isomorphism left side must compose two generators"
    generators = [generator_diagram(op; registry=rule.lhs.registry) for op in ops]
    is_composite = any(((1, 2), (2, 1))) do (i, j)
        diagram_boundary_objects(generators[i])[2] ==
            diagram_boundary_objects(generators[j])[1] || return false
        diagram_isomorphic(rule.lhs, compose_diagrams(generators[i], generators[j]))
    end
    is_composite || return "type isomorphism left side must be the ordered composition of its two generators"
    for other in values(registry.rules)
        overlap = intersect(ops, union(_diagram_operators(other.lhs),
                                       _diagram_operators(other.rhs)))
        isempty(overlap) && continue
        other.kind === :type_isomorphism &&
            _diagram_operators(other.lhs) == ops && continue
        return "$(join(collect(overlap), ",")) already occurs in $(other.id)"
    end
    return nothing
end

function _single_projection_violation(side::TensorDiagram, projection::Symbol)
    hits = [v for v in values(side.vertices) if v.operator === projection]
    length(hits) == 1 || return "each side must contain exactly one $(projection)"
    _, outputs = diagram_boundary_edges(side)
    order = local_leg_order(side, only(hits).id)
    [ref.edge for ref in order.outputs] == outputs ||
        return "$(projection) must produce the whole codomain"
    return nothing
end

function _quotient_relation_violation(registry::ProofRuleRegistry, rule::ProofRule)
    data = rule.certificate
    data isa NamedTuple && haskey(data, :projection) ||
        return "quotient relation lacks its projection and raw sides"
    for side in (rule.lhs, rule.rhs)
        violation = _single_projection_violation(side, data.projection)
        violation === nothing || return violation
    end
    for other in values(registry.rules)
        other.kind === :quotient_relation &&
            other.certificate.projection === data.projection && continue
        data.projection in union(_diagram_operators(other.lhs),
                                 _diagram_operators(other.rhs)) &&
            return "$(data.projection) already occurs outside its coequalizer relations"
    end
    return nothing
end

function _quotient_definition_violation(registry::ProofRuleRegistry, rule::ProofRule)
    data = rule.certificate
    data isa NamedTuple && haskey(data, :projection) &&
        haskey(data, :operator) && haskey(data, :well_definedness) ||
        return "quotient definition lacks projection, operator, or certificates"
    data.operator in _operators_in_rules(registry) &&
        return "$(data.operator) already occurs in an earlier rule"
    data.operator in _diagram_operators(rule.rhs) &&
        return "$(data.operator) occurs in its own definition"
    relations = [r for r in values(registry.rules) if r.kind === :quotient_relation &&
                 r.certificate.projection === data.projection]
    isempty(relations) && return "no quotient relation is registered for $(data.projection)"
    body = rule.rhs
    for relation in relations
        left = compose_diagrams(relation.certificate.raw_lhs, body)
        right = compose_diagrams(relation.certificate.raw_rhs, body)
        found = any(data.well_definedness) do proof
            proof isa ProofCertificate || return false
            endpoints = (diagram_isomorphic(proof.initial, left) &&
                         diagram_isomorphic(proof.expected_final, right)) ||
                        (diagram_isomorphic(proof.initial, right) &&
                         diagram_isomorphic(proof.expected_final, left))
            endpoints || return false
            Set(proof.declared_assumptions) ⊆ Set(rule.required_assumptions) ||
                return false
            replay_certificate(proof, registry).valid
        end
        found || return "no replayed well-definedness certificate for $(relation.id)"
    end
    return nothing
end

function _kind_violation(registry::ProofRuleRegistry, rule::ProofRule)
    rule.kind in RULE_KINDS || return "unknown rule kind $(rule.kind)"
    rule.kind === :definition && return definition_violation(registry, rule.lhs, rule.rhs)
    rule.kind === :type_isomorphism && return _type_isomorphism_violation(registry, rule)
    rule.kind === :quotient_relation && return _quotient_relation_violation(registry, rule)
    rule.kind === :quotient_definition &&
        return _quotient_definition_violation(registry, rule)
    rule.kind === :derived && !(rule.certificate isa ProofCertificate) &&
        return "derived rule has no certificate"
    return nothing
end

function _insert_checked_rule!(registry::ProofRuleRegistry, rule::ProofRule;
                               reject_numeric_failure::Bool=true)
    haskey(registry.rules, rule.id) && throw(RuleRegistrationError(
        :duplicate_rule, "rule $(rule.id) is already registered"))
    assert_valid(rule.lhs)
    assert_valid(rule.rhs)
    violation = _kind_violation(registry, rule)
    violation === nothing || throw(RuleRegistrationError(:kind_check_failed,
        "rule $(rule.id) is not a valid $(rule.kind): $(violation)"))
    diagram_arity(rule.lhs) == diagram_arity(rule.rhs) ||
        throw(RuleRegistrationError(:boundary_mismatch,
            "rule sides have different ordered boundary arities"))
    diagram_boundary_objects(rule.lhs) == diagram_boundary_objects(rule.rhs) ||
        throw(RuleRegistrationError(:boundary_object_mismatch,
            "rule sides have different ordered boundary objects"))
    reports = _numeric_checks(registry, rule)
    if reject_numeric_failure && any(report -> report.applicable && !report.holds, reports)
        failed = join(String(report.provider) for report in reports
                      if report.applicable && !report.holds, ", ")
        throw(RuleRegistrationError(:numeric_check_failed,
            "rule $(rule.id) differs on provider(s): $failed"))
    end
    registry.rules[rule.id] = rule
    registry.numeric_checks[rule.id] = reports
    return rule
end

function register_hopf_axioms!(registry::ProofRuleRegistry;
                               suite::AxiomSuite=full_hopf_axioms())
    for equation in values(suite.equations)
        lhs = clone_diagram(equation.lhs.diagram)
        rhs = clone_diagram(equation.rhs.diagram)
        assumptions = ()
        rule = ProofRule(equation.name, lhs, rhs, :base, assumptions,
            _rule_fingerprint(equation.name, lhs, rhs, :base, assumptions), nothing)
        _insert_checked_rule!(registry, rule)
    end
    return registry
end

function register_assumption!(registry::ProofRuleRegistry, id::Symbol,
                              lhs::TensorDiagram, rhs::TensorDiagram)
    assumptions = (id,)
    rule = ProofRule(id, clone_diagram(lhs), clone_diagram(rhs), :assumption,
        assumptions, _rule_fingerprint(id, lhs, rhs, :assumption, assumptions), nothing)
    # Assumptions are intentionally allowed to fail on diagnostic providers.
    return _insert_checked_rule!(registry, rule; reject_numeric_failure=false)
end

"""
Register an asserted equation under its honest kind.

`role=:auto` registers a conservative definition as `:definition` and anything
else as `:unproved`. Primitive axioms need `role=:axiom`; coequalizer relations
need `register_quotient_relation!`.
"""
function register_declared_equation!(registry::ProofRuleRegistry, id::Symbol,
                                     lhs::TensorDiagram, rhs::TensorDiagram;
                                     assumptions=(), role::Symbol=:auto,
                                     reject_numeric_failure::Bool=false)
    required = Tuple(Symbol.(assumptions))
    kind = role === :auto ?
        (definition_violation(registry, lhs, rhs) === nothing ? :definition : :unproved) :
        role
    kind in (:definition, :unproved, :axiom, :type_isomorphism) || throw(ArgumentError(
        "register_declared_equation! cannot register kind $(kind)"))
    rule = ProofRule(id, clone_diagram(lhs), clone_diagram(rhs), kind, required,
        _rule_fingerprint(id, lhs, rhs, kind, required), nothing)
    return _insert_checked_rule!(registry, rule;
        reject_numeric_failure=reject_numeric_failure)
end

"""Register `raw_lhs;π = raw_rhs;π` for the coequalizer projection `π`."""
function register_quotient_relation!(registry::ProofRuleRegistry, id::Symbol,
                                     projection::Symbol, raw_lhs::TensorDiagram,
                                     raw_rhs::TensorDiagram;
                                     assumptions=())
    required = Tuple(Symbol.(assumptions))
    pi = generator_diagram(projection; registry=raw_lhs.registry)
    lhs = compose_diagrams(raw_lhs, pi)
    rhs = compose_diagrams(raw_rhs, pi)
    data = (projection=projection, raw_lhs=clone_diagram(raw_lhs),
            raw_rhs=clone_diagram(raw_rhs))
    rule = ProofRule(id, lhs, rhs, :quotient_relation, required,
        _rule_fingerprint(id, lhs, rhs, :quotient_relation, required), data)
    return _insert_checked_rule!(registry, rule; reject_numeric_failure=false)
end

"""
Define `X` on a quotient by `π;X = body`.

Admitted only when, for every registered relation `L;π = R;π`, one of
`well_definedness` replays `L;body = R;body`.
"""
function register_quotient_definition!(registry::ProofRuleRegistry, id::Symbol,
                                       projection::Symbol, operator::Symbol,
                                       body::TensorDiagram,
                                       well_definedness::Vector{ProofCertificate};
                                       assumptions=())
    required = Tuple(Symbol.(assumptions))
    lhs = compose_diagrams(generator_diagram(projection; registry=body.registry),
        generator_diagram(operator; registry=body.registry))
    data = (projection=projection, operator=operator,
            well_definedness=copy(well_definedness))
    rule = ProofRule(id, lhs, clone_diagram(body), :quotient_definition, required,
        _rule_fingerprint(id, lhs, body, :quotient_definition, required), data)
    return _insert_checked_rule!(registry, rule; reject_numeric_failure=false)
end

"""Every rule the kernel trusts without a replayed certificate, in registration order."""
trusted_base(registry::ProofRuleRegistry) =
    [(id=rule.id, kind=rule.kind, assumptions=rule.required_assumptions)
     for rule in values(registry.rules) if rule.kind !== :derived]

"""Asserted identities that are neither primitive nor conservative."""
unproved_rules(registry::ProofRuleRegistry) =
    [rule.id for rule in values(registry.rules) if rule.kind === :unproved]

"""
Rules a certificate depends on, transitively through derived rules.

Returns the set of non-derived rule ids reached; `:unproved` members mean the
theorem is conditional on asserted debt.
"""
function certificate_foundation(proof::ProofCertificate, registry::ProofRuleRegistry;
                                _seen::Set{Symbol}=Set{Symbol}(),
                                _active::Set{Symbol}=Set{Symbol}())
    base = Set{Symbol}()
    for step in proof.steps
        step.rule_id in _active && throw(RuleRegistrationError(
            :derived_certificate_cycle, "derived rule dependency cycle at $(step.rule_id)"))
        step.rule_id in _seen && continue
        haskey(registry.rules, step.rule_id) || throw(RuleRegistrationError(
            :unknown_rule, "unregistered rule $(step.rule_id) in certificate foundation"))
        rule = registry.rules[step.rule_id]
        if rule.kind === :derived
            push!(_active, rule.id)
            union!(base, certificate_foundation(rule.certificate, registry;
                _seen=_seen, _active=_active))
            delete!(_active, rule.id)
        else
            push!(base, rule.id)
        end
        push!(_seen, step.rule_id)
    end
    base
end

function _failure(reason, message, states=TensorDiagram[], step=nothing)
    ReplayResult(false, reason, String(message), states, step)
end

function _rule_sides(rule::ProofRule, direction::Symbol)
    direction === :forward && return rule.lhs, rule.rhs
    direction === :reverse && return rule.rhs, rule.lhs
    throw(ArgumentError("rewrite direction must be :forward or :reverse"))
end

# `validated` holds the derived rules already replayed during the current
# top-level replay. The registry and the rules are not modified during one
# replay, so a rule that has passed once need not be replayed again for each
# later step that uses it; without this, nested derived rules were replayed
# once per use, multiplied along the dependency chain.
function _check_derived_rule(registry::ProofRuleRegistry, rule::ProofRule,
                             active::Set{Symbol},
                             validated::Set{Symbol}=Set{Symbol}())
    rule.kind === :derived || return ReplayResult(true, :not_derived, "", TensorDiagram[], nothing)
    rule.id in validated && return ReplayResult(true, :replayed,
        "derived rule $(rule.id) already replayed", TensorDiagram[], nothing)
    rule.id in active && return _failure(:derived_certificate_cycle,
        "derived rule dependency cycle at $(rule.id)")
    rule.certificate isa ProofCertificate || return _failure(
        :derived_certificate_missing, "derived rule $(rule.id) has no certificate")
    # TensorDiagram and the certificate's steps are mutable. Replaying a
    # formerly registered proof alone does not establish the equation currently
    # stored in the rule: its endpoints must still be that exact equation.
    same_endpoint(a, b) = semantic_dict(a) == semantic_dict(b) || diagram_isomorphic(a, b)
    same_endpoint(rule.lhs, rule.certificate.initial) &&
        same_endpoint(rule.rhs, rule.certificate.expected_final) ||
        return _failure(:certificate_endpoint_mismatch,
            "derived rule $(rule.id) differs from its certificate endpoints")
    Set(rule.required_assumptions) == Set(rule.certificate.declared_assumptions) ||
        return _failure(:assumption_metadata_mismatch,
            "derived rule $(rule.id) differs from its certificate assumptions")
    next_active = copy(active)
    push!(next_active, rule.id)
    result = replay_certificate(rule.certificate, registry;
        _active=next_active, _validated=validated)
    result.valid && push!(validated, rule.id)
    return result
end

function replay_certificate(proof::ProofCertificate, registry::ProofRuleRegistry;
                            _active::Set{Symbol}=Set{Symbol}(),
                            _validated::Set{Symbol}=Set{Symbol}())
    current = clone_diagram(proof.initial)
    states = TensorDiagram[clone_diagram(current)]
    declared = Set(proof.declared_assumptions)
    for (index, step) in enumerate(proof.steps)
        haskey(registry.rules, step.rule_id) || return _failure(:unknown_rule,
            "step $index names unregistered rule $(step.rule_id)", states, index)
        rule = registry.rules[step.rule_id]
        all(assumption -> assumption in declared, rule.required_assumptions) ||
            return _failure(:undeclared_assumption,
                "step $index uses $(rule.id) without declaring $(rule.required_assumptions)",
                states, index)
        if rule.kind === :derived
            validation = _check_derived_rule(registry, rule, _active, _validated)
            validation.valid || return _failure(validation.reason,
                "step $index uses an invalid derived rule: $(validation.message)", states, index)
        end
        diagram_equivalence_hash(current) == step.before_hash ||
            return _failure(:before_hash_mismatch,
                "step $index before-state digest differs", states, index)
        lhs, rhs = try
            _rule_sides(rule, step.direction)
        catch error
            return _failure(:invalid_direction, sprint(showerror, error), states, index)
        end
        ok, match_reason = validate_match(lhs, current, step.location)
        if !ok
            reason = match_reason === :interface_map_mismatch ? :wrong_interface : :wrong_location
            return _failure(reason,
                "step $index occurrence check failed: $(match_reason)", states, index)
        end
        next = try
            rewrite_diagram(current, lhs, rhs, step.location)
        catch error
            return _failure(:malformed_result, sprint(showerror, error), states, index)
        end
        diagram_equivalence_hash(next) == step.after_hash ||
            return _failure(:after_hash_mismatch,
                "step $index after-state digest differs", states, index)
        current = next
        push!(states, clone_diagram(current))
    end
    diagram_isomorphic(current, proof.expected_final) || return _failure(
        :endpoint_mismatch, "replayed final diagram differs from the certificate endpoint",
        states, isempty(proof.steps) ? nothing : length(proof.steps))
    return ReplayResult(true, :replayed, "certificate replayed", states, nothing)
end

function apply_rule!(builder::ProofBuilder, registry::ProofRuleRegistry,
                     rule_id::Symbol, direction::Symbol, match::DiagramMatch)
    haskey(registry.rules, rule_id) || throw(KeyError(rule_id))
    rule = registry.rules[rule_id]
    all(assumption -> assumption in builder.declared_assumptions,
        rule.required_assumptions) || throw(ArgumentError(
            "rule $(rule_id) needs an undeclared assumption"))
    lhs, rhs = _rule_sides(rule, direction)
    before_hash = diagram_equivalence_hash(builder.current)
    next = rewrite_diagram(builder.current, lhs, rhs, match)
    after_hash = diagram_equivalence_hash(next)
    push!(builder.steps, ProofStep(rule_id, direction, match, before_hash, after_hash))
    builder.current = next
    push!(builder.states, clone_diagram(next))
    return builder
end

"""Apply the unique occurrence producing a requested isomorphism class."""
function apply_rule_to_target!(builder::ProofBuilder, registry::ProofRuleRegistry,
                               rule_id::Symbol, direction::Symbol,
                               target::TensorDiagram)
    rule = registry.rules[rule_id]
    lhs, rhs = _rule_sides(rule, direction)
    candidates = Tuple{DiagramMatch,TensorDiagram}[]
    for match in find_matches(lhs, builder.current)
        next = rewrite_diagram(builder.current, lhs, rhs, match)
        diagram_isomorphic(next, target) && push!(candidates, (match, next))
    end
    length(candidates) == 1 || throw(ArgumentError(
        "expected one $(rule_id)/$(direction) occurrence reaching target; found $(length(candidates))"))
    apply_rule!(builder, registry, rule_id, direction, only(candidates)[1])
end

function register_derived_rule!(registry::ProofRuleRegistry, id::Symbol,
                                lhs::TensorDiagram, rhs::TensorDiagram,
                                proof::ProofCertificate;
                                assumptions=proof.declared_assumptions)
    declared = Tuple(Symbol.(assumptions))
    Set(proof.declared_assumptions) == Set(declared) || throw(RuleRegistrationError(
        :assumption_metadata_mismatch,
        "derived rule assumptions differ from its certificate"))
    diagram_isomorphic(proof.initial, lhs) || throw(RuleRegistrationError(
        :certificate_endpoint_mismatch, "certificate initial diagram differs from rule lhs"))
    diagram_isomorphic(proof.expected_final, rhs) || throw(RuleRegistrationError(
        :certificate_endpoint_mismatch, "certificate final diagram differs from rule rhs"))
    replay = replay_certificate(proof, registry)
    replay.valid || throw(RuleRegistrationError(:certificate_replay_failed,
        "$(replay.reason): $(replay.message)"))
    used_assumptions = Set{Symbol}()
    for step in proof.steps
        union!(used_assumptions, registry.rules[step.rule_id].required_assumptions)
    end
    used_assumptions ⊆ Set(declared) || throw(RuleRegistrationError(
        :assumption_metadata_mismatch, "certificate uses an unlisted assumption"))
    rule = ProofRule(id, clone_diagram(lhs), clone_diagram(rhs), :derived,
        declared, _rule_fingerprint(id, lhs, rhs, :derived, declared), proof)
    return _insert_checked_rule!(registry, rule)
end

function _proof_diagram_dict(diagram::TensorDiagram)
    return semantic_dict(diagram)
end

function _dict_metadata(value)
    value isa AbstractDict || return Dict{String,Any}()
    return Dict{String,Any}(string(k) => v for (k, v) in pairs(value))
end

function _proof_diagram_from_dict(raw)
    raw["schema"] == "hopf-diagram-as-code/tensor-ir/1" ||
        throw(ArgumentError("unsupported TensorDiagram schema"))
    registry = OperatorRegistry()
    for operator in raw["operators"]
        register!(registry, OperatorSpec(Symbol(String(operator["name"])),
            Int(operator["nin"]), Int(operator["nout"]);
            input_objects=Symbol.(String.(collect(get(operator, "input_objects",
                fill("U", Int(operator["nin"])))))),
            output_objects=Symbol.(String.(collect(get(operator, "output_objects",
                fill("U", Int(operator["nout"])))))),
            component_symbol=String(operator["component_symbol"]),
            leg_order_policy=Symbol(String(operator["leg_order_policy"]))))
    end
    boundaries_raw = collect(raw["boundaries"])
    diagram = new_diagram(Symbol(String(raw["id"])); registry=registry,
        outer_boundary=false, metadata=_dict_metadata(raw["metadata"]))
    for boundary_raw in boundaries_raw
        add_boundary!(diagram, Symbol(String(boundary_raw["id"]));
            metadata=_dict_metadata(boundary_raw["metadata"]))
    end
    for vertex_raw in raw["vertices"]
        add_vertex!(diagram, Symbol(String(vertex_raw["id"])),
            Symbol(String(vertex_raw["operator"]));
            metadata=_dict_metadata(vertex_raw["metadata"]))
    end
    for edge_raw in raw["edges"]
        add_edge!(diagram, Symbol(String(edge_raw["id"])),
            _owner_from_string(String(edge_raw["from"])),
            _owner_from_string(String(edge_raw["to"]));
            object=Symbol(String(get(edge_raw, "object", "U"))),
            metadata=_dict_metadata(edge_raw["metadata"]))
    end
    for vertex_raw in raw["vertices"]
        set_cyclic_incidence!(diagram, Symbol(String(vertex_raw["id"])),
            parse_edge_end.(String.(collect(vertex_raw["cyclic_incidence"]))))
    end
    for boundary_raw in boundaries_raw
        set_boundary_cycle!(diagram, Symbol(String(boundary_raw["id"])),
            parse_edge_end.(String.(collect(boundary_raw["cyclic_incidence"]))))
    end
    return assert_valid(diagram)
end

function _match_dict(match::DiagramMatch)
    Dict(
        "vertices" => Dict(String(k) => String(v) for (k, v) in match.vertex_map),
        "edges" => Dict(String(k) => String(v) for (k, v) in match.edge_map),
        "interface" => [Dict("pattern" => edge_end_string(binding.pattern_end),
                             "host" => edge_end_string(binding.host_end))
                        for binding in match.interface_map],
    )
end

function _match_from_dict(raw)
    DiagramMatch(
        Dict(Symbol(String(k)) => Symbol(String(v)) for (k, v) in pairs(raw["vertices"])),
        Dict(Symbol(String(k)) => Symbol(String(v)) for (k, v) in pairs(raw["edges"])),
        [InterfaceBinding(parse_edge_end(String(item["pattern"])),
                          parse_edge_end(String(item["host"])))
         for item in raw["interface"]],
    )
end

function certificate_dict(proof::ProofCertificate)
    Dict(
        "schema" => "hopf-diagram-proof/1",
        "theorem" => String(proof.theorem),
        "initial" => _proof_diagram_dict(proof.initial),
        "expected_final" => _proof_diagram_dict(proof.expected_final),
        "declared_assumptions" => String.(proof.declared_assumptions),
        "metadata" => proof.metadata,
        "steps" => [Dict(
            "rule" => String(step.rule_id),
            "direction" => String(step.direction),
            "location" => _match_dict(step.location),
            "before_hash" => step.before_hash,
            "after_hash" => step.after_hash,
        ) for step in proof.steps],
    )
end

certificate_json(proof::ProofCertificate) = JSON3.write(certificate_dict(proof))

function certificate_from_dict(raw)
    raw["schema"] == "hopf-diagram-proof/1" || throw(ArgumentError(
        "unsupported proof-certificate schema"))
    steps = ProofStep[]
    for item in raw["steps"]
        push!(steps, ProofStep(Symbol(String(item["rule"])),
            Symbol(String(item["direction"])), _match_from_dict(item["location"]),
            String(item["before_hash"]), String(item["after_hash"])))
    end
    metadata = haskey(raw, "metadata") ?
        Dict{String,Any}(String(k) => v for (k, v) in pairs(raw["metadata"])) :
        Dict{String,Any}()
    return ProofCertificate(Symbol(String(raw["theorem"])),
        _proof_diagram_from_dict(raw["initial"]),
        _proof_diagram_from_dict(raw["expected_final"]),
        Tuple(Symbol.(String.(collect(raw["declared_assumptions"])))), steps,
        metadata)
end

certificate_from_json(text::AbstractString) =
    certificate_from_dict(JSON3.read(text))

function save_certificate_json(path::AbstractString, proof::ProofCertificate)
    mkpath(dirname(abspath(path)))
    open(path, "w") do io
        JSON3.pretty(io, certificate_dict(proof))
        write(io, '\n')
    end
    return abspath(path)
end

load_certificate_json(path::AbstractString) =
    certificate_from_json(read(path, String))
