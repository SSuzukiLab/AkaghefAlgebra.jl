# Symbolic attacks only: every local registry has no finite providers.
# Standalone: julia --startup-file=no --pkgimages=no --project=... -e
# 'using Test, LinearAlgebra, HopfDiagramAsCode; include(".../test_kernel_adversarial.jl")'
module KernelAdversarialTests
using Test, HopfDiagramAsCode, JSON3
const H = HopfDiagramAsCode
const C = compose_diagrams
const T = tensor_diagrams
const G = generator_diagram
const I = identity_diagram
empty_registry() = ProofRuleRegistry(providers=AbstractHopfAlgProvider[])
function ops()
    r = H.standard_hopf_registry()
    for (name, inputs, outputs) in (
        (:F, [:U], [:U]), (:G, [:U], [:U]),
        (:B, [:U,:U], [:U,:U]), (:C, [:U,:U], [:U,:U]),
        (:Pi, [:U], [:Q]), (:PiOther, [:Q], [:R]),
        (:Desc, [:Q], [:Q]), (:EvalTest, [:U,:U], Symbol[]),
        (:CoevTest, Symbol[], [:U,:U]))
        H.register!(r, OperatorSpec(name, length(inputs), length(outputs);
            input_objects=inputs, output_objects=outputs, leg_order_policy=:explicit_ports))
    end
    r
end
function step_proof(r, id, lhs, rhs; assumptions=(), direction=:forward)
    b = ProofBuilder(:attack_fixture, lhs, rhs; assumptions=assumptions)
    apply_rule_to_target!(b, r, id, direction, rhs)
    certificate(b)
end
alter(p; initial=p.initial, final=p.expected_final, assumptions=p.declared_assumptions,
      steps=p.steps) = ProofCertificate(p.theorem, initial, final, assumptions, steps)
alter(s::ProofStep; rule=s.rule_id, direction=s.direction, location=s.location,
      before=s.before_hash, after=s.after_hash) =
    ProofStep(rule, direction, location, before, after)
function replace_first(p; kwargs...)
    alter(p; steps=vcat([alter(first(p.steps); kwargs...)], p.steps[2:end]))
end

@testset "adversarial symbolic kernel" begin
@testset "ordered boundaries and hashes" begin
    swap = permutation_diagram([2,1])
    for (a,b) in ((G(:M), C(swap,G(:M))),
                  (G(:Delta), C(G(:Delta),swap)),
                  (G(:B;registry=ops()), C(G(:B;registry=ops()),swap)),
                  (I(2),swap))
        @test !diagram_isomorphic(a,b)
        @test diagram_equivalence_hash(a) != diagram_equivalence_hash(b)
        @test !replay_certificate(ProofCertificate(:false_equation, a,b,(),ProofStep[]),
                                 empty_registry()).valid
    end
    # Two legitimate rewrites followed by a swapped endpoint.
    r = empty_registry(); register_hopf_axioms!(r)
    unit = r.rules[:left_unit]
    start = T(unit.lhs,unit.lhs)
    b = ProofBuilder(:two_steps,start,I(2))
    for _ in 1:2
        apply_rule!(b,r,:left_unit,:forward,first(find_matches(unit.lhs,b.current)))
    end
    p = certificate(b)
    @test replay_certificate(p,r).valid
    @test replay_certificate(alter(p; final=swap),r).reason == :endpoint_mismatch
    @test replay_certificate(alter(p; steps=reverse(p.steps)),r).reason == :before_hash_mismatch
end

@testset "closed components and context" begin
    r = empty_registry(); register_hopf_axioms!(r)
    unit = r.rules[:left_unit]
    scalar = C(G(:CoevTest;registry=ops()),G(:EvalTest;registry=ops()))
    @test diagram_arity(scalar) == (0,0)
    for n in 1:2
        host = T(unit.lhs,ntuple(_ -> scalar,n)...)
        target = T(I(1),ntuple(_ -> scalar,n)...)
        reduced = rewrite_diagram(host,unit.lhs,unit.rhs,only(find_matches(unit.lhs,host)))
        @test diagram_isomorphic(reduced,target)
        @test !diagram_isomorphic(reduced,I(1))
        @test diagram_equivalence_hash(reduced) != diagram_equivalence_hash(I(1))
        @test length(reduced.vertices) == 2n
    end
    @test !diagram_isomorphic(T(I(1),scalar),T(I(1),scalar,scalar))
    @test diagram_equivalence_hash(T(I(1),scalar)) !=
          diagram_equivalence_hash(T(I(1),scalar,scalar))
    trace_s=H.new_diagram(:trace_s;outer_boundary=false)
    H.add_vertex!(trace_s,:s,:S)
    H.add_edge!(trace_s,:loop,H.vertex_owner(:s),H.vertex_owner(:s))
    H.set_cyclic_incidence!(trace_s,:s,[H.to_end(:loop),H.from_end(:loop)])
    @test isempty(validate_diagram(trace_s))
    host=T(unit.lhs,trace_s)
    reduced=rewrite_diagram(host,unit.lhs,unit.rhs,only(find_matches(unit.lhs,host)))
    @test diagram_isomorphic(reduced,T(I(1),trace_s))
    @test !diagram_isomorphic(reduced,I(1))
    @test diagram_equivalence_hash(reduced) != diagram_equivalence_hash(I(1))
    # A genuinely vertexless circle has no representation in this IR (each
    # endpoint must have an owner). An orphan edge must fail validation/hash.
    orphan = I(0)
    orphan.edges[:loop] = H.DirectedEdge(:loop,H.boundary_owner(),H.boundary_owner())
    @test !isempty(validate_diagram(orphan))
    @test_throws H.DiagramError diagram_equivalence_hash(orphan)
    @test !diagram_isomorphic(I(0),orphan)
end

@testset "partial maps cannot delete or permute context" begin
    r = empty_registry(); register_hopf_axioms!(r)
    unit = r.rules[:left_unit]
    host = C(T(unit.lhs,G(:S)),G(:M))
    target = C(T(I(1),G(:S)),G(:M))
    m = only(find_matches(unit.lhs,host))
    @test diagram_isomorphic(rewrite_diagram(host,unit.lhs,unit.rhs,m),target)
    @test !diagram_isomorphic(target,C(T(G(:S),I(1)),G(:M)))
    missing = copy(m.edge_map); delete!(missing,first(keys(missing)))
    extra = copy(m.edge_map); extra[:outside] = first(keys(host.edges))
    for edge_map in (missing,extra,Dict(k=>first(values(m.edge_map)) for k in keys(m.edge_map)))
        bad = DiagramMatch(copy(m.vertex_map),edge_map,copy(m.interface_map))
        @test !H.validate_match(unit.lhs,host,bad)[1]
        @test_throws ArgumentError rewrite_diagram(host,unit.lhs,unit.rhs,bad)
    end
    # Reinsert a two-input operator with unequal symbolic inputs. Interface
    # order is part of the occurrence, never a free permutation.
    host2 = C(T(G(:S),I(1)),G(:M))
    mm = only(find_matches(G(:M),host2))
    bindings = copy(mm.interface_map); bindings[1],bindings[2] = bindings[2],bindings[1]
    bad = DiagramMatch(mm.vertex_map,mm.edge_map,bindings)
    @test H.validate_match(G(:M),host2,bad) == (false,:interface_map_mismatch)
    @test_throws ArgumentError rewrite_diagram(host2,G(:M),G(:M),bad)
    @test diagram_isomorphic(rewrite_diagram(host2,G(:M),G(:M),mm),host2)
end

@testset "replay tampering and derived dependency cycles" begin
    r = empty_registry(); register_hopf_axioms!(r)
    unit = r.rules[:left_unit]
    p = step_proof(r,:left_unit,unit.lhs,unit.rhs)
    @test replay_certificate(p,r).valid
    for (mutant,reason) in (
        (replace_first(p; rule=:unknown),:unknown_rule),
        (replace_first(p; direction=:reverse),:wrong_location),
        (replace_first(p; direction=:sideways),:invalid_direction),
        (replace_first(p; before="forged"),:before_hash_mismatch),
        (replace_first(p; after="forged"),:after_hash_mismatch),
        (alter(p; final=G(:S)),:endpoint_mismatch))
        @test replay_certificate(mutant,r).reason == reason
    end
    moved = deepcopy(first(p.steps).location)
    moved.edge_map[first(keys(moved.edge_map))] = :absent
    @test replay_certificate(replace_first(p;location=moved),r).reason == :wrong_location
    raw=JSON3.read(certificate_json(p),Dict{String,Any})
    raw["steps"][1]["after_hash"]="edited JSON"
    @test replay_certificate(H.certificate_from_dict(raw),r).reason == :after_hash_mismatch
    duplicated=JSON3.read(certificate_json(p),Dict{String,Any})
    push!(duplicated["initial"]["vertices"],deepcopy(first(duplicated["initial"]["vertices"])))
    @test_throws ArgumentError H.certificate_from_dict(duplicated)
    @test_throws RuleRegistrationError register_derived_rule!(r,:self,
        p.initial,p.expected_final,replace_first(p;rule=:self))
    register_derived_rule!(r,:d1,p.initial,p.expected_final,p)
    p2 = step_proof(r,:d1,p.initial,p.expected_final)
    register_derived_rule!(r,:d2,p.initial,p.expected_final,p2)
    @test_throws RuleRegistrationError register_derived_rule!(r,:d2,
        p.initial,p.expected_final,p2)
    # Deliberately mutate the public certificate graph; never manufacture a rule.
    r.rules[:d1].certificate.steps[1] = alter(first(p.steps);rule=:d2)
    caller = step_proof(r,:d2,p.initial,p.expected_final)
    @test replay_certificate(caller,r).reason == :derived_certificate_cycle
    @test_throws RuleRegistrationError H.certificate_foundation(caller,r)

    # Registered diagrams are mutable: editing the public rhs must not turn
    # reflexivity into a proof of S=id. The nested proof still proves id=id.
    r=empty_registry()
    refl=ProofCertificate(:refl,I(1),I(1),(),ProofStep[])
    register_derived_rule!(r,:refl,I(1),I(1),refl)
    damaged=r.rules[:refl].rhs; forged=G(:S)
    for field in (:vertices,:edges,:boundaries)
        setfield!(damaged,field,deepcopy(getfield(forged,field)))
    end
    attack=step_proof(r,:refl,I(1),G(:S))
    @test !replay_certificate(attack,r).valid
    @test_throws RuleRegistrationError register_derived_rule!(r,:false_antipode,
        I(1),G(:S),attack)
end

@testset "assumptions remain transitive" begin
    r = empty_registry()
    ss, idu = C(G(:S),G(:S)),I(1)
    register_assumption!(r,:involutory_U,ss,idu)
    p = step_proof(r,:involutory_U,ss,idu;assumptions=(:involutory_U,))
    @test_throws RuleRegistrationError register_derived_rule!(r,:hidden,ss,idu,p;assumptions=())
    for id in (:d1,:d2,:d3)
        register_derived_rule!(r,id,ss,idu,p)
        p = step_proof(r,id,ss,idu;assumptions=(:involutory_U,))
        @test replay_certificate(p,r).valid
        @test replay_certificate(alter(p;assumptions=()),r).reason == :undeclared_assumption
        @test H.certificate_foundation(p,r) == Set([:involutory_U])
        @test_throws RuleRegistrationError register_derived_rule!(r,Symbol(id,:_hidden),
            ss,idu,alter(p;assumptions=()))
    end
end

@testset "conservative definitions and honest kind checks" begin
    op = ops(); f=G(:F;registry=op); g=G(:G;registry=op)
    r = empty_registry()
    register_declared_equation!(r,:f,f,g;role=:definition)
    @test_throws RuleRegistrationError register_declared_equation!(r,:circular,g,f;role=:definition)
    @test_throws RuleRegistrationError register_declared_equation!(r,:second,f,I(1);role=:definition)
    @test_throws RuleRegistrationError register_declared_equation!(r,:prior,g,I(1);role=:definition)
    @test_throws RuleRegistrationError register_declared_equation!(empty_registry(),:self,f,f;role=:definition)
    @test_throws RuleRegistrationError register_declared_equation!(r,:reuse,C(f,g),I(1);role=:type_isomorphism)
    b=G(:B;registry=op); c=G(:C;registry=op); swap=permutation_diagram([2,1])
    # Permutations are not identities. Two generators in parallel are not an
    # inverse pair. A second, inconsistent inverse equation cannot be admitted.
    @test_throws RuleRegistrationError register_declared_equation!(empty_registry(),:not_id,
        C(b,c),swap;role=:type_isomorphism)
    @test_throws RuleRegistrationError register_declared_equation!(empty_registry(),:parallel,
        T(f,g),I(2);role=:type_isomorphism)
    r = empty_registry()
    register_declared_equation!(r,:inverse,C(b,c),I(2);role=:type_isomorphism)
    register_declared_equation!(r,:inverse_other,C(c,b),I(2);role=:type_isomorphism)
    @test_throws RuleRegistrationError register_declared_equation!(r,:smuggled,
        C(b,swap,c),I(2);role=:type_isomorphism)
    # The two accepted equations imply no raw-wire permutation.
    @test !replay_certificate(ProofCertificate(:swap,I(2),swap,(),ProofStep[]),r).valid
end

@testset "quotient relations and descent" begin
    op=ops(); pi=G(:Pi;registry=op); f=G(:F;registry=op)
    r=empty_registry()
    register_assumption!(r,:pi_used,pi,pi)
    @test_throws RuleRegistrationError register_quotient_relation!(r,:late,:Pi,G(:S;registry=op),I(1))
    r=empty_registry()
    register_quotient_relation!(r,:other,:PiOther,pi,pi)
    @test_throws RuleRegistrationError register_quotient_relation!(r,:late,:Pi,G(:S;registry=op),I(1))

    r=empty_registry(); s=G(:S;registry=op)
    rel=register_quotient_relation!(r,:balance,:Pi,s,I(1))
    @test rel.kind == :quotient_relation
    @test isempty(find_matches(rel.lhs,s))
    @test isempty(find_matches(rel.rhs,s))
    @test isempty(find_matches(rel.lhs,I(1)))
    @test isempty(find_matches(rel.rhs,I(1)))
    @test !replay_certificate(ProofCertificate(:raw,s,I(1),(),ProofStep[]),r).valid
    wd=step_proof(r,:balance,rel.lhs,rel.rhs)
    @test replay_certificate(wd,r).valid
    wrong=ProofCertificate(:wrong,pi,pi,(),ProofStep[])
    @test_throws RuleRegistrationError register_quotient_definition!(r,:bad,:Pi,:Desc,pi,[wrong])
    @test_throws RuleRegistrationError register_quotient_definition!(r,:extra,:Pi,:Desc,pi,
        [alter(wd;assumptions=(:involutory_U,))])
    desc=register_quotient_definition!(r,:descent,:Pi,:Desc,pi,[wd])
    @test desc.kind == :quotient_definition
    tail=G(:Desc;registry=op)
    p=step_proof(r,:balance,C(s,pi,tail),C(pi,tail))
    @test replay_certificate(p,r).valid
    # Exhaust all possible first steps on either raw representative. Neither
    # side of any registered rule matches; thus no nonempty sequence can start.
    for rule in values(r.rules), pattern in (rule.lhs,rule.rhs), raw in (s,I(1))
        @test isempty(find_matches(pattern,raw))
    end
    # Every coequalizer relation needs its own well-definedness evidence.
    r2=empty_registry()
    register_quotient_relation!(r2,:balance,:Pi,s,I(1))
    register_quotient_relation!(r2,:balance2,:Pi,f,I(1))
    @test_throws RuleRegistrationError register_quotient_definition!(r2,:missing,:Pi,:Desc,pi,[wd])
end

@testset "object names never collapse to arities" begin
    for (a,b) in ((I([:U]),I([:A])),
                  (I([:Hreg]),I([Symbol("A⊗U")])),
                  (I([:Hreg]),I([:A,:U])))
        @test !diagram_isomorphic(a,b)
        @test isempty(find_matches(a,b))
        @test diagram_equivalence_hash(a) != diagram_equivalence_hash(b)
        @test !replay_certificate(ProofCertificate(:wrong_type,a,b,(),ProofStep[]),empty_registry()).valid
    end
    @test_throws ArgumentError C(I([:U]),I([:A]))
    @test_throws RuleRegistrationError register_assumption!(empty_registry(),:ill_typed,I([:U]),I([:A]))
end
end # outer testset

# The standalone word checker resolves its Heisenberg module through Main.
if !isdefined(Main,:Area3Heisenberg)
    Core.eval(Main, :(const Area3Heisenberg = HopfDiagramAsCode.Area3Heisenberg))
end
include("../src/area3_kashaev.jl")
const K = Area3Kashaev
@testset "Kashaev typed word attacks (symbolic)" begin
    # Use the production symbolic construction, omitting its separate numerical
    # diagnostic gate. In particular, do not resurrect the discharged A-side
    # identities as asserted debt just to manufacture pentagon test fixtures.
    r=empty_registry(); register_hopf_axioms!(r)
    for id in (:snake_UA_U,:snake_UA_A)
        H._register_definition_equation!(r,H.dual_pairing_axiom_suite().equations[id];assumptions=())
    end
    for id in (:inverse_antipode_U_right,:inverse_antipode_U_left)
        H._register_definition_equation!(r,H.inverse_antipode_definition_suite().equations[id])
    end
    H._area2_register_A_transposes!(r)
    H._area2_register_basic_A_debt!(r)
    H._area2_register_inverse_A_debt!(r)
    H._area2_register_elementary_A_axioms!(r)
    H._area2_register_transposed_A_axioms!(r)
    H._register_definition_equation!(r,H.drinfeld_cross_equation())
    H._register_definition_equation!(r,K.A3.cross_equation();assumptions=())
    H._register_definition_equation!(r,K.tilde_cross_equation();assumptions=())
    K.pentagon_certificates!(r)
    @test isempty(r.providers)
    @test all(isempty,values(r.numeric_checks))
    @test isempty(H.unproved_rules(r))
    cert=K.ybe_word_certificate(r)
    @test K.replay_ybe_word_certificate(cert,r)
    @test K._ybe_step([(:S,1,3),(:T,2,4)],(:commute,1),r) == [(:T,2,4),(:S,1,3)]
    @test_throws ErrorException K._ybe_step([(:S,1,3),(:Q,1,4)],(:commute,1),r)
    word=[(:S,1,3),(:S,1,5),(:S,3,5)]
    @test K._ybe_step(word,(:pentagon,1,(1,3,5),1),r) == [(:S,3,5),(:S,1,3)]
    @test_throws ErrorException K._ybe_step(word,(:pentagon,1,(5,3,1),1),r)
    @test_throws ErrorException K._ybe_step(word,(:pentagon,1,(1,2,3),1),r)
    @test_throws ErrorException K._ybe_step(word,(:pentagon,1,(1,3,5),2),r)
    # Even when the supplied word matches, a pentagon requires three distinct
    # factors. This is a direct checker test, not an altered YBE start word.
    @test_throws ErrorException K._ybe_step([(:S,1,1),(:S,1,3),(:S,1,3)],
        (:pentagon,1,(1,1,3),1),r)
    # Mutate actual JSON roundtrips, each independently, and check the intended
    # gate rather than allowing a missing rule to mask a bad triple/type.
    edits=(
        c -> (c["schema"]="forged"),
        c -> (c["factor_types"][1]="T"),
        c -> (c["initial"][1]="S13"),
        c -> (c["final"][1]="S13"),
        c -> (c["steps"][1]["before"][1]="forged"),
        c -> (c["steps"][1]["after"][1]="forged"),
        c -> (c["steps"][1]["operation"]["position"]=1),
        c -> (c["steps"][5]["operation"]["triple"]=[1,3,5]),
        c -> (c["steps"][5]["operation"]["kind"]="unknown"),
        c -> reverse!(c["steps"]),
        c -> pop!(c["steps"]))
    for edit in edits
        mutant=JSON3.read(JSON3.write(cert),Dict{String,Any})
        edit(mutant)
        @test_throws ErrorException K.replay_ybe_word_certificate(mutant,r)
    end
end
end # module
