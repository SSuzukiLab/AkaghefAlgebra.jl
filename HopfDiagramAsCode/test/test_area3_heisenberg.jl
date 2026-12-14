using HopfDiagramAsCode
include("../src/area3_heisenberg.jl")
using Test, JSON3

const H = HopfDiagramAsCode
const A3 = Area3Heisenberg
# Replay of the saved Heisenberg certificates against their recorded evidence is
# done by the research repository's drivers, which own that evidence.

@testset "Area3 Heisenberg Layer U, standalone" begin
    registry, reused, checks = A3.rule_registry()
    @test registry.rules[:heisenberg_cross].kind === :definition
    @test all(c -> c.holds, checks)
    @test Set(c.provider for c in checks) ==
          Set((:C2_group_basis, :sweedler_h4_basis, :S3_group_basis))
    @test all(proof -> H.replay_certificate(proof, registry).valid, values(reused))

    # Deliberately pair u1 with f1 instead of f2. H4 or S3 must catch it.
    bad_rhs = H.compose_diagrams(
        H.tensor_diagrams(A3.gen(:Delta), A3.gen(:Delta_A)),
        A3.perm([3, 1, 4, 2], [:U, :U, :A, :A]),
        H.tensor_diagrams(A3.gen(:Eval_AU), A3.ident(:A), A3.ident(:U)))
    bad = H.DiagramEquation(:heisenberg_cross_mutant,
        H.document(A3.gen(:Cross_H_UA)), H.document(bad_rhs);
        category=:diagnostic, formula="", source="deliberate leg mutation")
    mutated_checks = A3.registration_checks(equation=bad)
    @test mutated_checks[1].holds
    @test !mutated_checks[2].holds
    @test !mutated_checks[3].holds

    @test H.diagram_boundary_objects(A3.W()) == (Symbol[], [:A, :U, :A, :U])
    @test all(eq -> isempty(H.validate_equation(eq)),
              (A3.inverse_equation(left=true),
               A3.inverse_equation(left=false), A3.pentagon_equation()))
end
