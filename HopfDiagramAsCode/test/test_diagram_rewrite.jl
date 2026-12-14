@testset "leg-order graph rewriting" begin
    unit = left_unit_equation()
    occurrence = compose_diagrams(
        tensor_diagrams(generator_diagram(:Eta), identity_diagram(1)),
        generator_diagram(:M),
    )
    matches = find_matches(unit.lhs.diagram, occurrence)
    @test length(matches) == 1
    reduced = rewrite_diagram(occurrence, unit.lhs.diagram, unit.rhs.diagram, only(matches))
    @test diagram_isomorphic(reduced, identity_diagram(1))
    @test isempty(validate_diagram(reduced))

    inserted_matches = find_matches(unit.rhs.diagram, reduced)
    @test length(inserted_matches) == 1
    inserted = rewrite_diagram(reduced, unit.rhs.diagram, unit.lhs.diagram,
        only(inserted_matches))
    @test diagram_isomorphic(inserted, occurrence)
    @test diagram_equivalence_hash(inserted) == diagram_equivalence_hash(occurrence)

    renamed = clone_diagram(occurrence)
    @test diagram_isomorphic(occurrence, renamed)
    @test diagram_arity(permutation_diagram([2, 1])) == (2, 2)
    @test diagram_arity(dual_diagram(generator_diagram(:M))) == (1, 2)
end

@testset "basis-free symbolic components" begin
    diagram = delta_multiplicativity_equation().lhs.diagram
    symbolic = lower_to_symbolic_alg_ir(diagram)
    latex = symbolic_alg_latex(symbolic)
    @test symbolic.tensor_ir_hash == semantic_hash(diagram)
    @test occursin("M", latex)
    @test occursin("\\Delta", latex)
    @test occursin("\\sum", latex)
    @test symbolic_component_latex(diagram) == latex
    @test occursin("\\delta", symbolic_component_latex(identity_diagram(1)))
end

@testset "Sweedler H4 diagnostic provider" begin
    provider = sweedler_h4_provider()
    @test isempty(validate_provider(provider))
    @test all(values(verify_axiom_suite(full_hopf_axioms(), provider)))
    antipode = structure_tensor(provider, :S).data
    @test antipode * antipode != Matrix{Rational{Int}}(I, 4, 4)
    @test structure_tensor(provider, :M).data[2, 3, 4] == 1
    @test structure_tensor(provider, :M).data[3, 2, 4] == -1
end

@testset "isomorphism preserves the ordered external interface" begin
    # Regression: a match that permutes external legs must not count, or
    # commutativity and cocommutativity would be provable for free.
    m = generator_diagram(:M)
    swap = permutation_diagram([2, 1])
    @test diagram_isomorphic(m, m)
    @test !diagram_isomorphic(m, compose_diagrams(swap, m))
    delta = generator_diagram(:Delta)
    @test !diagram_isomorphic(delta, compose_diagrams(delta, permutation_diagram([2, 1])))
end

# Copy `d` renaming edges by `names` (other ids kept), preserving every order.
function _renamed_copy(d::HopfDiagramAsCode.TensorDiagram, names::Dict{Symbol,Symbol})
    out = HopfDiagramAsCode.new_diagram(d.id; registry=d.registry, outer_boundary=!isempty(d.boundaries))
    rename(id) = get(names, id, id)
    for v in values(d.vertices)
        HopfDiagramAsCode.add_vertex!(out, v.id, v.operator; metadata=deepcopy(v.metadata))
    end
    for e in values(d.edges)
        owner(o) = o.kind === HopfDiagramAsCode.VertexOwner ? o :
            HopfDiagramAsCode.boundary_owner(:outer)
        HopfDiagramAsCode.add_edge!(out, rename(e.id), owner(e.from), owner(e.to);
            object=e.object, metadata=deepcopy(e.metadata))
    end
    for v in values(d.vertices)
        HopfDiagramAsCode.set_cyclic_incidence!(out, v.id,
            [HopfDiagramAsCode.EdgeEndRef(rename(r.edge), r.side) for r in v.cyclic_incidence])
        if HopfDiagramAsCode.operator_spec(d.registry, v.operator).leg_order_policy === :explicit_ports
            order = HopfDiagramAsCode.local_leg_order(d, v.id)
            HopfDiagramAsCode.set_port_order!(out, v.id;
                inputs=[HopfDiagramAsCode.EdgeEndRef(rename(r.edge), r.side) for r in order.inputs],
                outputs=[HopfDiagramAsCode.EdgeEndRef(rename(r.edge), r.side) for r in order.outputs])
        end
    end
    ins, outs = HopfDiagramAsCode.diagram_boundary_edges(d)
    HopfDiagramAsCode._set_boundary_from_orders!(out, rename.(ins), rename.(outs))
    return HopfDiagramAsCode.assert_valid(out)
end

function _permutations(v)
    length(v) <= 1 && return [collect(v)]
    out = Vector{Vector{Int}}()
    for (k, x) in enumerate(v), rest in _permutations([v[i] for i in eachindex(v) if i != k])
        push!(out, vcat(x, rest))
    end
    out
end

@testset "rewrite: fresh names never capture a deleted interface edge" begin
    # Name each host boundary edge after the fresh name the rewrite gives a
    # *different* replacement boundary edge. Before the fix, the name-based
    # reconnection then permuted the ordered boundary (22 of these namings for
    # the Hopf axioms below produced a non-isomorphic result).
    captures = 0
    for name in (:associativity, :coassociativity, :delta_multiplicativity)
        eq = full_hopf_axioms().equations[name]
        for (lhs, rhs) in ((eq.lhs.diagram, eq.rhs.diagram),
                           (eq.rhs.diagram, eq.lhs.diagram))
            rin, rout = HopfDiagramAsCode.diagram_boundary_edges(rhs)
            hin, hout = HopfDiagramAsCode.diagram_boundary_edges(lhs)
            rends, hends = vcat(rin, rout), vcat(hin, hout)
            for p in _permutations(collect(eachindex(hends)))
                any(p[k] == k for k in eachindex(p)) && continue
                host = _renamed_copy(lhs,
                    Dict(hends[k] => Symbol("rw1_", rends[p[k]]) for k in eachindex(hends)))
                diagram_isomorphic(host, lhs) || continue
                result = rewrite_diagram(host, lhs, rhs, only(find_matches(lhs, host)))
                diagram_isomorphic(result, rhs) || (captures += 1)
            end
        end
    end
    @test captures == 0
end
