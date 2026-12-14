using Catlab.Theories
using Catlab.CategoricalAlgebra
using Catlab.CategoricalAlgebra.CSets

@present SchRibbonTensorDiagram(FreeSchema) begin
    Owner::Ob
    Edge::Ob
    End::Ob

    owner::Hom(End, Owner)
    edge::Hom(End, Edge)
    source_end::Hom(Edge, End)
    target_end::Hom(Edge, End)
    mate::Hom(End, End)
    next::Hom(End, End)
end

@acset_type RibbonTensorACSet(SchRibbonTensorDiagram,
    index=[:owner, :edge, :source_end, :target_end, :mate, :next])

struct CatlabProjection
    acset::RibbonTensorACSet
    owner_part::OrderedDict{OwnerRef,Int}
    edge_part::OrderedDict{Symbol,Int}
    end_part::OrderedDict{EdgeEndRef,Int}
end

"""
    to_catlab(diagram) -> CatlabProjection

Project the package-owned directed ribbon tensor IR to a Catlab ACSet.
Stable identifiers remain in the returned maps; Catlab part numbers are
transient and must never be serialized as the authoritative diagram id.
"""
function to_catlab(diagram::TensorDiagram)
    assert_valid(diagram)
    acset = RibbonTensorACSet()

    owner_part = OrderedDict{OwnerRef,Int}()
    for v in values(diagram.vertices)
        owner_part[vertex_owner(v.id)] = add_part!(acset, :Owner)
    end
    for b in values(diagram.boundaries)
        owner_part[boundary_owner(b.id)] = add_part!(acset, :Owner)
    end

    edge_part = OrderedDict{Symbol,Int}()
    for e in values(diagram.edges)
        edge_part[e.id] = add_part!(acset, :Edge)
    end

    end_part = OrderedDict{EdgeEndRef,Int}()
    for e in values(diagram.edges)
        from_ref = from_end(e.id)
        to_ref = to_end(e.id)
        end_part[from_ref] = add_part!(
            acset, :End;
            owner=owner_part[e.from],
            edge=edge_part[e.id],
        )
        end_part[to_ref] = add_part!(
            acset, :End;
            owner=owner_part[e.to],
            edge=edge_part[e.id],
        )
    end

    for e in values(diagram.edges)
        from_part = end_part[from_end(e.id)]
        to_part = end_part[to_end(e.id)]
        set_subpart!(acset, edge_part[e.id], :source_end, from_part)
        set_subpart!(acset, edge_part[e.id], :target_end, to_part)
        set_subpart!(acset, from_part, :mate, to_part)
        set_subpart!(acset, to_part, :mate, from_part)
    end

    for v in values(diagram.vertices)
        cycle = v.cyclic_incidence
        for i in eachindex(cycle)
            current = end_part[cycle[i]]
            successor = end_part[cycle[mod1(i + 1, length(cycle))]]
            set_subpart!(acset, current, :next, successor)
        end
    end
    for b in values(diagram.boundaries)
        cycle = b.cyclic_incidence
        for i in eachindex(cycle)
            current = end_part[cycle[i]]
            successor = end_part[cycle[mod1(i + 1, length(cycle))]]
            set_subpart!(acset, current, :next, successor)
        end
    end

    return CatlabProjection(acset, owner_part, edge_part, end_part)
end

function validate_catlab_projection(diagram::TensorDiagram,
                                    projection::CatlabProjection=to_catlab(diagram))
    diagnostics = Diagnostic[]
    acset = projection.acset

    nparts(acset, :Owner) == length(diagram.vertices) + length(diagram.boundaries) ||
        push!(diagnostics, Diagnostic(
            :catlab_owner_count, :error,
            "Catlab projection changed the number of owners"))
    nparts(acset, :Edge) == length(diagram.edges) ||
        push!(diagnostics, Diagnostic(
            :catlab_edge_count, :error,
            "Catlab projection changed the number of edges"))
    nparts(acset, :End) == 2 * length(diagram.edges) ||
        push!(diagnostics, Diagnostic(
            :catlab_end_count, :error,
            "Catlab projection must contain exactly two ends per edge"))

    for e in values(diagram.edges)
        fp = projection.end_part[from_end(e.id)]
        tp = projection.end_part[to_end(e.id)]
        ep = projection.edge_part[e.id]
        subpart(acset, ep, :source_end) == fp || push!(diagnostics, Diagnostic(
            :catlab_source_end, :error, "edge source direction was not preserved", location=String(e.id)))
        subpart(acset, ep, :target_end) == tp || push!(diagnostics, Diagnostic(
            :catlab_target_end, :error, "edge target direction was not preserved", location=String(e.id)))
        subpart(acset, fp, :mate) == tp || push!(diagnostics, Diagnostic(
            :catlab_mate, :error, "from end mate is wrong", location=String(e.id)))
        subpart(acset, tp, :mate) == fp || push!(diagnostics, Diagnostic(
            :catlab_mate, :error, "to end mate is wrong", location=String(e.id)))
    end

    for v in values(diagram.vertices)
        cycle = v.cyclic_incidence
        for i in eachindex(cycle)
            current = projection.end_part[cycle[i]]
            expected = projection.end_part[cycle[mod1(i + 1, length(cycle))]]
            subpart(acset, current, :next) == expected || push!(diagnostics, Diagnostic(
                :catlab_cycle, :error,
                "Catlab next map does not preserve vertex cyclic incidence",
                location=String(v.id)))
        end
    end
    for b in values(diagram.boundaries)
        cycle = b.cyclic_incidence
        for i in eachindex(cycle)
            current = projection.end_part[cycle[i]]
            expected = projection.end_part[cycle[mod1(i + 1, length(cycle))]]
            subpart(acset, current, :next) == expected || push!(diagnostics, Diagnostic(
                :catlab_boundary_cycle, :error,
                "Catlab next map does not preserve boundary cyclic incidence",
                location=String(b.id)))
        end
    end
    return diagnostics
end
