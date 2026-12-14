
struct DiagramBoundarySignature
    inputs::Int
    outputs::Int
    boundary_count::Int
    boundary_flow::Vector{Symbol}
end

Base.:(==)(a::DiagramBoundarySignature, b::DiagramBoundarySignature) =
    a.inputs == b.inputs && a.outputs == b.outputs &&
    a.boundary_count == b.boundary_count &&
    a.boundary_flow == b.boundary_flow
Base.isequal(a::DiagramBoundarySignature, b::DiagramBoundarySignature) = a == b
Base.hash(signature::DiagramBoundarySignature, h::UInt) =
    hash((signature.inputs, signature.outputs, signature.boundary_count,
          Tuple(signature.boundary_flow)), h)

function equation_boundary_signature(doc::DiagramDocument)
    diagram = doc.diagram
    if isempty(diagram.boundaries)
        return DiagramBoundarySignature(0, 0, 0, Symbol[])
    end
    length(diagram.boundaries) == 1 || throw(ArgumentError(
        "equation interface validation currently requires zero or one outer boundary"))
    boundary_id = first(keys(diagram.boundaries))
    order = boundary_leg_order(diagram, boundary_id)
    return DiagramBoundarySignature(
        length(order.inputs), length(order.outputs), 1,
        boundary_flow_pattern(diagram, boundary_id),
    )
end

function _equation_interface_diagnostics(lhs::DiagramDocument, rhs::DiagramDocument,
                                         name::Symbol)
    diagnostics = Diagnostic[]
    left = equation_boundary_signature(lhs)
    right = equation_boundary_signature(rhs)
    if left != right
        push!(diagnostics, Diagnostic(
            :equation_boundary_mismatch, :error,
            "both sides must have the same external arity and boundary flow pattern",
            location=String(name),
            context=Dict(
                "lhs" => [left.inputs, left.outputs, left.boundary_count, left.boundary_flow],
                "rhs" => [right.inputs, right.outputs, right.boundary_count, right.boundary_flow],
            ),
        ))
    end
    return diagnostics
end

struct DiagramEquation
    name::Symbol
    lhs::DiagramDocument
    rhs::DiagramDocument
    category::Symbol
    formula::String
    source::String
    metadata::Dict{String,Any}
end

function DiagramEquation(name::Symbol, lhs::DiagramDocument, rhs::DiagramDocument;
                         category::Symbol,
                         formula::AbstractString,
                         source::AbstractString="",
                         metadata=Dict{String,Any}())
    assert_valid(lhs.diagram)
    assert_valid(rhs.diagram)
    throw_if_errors(_equation_interface_diagnostics(lhs, rhs, name))
    return DiagramEquation(
        name,
        lhs,
        rhs,
        category,
        String(formula),
        String(source),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

struct AxiomSuite
    name::Symbol
    equations::OrderedDict{Symbol,DiagramEquation}
    metadata::Dict{String,Any}
end

function AxiomSuite(name::Symbol, equations::Vector{DiagramEquation};
                    metadata=Dict{String,Any}())
    table = OrderedDict{Symbol,DiagramEquation}()
    for eq in equations
        haskey(table, eq.name) && throw(ArgumentError("duplicate equation $(eq.name)"))
        table[eq.name] = eq
    end
    return AxiomSuite(
        name,
        table,
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

equation(suite::AxiomSuite, name::Symbol) = suite.equations[name]

function validate_equation(eq::DiagramEquation)
    diagnostics = Diagnostic[]
    append!(diagnostics, validate_diagram(eq.lhs.diagram))
    append!(diagnostics, validate_diagram(eq.rhs.diagram))
    append!(diagnostics, _equation_interface_diagnostics(eq.lhs, eq.rhs, eq.name))
    return diagnostics
end

function validate_axiom_suite(suite::AxiomSuite)
    diagnostics = Diagnostic[]
    for eq in values(suite.equations)
        append!(diagnostics, validate_equation(eq))
    end
    return diagnostics
end

const _AXIOM_SOURCE = "axiom_of_M.pdf supplied by the user"

function _diagram(id::Symbol)
    return new_diagram(
        id;
        metadata=Dict(
            "source" => _AXIOM_SOURCE,
            "cycle_orientation" => "ccw",
            "boundary_first_end" => "true-left rendering anchor",
        ),
    )
end

function _closed_scalar_diagram(id::Symbol)
    return new_diagram(id; outer_boundary=false, metadata=Dict("source" => _AXIOM_SOURCE))
end

function _identity_document(id::Symbol=:identity)
    d = _diagram(id)
    add_edge!(d, :id, boundary_owner(:outer), boundary_owner(:outer))
    set_boundary_cycle!(d, :outer, [from_end(:id), to_end(:id)])
    assert_valid(d)
    return document(d)
end

function _eta_epsilon_document(id::Symbol=:eta_epsilon)
    d = _diagram(id)
    add_vertex!(d, :epsilon, :Epsilon)
    add_vertex!(d, :eta, :Eta)
    add_edge!(d, :x, boundary_owner(:outer), vertex_owner(:epsilon))
    add_edge!(d, :o, vertex_owner(:eta), boundary_owner(:outer))
    set_cyclic_incidence!(d, :epsilon, [to_end(:x)])
    set_cyclic_incidence!(d, :eta, [from_end(:o)])
    set_boundary_cycle!(d, :outer, [from_end(:x), to_end(:o)])
    assert_valid(d)
    return document(d)
end

function associativity_equation()
    lhs = _diagram(:associativity_lhs)
    add_vertex!(lhs, :m1, :M)
    add_vertex!(lhs, :m2, :M)
    add_edge!(lhs, :a, boundary_owner(), vertex_owner(:m1))
    add_edge!(lhs, :b, boundary_owner(), vertex_owner(:m1))
    add_edge!(lhs, :ab, vertex_owner(:m1), vertex_owner(:m2))
    add_edge!(lhs, :c, boundary_owner(), vertex_owner(:m2))
    add_edge!(lhs, :o, vertex_owner(:m2), boundary_owner())
    set_cyclic_incidence!(lhs, :m1, [from_end(:ab), to_end(:a), to_end(:b)])
    set_cyclic_incidence!(lhs, :m2, [from_end(:o), to_end(:ab), to_end(:c)])
    set_boundary_cycle!(lhs, :outer, [from_end(:a), from_end(:b), from_end(:c), to_end(:o)])
    lhs_doc = document(lhs)
    annotate_edge!(lhs_doc, :c, "1")

    rhs = _diagram(:associativity_rhs)
    add_vertex!(rhs, :m1, :M)
    add_vertex!(rhs, :m2, :M)
    add_edge!(rhs, :b, boundary_owner(), vertex_owner(:m1))
    add_edge!(rhs, :c, boundary_owner(), vertex_owner(:m1))
    add_edge!(rhs, :bc, vertex_owner(:m1), vertex_owner(:m2))
    add_edge!(rhs, :a, boundary_owner(), vertex_owner(:m2))
    add_edge!(rhs, :o, vertex_owner(:m2), boundary_owner())
    set_cyclic_incidence!(rhs, :m1, [from_end(:bc), to_end(:b), to_end(:c)])
    set_cyclic_incidence!(rhs, :m2, [from_end(:o), to_end(:a), to_end(:bc)])
    set_boundary_cycle!(rhs, :outer, [from_end(:a), from_end(:b), from_end(:c), to_end(:o)])
    rhs_doc = document(rhs)
    annotate_edge!(rhs_doc, :a, "1")

    return DiagramEquation(
        :associativity, lhs_doc, rhs_doc;
        category=:algebra,
        formula="M ∘ (M ⊗ id) = M ∘ (id ⊗ M)",
        source=_AXIOM_SOURCE,
    )
end

function left_unit_equation()
    lhs = _diagram(:left_unit_lhs)
    add_vertex!(lhs, :eta, :Eta)
    add_vertex!(lhs, :m, :M)
    add_edge!(lhs, :u, vertex_owner(:eta), vertex_owner(:m))
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:m))
    add_edge!(lhs, :o, vertex_owner(:m), boundary_owner())
    set_cyclic_incidence!(lhs, :eta, [from_end(:u)])
    set_cyclic_incidence!(lhs, :m, [from_end(:o), to_end(:u), to_end(:x)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:o)])
    return DiagramEquation(
        :left_unit, document(lhs), _identity_document(:left_unit_identity);
        category=:algebra,
        formula="M ∘ (η ⊗ id) = id",
        source=_AXIOM_SOURCE,
    )
end

function right_unit_equation()
    lhs = _diagram(:right_unit_lhs)
    add_vertex!(lhs, :eta, :Eta)
    add_vertex!(lhs, :m, :M)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:m))
    add_edge!(lhs, :u, vertex_owner(:eta), vertex_owner(:m))
    add_edge!(lhs, :o, vertex_owner(:m), boundary_owner())
    set_cyclic_incidence!(lhs, :eta, [from_end(:u)])
    set_cyclic_incidence!(lhs, :m, [from_end(:o), to_end(:x), to_end(:u)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:o)])
    return DiagramEquation(
        :right_unit, document(lhs), _identity_document(:right_unit_identity);
        category=:algebra,
        formula="M ∘ (id ⊗ η) = id",
        source=_AXIOM_SOURCE,
    )
end

function coassociativity_equation()
    lhs = _diagram(:coassociativity_lhs)
    add_vertex!(lhs, :d1, :Delta)
    add_vertex!(lhs, :d2, :Delta)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:d1))
    add_edge!(lhs, :branch, vertex_owner(:d1), vertex_owner(:d2))
    add_edge!(lhs, :c, vertex_owner(:d1), boundary_owner())
    add_edge!(lhs, :a, vertex_owner(:d2), boundary_owner())
    add_edge!(lhs, :b, vertex_owner(:d2), boundary_owner())
    set_cyclic_incidence!(lhs, :d1, [to_end(:x), from_end(:branch), from_end(:c)])
    set_cyclic_incidence!(lhs, :d2, [to_end(:branch), from_end(:a), from_end(:b)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:c), to_end(:b), to_end(:a)])
    lhs_doc = document(lhs)
    annotate_edge!(lhs_doc, :c, "1")

    rhs = _diagram(:coassociativity_rhs)
    add_vertex!(rhs, :d1, :Delta)
    add_vertex!(rhs, :d2, :Delta)
    add_edge!(rhs, :x, boundary_owner(), vertex_owner(:d1))
    add_edge!(rhs, :a, vertex_owner(:d1), boundary_owner())
    add_edge!(rhs, :branch, vertex_owner(:d1), vertex_owner(:d2))
    add_edge!(rhs, :b, vertex_owner(:d2), boundary_owner())
    add_edge!(rhs, :c, vertex_owner(:d2), boundary_owner())
    set_cyclic_incidence!(rhs, :d1, [to_end(:x), from_end(:a), from_end(:branch)])
    set_cyclic_incidence!(rhs, :d2, [to_end(:branch), from_end(:b), from_end(:c)])
    set_boundary_cycle!(rhs, :outer, [from_end(:x), to_end(:c), to_end(:b), to_end(:a)])
    rhs_doc = document(rhs)
    annotate_edge!(rhs_doc, :a, "1")

    return DiagramEquation(
        :coassociativity, lhs_doc, rhs_doc;
        category=:coalgebra,
        formula="(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ",
        source=_AXIOM_SOURCE,
    )
end

function left_counit_equation()
    lhs = _diagram(:left_counit_lhs)
    add_vertex!(lhs, :d, :Delta)
    add_vertex!(lhs, :epsilon, :Epsilon)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:d))
    add_edge!(lhs, :kill, vertex_owner(:d), vertex_owner(:epsilon))
    add_edge!(lhs, :o, vertex_owner(:d), boundary_owner())
    set_cyclic_incidence!(lhs, :d, [to_end(:x), from_end(:kill), from_end(:o)])
    set_cyclic_incidence!(lhs, :epsilon, [to_end(:kill)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:o)])
    lhs_doc = document(lhs)
    annotate_edge!(lhs_doc, :o, "1")

    return DiagramEquation(
        :left_counit, lhs_doc, _identity_document(:left_counit_identity);
        category=:coalgebra,
        formula="(ε ⊗ id) ∘ Δ = id",
        source=_AXIOM_SOURCE,
    )
end

function right_counit_equation()
    lhs = _diagram(:right_counit_lhs)
    add_vertex!(lhs, :d, :Delta)
    add_vertex!(lhs, :epsilon, :Epsilon)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:d))
    add_edge!(lhs, :o, vertex_owner(:d), boundary_owner())
    add_edge!(lhs, :kill, vertex_owner(:d), vertex_owner(:epsilon))
    set_cyclic_incidence!(lhs, :d, [to_end(:x), from_end(:o), from_end(:kill)])
    set_cyclic_incidence!(lhs, :epsilon, [to_end(:kill)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:o)])
    lhs_doc = document(lhs)
    annotate_edge!(lhs_doc, :o, "1")

    return DiagramEquation(
        :right_counit, lhs_doc, _identity_document(:right_counit_identity);
        category=:coalgebra,
        formula="(id ⊗ ε) ∘ Δ = id",
        source=_AXIOM_SOURCE,
    )
end

function delta_multiplicativity_equation()
    lhs = _diagram(:delta_multiplicativity_lhs)
    add_vertex!(lhs, :m, :M)
    add_vertex!(lhs, :d, :Delta)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:m))
    add_edge!(lhs, :y, boundary_owner(), vertex_owner(:m))
    add_edge!(lhs, :xy, vertex_owner(:m), vertex_owner(:d))
    add_edge!(lhs, :a, vertex_owner(:d), boundary_owner())
    add_edge!(lhs, :b, vertex_owner(:d), boundary_owner())
    set_cyclic_incidence!(lhs, :m, [from_end(:xy), to_end(:x), to_end(:y)])
    set_cyclic_incidence!(lhs, :d, [to_end(:xy), from_end(:a), from_end(:b)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), from_end(:y), to_end(:b), to_end(:a)])

    rhs = _diagram(:delta_multiplicativity_rhs)
    add_vertex!(rhs, :dx, :Delta)
    add_vertex!(rhs, :dy, :Delta)
    add_vertex!(rhs, :ma, :M)
    add_vertex!(rhs, :mb, :M)
    add_edge!(rhs, :x, boundary_owner(), vertex_owner(:dx))
    add_edge!(rhs, :y, boundary_owner(), vertex_owner(:dy))
    add_edge!(rhs, :x1, vertex_owner(:dx), vertex_owner(:ma))
    add_edge!(rhs, :x2, vertex_owner(:dx), vertex_owner(:mb))
    add_edge!(rhs, :y1, vertex_owner(:dy), vertex_owner(:ma))
    add_edge!(rhs, :y2, vertex_owner(:dy), vertex_owner(:mb))
    add_edge!(rhs, :a, vertex_owner(:ma), boundary_owner())
    add_edge!(rhs, :b, vertex_owner(:mb), boundary_owner())
    set_cyclic_incidence!(rhs, :dx, [to_end(:x), from_end(:x1), from_end(:x2)])
    set_cyclic_incidence!(rhs, :dy, [to_end(:y), from_end(:y1), from_end(:y2)])
    set_cyclic_incidence!(rhs, :ma, [from_end(:a), to_end(:x1), to_end(:y1)])
    set_cyclic_incidence!(rhs, :mb, [from_end(:b), to_end(:x2), to_end(:y2)])
    set_boundary_cycle!(rhs, :outer, [from_end(:x), from_end(:y), to_end(:b), to_end(:a)])
    rhs_doc = document(rhs)
    for edge_id in (:x1, :x2, :y1, :y2)
        annotate_edge!(rhs_doc, edge_id, "1")
    end

    return DiagramEquation(
        :delta_multiplicativity, document(lhs), rhs_doc;
        category=:bialgebra,
        formula="Δ ∘ M = (M ⊗ M) ∘ (id ⊗ τ ⊗ id) ∘ (Δ ⊗ Δ)",
        source=_AXIOM_SOURCE,
        metadata=Dict(
            "important" => "the symmetry is represented by crossed connectivity, not a layout instruction",
        ),
    )
end

function delta_unit_equation()
    lhs = _diagram(:delta_unit_lhs)
    add_vertex!(lhs, :eta, :Eta)
    add_vertex!(lhs, :d, :Delta)
    add_edge!(lhs, :u, vertex_owner(:eta), vertex_owner(:d))
    add_edge!(lhs, :a, vertex_owner(:d), boundary_owner())
    add_edge!(lhs, :b, vertex_owner(:d), boundary_owner())
    set_cyclic_incidence!(lhs, :eta, [from_end(:u)])
    set_cyclic_incidence!(lhs, :d, [to_end(:u), from_end(:a), from_end(:b)])
    set_boundary_cycle!(lhs, :outer, [to_end(:b), to_end(:a)])

    rhs = _diagram(:delta_unit_rhs)
    add_vertex!(rhs, :eta_a, :Eta)
    add_vertex!(rhs, :eta_b, :Eta)
    add_edge!(rhs, :a, vertex_owner(:eta_a), boundary_owner())
    add_edge!(rhs, :b, vertex_owner(:eta_b), boundary_owner())
    set_cyclic_incidence!(rhs, :eta_a, [from_end(:a)])
    set_cyclic_incidence!(rhs, :eta_b, [from_end(:b)])
    set_boundary_cycle!(rhs, :outer, [to_end(:b), to_end(:a)])

    return DiagramEquation(
        :delta_unit, document(lhs), document(rhs);
        category=:bialgebra,
        formula="Δ ∘ η = η ⊗ η",
        source="standard bialgebra compatibility; not separately depicted in axiom_of_M.pdf",
    )
end

function epsilon_multiplicativity_equation()
    lhs = _diagram(:epsilon_multiplicativity_lhs)
    add_vertex!(lhs, :m, :M)
    add_vertex!(lhs, :epsilon, :Epsilon)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:m))
    add_edge!(lhs, :y, boundary_owner(), vertex_owner(:m))
    add_edge!(lhs, :xy, vertex_owner(:m), vertex_owner(:epsilon))
    set_cyclic_incidence!(lhs, :m, [from_end(:xy), to_end(:x), to_end(:y)])
    set_cyclic_incidence!(lhs, :epsilon, [to_end(:xy)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), from_end(:y)])

    rhs = _diagram(:epsilon_multiplicativity_rhs)
    add_vertex!(rhs, :epsilon_x, :Epsilon)
    add_vertex!(rhs, :epsilon_y, :Epsilon)
    add_edge!(rhs, :x, boundary_owner(), vertex_owner(:epsilon_x))
    add_edge!(rhs, :y, boundary_owner(), vertex_owner(:epsilon_y))
    set_cyclic_incidence!(rhs, :epsilon_x, [to_end(:x)])
    set_cyclic_incidence!(rhs, :epsilon_y, [to_end(:y)])
    set_boundary_cycle!(rhs, :outer, [from_end(:x), from_end(:y)])

    return DiagramEquation(
        :epsilon_multiplicativity, document(lhs), document(rhs);
        category=:bialgebra,
        formula="ε ∘ M = ε ⊗ ε",
        source="standard bialgebra compatibility; not separately depicted in axiom_of_M.pdf",
    )
end

function epsilon_unit_equation()
    lhs = _closed_scalar_diagram(:epsilon_unit_lhs)
    add_vertex!(lhs, :eta, :Eta)
    add_vertex!(lhs, :epsilon, :Epsilon)
    add_edge!(lhs, :u, vertex_owner(:eta), vertex_owner(:epsilon))
    set_cyclic_incidence!(lhs, :eta, [from_end(:u)])
    set_cyclic_incidence!(lhs, :epsilon, [to_end(:u)])

    rhs = _closed_scalar_diagram(:tensor_unit_identity)

    return DiagramEquation(
        :epsilon_unit, document(lhs), document(rhs);
        category=:bialgebra,
        formula="ε ∘ η = id_I",
        source="standard bialgebra compatibility; not separately depicted in axiom_of_M.pdf",
    )
end

function left_antipode_equation()
    lhs = _diagram(:left_antipode_lhs)
    add_vertex!(lhs, :d, :Delta)
    add_vertex!(lhs, :s, :S)
    add_vertex!(lhs, :m, :M)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:d))
    add_edge!(lhs, :s_in, vertex_owner(:d), vertex_owner(:s))
    add_edge!(lhs, :s_out, vertex_owner(:s), vertex_owner(:m))
    add_edge!(lhs, :plain, vertex_owner(:d), vertex_owner(:m))
    add_edge!(lhs, :o, vertex_owner(:m), boundary_owner())
    set_cyclic_incidence!(lhs, :d, [to_end(:x), from_end(:s_in), from_end(:plain)])
    set_cyclic_incidence!(lhs, :s, [from_end(:s_out), to_end(:s_in)])
    set_cyclic_incidence!(lhs, :m, [from_end(:o), to_end(:s_out), to_end(:plain)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:o)])
    lhs_doc = document(lhs)
    annotate_edge!(lhs_doc, :plain, "1")

    return DiagramEquation(
        :left_antipode, lhs_doc, _eta_epsilon_document(:left_antipode_eta_epsilon);
        category=:hopf,
        formula="M ∘ (S ⊗ id) ∘ Δ = η ∘ ε",
        source=_AXIOM_SOURCE,
    )
end

function right_antipode_equation()
    lhs = _diagram(:right_antipode_lhs)
    add_vertex!(lhs, :d, :Delta)
    add_vertex!(lhs, :s, :S)
    add_vertex!(lhs, :m, :M)
    add_edge!(lhs, :x, boundary_owner(), vertex_owner(:d))
    add_edge!(lhs, :plain, vertex_owner(:d), vertex_owner(:m))
    add_edge!(lhs, :s_in, vertex_owner(:d), vertex_owner(:s))
    add_edge!(lhs, :s_out, vertex_owner(:s), vertex_owner(:m))
    add_edge!(lhs, :o, vertex_owner(:m), boundary_owner())
    set_cyclic_incidence!(lhs, :d, [to_end(:x), from_end(:plain), from_end(:s_in)])
    set_cyclic_incidence!(lhs, :s, [from_end(:s_out), to_end(:s_in)])
    set_cyclic_incidence!(lhs, :m, [from_end(:o), to_end(:plain), to_end(:s_out)])
    set_boundary_cycle!(lhs, :outer, [from_end(:x), to_end(:o)])
    lhs_doc = document(lhs)
    annotate_edge!(lhs_doc, :plain, "1")

    return DiagramEquation(
        :right_antipode, lhs_doc, _eta_epsilon_document(:right_antipode_eta_epsilon);
        category=:hopf,
        formula="M ∘ (id ⊗ S) ∘ Δ = η ∘ ε",
        source=_AXIOM_SOURCE,
    )
end

function axiom_of_M_reference_suite()
    return AxiomSuite(
        :axiom_of_M_reference,
        [
            associativity_equation(),
            left_unit_equation(),
            right_unit_equation(),
            coassociativity_equation(),
            left_counit_equation(),
            right_counit_equation(),
            delta_multiplicativity_equation(),
            left_antipode_equation(),
            right_antipode_equation(),
        ];
        metadata=Dict(
            "reference" => _AXIOM_SOURCE,
            "equality_rendering" => "out of scope",
            "purpose" => "first benchmark before o-graph reconstruction",
        ),
    )
end

function full_hopf_axioms()
    reference = collect(values(axiom_of_M_reference_suite().equations))
    additional = [
        delta_unit_equation(),
        epsilon_multiplicativity_equation(),
        epsilon_unit_equation(),
    ]
    return AxiomSuite(
        :full_hopf_algebra,
        vcat(reference, additional);
        metadata=Dict(
            "definition" => "unital associative algebra, counital coassociative coalgebra, bialgebra compatibility, and two-sided antipode",
        ),
    )
end
