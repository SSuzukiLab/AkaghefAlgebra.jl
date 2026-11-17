# cf:lib/algebra.jl/src/Hopf/SymbolicTaft.jl Term, affine, integerexpr;
# lib/algebra.jl/src/Hopf/TaftNetworks.jl indexexpand, periodic_lift — reuse integer IR and safe polynomial expansion.
const ST = SymbolicTaft

"A fixed-order finite-sum rewrite, before coefficient evaluation."
struct FiniteSumRewrite
    expression::ST.Term
    N::Int
    env::Dict{Symbol,BigInt}
    indices_before::Int
    indices_after::Int
    independent_indices::Int
end

_sumcount(x::ST.Term) = (x.op == :sum) + sum(_sumcount_arg, x.args; init=0)
_sumcount_arg(x::ST.Term) = _sumcount(x)
_sumcount_arg(x::Tuple) = sum(_sumcount_arg, x; init=0)
_sumcount_arg(x) = 0

# These integer nodes are total on integer assignments. Unknown/partial
# indicator expressions stay together in the original guarded product.
function _total_integer(x::ST.Term)
    x.op == :var && return true
    ST.isnum(x) && return denominator(x.args[1]) == 1
    x.op in (:add,:mul,:tri) && return all(_total_integer,x.args)
    x.op == :pow && return x.args[2] >= 0 && _total_integer(x.args[1])
    x.op == :mod && return _total_integer(x.args[1]) && ST.isnum(x.args[2]) &&
        denominator(x.args[2].args[1]) == 1 && x.args[2].args[1] > 0
    false
end
function _total_gate(x::ST.Term)
    x.op in (:range,:eq) && return all(_total_integer,x.args)
    x.op == :moddelta && return ST.isnum(x.args[1]) && x.args[1].args[1] >= 2 &&
        denominator(x.args[1].args[1]) == 1 && _total_integer(x.args[2])
    false
end

# Specialization must leave partial coefficients lazy behind their guards.
_sum_rebuild(op,args) = op == :pow && args[2] < 0 ? ST.Term(op,args) : ST.rebuild(op,args)
function _specialize_parameters(x::ST.Term,e)
    x.op == :var && return haskey(e,x.args[1]) ? ST.term(e[x.args[1]]) : x
    if x.op == :sum
        v,lo,hi,b=x.args
        nested=filter(p -> first(p)!=v.args[1],e)
        return ST.Term(:sum,(v,_specialize_parameters(lo,e),_specialize_parameters(hi,e),
            _specialize_parameters(b,nested)))
    end
    _sum_rebuild(x.op,ST.maparg(t->_specialize_parameters(t,e),x.args))
end

function _minmax(op, xs)
    args = unique(ST.Term[ST.term(x) for x in xs])
    if all(ST.isnum, args)
        return ST.term((op == :min ? minimum : maximum)(x.args[1] for x in args))
    end
    length(args) == 1 ? only(args) : ST.Term(op, Tuple(args))
end

# Congruence reduction is confined to integer polynomials under mod/phase.
# periodic_lift stops at tri, so a congruent input is never substituted inside
# n(n-1)/2. The expansion cap is a fallback, not an acceptance criterion.
function _polynomial_residue(p::ST.Term, n::ST.Term)
    _total_integer(p) || return p
    expanded = try
        TaftNetworks.indexexpand(TaftNetworks.periodic_lift(p, n))
    catch e
        e isa ArgumentError || rethrow()
        return p
    end
    modulus = n.args[1]
    pieces = expanded.op == :add ? expanded.args : (expanded,)
    ST.addition(map(pieces) do t
        if ST.isnum(t)
            ST.term(mod(t.args[1], modulus))
        elseif t.op == :mul
            numeric = ST.product(u for u in t.args if ST.isnum(u))
            ST.term(mod(numeric.args[1], modulus)) *
                ST.product(u for u in t.args if !ST.isnum(u))
        else
            t
        end
    end)
end

function _fixed_integer_rules(x::ST.Term, n::Int)
    y = _sum_rebuild(x.op, ST.maparg(t -> _fixed_integer_rules(t, n), x.args))
    op, a = y.op, y.args
    if op == :mod && ST.integerexpr(a[1]) && ST.isnum(a[2]) && a[2].args[1] > 0 &&
            denominator(a[2].args[1]) == 1
        p = _polynomial_residue(a[1], a[2])
        ST.isnum(p) && return p
        return ST.Term(:mod, (p, a[2]))
    elseif op in (:phase, :moddelta) && ST.isnum(a[1], n) && ST.integerexpr(a[2])
        p = _polynomial_residue(a[2], a[1])
        ST.isnum(p, 0) && return ST.term(1)
        op == :moddelta && ST.isnum(p) && return ST.term(0)
        return ST.Term(op, (a[1], p))
    elseif op == :tri && ST.isnum(a[1]) && denominator(a[1].args[1]) == 1
        k = a[1].args[1]
        return ST.term(k*(k-1)/2)
    elseif op == :eq && all(ST.isnum, a)
        return ST.term(a[1].args[1] == a[2].args[1] ? 1 : 0)
    elseif op == :range && all(ST.isnum, a)
        return ST.term(a[2].args[1] <= a[1].args[1] <= a[3].args[1] ? 1 : 0)
    end
    y
end

_remaining_dependencies(x, remaining) = intersect(ST.freevars(x), remaining)

function _narrow_domain(v, lo, hi, gates, unavailable)
    lows = ST.Term[lo]; highs = ST.Term[hi]
    for g in gates
        g.op == :range || continue
        t, l, h = g.args
        for gap in (t-l, h-t)
            ab = ST.affine(gap, v)
            ab === nothing && continue
            a, b = ab
            bound = try
                TaftNetworks.indexexpand(ST.isnum(a,1) ? -b : b)
            catch e
                e isa ArgumentError || rethrow()
                continue
            end
            ST.integerexpr(bound) && isempty(_remaining_dependencies(bound, unavailable)) || continue
            ST.isnum(a,1) && push!(lows,bound)
            ST.isnum(a,-1) && push!(highs,bound)
        end
    end
    _minmax(:max, lows), _minmax(:min, highs)
end

function _guard(gates, body)
    isempty(gates) ? body : ST.Term(:guard, (Tuple(gates), body))
end

function _rewrite_sums(x::ST.Term, removed::Base.RefValue{Int})
    if x.op != :sum
        return _sum_rebuild(x.op, ST.maparg(t -> _rewrite_sums(t, removed), x.args))
    end
    domains = Tuple{ST.Term,ST.Term,ST.Term}[]
    body = x
    while body.op == :sum
        v, lo, hi, next = body.args
        push!(domains, (v, lo, hi)); body = next
    end
    names = [v.args[1] for (v, _, _) in domains]
    boundnames = Set(names)
    # Rectangular blocks may be regrouped. For dependent or shadowing binders,
    # keep the original binder and optimize its interior in its lexical scope.
    dependent = any(d -> !isempty(intersect(union(ST.freevars(d[2]), ST.freevars(d[3])), boundnames)), domains)
    if length(unique(names)) != length(names) || dependent ||
            any(d -> !ST.integerexpr(d[2]) || !ST.integerexpr(d[3]), domains)
        v, lo, hi, b = x.args
        return ST.Term(:sum, (v, lo, hi, _rewrite_sums(b, removed)))
    end
    body = _rewrite_sums(body, removed)
    multiplicity = ST.term(1)
    nonempty = ST.Term[]
    active = Tuple{ST.Term,ST.Term,ST.Term}[]
    for (v, lo, hi) in domains
        if !ST.depends(body, v)
            multiplicity *= _minmax(:max, (ST.term(0), hi-lo+1))
            push!(nonempty,ST.inrange(lo,lo,hi))
            removed[] += 1
        else
            push!(active, (v, lo, hi))
        end
    end
    # Preserve empty-sum semantics, including guarded undefined coefficients.
    any(d -> ST.isnum(d[2]) && ST.isnum(d[3]) && d[2].args[1] > d[3].args[1], domains) && return ST.term(0)
    fs = body.op == :mul ? collect(body.args) : ST.Term[body]
    indicators = filter(t -> t.op in (:range, :eq, :moddelta), fs)
    gates = all(_total_gate,indicators) ? indicators : ST.Term[]
    payload = ST.product(t for t in fs if !(t in gates))
    levels = [ST.Term[] for _ in 0:length(active)]
    positions = Dict(v.args[1] => j for (j, (v, _, _)) in enumerate(active))
    for g in gates
        level = maximum((get(positions, k, 0) for k in ST.freevars(g)); init=0)
        push!(levels[level+1], g)
    end
    out = ST.Term(:candidate, (_guard(last(levels), ST.Term(:payload, (payload,))),))
    for j in length(active):-1:1
        v, lo, hi = active[j]
        unavailable = Set(active[k][1].args[1] for k in j:length(active))
        lower, upper = _narrow_domain(v, lo, hi, gates, unavailable)
        out = ST.Term(:sum, (v, lower, upper, out))
        out = _guard(levels[j], out)
    end
    _guard(nonempty,multiplicity * out)
end

"""Specialize integer parameters, narrow range-guarded sums, and remove unused indices.

Only unit-affine range bounds are converted to loop bounds. Equality and
congruence indicators are retained (including all solutions/multiplicities).
Unknown constraints remain exact guards. No coefficient or q-binomial domain
condition is discarded. Binder order is preserved.
"""
function rewrite_finite_sums(x::ST.Term, c::ST.TaftContext,
                             env::AbstractDict=Dict{Symbol,Int}())
    e = _prepare_env(env)
    n = _integer_value(ST.evaluate_exact(c.N, e; maxterms=0))
    2 <= n <= typemax(Int) || throw(DomainError(n, "N must be an Int ≥ 2"))
    haskey(e, :N) && e[:N] != n && throw(ArgumentError("environment N does not match context N"))
    e[:N] = n
    specialized = _specialize_parameters(x,e)
    specialized = _fixed_integer_rules(specialized, Int(n))
    removed = Ref(0)
    rewritten = _rewrite_sums(specialized, removed)
    FiniteSumRewrite(rewritten, Int(n), e, _sumcount(x), _sumcount(rewritten), removed[])
end

rewrite_finite_sums(x::TaftExpression, n::Integer) =
    rewrite_finite_sums(x.expression, x.context, Dict(:N => n))
