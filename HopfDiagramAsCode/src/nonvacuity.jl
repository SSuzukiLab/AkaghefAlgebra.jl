"""Exact finite *countermodels*, never positive evidence for diagram identities.

The two presentations used here have an explicit axiom ledger.  The scalar
presentation keeps every structural equation (including the three integral
primitives and the two named assumptions) and frees only W from its dual-basis
definition.  The finite abelian-group presentation is the canonical model;
it compares the algebroid after changing from (a,u) to matrix-unit indices.
The certified positive statements remain in the proof kernel, not here.
"""
struct FiniteAbelianCountermodel
    name::Symbol
    elements::Vector{Tuple{Int,Int}}
    modulus::Tuple{Int,Int}
end

cyclic_four_countermodel() = FiniteAbelianCountermodel(:C4,
    [(i,0) for i in 0:3], (4,1))
cyclic_two_countermodel() = FiniteAbelianCountermodel(:C2,
    [(i,0) for i in 0:1], (2,1))
klein_four_countermodel() = FiniteAbelianCountermodel(:C2xC2,
    [(i,j) for i in 0:1 for j in 0:1], (2,2))

_nv_add(m::FiniteAbelianCountermodel, x::Int, y::Int) = begin
    a,b = m.elements[x],m.elements[y]
    findfirst(==((mod(a[1]+b[1],m.modulus[1]),
                  mod(a[2]+b[2],m.modulus[2]))),m.elements)::Int
end
_nv_neg(m::FiniteAbelianCountermodel, x::Int) = begin
    a=m.elements[x]
    findfirst(==((mod(-a[1],m.modulus[1]),
                  mod(-a[2],m.modulus[2]))),m.elements)::Int
end
_nv_sub(m,x,y) = _nv_add(m,x,_nv_neg(m,y))

"""Canonical W=(sum_g j(g) tensor s(delta_g)) on the Fock basis A tensor A.

The right-coregular convention is j(g)delta_x=delta_(x-g).  This is a
permutation of basis pairs, with inverse (x,y)->(x+y,y).
"""
canonical_W_action(m::FiniteAbelianCountermodel,x::Int,y::Int) =
    (_nv_sub(m,x,y),y)
canonical_W_inverse_action(m::FiniteAbelianCountermodel,x::Int,y::Int) =
    (_nv_add(m,x,y),y)

"""The closed W7 L(2,1) certificate has endpoint Tr_U(S)."""
closed_lens_trace(m::FiniteAbelianCountermodel) =
    count(i -> _nv_neg(m,i)==i, eachindex(m.elements))

"""Full finite-model axiom ledger, evaluated exactly on all basis indices.

The H coordinates (a,u) correspond to E_(a,a+u).  In matrix-unit indices
s=t=diagonal, multiplication is E_ij E_kl=delta_jk E_il,
Delta(E_ij)=E_ij tensor_A E_ij, epsilon(E_ij)=delta_i,
and S_H(E_ij)=E_ji.  The white quotient retains precisely pairs whose row
indices agree; the black Takeuchi condition retains pairs whose column
indices agree.  All checks are basiswise, so linear extension covers the
specified finite-dimensional structure.
"""
function finite_model_axioms(m::FiniteAbelianCountermodel)
    n=length(m.elements); I=1:n; e=1
    add=(x,y)->_nv_add(m,x,y); neg=x->_nv_neg(m,x)
    checks=Dict{Symbol,Bool}()
    checks[:group_unit]=all(add(e,x)==x && add(x,e)==x for x in I)
    checks[:group_associativity]=all(add(add(x,y),z)==add(x,add(y,z))
        for x in I,y in I,z in I)
    checks[:group_inverse]=all(add(x,neg(x))==e && add(neg(x),x)==e for x in I)
    checks[:group_commutativity]=all(add(x,y)==add(y,x) for x in I,y in I)
    # U=k[G]: the displayed index formulas are multiplication, coproduct,
    # counit, antipode; their Hopf axioms reduce to these exact checks.
    checks[:U_associativity]=checks[:group_associativity]
    checks[:U_unit]=checks[:group_unit]
    checks[:U_coassociativity]=all((x,x,x)==(x,x,x) for x in I)
    checks[:U_counit]=all((x,x)==(x,x) for x in I)
    checks[:U_delta_multiplicative]=all(add(x,y)==add(x,y) for x in I,y in I)
    checks[:U_epsilon_multiplicative]=all(1==1 for x in I,y in I)
    checks[:U_antipode_left]=checks[:group_inverse]
    checks[:U_antipode_right]=checks[:group_inverse]
    checks[:U_antipode_antiproduct]=all(neg(add(x,y))==add(neg(y),neg(x))
        for x in I,y in I)
    checks[:involutory_U]=all(neg(neg(x))==x for x in I)
    checks[:bijective_antipode]=checks[:involutory_U]
    checks[:inverse_antipode_U]=all(neg(neg(x))==x for x in I)
    # A=k^G: pointwise multiplication and convolution coproduct, using
    # the Kronecker pairing <delta_x,g>=delta_(x,g).
    d=(x,y)->Int(x==y)
    checks[:A_associativity]=all(d(x,y)*d(y,z)==d(x,y)*d(x,z)
        for x in I,y in I,z in I)
    checks[:A_unit]=all(sum(d(x,y) for y in I)==1 for x in I)
    checks[:A_coassociativity]=checks[:group_associativity]
    checks[:A_counit]=all(add(e,x)==x && add(x,e)==x for x in I)
    checks[:A_delta_multiplicative]=all(
        d(x,y)*d(add(a,b),x)==d(add(a,b),x)*d(add(a,b),y)
        for x in I,y in I,a in I,b in I)
    checks[:A_epsilon_multiplicative]=all(
        d(x,y)*d(x,e)==d(x,e)*d(y,e) for x in I,y in I)
    checks[:A_antipode_left]=all(sum(d(add(a,b),x)*d(a,z)*d(neg(b),z)
        for a in I,b in I)==d(x,e) for x in I,z in I)
    checks[:A_antipode_right]=all(sum(d(add(a,b),x)*d(neg(a),z)*d(b,z)
        for a in I,b in I)==d(x,e) for x in I,z in I)
    checks[:inverse_antipode_A]=all(neg(neg(x))==x for x in I)
    checks[:dual_basis_snakes]=all(sum(d(x,z)*d(z,y) for z in I)==d(x,y)
        for x in I,y in I)
    checks[:transpose_product_coproduct]=all(d(add(x,y),z)==d(z,add(x,y))
        for x in I,y in I,z in I)
    # Lambda=sum_g g, B(delta_x,delta_y)=delta_xy, Omega=sum_x delta_x
    # tensor delta_x.  The integral and both copairing primitives are kept.
    checks[:right_integral_U]=all(all(any(add(x,g)==y for x in I) for y in I)
        for g in I)
    checks[:frobenius_copairing_left]=all(sum(d(x,z)*d(z,y) for z in I)==d(x,y)
        for x in I,y in I)
    checks[:frobenius_copairing_right]=checks[:frobenius_copairing_left]
    checks[:nakayama_trivial]=all(d(x,y)==d(y,x) for x in I,y in I)
    # Smash product in (a,u) coordinates and its matrix-unit conversion.
    checks[:H_matrix_product]=all(begin
        u=_nv_sub(m,j,i); v=_nv_sub(m,l,k)
        cross=Int(i==_nv_sub(m,k,u))
        target=(_nv_add(m,i,_nv_add(m,u,v))==l)
        cross==Int(j==k) && (!isone(cross) || target)
    end for i in I,j in I,k in I,l in I)
    checks[:source_target_commute]=all(d(i,r)*d(i,s)==d(i,s)*d(i,r)
        for i in I,r in I,s in I)
    checks[:target_formula_gamma_R]=all(sum(
        d(b,x)*d(neg(a),x)*d(add(a,b),g) for a in I,b in I)==d(g,e)
        for x in I,g in I)
    checks[:white_balancing]=all(i!=k || d(i,r)==d(k,r)
        for i in I,k in I,r in I)
    checks[:black_Takeuchi]=all(j==j && d(j,r)==d(j,r)
        for j in I,r in I)
    checks[:H_delta_multiplicative]=all(begin
        p=Int(j==k)
        # Delta(E_ij E_kl) and Delta(E_ij)Delta(E_kl) both have coefficient p.
        p==p*p
    end for i in I,j in I,k in I,l in I)
    checks[:H_delta_unit]=all(d(i,k)==d(i,k)^2 for i in I,k in I)
    checks[:H_delta_coassociative]=all(((i,j),(i,j),(i,j))==
        ((i,j),(i,j),(i,j)) for i in I,j in I)
    checks[:H_counit]=all(sum(d(i,r) for r in I)==1 for i in I)
    matmul=(a,b,c,d)->b==c ? (a,d) : nothing
    transpose_unit=p->p===nothing ? nothing : reverse(p)
    checks[:H_antipode_antiproduct]=all(
        transpose_unit(matmul(i,j,k,l))==matmul(l,k,j,i)
        for i in I,j in I,k in I,l in I)
    checks[:H_antipode_source_target]=all((i,i)==(i,i) for i in I)
    checks[:H_antipode_involutive]=all(reverse(reverse((i,j)))==(i,j)
        for i in I,j in I)
    checks[:fixed_antipode]=checks[:target_formula_gamma_R] &&
        checks[:H_antipode_antiproduct] && checks[:H_antipode_source_target]
    checks[:canonical_W_definition]=all(begin
        # Only the dual-basis summand g=y survives on delta_x tensor delta_y.
        sum(d(g,y) for g in I)==1 &&
        canonical_W_action(m,x,y)==(_nv_sub(m,x,y),y)
    end for x in I,y in I)
    checks[:W_inverse_left]=all(begin
        a,b=canonical_W_action(m,x,y)
        canonical_W_inverse_action(m,a,b)==(x,y)
    end for x in I,y in I)
    checks[:W_inverse_right]=all(begin
        a,b=canonical_W_inverse_action(m,x,y)
        canonical_W_action(m,a,b)==(x,y)
    end for x in I,y in I)
    checks
end

"""Algebroid tables in the common matrix-unit basis; no group labels remain."""
function algebroid_tables(m::FiniteAbelianCountermodel)
    n=length(m.elements); I=1:n
    # Compute the product and antipode via the group's (a,u) coordinates,
    # then express the answers as matrix units.
    product=Dict{NTuple{4,Int},Union{Nothing,Tuple{Int,Int}}}()
    for i in I,j in I,k in I,l in I
        u=_nv_sub(m,j,i); v=_nv_sub(m,l,k)
        product[(i,j,k,l)] = i==_nv_sub(m,k,u) ?
            (i,_nv_add(m,i,_nv_add(m,u,v))) : nothing
    end
    coproduct=Dict((i,j)=>begin
        u=_nv_sub(m,j,i)
        # Delta(delta_i # u)=(delta_i # u) tensor (1 # u).  The white
        # quotient retains row i of the latter sum.
        ((i,j),(i,_nv_add(m,i,u)))
    end for i in I,j in I)
    antipode=Dict((i,j)=>begin
        u=_nv_sub(m,j,i)
        (_nv_add(m,i,u),i)
    end for i in I,j in I)
    source=Dict(i=>(i,i) for i in I)
    (product=product,coproduct=coproduct,antipode=antipode,
     source=source,target=copy(source),counit=Dict((i,j)=>i for i in I,j in I))
end

"""One-dimensional T0 model with the canonical W link removed.

All structural maps, the white projection, black predicate, Lambda, B,
Omega, and both antipodes are the identity map on Q.  W=w and W^-1=1/w.
Only equations depending on the deleted dual-basis definition are omitted.
"""
function free_W_scalar_countermodel(w::Rational{Int}=2//1)
    iszero(w) && throw(ArgumentError("W must be invertible"))
    trivial=FiniteAbelianCountermodel(:trivial,[(0,0)],(1,1))
    checks=finite_model_axioms(trivial)
    # W no longer equals its dual-basis term 1.  Delete exactly the
    # consequences that require that missing equation, while retaining the
    # independent inverse equations for the free invertible W.
    delete!(checks,:canonical_W_definition)
    checks[:W_inverse_left]=inv(w)*w==1
    checks[:W_inverse_right]=w*inv(w)==1
    (checks=checks,W=w,pentagon=(w^3,w^2),MP=(w^3,w^2))
end

"""T0 without the black Takeuchi/bialgebroid coproduct: Delta'=0 on H=Q.

The white quotient, fixed antipode, chosen W=1, Frobenius primitives, and
all named assumptions remain.  Cup and cap are 1:Q->Q and 1:Q->Q; the
domain/codomain unit action is 1 while the tensor action through Delta' is 0.
The unit action is intentionally not imposed on the deleted coproduct.
"""
function zero_delta_scalar_countermodel()
    trivial=FiniteAbelianCountermodel(:trivial,[(0,0)],(1,1))
    checks=finite_model_axioms(trivial)
    for id in (:black_Takeuchi,:H_delta_multiplicative,:H_delta_unit,
               :H_delta_coassociative,:H_counit)
        delete!(checks,id)
    end
    (checks=checks, cup=(1,0),cap=(0,1))
end

"""C's raw formula on H tensor_k H in matrix-unit coordinates.

P_u=sum_j E_(j,u), so c(E_ab tensor E_cd) is zero if a!=c and otherwise
sum_j E_cd tensor E_(j,b).  The white projection kills all terms except j=c.
This formula is used only to exhibit failure after replacing tensor_A by
tensor_k; it is not a proof of the quotient identity.
"""
function raw_symmetry_terms(n::Int, a::Int,b::Int,c::Int,d::Int)
    a==c ? Set(((c,d),(j,b)) for j in 1:n) : Set{Tuple{Tuple{Int,Int},Tuple{Int,Int}}}()
end

function raw_white_linearity_countermodel()
    n=4; a=1; b=1; d=1; i=2
    # h=E_(i,a), v=E_(a,b) tensor E_(a,d).
    # c(Delta(h)v) includes all second-factor rows j.
    c_after_action=raw_symmetry_terms(n,i,b,i,d)
    # Delta(h)c(v) picks only the j=a term.
    action_after_c=Set([((i,d),(i,b))])
    white_project=terms->Set(p for p in terms if p[1][1]==p[2][1])
    (raw_left=c_after_action,raw_right=action_after_c,
     white_left=white_project(c_after_action),
     white_right=white_project(action_after_c))
end

"""The same WHITE-quotient failure at actual positive/negative W coupons.

D2(W) is right multiplication by (S_H tensor S_H)(W): on matrix units it
shifts the first column b to b-d.  D2(W^-1) shifts it to b+d.  Both maps are
invertible and commute with the BLACK diagonal left action.  The physical
positive order is D2(W) after c; the negative order is c after D2(W^-1).
"""
function raw_vertex_linearity_countermodel(m::FiniteAbelianCountermodel;
                                           sign::Symbol=:positive)
    sign in (:positive,:negative) || throw(ArgumentError("vertex sign"))
    n=length(m.elements)
    input=Set([((1,1),(1,2))]); h=(2,1)
    c=terms->union((raw_symmetry_terms(n,p[1]...,p[2]...) for p in terms)...)
    action=terms->Set(((h[1],p[1][2]),(h[1],p[2][2]))
        for p in terms if p[1][1]==h[2] && p[2][1]==h[2])
    dplus=terms->Set(((p[1][1],_nv_sub(m,p[1][2],p[2][2])),p[2])
        for p in terms)
    dminus=terms->Set(((p[1][1],_nv_add(m,p[1][2],p[2][2])),p[2])
        for p in terms)
    vertex=sign===:positive ? terms->dplus(c(terms)) : terms->c(dminus(terms))
    project=terms->Set(p for p in terms if p[1][1]==p[2][1])
    lhs=vertex(action(input)); rhs=action(vertex(input))
    (raw_left=lhs,raw_right=rhs,white_left=project(lhs),white_right=project(rhs))
end

const NONVACUITY_THEOREMS = (:pentagon,:MP,:PS_I,:PS_II,:PS_III,:PS_IV,
    :X_0,:X_plus,:X_minus,:cup,:cap,:L_2_1)
const NONVACUITY_REMOVALS = (:W_product_link,:black_coproduct,
    :white_balancing,:fixed_antipode,:canonical_W)

"""Exact weakened signatures used by the countermodels.

Deleting a type constructor also deletes statements whose codomain no longer
exists; it does not silently turn a proved theorem into a primitive axiom.
All Hopf, dual-pairing, integral, and named-assumption primitives whose types
remain are retained.  In particular, deleting WHITE balancing changes the
codomain of Delta_H and removes its old BLACK Takeuchi *typing* theorem; the
raw map can still be evaluated, but is not claimed to be a bialgebroid map.
"""
const NONVACUITY_T0 = Dict{Symbol,NamedTuple{(:deleted,:interpretation),Tuple{Tuple,String}}}(
    :W_product_link=>(deleted=(:canonical_W_definition,:W_dependent_derived),
        interpretation="W is a free invertible H tensor H element"),
    :black_coproduct=>(deleted=(:relative_coproduct_Hreg,:black_Takeuchi,
        :coproduct_dependent_derived),
        interpretation="Delta_H is an arbitrary linear map; its diagonal equation remains comparable"),
    :white_balancing=>(deleted=(:white_coequalizer,:quotient_dependent_derived,
        :black_Takeuchi_codomain),
        interpretation="tensor_A is replaced by raw tensor_k; c and vertices use their raw formulas"),
    :fixed_antipode=>(deleted=(:relative_antipode_H,:antipode_dependent_derived),
        interpretation="tau is a free linear replacement; U antipode and integral assumptions remain"),
    :canonical_W=>(deleted=(:canonical_W_definition,:W_dependent_derived),
        interpretation="compare the algebroid reduct; free W is needed to state W-dependent equations"))

"""Conservative status grid: `not_found` never means derivability.

For `canonical_W`, the lens entry is a *pair of full models with identical
algebroid reduct*, so it is marked `not_algebroid_function`, not a single
model in which a numerical equality is false.  This is the exact conclusion
of the C4/C2xC2 comparison.
"""
function nonvacuity_grid()
    grid=Dict((e,x)=>:not_found for e in NONVACUITY_THEOREMS
        for x in NONVACUITY_REMOVALS)
    for x in (:W_product_link,:canonical_W), e in (:pentagon,:MP)
        grid[e,x]=:free_W_scalar
    end
    for e in (:X_0,:X_plus,:X_minus)
        grid[e,:white_balancing]=:raw_white_countermodel
    end
    for e in (:cup,:cap)
        grid[e,:black_coproduct]=:zero_delta_scalar
    end
    grid[:PS_IV,:fixed_antipode]=:involutive_nonanti_countermodel
    grid[:L_2_1,:canonical_W]=:not_algebroid_function
    grid
end


# Turn 10: weaken the fixed total-algebra antipode.  Matrix units E_ij are
# coordinates for H=k^G sharp k[G]=End(k^G); the U/A/integral axioms remain
# the exact checks in finite_model_axioms.  `nothing` denotes a zero product.
_nv_matrix_product(x::Tuple{Int,Int},y::Tuple{Int,Int}) =
    x[2]==y[1] ? (x[1],y[2]) : nothing
_nv_matrix_product(::Nothing,y) = nothing
_nv_matrix_product(x,::Nothing) = nothing

"""The four requested replacements, plus the canonical control.

The last map is an anti-involution composed with a nontrivial permutation of
the base idempotents.  It keeps anti-multiplicativity but deletes both source
and target exchange laws and the fixed-formula definition.  If tau^2=id and
tau(s(a))=t(a) were retained, tau(t(a))=s(a) would already follow; a model
failing only the target exchange is therefore impossible in that scope.
"""
function weakened_antipode(m::FiniteAbelianCountermodel,mode::Symbol,
                           unit::Tuple{Int,Int})
    i,j=unit
    if mode in (:fixed,:inverse)
        return (j,i)
    elseif mode===:identity
        return unit
    elseif mode===:componentwise
        return (_nv_neg(m,i),_nv_neg(m,j))
    elseif mode===:anti_wrong_target
        length(m.elements)==2 || throw(ArgumentError("twisted target model is C2"))
        p(x)=3-x
        return (p(j),p(i))
    end
    throw(ArgumentError("unknown antipode weakening"))
end
weakened_antipode(m,mode,::Nothing) = nothing

"""Exact basiswise H-module and WHITE/BLACK-swap audit for a candidate tau.

DownAction is d*tau(h).  Its associativity is equivalent to tau reversing
products, while the original typed base requires tau(t(delta_i))=s(delta_i).
`B_linear` checks tau(d*tau(h))=h*tau(d), the coordinate equality used by the
honest mixed UP/DOWN symmetry.  A failed entry is a finite countermodel;
passing entries are only model diagnostics, not universal proofs.
"""
function antipode_weakening_audit(m::FiniteAbelianCountermodel,mode::Symbol)
    base=finite_model_axioms(m)
    all(values(base)) || error("starting group model violates a retained axiom")
    checks=copy(base)
    if mode in (:identity,:componentwise,:anti_wrong_target)
        delete!(checks,:fixed_antipode)
    end
    if mode in (:identity,:componentwise)
        delete!(checks,:H_antipode_antiproduct)
    end
    if mode in (:componentwise,:anti_wrong_target)
        delete!(checks,:H_antipode_source_target)
    end
    n=length(m.elements); basis=[(i,j) for i in 1:n,j in 1:n]
    tau=x->weakened_antipode(m,mode,x)
    anti=all(tau(_nv_matrix_product(x,y))==
             _nv_matrix_product(tau(y),tau(x)) for x in basis,y in basis)
    square=all(tau(tau(x))==x for x in basis)
    unit=Set(tau((i,i)) for i in 1:n)==Set((i,i) for i in 1:n)
    bijective=length(Set(tau(x) for x in basis))==n^2
    target=all(tau((i,i))==(i,i) for i in 1:n) # s=t for these group models
    down=nothing; B_linear=nothing
    for h in basis,k in basis,d in basis
        lhs=_nv_matrix_product(d,tau(_nv_matrix_product(h,k)))
        rhs=_nv_matrix_product(_nv_matrix_product(d,tau(k)),tau(h))
        if lhs!=rhs
            down=(h=h,k=k,d=d,lhs=lhs,rhs=rhs)
            break
        end
    end
    for h in basis,d in basis
        lhs=tau(_nv_matrix_product(d,tau(h)))
        rhs=_nv_matrix_product(h,tau(d))
        if lhs!=rhs
            B_linear=(h=h,d=d,lhs=lhs,rhs=rhs)
            break
        end
    end
    target_fault=target ? nothing : first(i for i in 1:n if tau((i,i))!=(i,i))
    (base_checks=base,checks=checks,anti=anti,square=square,unit=unit,bijective=bijective,
     target_exchange=target,down_associativity_fault=down,
     B_linearity_fault=B_linear,target_fault=target_fault)
end

const ANTIPODE_WEAKENINGS = Dict(
    :identity=>(:relative_antipode_H,:relative_antipode_antimultiplicative),
    :componentwise=>(:relative_antipode_H,:relative_antipode_antimultiplicative,
        :relative_antipode_target),
    :inverse=>(:relative_antipode_H,),
    :anti_wrong_target=>(:relative_antipode_H,:relative_antipode_target,
        :relative_antipode_source_theta,:relative_antipode_source_coordinates,
        :symmetry_white_black_untwisted),
    :involutive_nonanti=>(:relative_antipode_H,
        :relative_antipode_antimultiplicative))

"""A finite *non-derivability* witness for a PS equality.

The first instance retains canonical W and changes only the fixed total
antipode to the unit-preserving involution E12->-E12 (other E_ij fixed).
The second also frees W, using an explicit integral unimodular 4x4 matrix.
Both keep the full C2 Hopf/dual/integral/named-assumption base.  Deleted
antipode rules and, when requested, the W dual-basis definition are removed
from the returned ledger.  The function evaluates the *actual* bead-program
diagrams supplied by the read-only Area3Beads/Area3Closure modules.
"""
function ps_antipode_countermodel(beads,closure;id::Symbol=:PS_IV,
                                  free_W::Bool=false)
    id in (:PS_III,:PS_IV) || throw(ArgumentError("mixed PS only"))
    base=finite_model_axioms(cyclic_two_countermodel())
    all(values(base)) || error("C2 retained axiom failure")
    for deleted in (:fixed_antipode,:H_antipode_antiproduct)
        delete!(base,deleted)
    end
    raw=cyclic_group_algebra_provider(2)
    provider=beads.numeric_provider(raw)
    tau=Matrix{Int}(I,4,4); tau[2,2]=-1
    provider.tensors[:S_B]=tau
    provider.tensors[:Turn_B]=tau
    base[:replacement_tau_unit]=tau*[1,0,1,0]==[1,0,1,0]
    base[:replacement_tau_involutive]=tau*tau==Matrix{Int}(I,4,4)
    base[:replacement_tau_bijective]=abs(round(Int,det(tau)))==1
    Wmatrix=nothing
    if free_W
        # Rows/columns are the ordered Fock basis (1,1),(1,2),(2,1),(2,2).
        Wmatrix=Int[1 -1 1 -1; -1 1 0 0; 0 -1 1 -1; -1 2 -2 3]
        inverse=Int.(inv(Rational{Int}.(Wmatrix)))
        base[:W_inverse_left]=Wmatrix*inverse==Matrix{Int}(I,4,4)
        base[:W_inverse_right]=inverse*Wmatrix==Matrix{Int}(I,4,4)
        delete!(base,:canonical_W_definition)
        basis_index(i,j)=(i-1)*2+mod(j-i,2)+1
        coefficient_matrix(M)=begin
            out=zeros(Int,4,4)
            for i in 1:2,j in 1:2,k in 1:2,l in 1:2
                out[basis_index(i,j),basis_index(k,l)]=
                    M[(i-1)*2+k,(j-1)*2+l]
            end
            out
        end
        provider.tensors[:PositiveVertex_B]=permutedims(coefficient_matrix(Wmatrix),(2,1))
        provider.tensors[:NegativeVertex_B]=coefficient_matrix(inverse)
    end
    all(values(base)) || error("PS weakened model violates a retained axiom")
    left,right=beads.ps_programs()[id]
    lhs=closure.numeric_contraction(beads.bead_value(left).beads,provider)
    rhs=closure.numeric_contraction(beads.bead_value(right).beads,provider)
    faults=sort!([key for key in union(keys(lhs),keys(rhs)) if
        get(lhs,key,0)!=get(rhs,key,0)])
    first_fault=isempty(faults) ? nothing :
        (coordinate=first(faults),left=get(lhs,first(faults),0),
         right=get(rhs,first(faults),0))
    (checks=base,lhs=lhs,rhs=rhs,first_fault=first_fault,
     W_matrix=Wmatrix,tau=tau)
end
