# cf:threads/PJ261117/code/finite_factor_evaluation.jl @ 23ff0cbff — finite total local factors and weighted sums.
module FiniteFactorEvaluation
using Graphs: SimpleGraph, add_edge!, connected_components
export TableKernel, LocalFactor, Network, RunBudget, NotComputedError,
       coefficient, candidate_support, contract, eliminate

struct NotComputedError <: Exception
    reason::Symbol
end
Base.showerror(io::IO,e::NotComputedError)=print(io,"finite evaluation not computed: ",e.reason)
"Discrete evaluator work limit; construction, wall time and memory are outside this bound."
mutable struct RunBudget
    remaining::Int
    work::Int
    function RunBudget(n::Int=3_000_000)
        n>=0 || throw(ArgumentError("negative budget"))
        new(n,0)
    end
end
function charge!(r::RunBudget)
    r.remaining>0 || throw(NotComputedError(:budget))
    r.remaining-=1; r.work+=1
end

"Owned copy of a total local map. Duplicate contributions are added. Keep the internal table unchanged during evaluation."
struct TableKernel{T}
    dimensions::Tuple
    terms::Dict{Tuple,T}
end
function TableKernel(dimensions,rows,::Type{T}) where T
    dims=Tuple(Int.(dimensions)); all(>=(0),dims) || throw(ArgumentError("negative dimension"))
    terms=Dict{Tuple,T}()
    for (key,value) in rows
        k=Tuple(key)
        length(k)==length(dims) && all(i->k[i] isa Integer && 1<=k[i]<=dims[i],eachindex(k)) ||
            throw(ArgumentError("invalid local coordinate"))
        terms[k]=get(terms,k,zero(T))+convert(T,value)
    end
    TableKernel{T}(dims,terms)
end
function coefficient(k::TableKernel{T},x,r) where T
    charge!(r)
    get(k.terms,Tuple(x),zero(T))
end
candidate_support(k::TableKernel,domains,r)=keys(k.terms) # complete upper cover; zeros are allowed

struct LocalFactor{K}
    kernel::K
    variables::Vector{Int} # ordered ports; repeats preserve diagonal incidences
end
LocalFactor(k,v)=LocalFactor{typeof(k)}(k,Int.(collect(v)))
struct Network{T}
    domains::Vector{Vector{Int}}
    factors::Vector{LocalFactor}
    variables::Vector{Int}
    outputs::Vector{Int}
    scalar::T
end
function Network(domains,factors;variables=collect(eachindex(domains)),outputs=Int[],scalar=big(1)//big(1))
    ds=Vector{Int}[unique(Int.(collect(d))) for d in domains]
    vs=Int.(collect(variables)); out=Int.(collect(outputs))
    length(unique(vs))==length(vs) && all(i->1<=i<=length(ds),vs) && all(in(vs),out) ||
        throw(ArgumentError("invalid active/output indices"))
    length(unique(out))==length(out) || throw(ArgumentError("repeated output index"))
    fs=LocalFactor[f for f in factors]
    for f in fs
        length(f.variables)==length(f.kernel.dimensions) && all(in(vs),f.variables) ||
            throw(ArgumentError("invalid factor ports"))
        for (p,v) in enumerate(f.variables)
            all(i->1<=i<=f.kernel.dimensions[p],ds[v]) || throw(ArgumentError("incompatible port domain"))
        end
    end
    Network(ds,fs,vs,out,scalar)
end

function supported(f,domains,r,visit)
    for key in candidate_support(f.kernel,domains[f.variables],r)
        charge!(r)
        length(key)==length(f.variables) || throw(ArgumentError("invalid candidate arity"))
        all(p->key[p] in domains[f.variables[p]],eachindex(key)) || continue
        all(p->all(q->f.variables[p]!=f.variables[q] || key[p]==key[q],eachindex(key)),eachindex(key)) || continue
        iszero(coefficient(f.kernel,key,r)) && continue
        visit(key)
    end
end
function propagate!(factors,domains,r)
    changed=true
    while changed
        changed=false
        for f in factors
            vars=unique(f.variables); supports=Dict(v=>Set{Int}() for v in vars)
            found=Ref(false)
            supported(f,domains,r,key->begin
                found[]=true
                for (p,v) in enumerate(f.variables); push!(supports[v],key[p]); end
            end)
            found[] || return false
            # Install projections only after complete traversal; budget exceptions leave no partial projection.
            for v in vars
                next=filter(in(supports[v]),domains[v])
                changed |= next!=domains[v]; domains[v]=next
            end
        end
    end
    true
end
function solve(factors,domains,variables,unit,r)
    charge!(r)
    any(v->isempty(domains[v]),variables) && return zero(unit)
    propagate!(factors,domains,r) || return zero(unit)
    weight=unit; pending=LocalFactor[]
    for f in factors
        if all(v->length(domains[v])==1,f.variables)
            weight*=coefficient(f.kernel,Tuple(only(domains[v]) for v in f.variables),r)
        else
            push!(pending,f)
        end
    end
    iszero(weight) && return weight
    live=filter(v->length(domains[v])>1,variables)
    if isempty(pending)
        for v in live; weight*=length(domains[v]); end
        return weight
    end
    # Components reflect all coefficient dependencies, including factors with full support.
    graph=SimpleGraph(length(variables)); positions=Dict(v=>i for (i,v) in enumerate(variables))
    for f in pending
        vs=unique(f.variables)
        for v in vs[2:end]; add_edge!(graph,positions[first(vs)],positions[v]); end
    end
    parts=connected_components(graph)
    if length(parts)>1
        for part in parts
            vs=variables[part]
            fs=filter(f->!isempty(f.variables) && first(f.variables) in vs,pending)
            weight*=solve(fs,deepcopy(domains),vs,one(unit),r)
        end
        return weight
    end
    chosen=first(sort(live;by=v->(length(domains[v]),-count(f->v in f.variables,pending))))
    result=zero(unit)
    for x in domains[chosen]
        branch=deepcopy(domains); branch[chosen]=[x]
        result+=solve(pending,branch,variables,one(unit),r)
    end
    weight*result
end
function contract(n::Network;bindings=Dict{Int,Int}(),budget=RunBudget())
    all(in(keys(bindings)),n.outputs) || throw(ArgumentError("bind every output coordinate"))
    all(in(n.variables),keys(bindings)) || throw(ArgumentError("binding outside active indices"))
    domains=deepcopy(n.domains)
    for (v,x) in bindings
        x in domains[v] || throw(ArgumentError("binding outside domain"))
        domains[v]=[x]
    end
    n.scalar*solve(n.factors,domains,n.variables,one(n.scalar),budget)
end

"Generic elimination result; coefficient evaluation reuses the same evaluator and budget."
struct EliminatedKernel{N}
    dimensions::Tuple
    network::N
end
coefficient(k::EliminatedKernel,x,r)=contract(k.network;bindings=Dict(zip(k.network.outputs,x)),budget=r)
candidate_support(k::EliminatedKernel,domains,r)=Iterators.product(domains...)
function eliminate(n::Network,v::Int)
    v in n.variables && !(v in n.outputs) || throw(ArgumentError("eliminate a summed index"))
    affected=filter(f->v in f.variables,n.factors)
    others=filter(f->!(v in f.variables),n.factors)
    boundary=sort!(setdiff(unique(reduce(vcat,(f.variables for f in affected);init=Int[])),[v]))
    sub=Network(n.domains,affected;variables=vcat([v],boundary),outputs=boundary,scalar=one(n.scalar))
    dims=Tuple(maximum(n.domains[i];init=0) for i in boundary)
    push!(others,LocalFactor(EliminatedKernel(dims,sub),boundary))
    Network(n.domains,others;variables=filter(!=(v),n.variables),outputs=n.outputs,scalar=n.scalar)
end
end
