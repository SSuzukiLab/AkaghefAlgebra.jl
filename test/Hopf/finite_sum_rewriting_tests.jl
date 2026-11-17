using Test
import AkaghefAlgebra.SymbolicTaft as SR
import AkaghefAlgebra.TaftEvaluation as ER

# cf:lib/algebra.jl/src/Hopf/SymbolicTaft.jl evaluate_exact — original interpreter oracle.
@testset "finite-sum range rewriting" begin
    N=SR.integer(:N); ctx=SR.TaftContext(N)
    compare(f,n;env=Dict{Symbol,Int}()) = begin
        e=merge(env,Dict(:N=>n))
        plan=ER.rewrite_finite_sums(f,ctx,e)
        actual=ER.evaluate_fast(ER.compile_fast(plan.expression),n,e;maxterms=100_000)
        expected=SR.evaluate_exact(f,ctx,e;maxterms=100_000)
        @test actual==expected
        plan
    end
    # Offset ranges, both signs, constraints with the target in an endpoint,
    # equality/congruence multiplicities, and domains wider than one period.
    for n in 2:7, b in -2:2
        f=SR.finite_sum(:outer,-2,n+1) do a
            SR.finite_sum(:inner,-3,n+2) do x
                SR.inrange(a-x,0,n-1)*SR.inrange(a,0,a-x+b)*
                    SR.phase(ctx,a+2x)*(x+4)
            end
        end
        compare(f,n)
        g=SR.finite_sum(:i,-8,9) do i
            SR.moddelta(ctx,2i-b)*SR.eqdelta(i^2,i^2)*(i+10)
        end
        compare(g,n)
    end
    # A chain becomes triangular bounds without recognizing an example family.
    f=SR.finite_sum(:a,0,4) do a
        SR.finite_sum(:b,0,4) do b
            SR.finite_sum(:c,0,4) do c
                SR.inrange(a-b,0,4)*SR.inrange(a-b,0,a-c)*(a+b+c+1)
            end
        end
    end
    plan=compare(f,5)
    counts=ER.evaluate_fast(ER.compile_fast(plan.expression),5,Dict(:N=>5);details=true)
    @test counts.candidates < 5^3
    @test counts.evaluated_terms <= counts.candidates
    # Independence occurs only after specializing the actual modulus.
    f=SR.finite_sum(:i,0,4) do i
        SR.phase(ctx,10i)*SR.Term(:mod,(10i+3,N))
    end
    @test compare(f,5).indices_after==0
    @test compare(f,3).indices_after==1
    for n in 2:7
        # In particular at even N, tri(mod(i,N)) cannot become tri(i).
        f=SR.finite_sum(:i,0,2n+1) do i
            SR.phase(ctx,SR.Term(:tri,(SR.Term(:mod,(i,N)),)))
        end
        compare(f,n)
    end
    # Exact domain guards must run before undefined q-binomial coefficients.
    f=SR.finite_sum(:i,0,6) do i
        SR.inrange(i,0,2)*SR.qchoose(ctx,2-i,0)
    end
    compare(f,5)
    bad=SR.finite_sum(:i,0,6) do i
        SR.qchoose(ctx,2-i,0)
    end
    @test_throws DomainError SR.evaluate_exact(bad,ctx,Dict(:N=>5))
    plan=ER.rewrite_finite_sums(bad,ctx,Dict(:N=>5))
    @test_throws DomainError ER.evaluate_fast(ER.compile_fast(plan.expression),5,Dict(:N=>5))
    # A partial indicator is not hoisted across another predicate.
    partial=SR.finite_sum(:i,0,2) do i
        SR.eqdelta(SR.Term(:mod,(i,SR.term(0))),0)*SR.inrange(i,3,4)
    end
    @test_throws DivideError SR.evaluate_exact(partial,ctx,Dict(:N=>5))
    plan=ER.rewrite_finite_sums(partial,ctx,Dict(:N=>5))
    @test_throws DivideError ER.evaluate_fast(ER.compile_fast(plan.expression),5,Dict(:N=>5))
    # Empty/shifted domains, a genuinely independent sum, dependent bounds,
    # and explicitly shadowed binders retain cardinality and lexical scope.
    for (lo,hi) in ((3,1),(-3,2),(0,0))
        f=SR.finite_sum(_->SR.term(7),:i,lo,hi)
        compare(f,5)
    end
    f=SR.finite_sum(:i,0,4) do i
        SR.finite_sum(_->i+1,:j,-1,i)
    end
    compare(f,5)
    f=SR.finite_sum(:i,-3,3) do i
        SR.finite_sum(_->SR.qchoose(ctx,i,0),:j,0,i)
    end
    compare(f,5)
    # Specializing a free parameter must not evaluate an inverse behind an
    # empty sum or a zero domain guard.
    z=SR.integer(:z)
    f=SR.finite_sum(_->SR.Term(:pow,(z,BigInt(-1))),:i,2,1)
    compare(f,5;env=Dict(:z=>0))
    f=SR.finite_sum(:i,0,3) do i
        SR.inrange(i,1,3)*SR.Term(:pow,(i,BigInt(-1)))
    end
    compare(f,5)
    i=SR.integer(:shadow)
    f=SR.Term(:sum,(i,SR.term(0),SR.term(2),
        SR.Term(:sum,(i,SR.term(0),SR.term(2),i))))
    compare(f,5)
    # Unsupported/nonunit constraints stay as exact predicates.
    for n in 2:7
        f=SR.finite_sum(:i,0,n+2) do i
            SR.inrange(2i+1,2,n)*SR.phase(ctx,i)
        end
        compare(f,n)
    end
    @test_throws ArgumentError ER.rewrite_finite_sums(SR.phase(ctx,N),ctx,Dict(:N=>2.5))
    wrong=SR.phase(ctx,SR.term(1//2))
    plan=ER.rewrite_finite_sums(wrong,ctx,Dict(:N=>5))
    @test_throws DomainError ER.evaluate_fast(ER.compile_fast(plan.expression),5,Dict(:N=>5))
    plan=ER.rewrite_finite_sums(f,ctx,Dict(:N=>5))
    @test_throws ArgumentError ER.evaluate_fast(ER.compile_fast(plan.expression),5,Dict(:N=>5);maxterms=0)
end
