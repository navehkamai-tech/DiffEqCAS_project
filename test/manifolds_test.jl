using Test, LinearAlgebra, Symbolics

import DiffEqCAS as TensorCode
using DiffEqCAS.SmoothManifolds
import DomainSets as DS
using DomainSets: OpenInterval, ×

function sphere()
    S2 = Manifold(:S2, 2)
    add_chart!(S2, :sph, (:θ, :φ); domain=OpenInterval(0, π) × OpenInterval(-π, π), periods=(0, 2π))
    add_chart!(S2, :N, (:u, :v))      # stereographic from the north pole (misses it)
    add_chart!(S2, :S, (:p, :q))      # stereographic from the south pole
    inversion(u, v) = (u / (u^2 + v^2), v / (u^2 + v^2))
    add_overlap!(S2, :N => :S, inversion, inversion)
    add_overlap!(S2, :sph => :N,
        (θ, φ) -> (cot(θ / 2) * cos(φ), cot(θ / 2) * sin(φ)),
        (u, v) -> (2atan(1, sqrt(u^2 + v^2)), atan(v, u)))
    add_overlap!(S2, :sph => :S,
        (θ, φ) -> (tan(θ / 2) * cos(φ), tan(θ / 2) * sin(φ)),
        (p, q) -> (2atan(sqrt(p^2 + q^2)), atan(q, p)))
    add_frame!(S2, :sph, :onb, (θ, φ) -> [1 0; 0 1/sin(θ)])
    add_atlas!(S2, :stereo, :N => (u, v) -> u^2 + v^2 <= 1, :S => (p, q) -> p^2 + q^2 < 1)
    return S2
end

@testset "manifolds" begin
    S2 = sphere()
    @test check(S2) == []

    @testset "points" begin
        p = point(S2, :sph, 1.0, 0.5)
        @test change_chart(change_chart(p, :N), :sph) ≈ p
        @test p ≈ change_chart(p, :S)
        @test point(S2, :sph, 1.0, 0.5 + 2π) ≈ p
        @test_throws DomainError point(S2, :sph, 4.0, 0.0)
        south = point(S2, :N, 0, 0)
        @test incharts(south) == [:N]
        @test_throws DomainError coords(south, :sph)
        @test canonical(p, :stereo).chart == :S      # θ = 1 is in the northern hemisphere
    end

    @testset "Jacobians and frames, against the tensor code" begin
        p = point(S2, :sph, 1.0, 0.5)
        @test jacobian(p, :sph => :N) * jacobian(p, :N => :sph) ≈ I
        V = TensorCode.FreeSpace(Float64, 2, :TS2)
        g = TensorCode.Tensor(V, "dd", [1 0; 0 sin(1.0)^2])          # round metric in (θ, φ)
        gN = TensorCode.change_basis(g, V, frame_change(p, :sph => :N))
        u, v = coords(p, :N)
        @test gN.data ≈ 4 / (1 + u^2 + v^2)^2 * I(2)
        gon = TensorCode.change_basis(g, V, frame_change(p, :sph => (:sph, :onb)))
        @test gon.data ≈ I(2)
    end

    @testset "piecewise overlap: circle" begin
        S1 = Manifold(:S1, 1)
        add_chart!(S1, :a, (:α,); domain=OpenInterval(0, 2π))
        add_chart!(S1, :b, (:β,); domain=OpenInterval(-π, π))
        add_overlap!(S1, :a => :b, identity, identity; restriction=α -> α < π)
        add_overlap!(S1, :a => :b, α -> α - 2π, β -> β + 2π; restriction=α -> α > π)
        @test check(S1) == []
        @test coords(point(S1, :a, 4.0), :b)[1] ≈ 4.0 - 2π
        @test coords(point(S1, :b, -1.0), :a)[1] ≈ 2π - 1.0
    end

    @testset "checks catch mistakes" begin
        M = Manifold(:bad, 1)
        add_chart!(M, :a, (:x,))
        add_chart!(M, :b, (:y,))
        add_overlap!(M, :a => :b, x -> 2x, y -> y / 3)
        @test !isempty(check(M))
        @test_throws ArgumentError add_chart!(M, :a, (:z,))
        @test_throws DimensionMismatch add_chart!(M, :c, (:z, :w))
    end

    @testset "SymDomain in charts, restrictions and atlases" begin
        @variables x y
        D = Manifold(:disk, 2)
        add_chart!(D, :c, (:x, :y); where=[x^2 + y^2 < 1])
        # a SymDomain built beforehand
        half = TensorCode.add_constraints(TensorCode.SymDomain(TensorCode.Constraint[]),
                                          [x > 0, x < 1, y^2 < 1]; prune_redundant=false)
        add_chart!(D, :h, (:x, :y); where=half)
        add_overlap!(D, :c => :h, tuple, tuple; restriction=[x > 0])
        add_atlas!(D, :a, :h => [x > 0.5], :c)
        @test check(D) == []
        @test_throws DomainError point(D, :c, 0.9, 0.9)
        p = point(D, :c, 0.6, 0.1)
        @test canonical(p, :a).chart == :h
        @test canonical(point(D, :c, 0.2, 0.1), :a).chart == :c
        @test_throws DomainError coords(point(D, :c, -0.5, 0.0), :h)
        @test_throws ArgumentError add_chart!(D, :bad, (:s, :t); where=[x > 0])
    end

    @testset "DomainSets domains" begin
        D = Manifold(:disk, 2)
        add_chart!(D, :c, (:x, :y); domain=DS.EuclideanUnitBall{2,Float64,:open}())
        add_chart!(D, :h, (:x, :y); domain=OpenInterval(0, 1) × OpenInterval(-1, 1))
        add_overlap!(D, :c => :h, tuple, tuple; restriction=OpenInterval(0, 1) × OpenInterval(0, 1))
        @test check(D) == []
        @test_throws DomainError point(D, :c, 0.9, 0.9)
        @test coords(point(D, :c, 0.5, 0.5), :h) == (0.5, 0.5)
        @test_throws DomainError coords(point(D, :c, 0.5, -0.5), :h)
        @test_throws ArgumentError add_chart!(D, :closed, (:x, :y); domain=DS.UnitDisk())
        @test_throws DimensionMismatch add_chart!(D, :line, (:x, :y); domain=OpenInterval(0, 1))

        # a single periodic chart covers the circle, seam included
        S1 = Manifold(:S1, 1)
        add_chart!(S1, :a, (:α,); domain=DS.Interval{:closed,:open}(0, 2π), periods=(2π,))
        @test check(S1) == []
        @test point(S1, :a, 2π) ≈ point(S1, :a, 0)
        @test_throws ArgumentError add_chart!(S1, :b, (:β,); domain=DS.Interval{:closed,:open}(0, 1))
    end

    @testset "maps" begin
        R3 = Manifold(:R3, 3)
        add_chart!(R3, :cart, (:x, :y, :z))
        ι = SmoothMap(:ι, S2, R3)
        add_chartmap!(ι, :N => :cart, (u, v) -> (2u, 2v, u^2 + v^2 - 1) ./ (1 + u^2 + v^2))
        @test !isempty(check(ι))                       # north pole not covered yet
        add_chartmap!(ι, :S => :cart, (p, q) -> (2p, 2q, 1 - p^2 - q^2) ./ (1 + p^2 + q^2))
        @test check(ι; immersion=true) == []
        p = point(S2, :sph, 1.0, 0.5)
        q, dι = pushforward(ι, p)
        @test collect(coords(q)) ≈ [sin(1) * cos(0.5), sin(1) * sin(0.5), cos(1)]
        @test dι' * dι ≈ [1 0; 0 sin(1.0)^2]           # pullback of the Euclidean metric

        R2 = Manifold(:R2, 2)
        add_chart!(R2, :c, (:x, :y))
        f = add_chartmap!(SmoothMap(:f, R2, R2), :c => :c, (x, y) -> (x + y^3, y))
        g = add_chartmap!(SmoothMap(:g, R2, R2), :c => :c, (x, y) -> (x - y^3, y))
        @test check(Diffeomorphism(f, g)) == []
        @test !isempty(check(Diffeomorphism(f, f)))
    end
end
