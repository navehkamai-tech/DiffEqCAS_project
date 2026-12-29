# Smooth manifolds: charts, overlaps, coordinate changes, frames, maps between manifolds.
#
# A manifold is abstract: a set of charts plus the changes of coordinates between them.
# Maps are ordinary Julia functions of the coordinates, e.g. (u, v) -> (u/(u^2+v^2), v/(u^2+v^2)).
# They are also evaluated once on symbolic variables, which gives symbolic expressions and Jacobians.
# So a map must not branch on its arguments (put conditions in `on` / `where` instead).
module SmoothManifolds

using Symbolics
using LinearAlgebra
import Symbolics: jacobian
# chart domains live in domains.jl
using ..DiffEqCAS: DomainSets, _region, _anywhere, _inside, _whole_space, _chart_limits
import ..DiffEqCAS: dim

export Chart, Manifold, ChartMap, Atlas, Point, SmoothMap, Diffeomorphism
export add_chart!, add_overlap!, add_frame!, add_atlas!, add_chartmap!
export dim, chart, point, coords, incharts, change_chart, canonical
export jacobian, frame_change, transition_exprs, symbolic_jacobian
export pushforward, check

_astuple(y::Number) = (y,)
_astuple(y) = Tuple(y)

# ═════════════════════════ charts ═════════════════════════

struct Chart{N}
    name::Symbol
    coordnames::NTuple{N,Symbol}
    domain::DomainSets.Domain       # numeric domain of the coordinates
    restriction::Function           # further condition (the `where` argument of add_chart!)
    limits::NTuple{N,Tuple{Float64,Float64}}    # bounding box of `domain`
    periods::NTuple{N,Float64}      # 0.0 = not periodic
    # frame fields besides the coordinate frame, which every chart has implicitly.
    # the columns of frames[name](x...) are frame vectors written in the coordinate basis ∂
    frames::Dict{Symbol,Function}
end

# bring periodic coordinates into [lo, lo + period)
_wrap(c::Chart{N}, x) where {N} = ntuple(N) do i
    P, lo = c.periods[i], c.limits[i][1]
    xi = Float64(x[i])
    P == 0 ? xi : lo + mod(xi - lo, P)
end

# equality of coordinates in a chart, across the seam of periodic ones
function _close(c::Chart{N}, x, y; rtol=1e-8, atol=1e-8) where {N}
    all(1:N) do i
        P = c.periods[i]
        d = x[i] - y[i]
        P == 0 || (d = rem(d, P, RoundNearest))
        abs(d) <= atol + rtol * max(abs(x[i]), abs(y[i]))
    end
end

_contains(c::Chart, x) = _inside(c.domain, x) && c.restriction(x...)

# ═════════════════════════ maps between charts ═════════════════════════

# one local representative of a map, from the coordinates of `source` to those of `target`.
# Changes of coordinates are the special case where both charts belong to the same manifold.
struct ChartMap{M,N}
    from::Chart{M}
    to::Chart{N}
    restriction::Function           # extra condition, in `from` coordinates
    map::Function                   # `from` coordinates -> `to` coordinates
    formulas::Vector{Num}           # `map` written symbolically
    SymJacobian::Matrix{Num}        # ∂(to)/∂(from), symbolic
    jacfunc::Function               # SymJacobian compiled for numbers
end

function ChartMap(from::Chart{M}, to::Chart{N}, f; restriction=_anywhere) where {M,N}
    vars = Num[Symbolics.variable(s) for s in from.coordnames]
    out = try
        _astuple(f(vars...))
    catch err
        throw(ArgumentError("could not trace the map $(from.name) → $(to.name) symbolically " *
                            "(does it branch on its arguments?): $(sprint(showerror, err))"))
    end
    length(out) == N ||
        throw(DimensionMismatch("map $(from.name) → $(to.name) returns $(length(out)) coordinates, chart $(to.name) has $N"))
    formulas = Num[Num(e) for e in out]
    J = Num[Symbolics.derivative(e, v) for e in formulas, v in vars]
    jacfunc = Symbolics.build_function(J, vars; expression=Val{false})[1]
    return ChartMap{M,N}(from, to, _region(restriction, from.coordnames), f, formulas, J, jacfunc)
end

_image(m::ChartMap, x) = _wrap(m.to, _astuple(m.map(x...)))
_jac(m::ChartMap, x) = Matrix{Float64}(m.jacfunc(collect(Float64, x)))

# x is in the domain of m: in the `from` chart, allowed by the restriction, and sent into the `to` chart
function Base.in(x, m::ChartMap)
    try
        return _contains(m.from, x) && m.restriction(x...) && _contains(m.to, _image(m, x))
    catch err
        err isa DomainError || rethrow()
        return false
    end
end

Base.show(io::IO, m::ChartMap) = print(io, "(", join(m.from.coordnames, ", "), ") ∈ ", m.from.name,
    " ↦ (", join(m.formulas, ", "), ") ∈ ", m.to.name)

# ═════════════════════════ atlases, manifolds ═════════════════════════

# a chosen set of charts, each with the region (in its own coordinates) where it is preferred;
# the first chart in the list whose region contains a point wins.
struct Atlas
    name::Symbol
    regions::Vector{Pair{Symbol,Function}}
end

struct Manifold{N}
    name::Symbol
    charts::Vector{Chart{N}}
    # a => b may have several pieces, because an overlap need not be connected
    overlaps::Dict{Pair{Symbol,Symbol},Vector{ChartMap{N,N}}}
    atlases::Dict{Symbol,Atlas}
end

function Manifold(name::Symbol, n::Integer)
    n > 0 || throw(ArgumentError("dimension must be positive"))
    Manifold{Int(n)}(name, Chart{Int(n)}[], Dict{Pair{Symbol,Symbol},Vector{ChartMap{Int(n),Int(n)}}}(),
                     Dict{Symbol,Atlas}())
end

dim(::Manifold{N}) where {N} = N

function chart(M::Manifold, name::Symbol)
    i = findfirst(c -> c.name == name, M.charts)
    i === nothing && throw(ArgumentError("$(M.name) has no chart :$name (charts: $([c.name for c in M.charts]))"))
    return M.charts[i]
end

# add_chart!(M, :sph, (:θ, :φ); domain=OpenInterval(0, π) × OpenInterval(-π, π), periods=(0, 2π))
# `domain` is a DomainSets domain (default: everything); `where` narrows it further with a
# function, a SymDomain or a list of symbolic constraints.
function add_chart!(M::Manifold{N}, name::Symbol, coordnames; domain=_whole_space(N),
                    periods=ntuple(_ -> 0, N), var"where"=_anywhere) where {N}
    any(c -> c.name == name, M.charts) && throw(ArgumentError("$(M.name) already has a chart :$name"))
    cs = Tuple(coordnames)
    (length(cs) == N && length(periods) == N) ||
        throw(DimensionMismatch("chart :$name needs $N coordinate names and periods"))
    allunique(cs) || throw(ArgumentError("coordinate names must be distinct, got $cs"))
    ps = ntuple(i -> Float64(periods[i]), N)
    limits = _chart_limits(domain, ps)
    all(i -> ps[i] == 0 || (ps[i] > 0 && isfinite(limits[i][1]) && limits[i][2] - limits[i][1] <= ps[i] + 1e-12), 1:N) ||
        throw(ArgumentError("a periodic coordinate needs a finite lower limit and a range no wider than the period"))
    c = Chart{N}(name, cs, domain, _region(var"where", cs), limits, ps, Dict{Symbol,Function}())
    push!(M.charts, c)
    return c
end

# add_overlap!(M, :a => :b, f, g; restriction) : f changes a-coordinates to b-coordinates, g goes back.
# `restriction` (in a-coordinates) is only needed to restrict beyond what the chart domains imply.
# Call again for each further connected piece of the overlap.
function add_overlap!(M::Manifold{N}, ab::Pair{Symbol,Symbol}, f, g; restriction=_anywhere) where {N}
    a, b = ab
    a == b && throw(ArgumentError("an overlap joins two different charts"))
    ca, cb = chart(M, a), chart(M, b)
    fwd = ChartMap(ca, cb, f; restriction)
    # the same region seen from b: points whose preimage satisfies the restriction
    inside = fwd.restriction
    back = inside === _anywhere ? _anywhere : (y...) -> inside(_wrap(ca, _astuple(g(y...)))...)
    bwd = ChartMap(cb, ca, g; restriction=back)
    push!(get!(() -> ChartMap{N,N}[], M.overlaps, a => b), fwd)
    push!(get!(() -> ChartMap{N,N}[], M.overlaps, b => a), bwd)
    return M
end

# add_frame!(M, :sph, :onb, (θ, φ) -> [1 0; 0 1/sin(θ)])
function add_frame!(M::Manifold, chartname::Symbol, name::Symbol, matrix)
    frames = chart(M, chartname).frames
    haskey(frames, name) && throw(ArgumentError("chart :$chartname already has a frame :$name"))
    frames[name] = matrix
    return M
end

# add_atlas!(M, :stereo, :N => (u, v) -> u^2 + v^2 <= 1, :S => (u, v) -> u^2 + v^2 < 1)
function add_atlas!(M::Manifold, name::Symbol, entries...)
    regions = Pair{Symbol,Function}[]
    for e in entries
        cname, region = e isa Symbol ? (e, _anywhere) : (first(e), last(e))
        push!(regions, cname => _region(region, chart(M, cname).coordnames))
    end
    return M.atlases[name] = Atlas(name, regions)
end

function Base.show(io::IO, M::Manifold{N}) where {N}
    print(io, "Manifold ", M.name, " (dim ", N, ")")
    for c in M.charts
        print(io, "\n  chart ", c.name, " (", join(c.coordnames, ", "), ")")
    end
    for ((a, b), ms) in sort!(collect(M.overlaps); by=p -> string(p.first)), m in ms
        print(io, "\n  ", m)
    end
end
Base.show(io::IO, c::Chart) = print(io, "Chart ", c.name, " (", join(c.coordnames, ", "), ")")

transition_exprs(M::Manifold, ab::Pair; piece=1) = copy(M.overlaps[ab][piece].formulas)
symbolic_jacobian(M::Manifold, ab::Pair; piece=1) = copy(M.overlaps[ab][piece].SymJacobian)

# ═════════════════════════ points ═════════════════════════

struct Point{N}
    manifold::Manifold{N}
    chart::Symbol
    coords::NTuple{N,Float64}
end

function point(M::Manifold{N}, name::Symbol, x...) where {N}
    c = chart(M, name)
    length(x) == N || throw(DimensionMismatch("$(M.name) points have $N coordinates, got $(length(x))"))
    y = _wrap(c, x)
    _contains(c, y) || throw(DomainError(x, "outside the domain of chart :$name"))
    return Point{N}(M, name, y)
end

Base.show(io::IO, p::Point) = print(io, "Point ", p.coords, " in ", p.manifold.name, ":", p.chart)

# coordinates of x (given in chart `from`) in chart `to`, with the Jacobian, composing
# transitions along the shortest path if there is no direct one. nothing if not reachable.
function _transport(M::Manifold{N}, from::Symbol, x, to::Symbol) where {N}
    J0 = Matrix{Float64}(I, N, N)
    from == to && return (x, J0)
    queue = [(from, x, J0)]
    seen = Set([from])
    while !isempty(queue)
        a, xa, J = popfirst!(queue)
        for c in M.charts                       # chart order, so the result is deterministic
            c.name in seen && continue
            ms = get(M.overlaps, a => c.name, nothing)
            ms === nothing && continue
            i = findfirst(m -> xa in m, ms)
            i === nothing && continue
            y, Jy = _image(ms[i], xa), _jac(ms[i], xa) * J
            c.name == to && return (y, Jy)
            push!(seen, c.name)
            push!(queue, (c.name, y, Jy))
        end
    end
    return nothing
end

function _require(p::Point, to::Symbol)
    chart(p.manifold, to)
    r = _transport(p.manifold, p.chart, p.coords, to)
    r === nothing && throw(DomainError(p, "not covered by chart :$to (or no declared overlap leads there)"))
    return r
end

coords(p::Point) = p.coords
coords(p::Point, to::Symbol) = first(_require(p, to))
change_chart(p::Point{N}, to::Symbol) where {N} = Point{N}(p.manifold, to, coords(p, to))
incharts(p::Point) = [c.name for c in p.manifold.charts
                      if _transport(p.manifold, p.chart, p.coords, c.name) !== nothing]

# same point of the manifold, whichever charts p and q are written in
function Base.isapprox(p::Point, q::Point; kw...)
    p.manifold === q.manifold || return false
    for (a, b) in ((p, q), (q, p))
        r = _transport(a.manifold, a.chart, a.coords, b.chart)
        r === nothing || return _close(chart(a.manifold, b.chart), first(r), b.coords; kw...)
    end
    return false
end

# rewrite p in the chart of the atlas that owns it
function canonical(p::Point{N}, atlas::Symbol) where {N}
    for (name, region) in p.manifold.atlases[atlas].regions
        r = _transport(p.manifold, p.chart, p.coords, name)
        r !== nothing && region(first(r)...) && return Point{N}(p.manifold, name, first(r))
    end
    throw(DomainError(p, "no chart of atlas :$atlas claims this point"))
end

# ═════════════════════════ Jacobians and frames ═════════════════════════

# ∂(b-coordinates)/∂(a-coordinates) at p
function jacobian(p::Point, ab::Pair{Symbol,Symbol})
    a, b = ab
    r = _transport(p.manifold, a, coords(p, a), b)
    r === nothing && throw(DomainError(p, "no transition :$a → :$b here"))
    return r[2]
end

# a frame is named by its chart (the coordinate frame) or by (chart, name)
_frame_chart(chartname::Symbol) = chartname
_frame_chart(frame::Tuple{Symbol,Symbol}) = frame[1]
_frame_matrix(p::Point{N}, ::Symbol) where {N} = Matrix{Float64}(I, N, N)
function _frame_matrix(p::Point, (chartname, name)::Tuple{Symbol,Symbol})
    frames = chart(p.manifold, chartname).frames
    haskey(frames, name) || throw(ArgumentError("chart :$chartname has no frame :$name"))
    return Matrix{Float64}(frames[name](coords(p, chartname)...))
end

# the matrix A with e′_j = Σ_i A[i,j] e_i, taking frame e to frame e′ at p. This is the convention
# of change_basis(T, V, A).
function frame_change(p::Point, (e, f)::Pair)
    J = jacobian(p, _frame_chart(e) => _frame_chart(f))
    return (J * _frame_matrix(p, e)) \ _frame_matrix(p, f)
end

# ═════════════════════════ maps between manifolds ═════════════════════════

struct SmoothMap{M,N}
    name::Symbol
    source::Manifold{M}
    target::Manifold{N}
    locals::Vector{ChartMap{M,N}}
end
SmoothMap(name::Symbol, S::Manifold{M}, T::Manifold{N}) where {M,N} = SmoothMap{M,N}(name, S, T, ChartMap{M,N}[])

# add_chartmap!(F, :a => :x, f; restriction) : f expresses F from chart :a of the source to chart :x of the target
function add_chartmap!(F::SmoothMap, ab::Pair{Symbol,Symbol}, f; restriction=_anywhere)
    push!(F.locals, ChartMap(chart(F.source, ab.first), chart(F.target, ab.second), f; restriction))
    return F
end

# the local representative that applies at p, with p's coordinates in its `from` chart
function _local(F::SmoothMap, p::Point)
    p.manifold === F.source || throw(ArgumentError("the point is not on $(F.source.name)"))
    for m in F.locals
        r = _transport(F.source, p.chart, p.coords, m.from.name)
        r !== nothing && first(r) in m && return (m, r[1], r[2])
    end
    return nothing
end

function (F::SmoothMap{M,N})(p::Point) where {M,N}
    l = _local(F, p)
    l === nothing && throw(DomainError(p, "the map :$(F.name) has no chart expression here"))
    m, x, _ = l
    return Point{N}(F.target, m.to.name, _image(m, x))
end

# F(p) and the differential, from the coordinate frame of p.chart to that of F(p).chart
function pushforward(F::SmoothMap, p::Point)
    q = F(p)
    m, x, J = _local(F, p)
    return q, _jac(m, x) * J
end

struct Diffeomorphism{N}
    forward::SmoothMap{N,N}
    backward::SmoothMap{N,N}
    function Diffeomorphism(f::SmoothMap{N,N}, g::SmoothMap{N,N}) where {N}
        (f.source === g.target && f.target === g.source) ||
            throw(ArgumentError("the two maps must go in opposite directions"))
        new{N}(f, g)
    end
end
(φ::Diffeomorphism)(p::Point) = φ.forward(p)
Base.inv(φ::Diffeomorphism) = Diffeomorphism(φ.backward, φ.forward)

# ═════════════════════════ consistency checks ═════════════════════════
# Numerical spot checks on sample points. They can find errors, they cannot prove there are none.
# Each returns a list of problems, empty if none were found.

const _PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

# deterministic, evenly spread samples of the chart domain satisfying `keep`
function _samples(c::Chart{N}, keep, n) where {N}
    out = NTuple{N,Float64}[]
    for k in 0:50n
        # k = 0 is the centre of the chart: often the one point no other chart covers (a pole)
        x = ntuple(N) do i
            u = k == 0 ? 0.5 : mod(k * sqrt(_PRIMES[mod1(i, length(_PRIMES))]), 1.0)
            lo, hi = c.limits[i]
            isfinite(lo) && isfinite(hi) ? lo + (hi - lo) * u :
            isfinite(lo) ? lo + u / (1 - u) :
            isfinite(hi) ? hi - u / (1 - u) : (k == 0 ? 0.0 : tan(π * (u - 0.5)))
        end
        _contains(c, x) && keep(x) && push!(out, x)
        length(out) == n && break
    end
    return out
end

function check(M::Manifold; n=100)
    bad = String[]
    report(s) = s in bad || push!(bad, s)
    isempty(M.charts) && report("no charts")
    for c in M.charts
        isempty(_samples(c, x -> true, 1)) && report("chart $(c.name): no point found in its domain")
    end
    for ((a, b), ms) in M.overlaps, (k, m) in enumerate(ms)
        tag = "$a → $b (piece $k)"
        xs = _samples(m.from, x -> x in m, n)
        isempty(xs) && report("$tag: no sample points in the overlap, unchecked")
        for x in xs
            y = _image(m, x)
            backs = M.overlaps[b => a]
            i = findfirst(r -> y in r, backs)
            if i === nothing
                report("$tag: image of $x is not in any piece of $b → $a")
                continue
            end
            z = _image(backs[i], y)
            _close(m.from, z, x) || report("$tag: round trip sends $x to $z")
            d = det(_jac(m, x))
            (isfinite(d) && d != 0) || report("$tag: singular Jacobian at $x")
            for (j, other) in enumerate(ms)
                j != k && x in other && !_close(m.to, _image(other, x), y) &&
                    report("$a → $b: pieces $k and $j disagree at $x")
            end
            # cocycle condition: a → b → c must agree with a → c
            for ((b2, c), ns) in M.overlaps
                (b2 == b && c != a && haskey(M.overlaps, a => c)) || continue
                for q in ns
                    y in q || continue
                    direct = M.overlaps[a => c]
                    h = findfirst(r -> x in r, direct)
                    z = _image(q, y)
                    if h === nothing
                        report("$a → $c is missing a piece: $x reaches $c through $b")
                    elseif !_close(q.to, _image(direct[h], x), z)
                        report("cocycle fails for $a → $b → $c at $x")
                    end
                end
            end
        end
    end
    for c in M.charts, (name, matrix) in c.frames, x in _samples(c, x -> true, n)
        E = try matrix(x...) catch err; err isa DomainError || rethrow(); nothing end
        (E !== nothing && size(E) == (dim(M), dim(M)) && all(isfinite, E) && det(E) != 0) ||
            report("frame $name of chart $(c.name): not an invertible $(dim(M))×$(dim(M)) matrix at $x")
    end
    for A in values(M.atlases), c in M.charts, x in _samples(c, x -> true, n)
        p = Point{dim(M)}(M, c.name, x)
        try
            canonical(p, A.name)
        catch err
            err isa DomainError || rethrow()
            report("atlas $(A.name): does not cover $x of chart $(c.name)")
        end
    end
    return bad
end

# defined everywhere, chart expressions agree where they meet, and (immersion=true) full rank
function check(F::SmoothMap{M,N}; n=100, immersion=false) where {M,N}
    bad = String[]
    report(s) = s in bad || push!(bad, s)
    for c in F.source.charts, x in _samples(c, x -> true, n)
        p = Point{M}(F.source, c.name, x)
        _local(F, p) === nothing && report("$(F.name): undefined at $x of chart $(c.name)")
    end
    for m in F.locals, x in _samples(m.from, x -> x in m, n)
        q = Point{N}(F.target, m.to.name, _image(m, x))
        immersion && rank(_jac(m, x)) < M && report("$(F.name): rank drops at $x of chart $(m.from.name)")
        for other in F.locals
            other === m && continue
            r = _transport(F.source, m.from.name, x, other.from.name)
            (r === nothing || !(first(r) in other)) && continue
            q2 = Point{N}(F.target, other.to.name, _image(other, first(r)))
            isapprox(q, q2; rtol=1e-7, atol=1e-7) ||
                report("$(F.name): expressions $(m.from.name) → $(m.to.name) and $(other.from.name) → $(other.to.name) disagree at $x")
        end
    end
    return bad
end

function check(φ::Diffeomorphism; n=100)
    bad = vcat(check(φ.forward; n, immersion=true), check(φ.backward; n, immersion=true))
    isempty(bad) || return bad
    for (f, g) in ((φ.forward, φ.backward), (φ.backward, φ.forward)), c in f.source.charts,
        x in _samples(c, x -> true, n)

        p = Point{length(x)}(f.source, c.name, x)
        isapprox(g(f(p)), p; rtol=1e-7, atol=1e-7) ||
            (push!(bad, "$(g.name) ∘ $(f.name) is not the identity at $x of chart $(c.name)"); break)
    end
    return bad
end

end # module
