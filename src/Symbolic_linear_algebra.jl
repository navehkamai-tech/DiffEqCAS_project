
# Symbolics
# symbolic_tensors.jl
#
# Free (coordinate-free) tensor algebra over a vector space, with:
#   linear combinations, ⊗, ∧, contraction, slot permutation,
#   directional covariant derivative ∇_u T, total derivative ∇T (= T_{;j}),
#   evaluation into the concrete component layer.
#
# REQUIRES the concrete layer from earlier in the thread, loaded first, in the
# same scope:  AbstractVectorSpace, FreeSpace, dim, space, Tensor, ⊗ (on Tensor),
#              wedge_tensor, contract_dim.
# Only `evaluate` (last section) uses the concrete layer; the rest uses
# AbstractVectorSpace only.
#
# SLOT CONVENTION (same as the concrete layer):
#   a (P,Q) tensor has P upper (vector) slots followed by Q lower (covector-of-V) slots.
#   ⊗ concatenates uppers with uppers, lowers with lowers.
#   ∇T has rank (P,Q+1); the derivative slot is the LAST lower slot  (T_{;j}: j is last).
#
# COEFFICIENTS: any Number, including Symbolics.Num. Set
#   SIMPLIFY[] = Symbolics.simplify
# so that terms whose coefficient simplifies to 0 are dropped.
# Non-constant scalar functions should be rank-(0,0) atoms (so ∇ acts on them),
# not coefficients. Coefficients are treated as constants.

# ───────────────────────── coefficients ─────────────────────────

const SIMPLIFY = Ref{Function}(identity)
iszerocoeff(c) = (s=SIMPLIFY[](c); s isa Number && isequal(s, 0))

# ───────────────────────── monomials ─────────────────────────
# A Monomial is a "word" with no scalar coefficient and no top-level sum.

abstract type Monomial end

struct Atom <: Monomial
    name::Symbol
    space::AbstractVectorSpace
    P::Int
    Q::Int
    alt::Bool        # antisymmetric (required to wedge factors of degree ≥ 2)
    parallel::Bool   # ∇(atom) = 0 (metric, volume form, ... for the chosen connection)
end

function Atom(name::Symbol, V::AbstractVectorSpace, P::Int, Q::Int; alt=false, parallel=false)
    alt && !(P == 0 || Q == 0) && throw(ArgumentError("antisymmetric atoms are (k,0) or (0,k)"))
    return Atom(name, V, P, Q, alt, parallel)
end

struct TProd <: Monomial; factors::Vector{Monomial}; end          # flat n-ary ⊗, scalars first
struct WedgeM <: Monomial; factors::Vector{Monomial}; end          # flat n-ary ∧, canonical order
struct Contr <: Monomial; arg::Monomial; i::Int; j::Int; end      # upper slot i with lower slot j
struct CovDir <: Monomial; u::Monomial; arg::Monomial; end         # ∇_u arg  (u is a (1,0) monomial)
struct TotalD <: Monomial; arg::Monomial; end                      # ∇ arg, rank (P,Q+1)
struct Perm <: Monomial; arg::Monomial; up::Vector{Int}; lo::Vector{Int}; end
# Perm semantics: (Perm T)(…, u₁…u_Q) = T(…, w) with w[lo[j]] = u_j  (same for upper slots).

_key(m::Monomial) = ntuple(k -> getfield(m, k), fieldcount(typeof(m)))
Base.:(==)(a::Monomial, b::Monomial) = typeof(a) === typeof(b) && _key(a) == _key(b)
Base.hash(m::Monomial, h::UInt) = hash(_key(m), hash(typeof(m), h))

tensorrank(m::Atom) = (m.P, m.Q)
tensorrank(m::Union{TProd,WedgeM}) =
    (sum(f -> tensorrank(f)[1], m.factors), sum(f -> tensorrank(f)[2], m.factors))
tensorrank(m::Contr) = (p=tensorrank(m.arg); (p[1]-1, p[2]-1))
tensorrank(m::CovDir) = tensorrank(m.arg)
tensorrank(m::TotalD) = (p=tensorrank(m.arg); (p[1], p[2]+1))
tensorrank(m::Perm) = tensorrank(m.arg)

space(m::Atom) = m.space
space(m::Union{TProd,WedgeM}) = space(first(m.factors))
space(m::Union{Contr,CovDir,TotalD,Perm}) = space(m.arg)

degree(m) = sum(tensorrank(m))
isscalar(m) = tensorrank(m) == (0, 0)
isalt(m::Atom) = m.alt || degree(m) == 1
isalt(::WedgeM) = true
isalt(m::CovDir) = isalt(m.arg)
isalt(::Monomial) = false

sortkey(m::Atom) = string(m.name, "_", m.P, m.Q)
sortkey(m::Monomial) = string(m)

_paren(m) = m isa Union{TProd,WedgeM} ? string("(", m, ")") : string(m)
Base.show(io::IO, m::Atom) = print(io, m.name)
Base.show(io::IO, m::TProd) = print(io, join(map(_paren, m.factors), " ⊗ "))
Base.show(io::IO, m::WedgeM) = print(io, join(map(_paren, m.factors), " ∧ "))
Base.show(io::IO, m::Contr) = print(io, "C[", m.i, ",", m.j, "](", m.arg, ")")
Base.show(io::IO, m::CovDir) = print(io, "∇_(", m.u, ")(", m.arg, ")")
Base.show(io::IO, m::TotalD) = print(io, "∇(", m.arg, ")")
Base.show(io::IO, m::Perm) = print(io, "perm[", m.up, ";", m.lo, "](", m.arg, ")")

# ───────────────────────── expressions = linear combinations ─────────────────────────

struct TExpr
    P::Int
    Q::Int
    space::AbstractVectorSpace
    terms::Dict{Monomial,Number}      # monomial => coefficient; empty dict = zero tensor
end

TExpr(m::Monomial) = TExpr(tensorrank(m)..., space(m), Dict{Monomial,Number}(m => 1))
zero_expr(P, Q, V) = TExpr(P, Q, V, Dict{Monomial,Number}())

tensor_atom(name, V, P, Q; kw...) = TExpr(Atom(name, V, P, Q; kw...))
vector_atom(name, V; kw...) = tensor_atom(name, V, 1, 0; kw...)
covector_atom(name, V; kw...) = tensor_atom(name, V, 0, 1; kw...)
scalar_atom(name, V; kw...) = tensor_atom(name, V, 0, 0; kw...)

tensorrank(e::TExpr) = (e.P, e.Q)
space(e::TExpr) = e.space
Base.iszero(e::TExpr) = isempty(e.terms)

function Base.:(==)(a::TExpr, b::TExpr)
    (a.P, a.Q, a.space) == (b.P, b.Q, b.space) || return false
    length(a.terms) == length(b.terms) || return false
    return all(haskey(b.terms, m) && isequal(c, b.terms[m]) for (m, c) in a.terms)
end

function Base.show(io::IO, e::TExpr)
    isempty(e.terms) && return print(io, "0")
    first_ = true
    for (m, c) in sort!(collect(e.terms); by=p -> sortkey(p[1]))
        first_ || print(io, " + ")
        first_ = false
        isequal(c, 1) ? print(io, m) : print(io, "(", c, ")*", m)
    end
end

_add!(d, m, c) = (d[m]=haskey(d, m) ? d[m] + c : c; d)

function _finish(P, Q, V, d)
    for (m, c) in collect(d)
        iszerocoeff(c) && delete!(d, m)
    end
    return TExpr(P, Q, V, d)
end

function _check_same(a::TExpr, b::TExpr)
    tensorrank(a) == tensorrank(b) ||
        throw(DimensionMismatch("rank $(tensorrank(a)) vs $(tensorrank(b))"))
    space(a) == space(b) || throw(ArgumentError("tensors live on different spaces"))
end
_check_space(a::TExpr, b::TExpr) =
    space(a) == space(b) || throw(ArgumentError("tensors live on different spaces"))

# ───────────────────────── addition and scaling (linear structure) ─────────────────────────

function Base.:+(a::TExpr, b::TExpr)
    _check_same(a, b)
    d = copy(a.terms)
    for (m, c) in b.terms
        _add!(d, m, c)
    end
    return _finish(a.P, a.Q, a.space, d)
end

Base.:*(c::Number, a::TExpr) =
    _finish(a.P, a.Q, a.space, Dict{Monomial,Number}(m => c * k for (m, k) in a.terms))
Base.:*(a::TExpr, c::Number) = c * a
Base.:-(a::TExpr) = (-1) * a
Base.:-(a::TExpr, b::TExpr) = a + (-b)

# ───────────────────────── tensor product ⊗ (multilinear, flat) ─────────────────────────

# Flatten nested products; rank-(0,0) factors commute with everything and have no
# slots, so move them to the front in sorted order. Everything else keeps its order.
function mono_tensor(ms::Vector{Monomial})::Monomial
    fs = Monomial[]
    for m in ms
        m isa TProd ? append!(fs, m.factors) : push!(fs, m)
    end
    sc = sort!(filter(isscalar, fs); by=sortkey)
    rest = filter(!isscalar, fs)
    fs = vcat(sc, rest)
    return length(fs) == 1 ? fs[1] : TProd(fs)
end

function ⊗(a::TExpr, b::TExpr)
    _check_space(a, b)
    d = Dict{Monomial,Number}()
    for (m1, c1) in a.terms, (m2, c2) in b.terms       # distributivity
        _add!(d, mono_tensor(Monomial[m1, m2]), c1 * c2)
    end
    return _finish(a.P + b.P, a.Q + b.Q, a.space, d)
end
⊗(a::TExpr) = a
⊗(a::TExpr, b::TExpr, rest::TExpr...) = ⊗(⊗(a, b), rest...)

# ───────────────────────── exterior product ∧ (multilinear, flat, canonical order) ─────────────────────────

_sign(p) = iseven(count(i < j && p[i] > p[j] for i in eachindex(p) for j in eachindex(p))) ? 1 : -1

# Wedge of monomials → (sign, monomial), or `nothing` if the result is zero.
function wedge_terms(ms::Vector{Monomial})
    sc = filter(isscalar, ms)
    rest = Monomial[]
    for m in ms
        isscalar(m) && continue
        m isa WedgeM ? append!(rest, m.factors) : push!(rest, m)
    end
    for f in rest
        isalt(f) || throw(ArgumentError("cannot wedge non-antisymmetric factor $f (declare the atom with alt=true)"))
    end
    (all(f -> tensorrank(f)[2] == 0, rest) || all(f -> tensorrank(f)[1] == 0, rest)) ||
        throw(ArgumentError("cannot wedge vectors with covectors"))

    s = 1
    for i in 2:length(rest)                         # insertion sort, tracking sign
        j = i
        while j > 1 && sortkey(rest[j-1]) > sortkey(rest[j])
            s *= iseven(degree(rest[j]) * degree(rest[j-1])) ? 1 : -1
            rest[j-1], rest[j] = rest[j], rest[j-1]
            j -= 1
        end
    end
    for i in 2:length(rest)                         # repeated odd-degree factor ⇒ 0
        rest[i] == rest[i-1] && isodd(degree(rest[i])) && return nothing
    end
    body = isempty(rest) ? Monomial[] : Monomial[length(rest) == 1 ? rest[1] : WedgeM(rest)]
    return (s, mono_tensor(vcat(sc, body)))
end

function ∧(es::TExpr...)
    foreach(e -> _check_space(first(es), e), es)
    d = Dict{Monomial,Number}()
    for combo in Iterators.product((collect(e.terms) for e in es)...)   # multilinearity
        r = wedge_terms(Monomial[p[1] for p in combo])
        r === nothing && continue
        s, m = r
        _add!(d, m, s * prod(p[2] for p in combo))
    end
    return _finish(sum(e.P for e in es), sum(e.Q for e in es), first(es).space, d)
end

# Determinant convention:  (α₁∧…∧α_k)(v₁…v_k) = det(αᵢ(vⱼ)), expanded lazily as a
# signed sum of ⊗-products of pairings. Needs degree-1 factors.
function apply_wedge(w::TExpr, args::TExpr...)
    k = length(args)
    total = zero_expr(0, 0, w.space)
    for (m, c) in w.terms
        fs = m isa TProd ? m.factors : Monomial[m]
        sc = filter(isscalar, fs)
        body = filter(!isscalar, fs)
        length(body) == 1 || throw(ArgumentError("expected scalars times a single wedge"))
        facs = body[1] isa WedgeM ? body[1].factors : body
        (length(facs) == k && all(f -> degree(f) == 1, facs)) ||
            throw(ArgumentError("determinant formula needs k factors of degree 1"))
        det_ = zero_expr(0, 0, w.space)
        for p in permutations(1:k)
            pairings = TExpr[TExpr(f)(args[p[i]]) for (i, f) in enumerate(facs)]
            det_ = det_ + _sign(p) * ⊗(TExpr[TExpr(s) for s in sc]..., pairings...)
        end
        total = total + (c * (1 // factorial(k))) * det_
    end
    return total
end

# ───────────────────────── contraction ─────────────────────────

function _locate(fs, k, which)          # which = 1: upper slots, 2: lower slots
    for (n, f) in enumerate(fs)
        r = tensorrank(f)[which]
        k <= r && return n, k
        k -= r
    end
    error("slot out of range")
end

# contract upper slot i with lower slot j
function contract_mono(m::Monomial, i::Int, j::Int)::Monomial
    # inside a flat product, a contraction within one factor stays inside that factor
    if m isa TProd
        n1, i1 = _locate(m.factors, i, 1)
        n2, j1 = _locate(m.factors, j, 2)
        if n1 == n2
            fs = copy(m.factors)
            fs[n1] = contract_mono(fs[n1], i1, j1)
            return mono_tensor(fs)
        end
    end
    return Contr(m, i, j)
end

function contract(a::TExpr, i::Int, j::Int)
    (1 <= i <= a.P && 1 <= j <= a.Q) ||
        throw(ArgumentError("need 1 ≤ i ≤ $(a.P) and 1 ≤ j ≤ $(a.Q)"))
    d = Dict{Monomial,Number}()
    for (m, c) in a.terms                                  # linearity
        _add!(d, contract_mono(m, i, j), c)
    end
    return _finish(a.P - 1, a.Q - 1, a.space, d)
end

# Slot filling, same convention as the concrete layer: a covector fills the first
# upper slot, a vector fills the first lower slot. Currying falls out.
function (T::TExpr)(arg::TExpr, rest::TExpr...)
    r = if tensorrank(arg) == (0, 1)
        T.P > 0 || throw(ArgumentError("no covector slots left"))
        contract(T ⊗ arg, 1, T.Q + 1)
    elseif tensorrank(arg) == (1, 0)
        T.Q > 0 || throw(ArgumentError("no vector slots left"))
        contract(T ⊗ arg, T.P + 1, 1)
    else
        throw(ArgumentError("arguments must be vectors or covectors"))
    end
    return isempty(rest) ? r : r(rest...)
end

interior(v::TExpr, α::TExpr) = degree(α) * α(v)       # ι_v α

# ───────────────────────── slot permutation ─────────────────────────

function perm_mono(m::Monomial, up, lo)::Monomial
    P, Q = tensorrank(m)
    (sort(collect(up)) == 1:P && sort(collect(lo)) == 1:Q) ||
        throw(ArgumentError("not a permutation of the slots"))
    up, lo = collect(Int, up), collect(Int, lo)
    (up == 1:P && lo == 1:Q) && return m
    m isa Perm && return perm_mono(m.arg, m.up[up], m.lo[lo])   # compose
    return Perm(m, up, lo)
end

function permslots(a::TExpr, up, lo)
    d = Dict{Monomial,Number}()
    for (m, c) in a.terms
        _add!(d, perm_mono(m, up, lo), c)
    end
    return _finish(a.P, a.Q, a.space, d)
end

# ───────────────────────── derivatives ─────────────────────────
# Rules encoded: linearity, Leibniz over ⊗ and ∧, commutation with contraction and
# slot permutation, C∞-linearity in the direction u, ∇(parallel atom) = 0.
# What is NOT expanded: ∇ of a wedge (total version), ∇∇, and nested CovDir. They stay
# as nodes. Bind their values in `env` when evaluating.

# ∇_u T : same rank as T.  u must be a (1,0) expression.
function covd(u::TExpr, a::TExpr)
    tensorrank(u) == (1, 0) || throw(ArgumentError("direction must be a vector"))
    _check_space(u, a)
    out = zero_expr(a.P, a.Q, a.space)
    for (mu, cu) in u.terms, (m, c) in a.terms          # linear in both arguments
        out = out + (cu * c) * covd_mono(mu, m)
    end
    return out
end

function covd_mono(u::Monomial, m::Monomial)::TExpr
    if u isa TProd && any(isscalar, u.factors)            # ∇_{fX} T = f ∇_X T
        sc = filter(isscalar, u.factors)
        rest = filter(!isscalar, u.factors)
        return ⊗(TExpr(mono_tensor(sc)), covd_mono(mono_tensor(rest), m))
    end
    if m isa Atom
        return m.parallel ? zero_expr(m.P, m.Q, m.space) : TExpr(CovDir(u, m))
    elseif m isa Union{TProd,WedgeM}                       # Leibniz
        P, Q = tensorrank(m)
        out = zero_expr(P, Q, space(m))
        combine = m isa TProd ? (⊗) : (∧)
        for i in eachindex(m.factors)
            parts = TExpr[j == i ? covd_mono(u, m.factors[j]) : TExpr(m.factors[j])
                          for j in eachindex(m.factors)]
            out = out + combine(parts...)
        end
        return out
    elseif m isa Contr
        return contract(covd_mono(u, m.arg), m.i, m.j)
    elseif m isa Perm
        return permslots(covd_mono(u, m.arg), m.up, m.lo)
    else                                                   # CovDir, TotalD
        return TExpr(CovDir(u, m))
    end
end

# ∇T : rank (P,Q+1), derivative slot last.  In index notation, T_{;j}.
function totald(a::TExpr)
    out = zero_expr(a.P, a.Q + 1, a.space)
    for (m, c) in a.terms
        out = out + c * totald_mono(m)
    end
    return out
end

function totald_mono(m::Monomial)::TExpr
    P, Q = tensorrank(m)
    L = Q + 1
    if m isa Atom
        return m.parallel ? zero_expr(P, L, m.space) : TExpr(TotalD(m))
    elseif m isa TProd
        fs = m.factors
        out = zero_expr(P, L, space(m))
        before = 0                                    # lower slots of factors before i
        for i in eachindex(fs)
            parts = TExpr[j == i ? totald_mono(fs[j]) : TExpr(fs[j]) for j in eachindex(fs)]
            pos = before + tensorrank(fs[i])[2] + 1   # where the derivative slot lands
            lo = vcat(1:(pos-1), (pos+1):L, pos)         # move it to the end
            out = out + permslots(⊗(parts...), 1:P, lo)
            before += tensorrank(fs[i])[2]
        end
        return out
    elseif m isa Contr
        return contract(totald_mono(m.arg), m.i, m.j)
    elseif m isa Perm
        return permslots(totald_mono(m.arg), m.up, vcat(m.lo, L))
    else                                              # WedgeM, CovDir, TotalD
        return TExpr(TotalD(m))
    end
end

∇(a::TExpr) = totald(a)
∇(u::TExpr, a::TExpr) = covd(u, a)
# relation:  totald(T)(v₁…v_Q, u)  ==  ∇_u T (v₁…v_Q)   (slots fill in order, u last)

# ───────────────────────── evaluation into the concrete layer ─────────────────────────
# env :: Dict{Monomial,Tensor}. Bind every Atom; bind TotalD(atom) nodes (e.g. from
# Christoffel symbols and component derivatives) if the expression contains ∇.
# Any monomial found in env is used as-is, so you can bind composite nodes too.

_PQ(::Tensor{P,Q}) where {P,Q} = (P, Q)

function evaluate(m::Monomial, env::AbstractDict)
    haskey(env, m) && return env[m]
    if m isa TProd
        return reduce(⊗, (evaluate(f, env) for f in m.factors))
    elseif m isa WedgeM
        return reduce(wedge_tensor, (evaluate(f, env) for f in m.factors))
    elseif m isa Contr
        return contract(evaluate(m.arg, env), m.i, m.j)
    elseif m isa Perm
        T = evaluate(m.arg, env)
        P, Q = _PQ(T)
        return Tensor{P,Q}(space(T), permutedims(T.data, vcat(m.up, P .+ m.lo)))
    elseif m isa CovDir
        D = evaluate(TotalD(m.arg), env)          # ∇_u T = (∇T) with last slot filled by u
        u = evaluate(m.u, env)
        P, Q = _PQ(D)
        return Tensor{P,Q-1}(space(D), contract_dim(D.data, u.data, P + Q))
    else
        error("no value bound for $m; add it to env")
    end
end

function evaluate(e::TExpr, env::AbstractDict)
    out = nothing
    for (m, c) in e.terms
        t = c * evaluate(m, env)
        out = out === nothing ? t : out + t
    end
    out === nothing || return out
    n = dim(e.space)                                       # zero tensor
    return Tensor{e.P,e.Q}(e.space, zeros(ntuple(_ -> n, e.P + e.Q)...))
end

# ───────────────────────── examples ─────────────────────────
# V = FreeSpace(Float64, 3)
# α, β = covector_atom(:α, V), covector_atom(:β, V)
# v, w = vector_atom(:v, V),   vector_atom(:w, V)
# S, T = tensor_atom(:S, V, 0, 2), tensor_atom(:T, V, 0, 2)
#
# α ∧ β == -(β ∧ α)                          # true  (canonical order + sign)
# iszero(α ∧ α)                              # true
# (α ∧ β) ∧ α                                # zero; the wedge stays flat internally
# α ⊗ (S + T) == α⊗S + α⊗T                   # true  (distributivity)
# apply_wedge(α ∧ β, v, w)                   # α(v)β(w) - α(w)β(v), as ⊗-products of pairings
# S(v)(w) == S(v, w)                         # currying
# contract(v ⊗ α, 1, 1)                      # the pairing α(v), a rank-(0,0) expression
#
# Display (concrete layer):
# V = FreeSpace(Float64, 3)
# T = Tensor{1,1}(V, [1.0 0 2; 0 3 0; 0 0 -1])
# T                         # matrix; as_algebraic(T) → e₁⊗e¹ + 2.0 e₁⊗e³ + 3.0 e₂⊗e² - e₃⊗e³
# T[2, 2];  T[1, :];  component(T, [1, 3])
# ω = Tensor{0,1}(V, [1.0, 0, 0]); η = Tensor{0,1}(V, [0.0, 2, 0])
# ω ∧ η                     # 2-form:  2.0 e¹∧e² ;  as_array(ω ∧ η) for the component matrix
# R = Tensor{1,3}(V, rand(3,3,3,3));  R;  as_entries(R);  R[1, :, :, 2]
#
# g = tensor_atom(:g, V, 0, 2; parallel = true)   # metric compatible with ∇
# X = vector_atom(:X, V)
# ∇(g) == zero_expr(0, 3, V)                  # true
# ∇(X, g ⊗ α) == g ⊗ ∇(X, α)                  # Leibniz plus parallel g
# ∇(α ⊗ β)                                     # (∇α)⊗β + α⊗(∇β), with slots permuted so ∇'s slot is last