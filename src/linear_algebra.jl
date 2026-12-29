using Combinatorics: permutations, combinations, with_replacement_combinations
import LinearAlgebra

abstract type AbstractVectorSpace{F} end

scalartype(::AbstractVectorSpace{F}) where {F} = F
dim(V::AbstractVectorSpace) = error("dim not defined for $(typeof(V))")

# the generic space F^n, with an identifier
struct FreeSpace{F} <: AbstractVectorSpace{F}
    n::Int
    id::Symbol
end
FreeSpace{F}(n::Int) where {F} = FreeSpace{F}(n, :V)
FreeSpace(::Type{F}, n::Int, id::Symbol=:V) where {F} = FreeSpace{F}(n, id)
dim(V::FreeSpace) = V.n
ident(V::FreeSpace) = V.id

Base.show(io::IO, V::FreeSpace{F}) where {F} = print(io, "FreeSpace(", F, ", ", V.n, ", :", V.id, ")")

@enum Variance UP DOWN
flip(v::Variance) = v == UP ? DOWN : UP

# ═════════════════════════ type hierarchy ═════════════════════════
#
#   AbstractSymbol                 slots, each UP or DOWN; interface: variance(s)
#   ├─ BareSymbol{N,A}             slot structure only, no transformation law (e.g. Levi-Civita)
#   └─ AbstractTensor              also a space per slot; interface: spaces(T)
#      ├─ Tensor{N,A}              plain tensor with component array
#      └─ AbstractStructuredTensor{P,Q}   a tensor known to satisfy a symmetry (see below)
#         ├─ Sym{P,Q,T}            symmetric
#         ├─ Alt{P,Q,T}            antisymmetric
#         └─ Rank1{P,Q,T}          (1,0) or (0,1): Vec / CoVec, trivially both symmetric and antisymmetric
#
# The rank is deliberately not a parameter of the abstract types: a supertype cannot compute P + Q
# from its own type parameters. Use nslots(T) for the rank.
#
# Component arrays are separate from all of this: any AbstractArray works, in particular the
# symmetry-aware PackedArray (AltArray / SymArray) defined below.
#
# NORMAL FORM OF RESULTS
#   Operations return the most specific type: a rank-0 result is the scalar itself (never a 0-tensor
#   or 0-form) and a rank-1 result is a Vec or CoVec (never a plain Tensor, Alt{1,0}, …).
#   Constructors are literal: Tensor(…), Alt{P,Q}(…), KVector(v) give exactly what was asked for.
#   One exception: the Hodge star must know whether a rank-0 object is a 0-form or a 0-vector (they go
#   to an N-form or an N-vector), so hodge / hodge_inv return ZeroForm / ZeroVector there.
#   scalarize(x) turns any of these into the plain number.
abstract type AbstractSymbol end
abstract type AbstractTensor <: AbstractSymbol end

function _slotcheck(variance, spaces, data::AbstractArray)
    N = ndims(data)
    length(variance) == N ||
        throw(DimensionMismatch("$(length(variance)) slot variances given for data with $N indices"))
    spaces===nothing && return
    length(spaces) == N ||
        throw(DimensionMismatch("$(length(spaces)) slot spaces given for data with $N indices"))
    for k in 1:N
        size(data, k) == dim(spaces[k]) ||
            throw(DimensionMismatch("slot $k acts on $(spaces[k]) (dimension $(dim(spaces[k]))), but the data has size $(size(data, k)) there"))
    end
end

# ── shorthands accepted wherever a slot variance / slot spaces are asked for ──
#   variance:  (UP, DOWN, …) or [UP, DOWN, …]   one entry per slot
#              "ud", "^_", "u d"                a string: u / ^ = UP, d / _ = DOWN (spaces ignored)
#              UP                               every slot UP (as many as the data has indices)
#              UP => 3                          every slot UP, stating how many (checked against the data)
#   spaces:    (V, W, …) or [V, W, …]           one space per slot
#              V                                every slot on the space V
_variance_char(c::Char) =
    c in ('u', 'U', '^') ? UP :
    c in ('d', 'D', '_') ? DOWN :
    throw(ArgumentError("'$c' is not a slot variance; use u or ^ for UP and d or _ for DOWN"))

_variance_tuple(s::AbstractString, n::Int) = Tuple(_variance_char(c) for c in s if !isspace(c))
_variance_tuple(v::Variance, n::Int) = ntuple(_ -> v, n)
function _variance_tuple(p::Pair{Variance,<:Integer}, n::Int)
    p.second == n ||
        throw(DimensionMismatch("$(p.second) slots of variance $(p.first) given for data with $n indices"))
    return ntuple(_ -> p.first, n)
end
_variance_tuple(::AbstractVectorSpace, n::Int) =
    throw(ArgumentError("expected slot variances (UP / DOWN, a tuple of them, a string like \"ud\", or UP => n), got a vector space; the space-first form is Tensor(V, variance, data)"))
_variance_tuple(v, n::Int) = Tuple(v)

_space_tuple(V::AbstractVectorSpace, n::Int) = ntuple(_ -> V, n)
_space_tuple(spaces, n::Int) = Tuple(spaces)

"""
    Tensor(variance, spaces, data)
    Tensor(V, variance, data)
    Tensor(V, variance, n, data)

A tensor whose k-th slot has variance `variance[k]` (`UP` or `DOWN`) and acts on the
space `spaces[k]`. `data` has one array dimension per slot, in slot order.

Shorthands: `spaces` may be a single space `V` (every slot acts on it), and `variance` may be a
string (`"ud"`: `u` or `^` is `UP`, `d` or `_` is `DOWN`), a single `UP` / `DOWN` (all slots), or
`UP => n` / `UP, n` (all `n` slots, checked against the data). With the space first, `variance` can be
any of these. Examples, for a space `V` of dimension 3:

    Tensor((UP, DOWN), (V, V), M)     Tensor((UP, DOWN), V, M)     Tensor(V, (UP, DOWN), M)
    Tensor(V, "ud", M)                Tensor(V, DOWN, G)           Tensor(V, DOWN, 2, G)
    Tensor(DOWN => 2, V, G)
"""
struct Tensor{N,A<:AbstractArray} <: AbstractTensor
    variance::NTuple{N,Variance}
    spaces::NTuple{N,AbstractVectorSpace}
    data::A
    function Tensor(variance, spaces, data::A) where {A<:AbstractArray}
        N = ndims(data)
        var = _variance_tuple(variance, N)
        sp = _space_tuple(spaces, N)
        _slotcheck(var, sp, data)
        return new{N,A}(ntuple(k -> var[k], N), ntuple(k -> sp[k], N), data)
    end
end

# a symbol with slot structure but no transformation law (e.g. Levi-Civita, Kronecker-style arrays)
struct BareSymbol{N,A<:AbstractArray} <: AbstractSymbol
    variance::NTuple{N,Variance}
    data::A
    function BareSymbol(variance::NTuple{N,Variance}, data::A) where {N,A<:AbstractArray}
        _slotcheck(variance, nothing, data)
        new{N,A}(variance, data)
    end
end

# the space first: every slot on the same space V; `variance` may use any of the shorthands above
Tensor(V::AbstractVectorSpace, variance, data::AbstractArray) = Tensor(variance, V, data)
Tensor(V::AbstractVectorSpace, W::AbstractVectorSpace, data::AbstractArray) =
    throw(ArgumentError("expected slot variances, got two vector spaces; use Tensor(V, variance, data)"))

# one variance and a number of slots: Tensor(V, UP, 3, data) is Tensor(V, UP => 3, data)
Tensor(V::AbstractVectorSpace, v::Variance, n::Integer, data::AbstractArray) = Tensor(v => n, V, data)

# interface: variance(::AbstractSymbol), spaces(::AbstractTensor); the rest is derived
variance(s::Union{Tensor,BareSymbol}) = s.variance
spaces(T::Tensor) = T.spaces
nslots(s::AbstractSymbol) = length(variance(s))
space(T::AbstractTensor, k::Int) = spaces(T)[k]

# (P, Q) = number of upper and lower slots, wherever they sit
valence(s::AbstractSymbol) = (count(==(UP), variance(s)), count(==(DOWN), variance(s)))

isvec(T::AbstractTensor) = nslots(T) == 1 && variance(T)[1] == UP
iscovec(T::AbstractTensor) = nslots(T) == 1 && variance(T)[1] == DOWN

function space(T::AbstractTensor)
    isempty(spaces(T)) && throw(ArgumentError("a rank-0 tensor has no slot space"))
    V = first(spaces(T))
    all(==(V), spaces(T)) ||
        throw(ArgumentError("slots act on different spaces; use spaces(T) or space(T, k)"))
    return V
end

function _check_same_slots(S::AbstractSymbol, T::AbstractSymbol)
    variance(S) == variance(T) ||
        throw(ArgumentError("slot variances differ: $(variance(S)) vs $(variance(T))"))
end

function _check_same_slots(S::AbstractTensor, T::AbstractTensor)
    invoke(_check_same_slots, Tuple{AbstractSymbol,AbstractSymbol}, S, T)
    spaces(S) == spaces(T) || throw(ArgumentError("slots act on different spaces"))
end

# same slot structure, new data
_with(T::Tensor, data) = Tensor(T.variance, T.spaces, data)

# normal form of an operation's result: rank 0 → the scalar, rank 1 → Vec / CoVec
function _simplify(T::Tensor)
    n = nslots(T)
    n == 0 && return T.data[]
    n == 1 && return T.variance[1] == UP ? Vec(T) : CoVec(T)
    return T
end
_simplify(x) = x

# --- linear structure ---
Base.:-(T::Tensor) = _with(T, -T.data)
Base.:+(S::Tensor, T::Tensor) = (_check_same_slots(S, T); _with(S, S.data + T.data))
Base.:-(S::Tensor, T::Tensor) = (_check_same_slots(S, T); _with(S, S.data - T.data))
Base.:*(a::Number, T::Tensor) = _with(T, a * T.data)
Base.:*(T::Tensor, a::Number) = _with(T, T.data * a)
Base.:/(T::Tensor, a::Number) = _with(T, T.data / a)
Base.zero(T::Tensor) = _with(T, zero(T.data))

_default_atol(A::AbstractArray{T}) where {T} = T <: Union{Integer,Rational} ? 0 : 1e-10
# exact: same slot variances, same slot spaces, identical components
Base.:(==)(S::Tensor, T::Tensor) =
    S.variance == T.variance && S.spaces == T.spaces && S.data == T.data
Base.hash(T::Tensor, h::UInt) = hash(T.data, hash(T.spaces, hash(T.variance, h)))

# approximate for floats, exact for Integer/Rational data (default tolerances)
Base.isapprox(S::Tensor, T::Tensor; kw...) =
    S.variance == T.variance && S.spaces == T.spaces && isapprox(S.data, T.data; kw...)

# new basis e'_j = Σ_i A[i,j] e_i.  Upper components transform with A⁻¹, lower with Aᵀ.
_apply_dim(data, M, d) = mapslices(x -> M * x, data; dims=d)

function change_basis(T::Tensor, V::AbstractVectorSpace, A::AbstractMatrix)
    size(A) == (dim(V), dim(V)) ||
        throw(DimensionMismatch("basis change for $V must be $(dim(V))×$(dim(V)), got $(size(A))"))
    Ainv = inv(A)
    data = T.data
    for k in 1:nslots(T)
        T.spaces[k] == V || continue
        data = _apply_dim(data, T.variance[k] == UP ? Ainv : transpose(A), k)
    end
    return _with(T, data)
end

# several spaces at once:  change_basis(T, V => A, W => B)
function change_basis(T::Tensor, bases::Pair{<:AbstractVectorSpace,<:AbstractMatrix}...)
    for (V, A) in bases
        T = change_basis(T, V, A)
    end
    return T
end

# a single matrix, when all slots share one space
change_basis(T::Tensor, A::AbstractMatrix) = nslots(T) == 0 ? T : change_basis(T, space(T), A)

change_basis(S::BareSymbol, args...) = S

# --- slot permutation: slot j of the result is slot perm[j] of T ---
function permute_slots(T::Tensor, perm)
    p = collect(Int, perm)
    sort(p) == 1:nslots(T) || throw(ArgumentError("$perm is not a permutation of the $(nslots(T)) slots"))
    return Tensor(Tuple(T.variance[k] for k in p), Tuple(T.spaces[k] for k in p),
        nslots(T) == 0 ? T.data : permutedims(T.data, p))
end

# --- contraction of one array dimension with a vector of components ---
function contract_dim(A::AbstractArray, x::AbstractVector, d::Int)
    size(A, d) == length(x) || throw(DimensionMismatch("slot has dim $(size(A,d)), argument has $(length(x))"))
    sz = ntuple(i -> i == d ? length(x) : 1, ndims(A))
    return dropdims(sum(A .* reshape(x, sz); dims=d); dims=d)
end

_pick(t::Tuple, idx) = Tuple(t[k] for k in idx)

function _describe(v::Variance, V)
    return string(v == UP ? "upper" : "lower", " slot on ", V)
end

# check one pair of slots: opposite variance, same space
function _check_pair(var1, sp1, a, var2, sp2, b)
    var1[a] != var2[b] ||
        throw(ArgumentError("pair ($a, $b): must contract an upper slot with a lower slot, got two $(var1[a] == UP ? "upper" : "lower") slots"))
    sp1[a] == sp2[b] ||
        throw(ArgumentError("pair ($a, $b): slots act on different spaces ($(sp1[a]) vs $(sp2[b]))"))
end

# Contract the slots ds of A with the slots dt of B (ds[c] with dt[c]).
# Result slots: A's remaining slots in order, then B's remaining slots in order.
function _contract(A::AbstractArray, B::AbstractArray, ds::Vector{Int}, dt::Vector{Int})
    keepA = setdiff(1:ndims(A), ds)
    keepB = setdiff(1:ndims(B), dt)
    ka = Int[size(A, k) for k in keepA]
    kb = Int[size(B, k) for k in keepB]
    m = prod(Int[size(A, k) for k in ds])
    M = reshape(permutedims(A, vcat(keepA, ds)), prod(ka), m) *
        reshape(permutedims(B, vcat(dt, keepB)), m, prod(kb))
    return reshape(M, (ka..., kb...)), keepA, keepB
end

"""
    contract(S::Tensor, T::Tensor, pairs)
 
Contract slot `a` of `S` with slot `b` of `T` for each `(a, b)` in `pairs`. The two slots of a
pair must have opposite variance and act on the same space. The result has the remaining slots of `S`
(in order) followed by the remaining slots of `T` (in order). A full contraction returns the scalar, and a
single remaining slot gives a `Vec` or `CoVec`.
"""
function contract(S::Tensor, T::Tensor, pairs)
    r1, r2 = nslots(S), nslots(T)
    ds = Int[a for (a, _) in pairs]
    dt = Int[b for (_, b) in pairs]
    (allunique(ds) && allunique(dt)) || throw(ArgumentError("a slot can be contracted only once"))
    for (a, b) in pairs
        (1 ≤ a ≤ r1 && 1 ≤ b ≤ r2) || throw(ArgumentError("slot out of range in pair ($a, $b)"))
        _check_pair(S.variance, S.spaces, a, T.variance, T.spaces, b)
    end
    data, keepS, keepT = _contract(S.data, T.data, ds, dt)
    return _simplify(Tensor((_pick(S.variance, keepS)..., _pick(T.variance, keepT)...),
        (_pick(S.spaces, keepS)..., _pick(T.spaces, keepT)...), data))
end

"""
    contract(T::Tensor, pairs)
 
Contract slot `a` of `T` with slot `b` of `T` for each `(a, b)` in `pairs` (a generalised trace).
The two slots of a pair must have opposite variance and act on the same space; the remaining slots
keep their order.
"""
function contract(T::Tensor, pairs)
    n = nslots(T)
    for (a, b) in pairs
        (1 ≤ a ≤ n && 1 ≤ b ≤ n) || throw(ArgumentError("slot out of range in pair ($a, $b)"))
        a != b || throw(ArgumentError("cannot contract slot $a with itself"))
        _check_pair(T.variance, T.spaces, a, T.variance, T.spaces, b)
    end
    used = vcat(Int[a for (a, _) in pairs], Int[b for (_, b) in pairs])
    allunique(used) || throw(ArgumentError("a slot can be contracted only once"))
    keep = setdiff(1:n, used)
    A = T.data
    out = zeros(eltype(A), Int[size(A, k) for k in keep]...)
    for K in CartesianIndices(Tuple(1:size(A, a) for (a, _) in pairs))
        sl = Any[Colon() for _ in 1:n]
        for (c, (a, b)) in enumerate(pairs)
            sl[a] = K[c]
            sl[b] = K[c]
        end
        out .+= view(A, sl...)
    end
    return _simplify(Tensor(_pick(T.variance, keep), _pick(T.spaces, keep), out))
end

"""
    contract(T::Tensor, i::Int, j::Int)
 
Contract slot `i` with slot `j` of `T`. (Slots are absolute positions now, not "i-th upper / j-th lower".)
"""
contract(T::Tensor, i::Int, j::Int) = contract(T, [(i, j)])

# --- callable: fill slots with vectors / covectors ---
# A covector (rank-1, DOWN) fills the first remaining UP slot on its space; a vector (rank-1, UP)
# fills the first remaining DOWN slot on its space. Filled slots disappear, the others keep their order.
# Fully applied → a scalar.

function _fill_slot(T::Tensor, arg::AbstractTensor)
    nslots(arg) == 1 || throw(ArgumentError("arguments must be vectors or covectors (rank-1 tensors)"))
    want, V = flip(variance(arg)[1]), spaces(arg)[1]
    k = findfirst(i -> T.variance[i] == want && T.spaces[i] == V, 1:nslots(T))
    k === nothing && throw(ArgumentError("no remaining $(_describe(want, V)) to fill"))
    r = contract_dim(T.data, _data(arg), k)
    keep = [i for i in 1:nslots(T) if i != k]
    return isempty(keep) ? r[] : _simplify(Tensor(_pick(T.variance, keep), _pick(T.spaces, keep), r))
end

(T::Tensor)() = T

function (T::Tensor)(arg::AbstractTensor, rest...)
    r = _fill_slot(T, arg)
    isempty(rest) && return r
    r isa AbstractTensor || throw(ArgumentError("too many arguments"))
    return r(rest...)
end


# --- tensor product: slots are simply concatenated ---
function _otimes(S::Tensor, T::Tensor)          # always a Tensor
    a = reshape(S.data, (size(S.data)..., ntuple(_ -> 1, ndims(T.data))...))
    b = reshape(T.data, (ntuple(_ -> 1, ndims(S.data))..., size(T.data)...))
    return Tensor((S.variance..., T.variance...), (S.spaces..., T.spaces...), a .* b)
end

⊗(S::Tensor, T::Tensor) = _simplify(_otimes(S, T))

tensor_product(S::Tensor, T::Tensor) = S ⊗ T

perm_sign(p) = iseven(count(i < j && p[i] > p[j] for i in eachindex(p) for j in eachindex(p))) ? 1 : -1

# unnormalized sum over all index permutations, no sign (cf. alt_sum)
sym_sum(A::AbstractArray) = sum(permutedims(A, p) for p in permutations(1:ndims(A)))

# unnormalized signed sum over all index permutations
alt_sum(A::AbstractArray) =
    sum(perm_sign(p) .* permutedims(A, p) for p in permutations(1:ndims(A)))

# ═════════════════════════ symmetry-aware storage ═════════════════════════
#
# PackedArray{S,T,N} is an N-dimensional n×…×n array that stores only its independent components:
#   S = :alt   antisymmetric under index swaps    C(n, N)      components, one per i₁ < … < i_N
#   S = :sym   symmetric under index swaps        C(n+N-1, N)  components, one per i₁ ≤ … ≤ i_N
# It is an ordinary AbstractArray, so it is not tied to Tensor: it can be the component array of a
# Tensor, of a BareSymbol (the Levi-Civita symbol is one stored number per index set), or used alone.
# Other components are computed on access by sorting the indices (and tracking the sign for :alt),
# and writing a component updates every index permutation of it at once.
#
#   AltArray{Float64,3}(undef, 4)         uninitialised, 4 stored components
#   AltArray{Float64,3}((i, j, k) -> …, n) fill the stored components from a function
#   AltArray(A)  /  SymArray(A)            pack a dense array (checks the symmetry; check=false skips it)
#   Array(P)                               back to dense
struct PackedArray{S,T,N} <: AbstractArray{T,N}
    n::Int
    data::Vector{T}
    function PackedArray{S,T,N}(n::Int, data::Vector{T}) where {S,T,N}
        S in (:alt, :sym) || throw(ArgumentError("packed storage is :alt or :sym, got :$S"))
        n ≥ 0 || throw(ArgumentError("dimension must be nonnegative, got $n"))
        length(data) == _packed_length(S, n, N) ||
            throw(DimensionMismatch("$S storage of a $N-index array with dimension $n needs $(_packed_length(S, n, N)) components, got $(length(data))"))
        new{S,T,N}(n, data)
    end
end

const AltArray{T,N} = PackedArray{:alt,T,N}
const SymArray{T,N} = PackedArray{:sym,T,N}

_packed_length(S::Symbol, n::Int, N::Int) = S === :alt ? binomial(n, N) : binomial(n + N - 1, N)

Base.size(A::PackedArray{S,T,N}) where {S,T,N} = ntuple(_ -> A.n, N)
Base.IndexStyle(::Type{<:PackedArray}) = IndexCartesian()

# index sets that carry the stored components
_canonical(A::PackedArray{:alt,T,N}) where {T,N} = combinations(1:A.n, N)
_canonical(A::PackedArray{:sym,T,N}) where {T,N} = with_replacement_combinations(1:A.n, N)

# position of the increasing index set c among all k-subsets of 1:m, in lexicographic order (1-based)
function _comb_rank(c::AbstractVector{Int}, m::Int)
    k = length(c)
    r = binomial(m, k) - 1
    for j in 1:k
        r -= binomial(m - c[j], k - j + 1)
    end
    return r + 1
end

# (sign, position in A.data) of the component with indices I; sign 0 means the component is zero
function _locate(A::PackedArray{:alt}, I)
    c = collect(Int, I)
    N = length(c)
    s = 1
    for a in 1:(N-1), b in (a+1):N
        c[a] == c[b] && return (0, 0)                 # repeated index
        c[a] > c[b] && (s = -s)
    end
    sort!(c)
    return (s, _comb_rank(c, A.n))
end

function _locate(A::PackedArray{:sym}, I)
    c = sort!(collect(Int, I))
    N = length(c)
    for j in 1:N
        c[j] += j - 1             # nondecreasing i₁ ≤ … ≤ i_N  ↔  strictly increasing subset of 1:n+N-1
    end
    return (1, _comb_rank(c, A.n + N - 1))
end

@inline function Base.getindex(A::PackedArray{S,T,N}, I::Vararg{Int,N}) where {S,T,N}
    @boundscheck checkbounds(A, I...)
    s, p = _locate(A, I)
    return s == 0 ? zero(T) : s > 0 ? A.data[p] : -A.data[p]
end

@inline function Base.setindex!(A::PackedArray{S,T,N}, v, I::Vararg{Int,N}) where {S,T,N}
    @boundscheck checkbounds(A, I...)
    s, p = _locate(A, I)
    if s == 0
        iszero(v) || throw(ArgumentError("component $I of an antisymmetric array is zero and cannot be set to $v"))
        return A
    end
    A.data[p] = s > 0 ? v : -v
    return A
end

# --- constructors ---
PackedArray{S,T,N}(::UndefInitializer, n::Int) where {S,T,N} =
    PackedArray{S,T,N}(n, Vector{T}(undef, _packed_length(S, n, N)))

# fill from a function of the increasing (alt) or nondecreasing (sym) index sets
function PackedArray{S,T,N}(f::Function, n::Int) where {S,T,N}
    A = PackedArray{S,T,N}(undef, n)
    for c in _canonical(A)
        A.data[_locate(A, c)[2]] = f(c...)
    end
    return A
end

# pack a dense array
function PackedArray{S}(A::AbstractArray{T,N}; check::Bool=true, atol=_default_atol(A)) where {S,T,N}
    all(==(size(A, 1)), size(A)) ||
        throw(DimensionMismatch("only arrays with all dimensions equal can be packed, got size $(size(A))"))
    if check && !(S === :alt ? _is_antisymmetric(A; atol) : _is_symmetric(A; atol))
        throw(ArgumentError("array is not $(S === :alt ? "anti" : "")symmetric"))
    end
    P = PackedArray{S,T,N}(undef, size(A, 1))
    for c in _canonical(P)
        P.data[_locate(P, c)[2]] = A[c...]
    end
    return P
end

# --- linear structure stays packed ---
_repack(A::PackedArray{S,T,N}, data::Vector{U}) where {S,T,N,U} = PackedArray{S,U,N}(A.n, data)

Base.:-(A::PackedArray) = _repack(A, -A.data)
Base.:*(a::Number, A::PackedArray) = _repack(A, a * A.data)
Base.:*(A::PackedArray, a::Number) = _repack(A, A.data * a)
Base.:/(A::PackedArray, a::Number) = _repack(A, A.data / a)
Base.zero(A::PackedArray) = _repack(A, zero(A.data))
Base.copy(A::PackedArray) = _repack(A, copy(A.data))

for op in (:+, :-)
    @eval function Base.$op(A::PackedArray{S,T,N}, B::PackedArray{S,U,N}) where {S,T,U,N}
        A.n == B.n || throw(DimensionMismatch("dimensions differ: $(A.n) vs $(B.n)"))
        return _repack(A, $op(A.data, B.data))
    end
end

Base.:(==)(A::PackedArray{S,T,N}, B::PackedArray{S,U,N}) where {S,T,U,N} = A.n == B.n && A.data == B.data

# permuting the indices of an antisymmetric array only changes the sign; of a symmetric one, nothing
function Base.permutedims(A::PackedArray{S,T,N}, perm) where {S,T,N}
    (length(perm) == N && sort(collect(perm)) == 1:N) ||
        throw(ArgumentError("$perm is not a permutation of 1:$N"))
    return S === :alt ? perm_sign(perm) * A : copy(A)
end

# a packed array of the right kind satisfies its symmetry by construction: no check needed
_is_antisymmetric(::PackedArray{:alt}; kw...) = true
_is_symmetric(::PackedArray{:sym}; kw...) = true

# --- shared check helpers ---
# sign = +1: symmetric, sign = -1: antisymmetric
function _is_exchange_symmetric(A::AbstractArray, sign::Int; atol=_default_atol(A))
    # adjacent transpositions generate S_n, so checking them suffices
    n = ndims(A)
    all(1:(n-1)) do k
        p = collect(1:n)
        p[k], p[k+1] = p[k+1], p[k]
        isapprox(A, sign * permutedims(A, p); atol)
    end
end

_is_symmetric(A::AbstractArray; kw...) = _is_exchange_symmetric(A, +1; kw...)
_is_antisymmetric(A::AbstractArray; kw...) = _is_exchange_symmetric(A, -1; kw...)

# ───────────────────── structured tensors (wrappers) ─────────────────────
#
# A structured tensor is a Tensor that is known to satisfy a symmetry. It keeps the underlying
# tensor in a field `t` and the constructors guarantee the symmetry holds.
# A new wrapper W only has to
#   • subtype AbstractStructuredTensor{P,Q} and have a field `t::Tensor`
#   • define  rewrap(w::W, t) = W{P,Q}(t)     (same structure, new underlying tensor)
# and then gets slot queries, indexing, calling, linear structure, ==, isapprox and display below.
# Anything that depends on the specific symmetry (∧, hodge, …) is defined on the wrapper itself.
abstract type AbstractStructuredTensor{P,Q} <: AbstractTensor end

Base.parent(w::AbstractStructuredTensor) = w.t

# a symmetric or antisymmetric tensor has P upper and Q lower slots (one of them 0) on a single space
function _check_structure(t::Tensor, P, Q, what)
    (P == 0 || Q == 0) || throw(ArgumentError("$what tensors are (k,0) or (0,k)"))
    valence(t) == (P, Q) ||
        throw(ArgumentError("a $what ($P,$Q) tensor needs $P upper and $Q lower slots, got slots $(variance(t))"))
    allequal(spaces(t)) ||
        throw(ArgumentError("a $what tensor needs all slots on one space, got $(spaces(t))"))
end

# wrapper that records "this tensor is symmetric"; either all-upper or all-lower
struct Sym{P,Q,T<:Tensor} <: AbstractStructuredTensor{P,Q}
    t::T
    function Sym{P,Q}(t::T) where {P,Q,T<:Tensor}
        _check_structure(t, P, Q, "symmetric")
        new{P,Q,T}(t)
    end
end

# wrapper that records "this tensor is antisymmetric"; either all-upper or all-lower
struct Alt{P,Q,T<:Tensor} <: AbstractStructuredTensor{P,Q}
    t::T
    function Alt{P,Q}(t::T) where {P,Q,T<:Tensor}
        _check_structure(t, P, Q, "antisymmetric")
        new{P,Q,T}(t)
    end
end

# --- checked outer constructors ---
function Alt(t::Tensor; atol=_default_atol(t.data))
    _is_antisymmetric(t.data; atol) || throw(ArgumentError("tensor is not antisymmetric"))
    P, Q = valence(t)
    return Alt{P,Q}(t)
end

function Sym(t::Tensor; atol=_default_atol(t.data))
    _is_symmetric(t.data; atol) || throw(ArgumentError("tensor is not symmetric"))
    P, Q = valence(t)
    return Sym{P,Q}(t)
end

# vectors and covectors: rank-1 tensors, trivially both symmetric and antisymmetric
struct Rank1{P,Q,T<:Tensor} <: AbstractStructuredTensor{P,Q}
    t::T
    function Rank1{P,Q}(t::T) where {P,Q,T<:Tensor}
        (P, Q) in ((1, 0), (0, 1)) || throw(ArgumentError("Rank1 is (1,0) or (0,1), got ($P,$Q)"))
        want = P == 1 ? (UP,) : (DOWN,)
        variance(t) == want ||
            throw(ArgumentError("a $(P == 1 ? "vector" : "covector") has slot variance $want, got $(variance(t))"))
        new{P,Q,T}(t)
    end
end

const Vec{T<:Tensor} = Rank1{1,0,T}      # element of V
const CoVec{T<:Tensor} = Rank1{0,1,T}    # element of V*

Vec(V::AbstractVectorSpace, data::AbstractVector) = Vec(Tensor(V, (UP,), data))
CoVec(V::AbstractVectorSpace, data::AbstractVector) = CoVec(Tensor(V, (DOWN,), data))

# a vector or covector counts as a (1-)symmetric or (1-)antisymmetric tensor
Alt(v::Rank1{P,Q}) where {P,Q} = Alt{P,Q}(parent(v))
Sym(v::Rank1{P,Q}) where {P,Q} = Sym{P,Q}(parent(v))

# Rank-0 objects that remember their kind. A scalar by itself cannot say whether it is a 0-form or a 0-vector,
# and ⋆ sends the former to an N-form and the latter to an N-vector. Only the Hodge star returns these;
# everything else returns plain scalars. A bare number given to ⋆ is read as a 0-form (a function).
struct ZeroForm{T<:Tensor} <: AbstractStructuredTensor{0,0}
    t::T
    function ZeroForm(t::T) where {T<:Tensor}
        nslots(t) == 0 || throw(ArgumentError("a 0-form has no slots, got slots $(variance(t))"))
        new{T}(t)
    end
end

struct ZeroVector{T<:Tensor} <: AbstractStructuredTensor{0,0}
    t::T
    function ZeroVector(t::T) where {T<:Tensor}
        nslots(t) == 0 || throw(ArgumentError("a 0-vector has no slots, got slots $(variance(t))"))
        new{T}(t)
    end
end

const _ZeroKind = Union{ZeroForm,ZeroVector}

ZeroForm(x::Number) = ZeroForm(Tensor((), (), fill(x)))
ZeroVector(x::Number) = ZeroVector(Tensor((), (), fill(x)))

rewrap(::Alt{P,Q}, t::Tensor) where {P,Q} = P + Q ≤ 1 ? _simplify(t) : Alt{P,Q}(t)
rewrap(::Sym{P,Q}, t::Tensor) where {P,Q} = P + Q ≤ 1 ? _simplify(t) : Sym{P,Q}(t)
rewrap(::Rank1{P,Q}, t::Tensor) where {P,Q} = Rank1{P,Q}(t)
rewrap(::ZeroForm, t::Tensor) = ZeroForm(t)
rewrap(::ZeroVector, t::Tensor) = ZeroVector(t)

# --- slot structure, indexing and calling all go through the underlying tensor ---
variance(w::AbstractStructuredTensor) = variance(parent(w))
spaces(w::AbstractStructuredTensor) = spaces(parent(w))
(w::AbstractStructuredTensor)(args...) = parent(w)(args...)
Base.getindex(w::AbstractStructuredTensor, I...) = parent(w)[I...]

# --- linear structure: the result keeps the symmetry ---
Base.:-(w::AbstractStructuredTensor) = rewrap(w, -parent(w))
Base.:*(a::Number, w::AbstractStructuredTensor) = rewrap(w, a * parent(w))
Base.:*(w::AbstractStructuredTensor, a::Number) = rewrap(w, parent(w) * a)
Base.:/(w::AbstractStructuredTensor, a::Number) = rewrap(w, parent(w) / a)
Base.zero(w::AbstractStructuredTensor) = rewrap(w, zero(parent(w)))

# the symmetries a wrapper guarantees (a rank-1 tensor has both)
_symmetries(::Alt) = (:alt,)
_symmetries(::Sym) = (:sym,)
_symmetries(::Rank1) = (:alt, :sym)
_symmetries(::ZeroForm) = (:zeroform,)          # a 0-form and a 0-vector are different kinds, like Vec and CoVec
_symmetries(::ZeroVector) = (:zerovector,)

_compatible(a, b) = any(in(_symmetries(b)), _symmetries(a))

_wrap(kind::Symbol, ::AbstractStructuredTensor{P,Q}, t::Tensor) where {P,Q} =
    P + Q ≤ 1 ? _simplify(t) : kind === :alt ? Alt{P,Q}(t) : Sym{P,Q}(t)

# wrap t = parent(a) ± parent(b) in the symmetry that a and b share (none → plain Tensor)
function _combine(a, b, t)
    typeof(a).name === typeof(b).name && return rewrap(a, t)
    shared = intersect(_symmetries(a), _symmetries(b))
    isempty(shared) && nslots(a) == 0 && throw(ArgumentError("cannot combine a 0-form with a 0-vector"))
    return isempty(shared) ? t : _wrap(first(shared), a, t)
end

Base.:+(a::AbstractStructuredTensor{P,Q}, b::AbstractStructuredTensor{P,Q}) where {P,Q} =
    _combine(a, b, parent(a) + parent(b))
Base.:-(a::AbstractStructuredTensor{P,Q}, b::AbstractStructuredTensor{P,Q}) where {P,Q} =
    _combine(a, b, parent(a) - parent(b))

# --- comparison: they share a symmetry and have the same underlying tensor ---
Base.:(==)(a::AbstractStructuredTensor, b::AbstractStructuredTensor) =
    _compatible(a, b) && parent(a) == parent(b)
Base.isapprox(a::AbstractStructuredTensor, b::AbstractStructuredTensor; kw...) =
    _compatible(a, b) && isapprox(parent(a), parent(b); kw...)
Base.hash(w::AbstractStructuredTensor, h::UInt) = hash(parent(w), h)

# the plain number inside a rank-0 object
scalarize(x::Number) = x
scalarize(T::Tensor) = nslots(T) == 0 ? T.data[] : throw(ArgumentError("a tensor with $(nslots(T)) slots is not a scalar"))
scalarize(w::AbstractStructuredTensor) = scalarize(parent(w))

Base.:(==)(z::_ZeroKind, x::Number) = scalarize(z) == x
Base.:(==)(x::Number, z::_ZeroKind) = scalarize(z) == x
Base.isapprox(z::_ZeroKind, x::Number; kw...) = isapprox(scalarize(z), x; kw...)
Base.isapprox(x::Number, z::_ZeroKind; kw...) = isapprox(x, scalarize(z); kw...)
Base.hash(z::_ZeroKind, h::UInt) = hash(scalarize(z), h)

# --- structured tensors are tensors: operations written for Tensor accept them too ---
_tensor(T::Tensor) = T
_tensor(w::AbstractStructuredTensor) = parent(w)

⊗(S::AbstractTensor, T::AbstractTensor) = _tensor(S) ⊗ _tensor(T)
contract(S::AbstractTensor, T::AbstractTensor, pairs) = contract(_tensor(S), _tensor(T), pairs)
contract(T::AbstractTensor, pairs) = contract(_tensor(T), pairs)
change_basis(w::AbstractStructuredTensor, args...) = rewrap(w, change_basis(parent(w), args...))

# --- slot permutations: slot j of the result is slot perm[j] of w ---
# A symmetric tensor is unchanged and an antisymmetric one changes by the sign of the permutation, so
# Sym and Alt stay what they are; a vector or covector has one slot, a 0-form / 0-vector none. For every
# other wrapper (Hom, Herm, the groups) the permuted object has no structure left and is a plain Tensor.
function _check_perm(w, perm)
    p = collect(Int, perm)
    sort(p) == 1:nslots(w) || throw(ArgumentError("$perm is not a permutation of the $(nslots(w)) slots"))
    return p
end

permute_slots(w::AbstractStructuredTensor, perm) = permute_slots(parent(w), perm)
permute_slots(s::Sym, perm) = (_check_perm(s, perm); s)
permute_slots(v::Rank1, perm) = (_check_perm(v, perm); v)
permute_slots(z::_ZeroKind, perm) = (_check_perm(z, perm); z)
function permute_slots(a::Alt, perm)
    p = _check_perm(a, perm)
    return perm_sign(p) == 1 ? a : -a
end

# --- switching storage: same tensor, packed or dense components ---
_symkind(::Alt) = :alt
_symkind(::Sym) = :sym

function packed(w::Union{Alt,Sym})
    t = parent(w)
    t.data isa PackedArray && return w
    return rewrap(w, _with(t, PackedArray{_symkind(w)}(t.data; check=false)))
end
packed(v::Rank1) = v                      # one index: nothing to pack

unpacked(w::Union{Alt,Sym}) = rewrap(w, _with(parent(w), Array(parent(w).data)))
unpacked(v::Rank1) = v

function antisymmetrize(T::Tensor)
    P, Q = valence(T)
    (P == 0 || Q == 0) || throw(ArgumentError("antisymmetrization needs a (k,0) or (0,k) tensor"))
    P + Q ≤ 1 && return _simplify(T)
    return Alt{P,Q}(_with(T, alt_sum(T.data) ./ factorial(P + Q)))
end

function symmetrize(T::Tensor)
    P, Q = valence(T)
    (P == 0 || Q == 0) || throw(ArgumentError("symmetrization needs a (k,0) or (0,k) tensor"))
    P + Q ≤ 1 && return _simplify(T)
    return Sym{P,Q}(_with(T, sym_sum(T.data) ./ factorial(P + Q)))
end

# already in the image of the projection: idempotent shortcut
antisymmetrize(a::Alt) = a
symmetrize(s::Sym) = s
antisymmetrize(v::Rank1) = v
symmetrize(v::Rank1) = v

const KVector{K} = Alt{K,0}    # antisymmetric element of V⊗…⊗V
const KForm{K} = Alt{0,K}    # antisymmetric element of V*⊗…⊗V*

# wrap a computed result as a k-form / k-vector in normal form (scalar, CoVec / Vec, or Alt of rank ≥ 2)
_kform(t::Tensor) = (t = _simplify(t); t isa Tensor ? KForm{nslots(t)}(t) : t)
_kvector(t::Tensor) = (t = _simplify(t); t isa Tensor ? KVector{nslots(t)}(t) : t)
_kform(x) = x
_kvector(x) = x

# the metric and its inverse, as ordinary symmetric tensors
inverse(g::Sym{0,2}) = Sym{2,0}(Tensor(space(g), (UP, UP), inv(_data(g))))
inverse(g::Sym{2,0}) = Sym{0,2}(Tensor(space(g), (DOWN, DOWN), inv(_data(g))))

# inv(g) is the inverse metric, like inv of a linear map
Base.inv(g::Sym{0,2}) = inverse(g)
Base.inv(g::Sym{2,0}) = inverse(g)


# promote vectors/covectors to 1-blades
KVector(v::Vec) = Alt(v)
KForm(ω::CoVec) = Alt(ω)

# core: α∧β = 1/(k+l)! · Σ_σ sgn(σ) σ·(α⊗β)
function wedge_tensor(S::Tensor, T::Tensor)
    ST = _otimes(S, T)
    return _with(ST, alt_sum(ST.data) ./ factorial(nslots(ST)))
end

# valid only when S and T are already antisymmetric (and of the same slot type)
function wedge_shuffle(S::Tensor, T::Tensor)
    k, l = nslots(S), nslots(T)
    n = k + l
    ST = _otimes(S, T)
    A = ST.data
    out = zero(A)
    for c in combinations(1:n, k)             # positions that receive α's indices
        σ = vcat(c, setdiff(1:n, c))          # a (k,l)-shuffle
        out .+= perm_sign(σ) .* permutedims(A, invperm(σ))
    end
    return _with(ST, out ./ binomial(n, k))
end

∧(α::KForm{K}, β::KForm{L}) where {K,L} = KForm{K+L}(wedge_shuffle(parent(α), parent(β)))
∧(α::KVector{K}, β::KVector{L}) where {K,L} = KVector{K+L}(wedge_shuffle(parent(α), parent(β)))

# vectors and covectors wedge directly
∧(v::Vec, w::Vec) = KVector(v) ∧ KVector(w)
∧(v::Vec, β::KVector{K}) where {K} = KVector(v) ∧ β
∧(α::KVector{K}, w::Vec) where {K} = α ∧ KVector(w)
∧(ω::CoVec, η::CoVec) = KForm(ω) ∧ KForm(η)
∧(ω::CoVec, β::KForm{K}) where {K} = KForm(ω) ∧ β
∧(α::KForm{K}, η::CoVec) where {K} = α ∧ KForm(η)
∧(a, b, c, rest...) = ∧(∧(a, b), c, rest...)     # associative, so left-fold is fine

# zero-forms are scalars
∧(x::Number, y::Number) = x * y
∧(x::Number, α::AbstractStructuredTensor) = x * α
∧(α::AbstractStructuredTensor, x::Number) = x * α
∧(z::_ZeroKind, w::_ZeroKind) = typeof(z).name === typeof(w).name ? scalarize(z) * w :
    throw(ArgumentError("cannot wedge a 0-form with a 0-vector"))
∧(z::_ZeroKind, α::AbstractStructuredTensor) = scalarize(z) * α
∧(α::AbstractStructuredTensor, z::_ZeroKind) = scalarize(z) * α

wedge_product(S, T) = S ∧ T

# ═════════════════ homomorphisms, endomorphisms and matrix groups ═════════════════
#
#   AbstractStructuredTensor{1,1}
#   └─ AbstractHom                 a linear map V → W: slots (UP on W, DOWN on V)
#      ├─ Hom{T}                   any linear map           wraps a Tensor
#      └─ AbstractEndo             V → V
#         ├─ Endo{T}               any endomorphism         wraps a Tensor
#         └─ AbstractGL            an element of GL(V) or of a subgroup of it
#            └─ GL{E}              det ≠ 0                  wraps an Endo
#               ├─ SL{G}           det = 1                  wraps a GL
#               ├─ O{G,M}          Aᵀ g A = g,  g::Sym{0,2} wraps a GL, carries g
#               │  └─ SO{P}        det = 1                  wraps an O
#               ├─ Sp{G,W}         Aᵀ ω A = ω,  ω::Alt{0,2} wraps a GL, carries ω
#               └─ U{G,H}          A† h A = h,  h::Herm     wraps a GL, carries h  (complex only)
#                  └─ SU{P}        det = 1                  wraps a U
#
# The wrappers nest: the subgroup chain is the wrapper chain. Wherever the machinery written for
# AbstractStructuredTensor needs "the" underlying tensor, parent(x) returns the innermost Tensor,
# however deep x is. The layers in between are reached with the accessors:
#
#   tensor(x)   the Tensor            endo(x)   the Endo          hom(x)    the Hom
#   gl(g)       the GL layer          matrix(x) component matrix  space(x)  the space (endomorphisms)
#   domain(f), codomain(f)            form(g) / metric(g) / symplectic_form(g) / hermitian_form(g)
#
# Constructors follow Alt / Sym: GL{E}(e) etc. are unchecked (they only fix the structure), while
# GL(e), SL(e), O(e, g), … check the defining property numerically (keyword atol).
#
# THE FORM IS DATA, NOT TYPE. O(g) is the subset of End(V) cut out by the tensor g, and g transforms
# under change_basis like any tensor, so it is a field. Products compare forms (=== first, then ==).
#
# Operations that stay in a group: *, inv, one, ^(Integer), change_basis (which also moves the form).
# Linear operations (+, -, scalar *, zero, exp, …) leave the group and return an Endo.

abstract type AbstractHom <: AbstractStructuredTensor{1,1} end
abstract type AbstractEndo <: AbstractHom end
abstract type AbstractGL <: AbstractEndo end

struct Hom{T<:Tensor} <: AbstractHom
    t::T
    function Hom(t::T) where {T<:Tensor}
        variance(t) == (UP, DOWN) ||
            throw(ArgumentError("a linear map has slot variances (UP, DOWN) = (codomain, domain), got $(variance(t))"))
        new{T}(t)
    end
end

struct Endo{T<:Tensor} <: AbstractEndo
    t::T
    function Endo(t::T) where {T<:Tensor}
        variance(t) == (UP, DOWN) ||
            throw(ArgumentError("an endomorphism has slot variances (UP, DOWN), got $(variance(t))"))
        t.spaces[1] == t.spaces[2] ||
            throw(ArgumentError("an endomorphism acts on one space, got $(t.spaces[1]) and $(t.spaces[2]); use Hom"))
        new{T}(t)
    end
end

# Hermitian form h(v, w) = v† H w, conjugate-linear in the first argument. A (0,2) tensor, but not a
# bilinear one, so it is not a Sym{0,2}: it transforms with A† H A, and only real scalars keep it Hermitian.
struct Herm{T<:Tensor} <: AbstractStructuredTensor{0,2}
    t::T
    function Herm{T}(t::T) where {T<:Tensor}
        variance(t) == (DOWN, DOWN) ||
            throw(ArgumentError("a Hermitian form has slot variances (DOWN, DOWN), got $(variance(t))"))
        allequal(spaces(t)) || throw(ArgumentError("a Hermitian form needs both slots on one space"))
        new{T}(t)
    end
end

struct GL{E<:Endo} <: AbstractGL
    inner::E
    GL{E}(inner::E) where {E<:Endo} = new{E}(inner)
end
struct SL{G<:GL} <: AbstractGL
    inner::G
    SL{G}(inner::G) where {G<:GL} = new{G}(inner)
end
struct O{G<:GL,M<:Sym{0,2}} <: AbstractGL
    inner::G
    g::M
    O{G,M}(inner::G, g::M) where {G<:GL,M<:Sym{0,2}} = new{G,M}(inner, g)
end
struct SO{P<:O} <: AbstractGL
    inner::P
    SO{P}(inner::P) where {P<:O} = new{P}(inner)
end
struct Sp{G<:GL,W<:Alt{0,2}} <: AbstractGL
    inner::G
    ω::W
    Sp{G,W}(inner::G, ω::W) where {G<:GL,W<:Alt{0,2}} = new{G,W}(inner, ω)
end
struct U{G<:GL,H<:Herm} <: AbstractGL
    inner::G
    h::H
    U{G,H}(inner::G, h::H) where {G<:GL,H<:Herm} = new{G,H}(inner, h)
end
struct SU{P<:U} <: AbstractGL
    inner::P
    SU{P}(inner::P) where {P<:U} = new{P}(inner)
end

# ───────────────────────── accessors ─────────────────────────

tensor(T::Tensor) = T
tensor(w::AbstractStructuredTensor) = parent(w)
Base.parent(g::AbstractGL) = parent(g.inner)          # the innermost Tensor
matrix(w::AbstractHom) = _data(w)
domain(f::AbstractHom) = spaces(f)[2]
codomain(f::AbstractHom) = spaces(f)[1]

hom(f::Hom) = f
hom(w::AbstractHom) = Hom(parent(w))
hom(T::Tensor) = Hom(T)
endo(e::Endo) = e
endo(g::AbstractGL) = endo(g.inner)
endo(f::Hom) = Endo(parent(f))
endo(T::Tensor) = Endo(T)
gl(g::GL) = g
gl(g::AbstractGL) = gl(g.inner)

_form(::Union{GL,SL}) = nothing
_form(g::O) = g.g
_form(g::Sp) = g.ω
_form(g::U) = g.h
_form(g::Union{SO,SU}) = _form(g.inner)
form(g::AbstractGL) = _form(g)
metric(g::Union{O,SO}) = _form(g)
symplectic_form(g::Sp) = g.ω
hermitian_form(g::Union{U,SU}) = _form(g)

# ───────────────────────── homomorphisms and endomorphisms ─────────────────────────

Hom(W::AbstractVectorSpace, V::AbstractVectorSpace, M::AbstractMatrix) = Hom(Tensor((UP, DOWN), (W, V), M))
Endo(V::AbstractVectorSpace, M::AbstractMatrix) = Endo(Tensor((UP, DOWN), (V, V), M))
Hom(w::AbstractHom) = Hom(parent(w))
Endo(w::AbstractHom) = Endo(parent(w))

rewrap(::Hom, t::Tensor) = Hom(t)
rewrap(::AbstractEndo, t::Tensor) = Endo(t)           # linear operations leave a group
_symmetries(::AbstractHom) = (:hom,)

# normal form of a (UP, DOWN) result: an Endo if both slots are on one space, else a Hom
_hom(t::Tensor) = t.spaces[1] == t.spaces[2] ? Endo(t) : Hom(t)

Base.:+(a::AbstractHom, b::AbstractHom) = _hom(parent(a) + parent(b))
Base.:-(a::AbstractHom, b::AbstractHom) = _hom(parent(a) - parent(b))

# composition: (g * f)(v) = g(f(v))
function Base.:*(g::AbstractHom, f::AbstractHom)
    codomain(f) == domain(g) ||
        throw(ArgumentError("cannot compose: the right factor maps into $(codomain(f)), the left one acts on $(domain(g))"))
    return _hom(contract(parent(g), parent(f), [(2, 1)]))
end
Base.:*(f::AbstractHom, v::Vec) = f(v)

Base.inv(f::AbstractHom) = _hom(Tensor((UP, DOWN), (domain(f), codomain(f)), inv(matrix(f))))
Base.one(e::AbstractEndo) =
    rewrap(e, _with(parent(e), Matrix{eltype(matrix(e))}(LinearAlgebra.I, dim(space(e)), dim(space(e)))))
Base.:^(e::AbstractEndo, p::Number) = rewrap(e, _with(parent(e), matrix(e)^p))

for f in (:exp, :log, :sqrt, :sin, :cos)
    @eval Base.$f(e::AbstractEndo) = Endo(_with(parent(e), $f(matrix(e))))
end

LinearAlgebra.det(e::AbstractEndo) = LinearAlgebra.det(matrix(e))
LinearAlgebra.tr(e::AbstractEndo) = LinearAlgebra.tr(matrix(e))
LinearAlgebra.eigvals(e::AbstractEndo) = LinearAlgebra.eigvals(matrix(e))

# eigenvectors come back as Vec's on the same space
function LinearAlgebra.eigen(e::AbstractEndo)
    F = LinearAlgebra.eigen(matrix(e))
    return (values=F.values, vectors=[Vec(space(e), F.vectors[:, j]) for j in 1:size(F.vectors, 2)])
end

# coefficients c₀,…,c_n of det(λ·1 − T) = Σ c_k λᵏ  (Faddeev–LeVerrier; no eigenvalues needed)
function charpoly(e::AbstractEndo)
    n = dim(space(e))
    R = typeof(one(eltype(matrix(e))) / 1)
    A = R.(matrix(e))
    M = zeros(R, n, n)
    c = Vector{R}(undef, n + 1)
    c[n+1] = one(R)
    for k in 1:n
        M = A * M + c[n+2-k] * LinearAlgebra.I
        c[n+1-k] = -LinearAlgebra.tr(A * M) / k
    end
    return c
end

# ───────────────────────── Hermitian forms ─────────────────────────

function Herm(t::Tensor; atol=_default_atol(t.data))
    isapprox(t.data, adjoint(t.data); atol) || throw(ArgumentError("tensor is not Hermitian"))
    return Herm{typeof(t)}(t)
end
Herm(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = Herm(Tensor(V, (DOWN, DOWN), M); kw...)

rewrap(::Herm, t::Tensor) = Herm{typeof(t)}(t)
_symmetries(::Herm) = (:herm,)

# only real scalars keep a form Hermitian; a complex multiple is a plain tensor
Base.:*(a::Number, h::Herm) = isreal(a) ? rewrap(h, real(a) * parent(h)) : a * parent(h)
Base.:*(h::Herm, a::Number) = a * h
Base.:/(h::Herm, a::Number) = isreal(a) ? rewrap(h, parent(h) / real(a)) : parent(h) / a

function (h::Herm)(v::Vec, w::Vec)
    (space(v) == space(h) && space(w) == space(h)) ||
        throw(ArgumentError("the vectors and the form live on different spaces"))
    return LinearAlgebra.dot(_data(v), _data(h) * _data(w))     # dot conjugates its first argument
end

# a sesquilinear form transforms with A† H A, not Aᵀ H A
function change_basis(h::Herm, V::AbstractVectorSpace, A::AbstractMatrix)
    size(A) == (dim(V), dim(V)) ||
        throw(DimensionMismatch("basis change for $V must be $(dim(V))×$(dim(V)), got $(size(A))"))
    V == space(h) || return h
    return rewrap(h, _with(parent(h), adjoint(A) * _data(h) * A))
end
change_basis(h::Herm, A::AbstractMatrix) = change_basis(h, space(h), A)
function change_basis(h::Herm, bases::Pair{<:AbstractVectorSpace,<:AbstractMatrix}...)
    for (V, A) in bases
        h = change_basis(h, V, A)
    end
    return h
end

# ───────────────────────── checked constructors of the groups ─────────────────────────

_identity(::Type{T}, n) where {T} = Matrix{T}(LinearAlgebra.I, n, n)
_nondegenerate(M, atol) = abs(LinearAlgebra.det(M)) > atol
_gl(e::Endo) = GL{typeof(e)}(e)

function _check_form(e::Endo, form, what)
    space(form) == space(e) ||
        throw(ArgumentError("the $what acts on $(space(form)), the endomorphism on $(space(e))"))
end

function GL(e::Endo; atol=_default_atol(matrix(e)))
    d = LinearAlgebra.det(matrix(e))
    abs(d) > atol || throw(ArgumentError("the endomorphism is singular (det = $d), so it is not in GL"))
    return _gl(e)
end
GL(t::Tensor; kw...) = GL(Endo(t); kw...)
GL(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = GL(Endo(V, M); kw...)
GL(g::AbstractGL) = gl(g)                              # forget the extra structure

function SL(g::GL; atol=_default_atol(matrix(g)))
    d = LinearAlgebra.det(matrix(g))
    isapprox(d, 1; atol) || throw(ArgumentError("det = $d ≠ 1, so the element is not in SL"))
    return SL{typeof(g)}(g)
end
SL(e::AbstractEndo; atol=_default_atol(matrix(e))) = SL(GL(endo(e); atol); atol)

# O(g): any field, any nondegenerate symmetric g; the condition is Aᵀ g A = g (transpose, not adjoint)
function O(e::AbstractEndo, g::Sym{0,2}; atol=_default_atol(matrix(e)))
    e = endo(e)
    _check_form(e, g, "metric")
    A, G = matrix(e), _data(g)
    _nondegenerate(G, atol) || throw(ArgumentError("the metric is degenerate"))
    isapprox(transpose(A) * G * A, G; atol) ||
        throw(ArgumentError("Aᵀ g A ≠ g: the element does not preserve this metric, so it is not in O(g)"))
    i = _gl(e)
    return O{typeof(i),typeof(g)}(i, g)
end
O(e::AbstractEndo; kw...) = O(e, _default_metric(space(e)); kw...)     # the active geometry's metric, else Euclidean
O(so::SO) = so.inner

function SO(o::O; atol=_default_atol(matrix(o)))
    d = LinearAlgebra.det(matrix(o))
    isapprox(d, 1; atol) || throw(ArgumentError("det = $d ≠ 1: the element is in O but not in SO"))
    return SO{typeof(o)}(o)
end
SO(e::AbstractEndo, args...; atol=_default_atol(matrix(e))) = SO(O(e, args...; atol); atol)

# Sp(ω): Aᵀ ω A = ω for a nondegenerate alternating ω (so the dimension is even; det is automatically 1)
function Sp(e::AbstractEndo, ω::Alt{0,2}; atol=_default_atol(matrix(e)))
    e = endo(e)
    _check_form(e, ω, "symplectic form")
    A, W = matrix(e), _data(ω)
    _nondegenerate(W, atol) || throw(ArgumentError("the symplectic form is degenerate"))
    isapprox(transpose(A) * W * A, W; atol) ||
        throw(ArgumentError("Aᵀ ω A ≠ ω: the element does not preserve this form, so it is not in Sp(ω)"))
    i = _gl(e)
    return Sp{typeof(i),typeof(ω)}(i, ω)
end
Sp(e::AbstractEndo; kw...) = Sp(e, standard_symplectic(space(e)); kw...)

# U(h): A† h A = h. Needs a field with a conjugation, so a complex space; real components → use O.
function U(e::AbstractEndo, h::Herm; atol=_default_atol(matrix(e)))
    e = endo(e)
    scalartype(space(e)) <: Complex ||
        throw(ArgumentError("unitary groups need a complex space (the scalars here are $(scalartype(space(e)))); use O for real components"))
    _check_form(e, h, "Hermitian form")
    A, H = matrix(e), _data(h)
    _nondegenerate(H, atol) || throw(ArgumentError("the Hermitian form is degenerate"))
    isapprox(adjoint(A) * H * A, H; atol) ||
        throw(ArgumentError("A† h A ≠ h: the element does not preserve this form, so it is not in U(h)"))
    i = _gl(e)
    return U{typeof(i),typeof(h)}(i, h)
end
U(e::AbstractEndo; kw...) = U(e, standard_hermitian(space(e)); kw...)
U(su::SU) = su.inner

function SU(u::U; atol=_default_atol(matrix(u)))
    d = LinearAlgebra.det(matrix(u))
    isapprox(d, 1; atol) || throw(ArgumentError("det = $d ≠ 1: the element is in U but not in SU"))
    return SU{typeof(u)}(u)
end
SU(e::AbstractEndo, args...; atol=_default_atol(matrix(e))) = SU(U(e, args...; atol); atol)

# ───────────────────────── standard forms ─────────────────────────

# diag(+1 (p times), −1 (q times)): O(p,q)
function signature_metric(V::AbstractVectorSpace, p::Int, q::Int)
    p + q == dim(V) || throw(ArgumentError("signature ($p,$q) needs a space of dimension $(p+q), got $(dim(V))"))
    return metric_tensor(V, Matrix(LinearAlgebra.Diagonal(vcat(fill(1.0, p), fill(-1.0, q)))))
end

# ω = [0 1; −1 0] in n/2 × n/2 blocks
function standard_symplectic(V::AbstractVectorSpace)
    n = dim(V)
    iseven(n) || throw(ArgumentError("a symplectic form needs an even dimension, got $n"))
    m = n ÷ 2
    Ω = [zeros(m, m) _identity(Float64, m); -_identity(Float64, m) zeros(m, m)]
    return Alt(Tensor(V, (DOWN, DOWN), Ω))
end

standard_hermitian(V::AbstractVectorSpace) = Herm(V, _identity(scalartype(V), dim(V)))

# ───────────────────────── convenience constructors ─────────────────────────
#
# Every wrapper can be built straight from a space and its components, without constructing a
# Tensor first. The conventions are those of the rest of the file: parametric constructors
# (Sym{P,Q}(…), Alt{P,Q}(…), KVector{K}(…), …) only fix the structure and check the slot layout;
# the unparametrized ones (Sym(V, variance, data), SL(V, M), …) also check the defining property.
#
#   Vec(V, x)   CoVec(V, ω)   Hom(W, V, M)   Endo(V, M)   Herm(V, H)   GL(V, M)     (defined above)
#
#   Rank1{P,Q}(V, x)                      (1,0) or (0,1) from components
#   Sym{P,Q}(V, data)                     all P upper or all Q lower slots on V          (unchecked)
#   Sym(V, variance, data; atol)          the same, any variance tuple                    (checked)
#   Alt{P,Q}(V, data)   Alt(V, variance, data; atol)
#   KVector{K}(V, data)   KVector(V, data)    K = ndims(data)
#   KForm{K}(V, data)     KForm(V, data)
#   BareSymbol(variance, data)            variance may be any indexable container, "ud", UP, UP => n
#
#   SL(V, M)   O(V, M [, g])   SO(V, M [, g])   Sp(V, M [, ω])   U(V, M [, h])   SU(V, M [, h])
#
# For the groups, the form g / ω / h may be given either as the form itself or as its component
# matrix on V; left out, it is the standard one (Euclidean, standard symplectic, standard Hermitian).

_slot_variance(P::Int, Q::Int) = (ntuple(_ -> UP, P)..., ntuple(_ -> DOWN, Q)...)

# --- vectors and covectors ---
Rank1{P,Q}(V::AbstractVectorSpace, data::AbstractVector) where {P,Q} =
    Rank1{P,Q}(Tensor(V, P == 1 ? (UP,) : (DOWN,), data))

# --- symmetric and antisymmetric tensors ---
Sym{P,Q}(V::AbstractVectorSpace, data::AbstractArray) where {P,Q} =
    Sym{P,Q}(Tensor(V, _slot_variance(P, Q), data))
Alt{P,Q}(V::AbstractVectorSpace, data::AbstractArray) where {P,Q} =
    Alt{P,Q}(Tensor(V, _slot_variance(P, Q), data))

Sym(V::AbstractVectorSpace, variance, data::AbstractArray; kw...) = Sym(Tensor(V, variance, data); kw...)
Alt(V::AbstractVectorSpace, variance, data::AbstractArray; kw...) = Alt(Tensor(V, variance, data); kw...)

# --- k-vectors and k-forms (K is read off the data; KVector{K}(V, data) goes through Alt{K,0} above) ---
_krank(data::AbstractArray) = ndims(data) ≥ 1 ? ndims(data) :
    throw(ArgumentError("a k-vector or k-form needs k ≥ 1, got data with no indices"))
KVector(V::AbstractVectorSpace, data::AbstractArray) = KVector{_krank(data)}(V, data)
KForm(V::AbstractVectorSpace, data::AbstractArray) = KForm{_krank(data)}(V, data)

# --- bare symbols: variance as a vector, tuple of Variance, … ---
function BareSymbol(variance, data::AbstractArray)
    var = _variance_tuple(variance, ndims(data))      # also accepts "ud", UP, UP => n
    _slotcheck(var, nothing, data)
    return BareSymbol(ntuple(k -> convert(Variance, var[k]), ndims(data)), data)
end

# --- the forms: a form, or its component matrix on V ---
_as_metric(V, g::Sym{0,2}) = g
_as_metric(V, G::AbstractMatrix) = Sym(Tensor(V, (DOWN, DOWN), G))
_as_symplectic(V, ω::Alt{0,2}) = ω
_as_symplectic(V, W::AbstractMatrix) = Alt(Tensor(V, (DOWN, DOWN), W))
_as_hermitian(V, h::Herm) = h
_as_hermitian(V, H::AbstractMatrix) = Herm(V, H)

# --- matrix groups from a space and a component matrix ---
SL(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = SL(Endo(V, M); kw...)

O(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = O(Endo(V, M); kw...)
O(V::AbstractVectorSpace, M::AbstractMatrix, g::Union{Sym{0,2},AbstractMatrix}; kw...) =
    O(Endo(V, M), _as_metric(V, g); kw...)

SO(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = SO(Endo(V, M); kw...)
SO(V::AbstractVectorSpace, M::AbstractMatrix, g::Union{Sym{0,2},AbstractMatrix}; kw...) =
    SO(Endo(V, M), _as_metric(V, g); kw...)

Sp(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = Sp(Endo(V, M); kw...)
Sp(V::AbstractVectorSpace, M::AbstractMatrix, ω::Union{Alt{0,2},AbstractMatrix}; kw...) =
    Sp(Endo(V, M), _as_symplectic(V, ω); kw...)

U(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = U(Endo(V, M); kw...)
U(V::AbstractVectorSpace, M::AbstractMatrix, h::Union{Herm,AbstractMatrix}; kw...) =
    U(Endo(V, M), _as_hermitian(V, h); kw...)

SU(V::AbstractVectorSpace, M::AbstractMatrix; kw...) = SU(Endo(V, M); kw...)
SU(V::AbstractVectorSpace, M::AbstractMatrix, h::Union{Herm,AbstractMatrix}; kw...) =
    SU(Endo(V, M), _as_hermitian(V, h); kw...)

# ───────────────────────── group structure ─────────────────────────

_tower(g::GL) = (g,)
_tower(g::AbstractGL) = (g, _tower(g.inner)...)

# the same group (same form) around a new endomorphism, unchecked: used by *, inv, one, ^
_regroup(::GL, e::Endo) = _gl(e)
_regroup(g::SL, e::Endo) = (i = _regroup(g.inner, e); SL{typeof(i)}(i))
_regroup(g::O, e::Endo) = (i = _regroup(g.inner, e); O{typeof(i),typeof(g.g)}(i, g.g))
_regroup(g::SO, e::Endo) = (i = _regroup(g.inner, e); SO{typeof(i)}(i))
_regroup(g::Sp, e::Endo) = (i = _regroup(g.inner, e); Sp{typeof(i),typeof(g.ω)}(i, g.ω))
_regroup(g::U, e::Endo) = (i = _regroup(g.inner, e); U{typeof(i),typeof(g.h)}(i, g.h))
_regroup(g::SU, e::Endo) = (i = _regroup(g.inner, e); SU{typeof(i)}(i))

# smallest group containing both: the first layer of a whose family also occurs in b's chain
function _meet(a::AbstractGL, b::AbstractGL)
    for x in _tower(a), y in _tower(b)
        typeof(x).name === typeof(y).name && return (x, y)
    end
end

function _sameform(x, y)
    f, h = _form(x), _form(y)
    (f === h || f == h) && return
    throw(ArgumentError("the two elements preserve different forms, so they do not multiply inside one group; use GL(a) * GL(b) for the product in GL"))
end

function Base.:*(a::AbstractGL, b::AbstractGL)
    x, y = _meet(a, b)
    _sameform(x, y)
    return _regroup(x, endo(x) * endo(y))
end
Base.inv(g::AbstractGL) = _regroup(g, inv(endo(g)))
Base.one(g::AbstractGL) = _regroup(g, one(endo(g)))
Base.:^(g::AbstractGL, n::Integer) = _regroup(g, endo(g)^n)

# ───────────────────────── coordinate changes and the group action ─────────────────────────
#
# A coordinate change moves the element AND the form it preserves, so the result is again a
# group element (of the group of the transformed form).

change_basis(g::GL, args...) = _gl(change_basis(g.inner, args...))
change_basis(g::SL, args...) = (i = change_basis(g.inner, args...); SL{typeof(i)}(i))
change_basis(g::O, args...) =
    (i = change_basis(g.inner, args...); m = change_basis(g.g, args...); O{typeof(i),typeof(m)}(i, m))
change_basis(g::SO, args...) = (i = change_basis(g.inner, args...); SO{typeof(i)}(i))
change_basis(g::Sp, args...) =
    (i = change_basis(g.inner, args...); w = change_basis(g.ω, args...); Sp{typeof(i),typeof(w)}(i, w))
change_basis(g::U, args...) =
    (i = change_basis(g.inner, args...); h = change_basis(g.h, args...); U{typeof(i),typeof(h)}(i, h))
change_basis(g::SU, args...) = (i = change_basis(g.inner, args...); SU{typeof(i)}(i))

# a GL element as the change of basis e'_j = Σ_i A[i,j] e_i
change_basis(T::Tensor, g::AbstractGL) = change_basis(T, space(g), matrix(g))
change_basis(h::Herm, g::AbstractGL) = change_basis(h, space(g), matrix(g))

# the active action of g on any tensor: act(g, v) = g*v, act(g, E) = g E g⁻¹, act(g, ω) = ω∘g⁻¹.
# (The passive change of basis by g is act(inv(g), ·).)
act(g::AbstractGL, T::AbstractTensor) = change_basis(T, inv(g))

# ───────────────────────── display ─────────────────────────

_gname(::GL) = "GL"
_gname(::SL) = "SL"
_gname(::O) = "O"
_gname(::SO) = "SO"
_gname(::Sp) = "Sp"
_gname(::U) = "U"
_gname(::SU) = "SU"

_title(f::Hom) = string("Linear map ", domain(f), " → ", codomain(f))
_title(e::Endo) = string("Endomorphism", _spacestr(spaces(e)))
_title(g::AbstractGL) = string("Element of ", _gname(g), "(", dim(space(g)), ")", _spacestr(spaces(g)))
_title(h::Herm) = string("Hermitian form", _spacestr(spaces(h)))

Base.show(io::IO, f::Hom) = print(io, "Hom(", dim(codomain(f)), "←", dim(domain(f)), ")")
Base.show(io::IO, e::Endo) = print(io, "Endo(", dim(space(e)), ")")
Base.show(io::IO, g::AbstractGL) = print(io, _gname(g), "(", dim(space(g)), ")")
Base.show(io::IO, h::Herm) = print(io, "Herm(", dim(space(h)), ")")

# Slot i (absolute position) is lowered / raised in place: every slot keeps its position.
# (A contraction puts the new slot first; _restore_slot moves it back to position i.)
_restore_slot(X, i) = (X isa Tensor && i > 1) ? permute_slots(X, vcat(2:i, 1, (i+1):nslots(X))) : X

lower(T::Tensor, i::Int, g::Sym{0,2}) = _restore_slot(contract(parent(g), T, [(2, i)]), i)
raise(T::Tensor, j::Int, ginv::Sym{2,0}) = _restore_slot(contract(parent(ginv), T, [(2, j)]), j)

raise(T::Tensor, j::Int, g::Sym{0,2}) = raise(T, j, inverse(g))

# any structured tensor (Sym, Alt, Hom, Herm, a group element, a vector, …) can have a slot lowered or
# raised; lowering one slot generally destroys the structure, so the result is that of the underlying
# tensor: a plain Tensor, or in normal form a CoVec / Vec / scalar when at most one slot is left
# (a raised covector is a vector, a lowered vector a covector)
lower(w::AbstractStructuredTensor, i::Int, g::Sym{0,2}) = lower(parent(w), i, g)
raise(w::AbstractStructuredTensor, j::Int, ginv::Sym{2,0}) = raise(parent(w), j, ginv)
raise(w::AbstractStructuredTensor, j::Int, g::Sym{0,2}) = raise(parent(w), j, g)

function lower_all(a::KVector{K}, g::Sym{0,2}) where {K}
    T = parent(a)
    for j in 1:K
        T = lower(T, j, g)
    end
    return _kform(T)
end
lower_all(a::KVector, ginv::Sym{2,0}) = lower_all(a, inverse(ginv))

function raise_all(α::KForm{K}, ginv::Sym{2,0}) where {K}
    T = parent(α)
    for j in 1:K
        T = raise(T, j, ginv)
    end
    return _kvector(T)
end
raise_all(α::KForm, g::Sym{0,2}) = raise_all(α, inverse(g))

# Traces extend LinearAlgebra.tr (a different signature is just another method); they return the scalar.
# tr(T) for a (1,1) tensor; tr(T, g) for a (0,2) or (2,0) tensor with respect to a metric.
function LinearAlgebra.tr(T::Tensor)
    nslots(T) == 2 || throw(ArgumentError("expected a (1,1) tensor, got slots $(variance(T))"))
    if T.variance == (DOWN, DOWN) || T.variance == (UP, UP)      # needs a metric: take the active one
        M = _ambient(T)
        M === nothing || return LinearAlgebra.tr(M, T)
    end
    return contract(T, [(1, 2)])
end

function LinearAlgebra.tr(T::Tensor, ginv::Sym{2,0})          # of a (0,2) tensor
    variance(T) == (DOWN, DOWN) || throw(ArgumentError("expected a (0,2) tensor, got slots $(variance(T))"))
    return contract(raise(T, 1, ginv), [(1, 2)])
end

function LinearAlgebra.tr(T::Tensor, g::Sym{0,2})             # of a (2,0) tensor, or of a (0,2) tensor
    variance(T) == (UP, UP) && return contract(lower(T, 1, g), [(1, 2)])
    variance(T) == (DOWN, DOWN) && return LinearAlgebra.tr(T, inverse(g))
    throw(ArgumentError("expected a (2,0) or (0,2) tensor, got slots $(variance(T))"))
end

# the wrappers (Sym, Alt, Herm, Hom, …) take the trace of their underlying tensor
LinearAlgebra.tr(w::AbstractStructuredTensor) = LinearAlgebra.tr(parent(w))
LinearAlgebra.tr(w::AbstractStructuredTensor, ginv::Sym{2,0}) = LinearAlgebra.tr(parent(w), ginv)
LinearAlgebra.tr(w::AbstractStructuredTensor, g::Sym{0,2}) = LinearAlgebra.tr(parent(w), g)

const trace = LinearAlgebra.tr

# ───────────── (0,2) tensor → endomorphism via the metric: T^i_j = g^{ik} T_{kj} ─────────────
# invariants of this map (trace, det, eigenvalues) are the invariants of T relative to g
function as_endomorphism(T::Tensor, ginv::Sym{2,0})            # (0,2) → (UP, DOWN)
    variance(T) == (DOWN, DOWN) || throw(ArgumentError("expected a (0,2) tensor, got slots $(variance(T))"))
    return raise(T, 1, ginv)
end

function as_endomorphism(T::Tensor, g::Sym{0,2})               # (2,0) → (UP, DOWN)
    variance(T) == (UP, UP) || throw(ArgumentError("expected a (2,0) tensor, got slots $(variance(T))"))
    return lower(T, 2, g)
end

metric_tensor(S::FreeSpace, A::AbstractArray{<:Number,2}) = Sym(Tensor(S, (DOWN, DOWN), A))

euclidean_metric(S::FreeSpace) = metric_tensor(S, Matrix{Float64}(LinearAlgebra.I, dim(S), dim(S)))

function volume_form(g::Sym{0,2}; orientation=1)
    n = dim(space(g))
    s = orientation * sqrt(abs(LinearAlgebra.det(_data(g))))
    c = s / factorial(n)                               # the single independent component
    data = AltArray{typeof(c),n}((_...) -> c, n)
    return _kform(Tensor(space(g), ntuple(_ -> DOWN, n), data))
end

function hodge(α::Alt{0,K}, ginv::Sym{2,0}, w::AbstractStructuredTensor{0,N}) where {K,N}
    T = parent(α)
    for j in 1:K
        T = raise(T, j, ginv)             # ends as a (K,0) tensor α^{i₁…i_K}
    end
    R = T ⊗ parent(w)
    R = contract(R, [(i, K + i) for i in 1:K])     # pairs α's i-th index with vol's i-th slot
    r = (factorial(N) ÷ factorial(N - K)) * R
    return K == N ? ZeroForm(r) : _kform(r)           # ⋆ of an N-form is a 0-form
end

hodge(α::Alt{0,K}, g::Sym{0,2}, w::AbstractStructuredTensor{0,N}) where {K,N} =
    hodge(α, inverse(g), w)

hodge(α::Alt{0,K}, g::Sym{0,2}; orientation=+1) where {K} =
    hodge(α, inverse(g), volume_form(g; orientation=orientation))

hodge(a::KVector{K}, g::Sym{0,2}; orientation=+1) where {K} =
    raise_all(hodge(lower_all(a, g), g; orientation=orientation), g)

function hodge_inv(β::Alt{0,M}, g::Sym{0,2}; orientation=+1) where {M}
    N = dim(space(g))
    s = sign(LinearAlgebra.det(_data(g)))
    return ((-1)^(M * (N - M)) * s) * hodge(β, g; orientation=orientation)
end

hodge_inv(b::KVector{M}, g::Sym{0,2}; orientation=+1) where {M} =
    raise_all(hodge_inv(lower_all(b, g), g; orientation=orientation), g)

# vectors and covectors are 1-blades
hodge(v::Vec, g::Sym{0,2}; kw...) = hodge(KVector(v), g; kw...)
hodge(ω::CoVec, g::Sym{0,2}; kw...) = hodge(KForm(ω), g; kw...)
hodge(ω::CoVec, ginv::Sym{2,0}, w::AbstractStructuredTensor{0}) = hodge(KForm(ω), ginv, w)
hodge(ω::CoVec, g::Sym{0,2}, w::AbstractStructuredTensor{0}) = hodge(KForm(ω), g, w)
hodge_inv(v::Vec, g::Sym{0,2}; kw...) = hodge_inv(KVector(v), g; kw...)
hodge_inv(ω::CoVec, g::Sym{0,2}; kw...) = hodge_inv(KForm(ω), g; kw...)
lower_all(v::Vec, g::Sym{0,2}) = lower(v, 1, g)
lower_all(v::Vec, ginv::Sym{2,0}) = lower_all(v, inverse(ginv))
raise_all(ω::CoVec, ginv::Sym{2,0}) = raise(ω, 1, ginv)
raise_all(ω::CoVec, g::Sym{0,2}) = raise_all(ω, inverse(g))

# Rank 0. A bare number is a 0-form (a function); ZeroForm / ZeroVector say which kind they are.
# ⋆ of a 0-form is x·vol (an N-form); ⋆ of a 0-vector is the N-vector x·vol^♯. Lowering turns a 0-vector into a
# 0-form and raising the reverse, so ⋆⋆ closes up on 0-vectors and N-vectors too.
lower_all(x::Number, g::Sym) = x
raise_all(x::Number, g::Sym) = x
lower_all(z::ZeroVector, g::Sym) = ZeroForm(scalarize(z))
raise_all(z::ZeroForm, g::Sym) = ZeroVector(scalarize(z))
lower_all(z::ZeroForm, g::Sym) = z
raise_all(z::ZeroVector, g::Sym) = z

hodge(z::ZeroForm, ::Sym, w::AbstractStructuredTensor{0}) = scalarize(z) * w
hodge(z::ZeroForm, g::Sym{0,2}; orientation=+1) = hodge(z, g, volume_form(g; orientation=orientation))
hodge(z::ZeroVector, g::Sym{0,2}; kw...) = raise_all(hodge(lower_all(z, g), g; kw...), g)
hodge(x::Number, g::Sym{0,2}; kw...) = hodge(ZeroForm(x), g; kw...)
hodge_inv(z::ZeroForm, g::Sym{0,2}; orientation=+1) = sign(LinearAlgebra.det(_data(g))) * hodge(z, g; orientation=orientation)
hodge_inv(z::ZeroVector, g::Sym{0,2}; kw...) = raise_all(hodge_inv(lower_all(z, g), g; kw...), g)
hodge_inv(x::Number, g::Sym{0,2}; kw...) = hodge_inv(ZeroForm(x), g; kw...)

# an explicit Alt{0,0} is both KForm{0} and KVector{0}; it is read as a 0-form
hodge(a::Alt{0,0}, g::Sym{0,2}; kw...) = hodge(ZeroForm(parent(a)), g; kw...)
hodge_inv(a::Alt{0,0}, g::Sym{0,2}; kw...) = hodge_inv(ZeroForm(parent(a)), g; kw...)

♭(g::Sym{0,2}) = v -> lower(v, 1, g)
♯(ginv::Sym{2,0}) = ω -> raise(ω, 1, ginv)
♯(g::Sym{0,2}) = ω -> raise(ω, 1, inverse(g))

function interior(a::KVector{L}, α::KForm{K}) where {L,K}
    L ≤ K || throw(ArgumentError("cannot contract a $L-vector into a $K-form"))
    r = contract(parent(a), parent(α), [(i, i) for i in 1:L])
    return _kform((factorial(K) ÷ factorial(K - L)) * r)
end

function interior(α::KForm{K}, a::KVector{L}) where {K,L}
    K ≤ L || throw(ArgumentError("cannot contract a $K-form into a $L-vector"))
    r = contract(parent(α), parent(a), [(i, i) for i in 1:K])
    return _kvector((factorial(L) ÷ factorial(L - K)) * r)
end

# vectors and covectors are 1-blades
interior(v::Vec, α::KForm) = interior(KVector(v), α)
interior(ω::CoVec, a::KVector) = interior(KForm(ω), a)
interior(a::KVector, ω::CoVec) = interior(a, KForm(ω))
interior(α::KForm, v::Vec) = interior(α, KVector(v))
interior(v::Vec, ω::CoVec) = ω(v)
interior(ω::CoVec, v::Vec) = ω(v)

const ι = interior

interior_adjoint(v::Vec, α::KForm, g::Sym{0,2}) = lower(v, 1, g) ∧ α
interior_adjoint(ω::CoVec, a::KVector, g::Sym{0,2}) = raise(ω, 1, g) ∧ a

const ȷ = interior_adjoint

# pairing ⟨α, a⟩ of a k-form with a k-vector
pairing(α::KForm{K}, a::KVector{K}) where {K} = interior(a, α)
pairing(a::KVector{K}, α::KForm{K}) where {K} = interior(a, α)

pairing(ω::CoVec, v::Vec) = ω(v)
pairing(v::Vec, ω::CoVec) = ω(v)

# inner products, norms and the cross product extend LinearAlgebra's functions with new signatures
LinearAlgebra.dot(a::KVector{K}, b::KVector{K}, g::Sym{0,2}) where {K} = pairing(lower_all(b, g), a)
LinearAlgebra.dot(α::KForm{K}, β::KForm{K}, ginv::Sym{2,0}) where {K} = pairing(α, raise_all(β, ginv))
LinearAlgebra.dot(v::Vec, w::Vec, g::Sym{0,2}) = pairing(lower_all(w, g), v)
LinearAlgebra.dot(ω::CoVec, η::CoVec, ginv::Sym{2,0}) = pairing(ω, raise_all(η, ginv))
LinearAlgebra.norm(a::KVector, g::Sym{0,2}) = sqrt(LinearAlgebra.dot(a, a, g))
LinearAlgebra.norm(v::Vec, g::Sym{0,2}) = sqrt(LinearAlgebra.dot(v, v, g))

# Without a metric, dot and norm are the standard inner product of the components: the Euclidean metric
# over the reals, the standard Hermitian form over the complexes. Like LinearAlgebra.dot on arrays, dot
# conjugates its first argument for complex scalars (the bilinear dot(v, w, g) above does not), so
# norm(x)^2 == dot(x, x). norm(x, p) is the p-norm of the components (of the coefficients on the
# increasing basis blades, for k-vectors and k-forms). Both arguments must live on the same space.
function _same_space(a, b)
    space(a) == space(b) ||
        throw(ArgumentError("the arguments live on different spaces: $(space(a)) and $(space(b))"))
end

# coefficients of a k-vector / k-form on the basis blades e_{i₁}∧…∧e_{i_k}, i₁<…<i_k
function _blade_coefficients(a::Alt{P,Q}) where {P,Q}
    K = P + Q
    A = _data(a)
    return [factorial(K) * A[idx...] for idx in combinations(1:dim(space(a)), K)]
end

function _dot_coefficients(a::Alt, b::Alt)
    _same_space(a, b)
    z = zero(promote_type(eltype(_data(a)), eltype(_data(b))))
    return sum((conj(x) * y for (x, y) in zip(_blade_coefficients(a), _blade_coefficients(b))); init=z)
end

function _norm_coefficients(a::Alt, p::Real)
    c = _blade_coefficients(a)
    return isempty(c) ? float(zero(eltype(_data(a)))) : LinearAlgebra.norm(c, p)
end

function _dot_components(v::Rank1, w::Rank1)
    _same_space(v, w)
    return LinearAlgebra.dot(_data(v), _data(w))
end

# With a geometry active (see "geometry context" below) dot(x, y) and norm(x) use its metric instead.
LinearAlgebra.dot(v::Vec, w::Vec) =
    (M = _ambient(v)) === nothing ? _dot_components(v, w) : LinearAlgebra.dot(M, v, w)
LinearAlgebra.dot(ω::CoVec, η::CoVec) =
    (M = _ambient(ω)) === nothing ? _dot_components(ω, η) : LinearAlgebra.dot(M, ω, η)
LinearAlgebra.dot(a::KVector{K}, b::KVector{K}) where {K} =
    (M = _ambient(a)) === nothing ? _dot_coefficients(a, b) : LinearAlgebra.dot(M, a, b)
LinearAlgebra.dot(α::KForm{K}, β::KForm{K}) where {K} =
    (M = _ambient(α)) === nothing ? _dot_coefficients(α, β) : LinearAlgebra.dot(M, α, β)

# norm(x) follows the active geometry; norm(x, p) is always the p-norm of the components
LinearAlgebra.norm(v::Vec) =
    (M = _ambient(v)) === nothing ? LinearAlgebra.norm(_data(v)) : LinearAlgebra.norm(M, v)
LinearAlgebra.norm(ω::CoVec) =
    (M = _ambient(ω)) === nothing ? LinearAlgebra.norm(_data(ω)) : LinearAlgebra.norm(M, ω)
LinearAlgebra.norm(a::KVector) =
    (M = _ambient(a)) === nothing ? _norm_coefficients(a, 2) : LinearAlgebra.norm(M, a)
LinearAlgebra.norm(α::KForm) =
    (M = _ambient(α)) === nothing ? _norm_coefficients(α, 2) : LinearAlgebra.norm(M, α)
LinearAlgebra.norm(v::Vec, p::Real) = LinearAlgebra.norm(_data(v), p)
LinearAlgebra.norm(ω::CoVec, p::Real) = LinearAlgebra.norm(_data(ω), p)
LinearAlgebra.norm(a::KVector, p::Real) = _norm_coefficients(a, p)
LinearAlgebra.norm(α::KForm, p::Real) = _norm_coefficients(α, p)

# anything else would fall through to LinearAlgebra's generic methods, which iterate over their
# arguments and fail with a confusing "no method matching iterate(…)"
LinearAlgebra.dot(a::AbstractSymbol, b::AbstractSymbol) =
    throw(ArgumentError("dot is defined for two vectors, two covectors, two k-vectors or two k-forms (of the same degree, on the same space), got $(nameof(typeof(a))) and $(nameof(typeof(b))); to apply a covector to a vector use ω(v) or pairing(ω, v)"))
LinearAlgebra.norm(x::AbstractSymbol, p::Real=2) =
    throw(ArgumentError("norm is defined for vectors, covectors, k-vectors and k-forms (and norm(x, g) with a metric g), got $(nameof(typeof(x))); for the norm of a raw component array, take the norm of that array"))

function LinearAlgebra.cross(v::Vec, w::Vec, g::Sym{0,2}; orientation=+1)
    dim(space(v)) == 3 || throw(ArgumentError("cross product is only defined in 3D"))
    return hodge(v ∧ w, g; orientation=orientation)
end
function LinearAlgebra.cross(v::Vec, w::Vec)
    M = _ambient(v)
    return M === nothing ? LinearAlgebra.cross(v, w, euclidean_metric(space(v))) : LinearAlgebra.cross(M, v, w)
end

# ───────────────────────── geometry context ─────────────────────────
#
# A Geometry bundles a space V, a metric g on it (its inverse is computed once) and an orientation,
# so that operations that need them do not ask again.
#
#   explicit   M = Geometry(V, G)       lower(M, v)   dot(M, v, w)   hodge(M, α)   Vec(M, x)   Endo(M, A)
#   ambient    set_geometry!(M)         lower(v)      dot(v, w)      hodge(α)      Vec(x)      Endo(A)
#
# Geometry(V)                 Euclidean metric            Geometry(V, p, q)     signature (p, q)
# Geometry(V, G)              G a matrix or a Sym{0,2}    Geometry(g)           space taken from g
# keyword  orientation = ±1   sign of the volume form relative to the basis (default +1)
#
# The ambient geometry is one global setting (set_geometry!, clear_geometry!, geometry()), or scoped:
#     with_geometry(M) do … end        (restores the previous setting afterwards)
# It applies to everything on its own space. An ambient call on an object of another space is an
# error rather than a silent fallback: give the metric explicitly, or change the geometry. A call that
# needs a geometry when none is set is also an error. Changing basis is explicit: set_geometry!(change_basis(M, A))
# (the metric transforms like any tensor; the orientation flips with sign(det A)).
#
# Without an active geometry nothing changes. With one, the context-free dot(v, w), norm(v), cross(v, w),
# tr(T) of a (0,2)/(2,0) tensor, and the default metric of O(e) / SO(e) use its metric.
# The global setting is not task-local; use with_geometry in code that must not leak it.

struct Geometry{S<:AbstractVectorSpace,G<:Sym{0,2},H<:Sym{2,0}}
    space::S
    g::G
    ginv::H
    orientation::Int
end

function Geometry(V::AbstractVectorSpace, g::Sym{0,2}; orientation::Integer=1)
    space(g) == V || throw(ArgumentError("the metric acts on $(space(g)), not on $V"))
    orientation in (1, -1) || throw(ArgumentError("orientation is +1 or -1, got $orientation"))
    ginv = inverse(g)
    return Geometry{typeof(V),typeof(g),typeof(ginv)}(V, g, ginv, Int(orientation))
end
Geometry(g::Sym{0,2}; kw...) = Geometry(space(g), g; kw...)
Geometry(V::AbstractVectorSpace, G::AbstractMatrix; kw...) = Geometry(V, Sym(Tensor(V, (DOWN, DOWN), G)); kw...)
Geometry(V::AbstractVectorSpace; kw...) = Geometry(V, euclidean_metric(V); kw...)
Geometry(V::AbstractVectorSpace, p::Integer, q::Integer; kw...) = Geometry(V, signature_metric(V, p, q); kw...)

space(M::Geometry) = M.space
metric(M::Geometry) = M.g
inverse_metric(M::Geometry) = M.ginv

Base.show(io::IO, M::Geometry) = print(io, "Geometry(", dim(M.space), ")")
function Base.show(io::IO, ::MIME"text/plain", M::Geometry)
    print(io, "Geometry on ", M.space, ", orientation ", M.orientation > 0 ? "+" : "-", "1; metric g:\n")
    show(io, MIME"text/plain"(), M.g)
end
Base.broadcastable(M::Geometry) = Ref(M)

# --- the ambient geometry ---
const _GEOMETRY = Ref{Union{Nothing,Geometry}}(nothing)

set_geometry!(M::Geometry) = (_GEOMETRY[] = M; M)
set_geometry!(args...; kw...) = set_geometry!(Geometry(args...; kw...))
clear_geometry!() = (_GEOMETRY[] = nothing; nothing)

function geometry()
    M = _GEOMETRY[]
    M === nothing && throw(ArgumentError("no geometry is active: call set_geometry!(V) / set_geometry!(V, G), or pass a Geometry or a metric explicitly"))
    return M
end

function with_geometry(f::Function, M::Geometry)
    old = _GEOMETRY[]
    _GEOMETRY[] = M
    try
        return f()
    finally
        _GEOMETRY[] = old
    end
end
with_geometry(f::Function, args...; kw...) = with_geometry(f, Geometry(args...; kw...))

metric() = geometry().g
inverse_metric() = geometry().ginv

_check_space(M::Geometry, V) = M.space == V ||
    throw(ArgumentError("the active geometry is on $(M.space), but the argument lives on $V; pass a metric explicitly or change the geometry"))

# the active geometry checked against the space of x, or nothing when none is active
function _ambient(x)
    M = _GEOMETRY[]
    M === nothing && return nothing
    _check_space(M, space(x))
    return M
end

# the active geometry, required; checked against x when x has a space (numbers and rank-0 objects have none)
function _geometry_for(x)
    M = geometry()
    x isa AbstractTensor && nslots(x) > 0 && _check_space(M, space(x))
    return M
end

# the metric an endomorphism group uses by default on the space V
_default_metric(V) = (M = _GEOMETRY[]) === nothing ? euclidean_metric(V) : (_check_space(M, V); M.g)

# --- raising and lowering ---
lower(M::Geometry, w::AbstractTensor, i::Int) = lower(w, i, M.g)
raise(M::Geometry, w::AbstractTensor, j::Int) = raise(w, j, M.ginv)
lower(M::Geometry, v::Vec) = lower(v, 1, M.g)
raise(M::Geometry, ω::CoVec) = raise(ω, 1, M.ginv)
lower_all(M::Geometry, x) = lower_all(x, M.g)
raise_all(M::Geometry, x) = raise_all(x, M.ginv)

lower(w::AbstractTensor, i::Int) = lower(_geometry_for(w), w, i)
raise(w::AbstractTensor, j::Int) = raise(_geometry_for(w), w, j)
lower(v::Vec) = lower(_geometry_for(v), v)
raise(ω::CoVec) = raise(_geometry_for(ω), ω)
lower_all(x) = lower_all(_geometry_for(x), x)
raise_all(x) = raise_all(_geometry_for(x), x)

♭(M::Geometry) = ♭(M.g)
♯(M::Geometry) = ♯(M.ginv)
♭() = ♭(geometry())
♯() = ♯(geometry())

# --- inner products, norms, cross product, trace ---
LinearAlgebra.dot(M::Geometry, v::Vec, w::Vec) = LinearAlgebra.dot(v, w, M.g)
LinearAlgebra.dot(M::Geometry, ω::CoVec, η::CoVec) = LinearAlgebra.dot(ω, η, M.ginv)
LinearAlgebra.dot(M::Geometry, a::KVector{K}, b::KVector{K}) where {K} = LinearAlgebra.dot(a, b, M.g)
LinearAlgebra.dot(M::Geometry, α::KForm{K}, β::KForm{K}) where {K} = LinearAlgebra.dot(α, β, M.ginv)

LinearAlgebra.norm(M::Geometry, x::Union{Vec,CoVec,KVector,KForm}) = sqrt(LinearAlgebra.dot(M, x, x))

LinearAlgebra.cross(M::Geometry, v::Vec, w::Vec; orientation=M.orientation) =
    LinearAlgebra.cross(v, w, M.g; orientation=orientation)

function LinearAlgebra.tr(M::Geometry, T::AbstractTensor)
    variance(T) == (DOWN, DOWN) ? LinearAlgebra.tr(T, M.ginv) : LinearAlgebra.tr(T, M.g)
end

# --- Hodge star and volume form ---
volume_form(M::Geometry; orientation=M.orientation) = volume_form(M.g; orientation=orientation)
volume_form(; kw...) = volume_form(geometry(); kw...)
hodge(M::Geometry, x; orientation=M.orientation) = hodge(x, M.g; orientation=orientation)
hodge_inv(M::Geometry, x; orientation=M.orientation) = hodge_inv(x, M.g; orientation=orientation)
hodge(x; kw...) = hodge(_geometry_for(x), x; kw...)
hodge_inv(x; kw...) = hodge_inv(_geometry_for(x), x; kw...)

interior_adjoint(M::Geometry, v::Vec, α::KForm) = interior_adjoint(v, α, M.g)
interior_adjoint(M::Geometry, ω::CoVec, a::KVector) = interior_adjoint(ω, a, M.g)
interior_adjoint(v::Vec, α::KForm) = interior_adjoint(_geometry_for(v), v, α)
interior_adjoint(ω::CoVec, a::KVector) = interior_adjoint(_geometry_for(ω), ω, a)

# --- building objects on the geometry's space ---
Vec(M::Geometry, x::AbstractVector) = Vec(M.space, x)
CoVec(M::Geometry, x::AbstractVector) = CoVec(M.space, x)
Vec(x::AbstractVector) = Vec(geometry(), x)
CoVec(x::AbstractVector) = CoVec(geometry(), x)
Vec(x::Number, rest::Number...) = Vec([x, rest...])               # Vec(1, 2, 3)
CoVec(x::Number, rest::Number...) = CoVec([x, rest...])

Tensor(M::Geometry, variance, data::AbstractArray) = Tensor(variance, M.space, data)
Tensor(M::Geometry, v::Variance, n::Integer, data::AbstractArray) = Tensor(v => n, M.space, data)
Tensor(variance, data::AbstractArray) = Tensor(variance, geometry().space, data)
Tensor(v::Variance, n::Integer, data::AbstractArray) = Tensor(v => n, geometry().space, data)

Sym{P,Q}(M::Geometry, data::AbstractArray) where {P,Q} = Sym{P,Q}(M.space, data)
Alt{P,Q}(M::Geometry, data::AbstractArray) where {P,Q} = Alt{P,Q}(M.space, data)
Sym{P,Q}(data::AbstractArray) where {P,Q} = Sym{P,Q}(geometry(), data)
Alt{P,Q}(data::AbstractArray) where {P,Q} = Alt{P,Q}(geometry(), data)
KVector(M::Geometry, data::AbstractArray) = KVector{_krank(data)}(M.space, data)
KForm(M::Geometry, data::AbstractArray) = KForm{_krank(data)}(M.space, data)
KVector(data::AbstractArray) = KVector(geometry(), data)
KForm(data::AbstractArray) = KForm(geometry(), data)

Endo(M::Geometry, A::AbstractMatrix) = Endo(M.space, A)
Endo(A::AbstractMatrix) = Endo(geometry(), A)
Herm(M::Geometry, H::AbstractMatrix; kw...) = Herm(M.space, H; kw...)
Herm(H::AbstractMatrix; kw...) = Herm(geometry(), H; kw...)

# groups: O and SO preserve the geometry's metric; Sp, U and SU their standard forms on its space
GL(M::Geometry, A::AbstractMatrix; kw...) = GL(M.space, A; kw...)
SL(M::Geometry, A::AbstractMatrix; kw...) = SL(M.space, A; kw...)
O(M::Geometry, A::AbstractMatrix; kw...) = O(M.space, A, M.g; kw...)
SO(M::Geometry, A::AbstractMatrix; kw...) = SO(M.space, A, M.g; kw...)
Sp(M::Geometry, A::AbstractMatrix; kw...) = Sp(M.space, A; kw...)
U(M::Geometry, A::AbstractMatrix; kw...) = U(M.space, A; kw...)
SU(M::Geometry, A::AbstractMatrix; kw...) = SU(M.space, A; kw...)
GL(A::AbstractMatrix; kw...) = GL(geometry(), A; kw...)
SL(A::AbstractMatrix; kw...) = SL(geometry(), A; kw...)
O(A::AbstractMatrix; kw...) = O(geometry(), A; kw...)
SO(A::AbstractMatrix; kw...) = SO(geometry(), A; kw...)
Sp(A::AbstractMatrix; kw...) = Sp(geometry(), A; kw...)
U(A::AbstractMatrix; kw...) = U(geometry(), A; kw...)
SU(A::AbstractMatrix; kw...) = SU(geometry(), A; kw...)

# --- change of basis: the metric transforms, and the orientation flips with sign(det A) ---
_orientation_sign(A) = (d = LinearAlgebra.det(A); isreal(d) && real(d) < 0 ? -1 : 1)

function change_basis(M::Geometry, V::AbstractVectorSpace, A::AbstractMatrix)
    V == M.space || return M
    return Geometry(M.space, change_basis(M.g, V, A); orientation=M.orientation * _orientation_sign(A))
end
change_basis(M::Geometry, A::AbstractMatrix) = change_basis(M, M.space, A)

# ───────────────────────── unit vectors ─────────────────────────
#
#   unit_vector(v)       v a vector, or a covector (raised with the metric first)
#   unit_vector(V, x)    raw components on the space V
#   unit_vector(x)       raw components on the active geometry's space
#
# Always returns a Vec. The metric is the keyword g (a Sym{0,2} or its matrix), else the active
# geometry's, else Euclidean; a Geometry may also be given first. In an indefinite metric the result
# has v·v = ±1, and null vectors (v·v = 0) cannot be normalised.

function unit_vector(T::AbstractTensor; g=nothing)
    isvec(T) || iscovec(T) ||
        throw(ArgumentError("only a vector or covector can be made into a unit vector, got slots $(variance(T))"))
    V = space(T)
    h = _rotation_metric(V, g)
    x = _data(iscovec(T) ? raise(_tensor(T), 1, inverse(h)) : T)
    q = LinearAlgebra.dot(x, _data(h) * x)        # dot conjugates its first argument
    iszero(q) && throw(ArgumentError("a zero or null vector cannot be normalised"))
    return Vec(V, x / sqrt(abs(q)))
end

unit_vector(V::AbstractVectorSpace, x::AbstractVector; g=nothing) = unit_vector(Vec(V, x); g=g)
unit_vector(x::AbstractVector; g=nothing) = unit_vector(Vec(x); g=g)
unit_vector(M::Geometry, v::AbstractTensor) = unit_vector(v; g=M.g)
unit_vector(M::Geometry, x::AbstractVector) = unit_vector(Vec(M, x); g=M.g)

# ───────────────────────── rotations: SO(n) from an angle and a direction ─────────────────────────
#
# A rotation turns a 2-plane (an axis only determines that plane in 3D), so the direction is an
# oriented plane, or a shorthand for one. All forms return an SO element; θ is in radians.
#
#   rotation(θ, u, v)    u, v::Vec       plane spanned by u and v, turning u toward v     (n ≥ 2)
#   rotation(θ, B)       B::KVector{2}   plane and sense of a simple bivector, e.g. u ∧ v (n ≥ 2)
#   rotation(θ, a)       a::Vec          about the axis a, right-hand rule                (n = 3)
#   rotation(θ, V)       V a space       e₁ toward e₂                                     (n = 2)
#
# The metric is the keyword g (a Sym{0,2} or its matrix), else the active geometry's, else Euclidean;
# a Geometry may also be given first. The lengths of u, v, a, B do not matter, and u, v need not be
# orthogonal. The plane must be metric-definite: in a mixed-signature plane the motion is a boost.

_rotation_metric(V, ::Nothing) = _default_metric(V)
function _rotation_metric(V, g)
    h = _as_metric(V, g)
    space(h) == V || throw(ArgumentError("the metric acts on $(space(h)), not on $V"))
    return h
end

_rotation_orientation(V) = (M = _GEOMETRY[]) !== nothing && M.space == V ? M.orientation : 1

function rotation(θ::Real, u::Vec, v::Vec; g=nothing)
    _same_space(u, v)
    V = space(u)
    h = _rotation_metric(V, g)
    T = float(promote_type(Float64, typeof(θ), eltype(_data(u)), eltype(_data(v)), eltype(_data(h))))
    x, y, G = Vector{T}(_data(u)), Vector{T}(_data(v)), Matrix{T}(_data(h))
    ip(p, q) = LinearAlgebra.dot(p, G * q)

    uu, uv, vv = ip(x, x), ip(x, y), ip(y, y)
    uu * vv - uv^2 > 100eps(T) * (abs(uu * vv) + uv^2) ||
        throw(ArgumentError("no rotation plane: u and v are parallel (or zero), or the metric is not definite on their span"))

    s = sign(uu)                                  # +1, or -1 for a negative-definite plane
    a = x / sqrt(s * uu)                          # Gram–Schmidt, orthogonalised twice for accuracy
    b = y - s * ip(a, y) * a
    b -= s * ip(a, b) * a
    b /= sqrt(s * ip(b, b))

    α, β = s * (G * a), s * (G * b)               # dual covectors: α(a) = β(b) = 1
    sinθ, cosθ = sincos(T(θ))
    R = _identity(T, dim(V)) + sinθ * (b * transpose(α) - a * transpose(β)) +
        (cosθ - 1) * (a * transpose(α) + b * transpose(β))
    return SO(V, R, h)
end

function rotation(θ::Real, B::KVector{2}; g=nothing)
    A = Matrix(_data(B))
    c, I = findmax(A)                             # antisymmetric: c > 0 unless B = 0
    c > 0 || throw(ArgumentError("the zero bivector does not define a rotation plane"))
    i, j = Tuple(I)
    x, y = A[:, j], -A[:, i]                      # span the plane, with the sense of B
    isapprox(x * transpose(y) - y * transpose(x), c * A) ||
        throw(ArgumentError("the bivector is not simple (not of the form u ∧ v), so it does not define a single plane; compose one rotation per plane"))
    return rotation(θ, Vec(space(B), x), Vec(space(B), y); g=g)
end

function rotation(θ::Real, axis::Vec; g=nothing, orientation=_rotation_orientation(space(axis)))
    V = space(axis)
    dim(V) == 3 || throw(ArgumentError("an axis fixes a rotation only in 3D; in $(dim(V))D give the plane: rotation(θ, u, v) or rotation(θ, u ∧ v)"))
    h = _rotation_metric(V, g)
    all(iszero, _data(axis)) && throw(ArgumentError("the zero vector is not a rotation axis"))
    n̂ = unit_vector(axis; g=h)                    # only the direction of the axis matters
    B = hodge(n̂, h; orientation=orientation)      # the plane orthogonal to the axis
    return rotation(θ, B; g=h)
end

function rotation(θ::Real, V::AbstractVectorSpace; g=nothing, orientation=_rotation_orientation(V))
    dim(V) == 2 || throw(ArgumentError("only in 2D is the angle alone enough; in $(dim(V))D also give a plane or (in 3D) an axis"))
    return rotation(orientation * θ, Vec(V, [1, 0]), Vec(V, [0, 1]); g=g)
end

rotation(M::Geometry, θ::Real, u::Vec, v::Vec) = rotation(θ, u, v; g=M.g)
rotation(M::Geometry, θ::Real, B::KVector{2}) = rotation(θ, B; g=M.g)
rotation(M::Geometry, θ::Real, axis::Vec) = rotation(θ, axis; g=M.g, orientation=M.orientation)
rotation(M::Geometry, θ::Real) = rotation(θ, M.space; g=M.g, orientation=M.orientation)

function kronecker_delta(V::AbstractVectorSpace, k::Int)
    k>0 || throw(ArgumentError("Kronecker delta is only defined for k>0"))
    n = dim(V)
    data = zeros(Float64, ntuple(_ -> n, 2k))
    for c in combinations(1:n, k), p in permutations(1:k), q in permutations(1:k)
        data[c[p]..., c[q]...] = perm_sign(p) * perm_sign(q)
    end
    return Tensor(V, (ntuple(_ -> UP, k)..., ntuple(_ -> DOWN, k)...), data)
end

kronecker_delta(V::AbstractVectorSpace) = kronecker_delta(V, 1)

# ε_{i₁…i_k}: 1 on increasing index sets, antisymmetric. Packed, so only C(n,k) numbers are stored
# (a single one for k = n).
function levi_civita(V::AbstractVectorSpace, k::Int; slots=ntuple(_ -> DOWN, k), elt::Type=Float64)
    k>0 || throw(ArgumentError("Levi-Civita symbol is only defined for k>0"))
    data = AltArray{elt,k}((_...) -> one(elt), dim(V))
    return BareSymbol(slots, data)
end

# ═════════════════════════ display and component access ═════════════════════════
#
# CONVENTION
#   A tensor is  T = Σ T^{…}_{…}  b₁⊗…⊗b_n,  where slot k carries the basis element of its variance:
#   upper (UP) slots   ↔ basis vectors   eᵢ  with SUBscripts   (e₁, e₂, …)
#   lower (DOWN) slots ↔ basis covectors eⁱ  with SUPERscripts (e¹, e², …)
#   Slots may come in any order; the variance of each slot decides how it is printed.
#
#   KVector / KForm algebraic form (determinant convention, as in ∧):
#       α = Σ_{i₁<…<i_k} α_{i₁…i_k}  e^{i₁}∧…∧e^{i_k}
#
# MODES (the `mode` keyword)
#   :array       column (rank 1), matrix (rank 2), stack of matrix slices (rank ≥ 3)   [alias :matrix]
#   :algebraic   linear combination of basis elements
#   :entries     list of nonzero components   [i, j, k] = value
#   Default when `mode` is omitted:  Tensor → :array,  KForm/KVector → :algebraic.
#
# USAGE
#   show_tensor(T; mode = :algebraic, basis = "e", max_terms = 40, max_slices = 12, atol = 0)
#   as_algebraic(T)   as_array(T)   as_entries(T)     # same keywords; return a displayable view
#   T[i, j]   T[1, :, :]   component(T, [i, j])

# ───────────────────────── component access ─────────────────────────
# T[i, j, …] with all integers → the component.
# Integers mixed with Colons → a lower-rank Tensor (fixing an upper index i is
# contracting that slot with the basis covector eⁱ, so the result is again a tensor).
# Anything else (ranges, …) → plain array, as with any Julia array.

function Base.getindex(T::Tensor, I...)
    length(I) == nslots(T) ||
        throw(ArgumentError("a tensor with $(nslots(T)) slots needs $(nslots(T)) indices, got $(length(I))"))
    r = T.data[I...]
    (r isa AbstractArray && all(i -> i isa Integer || i isa Colon, I)) || return r
    keep = [k for k in 1:nslots(T) if I[k] isa Colon]
    return _simplify(Tensor(_pick(T.variance, keep), _pick(T.spaces, keep), r))
end

# function form:  component(T, [i, j])   component(T, i, j)   component(T, (i, j))
component(T::AbstractTensor, idx::Union{AbstractVector,Tuple}) = T[idx...]
component(T::AbstractTensor, I...) = T[I...]

# ───────────────────────── index typography ─────────────────────────

const _SUB = Dict(zip("0123456789", "₀₁₂₃₄₅₆₇₈₉"))
const _SUP = Dict(zip("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹"))
subscript(n::Integer) = map(c -> _SUB[c], string(n))
superscript(n::Integer) = map(c -> _SUP[c], string(n))

vec_basis(i; name) = string(name, subscript(i))     # eᵢ
cov_basis(i; name) = string(name, superscript(i))   # eⁱ

# one basis element per slot, according to the slot's variance
basis_string(var, idx; name) =
    join((v == UP ? vec_basis(i; name) : cov_basis(i; name) for (v, i) in zip(var, idx)), "⊗")

# ───────────────────────── coefficients ─────────────────────────

function _negligible(c, atol)
    iszero(c) === true && return true
    atol > 0 || return false
    try
        r = abs(c) <= atol
        return r isa Bool && r
    catch
        return false
    end
end

_cstr(c) = sprint(print, c; context=:compact => true)

# → (sign, text); text is "" when the coefficient is ±1
function _split_coeff(c)
    isequal(c, 1) && return (+1, "")
    isequal(c, -1) && return (-1, "")
    s = _cstr(c)
    if occursin(r"\s[+\-]\s", s)          # a sum (complex number, symbolic): parenthesize
        return (+1, string("(", s, ")"))
    elseif startswith(s, "-")
        return (-1, s[2:end])
    else
        return (+1, s)
    end
end

_term_body(cs, b) = isempty(b) ? (isempty(cs) ? "1" : cs) : (isempty(cs) ? b : string(cs, " ", b))

# ───────────────────────── algebraic form ─────────────────────────

_data(T::Tensor) = T.data
_data(w::AbstractStructuredTensor) = _data(parent(w))

_default_mode(::AbstractTensor) = :array
_default_mode(::Alt) = :algebraic

_mode(m::Symbol) =
    m == :matrix ? :array :
    m in (:array, :algebraic, :entries) ? m :
    throw(ArgumentError("mode must be :array (alias :matrix), :algebraic or :entries"))

function _terms(T::Tensor; name, max_terms, atol)
    A = T.data
    var = T.variance
    terms = Tuple{Int,String}[]
    total = 0
    for I in sort!(vec(collect(CartesianIndices(A))); by=Tuple)    # lexicographic
        c = A[I]
        _negligible(c, atol) && continue
        total += 1
        total > max_terms && continue
        sgn, cs = _split_coeff(c)
        b = isempty(var) ? "" : basis_string(var, Tuple(I); name=name)
        push!(terms, (sgn, _term_body(cs, b)))
    end
    return terms, total - length(terms)
end

# a wrapper without its own display shows its underlying tensor
_terms(w::AbstractStructuredTensor; kw...) = _terms(parent(w); kw...)

# k-vector / k-form: only increasing index sets i₁<…<i_k, joined with ∧
function _terms(a::Alt{P,Q}; name, max_terms, atol) where {P,Q}
    k = P + Q
    A = _data(a)
    n = dim(space(a))
    terms = Tuple{Int,String}[]
    total = 0
    for idx in combinations(1:n, k)
        c = factorial(k) * A[idx...]
        _negligible(c, atol) && continue
        total += 1
        total > max_terms && continue
        sgn, cs = _split_coeff(c)
        b = join((P > 0 ? vec_basis(i; name=name) : cov_basis(i; name=name) for i in idx), "∧")
        push!(terms, (sgn, _term_body(cs, b)))
    end
    return terms, total - length(terms)
end

function _print_terms(io::IO, terms, nmore)
    isempty(terms) && return print(io, "  0")
    multi = length(terms) > 4                     # long sums: one term per line
    for (k, (s, body)) in enumerate(terms)
        if k == 1
            multi ? print(io, "  ", s < 0 ? "- " : "  ", body) :
            print(io, "  ", s < 0 ? "-" : "", body)
        else
            multi ? print(io, "\n  ", s < 0 ? "- " : "+ ", body) :
            print(io, " ", s < 0 ? "- " : "+ ", body)
        end
    end
    nmore > 0 && print(io, multi ? "\n  " : " ", "+ … (", nmore, " more terms)")
    return nothing
end

# ───────────────────────── array form ─────────────────────────

_matrix_str(io, M) = sprint(Base.print_matrix, M; context=io)

function _array_note(var)
    n = length(var)
    word(v) = v == UP ? "upper" : "lower"
    n == 2 && return string("rows: slot 1 (", word(var[1]), "), columns: slot 2 (", word(var[2]), ")")
    n >= 3 && return string("slots: ",
        join(("$s $(word(var[s]))" for s in 1:n), ", "),
        "; each block shows the last two slots")
    return ""
end

# rank 0: the number; rank 1: a column; rank 2: a matrix;
# rank ≥ 3: matrix slices [i₁, …, i_{n-2}, :, :]
function _array_str(io, A; max_slices)
    n = ndims(A)
    n == 0 && return string("  ", _cstr(A[]))
    n <= 2 && return _matrix_str(io, A)
    d = size(A, 1)
    lead = n - 2
    total = d^lead
    lines = String[]
    for r in Iterators.take(Iterators.product(ntuple(_ -> 1:d, lead)...), max_slices)
        idx = reverse(r)
        isempty(lines) || push!(lines, "")
        push!(lines, string("[", join(idx, ", "), ", :, :]"))
        push!(lines, _matrix_str(io, view(A, idx..., :, :)))
    end
    total > max_slices && push!(lines,
        string("\n… ", total - max_slices, " more slices (use T[i, j, …] or raise max_slices)"))
    return join(lines, "\n")
end

# ───────────────────────── entry list ─────────────────────────

function _entries_str(A; max_entries, atol)
    lines = String[]
    total = 0
    for I in sort!(vec(collect(CartesianIndices(A))); by=Tuple)
        c = A[I]
        _negligible(c, atol) && continue
        total += 1
        total <= max_entries &&
            push!(lines, string("  [", join(Tuple(I), ", "), "] = ", _cstr(c)))
    end
    total == 0 && return "  (all components zero)"
    total > max_entries && push!(lines, string("  … ", total - max_entries, " more nonzero components"))
    return join(lines, "\n")
end

# ───────────────────────── titles and entry point ─────────────────────────

_spacestr(sp) = isempty(sp) ? "" : allequal(sp) ? string(" on ", first(sp)) : string(" on ", join(sp, " × "))

function _title(T::Tensor)
    P, Q = valence(T)
    kind = (P, Q) == (1, 0) ? "Vector" : (P, Q) == (0, 1) ? "Covector" :
                                         (P, Q) == (0, 0) ? "Scalar tensor" : "Tensor"
    return string(kind, " of type (", P, ",", Q, ")", _spacestr(T.spaces))
end

_title(w::AbstractStructuredTensor) = _title(parent(w))
_title(::ZeroForm) = "0-form"
_title(::ZeroVector) = "0-vector"
_title(a::Alt{P,Q}) where {P,Q} = string(P + Q, P == 0 ? "-form" : "-vector", _spacestr(spaces(a)))

function show_tensor(io::IO, X::AbstractTensor;
    mode::Symbol=_default_mode(X), basis::AbstractString="e",
    max_terms::Int=40, max_entries::Int=40, max_slices::Int=12, atol=0)
    m = _mode(mode)
    A = _data(X)
    print(io, _title(X), ":\n")
    if m == :algebraic
        terms, nmore = _terms(X; name=basis, max_terms=max_terms, atol=atol)
        _print_terms(io, terms, nmore)
    elseif m == :entries
        print(io, _entries_str(A; max_entries=max_entries, atol=atol))
    else
        note = _array_note(variance(X))
        isempty(note) || print(io, "  (", note, ")\n")
        print(io, _array_str(io, A; max_slices=max_slices))
    end
    return nothing
end

show_tensor(X::AbstractTensor; kw...) = (show_tensor(stdout, X; kw...); println())

# REPL display uses the per-type default mode; use the views below to override
Base.show(io::IO, ::MIME"text/plain", T::AbstractTensor) = show_tensor(io, T)

# compact one-line forms (inside containers, println, etc.)
Base.show(io::IO, T::Tensor) =
    print(io, "Tensor(", join(T.variance, ","), "; ", isempty(size(T.data)) ? "scalar" : join(size(T.data), "×"), ")")
Base.show(io::IO, a::Alt{P,Q}) where {P,Q} =
    print(io, P == 0 ? "KForm{$Q}" : "KVector{$P}", "(", join(size(_data(a)), "×"), ")")
Base.show(io::IO, s::Sym{P,Q}) where {P,Q} = print(io, "Sym{$P,$Q}(", join(size(_data(s)), "×"), ")")
Base.show(io::IO, v::Rank1{P,Q}) where {P,Q} = print(io, P == 1 ? "Vec" : "CoVec", "(", size(_data(v), 1), ")")
Base.show(io::IO, z::ZeroForm) = print(io, "ZeroForm(", scalarize(z), ")")
Base.show(io::IO, z::ZeroVector) = print(io, "ZeroVector(", scalarize(z), ")")

# one-off views, e.g.  as_algebraic(T)   as_array(ω∧η)   as_entries(R; atol = 1e-12)
struct TensorView{X}
    obj::X
    mode::Symbol
    opts::NamedTuple
end
as_algebraic(x; kw...) = TensorView(x, :algebraic, (; kw...))
as_array(x; kw...) = TensorView(x, :array, (; kw...))
as_entries(x; kw...) = TensorView(x, :entries, (; kw...))

Base.show(io::IO, ::MIME"text/plain", v::TensorView) =
    show_tensor(io, v.obj; mode=v.mode, v.opts...)
Base.show(io::IO, v::TensorView) = show(io, MIME"text/plain"(), v)

# in a broadcast (f.(x, g), 2 .* v, …) these objects are single items, not containers; without this,
# Base would try to collect them and fail with "no method matching iterate(…)"
Base.broadcastable(x::AbstractSymbol) = Ref(x)
Base.broadcastable(V::AbstractVectorSpace) = Ref(V)
Base.broadcastable(v::Variance) = Ref(v)
Base.broadcastable(v::TensorView) = Ref(v)
