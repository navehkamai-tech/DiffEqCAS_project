#------------------------------------------------
# sat specific utils
#------------------------------------------------

_answer(i::Evidence, w::Symbol) = w === :neg ? i.neg : w === :zero ? i.zero : i.pos
_decided(i::Evidence, want) = all(w -> _answer(i, w) !== Undetermined, want)

_to_answer(s::Symbol)::Answer = s === :sat ? Yes : s === :unsat ? No : Undetermined

function _with(i::Evidence; outer=i.outer, strict_lo=i.strict_lo, strict_hi=i.strict_hi,
    neg=i.neg, zero=i.zero, pos=i.pos, ident_zero=i.ident_zero)
    return Evidence(outer, strict_lo, strict_hi, neg, zero, pos, ident_zero)
end

_set_answer(i::Evidence, w::Symbol, a::Answer) =
    w === :neg ? _with(i; neg=a) : w === :zero ? _with(i; zero=a) : _with(i; pos=a)

_join(x::Answer, y::Answer) = x === y ? x : x === Undetermined ? y : y === Undetermined ? x : No

function _rel_from_want(want::Symbol)
    want === :neg && return _LT
    want === :zero && return _EQ
    want === :pos && return _GT
    error("invalid want: $want")
end

"""
Make an Evidence self-consistent: answers follow from the interval and the interval
follows from the answers. Contradictions collapse to the empty Evidence.
"""
function _tighten(i::Evidence)::Evidence
    i.ident_zero && return _IDENT_ZERO
    o = i.outer
    isempty_interval(o) && return _EMPTY_EVIDENCE
    lo, hi = inf(o), sup(o)
    slo = i.strict_lo || lo == -Inf
    shi = i.strict_hi || hi == Inf
    neg, zer, pos = i.neg, i.zero, i.pos
    lo >= 0 && (neg = No)
    hi <= 0 && (pos = No)
    (lo > 0 || hi < 0 || (lo == 0 && slo) || (hi == 0 && shi)) && (zer = No)
    if neg === No && lo < 0
        lo = 0.0
        slo = false
    end
    if pos === No && hi > 0
        hi = 0.0
        shi = false
    end
    if zer === No
        lo == 0 && (slo = true)
        hi == 0 && (shi = true)
    end
    (lo > hi || (lo == hi && (slo || shi || isinf(lo)))) && return _EMPTY_EVIDENCE
    (neg === No && zer === No && pos === No) && return _EMPTY_EVIDENCE
    outer = (lo == inf(o) && hi == sup(o)) ? o : _bi(lo, hi)
    return Evidence(outer, slo, shi, neg, zer, pos, false)
end

"Combine two sound facts about the same expression in the same context."
function _merge(a::Evidence, b::Evidence)::Evidence
    (a.ident_zero || b.ident_zero) && return _IDENT_ZERO
    (isempty_interval(a.outer) || isempty_interval(b.outer)) && return _EMPTY_EVIDENCE
    la, lb, ha, hb = inf(a.outer), inf(b.outer), sup(a.outer), sup(b.outer)
    lo, slo = la > lb ? (la, a.strict_lo) : lb > la ? (lb, b.strict_lo) : (la, a.strict_lo || b.strict_lo)
    hi, shi = ha < hb ? (ha, a.strict_hi) : hb < ha ? (hb, b.strict_hi) : (ha, a.strict_hi || b.strict_hi)
    lo > hi && return _EMPTY_EVIDENCE
    return _tighten(Evidence(_bi(lo, hi), slo, shi,
        _join(a.neg, b.neg), _join(a.zero, b.zero), _join(a.pos, b.pos), false))
end

# Store a sound fact about `u` in the context `ckey`, merging with what is there.
function _store!(u, ckey::Tuple, evidence::Evidence)::Evidence
    k = _ekey(u, ckey)
    old = get(cache, k, nothing)
    new = old === nothing ? evidence : _merge(old, evidence)
    cache[k] = new
    return new
end

function _seed_evidence(rel::Symbol)::Evidence
    rel === _LT && return _tighten(Evidence(outer=_bi(-Inf, 0.0), strict_hi=true, neg=Yes))
    rel === _LE && return _tighten(Evidence(outer=_bi(-Inf, 0.0)))
    rel === _GT && return _tighten(Evidence(outer=_bi(0.0, Inf), strict_lo=true, pos=Yes))
    rel === _GE && return _tighten(Evidence(outer=_bi(0.0, Inf)))
    rel === _EQ && return _tighten(Evidence(outer=_bi(0.0, 0.0), zero=Yes))
    return Evidence(zero=No)
end

const _STATUS_RULES = Dict{Symbol,Tuple{Tuple,Tuple}}(
    _GT => ((:neg, :zero), (:pos,)),
    _GE => ((:neg,), (:pos, :zero)),
    _LT => ((:pos, :zero), (:neg,)),
    _LE => ((:pos,), (:neg, :zero)),
    _EQ => ((:neg, :pos), (:zero,)),
    _NE => ((:zero,), (:neg, :pos)),
)

#----------------------------------------------------------
# Components & Context
# ----------------------------------------------------------
"Split constraints into connected blocks for the engine."
function _components(constraints)::Vector{Comp}
    comps = Comp[
        Comp(g.constraints, g.variables, hash(Tuple(g.keys)))
        for g in _connected_groups(constraints)
    ]
    sort!(comps, by=c -> c.key)
    return comps
end

_as_comps(comps::Vector{Comp}) = comps
_as_comps(domain::SymDomain) = _components(domain.constraints)
_as_comps(cs::AbstractVector{<:Constraint}) = _components(cs)

"Precompute the blocks of a domain / constraint list when asking many queries."
constraint_components(src) = _as_comps(src)

function _ctx_for(comps::Vector{Comp}, vars, params=Constraint[])::Ctx
    keep = Comp[c for c in comps if any(_in(c.variables), vars)]
    return Ctx(keep, params, _ctx_key(keep))
end

# The part of `ctx` that bears on a sub-expression.
function _restrict_ctx(ctx::Ctx, expr)::Ctx
    isempty(ctx.comps) && return ctx
    vs = _vars_of(expr)
    isempty(vs) && return _EMPTY_CTX
    return _ctx_for(ctx.comps, vs)
end

_ctx_constraints(ctx::Ctx) = vcat(Constraint[c for comp in ctx.comps for c in comp.constraints], Constraint[c for c in ctx.params])

# ---------------------------------------------------------------------------
# Component facts: bounds from univariate affine constraints
# ---------------------------------------------------------------------------
mutable struct _Bnd
    lo::Float64
    hi::Float64
    slo::Bool
    shi::Bool
end
_Bnd() = _Bnd(-Inf, Inf, false, false)

struct _Sh
    form::Form
    a::Real
    c::Real
end

const _GENERAL_SH = _Sh(F_GENERAL, 0, 0)
const _ALGEBRAIC_SH = _Sh(F_ALGEBRAIC, 0, 0)

# `nothing` when both operands are constant or affine; otherwise the worse sentinel.
function _worse(x::_Sh, y::_Sh)
    f = max(x.form, y.form)
    return f === F_GENERAL ? _GENERAL_SH : f === F_ALGEBRAIC ? _ALGEBRAIC_SH : nothing
end

function _sh_add(x::_Sh, y::_Sh)::_Sh
    w = _worse(x, y)
    w === nothing || return w
    return _Sh(max(x.form, y.form), x.a + y.a, x.c + y.c)
end

function _sh_neg(x::_Sh)::_Sh
    x.form >= F_ALGEBRAIC && return x
    return _Sh(x.form, -x.a, -x.c)
end

# Only reached with both operands constant or affine. One of them must be
# constant (a == 0) for the result to stay affine, and then this is the formula.
function _sh_mul(x::_Sh, y::_Sh)::_Sh
    w = _worse(x, y)
    w === nothing || return w
    (x.form === F_CONST || y.form === F_CONST) || return _ALGEBRAIC_SH
    return _Sh(max(x.form, y.form), x.c * y.a + y.c * x.a, x.c * y.c)
end

function _sh_div(x::_Sh, y::_Sh)::_Sh
    w = _worse(x, y)
    w === nothing || return w
    (y.form === F_CONST && !iszero(y.c)) || return _ALGEBRAIC_SH
    k = _inv(y.c)
    return _Sh(x.form, x.a * k, x.c * k)
end

function _walk_shape!(vars::Vector{Any}, e)::_Sh
    if !SUT.iscall(e)                                   # number, @constant, or a bare symbol
        v = _const_value(e)
        v !== nothing && return _Sh(F_CONST, 0, v)
        _in(e, vars) || push!(vars, e)
        return _Sh(F_AFFINE, 1, 0)
    end
    if _atomic(e)                                      # x(t), D(x(t)), p(t), x(t)[1]
        _in(e, vars) || push!(vars, e)
        return _Sh(F_AFFINE, 1, 0)
    end

    op = SUT.operation(e)
    args = SUT.arguments(e)
    if op === (+)
        return reduce(_sh_add, (_walk_shape!(vars, a) for a in args))
    elseif op === (*)
        return reduce(_sh_mul, (_walk_shape!(vars, a) for a in args))
    elseif op === (-)
        length(args) == 1 && return _sh_neg(_walk_shape!(vars, args[1]))
        length(args) == 2 || return _GENERAL_SH
        return _sh_add(_walk_shape!(vars, args[1]), _sh_neg(_walk_shape!(vars, args[2])))
    elseif op === (/) && length(args) == 2
        return _sh_div(_walk_shape!(vars, args[1]), _walk_shape!(vars, args[2]))
    elseif op === (^) && length(args) == 2
        p = _const_value(args[2])
        p === nothing && return _GENERAL_SH            # variable exponent: exponential, not algebraic
        b = _walk_shape!(vars, args[1])
        (b.form === F_GENERAL || b.form === F_CONST) && return _GENERAL_SH
        p == 1 && return b
        p == 0 && return _Sh(F_CONST, 0, 1)
        # Integer powers >= 2, negative powers and fractional powers are all
        # "algebraic". Turning the latter two into polynomial constraints (new
        # variable y with y^q = x, cleared denominators, plus the domain
        # conditions x >= 0 / denominator != 0) is a preprocessing step of whatever
        # algorithm consumes the system, not a different kind of system.
        return _ALGEBRAIC_SH
    end
    return _GENERAL_SH      # transcendental or unknown: no need to look inside
end

"""
Relation-independent description of one residual. When `lin`, the residual is
exactly `a*var + c` (a univariate affine bound; `a != 0` because trivial relations are filtered upstream).
"""
struct _Shape
    form::Form
    nvars::Int            # only meaningful when form !== F_GENERAL (general nodes are not walked into)
    var::Any              # the unwrapped variable when nvars == 1, else nothing
    lin::Bool
    a::Float64
    c::Float64            # for F_CONST this is the constant's value
end

function _shape(c::Constraint)::_Shape
    u = Symbolics.unwrap(c.relation.residual)
    key = (:shape, u)                      # no _env(): shapes do not depend on tolerances
    hit = get(cache, key, nothing)
    hit === nothing || return hit::_Shape
    vars = Any[]
    sh = _walk_shape!(vars, u)
    nv = length(vars)
    a = sh.form <= F_AFFINE ? Float64(sh.a) : 0.0
    cc = sh.form <= F_AFFINE ? Float64(sh.c) : 0.0
    lin = nv == 1 && sh.form === F_AFFINE && isfinite(a) && isfinite(cc)   # a != 0: trivial relations never get here
    shape = _Shape(sh.form, nv, nv == 1 ? vars[1] : nothing, lin, a, cc)
    cache[key] = shape
    return shape
end

# ===========================================================================
# C. Classification
# ===========================================================================
function _classify(form::Form, nvars::Int)::SysClass
    form >= F_GENERAL && return C_GENERAL
    form <= F_AFFINE && return nvars >= 2 ? C_AFFINE : C_BOUNDS
    return nvars <= 1 ? C_UNIVARIATE : C_ALGEBRAIC
end

"""
Class of the system `constraints` over `variables`. Only cache lookups once the
shapes exist, so it is cheap enough to call per query (e.g. per probe).
`nvars` is taken from `variables`, which the caller already has.
"""
function _sysinfo(variables, constraints)::SysInfo
    form = F_CONST
    for c in constraints
        form = max(form, _shape(c).form)
    end
    nv = length(variables)
    return SysInfo(_classify(form, nv), form, nv)
end

# Intersect with `a*x + c ⋈ 0`; false if the interval became empty.
function _tighten_bound!(b::_Bnd, a::Float64, c::Float64, rel::Symbol)::Bool
    val = -c / a
    op = a > 0 ? rel : _flip_relation(rel)
    if op === _LT || op === _LE
        strict = op === _LT
        if val < b.hi
            b.hi = val
            b.shi = strict
        elseif val == b.hi
            b.shi |= strict
        end
    elseif op === _GT || op === _GE
        strict = op === _GT
        if val > b.lo
            b.lo = val
            b.slo = strict
        elseif val == b.lo
            b.slo |= strict
        end
    elseif op === _EQ
        _tighten_bound!(b, a, c, _LE)
        _tighten_bound!(b, a, c, _GE)
    end
    return b.lo < b.hi || (b.lo == b.hi && !b.slo && !b.shi)
end

function _bounded(box::IntervalBox)
    for i in 1:length(box)
        if isinf(sup(box[i])) || isinf(inf(box[i]))
            return false
        end
    end
    return true
end

function _bound_evidence(b::_Bnd, exact::Bool)::Evidence
    neg = exact && b.lo < 0 ? Yes : Undetermined
    pos = exact && b.hi > 0 ? Yes : Undetermined
    zer = exact && (b.lo < 0 || (b.lo == 0 && !b.slo)) &&
        (b.hi > 0 || (b.hi == 0 && !b.shi)) ? Yes : Undetermined
    return _tighten(Evidence(_bi(b.lo, b.hi), b.slo, b.shi, neg, zer, pos, false))
end

function _compute_facts(comp::Comp)::CompFacts
    ckey = (comp.key, ())
    info = _sysinfo(comp.variables, comp.constraints)
    exact = info.class === C_BOUNDS
    bnds = Dict{Symbolics.Num,_Bnd}(v => _Bnd() for v in comp.variables)
    feasible = true
    for c in comp.constraints
        rel = c.relation.relation
        sh = _shape(c)
        _store!(Symbolics.unwrap(c.relation.residual), ckey, _seed_evidence(rel))
        if sh.lin                                          # univariate affine bound (sound even in a bigger block)
            _tighten_bound!(bnds[_as_num(sh.var)], sh.a, sh.c, rel) || (feasible = false)
        end
    end
    for v in comp.variables
        ev = feasible ? _bound_evidence(bnds[v], exact) : _EMPTY_EVIDENCE
        _store!(Symbolics.unwrap(v), ckey, ev)
    end
    facts = CompFacts(feasible, info)
    cache[_fkey(comp)] = facts
    return facts
end

function _facts(comp::Comp)::CompFacts
    hit = get(cache, _fkey(comp), nothing)
    return hit === nothing ? _compute_facts(comp) : hit
end

# Current knowledge about a variable (HC4-refined entries live in the cache).
function _leaf_evidence(v::Symbolics.Num, comp::Comp)::Evidence
    facts = _facts(comp)
    facts.feasible || return _EMPTY_EVIDENCE
    key = _ekey(Symbolics.unwrap(v), _ctx_key(comp))
    hit = get(cache, key, nothing)
    hit === nothing || return hit
    _compute_facts(comp)                  # evicted, or new environment: republish bounds and seeds
    return get(cache, key, Evidence())    # unreachable in practice; top is a sound last resort
end

#------------------------------------------------------------
# Sign algebra: which signs can the value still take? 
#------------------------------------------------------------
struct _Signs
    neg::Bool
    zero::Bool
    pos::Bool
end

const _ANY_SIGN = _Signs(true, true, true)

_signs(i::Evidence) = _Signs(i.neg !== No, i.zero !== No, i.pos !== No)
_hasvals(s::_Signs) = s.neg || s.zero || s.pos
_s_neg(s::_Signs) = _Signs(s.pos, s.zero, s.neg)
_s_inv(s::_Signs) = _Signs(s.neg, false, s.pos)        # 1/0 is undefined
_s_mul(a::_Signs, b::_Signs) = _Signs(
    (a.neg && b.pos) || (a.pos && b.neg),
    (a.zero && _hasvals(b)) || (b.zero && _hasvals(a)),
    (a.pos && b.pos) || (a.neg && b.neg))
_s_add(a::_Signs, b::_Signs) = _Signs(
    (a.neg && _hasvals(b)) || (b.neg && _hasvals(a)),
    (a.zero && b.zero) || (a.pos && b.neg) || (a.neg && b.pos),
    (a.pos && _hasvals(b)) || (b.pos && _hasvals(a)))

function _s_powint(a::_Signs, n::Real)      # n must be an integer value
    iszero(n) && return _Signs(false, false, _hasvals(a))
    n < 0 && return _s_powint(_s_inv(a), -n)
    return iszero(mod(n, 2)) ? _Signs(false, a.zero, a.neg || a.pos) : a
end

function _s_pow(a::_Signs, p::Real)
    isinteger(p) && return _s_powint(a, p)
    return _Signs(false, p > 0 && a.zero, a.pos)
end

# non-constant exponent: both operands are evidence
function _s_pow(a::_Signs, b::_Signs)
    hasb = _hasvals(b)
    return _Signs(
        a.neg && hasb,                          # neg^(odd integer) can be negative
        a.zero && b.pos,                        # 0^positive = 0 (0^negative is undefined)
        hasb && (a.pos || a.neg || (a.zero && b.zero)))  # pos^anything, neg^even, 0^0 = 1
end

function _sign_rule(op, args, kids)::_Signs
    S = _signs.(kids)
    n = length(S)
    if op === (+)
        return reduce(_s_add, S)
    elseif op === (*)
        return reduce(_s_mul, S)
    elseif op === (/) && n == 2
        return _s_mul(S[1], _s_inv(S[2]))
    elseif op === (^)
        p = length(args) >= 2 ? _const_value(args[2]) : nothing
        if p !== nothing && n >= 1
            return _s_pow(S[1], p)
        elseif n == 2
            return _s_pow(S[1], S[2])
        end
        return _ANY_SIGN
    elseif n == 1
        s = S[1]
        (op === exp || op === exp2 || op === exp10 || op === cosh) &&
            return _Signs(false, false, _hasvals(s))
        (op === sinh || op === tanh || op === atan || op === asinh) && return s
        op === abs && return _Signs(false, s.zero, s.neg || s.pos)
        op === sqrt && return _Signs(false, s.zero, s.pos)
    end
    return _ANY_SIGN
end

const _UNARY_INTERVAL_OPS = (exp, exp2, exp10, log, log2, log10, sin, cos, tan,
    asin, acos, atan, sinh, cosh, tanh, asinh, acosh, atanh, abs, sqrt)

function _i_pow(x, p::Real)
    if isinteger(p) && abs(p) < 1_000_000
        return pown(x, Int(p))
    end
    return pow(x, _bi(p))
end

# -> (outer, strict_lo, strict_hi)
function _interval_rule(op, args, kids)
    X = _BI[k.outer for k in kids]
    n = length(kids)
    if op === (+)
        return reduce(+, X), any(k -> k.strict_lo, kids), any(k -> k.strict_hi, kids)
    elseif op === (*)
        return reduce(*, X), false, false
    elseif op === (-)
        n == 1 && return -X[1], kids[1].strict_hi, kids[1].strict_lo
        n == 2 && return X[1] - X[2], kids[1].strict_lo || kids[2].strict_hi,
        kids[1].strict_hi || kids[2].strict_lo
    elseif op === (/) && n == 2
        return X[1] / X[2], false, false
    elseif op === (^)
        p = length(args) >= 2 ? _const_value(args[2]) : nothing
        if p !== nothing && n >= 1
            return _i_pow(X[1], p), false, false
        elseif n == 2
            return pow(X[1], X[2]), false, false
        end
        return _entire_bi(), false, false
    elseif n == 1 && op in _UNARY_INTERVAL_OPS
        return op(X[1]), false, false
    end
    return _entire_bi(), false, false
end

const _ZERO_PRESERVING = (sin, tan, asin, atan, sinh, tanh, asinh, atanh, abs, sqrt)

# Is the node identically zero because of how its children are?
function _ident_rule(op, args, kids)::Bool
    z = Bool[k.ident_zero for k in kids]
    isempty(z) && return false
    if op === (*)
        return any(z)
    elseif op === (+) || op === (-)
        return all(z)
    elseif op === (/)
        return length(z) == 2 && z[1] && !z[2]
    elseif op === (^)
        p = length(args) == 2 ? _const_value(args[2]) : nothing
        return z[1] && p !== nothing && p > 0
    elseif length(z) == 1 && op in _ZERO_PRESERVING
        return z[1]
    end
    return false
end

# Evidence for a call node from its children's Evidence (stages 2–4).
function _combine(op, args, kids::Vector{Evidence})::Evidence
    any(k -> isempty_interval(k.outer), kids) && return _EMPTY_EVIDENCE
    _ident_rule(op, args, kids) && return _IDENT_ZERO
    outer, slo, shi = _interval_rule(op, args, kids)
    s = _sign_rule(op, args, kids)
    return _tighten(Evidence(outer, slo, shi,
        s.neg ? Undetermined : No, s.zero ? Undetermined : No, s.pos ? Undetermined : No, false))
end

function _derive(u, ctx::Ctx)::Evidence
    v = _as_num(u)
    for comp in ctx.comps
        _in(v, comp.variables) && return _leaf_evidence(v, comp)
    end
    SUT.iscall(u) || return Evidence()                       # unconstrained symbol / parameter
    op = SUT.operation(u)
    args = SUT.arguments(u)
    kids = Evidence[_infer_evidence(a, _restrict_ctx(ctx, a)) for a in args]
    return _combine(op, args, kids)
end

_lit_interval(v::Union{Integer,AbstractFloat}) = _bi(v)
function _lit_interval(v::Real)             # Rational / Irrational: widen by an ulp
    x = Float64(v)
    return _bi(prevfloat(x), nextfloat(x))
end

function _literal_evidence(v::Real)::Evidence
    isfinite(v) || return Evidence()
    v == 0 && return _IDENT_ZERO
    iv = _lit_interval(v)
    return v > 0 ? Evidence(outer=iv, neg=No, zero=No, pos=Yes) :
           Evidence(outer=iv, neg=Yes, zero=No, pos=No)
end

# Stages 1–4. Never pavings, so children never trigger expensive work.
function _infer_evidence(u, ctx::Ctx)::Evidence
    c = _const_value(u)
    c !== nothing && return _literal_evidence(c)
    hit = get(cache, _ekey(u, ctx.key), nothing)
    (hit !== nothing && _decided(hit, _ALL)) && return hit
    return _store!(u, ctx.key, _derive(u, ctx))
end

"""
    _hc4_refine!(comp) -> _Contracted
 
Contract one block once (via `_contract`), cache the result under `_hkey(comp)`,
and publish the refined variable bounds as evidence so every later query on the
block benefits. A proven-infeasible block is also recorded in its `CompFacts`.
The cached `_Contracted` is exactly what `_pave_contracted` needs.
"""
function _hc4_refine!(comp::Comp)::_Contracted
    facts = _facts(comp)
    facts.feasible || return _infeasible(length(comp.variables))

    key = _hkey(comp)
    res = get(cache, key, nothing)
    if res === nothing
        ivs = _BI[_leaf_evidence(v, comp).outer for v in comp.variables]
        res = if any(isempty_interval, ivs)
            _infeasible(length(ivs))
        elseif facts.info.class === C_BOUNDS
            # Every constraint is a univariate affine bound, already folded into
            # `ivs` with its strictness. HC4 cannot see strictness through a closed
            # box, so this shortcut is needed, not just an optimisation.
            _Contracted(:sat, ivs, UInt64(0), _NO_TAPES)
        else
            _contract(_make_box(ivs), comp.constraints, comp.variables)
        end
        cache[key] = res
    end

    res.status === :unsat && (cache[_fkey(comp)] = _with_feasible(facts, false))

    ckey = _ctx_key(comp)
    for (i, v) in enumerate(comp.variables)
        ev = res.status === :unsat ? _EMPTY_EVIDENCE : _tighten(Evidence(outer=res.box[i]))
        _store!(Symbolics.unwrap(v), ckey, ev)
    end
    return res
end

"""
    _joint_system(comps, params, extra_vars)
 
Refine every block (cached; publishes tightened bounds) and assemble the joint
system: variables, refined boxes (`ivs`, same order) and all constraints.
`extra_vars` that no block owns (e.g. a free variable of the probed expression) are
added with an unbounded interval. Returns `nothing` if some block is infeasible.
"""
function _joint_system(comps::Vector{Comp}, params::Vector{Constraint}, extra_vars)
    refined = _Contracted[_hc4_refine!(c) for c in comps]
    any(r -> r.status === :unsat, refined) && return nothing

    variables = Symbolics.Num[v for c in comps for v in c.variables]
    ivs = _BI[iv for r in refined for iv in r.box]
    for v in extra_vars
        any(c -> _in(v, c.variables), comps) && continue
        push!(variables, v)
        push!(ivs, _entire_bi())
    end
    constraints = Constraint[c for comp in comps for c in comp.constraints]
    append!(constraints, params)
    return (variables=variables, ivs=ivs, constraints=constraints)
end

# One probe: "can `u` have sign `w` in this context?"
function _probe(u, w::Symbol, sys, box)::Answer
    probe = Constraint(0, SymRelation(u, _rel_from_want(w)))
    cs = vcat(Constraint[probe], sys.constraints)       # probe first: it must never be dropped
    contracted = _contract(box, cs, sys.variables)
    system = _Sys(sys.variables, cs, _sysinfo(sys.variables, cs))
    if w === :zero && contracted.status === :unknown &&
        !contracted.prep.dropped && !isempty(contracted.prep.tapes)
        # The probe is first, so tape 1 and its residual are the equality being
        # queried. Do not build a certificate if anything was dropped.
        cert = _ZeroCertificate(probe.relation.residual, sys.variables,
            contracted.prep.tapes[1]; others=contracted.prep.tapes[2:end])
        return _to_answer(_decide(system, contracted; certify=cert))
    end
    return _to_answer(_decide(system, contracted))
end

function _expr_evidence(expr, ctx::Ctx, want::Tuple)::Evidence
    u = Symbolics.unwrap(expr)
    evidence = _infer_evidence(u, ctx)
    _decided(evidence, want) && return evidence

    # Refining the blocks publishes tighter variable bounds, so interval
    # inference on `u` may now decide without any probe.
    sys = _joint_system(ctx.comps, ctx.params, _vars_of(u))
    sys === nothing && return _store!(u, ctx.key, _EMPTY_EVIDENCE)
    evidence = _infer_evidence(u, ctx)
    _decided(evidence, want) && return evidence

    box = _make_box(sys.ivs)
    miss = Symbol[]
    for w in want
        _answer(evidence, w) !== Undetermined && continue
        ans = _probe(u, w, sys, box)
        if ans === Undetermined
            push!(miss, w)
        else
            evidence = _store!(u, ctx.key, _set_answer(evidence, w, ans))
        end
    end
    isempty(miss) && return evidence

    # further stages for `miss` ...
    return _store!(u, ctx.key, _tighten(evidence))
end

# ---------------------------------------------------------------------------
# 10. Public API
# ---------------------------------------------------------------------------
"""
    expr_evidence(expr, src; want=(:neg,:zero,:pos)) -> Evidence
 
`src` is a `SymDomain`, a vector of `Constraint`, or the result of
`constraint_components`. Only the answers listed in `want` are pursued; the
others are filled in if they came free. The context itself is assumed
satisfiable; `No` means context ∧ probe is unsatisfiable.
"""
expr_evidence(expr, src; want::Tuple=_ALL) =
    _expr_evidence(expr, _ctx_for(_as_comps(src), _vars_of(expr)), want)

can_be_negative(expr, src) = expr_evidence(expr, src; want=(:neg,)).neg
# needs updating
can_be_zero(expr, src) = expr_evidence(expr, src; want=(:zero,)).zero
can_be_positive(expr, src) = expr_evidence(expr, src; want=(:pos,)).pos

function is_positive(expr, src)::Bool
    i = expr_evidence(expr, src; want=(:neg, :zero))
    return i.neg === No && i.zero === No
end

function is_negative(expr, src)::Bool
    i = expr_evidence(expr, src; want=(:pos, :zero))
    return i.pos === No && i.zero === No
end

is_nonnegative(expr, src)::Bool = can_be_negative(expr, src) === No
is_nonpositive(expr, src)::Bool = can_be_positive(expr, src) === No

"Divisibility: `expr` provably never vanishes."
is_nonzero(expr, src)::Bool = can_be_zero(expr, src) === No

function _sat_comp(comp::Comp)::Answer
    key = (:sat, comp.key, _env())
    hit = get(cache, key, nothing)
    hit === nothing || return hit
    c = _hc4_refine!(comp)
    sys = _Sys(comp.variables, comp.constraints, _facts(comp).info)
    ans = _to_answer(_decide(sys, c))
    cache[key] = ans
    return ans
end

"""
    satisfiable(src) -> Answer
 
Is there a point satisfying all constraints? Blocks are independent, so the
result is the conjunction of per-block answers (each cached on its own).
"""
function satisfiable(src)::Answer
    result = Yes
    for comp in _as_comps(src)
        a = _sat_comp(comp)
        a === No && return No
        a === Undetermined && (result = Undetermined)
    end
    return result
end

satisfiable(domain::SymDomain, extra::AbstractVector{SymRelation}=SymRelation[]) =
    satisfiable(vcat(domain.constraints, Constraint[Constraint(0, r) for r in extra]))

_all_no(expr, ctx::Ctx, fields) =
    all(f -> _answer(_expr_evidence(expr, ctx, (f,)), f) === No, fields)

"""
    relation_status(rel::SymRelation, src) -> Symbol
 
- `:redundant`  `rel` holds everywhere on the domain
- `:infeasible` `rel` holds nowhere on the domain
- `:active`     both it and its negation are (possibly) satisfiable
"""
function relation_status(rel::SymRelation, src)::Symbol
    ctx = _ctx_for(_as_comps(src), _vars_of(rel.residual))
    redundant, infeasible = _STATUS_RULES[rel.relation]
    _all_no(rel.residual, ctx, redundant) && return :redundant
    _all_no(rel.residual, ctx, infeasible) && return :infeasible
    return :active
end

# ---------------------------------------------------------------------------
# 11. DESys / DETree conveniences
# ---------------------------------------------------------------------------

factor_evidence(factor, sys::DESys; want::Tuple=_ALL) = expr_evidence(factor, sys.domain; want=want)

"""
Can `factor` be divided out? A parameter that no constraint mentions is treated
as generically non-zero; anything else must be provably non-zero on the domain.
"""
function factor_divisible(factor, sys::DESys)::Bool
    ctx = _ctx_for(_components(sys.domain.constraints), _vars_of(factor))
    _contains_equal(sys.ps, factor) && isempty(ctx.comps) && return true
    return _answer(_expr_evidence(factor, ctx, (:zero,)), :zero) === No
end

function _can_divide_by(expr::Symbolics.Num, sys::DESys)
    _contains_equal(sys.dvs, expr) && return false
    _has_depvar_or_diff(expr, sys) && return false
    return factor_divisible(expr, sys)
end

#=
I doubt the usefulness of some of these helpers since predicate functions 
require a single argument, so would have to be defined inside the context of another function
these could still make it a bit simpler I suppose

note: has an error that I'm not fixing right now, since I haven't updated the function in a while and will need to get back to it.
the relevant testitem is "sat: DESys helpers"
=#
"""
Return syntactic numerator-factor candidates shared by every addend.
This function deliberately does not decide whether a factor is cancellable. It
only computes a conservative candidate list; `factor_divisible` remains the
authority for domain-aware cancellation.
"""
function common_divisors(expr, sys::DESys)
    expr === nothing && throw(ArgumentError("input expression cannot be empty"))
    normalized = unwrap(simplify(expand(expand_derivatives(wrap(expr)))))
    addends = _additive_terms(normalized)
    isempty(addends) && return Any[]

    shared = _multiplicative_factors(first(addends))
    for addend in Iterators.drop(addends, 1)
        available = _multiplicative_factors(addend)
        retained = Any[]
        for candidate in shared
            index = findfirst(factor -> isequal(factor, candidate), available)
            index === nothing || (push!(retained, candidate); deleteat!(available, index))
        end
        shared = retained
        isempty(shared) && break
    end

    # Numeric constants do not improve an equation and can introduce
    # avoidable type conversions during division.
    [
        wrap(factor) for factor in _ordered_unique(shared)
                         if !(SUT.unwrap_const(Symbolics.unwrap(factor)) isa Number)
    ]
end

