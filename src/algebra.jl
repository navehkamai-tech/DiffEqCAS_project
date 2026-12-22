# this file should deal with expression normalization, satisfiability agnostic simplification, and factorization

const normalization_rules = [
    # 1. Radical Normalization Rules
    @rule(sqrt(~x) => (~x)^(1//2)),
    @rule(cbrt(~x) => (~x)^(1//3)),
    @rule(fourthroot(~x) => (~x)^(1//4)),
    @rule(sin(~x+2*Constants.π
    ) => sin(~x)),
    @rule(sin(~x+Constants.π
        * ~n::is_even) => sin(~x)),
    @rule(cos(~x+2*Constants.π
    ) => cos(~x)),
    @rule(cos(~x+2 * Constants.π
        * ~n::is_even) => cos(~x)),
    # Hyperbolic Trig Normalization
    # 3. Exact Rational Normalization
    @rule(~n::is_float => rationalize(~n)),
    @rule(inv(~n::is_rational) => simplify(1//(~n)))
]

const NORMALIZER = SUT.Postwalk(SUT.PassThrough(SUT.Chain(normalization_rules)))

function normalize_expr(expr::Symbolics.Num)
    return wrap(NORMALIZER(unwrap(expr)))
end

function normalize_expr(expr::SUType)
    return NORMALIZER(expr)
end

test = 0

function SymRelation(residual, relation; limits=ExpansionLimits())
    rel = _relation_symbol(relation)
    res = _as_num(normalize_expr(simplify(residual)))
    res = _as_num(_expand_residual(res, limits))
    res = normalize_expr(simplify(res))
    type = _classify_residual(res, rel)
    type in (:d, :i, :p) && ((res, rel) = _canonicalize(res, rel))
    key = hash(Symbolics.unwrap(res), hash(rel))
    return SymRelation(res, rel, type, key)
end

# `x > 1`  ->  SymRelation(x - 1, _GT)
function SymRelation(expr::Symbolics.Num)
    unwrapped = Symbolics.unwrap(expr)
    SUT.iscall(unwrapped) ||
        throw(ArgumentError("must be an expression"))
    op = _relation_symbol(SUT.operation(unwrapped); error_message="a SymRelation must be a relation such as `x > 0`, got")
    lhs, rhs = SUT.arguments(unwrapped)
    return SymRelation(wrap(lhs) - wrap(rhs), op)
end

#--------------------------------------------------------------------------
# Abstraction (expression -> skeleton with dummies)
#--------------------------------------------------------------------------

mutable struct Region
    dummy::Any
    expr::Any       # unwrapped; may contain dummies of regions created earlier
    count::Int      # number of direct uses
    state::Symbol   # :stable (skipped), :converged, :capped
end

mutable struct Abstraction
    regions::Vector{Region}          # creation order == dependency order
    index::Dict{Any,Int}             # abstracted expr -> position in regions
    by_dummy::Dict{Any,Int}          # dummy -> position in regions
end

Abstraction() = Abstraction(Region[], Dict{Any,Int}(), Dict{Any,Int}())

# Look up or create the region for `new_expr`; returns its dummy.
function _intern!(ab::Abstraction, new_expr)
    i = get!(ab.index, new_expr) do
        n = length(ab.regions) + 1
        d = SUT.Sym{SUT.SymReal}(Symbol("_D_", n); type=Real, shape=SUT.ShapeVecT())
        push!(ab.regions, Region(d, new_expr, 0, :converged))
        ab.by_dummy[d] = n
        n
    end
    ab.regions[i].count += 1
    return ab.regions[i].dummy
end

function _abstract(expr, ab::Abstraction, parent_alg::Bool)
    SUT.iscall(expr) || return expr
    _is_transparent_diff(expr) && return expr
    op = SUT.operation(expr)
    is_alg = op in ALGEBRAIC_OPS
    new_args = [_abstract(a, ab, is_alg) for a in SUT.arguments(expr)]
    new_expr = maketerm(typeof(expr), op, new_args, SUT.metadata(expr))
    # A non-algebraic node under an algebraic parent becomes a region.
    return (!is_alg && parent_alg) ? _intern!(ab, new_expr) : new_expr
end

# A root is abstracted, then interned itself, so it becomes the last region
# for that residual. Bare leaves (a lone symbol or number) need no region.
function _abstract_root!(expr, ab::Abstraction)
    skeleton = _abstract(expr, ab, false)
    return SUT.iscall(skeleton) ? _intern!(ab, skeleton) : skeleton
end

# Resolve in creation order; each region only needs already-resolved dummies.
function _restore_all(ab::Abstraction)
    sub = Dict{Any,Any}()
    for r in ab.regions
        sub[r.dummy] = Symbolics.substitute(r.expr, sub)
    end
    return sub
end

# Dummies directly referenced by an expression (for dependency tracking).
function _dummies_in(expr, ab::Abstraction, acc=Set{Int}())
    if SUT.iscall(expr)
        foreach(a -> _dummies_in(a, ab, acc), SUT.arguments(expr))
    elseif haskey(ab.by_dummy, expr)
        push!(acc, ab.by_dummy[expr])
    end
    return acc
end

#--------------------------------------------------------------------------
# Cost / size helpers
#--------------------------------------------------------------------------

# Region bodies contain dummies as leaves, so this is automatically a DAG
# measure when summed over regions. Delegates to your existing counter.
_size(expr) = robust_node_count(expr)

# Estimated term count after full expansion, with early exit.
# Returns Inf as soon as the estimate exceeds `cap`, so it never overflows
# and never does the expensive arithmetic for hopeless cases.
function _expansion_cost(expr, cap::Real)
    SUT.iscall(expr) || return 1.0
    op = SUT.operation(expr)
    args = SUT.arguments(expr)
    _is_transparent_diff(expr) && return 1.0
    isempty(args) && return 1.0

    c = if op === +
        sum(a -> _expansion_cost(a, cap), args)
    elseif op === *
        prod(a -> _expansion_cost(a, cap), args)
    elseif op === ^
        base_cost = _expansion_cost(args[1], cap)
        n = SUT.unwrap_const(Symbolics.unwrap(args[2]))
        if n isa Real && isinteger(n) && n > 1 && base_cost > 1
            # C(base_cost + n - 1, n) as a running product with early exit
            r = 1.0
            for k in 1:Int(n)
                r *= (base_cost - 1 + k) / k
                r > cap && return Inf
            end
            r
        else
            base_cost
        end
    else
        max(1.0, sum(a -> _expansion_cost(a, cap), args))
    end
    return c > cap ? Inf : c
end

#--------------------------------------------------------------------------
# Expansion budget (mutable state for one bounded-expansion run)
#--------------------------------------------------------------------------

"""
    ExpansionBudget(limits=ExpansionLimits())
 
Mutable companion to the immutable `ExpansionLimits`. One budget is
shared by everything expanded in a run, so growth in one region is charged
against all the others. 
 
- `headroom`: remaining DAG-node allowance. Re-derived at the start of every
  `bounded_expand` call from `limits.max_nodes`, so it never drifts.
- `stable`: dummy-free expressions already known to be at a fixpoint.
"""
mutable struct ExpansionBudget
    limits::ExpansionLimits
    headroom::Int
    stable::Set{Any}
end

ExpansionBudget(limits::ExpansionLimits=ExpansionLimits()) =
    ExpansionBudget(limits, limits.max_nodes, Set{Any}())

#--------------------------------------------------------------------------
# Per-region improvement
#--------------------------------------------------------------------------

# Simplify (and conditionally expand) one expression under the shared ledger.
function _improve(expr, budget::ExpansionBudget)
    base = _size(expr)
    cur = expr
    seen = Set{Any}([cur])
    converged = false

    for _ in 1:budget.limits.max_passes
        nxt = simplify(cur)

        if _expansion_cost(nxt, budget.headroom + base) < Inf
            ex = simplify(expand(nxt))
            _size(ex) - base <= budget.headroom && (nxt = ex)
        end

        if nxt in seen      # fixpoint, or oscillation (both mean stop)
            converged = true
            break
        end
        push!(seen, nxt)
        cur = nxt
    end

    budget.headroom -= _size(cur) - base    # growth is charged, shrinkage refunded
    return cur, converged
end

# Simplify every dirty region, then record which results are trustworthy.
function _simplify_regions!(ab::Abstraction, budget::ExpansionBudget)
    sub = _restore_all(ab)
    dirty = Region[]
    for r in ab.regions
        if sub[r.dummy] in budget.stable
            r.state = :stable
        else
            push!(dirty, r)
        end
    end

    # High count first (gains are multiplied), cheaper first among ties.
    sort!(dirty, by=r -> (-r.count, _size(r.expr)))

    changed = Set{Int}()
    for r in dirty
        old = r.expr
        r.expr, conv = _improve(r.expr, budget)
        r.state = conv ? :converged : :capped
        isequal(old, r.expr) || push!(changed, ab.by_dummy[r.dummy])
    end

    sub = _restore_all(ab)
    tainted = Set{Int}()
    for (i, r) in enumerate(ab.regions)
        deps = _dummies_in(r.expr, ab)
        if i in changed || any(d -> d in tainted, deps)
            push!(tainted, i)
        end
        if r.state === :converged && !any(d -> d in tainted, deps)
            push!(budget.stable, sub[r.dummy])
        end
    end
    return sub
end

#--------------------------------------------------------------------------
# Bounded expansion: public entry points
#--------------------------------------------------------------------------

"""
    bounded_expand(exprs, budget) -> Vector
 
Simplify and (where affordable) expand a batch of unwrapped expressions under
`budget`. The batch is abstracted jointly, so non-algebraic subexpressions that
occur in several expressions are improved once and shared. Leaves (a lone symbol
or number) map to themselves.
"""
function bounded_expand(exprs::AbstractVector, budget::ExpansionBudget)
    ab = Abstraction()
    roots = [_abstract_root!(e, ab) for e in exprs]
    # Re-derive the ledger from the actual state every call (no drift).
    budget.headroom = budget.limits.max_nodes - sum(r -> _size(r.expr), ab.regions; init=0)
    isempty(ab.regions) && return Any[roots...]
    sub = _simplify_regions!(ab, budget)
    return Any[get(sub, root, root) for root in roots]
end

bounded_expand(expr, budget::ExpansionBudget) = only(bounded_expand([expr], budget))

"""
    expand_derivatives_bounded(expr, limits) -> expr
 
`expand_derivatives` with a size guard: if the expanded form reaches
`limits.max_derivative_nodes`, the original expression is returned unchanged.
Takes and returns an unwrapped expression.
"""
function expand_derivatives_bounded(expr, limits::ExpansionLimits)
    cand = unwrap(expand_derivatives(wrap(expr), simplify=true))
    return _size(cand) >= limits.max_derivative_nodes ? expr : cand
end

function _is_algebraic(expr)
    SUT.iscall(expr) || return true
    op = SUT.operation(expr)
    op in ALGEBRAIC_OPS || return false
    return all(_is_algebraic, SUT.arguments(expr))
end

# True if some transcendental (non-algebraic function) has a non-leaf argument,
# e.g. exp(x + y) or sin(x*y), but not exp(x) or x(t).
function _needs_safe_expand(expr)
    SUT.iscall(expr) || return false
    _is_transparent_diff(expr) && return false
    op = SUT.operation(expr)
    args = SUT.arguments(expr)
    if op isa Function && !(op isa Symbolics.Differential) && !(op in ALGEBRAIC_OPS)
        all(_atomic, args) || return true
    end
    return any(_needs_safe_expand, args)
end

"""
    _expand_residual(expr, limits_or_budget=ExpansionLimits())
 
Expand one residual. Plain algebraic expressions use `Symbolics.expand`
directly; anything with a transcendental of a compound argument goes through
`bounded_expand`. Given `ExpansionLimits`, a fresh budget is made per call so
one residual's growth is never charged to another; pass an `ExpansionBudget`
to share one deliberately.
"""
function _expand_residual(expr::Symbolics.Num, budget::ExpansionBudget)
    u = Symbolics.unwrap(expr)
    (_is_algebraic(u) || !_needs_safe_expand(u)) && return Symbolics.expand(expr)
    return Symbolics.wrap(bounded_expand(u, budget))
end

_expand_residual(expr::Symbolics.Num, limits::ExpansionLimits=ExpansionLimits()) =
    _expand_residual(expr, ExpansionBudget(limits))

#--------------------------------------------------------------------------
# Coefficient grouping by derivative depth
#--------------------------------------------------------------------------
function _is_target(e, unwrapped_dvs::Set, dv_ops)
    # If it is a leaf node, check if it matches any dependent variable directly
    if !SUT.iscall(e)
        return e in unwrapped_dvs
    end

    op = SUT.operation(e)

    # Check if the operation matches any of our base dependent operations
    if any(isequal(op, d_op) for d_op in dv_ops)
        return true
    end

    # Support mixed derivatives by recursively checking arguments
    if op isa Differential
        args = SUT.arguments(e)
        return _is_target(args[1], unwrapped_dvs, dv_ops)
    end

    return false
end

function _find_targets!(e, unwrapped_dvs::Set, dv_ops, targets::Set)
    # If we found a target, add it and stop recursing
    if _is_target(e, unwrapped_dvs, dv_ops)
        push!(targets, e)
        return
    end

    # Otherwise, keep digging through the expression tree
    if SUT.iscall(e)
        for arg in SUT.arguments(e)
            _find_targets!(arg, unwrapped_dvs, dv_ops, targets)
        end
    end
end

function _diff_depth(e)
    if !SUT.iscall(e)
        return 0
    end
    # Increment depth for each Differential operation
    if SUT.operation(e) isa Differential
        return 1 + _diff_depth(SUT.arguments(e)[1])
    end
    return 0
end

function group_coefficients(eq::Symbolics.Equation, dvs::Vector{Symbolics.Num})
    expr = expand_derivatives(unwrap(eq.lhs - eq.rhs))
    unwrapped_dvs = Set([unwrap(d) for d in dvs])
    dv_ops = [SUT.operation(unwrap(d)) for d in dvs]

    targets = Set()
    # Pass the required state into the mutator function
    _find_targets!(expr, unwrapped_dvs, dv_ops, targets)

    # Sort targets safely using the external helper
    sorted_targets = sort(collect(targets), by=_diff_depth, rev=true)

    grouped_expr = 0
    remainder = expr
    for target in sorted_targets
        max_deg = Symbolics.degree(remainder)
        for p in max_deg:-1:1
            target_term = p == 1 ? target : target^p
            coeff = simplify(Symbolics.coeff(remainder, target_term))
            if !isequal(coeff, 0)
                grouped_expr += coeff * wrap(target_term)
                remainder = simplify(remainder - coeff * target_term)
            end
        end
    end
    grouped_expr += simplify(remainder)
    return grouped_expr ~ 0
end

#=
the plan:
factorize expressions. translate expressions into polynomial atoms that can be used for
factoring with Nemo.jl. Then, translate the factors back into Symbolics expressions.
might want separate functions for expressions with just independent variables, parameters, & constants,
and for expressions with dependent variables (like x(t), y(t), etc.) and their derivatives. 
the former is what's needed for combating the dependency problem in satisfiability.jl and paving.jl,
while the latter will be needed in simplification.jl for simplifying differential equations.
=#

#--------------------------------------------------------------------------
# Factoring: expression -> exact rational function -> factored expression
#--------------------------------------------------------------------------

# The atoms of all `exprs`, and the field QQ(x1, ..., xn) with one generator per atom.
function _fraction_setup(exprs)
    atoms = Any[]
    foreach(e -> _collect_atoms!(atoms, e), exprs)
    sort!(atoms; by=string)
    R, gens = Nemo.polynomial_ring(Nemo.QQ, ["x$i" for i in 1:max(length(atoms), 1)])
    return atoms, Nemo.fraction_field(R), gens
end

function _to_fraction(expr, atoms, K, gens)
    x = _literal(expr)
    x isa Union{Integer,Rational} && return K(Nemo.QQ(x))
    x isa AbstractFloat && return K(Nemo.QQ(rationalize(BigInt, x)))
    x isa Number && throw(ArgumentError("unsupported constant: $x"))
    _is_arithmetic(x) || return K(gens[findfirst(isequal(x), atoms)])
    op, args = SUT.operation(x), SUT.arguments(x)
    if op === (^)
        base = _to_fraction(args[1], atoms, K, gens)
        n = Int(_literal(args[2]))
        return n < 0 ? inv(base)^(-n) : base^n
    end
    vals = [_to_fraction(a, atoms, K, gens) for a in args]
    op === (+) && return reduce(+, vals)
    op === (*) && return reduce(*, vals)
    op === (/) && return vals[1] / vals[2]
    return length(vals) == 1 ? -vals[1] : vals[1] - vals[2]
end

# Coprime integer coefficients with a "natural" sign, e.g. (1 - 2ν), not (2ν - 1).
function _primitive_part(p)
    cs = collect(Nemo.coefficients(p))
    content = Nemo.QQ(reduce(gcd, numerator.(cs))) * inv(Nemo.QQ(reduce(lcm, denominator.(cs))))
    c0 = Nemo.constant_coefficient(p)
    npos, nneg = count(>(0), cs), count(<(0), cs)
    flip = iszero(c0) ? (nneg > npos || (nneg == npos && first(cs) < 0)) : c0 < 0
    s = flip ? -content : content
    return Nemo.divexact(p, s), s
end

# p == coef * prod(f^e for (f, e) in factors)
function _factor_poly(p)
    fac = Nemo.factor(p)
    coef = Nemo.constant_coefficient(Nemo.unit(fac))
    factors = Any[]
    for (f, e) in fac
        g, s = _primitive_part(f)
        coef *= s^e
        push!(factors, (g, e))
    end
    sort!(factors; by=t -> (length(t[1]), string(t[1])))
    return coef, factors
end

# Rough size of a rational function in factored form
function _factored_size(q)
    iszero(q) && return 0
    total = 0
    for p in (numerator(q), denominator(q)), (f, e) in _factor_poly(p)[2]
        total += length(f) * e
    end
    return total
end

# Write S/(a*b) as qa/b + qb/a with single-term numerators, if possible
function _split_sum(S, den)
    for (i, (pa, ea)) in enumerate(den), (j, (pb, eb)) in enumerate(den)
        i == j && continue
        a, b = pa^ea, pb^eb
        qa, r = divrem(S, a)
        (iszero(qa) || iszero(r)) && continue
        ok, qb = Nemo.divides(r, b)
        ok && length(qa) == 1 && length(qb) == 1 && return (i, j, qa, qb)
    end
    return nothing
end

_coeff_num(c) = Symbolics.Num(_narrow(_QQ(c)))

function _poly_to_num(p, atoms)
    total = Symbolics.Num(0)
    for (c, exps) in zip(Nemo.coefficients(p), Nemo.exponent_vectors(p))
        term = _coeff_num(c)
        for (a, n) in zip(atoms, exps)
            n > 0 && (term *= _as_num(a)^n)
        end
        total += term
    end
    return total
end

_factor_product(factors, atoms) =
    prod((_poly_to_num(p, atoms)^n for (p, n) in factors); init=Symbolics.Num(1))

function _rebuild_factored(q, atoms, names, split)
    iszero(q) && return Symbolics.Num(0)
    cn, num = _factor_poly(numerator(q))
    cd, den = _factor_poly(denominator(q))
    c = cn * inv(cd)
    top_coef, bot_coef = _coeff_num(numerator(c)), _coeff_num(denominator(c))
    pre = prod(names; init=Symbolics.Num(1))

    if split
        for (k, (S, n)) in enumerate(num)
            (n == 1 && length(S) > 1) || continue
            hit = _split_sum(S, den)
            hit === nothing && continue
            i, j, qa, qb = hit
            inner = _poly_to_num(qa, atoms) / _factor_product(den[j:j], atoms) +
                _poly_to_num(qb, atoms) / _factor_product(den[i:i], atoms)
            top = pre * top_coef * _factor_product(num[setdiff(eachindex(num), k)], atoms)
            bot = bot_coef * _factor_product(den[setdiff(eachindex(den), [i, j])], atoms)
            return (top / bot) * inner
        end
    end

    return (pre * top_coef * _factor_product(num, atoms)) /
        (bot_coef * _factor_product(den, atoms))
end

"""
    groupfactors(expr; define=[], split=true)

Put `expr` over a common denominator, cancel, and factor over the rationals.

- `define = [A => definition]` writes the result using `A` where that makes it smaller.
- `split = true` turns `(r^2 + s*t)/(r^2*t)` into `1/t + s/r^2` when it splits cleanly.

Equations are factored side by side, arrays elementwise. Cancelled factors are
assumed to be nonzero.
"""
function groupfactors(expr; define=Pair[], split=true)
    atoms, K, gens = _fraction_setup(Any[expr; Any[last(d) for d in define]])
    q = _to_fraction(expr, atoms, K, gens)
    names = Symbolics.Num[]
    for (name, definition) in define
        d = _to_fraction(definition, atoms, K, gens)
        (iszero(d) || _factored_size(d) == 0) && continue
        for (step, symbol) in ((d, _as_num(name)), (inv(d), 1 / _as_num(name)))
            while !iszero(q) && _factored_size(q * inv(step)) + 1 < _factored_size(q)
                q *= inv(step)
                push!(names, symbol)
            end
        end
    end
    return _rebuild_factored(q, atoms, names, split)
end

groupfactors(eq::Symbolics.Equation; kw...) =
    groupfactors(eq.lhs; kw...) ~ groupfactors(eq.rhs; kw...)
groupfactors(xs::AbstractArray; kw...) = map(x -> groupfactors(x; kw...), xs)

"Exact check that two expressions are the same rational function of their atoms."
function isequivalent(a, b)
    atoms, K, gens = _fraction_setup(Any[a, b])
    return _to_fraction(a, atoms, K, gens) == _to_fraction(b, atoms, K, gens)
end
