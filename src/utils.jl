# Generic fallback: arrays, tuples, ranges, generators, etc.
# isequal always returns a Bool, unlike == on Symbolics variables.
_in(x, itr) = any(y -> isequal(x, y), itr)

# Sets already use isequal/hash internally, so plain `in` is safe and O(1)
_in(x, s::AbstractSet) = x in s

# Dicts: checks keys (use `_in(x, values(d))` to check values)
_in(x, d::AbstractDict) = haskey(d, x)

# Curried form, handy with any/filter/etc.
_in(itr) = x -> _in(x, itr)

# Symbolic values may return symbolic expressions from `==`, so use `isequal`.
_contains_equal(values, target) = any(value -> isequal(value, target), values)

_as_num(v) = v isa Symbolics.Num ? v : Symbolics.wrap(v)

_inv(c) = c isa Integer ? 1//c : inv(c)

# D of a variable, of x(t), or of nested D of those, behaves like a leaf.
function _is_atomic(a)
    SUT.iscall(a) || return true
    op = SUT.operation(a)
    op isa SUT.BasicSymbolic && return true     # unknown function x(t)
    op isa Symbolics.Differential &&
        return _is_atomic(SUT.arguments(a)[1])
    return false
end

function _is_transparent_diff(expr)
    op = SUT.operation(expr)
    return op isa Symbolics.Differential &&
        _is_atomic(SUT.arguments(expr)[1])
end

_atomic(a) = _is_atomic(_strip_getindex(a))

# x(t)[1] -> x(t)
function _strip_getindex(v)
    while SUT.iscall(v) && SUT.operation(v) === getindex
        v = SUT.arguments(v)[1]
    end
    return v
end

# Kind of a single variable returned by get_variables.
function _var_kind(v)
    v = _strip_getindex(v)
    MTK.isparameter(v) && return :p   # check first: p(t) is a call too
    MTK.isconstant(v) && return :c
    SUT.iscall(v) && return :d   # x(t), D(x(t)), ...
    return :i                                     # bare non-parameter symbol, e.g. t
end

function _vars_of(expr)::Vector{Symbolics.Num}
    u = Symbolics.unwrap(expr)
    u isa Number && return Symbolics.Num[]
    vs = Symbolics.Num[_as_num(v) for v in get_variables(u)]
    length(vs) <= 1 && return vs               # nothing to sort
    return vs[sortperm(string.(vs))]           # stringify each variable once
end

function _additive_terms(expr)
    vec = terms(unwrap(expr))
    n = length(vec)
    n <= 1 && return vec

    keys = String[]
    idx = Int[]
    consts = Int[]
    sizehint!(keys, n)
    sizehint!(idx, n)

    for i in 1:n
        vs = _vars_of(vec[i])
        if isempty(vs)
            push!(consts, i)
        else
            push!(keys, string(first(vs)))     # already the smallest by string
            push!(idx, i)
        end
    end

    order = idx[sortperm(keys)]                # stable
    append!(order, consts)                     # constants last
    return vec[order]
end

_multiplicative_factors(expr) = collect(Symbolics.factors(unwrap(expr)))

function _push_unique!(arr, new_vals)
    for new_val in new_vals
        _contains_equal(arr, new_val) ? nothing : push!(arr, new_val)
    end
    return arr
end

function _ordered_unique(values)
    result = Any[]
    return _push_unique!(result, values)
end

# Literal value of a constant node. Anything symbolic (including @constants, unlike
# `_const_value`) is returned unwrapped.
_literal(x) = SUT.unwrap_const(Symbolics.unwrap(x))

const ALGEBRAIC_OPS = Set([+, *, ^])

# Arithmetic that factoring can see through. Anything else (sin, sqrt, x^a, D(u)) is an atom.
function _is_arithmetic(x)
    SUT.iscall(x) || return false
    op = SUT.operation(x)
    (op === (/) || op === (-)) && return true
    op in ALGEBRAIC_OPS || return false
    op === (^) || return true
    n = _literal(SUT.arguments(x)[2])
    return n isa Real && isinteger(n)
end

# Push the distinct non-arithmetic leaves of `expr` into `atoms`.
function _collect_atoms!(atoms, expr)
    x = _literal(expr)
    x isa Number && return atoms
    _is_arithmetic(x) || return _push_unique!(atoms, (x,))
    args = SUT.arguments(x)
    foreach(a -> _collect_atoms!(atoms, a), SUT.operation(x) === (^) ? args[1:1] : args)
    return atoms
end

function D(vars...)
    # 1. Sort the provided variables alphabetically right away
    sorted_vars = sort(collect(vars), by=string)

    # 2. Return a custom operator that nests the Differentials from the inside out
    return expr -> foldr((v, ex) -> Differential(v)(ex), sorted_vars, init=expr)
end

function _has_derivative(expr)
    SUT.iscall(expr) || return false
    SUT.operation(expr) isa Symbolics.Differential && return true
    return any(_has_derivative, SUT.arguments(expr))
end

# Does the expression contain a dependent variable, including inside derivatives?
function _has_depvar(expr)
    SUT.iscall(expr) || return false          # bare leaf: independent/parameter/constant
    op = SUT.operation(expr)
    args = SUT.arguments(expr)
    op isa Symbolics.Differential && return _has_depvar(args[1])
    op isa SUT.Symbolic && return _var_kind(expr) === :d   # x(t) vs p(t)
    return any(_has_depvar, args)
end

# Does `expr` mention a dependent variable or a derivative?
# I'll keep this since walking the tree once is more efficient than doing _has_derivative||_has_depvar
function _has_depvar_or_diff(expr, sys::DESys)
    dvs = [Symbolics.unwrap(d) for d in sys.dvs]
    walk(e) = any(d -> isequal(d, e), dvs) ||
        (SUT.iscall(e) && (SUT.operation(e) isa Differential || any(walk, SUT.arguments(e))))
    return walk(Symbolics.unwrap(expr))
end

function compute_J_inv(var_exprs, new_vars)
    J_T = transpose(jacobian(var_exprs, new_vars))
    J_inv = inv(Matrix(J_T))
    return simplify.(J_inv)
end

function chain_rule(J_inv, old_var_idx, new_vars, arg, order=1)
    term = wrap(arg)
    # Iteratively apply the chain rule for higher-order derivatives
    for _ in 1:order
        next_term = 0
        for j in eachindex(new_vars)
            D_j = Differential(new_vars[j])
            next_term += J_inv[old_var_idx, j] * D_j(term)
        end
        term = next_term
    end
    return unwrap(term)
end

function _const_value(leaf)
    u = Symbolics.unwrap(leaf)
    v = SUT.unwrap_const(u)
    v isa Real && return v
    if MTK.isconstant(u) && MTK.hasdefault(u)
        d = SUT.unwrap_const(Symbolics.unwrap(MTK.getdefault(u)))
        return d isa Real ? d : nothing
    end
    return nothing
end

function _free_coeff(expr)
    # Base case: literal number or MTK constant with default value
    c = _const_value(expr)
    c !== nothing && return c

    u = Symbolics.unwrap(expr)

    # Recursive case: expression tree node (e.g. +, *, ^)
    if SUT.istree(u)
        op = SUT.operation(u)
        args = SUT.arguments(u)
        return op(map(_free_coeff, args)...)
    end

    # Leaf variable with no constant default value
    return 0
end

function _classify_residual(expanded, rel::Symbol)::Symbol
    vars = _vars_of(expanded)
    kinds = Set(_var_kind(Symbolics.unwrap(v)) for v in vars)
    :d in kinds && return :d
    :i in kinds && return :i
    :p in kinds && return :p

    # Only numbers and @constants remain: substitute defaults, leaving a leaf.
    vals = Dict(Symbolics.unwrap(v) => _const_value(v) for v in vars)
    any(isnothing, values(vals)) && throw(ArgumentError(
        "constant without a real default value in $expanded"))
    val = _const_value(Symbolics.simplify(
        Symbolics.substitute(Symbolics.unwrap(expanded), vals)))
    val === nothing && throw(ArgumentError(
        "cannot evaluate constant residual $expanded to a real number"))
    return _holds(rel, val) ? :t : :f
end

function _canonicalize(res::Symbolics.Num, rel::Symbol)
    ts = _additive_terms(res)
    i = findfirst(t -> !isempty(_vars_of(t)), ts)   # first term that has a variable
    i === nothing && return res, rel
    c = _numeric_factor(ts[i])
    isone(c) && return res, rel
    s = _inv(c)
    scaled = Symbolics.simplify(_as_num(sum(t * s for t in ts)))
    return scaled, (c < 0 ? _flip_relation(rel) : rel)
end

# Exact rational value of an expression that contains only numbers and
# `@constants` with real defaults (mirrors the evaluation in `_classify_residual`).
# Returns `nothing` if anything else appears (e.g. a parameter).
function _exact_rational(expr)
    u = Symbolics.unwrap(expr)
    vals = Dict{Any,Any}()
    for v in _vars_of(u)
        uv = Symbolics.unwrap(v)
        _var_kind(uv) === :c || return nothing
        c = _const_value(uv)
        c === nothing && return nothing
        vals[uv] = c
    end
    val = _const_value(Symbolics.simplify(Symbolics.substitute(u, vals)))
    val isa Real || return nothing
    (val isa AbstractFloat && !isfinite(val)) && return nothing
    return _QQ(val)
end

# Use Int literals when they fit, so rebuilt residuals match what the rest of
# the pipeline produces.
function _narrow(q::_QQ)
    n, d = numerator(q), denominator(q)
    (typemin(Int) <= n <= typemax(Int) && d <= typemax(Int)) || return q
    return isone(d) ? Int(n) : Int(n) // Int(d)
end

#TODO: deprecate and replace call sites with checks using `MTK.isparameter``
function extract_parameters(list::Tuple)
    symbols = Symbolics.Num[]
    for i in list
        if i isa Symbolics.Equation
            vars = collect(Symbolics.get_variables(unwrap(i.lhs - i.rhs)))
            append!(symbols, vars)
        elseif i isa Symbolics.Num
            vars = collect(Symbolics.get_variables(unwrap(i)))
            append!(symbols, vars)
        else
            throw(ArgumentError("cannot extract parameters from $(typeof(i))"))
        end
    end

    # Keep only unique variables found in the expressions
    unique_vars = unique(symbols)

    # Filter using MTK's native parameter metadata check
    params = filter(unique_vars) do v
        MTK.isparameter(unwrap(v))
    end

    # Return as Vector{Symbolics.Num} to maintain compatibility with your other functions
    return convert(Vector{Symbolics.Num}, wrap.(params))
end

function get_base_op(expr)
    if SUT.iscall(expr)
        op = SUT.operation(expr)
        if op == getindex
            return get_base_op(SUT.arguments(expr)[1])
        end
        return op
    end
    return expr
end

function _count_nodes(node)
    count = 1

    if hasmethod(TermInterface.isexpr, Tuple{typeof(node)}) && TermInterface.isexpr(node)
        count += sum(_count_nodes(c) for c in TermInterface.children(node); init=0)
    elseif SUT.iscall(node)
        count += sum(_count_nodes(c) for c in SUT.arguments(node); init=0)
    end

    return count
end

robust_node_count(expr) = _count_nodes(Symbolics.unwrap(expr))

# basic predicate functions
notavariable(x) = MTK.isparameter(x) || MTK.isconstant(x) || x isa Number
is_number(x) = x isa Number
is_real(x) = x isa Real
is_complex(x) = x isa Number && !(x isa Real)
is_integer(x) = x isa Integer
is_domain(x) = x isa SymDomain
is_rational(x) = x isa Rational
is_even(x) = x isa Integer && (x%2==0)
is_float(x) = x isa AbstractFloat

# ---------------------------------------------------------------------------
# 1. Relation utils
# ---------------------------------------------------------------------------

function _symbol_to_relation(sym::Symbol)
    sym === _LT && return (<)
    sym === _LE && return (<=)
    sym === _GT && return (>)
    sym === _GE && return (>=)
    sym === _EQ && return (==)
    sym === _NE && return (!=)
    throw(ArgumentError("unsupported relation symbol: $sym"))
end

_get_relation(rel::SymRelation) = _symbol_to_relation(rel.relation)

function _holds(rel::Symbol, val::Real)::Bool
    rel === _LT && return val < 0
    rel === _LE && return val <= 0
    rel === _GT && return val > 0
    rel === _GE && return val >= 0
    rel === _EQ && return val == 0
    rel === _NE && return val != 0
    throw(ArgumentError("unsupported relation: $rel"))
end

function _eq_from_rel(rel::SymRelation)
    _get_relation(rel) !== (==) && return nothing
    return Symbolics.Equation(rel.residual, 0)
end

Symbolics.simplify(rel::SymRelation) = SymRelation(simplify(rel.residual), rel.relation)
Symbolics.expand(rel::SymRelation) = SymRelation(expand(rel.residual), rel.relation)

function _relation_symbol(op; error_message="unsupported relation:")
    complete_error_message = "$(error_message) $op"
    if op isa Symbol
        op ∈ _RELATIONS || throw(ArgumentError(complete_error_message))
        return op
    end
    op === (!=) && return _NE
    op === (>) && return _GT
    op === (>=) && return _GE
    op === (<) && return _LT
    op === (<=) && return _LE
    op === (==) && return _EQ
    throw(ArgumentError(complete_error_message))
end

function _flip_relation(rel::Symbol)
    rel === _LT && return _GT
    rel === _LE && return _GE
    rel === _GT && return _LT
    rel === _GE && return _LE
    return rel
end

function _negate_relation(rel::Symbol)
    rel === _LT && return _GE
    rel === _LE && return _GT
    rel === _GT && return _LE
    rel === _GE && return _LT
    rel === _EQ && return _NE
    rel === _NE && return _EQ
    throw(ArgumentError("unsupported relation: $rel"))
end

# Bitmask of allowed signs for residual: bit 1 = (< 0), bit 2 = (== 0), bit 3 = (> 0)
function _rel_mask(s::Symbol)::UInt8
    s === _LT && return 0b001
    s === _LE && return 0b011
    s === _EQ && return 0b010
    s === _GE && return 0b110
    s === _GT && return 0b100
    s === _NE && return 0b101
    throw(ArgumentError("unsupported relation: $s"))
end

function _mask_to_rel(m::UInt8)::Symbol
    m == 0b001 && return _LT
    m == 0b011 && return _LE
    m == 0b010 && return _EQ
    m == 0b110 && return _GE
    m == 0b100 && return _GT
    m == 0b101 && return _NE
    throw(ArgumentError("invalid or trivial relation mask: $m"))
end

function _numeric_factor(term)
    u = Symbolics.unwrap(term)
    val = SUT.unwrap_const(u)
    val isa Real && return val
    if SUT.iscall(u) && SUT.operation(u) === (*)
        for arg in SUT.arguments(u)
            v = SUT.unwrap_const(arg)
            v isa Real && return v
        end
    end
    return 1
end

"""
    _connected_groups(constraints; key=_ckey)

Split constraints into connected groups: two constraints are in the same group
when they share a variable, directly or through other constraints. Constraints
with no variables each form their own group.

Duplicates (same `key`) are dropped. Within a group, constraints are ordered by
their key, and the groups themselves are ordered by their smallest key, so the
result is deterministic and independent of the input order.

Returns a vector of `(constraints, variables, keys)` named tuples, where
`variables` is the group's unique variables in order of first appearance and
`keys` are the constraint keys in the same order as `constraints`.
"""
function _connected_groups(constraints; key=_ckey)
    seen = Set{UInt64}()
    cs = Constraint[]
    ks = UInt64[]
    for c in constraints
        k = key(c)
        k in seen && continue
        push!(seen, k)
        push!(cs, c)
        push!(ks, k)
    end

    n = length(cs)
    parent = collect(1:n)
    function find(i)
        while parent[i] != i
            parent[i] = parent[parent[i]]
            i = parent[i]
        end
        return i
    end

    cvars = [_vars_of(c.relation.residual) for c in cs]
    owner = Dict{Symbolics.Num,Int}()
    for i in 1:n, v in cvars[i]
        j = get!(owner, v, i)
        j == i || (parent[find(i)] = find(j))
    end

    groups = Dict{Int,Vector{Int}}()
    for i in 1:n
        push!(get!(groups, find(i), Int[]), i)
    end

    result = NamedTuple{(:constraints, :variables, :keys),
        Tuple{Vector{Constraint},Vector{Symbolics.Num},Vector{UInt64}}}[]
    for idxs in values(groups)
        sort!(idxs, by=i -> ks[i])
        vars = Symbolics.Num[]
        varset = Set{Symbolics.Num}()
        for i in idxs, v in cvars[i]
            v in varset || (push!(varset, v); push!(vars, v))
        end
        push!(result, (constraints=cs[idxs], variables=vars, keys=ks[idxs]))
    end
    sort!(result, by=g -> first(g.keys))
    return result
end

# units

function get_units_vector(var, basis::AbstractVector{Symbol}=SI_BASIS)
    # 1. Extract the unit and underlying dimensions
    u = MTK.get_unit(var)
    d = dimension(u)
    dims = typeof(d).parameters[1]

    # 2. Initialize a dictionary with 0//1 for every dimension in our basis
    powers = Dict{Symbol,Rational{Int}}(dim => 0//1 for dim in basis)

    # 3. Populate the dictionary with the extracted rational powers
    for dim in dims
        dim_name = Unitful.name(dim)
        if haskey(powers, dim_name)
            powers[dim_name] = Unitful.power(dim)
        end
    end

    # 4. Extract and return the values in the exact order of the basis array
    return [powers[b] for b in basis]
end

#------------------------------------------
# Paving & cache
#------------------------------------------

clear_cache!() = empty!(cache)
resize_cache!(n::Integer) = (cache_size[]=n; resize!(cache; maxsize=n))

# Anything derived with paving depends on these global settings.
_env() = (tolerance[], mvf_enabled[])

# Key constructors. Every block / context key in the file is built here only.
# Constraint key: content hash of residual + relation (no Ids, no printing).
_ckey(c::Constraint) = hash(Symbolics.unwrap(c.relation.residual), hash(c.relation.relation))
# Block key: hash of its constraint keys, which must already be in canonical order.
_comp_key(constraint_keys) = hash(Tuple(constraint_keys))
# Parameter key: the keys of its constraints (constraints are kept sorted by key).
_pkey(constraints::Vector{Constraint}) = Tuple(_ckey(c) for c in constraints)
# Context key: the keys of its blocks (blocks are kept sorted by key).
_ctx_key(comps::Vector{Comp}, params::Vector{Constraint}) = ((c.key for c in comps)..., _pkey(params))
# A context made of exactly one block.
_ctx_key(comp::Comp, params=Constraint[]) = (comp.key, _pkey(params))
_ctx_key(comps::Vector{Comp}) = _ctx_key(comps, Constraint[])
# keys used in satisfiability.jl
_ekey(u, ckey::Tuple) = (:evidence, u, ckey, _env())
_fkey(comp::Comp) = (:comp, comp.key, _env())
_hkey(comp::Comp) = (:hc4, comp.key, _env())


const _EMPTY_CTX = Ctx(Comp[], Constraint[], ())
