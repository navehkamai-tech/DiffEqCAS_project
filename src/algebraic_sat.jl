# Dutertre-de Moura's algebraic SAT solver
# the tableau (T) is a matrix of rational numbers that satisfies T * x = y, 
# where x is the vector of non-basic variables and y is the vector of basic variables.
# β is a mapping that assigns a rational value to each variable
# the ordering in basic_vars and nonbasic_vars must match the ordering in the tableau T
# u is a mapping from variables to their upper bounds, and l is a mapping from variables to their lower bounds
# ordered_vars is a vector of all variables in the system, ordered under any consistent total order, possibly by string
# basic_vars and nonbasic_vars then hold the indices of the variables in ordered_vars
# this allows no dictionaries to be used in the algorithm
# β, u, and l are all vectors with their ith element holding the value of the ith variable in ordered_vars

struct Qdelta <: Number
    c::Rational{BigInt}
    k::Rational{BigInt}

    Qdelta(c, k=0) = new(Rational{BigInt}(c), Rational{BigInt}(k))
end

Base.:+(a::Qdelta, b::Qdelta) = Qdelta(a.c + b.c, a.k + b.k)
Base.:-(a::Qdelta, b::Qdelta) = Qdelta(a.c - b.c, a.k - b.k)
Base.:*(a::Rational, b::Qdelta) = Qdelta(a * b.c, a * b.k)
Base.:*(a::Qdelta, b::Rational) = Qdelta(a.c * b, a.k * b)
Base.:/(a::Qdelta, b::Rational) = Qdelta(a.c / b, a.k / b)
Base.:≤(a::Qdelta, b::Qdelta) = a.c ≤ b.c || a.c == b.c && a.k ≤ b.k
Base.:≥(a::Qdelta, b::Qdelta) = a.c ≥ b.c || a.c == b.c && a.k ≥ b.k

struct SimpleRelation
    var_idx::Int #lhs
    constant::Rational #rhs
    rel::Symbol #relation
end

#--------------------------------------------------------
# Auxilary Procedures
#--------------------------------------------------------
"""
    update!(nonbasic_idx, val, T, basic_vars, nonbasic_vars, β)

update the value of a nonbasic variable 'var' to 'val' and propagate the change through the tableau. 
"""
function update!(nonbasic_idx, val, T, basic_vars, nonbasic_vars, β)
    diff = val - β[nonbasic_vars[nonbasic_idx]]  # Calculate the difference between the new value and the current value of the nonbasic variable
    for (i, basic_var) in enumerate(basic_vars)
        # Update the value of the basic variable based on the tableau row corresponding to it
        β[basic_var] += T[i, nonbasic_idx] * diff

    end
    β[nonbasic_vars[nonbasic_idx]] = val
end

function pivot!(basic_idx, nonbasic_idx, T, basic_vars, nonbasic_vars)
    elem = inv(T[basic_idx, nonbasic_idx])  # Calculate the inverse of the pivot element
    pivot_row = T[basic_idx, :]  # Get the pivot row
    pivot_col = T[:, nonbasic_idx]  # Get the pivot column
    for j in axes(T, 2), i in axes(T, 1)
        if i == basic_idx && j == nonbasic_idx
            T[i, j] = elem  # Update the pivot element
        elseif i == basic_idx
            T[i, j] *= -elem  # Update the pivot row
        elseif j == nonbasic_idx
            T[i, j] *= elem  # Update the pivot column
        else
            T[i, j] -= pivot_row[j] * pivot_col[i] * elem  # Update the rest of the tableau
        end
    end
    basic_vars[basic_idx], nonbasic_vars[nonbasic_idx] = nonbasic_vars[nonbasic_idx], basic_vars[basic_idx]  # Swap the basic and nonbasic variables
end

"""
    pivotAndUpdate!(basic_idx, nonbasic_idx, val, T, basic_vars, nonbasic_vars, β)
update the mapping β with the new value of the nonbasic variable, 
and perform a pivot operation on the tableau T at the specified basic and nonbasic indices.
"""
function pivotAndUpdate!(basic_idx, nonbasic_idx, val, T, basic_vars, nonbasic_vars, β)
    θ = (val-β[basic_vars[basic_idx]]) / T[basic_idx, nonbasic_idx]
    β[basic_vars[basic_idx]] = val
    β[nonbasic_vars[nonbasic_idx]] += θ
    for (i, basic_var) in enumerate(basic_vars)
        i == basic_idx && continue
        β[basic_var] += T[i, nonbasic_idx] * θ
    end
    pivot!(basic_idx, nonbasic_idx, T, basic_vars, nonbasic_vars)
end

#--------------------------------------------------------
# Check Procedure
#--------------------------------------------------------
"""
    check(T, basic_vars, nonbasic_vars, β, u, l)
searches for a new β that satisfies all constraints
    T: tableau matrix
    basic_vars: vector of basic variables
    nonbasic_vars: vector of nonbasic variables
    β: mapping from variables to their current values
    u: mapping from variables to their upper bounds
    l: mapping from variables to their lower bounds
"""
function check!(T, basic_vars, nonbasic_vars, β, u, l; max_iters=10000)
    for _ in 1:max_iters
        violation = findfirst(var -> (β[var] < l[var] || β[var] > u[var])&&(var ∈ basic_vars), ordered_vars)
        basic_idx = findfirst(==(violation), basic_vars)
        nonbasic_idx = findfirst(==(violation), nonbasic_vars)
        violation === nothing && return :sat
        if β[violation] < l[violation]
            pivot_idx = findfirst(var -> var ∈ nonbasic_vars &&
                (T[basic_idx, nonbasic_idx] > 0 && β[var] < u[var]) ||
                (T[basic_idx, nonbasic_idx] < 0 && β[var] > l[var]), ordered_vars)
            pivot_idx === nothing && return :unsat
            pivotAndUpdate!(basic_idx, getindex(nonbasic_vars, pivot_idx), l[violation], T, basic_vars, nonbasic_vars, β)
        elseif β[violation] > u[violation]
            pivot_idx = findfirst(var -> var ∈ nonbasic_vars &&
                (T[basic_idx, nonbasic_idx] > 0 && β[var] > l[var]) ||
                (T[basic_idx, nonbasic_idx] < 0 && β[var] < u[var]), ordered_vars)
            pivot_idx === nothing && return :unsat
            pivotAndUpdate!(basic_idx, getindex(nonbasic_vars, pivot_idx), u[violation], T, basic_vars, nonbasic_vars, β)
        end
    end
    return :exceeded
end

#--------------------------------------------------------
# Assertion Procedures
#--------------------------------------------------------
"""
    assert_upper!(var, val, u, l, β)

Assert that the value of a variable is less than or equal to its upper bound, and not less than its lower bound.
then updates the value of the variable in β if necessary
"""
function assert_upper!(var, val, u, l, β)
    val ≥ u[var] && return true
    val < l[var] && return false
    u[var] = val
    (var ∈ nonbasic_vars && β[var] > val) && update!(getindex(nonbasic_vars, var), val, T, basic_vars, nonbasic_vars, β)
    return true
end

"""

    assert_lower!(var, val, u, l, β)

Assert that the value of a variable is greater than or equal to its lower bound, and not greater than its upper bound.
then updates the value of the variable in β if necessary
"""
function assert_lower!(var, val, u, l, β)
    val ≤ l[var] && return true
    val > u[var] && return false
    l[var] = val
    (var ∈ nonbasic_vars && β[var] < val) && update!(getindex(nonbasic_vars, var), val, T, basic_vars, nonbasic_vars, β)
    return true
end

#--------------------------------------------------------
# Public API
#--------------------------------------------------------

function _get_bound(constraint::SymRelation)
    op = SUT.operation(unwrap(constraint.relation))
    if op == _NE
        throw(ArgumentError("Inequalities are not supported at this level of the system, which assumes no or statements"))
    end

    if op == _LT
        return Qdelta(-_free_coeff(constraint), -1)
    elseif op == _GT
        return Qdelta(-_free_coeff(constraint), 1)
    else
        return Qdelta(-_free_coeff(constraint))
    end
end

function _relax_relation(relation::Symbol)
    if relation == _NE
        throw(ArgumentError("Inequalities are not supported at this level of the system, which assumes no or statements"))
    end

    if relation == _LT
        return _LE
    elseif relation == _GT
        return _GE
    else
        return relation
    end
end

function _populate_matrix!(constraints::Vector{SymRelation}, ordered_vars::Vector{Symbolics.Num}, A::Matrix{Rational{BigInt}}, new_constraints::Vector{SimpleRelation})
    col_map = Dict{Symbolics.Num,Int}(v => i for (i, v) in enumerate(ordered_vars))
    slack_idx = 1
    for (row, constraint) in enumerate(constraints)
        vars = _vars_of(constraint)
        bound = _get_bound(constraint)
        rel = _relax_relation(constraint.relation)

        if length(vars) == 1
            new_constraints[row] = SimpleRelation(col_map[vars[1]], bound, rel)
        else
            slack_var = Symbolics.Num(Symbol("s", slack_idx))
            slack_col = col_map[slack_var]
            slack_idx += 1

            # The bound applies to the slack variable matching the original relation
            new_constraints[row] = SimpleRelation(slack_col, bound, rel)

            # Map the defining equality to the constraint matrix
            A[row, slack_col] = -1 // 1
            for var in vars
                A[row, col_map[var]] = _coeff_of(constraint, var)
            end
        end
    end
end

function _build_tableau_and_maps(A::Matrix)
    rank = rank(A)
    basic_vars = Int[]
    i, j=1, 1
    while i ≤ rank && j ≤ size(A, 2)
        if A[i, j]==1
            push!(basic_vars, j)
            i += 1
            j += 1
            continue
        end
        j+=1
    end
    T = A[1:rank, setdiff(axes(A, 2), basic_vars)]
    β = zeros(Qdelta{Rational{BigInt},Rational{BigInt}}, length(ordered_vars))
    u = fill(Qdelta(Rational{BigInt}(1, 0)), length(ordered_vars))
    l = fill(Qdelta(Rational{BigInt}(-1, 0)), length(ordered_vars))
    nonbasic_vars = setdiff(1:length(ordered_vars), basic_vars)
    return basic_vars, nonbasic_vars, T, β, u, l
end

function _run_assertions!(constraints::Vector{SimpleRelation}, u::Vector{Rational{BigInt}}, l::Vector{Rational{BigInt}}, β::Vector{Rational{BigInt}})
    for constraint in constraints
        if constraint.rel == _EQ
            (assert_upper!(constraint.var_idx, constraint.constant, u, l, β) &&
                assert_lower!(constraint.var_idx, constraint.constant, u, l, β)) || return :unsat
        elseif constraint.rel == _LE
            assert_upper!(constraint.var_idx, constraint.constant, u, l, β) || return :unsat
        elseif constraint.rel == _GE
            assert_lower!(constraint.var_idx, constraint.constant, u, l, β) || return :unsat
        end
    end
    return :sat
end

function affine_sat(constraints::Vector{SymRelation})
    # step 1: Extract unique base variables and count required slack variables
    base_vars = Set{Symbolics.Num}()
    slack_count = 0

    for constraint in constraints
        vars = _vars_of(constraint)
        isempty(vars) && throw(ArgumentError("Constraint $constraint has no variables."))
        union!(base_vars, vars)
        length(vars) > 1 && (slack_count += 1)
    end

    ordered_vars = collect(base_vars)
    for i in 1:slack_count
        push!(ordered_vars, Symbolics.Num(Symbol("s", i)))
    end
    sort!(ordered_vars, by=string)

    L = length(constraints)
    A = zeros(Rational{BigInt}, L, length(ordered_vars))
    new_constraints = Vector{SimpleRelation}(undef, L)

    # step 2: Populate matrix A and bounds constraints
    _populate_matrix!(constraints, ordered_vars, A, new_constraints)

    #step 2.5: reduce the matrix A with Gaussian elimination
    rref_with_pivots!(A)

    #step 3: build the tableau T, basic_vars, nonbasic_vars, β, u, l
    basic_vars, nonbasic_vars, T, β, u, l = _build_tableau_and_maps(A)

    #step 4: run the heuristic assertions, which flag unsatisfiability and update the bounds of variables 
    _run_assertions!(new_constraints, u, l, β) == :unsat && return :unsat

    #step 5: run the rigorous check loop, which will pivot and update the tableau until a solution is found or unsatisfiability is detected
    (check!(T, basic_vars, nonbasic_vars, β, u, l)==:unsat) && return :unsat

    #step 6: if not unsat, cache the bounds of variables from u and l
    for (i, var) in enumerate(ordered_vars)
        # Cache the bounds for each variable
        _in(var, base_vars) || continue

    end
    return :sat
end