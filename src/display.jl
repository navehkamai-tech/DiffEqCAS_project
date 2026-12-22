#=
the goals:
a) have custom Latexify and LaTeXStrings recipies (unless of course I end up displaying in a different way). 
particularly for derivatives, I think I want ∂-notation 
b) have comprehensive error messages for when a system fails mathematically, that trace back the derivation history and highlight the potential sources of error
c) display systems coherently. there's a lot of information to display in a system, and I want to prevent it from being displayed as a jumbled mess.

of course it may split into more files when I actually work on this
=#

function display_expr(expr)
    # Unwrap to access the raw SU tree
    expr_unwrapped = Symbolics.unwrap(expr)

    # 1. Base Case: If it's just a variable (x) or a number (5), leave it alone
    if !SUT.iscall(expr_unwrapped)
        return expr
    end

    op = SUT.operation(expr_unwrapped)
    args = SUT.arguments(expr_unwrapped)

    # 2. The Magic: Intercepting the Differentials
    if op isa Differential
        vars = []
        curr = expr_unwrapped

        # Dig all the way down the nested rabbit hole and collect the variables
        while SUT.iscall(curr) && SUT.operation(curr) isa Differential
            push!(vars, SUT.operation(curr).x)
            curr = SUT.arguments(curr)[1]
        end

        # Join the variables into a single string (e.g., "x", "y" becomes "xy")
        var_str = join(string.(vars), "")

        # Create a temporary, fake function operator just for printing
        # This creates a callable symbol like D_xy
        display_op = SUT.Sym{SUT.FnType{Tuple,Real}}(Symbol("D_{$var_str}"))

        # Process whatever is inside the derivative, then wrap it in our fake function
        return wrap(display_op(Symbolics.unwrap(display_pde(curr))))
    end

    # 3. For Everything Else: (+, *, ^), rebuild the tree normally
    processed_args = map(a -> Symbolics.unwrap(display_pde(a)), args)
    return wrap(SUT.similarterm(expr_unwrapped, op, processed_args))
end

function display_pde(eq::Symbolics.Equation)
    return display_expr(eq.lhs) ~ display_expr(eq.rhs)
end

display_pde(expr) = display_expr(expr)
