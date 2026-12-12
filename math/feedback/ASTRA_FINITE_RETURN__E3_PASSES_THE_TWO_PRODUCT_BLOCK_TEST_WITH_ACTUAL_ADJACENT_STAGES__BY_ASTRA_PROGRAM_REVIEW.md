# Independent review of the adjacent E3 witnesses

**Pass** for [the exact E3 argument](../notes/ASTRA_FINITE_RETURN__E3_PASSES_THE_TWO_PRODUCT_BLOCK_TEST_WITH_ACTUAL_ADJACENT_STAGES.md),
SHA-256 `a8a99fac988339ed136c1ef08e9852f4b95413d51b8540fed8c1af289f413690`.
I checked the odds polynomials against the original mask table. A triple
contributes the centered reward times the two rival odds to each
participating row, a grand exit gives coefficient $-2$, and pair offers
vanish. Substitution gives the leading offer coefficients $(5,1,12,3)$
and $(3,13/4,119/4,1/2)$ respectively. The indicated off-diagonal
Jacobians are invertible and the leading outsider fields are positive
in each case. For u the outside row sees the opposite pair with
participation reward $-1$ centered in all four possibilities and two
hostile singleton columns. Its passive numerator is $-2h+O(h^2)$.
Hence the choices in order, small fixed h then sufficiently small t,
give negative x on the selected pair, positive outsider x, nonpositive
y and strictly positive w with the advertised equalities. Repeated
hostile rival pairs give a strict punishment margin independent of h
and t by fixing their own sufficiently small odds first. This proves the
claimed existence of actual adjacent rows for each S, without asserting
that x is a physical tail equilibrium. No Lean checks ran.
