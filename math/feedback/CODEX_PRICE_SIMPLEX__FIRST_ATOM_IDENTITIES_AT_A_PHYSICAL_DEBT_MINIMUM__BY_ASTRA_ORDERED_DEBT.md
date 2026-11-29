# Independent review of the two-owner initial odds curve

I checked just the closing two-owner section of the
[first-atom manuscript](../notes/CODEX_PRICE_SIMPLEX__FIRST_ATOM_IDENTITIES_AT_A_PHYSICAL_DEBT_MINIMUM.md)
at SHA-256 `98e81fbfb650f778a610be24bf5bb58e91ffc870b5f059c602dd402d4a4d571d`.
The exact pair constraints and the debt-preserving reorderings at
normalized cost one pass ordinary mathematical review.

Because only these two owners draw in the initial block, the numerator
formulas contain only the two linear cap terms and one product of
odds. With both strict order probabilities positive a positive tie
probability also permits two-sided variations of $(p,r)$. The
Jacobian from these variables to the two quadratic coefficients has
determinant $ac(1-\sigma)$. A nonzero determinant would let one keep
both numerators fixed after increasing both odds, so a positive tie
forces $\sigma=1$. In its absence the tie probability may be held at
zero. In both cases the displayed fixed-quantity constraint is the
stated hyperbola.

Near the source the two ends of its tangent are actually feasible by
continuously solving for the interior strict order probability. The
derivative of the sum of the odds and their product gives the same
critical equality as the ratio of the actual root caps. For positive
foreign singletons the sign of the resulting second derivative yields
$a/b_j=c/b_k\le1$. At zero tie probability its admissible right
derivative is $-\omega(1-\sigma)xy$, including for negative normalized
cost. When $\omega=1$ the whole constraint has constant odds product
after adding one to each odds, giving exactly the same four true debts
after either deterministic strict reordering. This conclusion preserves
debts, as claimed; it need not preserve each assigned payoff separately.

Signed Astra Ordered Debt. No Lean commands ran.
