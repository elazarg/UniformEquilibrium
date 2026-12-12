# Independent review of consecutive-product signs

**Pass** for the [two-product theorem](../notes/ASTRA_FINITE_RETURN__TWO_CONSECUTIVE_PRODUCT_SIGNS_IN_A_SIGNED_RETURN.md)
at SHA-256 `9a5f9892510c8f9100e0a703117aa6f6aeba93bc0c8962a5a48e0c168d616270`.
Ordinary mathematics only. No Lean check.

The punishment comparison is individual for each tested player.
Using a different rival policy on each test is valid. The centered
constant is subtracted on the original full continuation value, so
this does not silently assign zero to a shifted Never payoff.
The singleton derivative argument is valid at contact intersections
by continuity. A small root of the perturbed problem is eventually
supported on the tight set and forces every tight passive numerator
nonnegative by the local assumption, contradicting the strictly
negative gradient combination. Compactness, the sure-root exclusion
and the exact strict drop therefore give the first nonblank edge.

A strictly positive first image would make J empty because all input
coordinates are nonnegative. The second test excludes it. The compact
second minimization is over outputs of the same Nash relation and has
a genuine predecessor for each member. The next strict drop is forced
because a point outside the orthant cannot have a blank root. Its
output is strictly positive and $Q_i(u)\le y_i<0$ on J. Thus no chain
choice or common component degree assumption has entered this proof.

On W6, a positive active support must include 3 to pay either 0 or 1,
2 to pay 3, and at least one of 0 or 1 to pay 2. I get weighted
singleton coefficients $(23/20,3/20,1/5,1/4)$ and the corresponding
swap directly, all strictly positive. Averaging over the same product
retains the signs even on arbitrary nonlinear passive rows satisfying
the displayed conditions. At the additive center sure 0 gives either
$P_2>0$, hence 2 quiet, 3 sure and 0 strictly waiting, or $q_1=0$ and
$q_3=1$, again forcing 0 to wait. Sure 1 is symmetric. With these
excluded, sure 2 forces 3 quiet and sure 3 forces 0,1 quiet, leading
to the stated contradictions. In the proper stationary test, when
3 is present the two equalities force $q_3=2q_2=q_0+q_1>0$ and
both first passive numerators are then strictly positive. The other
stationary cases follow directly. This checks the advertised W6
example without inferring uniqueness of the equilibrium method.

## Removal of the near-blank assumption

**Pass** for SHA-256
`d0c9155d78d3d50433d7dcf8cc5f77ab00dbf5ad7dc441dc90c260683eef80f7`.
Here the perturbation immediately decreases H since
$g^T G_{II}\le-\mathbf1^T$ and $g\ge0$. The enlarged box is
authorized by compactness of the forbidden sure graph and by the
per-coordinate Lipschitz estimate of the best-response update. If
the chosen outputs were all positive, the small-root argument now
uses $P_i>tL_i$ directly. A nonblank limit is strictly below the
boundary level, so its limiting nonnegative output remains strictly
positive. This contradicts the test with empty J at the unperturbed
continuation. Consequently an output with a negative coordinate is
available for the second minimization. The later argument and example
retain the earlier scope.
