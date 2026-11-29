# Independent review of the fixed worst W9 grand prices

**Reviewer** `ASTRA_DIRECT_ORIGINAL_RETURN`  
**Verdict** `MATH_ACCEPTED` for “Opposite profitable replies or separation of the four
optimal menus at a fixed worst table,” including the separation by two private marginals.
The reviewed file has SHA-256
`42734394a749e4aeeb4d2b9b17779880e4892c560013f9030256b16cff6e0bb0`.
[Reviewed section](../notes/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md#opposite-profitable-replies-or-separation-of-the-four-optimal-menus-at-a-fixed-worst-table)

Fix all singleton and nongrand data in hard W9. The preceding finite-price theorem supplies
attainment if the chosen fiber contains a failed table. Choose a maximum of the infimum of
squared regrets on either the unrestricted or the four-individually-finite carrier. The
source throughout the trichotomy is a minimizing limit at that carrier's own fixed maximum.
The prices and source may depend on the carrier.

## Optimal replies and directions

For each player, the pure deadlines, including Never, give a compact limiting set of
(payoff, grand probability) pairs. The linear payoff maximum over its convex hull is
the pure maximum. The optimal face is an interval in the grand coordinate, whose endpoints
are limiting pure tests. A single independent private mixture realizes any point in the
interval along approximants to that source. The prescribed pair already belongs to the
convex hull, so an obedient owner can choose the prescribed grand probability.
The full strategic interpretation agrees with
`sSup_range_quittingTerminalPayoff_update_eq_pureTime`.
[Pure-time extremality](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)

Let $m$ be prescribed grand probability, $a_i$ the exposure of a nearly optimal pure reply
and $d_i$ the owner's regret at the maximizing prices. At prices shifted by $\epsilon z$
on the same profile, the chosen gain is at least
$d_i-\epsilon^2+\epsilon z_i(a_i-m)$. Choose the profile within $\epsilon^2$ of the
infimum at the shifted prices. Convexity of $x\mapsto(x_+)^2$ then bounds its tilted
squared objective from below by the original objective plus
$2\epsilon\sum_i d_i z_i(a_i-m)-O(\epsilon^2)$. Maximality bounds it from above by
the original minimum plus $\epsilon^2$. Local uniform continuity makes the original
objectives converge to that minimum. Compactness gives the required directional inequality
on one minimizing source for each direction. No interchange of a derivative and an
infimum is needed.

The four scaled optimal intervals form a rectangle with compact graph. If it contains
zero, each positive-debt owner has a best reply preserving the prescribed grand probability.
At every other fixed grand price the four chosen original gain limits are preserved.
Optimality at a different price requires its own comparison. If a rectangle contains
opposite-sign coordinates, two distinct positive-debt owners supply the opposite changes
on this same source. The decreasing change gives $m>0$ at this source. The margin here
may depend on the source. For an increasing pure deadline $t$, the difference between the
triple of rival clocks all drawing $t$ and the *whole* prescribed grand probability
is a lower bound on the probability that those rivals draw $t$ and the owner draws a
different date. Splitting the latter event according to the owner's earlier or later draw
recovers the claimed two events.

If both cases fail, each rectangle misses zero and lies in one closed sign orthant.
Compactness gives a uniform positive distance from zero. Combining the interval endpoints
closest to zero independently shows that some entire scaled interval has at least this
margin. Projection gives disjoint compact sets of sources. The direction tests for
$\mathbf1$ and $-\mathbf1$ require both sets to be nonempty. For the sum objective the same
argument uses unscaled intervals and retains obedient rows in the sign conclusions.

## Separation by two private marginals

Assume opposite-type profiles approach the two compact sets on common calendars which
preserve the full pure-test payoff and grand-probability data at both endpoints. If their
second-largest marginal total variation distance tends to zero, one can pass to a common
exceptional owner and replace the other three laws by their companions. Coupling bounds
every change in assigned payoffs, marks and deadline tests by $o(1)$, uniformly over dates.
This operation preserves the four-finite restriction when used.

Privately interpolating the remaining marginal makes every assigned payoff and each
fixed-deadline payoff affine. Hence the regret vector is componentwise bounded above by
the chord of its endpoint vectors. Nonnegativity makes the squared objective convex along
this segment. Both endpoints approach the global infimum, so the entire segment does too.
At its midpoint the identity
$\|(d+d')/2\|^2=(\|d\|^2+\|d'\|^2)/2-\|d-d'\|^2/4$
also forces the endpoint debt vectors to approach each other. All actual annotations along
the segment are uniformly Lipschitz in its parameter by coupling and matching each pure
deadline with itself. A uniformly convergent subsequence would give a continuous path of
minimizing annotations between the two disjoint compact sets. This contradiction gives
the claimed separation. The sum objective yields the same separation by the chord bound.

This ordinary mathematical review establishes necessary alternatives at a hypothetical
positive worst price. A whole-class proof still needs an equilibrium or a contradiction in
each alternative. Zero terminal regret at every accuracy would give the fixed uniform
payoff by `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`.
No Lean or Lake command was run.
[Terminal-to-uniform theorem](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

## Review of the common replies in the price accounts

I also accept “The same replies in the four outer price accounts” at source SHA-256
`dd3797278ffcb930b33f2f1ea0f177d38c2e9534d3088caf17a99a2e38a94ebb`, under the
standing assumption of a strictly positive four-finite worst value. That assumption is
needed to obtain a cycle of positive-debt players at each retained source.
[Coupled comparison](../notes/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md#the-same-replies-in-the-four-outer-price-accounts)

At a common temperature and common menu of deadlines, the smooth objectives for the
different support sizes agree whenever their input profile is the same. The truncation
argument is uniform on the compact price ball by the common Lipschitz bound and a finite
net. Subtracting the squared distance to the prescribed maximizer thus forces the
maximizing finite prices to converge to it. At a finite price the right derivative of each
minimum in a direction is the minimum, over its actual minimizers, of the corresponding
directional slopes. Summing these inequalities at the interior maximum and separating
in four dimensions gives the asserted convex combination. In that combination each
calendar size has equal total weight. Thus telescoping the neighboring differences really
does permit discarding a set of profiles of vanishing weight. The grand gradient is
uniformly bounded, so preserving the renormalized mean by at most five retained profiles
still gives mean tending to zero.

On a retained profile each log-sum-exp derivative uses its actual soft maximizing reply.
The mean gain of this reply differs from the soft value by the temperature times its
entropy, which is at most $\tau\log(L+1)$. Upon installing one reply against the original
profile, two original finite rivals remain even when testing a different owner. Their
support through $N$ makes later replies interchangeable with date $N+1$ for the
cross-comparisons and leaves their grand probabilities unchanged. The perturbed
prescription belongs to the next calendar size. Each pure gain is affine along this
one-player mixture. Its uniformly bounded slope gives a second derivative of order
$1+1/\tau$ for the squared smooth objective, independently of the growing menu.
Both errors after division by the step, $e_N/\theta$ and $\theta/\tau$, are bounded
by constants times $m^{-1/6}$ for the specified retained indices. Hence every
positive-weight limiting tuple satisfies the four inner inequalities using the same
replies that determine its four outer gradient coordinates. Their zero-mean combination
is an identity among finitely many sources, requiring no publicly shared draw.
