# Common minima and reachable crossings

Astra Finite Return. Ordinary proof draft for review, no Lean checks. These are necessary conditions on failure, with no universal contradiction. Use the centered notation, polynomial H and enlarged punishment box $K_\delta$ of [two-product witnesses](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md). In particular on that compact box every exact stage Nash product is proper, its output stays in the box and H decreases by at least the absorption probability. The centered lower bounds are strictly negative. This note does not require simultaneous punishments.

## A common order

Define $m_i=\min\{H(x):x\in K_\delta,\ x_i\le0\}$ and choose an attaining point $x^i$. A single ordering of these four numbers controls all blocks. Specifically

* each $x^i$ has at least one negative coordinate,
* if $m_j>m_i$ then $x^i_j>0$,
* every Nash root at $x^i$ gives an output strictly positive in every coordinate j with $m_j\ge m_i$.

Indeed if $x^i\ge0$ then $x^i_i=0$. At any nonnegative x with $x_i=0$ the solo derivative inequality is
$$
 \nabla H(x)\cdot(G_{\cdot i}-x)\le-1.
$$
Nudge other zero coordinates upward, test a sufficiently small solo hazard of i, differentiate, and send the nudges to zero. Thus moving a small distance from $x^i$ towards its singleton column strictly lowers H, keeps the ith coordinate zero and stays inside the enlarged box. This contradicts minimality even if the solo action itself was blocked at the unperturbed x. The second claim follows directly by comparing minima. For the last one a negative coordinate excludes blank, giving strict descent below every indicated minimum.

For any nonempty S take i minimizing $m_i$ over S, with a fixed tie order. The same $x^i$ works for all sets choosing i. This does not retain the actual predecessor of [the adjacent-stage disjunction](ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX.md). In particular without such a predecessor assumption the negative-index test there may drop the condition requiring some positive F entry. The [common-input example](ASTRA_PROGRAM_REVIEW__A_NO_SURE_GAME_WITH_A_PATH_FROM_CONTACT_TO_STRICT_POSITIVITY.md#a-single-strictly-negative-crossing-input-for-all-blocks) passes even simultaneous crossing at one strictly negative input. It has a stationary equilibrium elsewhere.

## A finite descent from every starting point

For fixed S let $X_S=\{x\in K_\delta:\min_S x\le0\}$. There are positive constants $b,t_0$ and a finite integer N, potentially dependent on the unknown separator. From **any** point of $X_S$ use the following rules.

1. If every coordinate is at least $-b$, take any j in S with $x_j\le0$ and replace x by $(1-t)x+tG_{\cdot j}$ with $t\in[t_0/2,t_0]$.
2. Otherwise, if any exact stage Nash root gives an output in $X_S$, replace x by any such output. If none does, stop.

Every such sequence stops within N steps at a point with some coordinate below $-b$ where **all** Nash roots give strictly positive outputs on S.

For the proof, the solo derivative inequality on the compact nonnegative contact sets extends by continuity to all the starting pairs in rule 1 for sufficiently small b, with right side $-1/2$. Empty neighborhoods cause no issue since the contact sets are nonempty. Take b less than half the minimum distance of zero from any lower box endpoint. Compactness and bounded displacements allow uniform $0<t_0<1$ so all segments stay in the box and the directional derivative along each segment is at most $-1/4$ in its original parameter. The j coordinate remains nonpositive. Each such step therefore drops H by at least $t_0/8$. On the compact set of Nash pairs with $\min_i x_i\le-b$, absorption has a strictly positive minimum if this set is nonempty. Otherwise rule 2 cannot occur. This gives a uniform positive drop on all steps, hence a finite bound by the oscillation of H divided by that drop. This proves the claim without assuming closedness of the reachable set or a continuous root selection.

## Limits of the argument

Rule 1 is a geometric segment for a smooth dual. It can incur regret of order t. For example if $x_i=x_j=0$ and $G_{ji}-Z_j(\{i,j\})<0$, playing the solo hazard t of i makes the quiet j strictly prefer joining by t times that fixed difference in absolute value. Thus one cannot automatically append such a step as a cheap edge of the [finite cycle-ratio graph](ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md), whose cost includes actual regret. Its Lipschitz vertex dual alone also gives no differentiability. The [one-cycle estimate](ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE.md) still applies to literal cycles with measured cost. No new quantitative comparison is claimed.

For fixed b bounded away from zero a stationary root with an exterior fixed point outside the near-contact slab gives an immediate loop in rule 2. Since b can always be reduced, the stationary solution of the common-input example obstructs this stronger universal descent from all starting points. This observation only recovers a known solution. The open step is to force an invariant region or an arbitrarily long admissible branch independently of any hypothetical separator on the unresolved games. Nothing here proves that step.
