# An unbounded-period obstruction for two joining prices

On every hard W1 and W4 singleton matrix there is a ray of opposite joining prices, with all other higher rewards fixed, on which **every nonblank exact periodic equilibrium has total quitting hazard per period bounded below by a fixed positive constant** for all sufficiently large prices. Each calendar may use any finite number of dates and may split each player's mass arbitrarily among them. The statement concerns the sum over all players and dates in the period. It allows long periods with small individual hazards but appreciable total hazard. It also allows nonperiodic equilibria and approximate equilibria. It identifies a barrier to patching the [two-date price sectors](ASTRA_RESPONDER_SELECTION__TWO_JOINING_PRICES_ON_SEPARATE_DATES.md); it gives no original UE classification. This is an ordinary mathematical proof pending independent review.

Use the census labels. On W4 set $(h,j,k,o)=(0,1,3,2)$ and on W1 set $(h,j,k,o)=(1,3,2,0)$. In both cases
$$
 G_{jh}<0<G_{jk},\qquad G_{kh}>0>G_{kj},\qquad G_{jo}<0,\quad G_{ko}<0.
$$
Write $r=-G_{kh}/G_{kj}>0$ and $t=-G_{jh}/G_{jk}>0$. Normalize the pivot mass to one. The proper complementary triple over it has follower masses $r,t$, zero outsider mass, a strictly positive pivot row and strictly positive outsider slack. This is the triple checked in the [two-date proof](ASTRA_RESPONDER_SELECTION__TWO_JOINING_PRICES_ON_SEPARATE_DATES.md), with the two followers exchanged on W1. The full normalized column $n=(G^{-1}e_h)/(G^{-1})_{hh}>0$ has strictly negative pivot row and zero rows elsewhere by the [inverse-column census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). Put $r'=n_j$ and $t'=n_k$. The $j,k$ row equalities give
$$
 t'=t-n_o G_{jo}/G_{jk}>t,\qquad r'=r-n_o G_{ko}/G_{kj}<r.
$$
Choose any $r'/t'<\lambda<r/t$.

Take original own levels all one. Subtract them on all nonempty exits to specify the table in centered units. In row $h$ put $J_{hj}=-M$, $J_{hk}=\lambda M$ for $M>0$ and set every other higher entry in that row to zero. For each follower $i=j,k$ set every participating entry to zero and set every passive nonsingleton entry to the sum of that row's singleton rewards over the exiting coalition. All outsider higher entries may be fixed arbitrarily. Thus only the two specified prices vary along the ray.

## Period totals and all phasewise stopping responses

Suppose there are $M\to\infty$ and nonblank exact equilibria on finite periods of lengths $N$ with $s=\sum_{d,i}q_i^d\to0$. Each hazard in the period is proper for large indices. All phases are materially reached within each fixed repeated calendar. At any phase where a player has an acting rival somewhere in the period, Never attains its full cap. Indeed Wait is used with positive probability at every phase and hence its continuation is optimal; iterating the equality leaves a remainder bounded by geometric rival survival through whole periods. Whenever the player also acts, immediate Quit has the same value as Never. The original row translation preserves all these offers since opponents eventually absorb upon any replacement.

Let $s_m=\sum_d q_m^d$, pass to $s_m/s\to x_m$, and rotate a period to start at any chosen date. Its unconditional passive payoff for any row with fixed passive rewards is $\sum_m G_{im}s_m+O(s^2)$. Indeed to first order there is just one rival action across the period; the pairwise union error is bounded uniformly by $s^2$, independently of the length and starting phase. Rival absorption probability is $\sum_{m\ne i}s_m+O(s^2)$. The first-date centered Quit offers for the three nonpivot rows are $O(s)$ uniformly. Thus the nonpivot rows of $Gx$ are nonnegative, and equal zero where their own limiting mass is positive. For positivity use Never at least as good as immediate Quit and multiply by the one-period rival absorption probability. For equality take a phase with positive own hazard. If a player literally has no acting rivals, its passive numerator and rival absorption probability are both zero and the same limiting inequality holds directly.

The following checks exhaust these three nonpivot comparisons, without imposing any condition on the pivot's price-dependent Quit values. On W4 with $x_h=0$ the child row 3 is negative on 1 and 2, forcing both zero; row 2 is negative on 3. On W1 with $x_h=0$ the child row 2 is negative on 0 and 3, forcing both zero; row 0 is negative on 2. Thus $x_h>0$. On W4, rows 1 and 2 are both negative on 0 and have respectively 3 and 1 as their sole positive donor among the other players. They force $x_3,x_1>0$. On W1, rows 0 and 3 are both negative on 1 and have respectively 3 and 2 as their sole positive donor. Thus $x_j,x_k>0$ in each case. If $x_o=0$ this is the triple above by its two row equalities; otherwise it is the full normalized direction $n$, since all three other rows vanish. Both directions have at least three positive normalized coordinates.

For the pivot the centered Never payoff from **every** phase therefore tends uniformly to $(Gx)_h/(1-x_h)$, by the same rotated-period passive expansion. The passive row is fixed; only its participating entries carry unbounded prices. This limit is strictly positive on the triple and strictly negative on the full branch.

## The two branches

On the positive triple, the outsider's Never payoff converges uniformly to its strictly positive outsider slack divided by its rival mass, while every immediate Quit offer is $O(s)$. Consequently the outsider is exactly quiet at every date of every sufficiently late calendar on this subsequence.

At a date where $j$ acts, its centered immediate Quit is zero. Waiting one date and then quitting assures centered zero after a blank. Its current passive offer therefore cannot be positive. By the additive choice of its passive row, this offer is exactly $G_{jh}q_h+G_{jk}q_k$, giving $q_k\le t q_h$. At a date where $k$ acts the same reasoning gives $q_j\ge r q_h$. In particular, on any date where both $h$ and $k$ act we have $q_j>0$ and hence $q_k\le(t/r)q_j$.

On a pivot date with $q_k=0$ its Quit offer is $-M q_j\le0$. On any other pivot date it is
$$
 M[-q_j(1-q_k)+\lambda(1-q_j)q_k]
 \le M q_j[-1+s+\lambda t/r]\le0
$$
for small $s$. Every used pivot date contradicts the strictly positive Never value at that very phase. This comparison does not use a lower bound on the fraction of the period's mass on any one date.

On the full branch, the pivot's Quit offer on every date is
$$
 M(1-q_o)[-q_j(1-q_k)+\lambda(1-q_j)q_k].
$$
Summing over the period and dividing by $Ms$ gives $-x_j+\lambda x_k+O(s)+o(1)>0$ for large indices, by the full-branch ratio. Thus some date has a strictly positive immediate offer, contradicting the strictly negative Never value at that phase. Geometric rival absorption within each calendar justifies the same signed-level comparisons on both branches.

This contradicts every proposed sequence $M\to\infty$, $s\to0$, proving the common positive lower bound on period exposure. The argument uses exact best responses, including the freedom to wait once then quit at a selected conditional date. An absolute initial regret bound for approximate play does not automatically enforce that test at rarely reached phases. Whether a calendar with positive total exposure or a different strategy produces equilibrium for all completions on either sign class remains open. The semantic endpoint checked in the source was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean build was run.
