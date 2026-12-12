# A W1 terminal hexagon requiring nonstationary play

On a full-dimensional open set in one strict W1 hexagon word, the signed game has a uniform-equilibrium payoff, stationary profiles have a positive terminal regret gap, sufficiently accurate profiles have all four first hazards bounded away from one, and the supportwise Low/Charge theorem fails its pair test. The positive conclusion uses the existing [protected-player theorem](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#a-protected-recipient-can-mix-to-secure-its-floor-on-an-all-positive-support). The construction settles a subregion, and no whole word or singleton class. This is ordinary mathematics.

## A table with linear passive comparisons

Use the printed W1 matrix and positive scales
$$
G=\begin{pmatrix}0&-1&-1&3\\-1&0&-1&2\\-1&2&0&-1\\-1&-1&2&0\end{pmatrix},
\qquad u=(3,1,1,1).
$$
Give each player original own singleton payoff one and add one to the following centered receipts at every nonempty exit. Each child $i=1,2,3$ receives zero whenever it participates. Player 0 receives zero at its singleton and $-4$ whenever it joins a rival. For each nonempty rival coalition $T$ set the passive receipt of player $i$ to
$$
Z_i(T)=\frac{\sum_{j\in T}G_{ij}u_j}{\prod_{j\in T}u_j}.
$$
All four passive singleton rows are exactly $G$. Player 0's passive receipts are at least $-2$.

For a hazard vector $q$, let $H_i$ be rival survival, $P_i$ the unconditional passive receipt on a nonblank rival exit, and $Q_i$ the immediate Quit offer. Set $x_i=q_i/(1-q_i+q_i/u_i)$. Expanding the product gives
$$
 P_i=\left(\prod_{j\ne i}(1-q_j+q_j/u_j)\right)(Gx)_i .
$$
In particular $P_0=-q_1-q_2+3q_3$, $Q_0=-4(1-H_0)$ and $Q_i=0$ for each child.

All seven joining signs for 0 are negative. For a child the sign of joining is the opposite of the sign of the numerator of its passive receipt. Its three rival singleton terms in that numerator are $-3,-1,2$. Every nonempty subsum is nonzero. In increasing coalition bitmask then increasing absent player order, all 28 bits of the [joining ledger](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md) are
`1110011101011001001110010010`. Its integer with the first bit least significant is `0x49c9ae7`. The terminal hexagon is $1\to13\to3\to23\to2\to12\to1$, where a single digit denotes a singleton. Indeed the child's gain from joining its negative donor is positive, the departing child's gain from leaving for its positive donor is positive, and the child's passive receipt against its two other children is $1$. Player 0 strictly loses by joining every nonempty child coalition.

## Stationary exclusion

If at least two hazards are positive, every player's rivals eventually quit even after unilateral replacement. Against the repeated row, Quit immediately pays $Q_i$ and Never pays $N_i=P_i/(1-H_i)$ in centered units. The prescribed payoff is a convex combination of these values, with strictly positive weight on Quit for $q_i>0$ and on Never for $q_i<1$. These two tests suffice because every pure deadline interpolates between the same endpoints.

When $q_0=0$, each active child needs $(Gx)_i\le0$. A two-child support violates this for the member who likes its mate. With three active children the sum of the three entries is $q_1+q_2+q_3>0$. If $q_0>0$, its active comparison requires $-4(1-H_0)\ge N_0\ge-2$. Thus every child hazard is at most $1/2$. Each child uses Wait and requires $(Gx)_i\ge0$. Each such inequality forces its unique positive donor to act because the term $-x_0$ is strictly negative. The three child comparisons now bind, giving
$$
 2q_3-q_2=2q_1-q_3=2q_2-q_1=x_0 .
$$
Their unique solution is $q_1=q_2=q_3=x_0$. This gives $P_0=x_0>0$, contradicting player 0's active comparison.

To see the positive gap, take a putative sequence of vanishing stationary regret and a convergent subsequence of its hazards. Limits with at least two positive components are excluded by continuity of the two tests. At any nonzero solo limit $j$, choose a child $i$ who dislikes singleton $j$. Such a child exists for each $j$. Child $i$ receives $G_{ij}=-1$ in the limit in centered units, since $j$ absorbs before all other clocks with probability tending to one. Child $i$ can quit immediately for zero. At an identically blank row an immediate singleton earns one in original units.

For a nonblank sequence tending to blank normalize $q/\sum_iq_i\to z$. The first exit is asymptotically a singleton with distribution $z$. If $z$ is a vertex the preceding hostile child earns $-1$ in the limit, with immediate Quit tending to zero. Otherwise each player faces positive rival hazard for all sufficiently late terms. Its assigned limit is $(Gz)_i$, its immediate offer tends to zero, and its Never offer tends to $(Gz)_i/(1-z_i)$. Thus $Gz\ge0$ and $z_i(Gz)_i=0$. With $z_0>0$, the previous three child inequalities force all children positive and then $z_1=z_2=z_3=z_0$, contradicting $(Gz)_0=0$. With $z_0=0$, a singleton child support violates a quiet child's inequality, two children violate an active comparison, and the full child support has strictly positive sum of its three comparisons. This exhausts limits and gives the claimed gap.

## Sure openings with arbitrary behavioral tails

Suppose terminal regrets tend to zero and the first hazards converge to a row with some sure owner. In the centered comparisons below perpetual play gives $-1$, since the original own levels are one. Whenever a child faces a sure rival, its two first-action offers converge to $0$ and $P_i$. Hence an active child requires $P_i\le0$ and a child using Wait requires $P_i\ge0$. If a child is itself the only sure owner, its active comparison still requires $P_i\le0$, since it can refuse and quit on the following date after a blank for centered zero against every rival coalition. These conclusions also follow for approximate profiles by conditioning the comparison on the first action with positive limiting probability. The one-step deviations have bounded payoffs.

If player 0 is active, its prescribed first-action Quit must do at least as well as first Wait followed by Never. This replacement guarantees at least $-2$ in centered units, including on perpetual play. Consequently $1-H_0\le1/2$ and every child hazard is at most $1/2$. The only possible sure owner is then 0. Its three children all use Wait, so the three inequalities $(Gx)_i\ge0$ force all three to act, and indifference again gives each child hazard $x_0=3$, impossible. If 0 is quiet, a sure child is present. Two active children or three violate their active comparisons as in the stationary argument. With a single active child another child strictly prefers to join. Compactness therefore gives numbers $e,h>0$ such that every profile of terminal regret at most $e$ has every first hazard at most $1-h$. A uniform finite-average approximate profile obeys the terminal regret bound by taking horizons to infinity against each fixed replacement.

## An open protected-player subregion beyond Low/Charge

The positive stationary gap and the two-constant opening exclusion persist under small perturbations of all original rewards: at each fixed profile each unilateral regret changes by at most twice the sup-norm reward change. The strict singleton and joining signs persist. Choose $\delta>0$ sufficiently small. Keep passive rewards and all singleton rewards fixed. At nonsingleton participations retain player 0's awards, give player 3 the value $-\delta^2$, give player 2 the value $+\delta^2$, and give player 1 the value $-\delta^2$, except give players 1 and 2 both the value $+\delta$ at $12$.

Pair $12$ is now mutually positive with opposite joining signs. Consequently the Low/Charge pair premise fails. Mark player 2. Her forced Quit payoff is always nonnegative. She is the losing joiner at the sole mutually positive pair, since $G_{21}=2$. Every support of three or four includes 0 or 3, each with nonpositive forced Quit payoff. These are exactly the protected-player hypotheses, giving zero native absorbing regret and a signed uniform-equilibrium payoff. The strict nonsingleton signs implementing these hypotheses persist on an open neighborhood, also if singleton levels vary by a sufficiently small amount. The neighborhood stays in the hard W1 matrix region since the printed calibration is interior (alternatively the positive stationary and collision conditions can be tracked separately). No explicit equilibrium calendar is asserted by this application of the existence theorem.

## A direct calendar beyond the protected-player test

In the preceding perturbed game, additionally give all three children centered reward $+\delta$ on the core triple $123$. All other entries stay as before. Take $\delta>0$ sufficiently small to preserve both behavioral gaps and the joining word. Each child has strictly positive forced-Quit payoff on the child support sufficiently close to the sure triple. Each also strictly wants to join one of the other children's singletons. Therefore on this support neither the Low option nor the designated strict-leaver option of the protected-player theorem can hold, for any choice of marked players. The opposed $12$ pair still violates the pair premises of both [Low/Charge](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md) and [negative orientation](../exports/SUPPORTWISE_NEGATIVE_ORIENTATION_UNIFORM_EQUILIBRIUM.md).

Repeat the three solo phases $1,2,3$ in this order. Each has aggregate hazard $1/2$ by its named child. Player 0 always waits. For child $i$ the native prescribed values at its own phase, at the next phase and at the last phase in cyclic order are $0,0,1$. These values follow from the three Wait recursions since its next donor pays $-1$ and its last pays $2$. At its own phase the two personal actions are indifferent. The outsider's prescribed values at phases $1,2,3$ are $-3/7,1/7,9/7$ by its own three Wait recursions. The original target at the start is $(4/7,1,2,1)$.

Let $y$ be the probability mass already assigned within a phase, measured from its start, and $d$ the probability mass of the next step, so its actual hazard is $d/(1-y)$. A quiet player with starting value $v$, singleton receipt $g$ from this phase's mover and participating pair receipt $J$ has unnormalized assigned value $v-gy$ at the step. Its Quit offer in those units is $Jd$. The mover remains indifferent to its own Quit throughout the phase. These are the usual [cyclic triple phase subdivision comparisons](../revisit/CYCLIC_TRIPLE_PHASE_SUBDIVISION_UNIFORM_EQUILIBRIUM.md).

* Leave phase 1 as one date. The three quiet players $0,2,3$ have values $-3/7,1,0$ and respective offers $-2,\delta/2,-\delta^2/2$.
* Subdivide the entire probability-mass interval $[0,1/2]$ in phase 2 into $N$ equal steps. The three quiet players have nonnegative $v-gy$ throughout the interval: player 0 starts at $1/7$ and increases, player 1 starts at zero and increases, and player 3 decreases from one to zero. Their normalized excess Quit offer is $O(1/N)$.
* In phase 3 subdivide $[0,1/4]$ into $N$ equal steps and place its remaining probability mass $1/4$ on the final date. On the finely divided portion the quiet players $0,2,1$ have unnormalized values $9/7-3y,y,1-2y$, all nonnegative. At the final step these values are $15/28,1/4,1/2$ and the respective offers are $-1,\delta^2/4,-\delta^2/4$.

The one-date unilateral excess is $O(1/N)$ even after dividing by remaining phase reach, which is at least $1/2$. To test any deterministic deadline, the player can be treated as waiting until that date. Every earlier prescribed mixing date was an indifference and other earlier actions were Wait, so the gain is at most the one-date excess multiplied by rival survival. Never gives zero gain by the same indifferences and geometric rival absorption. Independent behavioral replacements are mixtures of these pure deadlines. The aggregate honest first-exit law, hence the displayed target, is identical for every $N$. Each period after deleting one clock has survival at most $1/4$. For fixed $N$ the finite-horizon average error thus vanishes uniformly over all unilateral replacements. These calendars give an original signed uniform equilibrium. Their use of finitely many solo dates at each accuracy permits positive one-date guards where an exact three-date calendar would fail.

This construction is open in the singleton data as well. With positive child gain $b_i=G_{i,i+2}$ and loss $a_i=-G_{i,i+1}$, solve for the three aggregate hazards $h_i$ by imposing $h_{i+2}=(a_i/b_i)h_{i+1}/(1-h_{i+1})$, with cyclic indices on the children. In reciprocal variables this is the affine system $1/h_{i+2}=(b_i/a_i)(1/h_{i+1}-1)$. Its composition slope is 8 at the printed game, so the solution varies continuously there and stays interior. The child contact values at its own and adverse-donor phases stay exactly zero, and its favorable-donor value is positive. At phase 1 the quiet adverse child's joining offer is strictly negative. Split phase 2 fully as before and take half the aggregate phase-3 mass as its last step. The strict step and outsider inequalities persist by continuity, and the child sign guards on the fine pieces follow from the two exact contacts. Therefore a full-dimensional neighborhood retains this dynamic producer, both exclusions, and failure of every marked choice. The previous W1 omission example is on another reward table with the same singleton matrix and joining word.

For the printed matrix the maximal test over all subdivisions of these same three phases is the following direct specialization of the cited cyclic theorem, with $J_{ij}=Z_i(ij)$:
$$
 J_{01}\le-6/7,\qquad J_{31}\le0,\qquad (6/7)J_{21}\le-2J_{01},
 \qquad J_{13}\le2,\qquad J_{03}\le18/7-(3/7)\max(J_{23},0).
$$
Indeed, in the cyclic theorem's units the outsider's phase-start values are $-6/7,2/7,18/7$ and its end values are $1/7,9/7,-3/7$. Only the first and last phases need tests. These inequalities involve six ordered pair entries and leave 38 higher receipts independent and arbitrary. Every receipt on a coalition of size at least three is invisible under both the prescribed calendar and every unilateral replacement. Passive pair receipts and off-calendar joining entries have no effect on the incentives being tested. For arbitrary original own levels $s$ at the same centered table, the signed target is $s+(-3/7,0,1,0)$, since every replacement still absorbs.

The three-solo producer, including its necessity for these subdivisions, was already proved in the cited cyclic theorem. The contribution here is its identification on a strict terminal-hexagon word where arbitrary stationary approximations and sure openings have positive gaps and the protected-player criterion fails. The [sharp forward four-owner W1 criterion and increasing-pair criterion](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md) do not cover this calibration: the forward criterion would require $J_{10}\le-1$, whereas $J_{10}=-\delta^2$; the increasing-pair criterion requires $J_{01}>0$, whereas $J_{01}=-4$. Other strategy families in that paper have not been exhausted.
