# Two rival orders bound continuation payoffs at the same opening

**Ordinary mathematics.** The source reduction and the entire half-plane proof have an [independent review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_FIN4_PHYSICAL_SPLICE.md). The second table’s sure-opening exclusion has a [separate review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_HEXAGON_INDEPENDENT.md). On the first two calibrations [explicit periodic schedules](CODEX_ROOT__FOUR_SOLO_DATES_ON_THE_SECOND_W13_PRICE_PLANE.md) cover their entire passive price planes. The [third calibration and the all-hard W13 construction](#a-joint-date-and-two-solo-dates-at-every-hard-w13-magnitude) cover that plane with a compulsory simultaneous exit at positive own levels. The four END payoffs of the actual child at a funded first opening satisfy a coupled finite reward test. On the printed W13 singleton matrix, this proves existence of a signed uniform-equilibrium payoff throughout the half-plane where two passive rewards at coalition 23 sum to at most −7/2, with all other higher passive rewards of players 2 and 3 unrestricted and under the participation and observer hypotheses below. One interior completion in residual word 128122122 fails the four individual support admissions checked below. This does not settle every magnitude of the word.

## The coupled test on the original table

Center each nonempty coalition reward by the recipient's own singleton, writing the result as $Z_i(T)$, and keep the perpetual reward zero in these native coordinates. For four independent hazards $q$ let $Q_i$ be the native payoff from quitting now, $P_i$ the unconditioned native contribution on nonempty rival exits when waiting, and $H_i=\prod_{k\ne i}(1-q_k)$. For a deterministic four-clock vector of dates or Never, delete each owner $i$ in turn and write $e_i$ for its native passive receipt at the first nonempty rival cohort, zero if all three rivals choose Never. Write $E$ for the finite set of resulting four-vectors. It suffices to use dates 1 through 4 and Never, since ranks and ties determine every receipt. In the all-Never case $e=0$.

If a signed table fails, some proper independent opening with at least two active hazards and at least two strictly positive $Q_i$ admits a single $b\in\operatorname{conv}(E)$ satisfying
$$
                   P_i+H_i b_i>0,\qquad P_i+H_i b_i\ge Q_i
                   \qquad(i=0,1,2,3).                              \tag{1}
$$
Thus excluding this finite real-algebraic system proves existence for the original signed table, with a fixed payoff before accuracy. One may choose a different separating nonnegative linear functional of the four coordinates at each opening. Equivalently, write $L_i=(\max(0,Q_i)-P_i)/H_i$. Any feasible row must have $w\cdot L\le\max_{e\in E}w\cdot e$ for every $w\ge0$, with strict inequality whenever $w$ gives positive weight to a row with $Q_i\le0$. The strict assertion follows directly from (1). We use only necessity of these inequalities.

For the source, take the first substantial physical date after vanishing prior exposure in the [price-selected all-END proof](SAME_TABLE_ESCAPE__RIVAL_CAP_TIES_AT_EVERY_FUNDED_MARK.md#finite-rival-deadlines-against-end-in-every-singleton-class). All four root caps exceed their physical own levels. Each equals its late finite offer in the limit, the first row is proper, and at least two native immediate offers there are strictly positive. Waiting through and optimizing gives a root advantage over END at least rival survival times the actual child's advantage over END. Rival survival stays above the positive limiting joint Never floor, so cap and END also coincide in the child. The physical finite rewards have form $s+\theta_i Z_i$ after the allowed positive row scaling, with one constant physical singleton $s>0$. Late finite replies collect their translation even when all rivals are Never, and their native component in that event is zero. Consequently the full root END in original native coordinates is precisely the limit of $P_i+H_i b_i$ with $b_i$ the child's native deleted END. The root cap dominates immediate Quit. This proves both comparisons in (1).

For each actual approximant start all four conditional private clocks immediately after the chosen physical row by conditioning each on its own survival. These conditional laws exist, and independence gives one product law on the four clocks. Deleting any owner from this common draw has exactly that owner's remaining rival distribution. A realization contributes one vector of $E$, even where removing a unique first quitter exposes a later coalition. Thus the child vector belongs to the convex hull, which is compact and contains every limit. This uses the actual conditional calendars before passage to limits. The convexification only relaxes a necessary condition. The [earlier finite common-tail representation](CODEX_ROOT__INDEPENDENT_TAILS_AT_THE_FIRST_POSITIVE_OPENING.md) also explains why convexification can lose independent-clock constraints. Its three loser bonuses and finite pivot use a different source. The related Research declarations inspected were `exists_uniformPayoff_of_positiveQuit_beats_wait_upper` and `exists_uniformPayoff_of_three_positiveQuit_tests` in [SourcePreservingCompletionConsumers.lean](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean). The all-END source used here is ordinary mathematics.

## An unbounded W13 passive price half-plane

Use the printed W13 centered singleton matrix
$$
G=\begin{pmatrix}0&-1&-1&2\\-1&0&2&-1\\-2&1&0&1\\1&1&-1&0\end{pmatrix}.
$$
The own singleton levels of the original game are arbitrary. Only rows 0 and 1 of this matrix enter the proof. In each of those two rows bound every passive nonsingleton receipt by $-1$, except the passive receipt $u_i=Z_i(23)$. Suppose
$$
                                  u_0+u_1\le-7/2 .                     \tag{2}
$$
All higher passive receipts of owners 2 and 3 are arbitrary. Put $c=19/20$. The sole hypothesis on the participating entries is that whenever at least two immediate native Quit offers at a proper product are positive, the odds $x=q_2/(1-q_2)$ and $y=q_3/(1-q_3)$ both exceed $c$.

Here are sufficient componentwise inequalities for this implication. For $i=0,1$ allow at most 1 for joining the rival set 23, require at most $-c$ for joining either 2 or 3 alone, and require nonpositive participation at every remaining nonempty rival set. Then $Q_i>0$ implies $xy>c(x+y)$, hence $x,y>c$. For $i=2,3$ let $j$ be the other of this pair. Require a nonpositive receipt for joining $j$ alone. For every nonempty subset $V$ of 01 require $Z_i(V+i)\le-c$ and $Z_i(V+j+i)\le1$. In odds coordinates the unnormalized Quit offer is bounded above by $(z_j-c)\sum_{\emptyset\ne V\subseteq01}z_V$, so its positivity implies $z_j>c$. Thus any two positive offers force both odds bounds. All inequalities permit finite signed receipts.

With $u_0,u_1\le0$, deterministic deletion draws satisfy $e_0+e_1\le1$. Indeed, absent a positive receipt, both scores are nonpositive. The only positive receipt for 0 is its 2 from a rival singleton 3. That event forces clock 3 strictly before 2 and 1, so the rivals of player 1 have a finite first cohort which cannot be 2 or 23. Its score is at most $-1$. The same reasoning with 2,3 and 0,1 interchanged handles the only positive receipt for 1. This includes all possible ties involving the deleted owner's own clock. Thus $b_0+b_1\le1$. In odds coordinates,
$$
 P_0/H_0+P_1/H_1\le x+y+(u_0+u_1)xy.
$$
Terms containing the other observer are nonpositive. At $x,y>c$ the right side plus 1 is negative, since $1+2c-(7/2)c^2<0$ and both partial derivatives $1-(7/2)y,1-(7/2)x$ are negative. This contradicts the sum of the two strictly positive normalized root ENDs in (1).

If one $u_i>0$, the other is at most $-7/2$. In that latter row every passive receipt is at most 2. If it is row 0, its normalized root END is at most
$$
                       2-x+2y-(7/2)xy .
$$
Both partial derivatives are negative at $x,y\ge c$, and its value at $(c,c)$ is $2+c-(7/2)c^2<0$. For row 1 exchange $x$ and $y$. This excludes the whole remaining half-plane, including unrestricted positive individual prices. The two margins and the odds thresholds also allow sufficiently small perturbations of the displayed singleton matrix and of the numeric upper bounds, after choosing interior table entries or slightly relaxing the constants.

## A strict completion on a residual W13 word

The entries are exact terminating decimals in coalition mask order 1 through 15, with bit $2^i$ assigned to player $i$. Use any original own singleton levels.

| $i$ |1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|0|−1|−.125|−1|−.96|−8|−4|2|−.96|−2.25|−.125|−1.75|1|−2.25|−4|
|1|−1|0|−4|2|−1.125|−1.04|−.125|−1|−2.25|−.96|−10|−1.75|−8|1|−4|
|2|−2|1|−.25|0|−1.02|−1.02|−1.02|1|9|9|−3|−.00001|1|1|1|
|3|1|1|9|−1|−3|−3|−3|0|−.96|−.96|−.96|−.00001|.98|.98|.98|

At $z=(.001,.001,1.1,1.1)$, the four unnormalized Quit offers $Q_i/H_i$ are $(-.9115025,-1.0099775,.00014908,.000225118)$. The passive contributions $P_i/H_i$ are $(-1.0324975,-1.0318925,1.11879645,-1.1045943)$. The four independent passive maxima are $(2,2,9,9)$, so each individual child upper bound admits a strictly positive root cap above the Quit offer. Both positive offers fail the positive-Quit-beats-Wait test at the same full-support product. Whichever one recipient is omitted, some other positive offer still fails that comparison. The two observer lower bounds in (1) sum to more than 2, contradicting the common-child bound 1.

At $z=(.001,.001,4,4)$ all four $Q_i/H_i$ are positive, respectively $8.239375,7.8915,.00592298,.00588296$. The full-support Charge test fails on $T=012$ because row 3's grand joining difference is $.98-(-3)>0$. For the full-support Orientation test write $\Phi_i=\sum_{S\ne\emptyset} [Z_i(S+i)-Z_i(S)]z_S$ over rival subsets and differentiate the monomials. At the same odds, $15999<\det D\Phi<16000$. Hence neither Low, Charge, nor negative Orientation covers the full support. No recipient can be protected by $\max(Q_i,P_i)\ge0$ at every rival product: the pure rival singletons $1,0,0,2$ for owners $0,1,2,3$ respectively make both scores negative. [Supportwise tests](../exports/SUPPORTWISE_NEGATIVE_ORIENTATION_UNIFORM_EQUILIBRIUM.md) · [Protected recipient comparison](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#a-protected-recipient-can-mix-to-secure-its-floor-on-an-all-positive-support)

The word counts signs of strictly positive joining differences in the [ledger order](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md). The coupled test concerns equilibrium existence for these magnitudes. It does not decide whether a stationary equilibrium exists here or cover other original tables at this word.

## A second W13 table where every sure opening fails

The following centered table uses word **264379530**. It satisfies the same half-plane proof. For the exclusion of sure openings choose original own singleton levels one.

| $i$ |1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|0|−1|−.125|−1|−1.04|−2.25|−10|2|−1.04|−1.125|−4|−1.75|1|−2.25|−.125|
|1|−1|0|−10|2|−8|−1.04|−.125|−1|−2.25|−.96|−10|−1.75|−1.125|1|−.125|
|2|−2|1|−.25|0|−.96|−.96|−.96|1|9|−.25|−.25|−.00001|.98|.98|1|
|3|1|1|−3|−1|−.25|3|9|0|−.96|−.96|−.96|−.00001|.98|1|1|

At the same two products as in the preceding table, the individual cap maxima admit all four lower bounds, the same two strictly positive offers simultaneously fail the individual Wait-upper test, and all four offers are positive at the larger product with $13582<\det D\Phi<13583$. Charge fails for the triple 013 since the missing owner's grand receipt is 1 and its passive receipt there is $-.25$. The four adverse singletons for the protected-player test are the same. Both words avoid every certified sign pattern in the joining ledger's sink, face, fan, tree and multiple-adverse-corner certificates. This is a claim about the strict combinatorial baseline only.

Suppose terminal regrets approach zero with some first hazard approaching one. Extract a convergent opening product with a fixed sure player $h$. For a rival $j$ the comparison between first Quit and first Wait converges to its one-date advantage $d_j$, the product expectation of $Z_j(S+j)-Z_j(S)$ on the nonempty rival set containing $h$. Thus $d_j\ge0$ if $q_j>0$ and $d_j\le0$ if $q_j<1$. The limiting prescribed payoff of $h$ is its first Quit offer. If it refuses and all rivals happen to wait, it can guarantee at least
$$
 f_h=\max\left(\min\big(-1,\min_{\emptyset\ne S\subseteq I-h} Z_h(S)\big),
                       \min_{h\in T}Z_h(T)\right)
$$
in units relative to the original own singleton, via literal Never or certain Quit on the next date. These are two fixed deviations under any continuation. On this blank only, the relative payoff if nobody ever quits is $-1$. Hence $h$ requires $d_h\ge0$, where its advantage uses $-f_h$ at the empty rival set and the above joining difference elsewhere. Every comparison remains valid along the approximants, because rewards are bounded and all rival-survival terms that should vanish do vanish. The mixed action inequalities follow by decomposing a player's total regret into its two nonnegative mass-weighted losses relative to the best response.

There is no solution to these simultaneous necessary comparisons. For every $h$ and each of the 27 choices of the three rival statuses (Wait, Quit, properly mix), restrict the four multiaffine comparisons to the resulting box of mixing probabilities. At each box take their four arrays of corner values. Discard if $\max d_h<0$, or an active rival has $\max d_j<0$, or a rival who waits with positive probability has $\min d_j>0$. These extrema are exact since each polynomial is multiaffine. Otherwise bisect the next free coordinate in cyclic order. The reproduced counts of tested boxes for $h=0,1,2,3$ are $75,63,83,45$, and the maximum numbers of bisections along a branch are $11,8,11,4$. No unresolved box remains. The exact recursion doubles inherited corner numerators and sums the two neighboring numerators at a new midpoint, keeping a common positive denominator. This yields an open neighborhood with positive constants excluding all near-sure openings at sufficiently small regret, by compactness and continuity of the same necessary comparisons. The proof does not exclude equilibria with several proper stationary hazards. In particular, it does not establish a positive regret gap over unrestricted profiles.

The arithmetic for both completed tables is reproducible with `python3 math/experiments/GENERAL_RETURN__W13_COUPLED_DELETION_CHECK.py` from the repository root. The program reads the maintained sign certificates and computes all product tests, determinants and the sure exclusion with exact rationals. [Exact checker](../experiments/GENERAL_RETURN__W13_COUPLED_DELETION_CHECK.py)

## A passive half-plane requiring simultaneous quitting at positive own levels

Keep the hypotheses on passive rewards from (2). Set all twelve native participating pair receipts to zero. At player $i=0,1$, write $j$ for the other observer. Bound each triple-participation receipt facing $\{j,2\}$ or $\{j,3\}$ by $-c$, and bound the remaining one facing 23 by zero. For $i=2,3$ bound its triple receipt when joining 01 by $-c$, and its other two triple receipts by zero. All four grand receipts are at most 1. These are a second set of sufficient hypotheses for the two-offer implication. In the observer rows the unnormalized offer is at most $z_j[xy-c(x+y)]$; in rows 2 and 3 it is at most $z_0z_1(z_j-c)$ with $j$ the other of 2,3. Thus the signed UE conclusion holds throughout (2) at these new participating prices too.

On the printed W13 matrix, if at least one of the original own singleton levels is positive, some $\epsilon,\eta>0$ depending on the table ensure that **every** profile with terminal regret at most $\epsilon$ has one physical date with unconditional probability at least $\eta$ of a simultaneous first exit. Indeed every column of $G$ contains a negative entry, the W13 calibration fails the singleton path test, and all participating pairs satisfy the protective hypothesis $Z_i(ij)\ge0$ whenever $G_{ij}<0$. This is the simultaneous-exit conclusion of the [singleton-path converse](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md) at the [printed census matrix](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). It excludes all solo calendars and all sequences of calendars with vanishing maximal simultaneous first-exit probability. This mechanism exclusion requires a positive own level; the signed existence proof has no such restriction. The conclusion is per table; the two constants are not claimed uniform over the price half-plane.

Here is a strict residual completion, word **252902731**, with all the preceding properties. This third table also excludes every limiting sure opening with small terminal regret.

| $i$ |1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|0|−1|0|−1|0|−8|−4|2|0|−2.25|−15|−1.75|0|−1.125|1|
|1|−1|0|0|2|−1.125|0|−1.04|−1|−1.125|0|−15|−1.75|−2.25|−.001|1|
|2|−2|1|−12|0|0|0|−1.02|1|−12|3|9|0|0|0|1|
|3|1|1|3|−1|−3|−.25|−.25|0|0|0|−1.02|0|0|0|1|

The preceding sure-exclusion argument at own levels one applies verbatim; the exact number of tested subdivision nodes for sure players $0,1,2,3$ is respectively $127,95,27,833$, including internal nodes. The maximum depths are $24,9,0,36$. The same sure comparison in fact applies to arbitrary signed levels: in a blank after refusal arbitrarily late finite deadlines give a limiting native receipt at least the minimum of zero and the least passive receipt, as the [independent review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_HEXAGON_INDEPENDENT.md) observes. That lower bound is at least the more conservative one used by the checker. At odds $(.001,.001,1.1,1.1)$, the offers of 2 and 3 are both positive and fail the scalar upper comparisons, and all four independent deletion maxima pass. At odds $(100,100,100,100)$ the unnormalized offers are $810000,839590,989800,989800$, and $\det D\Phi=1934283636004261080>0$. Row 0's joining increment at 123 is positive, so the full-support Charge condition fails as well. Direct checks use the same [exact checker](../experiments/GENERAL_RETURN__W13_COUPLED_DELETION_CHECK.py). The protected-player test based on $\max(Q_i,P_i)$ is a distinct sufficient result; pair protection in the singleton-path converse serves a different purpose.

In fact the protected-player *existence test* fails on this completion's full support: all four offers can be positive, and no recipient has all joining increments strictly negative there. Each has a hostile foreign singleton at which joining pays zero, hence strictly beats waiting. No choice of protected set resolves this failure of the support condition.

## A joint date and two solo dates at every hard W13 magnitude

The [earlier fourteen-class result](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) already gives UE for **all** $A,B$ under eight weak conditions implied by the zero pair and nonpositive quiet caps here. Its unique W13 tuple is $(0,2,1,3)$. The following slab selects all four owners at three fixed proper dates. There is a separate constructive solution on the **entire** two-price plane of the collision-required third table. It applies at every hard W13 singleton magnitude under the following fifteen coordinate constraints. Use printed labels $(a,b,h,k)=(0,2,1,3)$ and let $G_{ij}=Z_i(j)$. The two pair-participation awards at $ab$ are zero. The other ten ordered pair-participation awards are nonpositive. Require $Z_h(abh),Z_k(abk)\le0$. Write $A=Z_h(ab)$ and $B=Z_k(ab)$. Set
$$
 X(t)=\frac{G_{bh}t+G_{bk}}{-G_{ba}},\qquad
 Y(t)=\frac{G_{ah}t+G_{ak}}{-G_{ab}},\qquad
 K(t)=G_{ka}X(t)+G_{kb}Y(t)+G_{kh}t,\qquad
 B_*=-K(0)/(X(0)Y(0)).
$$
The fifteenth constraint is $B\le B_*$. The threshold is strictly positive. All other **29 of the 44** higher rewards, including $A$ and both observers' passive receipts at coalition 23, can be specified independently throughout $\mathbb R$. All original own levels may be signed. This produces one fixed, exactly terminal-equilibrated periodic profile and its signed uniform payoff.

At arbitrary magnitudes the precise singletons needed here are the displayed W13 sign pattern and $G^{-1}e_h>0$. The [strict singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force) forces this on all W13 matrices still eligible for a counterexample: they satisfy $R_0$, degree one, positive determinant, the strict inverse-column hypothesis and failure of the continuous singleton path. In the printed labels the selected W13 columns are 1 and 3. For the numerical matrix above,
$$
 5G^{-1}=\begin{pmatrix}3&4&-2&5\\1&3&1&5\\4&7&-1&5\\5&5&0&5\end{pmatrix}.
$$
Column 1 is the one used here. The periodic construction itself requires no other singleton screening assumptions beyond the signs and positive column.

Use a recurring joint date at $ab$, then a solo date at $h$, then a solo date at $k$. Write $X,Y,d,t,1$ for the five unnormalized first-period exit masses at singleton $a$, singleton $b$, pair $ab$, singleton $h$, singleton $k$. Put $M=X+Y+d+t+1$. If $c\in(0,1)$ is to be period survival, multiply the five masses by $s=(1-c)/M$. The independent joint clock condition is exactly
$$
                         d\,[t+1+cM/(1-c)]=XY.                        \tag{3}
$$
Indeed the four first-row probabilities are $sX,sY,sd,c+s(t+1)$ for the two solos, the pair, and blank. These sum to one and are an independent binary product precisely when the product of the two singleton probabilities equals pair probability times blank probability. If they are positive all hazards are proper. At the next two dates use the residual first-period exit mass divided by its all-Continue reach, forcing survival $c$ as prescribed.

The linear active-zero equations at the joint give exactly $X=X(t),Y=Y(t)$. The active-zero equations at the two solos are
$$
 c[H(t)+Ad]+G_{hk}=0,\qquad K(t)+Bd=0,\qquad
 H(t)=G_{ha}X(t)+G_{hb}Y(t).
$$
Indeed one must discount the joint phase by $c$ for both solos, and the $h$ phase by $c$ for the last solo. For W13, $G_{ab},G_{ba}<0$, $G_{ak},G_{bk}>0$, $G_{ah}<0<G_{bh}$, $G_{ka}>0>G_{kb}$ and $G_{kh}>0>G_{hk}$. Thus $X>0$ is increasing and $Y$ is decreasing until its first zero $t_+>0$. The affine function $K$ is strictly increasing. Normalize $G^{-1}e_h$ by its positive $k$ coordinate. Its $h$ coordinate is some $t_0\in(0,t_+)$, its coordinates at $a,b$ must be $X(t_0),Y(t_0)$, $K(t_0)=0$, and its $h$ row gives $H(t_0)+G_{hk}>0$. In particular $K(0)<0$ and $B_*>0$.

Vary the pair mass $d$ from zero and set
$$
 t=t_0-Bd/K',\qquad c=-G_{hk}/[H(t)+Ad].
$$
Initially $0<c<1$. The left side minus the right side of (3) at $d=0$ equals $-X(t_0)Y(t_0)<0$. Remain on the interval where $t\in(0,t_+)$ and $c\in(0,1)$. If $c$ reaches 1 at its upper endpoint before or together with a finite $t$ boundary, the (3) difference tends to positive infinity: $d$ tends to a positive finite value, $M\ge1$, and $X,Y$ are bounded. A zero denominator cannot be reached from the initial value without first reaching $c=1$, since $-G_{hk}>0$. If $B<0$, $t$ reaches $t_+$ in finite $d$, and (3) has positive difference there when $c$ stays below one because $Y(t_+)=0$. If $B=0$, $t=t_0$ and either $c$ reaches 1 or $d(t+1)$ eventually exceeds the constant $XY$. For $0<B\le B_*$ the first $t$ boundary is zero, at $d_*=-K(0)/B\ge X(0)Y(0)$. At that finite endpoint the bracket in (3) strictly exceeds one if $c<1$. In every case the intermediate value theorem yields an interior root, with positive $X,Y,d,t$, proper hazards and survival $0<c<1$.

Here are all obedience comparisons. At phase $j$, multiply the assigned value by the sum of the remaining unnormalized masses (count earlier slots with factor $c$). This is a positive common denominator. In passive rows the native immediate Quit offer is nonpositive at all phases: the two- and three-party awards it can generate have the bounds above. At active phases the immediate offer is zero by the own singleton and the two joint pair awards. The following table gives the assigned value times its denominator. Each cell marked zero is exact.

| recipient | joint $ab$ | solo $h$ | solo $k$ |
|---|---:|---:|---:|
| $a$ | $0$ | $(1-c)(-G_{ab}Y)$ | $(1-c)G_{ak}$ |
| $b$ | $0$ | $(1-c)(-G_{ba}X)$ | $(1-c)G_{bk}$ |
| $h$ | $(1-1/c)G_{hk}$ | $0$ | $0$ |
| $k$ | $0$ | $(1-c)G_{kh}t$ | $0$ |

For example the quiet $h$ at the joint collects $H+Ad+G_{hk}$ in this numerator and the quiet $k$ collects $K+Bd$. Each nonzero entry in the table is strictly positive. A scheduled owner with an interior hazard and assigned value equal to forced Quit is also indifferent to Wait, by its one-date recursion. A quiet owner's assignment is its value from waiting. Iteration bounds arbitrary finite waiting deadlines; every unilateral deletion leaves proper rivals recurring, hence a geometric survival tail uniform over all that owner's deviations. This also handles Never and private randomized deadlines. For the original signed game each unilateral law collects the recipient's singleton translation almost surely, and the same geometric bound sends the finite-average error to zero uniformly over replacements. The prescribed signed target is independent of accuracy.

At the printed matrix, $X=(1+t)/2$, $Y=2-t$, $K=(5t-3)/2$, $B_*=3/2$. In the third completion $A=-9/8$, $B=-3$ and both joint outsider award caps hold. The recurring $ab$ joint supplies positive probability of a simultaneous first exit. This equilibrium therefore coexists with the necessary collision and the exclusion of sure openings established above; all three statements concern the same original table. The analytic result permits arbitrary variation in both $Z_0(23)$ and $Z_1(23)$ even when their sum leaves (2).

For $B>B_*$ the same proof applies when $H(0)+Ad_*\le -G_{hk}$, or, if that denominator is larger, when
$$
 d_*\left[1+\frac{(-G_{hk})[X(0)+Y(0)+d_*+1]}{H(0)+Ad_*+G_{hk}}\right]>X(0)Y(0).
$$
This last sufficient region checks the actual endpoint with $t=0$. In another part of this remainder, $A\ge Z_h(abh)$ and $B\ge Z_k(abk)$ immediately make the sure pair $ab$ an equilibrium: both participants prefer zero to their hostile singleton alternative and both outsiders prefer their passive receipts. Beyond these regions the displayed mass argument does not guarantee the same four-owner profile; the earlier fourteen-class existence theorem still applies.

The existing [zero-premium joint phase](../exports/ZERO_PREMIUM_JOINT_PHASE_UNIFORM_EQUILIBRIUM.md), [joint date with diffuse solos](../exports/ONE_JOINT_PHASE_WITH_DIFFUSE_SOLO_EXITS.md) and [cyclic child with one joint phase](../exports/CYCLIC_CHILD_WITH_ONE_JOINT_PHASE.md) use the same basic physical comparison between a forced Quit and a continuation after Wait, at other singleton and pair hypotheses. Here (3) selects a product and all three recurring dates have fixed proper hazards. The Research identities `quittingRootQuitPayoff_pair_active` and `quittingRootContinuePayoff_pair_active` ([PairActiveSoloPhase.lean](../../Research/Quitting/PairActiveSoloPhase.lean)) describe the pair calculations. The integrated `isUniformEquilibriumPayoff_soloReward_of_endpointNash_of_punishmentIR` ([SoloCycleCompletion.lean](../../UniformEquilibrium/Quitting/Punishment/SoloCycleCompletion.lean)) concerns a solo-cycle completion; the joint-row producer and its global W13 range here are ordinary mathematics.

## Negative participating pair receipts across fourteen singleton classes

The [fourteen-class theorem](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) requires both core recipients' awards for joining one another to be nonnegative in native units. The following extension lets both thresholds be **strictly negative**, depending only on the singleton matrix. It retains every unbounded positive magnitude of either core award. It requires three additional bounds on entering the last solo phase, and leaves both passive receipts at the joint completely free. This is an ordinary proof using that theorem's singleton calculation and the [pair and solo recursions](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#a-three--or-four-owner-return-with-36-arbitrary-higher-coordinates).

Use role names $a,b$ for the pair, $h,k$ for the ordered solos. The singleton signs are
$$
 G_{ab},G_{ba},G_{ah}<0,\qquad G_{ak},G_{bk},G_{kh}>0,\qquad G_{hk}<0,
$$
with either strict sign for $G_{bh}$. On the hard singleton branch the cited theorem supplies $w=G^{-1}e_h>0$, together with the signs in the bottom-boundary argument below. It gives these roles on hard W1, W3, W5, W6, W8, W11–13, W15–19 and W21. In W11–13 the unique tuple is $(0,2,1,3)$ in printed labels. In W15–19 and W21 it is $(0,1,2,3)$. In the other five classes one may interchange the first two of $(0,1,2,3)$. In particular a strictly negative joining reward for either owner of the specified pair prevents the previous nonnegative-core admission under **every** allowed ordering on its class.

For $i=a,b$ let $m$ be the other core player, $p_i=-G_{im}>0$, $J_i=Z_i(ab)$ and $L_i(r)=G_{ik}+rG_{ih}$. Put $R=G_{ak}/(-G_{ah})$ if $G_{bh}>0$, and otherwise take the lesser of that ratio and $G_{bk}/(-G_{bh})$. Each $L_i\ge0$ on $[0,R]$, with at least one zero at $R$. Let $L_i^{\max}=\max(L_i(0),L_i(R))$. Impose
$$
 J_i>-p_i,\qquad G_{ik}+\min(0,J_i)L_i^{\max}/p_i\ge0.                 \tag{4}
$$
There is one further boundary test only if $L_i(R)>0$ and $G_{km}<0$ for this owner. Then require
$$
             (-G_{km})L_i(R)< R G_{kh}\,[p_i+\min(0,J_i)].            \tag{5}
$$
At most one owner has $L_i(R)>0$. At $J_a=J_b=0$ the left inequality in (4) is strict, its second left side is positive, and (5) when present holds strictly by the earlier right-boundary singleton calculation. Consequently a $G$-dependent $\delta>0$ allows every $J_a,J_b\in[-\delta,\infty)$, independently, with no dependence on the other 42 entries. The exact inequalities (4)–(5) usually give a larger region. At W13 there is no test (5) because $G_{ka}>0$ when $L_b(R)>0$. Thus in printed labels it is enough to take
$$
 J_0>G_{02},\qquad
 J_2\ge -\frac{(-G_{20})G_{23}}{G_{23}+R G_{21}},\qquad R=G_{03}/(-G_{01}).
$$

The six native participating awards of silent $h,k$ for joining one of $a,b$ or both are nonpositive. Bound also the three pair awards $Z_i(ik)\le0$ for $i=a,b,h$ at the last solo. These nine upper bounds together with the two tested core awards leave **33 of the 44 higher awards independently unrestricted**. The first solo's three quiet entering receipts $Z_i(ih)$, $i=a,b,k$, can be assigned arbitrarily. If they too are nonpositive there are twelve quiet caps and **30 unrestricted higher receipts**, with an exact fixed periodic equilibrium on the unrefined dates. In both versions every original signed own singleton level is allowed, and equilibrium means unrestricted unilateral replacement at all sufficiently large horizons.

### Solving the active and omitted-role equations

Use the phase names $D,E,F$ in order, joint, first solo, last solo. Write $z_a,z_b$ for the two joint odds, $s=rt/(1+rt)$ for $h$'s hazard, $t$ for $k$'s, and $P_i=Z_i(ab)$ for the passive receipt of $i=h,k$. For $0\le r\le R$ and $0<t<1$, choose $z_m$ from
$$
 p_i z_m+J_i z_m\left[1-\frac{(1-s)(1-t)}{1+z_m}\right]
               =\frac{tL_i(r)}{1+rt},\qquad i=a,b.                   \tag{6}
$$
The derivative in $z_m$ is at least $\min(p_i,p_i+J_i)>0$, so these equations each have a unique nonnegative root, bounded on the whole rectangle. The roots are continuous, and by dividing (6) by $t$ their normalized limits $z_m/t\to L_i(r)/p_i$ hold uniformly in $r$ as $t\downarrow0$. In particular $z_m=0$ exactly when $L_i(r)=0$ at positive $t$. Put $D_0=(1+z_a)(1+z_b)$, $v=(-G_{hk})t/(1-t)$, and define
$$
 F_k=-G_{ka}z_a-G_{kb}z_b-G_{kh}s-P_k z_a z_b,\qquad
 F_h=D_0v-G_{ha}z_a-G_{hb}z_b-P_h z_a z_b .
$$

At $r=R$ the product of odds vanishes. If the coefficient of the surviving odds in $F_k$ is nonpositive, then $F_k<0$ from $G_{kh}s>0$. Otherwise (6) bounds $z_m\le tL_i(R)/[(1+Rt)(p_i+\min(0,J_i))]$, and (5) gives $F_k<0$ again. At zero core awards the older calculation says precisely that the right-edge singleton slope $F_k/t$ at $t=0$ is negative, verifying (5) at zero when it is required.

At the bottom $F_k/t$ tends uniformly to the affine singleton expression
$$
             -G_{ka}L_b(r)/p_b-G_{kb}L_a(r)/p_a-G_{kh}r .
$$
It is positive at zero by the positive cofactor of the principal triple complementary to $h$, and strictly negative at $R$ by the previous singleton calculation. Its sole zero is $r_*=w_h/w_k$ in $(0,R)$. On approaching any zeros of $F_k$ with $t\downarrow0$, $r\to r_*$ and $F_h/t\to -1/w_k<0$, by $Gw=e_h$. The product terms are of higher order at every fixed finite pair $P_h,P_k$. At the top $F_h\to+\infty$ uniformly as $t\uparrow1$, because the joint odds remain bounded. If on the left side $r=0$ there is a point with $F_k=0,F_h\le0$, use the omitted-$h$ construction below. Otherwise truncate the bottom and top sufficiently close to their ends. The bottom starts with $F_k>0$ and ends with $F_k<0$, and every zero of its first field has $F_h<0$. On the other three sides the map $(F_k,F_h)$ avoids the closed downward vertical ray. These conditions give boundary winding number of absolute value one: push the bottom below its previous minimum at fixed first coordinates (no bottom zero changes its negative second sign), attach vertical endpoint segments, and straighten the lowered bottom line. The remainder of the image lies in the plane cut along the downward ray, so closing this path makes one turn. Thus there is an interior zero of both fields. Every hazard used at this zero is strictly proper and positive.

The physical continuation equations at an interior zero are those in the cited pair/solo calculation. In particular $V_i(D)=J_i z_m/(1+z_m)$ and $V_i(E)=(p_i+J_i)z_m$ for $i=a,b$, $V_h(E)=V_h(F)=V_k(F)=V_k(D)=0$, $V_h(D)=v>0$, and $V_k(E)=G_{kh}s>0$. At $F$ the two cores have
$$
 V_i(F)=tG_{ik}+(1-t)J_i z_m/(1+z_m).
$$
These are nonnegative by (4). To verify the bound even when $J_i<0$, set $p=(1-s)(1-t)$ in (6). The difference between its left side and $p_i pz_m/(1+z_m)$ equals $(p_i+J_i) z_m(1-p/(1+z_m))\ge0$. Consequently $(1-t)z_m/(1+z_m)\le tL_i(r)/p_i$. This proves the claimed nonnegative value, uniformly over every $r,t$. Both cores have strictly positive $V_i(E)$, whether or not their joint-date values are negative.

On the omitted-$h$ branch keep the same joint odds, put $s=0$, and keep the last solo at $t$. All three mixing owners satisfy the same active comparisons by (6) and $F_k=0$, and both core values at the solo are positive since $V_i(E)=V_i(F)=(p_i+J_i)z_m$. The omitted owner's actual payoff satisfies
$$
 [D_0-(1-t)](V_h(D)-v)=-F_h\ge0,\qquad V_h(F)=(1-t)(V_h(D)-v)\ge0 .
$$
This follows by substituting the physical Wait equations at the two dates. Thus the omitted owner obeys at both the joint and the remaining solo, including where the boundary field vanishes.

At the joint the six quiet bounds give nonpositive immediate offers of $h,k$. Their assigned joint values are nonnegative. At the last solo all three quiet offers are nonpositive and the actual quiet values there were just bounded below by zero. At the first solo the two endpoints $E,F$ have nonnegative values for all owners. When its three quiet joining awards are unrestricted, subdivide its total hazard $s$ into $n$ one-owner dates of equal conditional hazard $1-(1-s)^{1/n}$. Each quiet assigned value there is between its two endpoint values by affine interpolation of remaining solo survival. The immediate native offer is at most a fixed payoff bound times the individual subhazard. The scheduled solo owner is indifferent with zero value. When $h$ is omitted the subdivision is unnecessary. For nonpositive quiet awards already at the unrefined solo, no subdivision is needed on either branch. In the subdivided case the aggregate prescribed exit distribution and its target remain fixed while the one-deadline error tends to zero; the geometric tail survives any one player's deletion, uniformly per period. Iterated waiting comparisons and finite-average convergence therefore give the original signed UE.

At the third W13 completion, make both active 02 pair receipts strictly negative and arbitrarily close to zero and the nine quiet upper bounds strictly negative by arbitrarily small changes. Conditions (4)–(5) hold strictly. The previous no-sure exclusion and the positive lower bound on the largest simultaneous-first-exit probability at sufficiently low regret both persist: a uniform sup-norm change of $\xi$ changes each player's unrestricted terminal regret at the same profile by at most $2\xi$. The base simultaneous-exit bound requires at least one positive signed own level, which can be maintained on an open neighborhood. Thus an open collision-required, no-sure example in word 252902731 lies in this extension and outside every role of the nonnegative-core fourteen-class test. The proof makes no claim of a positive stationary regret gap on this example.

## A single joint and two ordered solos in twenty singleton classes

For each of these twenty labels and every hard singleton magnitude in that label, the same physical three-date construction gives a uniform-equilibrium payoff for **every value of both outsider passive receipts at the joint** and all 28 higher entries invisible to both the prescription and every unilateral replacement. It uses a singleton-dependent open interval about zero for each of the two active joining prices and twelve one-sided bounds on quiet participating receipts. The bounds can be chosen before either passive receipt or any of the 28 invisible entries. The conclusion gives an exact unrefined proper-periodic equilibrium, potentially omitting the first solo on the one-sided branch; on the two-sided branch all four owners mix. Arbitrary signed own singleton levels are allowed.

Use the preceding notation with mutually hostile $a,b$ and $G_{hk}<0$; the sign of $G_{kh}$ is now arbitrary. Require $w=G^{-1}e_h>0$. Use any tuple below, with the strict labels and forced columns from the singleton census. These are two ways to set the interval for the same two scalar fields.

* **One endpoint at zero.** Both $G_{ak},G_{bk}$ are positive and $G_{ah}<0$. Set $0\le r\le R$ as in (4), with $G_{bh}$ of either sign. At $J_a=J_b=0$ the bottom limit of $F_k/t$ at zero equals the determinant of the $abk$ principal submatrix divided by $p_a p_b$, which is positive by $(G^{-1})_{hh}>0$ and $\det G>0$. The affine bottom function vanishes at $r_*=w_h/w_k$ strictly inside the interval since both normalized joint odds are positive there. Hence its value at $R$ is strictly negative. At either zero core award, its own variable has $z_m=t L_i(r)/[p_i(1+rt)]$. When both awards are zero this gives $F_k(R,t)/t$ equal to the strictly negative bottom value there divided by $1+Rt$ for every $0\le t\le1$. No passive price enters this edge because one odds vanishes. Uniform continuity of $z_m/t$ on the compact rectangle for $J_a,J_b$ near zero preserves this strict side sign on a $G$-dependent open square. This step also covers $G_{kh}<0$, where the old (5) need not apply. The top, bottom and omitted-$h$ arguments then hold exactly as above.
* **Both endpoints positive.** Suppose $G_{ak}>0>G_{ah}$ and $G_{bh}>0>G_{bk}$. Put $R_-=-G_{bk}/G_{bh}$, $R_+=-G_{ak}/G_{ah}$ and use $R_-\le r\le R_+$. By $Gw=e_h$, $L_a(r_*),L_b(r_*)>0$, hence $0<R_-<r_*<R_+$. The same affine bottom function has a simple zero there. Indeed if it vanished identically, the two independent vectors $(L_b(r)/p_b,L_a(r)/p_a,r,1)$ obtained at different $r$ would annihilate all three rows $a,b,k$, contradicting invertibility. The bottom endpoint values thus have opposite strict signs. At zero core awards, $F_k/t$ along either vertical side equals its bottom value there divided by $1+rt$, because at $R_-$ it is $z_a$ which vanishes and at $R_+$ it is $z_b$. Uniform continuity preserves the two signs on both complete sides on one open square of core awards around zero, independent of the two passive receipts. At any bottom approaching $F_k=0$, $F_h/t\to -1/w_k<0$, and at the top $F_h>0$ uniformly for each fixed table. The rectangle intermediate value theorem gives an interior simultaneous zero (reverse $F_k$ if needed). For instance, on a sufficiently low bottom cut make the second field strictly negative by subtracting $M(1-v)|F_k|$ with $v$ normalized height between cuts and $M$ sufficiently large. Its top and its zeros on $F_k=0$ are unchanged. Both vertical sides have strict opposite first signs. Every resulting hazard is proper and all four are positive.

In both cases $z_m/t$ is uniformly bounded for all $r,t$ and $J$ in a sufficiently small singleton-dependent square. This follows directly from (6), including continuity at $t=0$, because $p_i+J_i>0$. Use the following twelve cap positions. Keep the six $h,k$ offers at the joint nonpositive. At the first solo take $J_{ah},J_{bh}\le0$, $J_{kh}\le G_{kh}$. These bounds work since $V_i(E)=(p_i+J_i)z_m\ge0$ for the cores and $V_k(E)=sG_{kh}$, including when this is negative. At the last solo set $J_{hk}\le0$ and, for either core, require
$$
                 J_{ik}\le G_{ik}+\min(0,J_i)
                         \max_{r\text{ in the interval}} L_i(r)/p_i .   \tag{7}
$$
This is the exact lower bound proved above for $V_i(F)/t$. For a rectangular set of independent prices one may instead impose $J_{ik}\le G_{ik}-1$ and shrink the allowed open square of $J_a,J_b$ accordingly. The one-sided omitted-$h$ branch has no first-solo guard, and the remaining guards hold with $V_h(F)\ge0$. The construction uses single physical dates for both solos, including whenever an assigned quiet value is negative. Geometric rival absorption after each unilateral deletion yields the signed uniform payoff directly. These cap inequalities constrain twelve distinct higher coordinates, the two active pair prices are the thirteenth and fourteenth, so thirty higher coordinates are unrestricted.

For the one-sided certificate the following representative tuples suffice. For W1 through W8 and W15 through W21 use $(0,1,2,3)$; for W10 use $(1,3,0,2)$; for W11–13 use $(0,2,1,3)$. For the two-sided certificate add W9 with $(0,1,2,3)$. Either construction can be used in some columns, for instance the two-sided tuple $(2,0,3,1)$ in W4 and $(0,1,2,3)$ in W10. These counts impose the forced inverse column $h$ in the printed labeling. Of the 21 strict classes W14 is absent here. Its mixed-sign pair candidates do not have the mutually hostile sign of $p_a,p_b$ required here, and its mutually hostile pair with both cores accepting both solo donors has no finite ratio endpoint. This diagnoses the coverage of this proof, not a three-date impossibility or a counterexample for W14.

This is an arbitrary-passive-price, arbitrary-other-28 statement at all the indicated singleton magnitudes. The [fourteen-class construction](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) requires a favorable $k$ receipt against $h$, while the two-sided W9 tuple has mutually hostile solos and no common favorable last solo for the two cores. The [attached-pair construction](../exports/ATTACHED_NEGATIVE_PAIR_COMPLEMENTARY_SOLO_UNIFORM_EQUILIBRIUM.md) also assumes that favorable $k$ receipt. The [diamond three-date construction](../exports/DIAMOND_SOLO_AND_JOINT_UNIFORM_EQUILIBRIUM.md) covers its stated additive completions and unequal-factor rectangles. The [opposite-sign matching construction](../exports/OPPOSITE_SIGN_MATCHING_PHASE_UNIFORM_EQUILIBRIUM.md) uses a matched singleton calibration and opposed joining scales; the [below-singleton joint-phase construction](../exports/BELOW_SINGLETON_JOINT_PHASE_UNIFORM_EQUILIBRIUM.md) uses alternating scheduled pairs at its matched calibrations. These hypotheses are different from the present raw thirty-coordinate freedom. No disjointness from all previous producers or closure of an entire joining word is asserted.

## The remaining W14 column with two free outsider passive prices

At every hard W14 singleton magnitude in printed labels take $a=2,b=3$ as the joint pair and $U=\{0,1\}$ as the potential solo players. The two members of each pair dislike one another:
$G_{ab},G_{ba},G_{01},G_{10}<0$. The cores $a,b$ both like both donors in $U$. The inverse columns corresponding to $0,1$ are both strictly positive on the eligible singleton branch by the [forced-column census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force). Write $p_i=-G_{im}$ for core mates $i,m$, and $P_u=Z_u(ab)$ for $u\in U$.

There exist constants $\eta,\epsilon>0$ depending **only on $G$**, chosen before any higher receipt, with the following property:

* Both $J_i=Z_i(ab)$ for $i=a,b$ belong to $[\eta,2\eta]$.
* At either solo donor $u\in U$, the two core awards satisfy $Z_i(iu)\le G_{iu}+\epsilon$. In particular each donor can be invaded strictly at its singleton by one or both cores.
* The two ordered inter-solo awards satisfy $Z_u(uv)\le G_{uv}$ for distinct $u,v\in U$.
* For each $u\in U$ its three receipts for joining $a$, $b$ or both are nonpositive.

These are fourteen tested higher coordinates. The other **30 are independently arbitrary**, including both $P_0,P_1$ simultaneously and all 28 entries invisible to the calendar's prescribed and deviating outcomes. For any original signed own levels this gives a fixed uniform-equilibrium payoff. The strategy uses a sure pair when both $P_u\ge0$. Otherwise it uses the physical joint date $ab$, then the solo of a low recipient $h$ with $P_h\le0$, then the other solo $k$. The first solo can be omitted. All hazards of the retained dates on this branch are proper. The result complements the preceding twenty-class construction. It gives calibrated regions of every column and does not settle all payoff magnitudes in a word or a class.

If both $P_u\ge0$, the simultaneous sure pair $ab$ gives each core its positive joint award versus a negative foreign singleton on refusing. The two outsiders face certain absorption and their joint entering award is nonpositive. Any one player's change still faces at least one sure quitter, so there is no after-blank condition. Otherwise fix an order $h,k$ of $U$ for which $P_h\le0$. All constants below can be chosen for both orders at once.

### A side where the first solo has a negative passive contribution

Partition the singleton matrix in order $(a,b;h,k)$ and let $S=G_{UU}-G_{UC}G_{CC}^{-1}G_{CU}$, where $C=\{a,b\}$. The complement is invertible with negative determinant since $\det G>0$ and $\det G_{CC}=-G_{ab}G_{ba}<0$. Its inverse is the $UU$ submatrix of the full inverse, strictly positive entrywise by both forced columns. The two-by-two inverse formula yields
$$
                        S_{hh},S_{kk}<0,\qquad S_{hk},S_{kh}>0.        \tag{8}
$$

Parameterize the two solo masses by $s=wr$ and $(1-s)t=w(1-r)$, with $0<w<1$ and $0\le r<1$. Here $s,t$ are their physical hazards in calendar order. Then $t=w(1-r)/(1-wr)\le w$, and $(1-s)(1-t)=1-w$. Put $g_i(r)=rG_{ih}+(1-r)G_{ik}>0$. Solve for the two joint odds by the strictly increasing equations
$$
 p_i z_m+J_i z_m\left[1-(1-w)/(1+z_m)\right]=w g_i(r),\qquad i,m\in C,\ i\ne m .
$$
For nonnegative $J_i$ they have unique positive solutions. Uniformly for $0<w\le1$,
$$
                 g_i(r)/(p_i+J_i)\le z_m/w\le g_i(r)/p_i .           \tag{9}
$$
As $w\downarrow0$, $z_m/w$ tends uniformly to $T_m(r)=g_i(r)/p_i$ at fixed $J$; indeed $z_m=O(w)$ in the equation. Let $H_j(r)=G_{ja}T_a(r)+G_{jb}T_b(r)$ for $j=h,k$. These are precisely the core contributions to the $S$-row of the vector $(r,1-r)$: the core probabilities $T_a,T_b$ are $-G_{CC}^{-1}G_{CU}(r,1-r)^\mathsf{T}$.

Keep the fields $F_k,F_h$ from the preceding proof, now with the new $(w,r)$ parametrization:
$$
 F_k=-G_{ka}z_a-G_{kb}z_b-G_{kh}s-P_kz_a z_b,qquad
 F_h=D_0(-G_{hk})\frac{t}{1-t}-G_{ha}z_a-G_{hb}z_b-P_h z_a z_b,qquad
 D_0=(1+z_a)(1+z_b).
$$
The normalized bottom limits of $(F_k,F_h)/w$ are the negative $k,h$ coordinates of $S(r,1-r)^\mathsf T$, respectively. The first changes from positive to negative at one interior $r_*$. At its zero the second is strictly negative: the normalized vector is a positive multiple of $S^{-1}e_h$ by (8) and positivity of that column.

By $H_h(1)=S_{hh}<0$ choose $r_*<\bar r<1$ with $H_h(\bar r)<0$. By (9) take $\eta>0$ so small that
$$
                   (G_{ha}z_a+G_{hb}z_b)/w<0
                   \quad(r=\bar r,\ 0<w\le1)
$$
for all $0\le J_a,J_b\le2\eta$. This choice does not involve either passive price. Since $P_h\le0$ and $G_{hk}<0$, **$F_h>0$ on the whole right side** $r=\bar r$. This second-field test replaces the first-field sign from a vanishing joint odds at a finite ratio endpoint. On the top $w\uparrow1$, $t/(1-t)=w(1-r)/(1-w)$ tends uniformly to infinity over $[0,\bar r]$. The joint odds stay bounded, hence $F_h>0$ on a sufficiently high top cut. At the low bottom cut, $F_k$ starts positive and ends negative, and at its zeros $F_h<0$. These conclusions hold for each individually fixed finite table. On $r=0$ either $F_k=0,F_h\le0$ at some point of the truncated side, giving the omitted-$h$ physical solution already proved, or the whole left side avoids the closed downward ray. The right and top sides avoid it as well. The preceding winding argument supplies an interior root in this second case. No minimization over hypothetical continuations is used.

### Uniform quiet margins allow entrants against both donor singletons

At every selected interior root or omitted-$h$ dispatch point $F_h\le0$. Hence
$$
 D_0(-G_{hk})t/(1-t)\le G_{ha}z_a+G_{hb}z_b+P_h z_a z_b\le C_0 w
$$
for a finite positive $C_0$ depending only on the singletons, by $P_h\le0$ and (9). In particular $t\le T=C_0/(C_0-G_{hk})<1$. From (9) there are $m_0,M_0>0$, also independent of both passive prices, such that $m_0w\le z_i\le M_0 w$ for $i=a,b$. The core value at the last solo therefore satisfies
$$
 V_i(F)/t=G_{ik}+(1-t)J_i\,z_m/[(1+z_m)t]
       \ge G_{ik}+(1-T)\eta m_0/(1+M_0).
$$
At a retained first solo the continuation $V_i(D)$ after the two solos is nonnegative, since $J_i>0$. Consequently
$$
 V_i(E)/s\ge G_{ih}+[(1-s)t/s]G_{ik}
           \ge G_{ih}+[(1-\bar r)/\bar r]G_{ik}.
$$
The second bound is used only if $s>0$. Use the lesser $\eta$ of the two choices of $h,k$ and then take $\epsilon$ strictly below the minima of both positive surplus bounds across the two orders and both core owners. These constants are chosen entirely before the two passive prices, including regions where one diverges in either direction.

For the interior root, the other quiet checks are $V_h(D)=(-G_{hk})t/(1-t)>0$, $V_k(D)=0$, $V_k(E)=sG_{kh}$ and $V_h(F)=0$. Their two inter-solo caps work in either order, and the six joint entering awards give nonpositive native immediate offers. At an omitted-$h$ point its actual $V_h(D)$ is at least $(-G_{hk})t/(1-t)$ and $V_h(F)\ge0$, as proved earlier. The three mixing owners retain the same equalities and last-solo bounds. Thus all dates are physical, and every unilateral replacement faces recurring proper rival absorption. The terminal and uniform finite-horizon conclusions at arbitrary signed levels follow as in the previous sections.

### A strict residual word in this domain

At the printed W14 matrix select the following six positive singleton joining comparisons, listing entrant then donor:
$$
                   (2,0),(3,1),(2,3),(3,2),(0,2),(1,3).
$$
The first two are achieved with core award $G_{iu}+\epsilon/2$, the mutual $23$ comparisons by any core awards in $[\eta,2\eta]$, and the last two by strictly negative awards above their hostile foreign singleton receipts. The other six singleton comparisons may be made strictly negative under the caps. Make both $P_0=P_1=-2$, and both outsider awards for joining $23$ equal $-1$; both outsider increments there are positive. Across all other larger rival sets each joining edge uses two otherwise free receipt entries: choose them to realize its bit. This realizes the strict ledger word **196017634** by choosing its displayed non-singleton signs. The exact mask check excludes the sink, inward-face, fan, tree and multiple-adverse-corner certificates. In particular the existence region need not consist of already settled words or words with a noninvaded solo donor. There is no claim about all magnitudes of this word. The [W14 reciprocal-pair stationary tests](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md) assume different endpoint inequalities. The present region yields a physical periodic or sure profile and allows both outsiders' exact-pair receipts simultaneously unrestricted.

### All four core-to-solo entrant prices on an open slice of word 187585846

Fix any hard W14 singleton table in the printed labels and any original own levels. There is an open set of the other forty higher receipts on which the four receipts of owners 2,3 when joining 0,1 range independently through their entire positive-increment half-lines. Every resulting game has a uniform equilibrium and the same strict residual joining word 187585846. The construction switches between the preceding W14 return and two different sure owners.

Write $d_i(S)=Z_i(S+i)-Z_i(S)$ in singleton-centered units, and $x_{iu}=d_i(u)>0$ for $i=2,3$ and $u=0,1$. Use the preceding W14 constants $\eta,\epsilon$. Choose the core awards $J_i\in(\eta,2\eta)$, put $\gamma_2=J_2-G_{23}$ and $\gamma_3=J_3-G_{32}$, and take $X=1+\theta$ with $0<\theta<1$ and $\theta(1+\gamma_3)<\epsilon/8$. The rival odds when 2 is sure are $(1,1,1)$ in order $(0,1,3)$; when 3 is sure they are $(X,1,1)$ in order $(0,1,2)$.

* Row 3 has $d_3(2)=\gamma_3$, $d_3(02)=d_3(12)=1$, and $d_3(012)=-(\gamma_3+2)$. Their sum vanishes. Weighting terms containing 0 by $X$ gives $R_3=-\theta(\gamma_3+1)$. Set $d_3(01)=(-\epsilon/4-R_3)/X<0$.
* Row 2 has $d_2(3)=\gamma_2$ and $d_2(03)=d_2(13)=d_2(013)=-\alpha$ for $\alpha=\gamma_2/(2X+1)$. Weighting terms containing 0 by $X$ gives zero. Their unweighted sum is $R_2=2\theta\alpha$. Set $d_2(01)=-\epsilon/4-R_2$.
* Row 0 has $d_0(1)=-1$, $d_0(2)=-G_{02}/2>0$, $d_0(3)=-(G_{03}+3)<-2$, $d_0(23)=d_0(123)=1$, $d_0(12)=-d_0(2)-2$ and $d_0(13)=-d_0(3)-2$. In each rival product its four relevant increments sum to zero.
* Row 1 has $d_1(0)=-1$, $d_1(2)=-(G_{12}+1)$, $d_1(02)=-1$, $d_1(3)=-G_{13}/2>0$ and $d_1(03)=1$. Put $K=1-d_1(2)$, $d_1(023)=-(K+d_1(3)+X)/\theta$, $d_1(23)=K-d_1(023)$. Its four increments at sure 2 sum to zero. At sure 3 their sum weighted by $X$ on terms containing 0 also vanishes.

Choose $Z_0(23)=-2$, $Z_1(23)=-d_1(23)-1$. For the remaining fourteen increments against nonsingleton rivals one may choose the passive receipt arbitrarily and add the specified increment for the entering receipt. Every W14 cap other than the four core-to-solo caps is strict. In particular both outsider triple awards upon joining 23 equal $-1$. The core-to-solo caps hold when all four $x_{iu}\le\epsilon$.

For sure owner 2 the unnormalized advantage of quitting over refusal is $x_{20}+x_{21}-\epsilon/4$, substituting the singleton-centered outside value zero on the empty-rivals event. For sure owner 3 the corresponding expression is $Xx_{30}+x_{31}-\epsilon/4$. These follow by summing the seven nonempty-rivals increments with their product odds. A positive advantage suffices: following a blank let the hostile other core quit uniformly over $N$ dates while the others wait. Against an arbitrary deadline the sure owner's centered payoff in this continuation is at most $\max(0,J_i)/N$, by conditioning on that deadline. The rival singleton is strictly hostile. Taking $N$ large preserves strict optimality; the other three face certain first-date absorption whatever they do. Uniform finite-horizon payoff and regret converge by bounded absorption against every unilateral replacement. Thus any $x_{iu}\ge\epsilon$ supplies a sure owner.

For robustness apply the implicit-function theorem to the three rival indifference equations at each sure row. Use the displayed order of rivals for both equations and odds. Each Jacobian has diagonal zero. At sure 2 its off-diagonal signs by rows are $(-,+),(-,+),(-,-)$; at sure 3 they are $(+,+),(-,-),(-,-)$. For example row 1 at sure 3 has derivatives $1+d_1(023)<0$ and $-d_1(3)-X<0$. Both permutation products in each determinant are positive. The perturbed odds remain positive and independent of all four variable receipts, since none of those receipts occurs in a rival's comparison conditional on the chosen core quitting. In each owner's unnormalized advantage the two coefficients of its variable prices stay above $3/4$, and its constant stays above $-\epsilon/2$. This proves strict optimality whenever one of its two prices is at least $\epsilon$, uniformly with no upper bound on the other prices. All the transverse cap and word inequalities are strict and persist locally. The continuing sure-row equilibria require three indifferent rivals; regularity gives an open region of primitive data supporting those equilibria.
