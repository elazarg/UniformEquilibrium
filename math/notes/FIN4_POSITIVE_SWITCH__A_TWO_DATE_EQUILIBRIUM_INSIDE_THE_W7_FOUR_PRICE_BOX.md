# Two dates suffice at a W7 table inside the four-price box

Use the centered original table of the [joint W7 obstruction](FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md), labeled $(B,A,D,C)=(0,1,2,3)$. It has strict word 237198881 and originally all own levels one. At this exact table no stationary or sure-opening profiles can have vanishing regret. An exact periodically repeated two-date equilibrium nevertheless gives an original signed uniform-equilibrium payoff. The same profile survives arbitrary independent changes to 27 of its 44 raw higher receipts, including any real value of the earlier last price $Z_A(BC)$ when its companion participant receipt changes to keep the joining increment fixed. Every own singleton level can be changed, translating the corresponding nonempty row. The negative stationary/sure conclusions concern the displayed obstruction, and need not persist throughout the positive family.

On date I use independent hazards $p,u$ for owners 1,2; the other two wait. On date II use $q,v$ for owners 0,2; the other two wait. Repeat from date I after a second blank. Owner 3 always waits. All four listed hazards are strictly between zero and one. Let $V_i^t$ denote the honest eventual payoff from phase $t$, centered at the owner's singleton. At a proper hazard the owner's forced Quit and continuing through the date agree. Against an independent stationary repetition of the two phases, continuing pays the unconditional nonblank passive contribution plus the rival-blank probability times the other phase's value.

The two proper equations for 2 are
$$
 -17p=3p-10q(1-p),\qquad -10q=-2q-17p(1-q).
$$
They hold at $p=1/51$, $q=1/25$, with $V_2^I=-17p=-1/3$ and $V_2^{II}=-10q=-2/5$. For owner 0 its active offer on date II gives $V_0^{II}=v$. Indifference there gives $V_0^I=-2v/(1-v)$. Its honest waiting recursion on date I requires
$$
 -2v/(1-v)=-2p+(3+2p)u+(1-p)(1-u)v .
$$
For owner 1 its active offer on date I gives $V_1^I=5u$. Its indifference gives $V_1^{II}=2u/(1-u)$. The honest date-II comparison is
$$
 2u/(1-u)=-q+(3+53q)v+5u(1-q)(1-v).
$$
Here $53=Z_1(02)-2=55-2$. Thus set
$$
 u(v)=\frac{2p-(1-p)v-2v/(1-v)}{3+2p-(1-p)v}.
$$
The last equation has a root $v$ between $17716/10^7$ and $17717/10^7$. The [exact checker](../experiments/FIN4_W7_FOUR_PRICE_PERIOD_TWO.py) evaluates its rational residual at both endpoints with opposite signs and bounds $0<u(v)<1$ on the full interval. This is an ordinary intermediate-value argument for the actual physical hazards.

The coupled Bellman recursions just established determine the honest cycle payoffs uniquely because the two-date blank probability is strictly below one. It remains to check the four prescribed waiting actions. At any admissible root the gains from honoring the wait against an immediate Quit are at least the following numbers, in millionths:
$$
 (64145,\ 10043,\ 451328,\ 1299357)
$$
in order $(I,0),(II,1),(I,3),(II,3)$. The verifier encloses these using directed integer intervals on the entire bracket for $v$ and its implied $u$ interval. It builds the original payoff of every actual nonempty rival coalition from the reward table, as well as the honest two-phase value by dividing the expected payoff in one cycle by its absorption probability. The four proper equalities and the four quiet inequalities exhaust both actions in both phases. Repeated conditioning now bounds every unilateral deadline and Never. After any one replacement, the other prescribed clocks have a strictly positive absorption chance in each two-date block. Geometric survival gives a uniform $O(1/n)$ terminal-to-finite-average error for that game, also at arbitrary original signed singleton levels.

One may use the value vector from phase I as the fixed target. Its centered coordinates 0,1 and 2 are $-2v/(1-v)$, $5u$ and $-1/3$. For player 3 it is the two-date expected payoff divided by one minus the cycle's blank probability. The actual target adds the four own levels. In the original game it is approximately $(0.99645,1.05585,2/3,1.52812)$. The exact construction uses any root in the designated bracket; uniqueness is unnecessary.

## Unrestricted higher entries and the sign census

A unilateral deviation by owner $i$ can generate only nonempty subsets of $\{1,2,i\}$ or $\{0,2,i\}$ on absorption. Conversely every such coalition is reachable under a suitable action by $i$ because the prescribed hazards are proper. In the four rows the reachable nonsingleton masks are
$$
 (3,5,6,7),\quad(3,5,6,7),\quad(5,6),\quad(5,6,9,10,12,13,14).
$$
Thus exactly $7+7+9+4=27$ raw higher receipts can be changed independently without entering any unilateral prescription/response comparison. They may also be changed after the hazards and the payoff target have been selected. In particular $Z_1(03),Z_1(23),Z_1(023)$ and their three matched participant receipts are independent free native values in row 1. The only higher passive price of this row used is $Z_1(02)$.

At fixed singleton matrix these 27 free native entries permit 15 independent changes of joining sign. Each joining comparison pairs one absent and one present native receipt in a single recipient row, and distinct comparisons use disjoint pairs. A free endpoint of a pair therefore allows either strict sign without affecting the other comparisons. Exactly 13 of 28 signs have both endpoints fixed. The $2^{15}=32768$ strict words intersected by this calibration include exactly 11,166 words outside the full present baseline. This is a count of subfamily intersections, not a closure of those complete words. Run `python3 math/experiments/FIN4_W7_FOUR_PRICE_PERIOD_TWO.py` for the actual-matrix sign and price checks.

## Extending the relevant price to infinity at the original child rows

Keep the source centered receipts fixed except $z=Z_1(02)$ and its matched participant $Z_1(012)=z+2$. The three other volunteer passive prices can still be arbitrary. On the original support one may solve for
$$
 z(v)=2+\frac{2u/(1-u)+q-3v-5u(1-q)(1-v)}{qv},\qquad u=u(v).
$$
The numerator tends to a strictly positive value at zero. Let $v_*$ be the smaller root of $17-5205v+1690v^2=0$. Then every $0<v\le v_*$ is a physical equilibrium at its indicated $z(v)$. Indeed owner 1's quiet guard on date II, after canceling the passive contributions, is
$$
 5u(1-q)(1-v)-q(1-v)-2v .
$$
Substituting $u(v)$ gives the sign of the displayed quadratic with positive denominator. It decreases through zero at $v_*\in(3269,3270)/10^6$, including obedience at equality. The other three quiet comparisons and $0<u<1$ hold on the entire closed interval $[0,3270/10^6]$ by 16 directed interval subdivisions in the same checker. Only positive $v$ are used as equilibria. The continuous price $z(v)$ tends to positive infinity, so its values contain the full interval $[z(v_*),\infty)$, with $27.792<z(v_*)<27.794$. No monotonicity assumption for $z(v)$ is needed. The conclusion includes the same 27 unrestricted unreachable entries and arbitrary signed own levels throughout.

An [independent audit](../feedback/FIN4_POSITIVE_SWITCH__A_TWO_DATE_EQUILIBRIUM_INSIDE_THE_W7_FOUR_PRICE_BOX__BY_FIN4_ORIGINAL_SOURCE.md) checks the four comparisons, sign intersection and quadratic endpoint. A [second support after that endpoint](FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH.md) covers all four volunteer prices together after raising one passive receipt in row 3.

## An open payoff family with the same strict separations

The same period pattern has an original uniform-equilibrium payoff throughout a full-dimensional neighborhood of the benchmark reward table. In the two $D$ equations of the first section the Jacobian determinant in $(p,q)$, writing their residuals as $20p-10q(1-p)$ and $-8q+17p(1-q)$, is $-10$. These two indifferences continue uniquely with the actual row-$D$ rewards. For each $v$ in the small closed bracket of the fixed-price proof, the row-$B$ active comparison then determines a continuous nearby $u$. Its coefficient in the affine equation at the printed data is $3+2p-(1-p)v>3$, uniformly across that bracket. With disturbed data compare honest date-I passive value plus discounted date-II active offer against the value required by date-II indifference; this equation is still affine in $u$ since the only proper rival of $B$ at date II is 2. Substitution leaves a continuous row-$A$ balance with opposite strict signs at the two bracket endpoints. These signs persist uniformly under sufficiently small reward perturbations, so an individual intermediate-value root exists without requiring its uniqueness. All the active probabilities remain proper and all four quiet guards have a common positive margin on the whole bracket. This gives the same physical Bellman verification at each nearby table.

At the benchmark the infimum of stationary maximum terminal regret is positive, and so is the infimum among profiles having a sure first-date owner by the [independent obstruction audit](../feedback/FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_FIN4_POSITIVE_SWITCH.md). Perturbing original nonempty payoffs in sup norm by $\eta$ changes every payoff of every profile or unilateral replacement by at most $\eta$, hence every such maximum regret by at most $2\eta$. Both separations therefore persist on an open neighborhood of all sixty original entries around the benchmark with own levels one.
