# A W2 stationary triple with one limiting positive hazard

Use the W2 labels of [the reciprocal-core source](ASTRA_RECIPROCAL_WEIGHTS__TWO_SPENT_DEPENDENT_CLOCKS_AT_ONE_END_MINIMUM.md). All rewards below are centered at the owner's singleton. Fix every entry except the common additive price $s$ on $Z_3(03)$ and $Z_3(013)$. Suppose
$$
 Z_0(01)<G_{01}<0,\qquad g=G_{01}/Z_0(01),\qquad g Z_2(12)<G_{21}.
$$
If $g Z_3(13)\le G_{31}$, the stationary solo-1 profile at hazard $g$ solves the entire line. Each outsider compares the immediate offer $gZ_i(1i)$ with the singleton $G_{i1}$ obtained by always waiting. A finite deadline interpolates between these offers. The mover is indifferent in native units. For signed original rewards truncate the geometric clock with a sure last action; put a hostile rival on a late disjoint diffuse block afterwards and complete the other clocks later still. Outsider truncation errors are bounded by a constant times the geometric survival; even if 1 waits beyond its cutoff, its native gain is bounded by the reward range times the largest hostile atom. This is the [solo finite completion](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md).

Otherwise $x_*=g Z_3(13)-G_{31}>0$. All sufficiently negative prices have an equilibrium with active owners $0,1,3$ and quiet 2. Set $s=-1/\epsilon$, $q_0=\epsilon x$, $q_3=\epsilon y$, $q_1=p$. For owner $i$ write $H_i$ for rival survival, $Q_i$ for its expected forced-Quit offer and $A_i$ for its passive first-stage reward summed over nonempty rival sets. Use the stationary equation
$$
 R_i=(1-H_i)Q_i-A_i=0 .
$$
For $H_i<1$ this makes the immediate offer equal to the payoff $A_i/(1-H_i)$ of waiting forever; every pure deadline has this same payoff. For quiet players $R_i\le0$ suffices.

The expressions $R_0,R_1/\epsilon,R_3$ extend polynomially across $\epsilon=0$. At zero they are respectively
$$
 p(p Z_0(01)-G_{01}),\qquad -G_{10}x-G_{13}y,\qquad
 p[p Z_3(13)-x-G_{31}].
$$
In the last expression the two priced cells together enter $Q_3$ with exact probability $q_0$, irrespective of $p$. The passive reward $A_3$ contains neither cell. Thus $p=g$, $x=x_*$ and $y=-G_{10}x_*/G_{13}>0$ solve the limiting equations. The derivatives in successive variables $p,x,y$ of the equations ordered $0,3,1$ have nonzero diagonal $G_{01},-g,-G_{13}$. The implicit function theorem gives positive proper hazards for all sufficiently small positive $\epsilon$. At zero, $R_2=g(gZ_2(12)-G_{21})<0$; strict quiet obedience persists. For each fixed such price at least two rivals of every player have positive stationary hazard. Thus prescribed absorption and absorption under every unilateral deviation occur almost surely, and native row shifts transfer exactly to the original terminal game. Long finite horizons converge uniformly over the deviator by geometric rival survival.

## Both exteriors on a family where every compulsory opening can fail

Here are compatible additional hypotheses for which the opposite price exterior also has a solution. Use $\Delta_i(T)=Z_i(T+i)-Z_i(T)$ for nonempty rival sets. Give 1 strictly positive increments whenever a leaf is present; give each leaf strictly negative increments whenever 1 is present. Require $\Delta_3(1)>0>\Delta_1(3)$. With 3 sure, require 2 to strictly prefer Wait even when 1 is absent, and require $\Delta_0(3)>0$. These are joint-entry conditions on any fixed W2 singleton matrix. They allow both leaf participating rewards at 02 to be positive, and allow $gZ_3(13)>G_{31}$. For instance every joining increment is freely assignable on top of its passive reward, including at singleton rivals, as in the [fixed-fiber construction](CODEX_CLASS_ALGEBRA__FREE_JOIN_INCREMENTS_ON_A_FIXED_SINGLETON_FIBER.md). The conditions imply the two hypotheses on rows 0 and 2 above.

Force 3 sure. Player 2 waits strictly. Player 1 wants to join exactly when 0 joins among pure rival actions; 0 wants to join exactly when 1 waits. Their unique mixed Nash point has both hazards in $(0,1)$, independently of the priced row. The conditional Quit offer of 3 tends to positive infinity as $s$ increases, because its price coefficient is the positive hazard of 0. To price its possible refusal, use any fixed individually finite continuation with 3's rivals quitting on distinct dates, ensuring only singleton rivals can win and a deviating 3 can meet at most one rival on a date. Choose 1 as the first such rival. Then a deviation following initial refusal can meet only 1 before absorption and no priced cell occurs. The complete Wait offer is bounded independently of $s$, giving an original equilibrium for large positive $s$.

For large negative $s$ every sure first-stage Nash opening with arbitrary continuation fails in this same example. With a leaf sure, player 1 joins strictly, and that leaf strictly wants to withdraw. With 1 sure the leaves wait strictly, 3 joins and 1 strictly wants to withdraw. With 3 sure the fixed unique rival mixture makes its Quit offer tend to negative infinity, whereas always waiting pays a bounded amount because 3's passive rewards are fixed. The stationary triple above therefore supplies a solution precisely where all four compulsory-player constructions can fail together. An intermediate interval of prices and unrestricted W2 completions remain open. No build or formalization is asserted.

## A stationary solution for every completion of row 3 on a common exterior of rows 0 and 2

Keep the joint-increment hypotheses on rows 0,1,2 in the preceding construction.
Drop every hypothesis on the higher rewards of row 3. Hold row 1 fixed. Move
the passive and participating entries $Z_0(13),Z_0(013)$ down together by
$L$, and move $Z_2(13),Z_2(123)$ up together by $U$. There exist finite
thresholds $L_*,U_*$, independent of row 3, such that for every
$L\ge L_*,U\ge U_*$ and **every** completion of row 3 the original game has
a uniform equilibrium. All singleton magnitudes stay fixed. The higher entries
of each pair shift in the same direction, so every imposed joining increment
stays fixed.

Let $t$ range from 0 to 1 as the hazard of 3, and keep 2 quiet. For each
$t>0$ solve $R_1=0$ in the hazard $a$ of 0. At $a=0$ its value is
$t[tZ_1(13)-G_{13}]<0$ since $G_{13}>0$ and $Z_1(13)<G_{13}$.
At $a=1$ it is the average of strictly positive increments on a rival set
containing 0. The equation has degree at most two in $a$, hence exactly
one simple root in $(0,1)$. This root $a(t)$ is continuous through $t=1$.
At $t=0$ the polynomial is $a[a Z_1(01)-G_{10}]$, strictly positive for
$a>0$ since $G_{10}<0$ and $Z_1(01)>G_{10}$. Thus $a(0)=0$ extends the
root continuously.

For row 0 let $p$ be the hazard of 1. Its equation is independent of $a$.
At $p=1$ the residual is strictly negative for every $t$ because
each rival set contains 1. At $t=0$ it is $p[p Z_0(01)-G_{01}]$,
strictly positive for $0<p<g$. At $(p,t)=(0,1)$ it is the strictly
positive increment at 3. Fix a common $0<p_*<g$ small enough that
$R_0(p_*,1)>0$ as well. At $p_*$ the change due to $L$ increases the
residual by $L p_* t(1-p_*)(1-t)$. It is nonnegative everywhere and
bounded below by a positive multiple of $L$ away from the endpoints.
The unshifted residual is already strictly positive near both endpoints.
Consequently a common finite $L_*$ makes $R_0(p_*,t)>0$ for every $t$.
The quadratic has exactly one simple root in $(p_*,1)$, continuously in
$t$, with $p(0)=g$. The pairs $p(t),a(t)$ now prescribe actual stationary
hazards throughout the interval.

For row 2 consider the entire compact rectangle $p_*\le p\le1$, $0\le t\le1$
with $a=a(t)$. At $t=0$ the unshifted residual is
$p[p Z_2(12)-G_{21}]<0$ since $Z_2(12)<G_{21}$ and $G_{21}>0$.
At $p=1$ its strict sign follows from the negative increments with 1
present. At $t=1$ the same follows from the strict Wait guards with 3 sure.
The change due to $U$ decreases the residual by
$$
 U(1-a)pt H_2,\qquad H_2=(1-a)(1-p)(1-t).
$$
Indeed only the exact rival set 13 is affected. The unshifted nonnegative
locus is compact and misses all three listed edges. Since $a<1$ throughout,
the displayed coefficient is bounded below there by a positive constant if
the locus is nonempty. By strict edge slack and compactness a common $U_*$
makes the residual strictly negative everywhere (equivalently take a compact
neighborhood of the nonnegative locus away from the edges). This choice works
simultaneously for every $L\ge L_*$.

It remains to insert the given, unrestricted row 3. If $g Z_3(13)\le G_{31}$,
use the solo solution above. Otherwise $R_3$ is strictly positive at $t=0$
on the chosen path. If $R_3$ is nonnegative at $t=1$, the sure action of
3 there is optimal. Otherwise continuity gives an interior zero. At either
chosen point all active and quiet players satisfy the stationary deadline
tests. Rivals absorb geometrically under every unilateral deviation, so the
signed terminal transfer applies as above. The construction supplies a full
row of unrestricted higher payoffs on a two-parameter exterior; the required
signs and thresholds in the other rows remain restrictive.

## An actual joint opening without either passive shift

Use the preceding joint-increment assumptions on rows 0,1,2 at their given
rewards, and $g Z_3(13)>G_{31}$. Take the actual geometric solo-1
continuation at hazard $g$, with the four-finite completion in the first
paragraph if needed. Its native assigned payoff is the singleton column
$G_{:1}$, while its true caps in physical order are
$$
 b=(G_{01},0,G_{21},gZ_3(13)).
$$
Only player 3 owes debt, strictly positive. Against each finite Nash head
priced at these four caps, its new debt equals joint survival times the old
debt, and all other players obey. Indeed the expected head-level loss is zero
for each player and the old payoff discrepancy enters exactly on the event
that all four wait. Limits using the four-finite completions retain all four
cap equations by continuity.

Every such head has $q_3>0$. With 3 quiet and a leaf active, 1 strictly
wants to quit: its cap is zero and it strictly gains by joining on each
nonempty rival set. A sure 1 makes both leaves strictly wait, a contradiction.
With all three other than 1 quiet, leaf 0's Wait guard requires $q_1\ge g$
(its Wait offer equals $G_{01}$ and its Quit offer is $q_1 Z_0(01)$).
At every $q_1\ge g$ the joining advantage of 3 is positive. At $q_1=g$ it
equals $g[b_3-G_{31}]$, and at $q_1=1$ it equals
$Z_3(13)-G_{31}>0$; the comparison is affine between these endpoints.

With 3 sure the three rivals play the unique static equilibrium described
above. If 3 weakly prefers Quit over the selected continuation, this head
eliminates all debt. Otherwise no such head has 3 sure. A finite Nash head
exists and every one now has $0<q_3<1$. A sure leaf would force 1 sure and
then force the leaf to wait. A sure 1 would force both leaves to wait,
whereas 1's joining advantage against just the properly acting 3 is
$q_3\Delta_1(3)<0$. Finally, if both leaves were quiet, this same strict
inequality would force 1 quiet, after which 3 would refuse its lone quit at
its positive continuation cap. Consequently all hazards are below one and
the prescribed probability
$$
 q_3[1-(1-q_0)(1-q_2)]
$$
of a joint exit by 3 and at least one leaf is positive. The conclusion is
about any full Nash opening over one fixed physical tail. Its proof uses
neither passive shift, any favorable guard for the quiet 2 along the previous
stationary path, nor a continuous selection of finite equilibria.

On the compact set of Nash heads the last probability and the joint survival
have positive minima in this strict refusal case. The Nash graph is closed
in the caps and the hazard cube, so slightly smaller positive bounds persist
throughout some neighborhood of the displayed caps. For any core-obedient
sole-3 physical tail there, prepending any full Nash head therefore supplies
a priced joint date and reduces its debt by a common factor strictly below
one. For a finite stack the exact factor is the product of survivals. At each
step the head is priced at the current full caps, which can change after the
first step. Recurrence in that neighborhood, or an argument controlling
costs over the excursions outside it, is still required for a whole-class
construction.
