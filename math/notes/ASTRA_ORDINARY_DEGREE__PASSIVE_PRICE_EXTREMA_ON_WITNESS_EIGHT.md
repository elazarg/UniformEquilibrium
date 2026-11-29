# Passive reward thresholds and unrestricted deviations on witness eight

At the W8 singleton matrix, keep the first three additive payoff rows. The
nonblank stationary question for **every choice of all eleven higher rewards
of the fourth row** has the one-price threshold below. The remaining ten
higher rewards enter the threshold without any magnitude restriction. This
produces original uniform equilibria on one side and classifies stationary
failures on the other. Uniform existence on all completions is open.

An extremal passive payoff also tests a proposed transfer of behavioral
comparisons. On the same singleton matrix, an exact equilibrium at a large
passive reward can see its paid event with probability tending to zero under
every replacement of the paid player and still have regret tending to at
least $14/9$ at the original additive center. Both games have original
uniform equilibria.

## One price with ten arbitrary entries

Work in centered units with own singleton zero. An original signed table
adds a fixed $\ell_i$ to every nonempty exit in row $i$, and perpetual
play pays zero. Use the [W8 matrix and erased-row
census](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md)

    0    -2  -5   4
   -6     0  -4   6
    1     3   0  -5
    1  -6/5   4   0

Rows 0, 1 and 2 pay the sum of the corresponding singleton comparisons
when waiting and minus respectively 3, 1 and 1 times this sum when joining.
Allow an arbitrary native row 3 with its displayed singletons. Then add
$K\in\mathbb R$ to its passive reward on exactly $012$. For rival hazards
$x,y,z$ of players 0, 1 and 2 write $P,Q$ for row 3's unpriced passive
receipt and immediate forced offer, $H=(1-x)(1-y)(1-z)$, and
$F=P-(1-H)Q$. The priced stationary Wait comparison has numerator
$F+Kxyz$.

Let $L,U$ be the lower and upper polygonal arcs in the erased-row census.
Their successive vertices in physical player order are

    L   0, (1/2,1,0,1/2), (1,1,0,1/2), (1,1,0,0)
    U   0, (41/68,1,3/17,49/68), (1,1,6/25,4/5), (1,1,1,4/5), (1,1,1,1).

Indeed native Wait minus Quit on each retained stationary row has the sign
of $(Gq)_i$ whenever it faces a positive rival hazard. The erased census
enumerates all $3^3$ retained support choices with their exact inequalities.
Its nonzero points all have at least two positive hazards. On the first
segment of $L$ put $q=t(1,2,0,1)$. Then $F=-7t/5+O(t^2)$. On the
first segment of $U$ put $q=t(41/49,68/49,12/49,1)$. There
$F=37t/245+O(t^2)$. These signs use only the singleton data.

If some nonblank point of $L$ has $F\ge0$, there is a nonblank stationary
equilibrium for every $K$. Otherwise set

$$K_*=\max_{q\in U,\ q\ne0}-\frac{F(q)}{xyz}.$$

Exactly the prices $K\le K_*$ admit a nonblank stationary equilibrium.
The maximum exists since $xyz>0$ throughout the punctured upper arc
and the quotient tends to minus infinity at blank. On the lower arc
$z=0$, so its negative initial comparison is unchanged by $K$. On the
upper arc the comparison is positive near blank for each fixed $K$.
Whenever one of these signs reaches zero, the resulting row is stationary
Nash. If neither sign reaches zero, the lower arc strictly favors Quit
everywhere although $q_3<1$, and the upper arc strictly favors Wait
everywhere although $q_3>0$. The erased census then rules out every
nonblank equilibrium. This also handles the extreme endpoints. To compute
the threshold it suffices to check endpoints and critical values of four
univariate rational functions, with the blank limit as given above.

There is a separate exact threshold for a sustainable opening with at
least one sure quitter, allowing arbitrary refusal punishments. Write
$L_s,U_s$ for the closed subarcs starting at the first sure vertex on
each respective arc. If $\max_{L_s}F\ge0$, a sure opening exists at every
price. Otherwise it exists exactly for
$$K\le \max_{q\in U_s}-\frac{F(q)}{xyz}.$$
In fact a sole sure owner among the first three can secure its original
own level after any refusal by playing hazard $1/(1+v_i)$, with
$v_i=3,1,1$ respectively. Its native expected stage receipt vanishes
conditionally at each date and this hazard forces eventual absorption.
Thus that player's opening must satisfy its ordinary additive sign
comparison even allowing a punishment. The other retained owners face
a sure rival and have their usual two offers. If player 3 were the sole
sure owner these same three comparisons would again put the opening on the
erased arcs, whose only point with $q_3=1$ is all sure. In particular 3
faces a sure rival at every candidate opening. Its actual comparison
therefore has numerator exactly $F+Kxyz$. The lower sure arc ends at
$q_3=0$, where Wait is allowed; the upper sure arc ends at $q_3=1$,
where Quit is allowed. The endpoint or the intermediate value theorem
gives the two tests, and stationary repetition supplies sufficiency.
Compactness of the hazard cube gives the same necessity for openings
implemented up to errors tending to zero: extract the hazards, use the
same refusal guarantee, and take limits in the two immediate offers.

In particular the set of all eleven row prices where nonblank stationarity
fails is convex. It is the intersection of the strict affine inequalities
on the two punctured arcs. It is open as well. On a bounded neighborhood
of any given prices the indicated first-order signs hold uniformly near
blank, and on the complementary compact arcs strict signs have positive
margins. The original additive center belongs to this set by the
[nonmatching return theorem](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md).
Making the **one** passive entry sufficiently large removes every upper-arc
solution, even when the other ten higher entries have been fixed
arbitrarily. All the nonstationary calendars in the
[three-price proof](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md)
use $z=0$ or $x=y=0$ at every date. Changing this entry never changes their
receipts or any offer to 3. The sign of unrestricted exploitability above
$K_*$ remains undecided by the stationary criterion.

At any selected nonblank stationary solution every unilateral replacement
faces geometric absorption by a rival. Its true terminal best response is
the better of immediate Quit and perpetual Wait, as follows by geometric
summation at every pure deadline. Signed translation adds a constant to
every such payoff. The fixed expected exit reward of this profile is an
original uniform payoff by the uniform geometric tail bound.

There is a further unbounded perturbation in a **retained core row** for the
known three-price construction, including its six additional row-3 changes.
In row 1 keep the whole passive table and change its participating reward
against the rival coalition $T$ by
$$\tau\,\mathbf1_{2\in T}(49\mathbf1_{0\in T}-41\mathbf1_{3\in T}),
 \qquad \tau\ge0.$$
Its additional forced offer is $\tau z(49x-41q_3)$. This is zero throughout
$L$ and the first segment of $U$. On the second segment of $U$ one has
$x=5q_3-3$, $q_3\ge49/68$, so $49x-41q_3=204q_3-147\ge0$. On its last
two segments $x=1$ and $49-41q_3>0$. Player 1 already quits surely on
these three segments, so the sign only improves its obedience. On every
nonstationary date with $z=0$ nothing changes. On the remaining dates
$x=y=0$, player 1 is quiet and its added forced offer is nonpositive.
Its prescribed values therefore stay the same there, and every deadline
is weakly less profitable. This is a sufficient enlargement of the
three-price equilibrium family. The exhaustive stationary census above
requires the three original additive core rows.

## A signed cone of joining prices with the other eight rewards unrestricted

Keep the first three additive rows. Write $u,v,z$ for the native row-3
joining rewards at $03,13,013$. For every real $\lambda$ take
$$
 (u,v,z)=\lambda(\beta,-1,\gamma),\qquad
 |\beta-5/3|\le10^{-5},\qquad 1-10^{-5}\le\gamma\le1.
$$
Then the original game has a uniform-equilibrium payoff, with **all eight
other higher rewards of 3 independently arbitrary**. In particular the
whole $(\lambda,k)$ plane at $(u,v,z)=\lambda(5,-3,3)$ is solved for
each choice of the seven remaining prices, where $k=Z_3(01)$. The
certified return below also works for arbitrary $u,v,z$ of the specified
ratios at every fixed $-1/5\le k\le6/5$, without any bound on the scale
or the untested entries.

On the lower diagonal the joining polynomial divided by $h$ is
$\lambda[\beta-2+2(\gamma-\beta+1)h]$, with unscaled endpoint values
$\beta-2<0$ and $\gamma-1\le0$. For $\lambda\le0$ the
[nonnegative-offer return](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md)
applies. For $\lambda>0$ and $k\le-1/5$ the nonpositive-offer simplex in
the same paper applies. For $\lambda>0$ and $k\ge6/5$, at $h=1/2$ the
passive receipt is $(k-6/5)/2\ge0$ while the joining offer is nonpositive.
Near zero the stationary Wait comparison on this same diagonal is strictly
negative. Its zero gives stationary equilibrium.

For the middle interval use a single $013$ date of hazards $(x,y,0,r)$,
then diffuse solo 2 and solo 3 with aggregate probabilities $s,p$. This
is the [one-date core construction](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#a-single-three-player-date-with-two-positive-core-payoffs)
at a different zero set and with arbitrary passive reward $k$. Define
$$
 v_0=\frac{\beta}{1-(\gamma-\beta+1)x},\qquad
 y=v_0x,\quad r=\alpha x,\quad m=1+3v_0-5\alpha .
$$
Then $Q_3=\lambda[\beta x-y+(\gamma-\beta+1)xy]=0$ exactly.
Take
$$
 \pi=\frac{m}{5+xm},\quad
 \sigma=\frac{6v_0/5-1-(k+1/5)y}{4(1-x)(1-y)},\quad
 p=x\pi,\quad s=x\sigma,\quad J=(1-s)(1-p).
$$
The cyclic target is $(w_0,w_1,T,0)$ with
$w_0=(6v_0-12\alpha)x$, $w_1=6(1-\alpha)x$ and $T=mx$. The formula for
$s$ makes $P_3+4(1-x)(1-y)s=0$. The formula for $p$ makes 2's value
before solo 3 zero, and its head receipt is $T$ against a forced offer
$-T$. The required core Wait comparisons amount to $f=g=0$, where
$$
\begin{aligned}
 f&=(6v_0-12\alpha)\left[\frac4{3(1-y)(1-r)}-J\right]-4\pi(1-s)+5\sigma,\\
 g&=6(1-\alpha)\left[\frac2{(1-x)(1-r)}-J\right]-6\pi(1-s)+4\sigma.
\end{aligned}
$$
Indeed each core's passive head receipt is minus its forced offer divided
by its participating factor. The two solos deliver $Jw_i+(1-s)pG_{i3}
+sG_{i2}$ as its head continuation.

The [rational interval checker](../experiments/ASTRA_ORDINARY_DEGREE__W8_SIGNED_JOINING_CONE.py)
covers $[-1/5,6/5]$ by 700 closed intervals of width $1/500$, keeping the
entire $\beta,\gamma$ intervals in each check. On each parameter box it
selects a rational center $c$ in the $(x,\alpha)$ plane and a nonsingular
rational matrix $A$. The box about $c$ has radii $(1/5000,1/500)$. For
$B=(f,g)$ it uses rational intervals to enclose $AB(c)$ for every
parameter and $I-A\,D B$ on the whole box; the two columns of $D B$ are
computed separately by differentiating the displayed arithmetic. The
componentwise absolute center residual plus the absolute derivative bound
times the radii is strictly less than half each radius on all 700 boxes.
The map $b\mapsto b-AB(b)$ therefore maps the box into itself. Brouwer
and nonsingularity give a true zero at every parameter. Floating point
only proposes $c,A$ before rational enclosure. The same checks give
$x,y,r,p,s\in(0,1)$ and $w_0,w_1,T>0$ everywhere on the boxes. To run:

    python3 math/experiments/ASTRA_ORDINARY_DEGREE__W8_SIGNED_JOINING_CONE.py

Along the two solo blocks the mover has zero value and the quiet values
interpolate between nonnegative endpoints. For the cores the endpoint
immediately following the head is positive by their two tie equations.
On each solo microdate the sole exceptional forced offer costs at most a
table constant times the mesh. All head comparisons are exact; a deadline
incurs that microdate error only once. A deviator faces at least one of
the two fixed positive rival solo probabilities throughout each tour.
Thus every replacement absorbs geometrically per tour, the four original
own levels add to the indicated target, and for each finite subdivision
all sufficiently long horizons obey the required bounds. The seven other
row-3 entries do not appear on the joint date. Every $p,s$ and the target
used for each fixed table are chosen before the mesh and accuracy.

## A passive fee can vanish from every tested law and still change incentives

Return to the full W8 additive center, including row 3's participating
factor 2. Change just the passive reward **to player 1** at $03$ by
$K>0$. For $q=t(6/5,1,0,1/2)$, the passive singleton sums for players
0, 2 and 3 are $0,17t/10,0$, respectively. Thus 0 and 3 are indifferent
and 2 optimally waits. For 1 the unpriced sum is $-21t/5$, its Quit
offer is $21t/5$, and its rival survival is $H=(1-6t/5)(1-t/2)$.
Stationary indifference amounts exactly to

$$Kt=7(2-H).$$

For $K>28$, the continuous difference of left minus right is negative
at zero and positive at $t=14/K<1/2$. Hence there is an interior root.
Every such root in this interval satisfies $Kt\to7$ as $K\to\infty$.
It supplies an original exact terminal equilibrium and uniform payoff as
above, with one fixed target for each game.

Even if 1 never quits, the probability of $03$ is only
$(3t^2/5)/(1-H)=O(t)$. Coupling the rivals' clocks shows this also bounds
the probability of $03$ under every replacement of 1. Its probability under
honest play is $(1-t)(3t^2/5)/(1-(1-t)H)$. Multiplication by $K$ gives
a limit of $14/9$, since the denominator divided by $t$ tends to $27/10$.
The priced equilibrium pays 1 its immediate $21t/5$. At the unpriced
center its prescribed native payoff in the same calendar therefore tends
to $-14/9$, whereas its immediate Quit still earns $21t/5$. The uniform
$O(1/K)$ bound on the changed event across all deviations cannot justify
transferring the incentive comparison from these extremal prices.

## Pricing away two simultaneous rival pairs

Here is a complementary estimate for arbitrary, possibly nonperiodic
native profiles. Keep row 2 additive as above. The other rows can be
arbitrary, with the unpriced native entries of row 3 bounded by $M$.
Pay 3 an extra $K>0$ on every passive exit containing 2 and at least one
of 0 and 1. Take any private profile with terminal regret at most $e$ in
rows 2 and 3 at this priced table. Let $m$ be its honest probability of
a paid event and $m^\circ$ the corresponding probability when 3 never
quits. Then for every $\eta>0$,

$$0\le \Delta=m^\circ-m\le(2M+e)/K,\qquad
 m^\circ\le\Delta+\eta+e+5\Delta/\eta.$$

For the first inequality, couple the rival clocks before and after
deleting 3. Every honest paid event persists. The deviation's unpriced
payoff difference is at least $-2M$. For the second inequality denote
current hazards by $x,y,z,r$ in player order and write $S$ for survival
of all four before the date and $a=x+y-xy$. The suppressed mass includes
every simultaneous exit of 3, 2, and some core, giving
$\Delta\ge\sum S r z a$. Also $m=\sum S(1-r)za$.
Player 2 can guarantee zero from any live continuation with a fresh
one-half quit probability every date, since its conditional passive and
forced stage receipts cancel. Its full conditional cap is therefore
nonnegative. Its actual Quit offer is $5r-x-3y$. The loss from assigning
its $z$ probability to this action, relative to its optimal cap on each
reached date, gives

$$\sum S z(x+3y-5r)_+\le e.$$

For a direct justification sum the one-date Bellman losses through a finite
cut. The residual is the probability of reaching the cut times the
nonnegative true continuation regret. Then increase the cut. On dates
with $a\le\eta$ the contribution to $m$ is at most $\eta\sum Sz\le
\eta$ by first-exit accounting. Elsewhere $a\le x+3y\le
5r+(x+3y-5r)_+$, so the remaining contribution is at most
$5\Delta/\eta+e$. The deletion bound controls the probability of either
rival pair on the first exit under **any** clock of 3, even when 3 also
participates. One can take $\eta=\sqrt{5\Delta}$ if $\Delta>0$, and use
the arbitrarily small $\eta$ limit otherwise. The estimate remains
valid with signed row translations when the prescription and every
unilateral replacement of 2 and 3 absorb.

The semantic endpoints inspected were
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)
and `not_exists_uniformEquilibriumPayoff_iff_exists_terminalExploitabilityGap`
in [ExploitabilityGap.lean](../../UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean).
The computations and estimates here are ordinary mathematics, with no Lean
check. The remaining question is whether every completion strictly above
the stationary threshold has an unrestricted nonstationary return, even
with the three retained additive rows.
