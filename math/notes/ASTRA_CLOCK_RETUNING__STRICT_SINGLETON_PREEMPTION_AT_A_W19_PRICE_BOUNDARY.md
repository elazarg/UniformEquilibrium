# Strict singleton preemption at a W19 price boundary

On the printed W19 mask, fix any magnitudes and higher rewards, with positive infimum
$g$ of the maximum native terminal regret on four-finite private clocks. A signed
counterexample supplies such a native gap. Denote the original price
$G_{03}$ by $c>0$. There exist **two separate solved boundary games** with all three
rival rows unchanged. At every materially reached restart of every sequence of
approximate solutions of the lower boundary game, a best original response of 0
exposes a block of strictly preempted rival-3 arrivals. On that block the actual
prescribed outcome is exactly singleton 0. At the upper game there is a block of
actual prescribed singleton 3. The lower conclusion uses one additional matched
receipt; the upper conclusion is the established single-price result.
[Single-price theorem](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md)

Write $J=Z_0(03)$. Parameterize the lower ray by $z\le c$, setting
$G_{03}=z$ and $Z_0(03)=J+z-c$; parameterize the upper ray by $z\ge c$,
setting $G_{03}=z$ only. The remaining 43 higher rewards stay fixed throughout.
The positive-gap component of the original price has solved ends $c_-<c<c_+$.
Indeed, the Lipschitz bound for maximum regret is uniform over calendars on either
leg. The necessary W19 singleton interval for failure is bounded above and has
strictly positive lower endpoint independently of all higher receipts. Both
ends here therefore still have a weak blocker in every row, and the usual clock
completion permits four-finite approximants. In particular the mechanism does not
assume that the two boundaries select the same rivals or the same prescriptions.

Fix one materially reached restart, meaning pre-date survival has a fixed
positive lower bound along its approximants. Conditional full boundary regrets
are $o(1)$ by copying the prescription until this restart. Under the unchanged
three rival payoff rows their original conditional regrets are likewise $o(1)$,
and 0's original conditional regret is at least $g-o(1)$. Use independent
conditional clocks $D_i$. For a test deadline $t$ of player 0 its lower-leg
coefficient is exactly
$$
 K(t)=\Pr(D_3\le t,\;D_3<D_1,D_2).
$$
A tie between 0 and 3 now receives the same price increment as singleton 3.
Against the prescribed 0 clock the coefficient is $\mathbb E K(D_0)$.
For **every** $o(1)$-optimal original deadline $t$, subtract the lower boundary
comparison to get
$$
 K(t)-\mathbb E K(D_0)\ \ge\ g/(c-c_-)-o(1).
$$
Decompose this expectation according to the ordering of $D_0,D_3,t$. It is at
most $\Pr(D_0<D_3\le t,\ D_3<D_1,D_2)$. The old first exit on this event
is strictly solo 0, even when $D_3=t$. If the 0 clock is moved to $t$, the
new outcome on this event is solo 3 for $D_3<t$ and exactly 03 for $D_3=t$.

In fact the replacement $\max(D_0,t)$ achieves the original cap up to $o(1)$.
The companion replacement $\min(D_0,t)$ is an advance, so its boundary gain
is at most $o(1)$ and its coefficient gain is nonpositive. Since $c>c_-$, its
original gain is also at most $o(1)$. For any fixed rival clocks, the gains of
these two replacements sum to the gain of $t$, by the two-point multiset
identity for minimum and maximum. This proves the claim, and permits leaving
the originally later private draws in place. A late finite near-maximizing
deadline can be used in lieu of literal Never because the unchanged rivals are finite.

At $c_+$ the unpaired coefficient is $\Pr(D_3<t, D_3<D_1,D_2)$. Reversing
the comparison gives $\Pr(t\le D_3<D_0,D_3<D_1,D_2)\ge g/(c_+-c)-o(1)$,
as in the single-price theorem. Here $\min(D_0,t)$ is an original near-best
advance. Its newly created outcome on the marked event is solo 0 or 03.
All estimates concern actual independent clocks and unrestricted original caps.

The two rival triples are each original-obedient before the respective
replacement. After it, 0 is original-obedient up to vanishing error; some rival
then has original regret at least $g-o(1)$. The named singleton transfers concern
only the marked events. Other histories may change other payoffs, and no identified
rival is guaranteed to remain obedient after 0 moves. The construction leaves
the original-row completion and the full W19 existence question open.

## What a source must do away from three explicit singleton prices

Use the positive magnitudes $a,b,d,e,f,g_2,h,i,j,k,l$ in the row convention
of the single-price theorem, writing $g_2=G_{20}$ to distinguish it from the
regret floor. At a failed original price its two finite cofactor bounds are
$$
 L=bjf/(dl-je),\qquad U=afj/(dk),\qquad 0<L<c<U.
$$
A boundary price $z$ on either ray belongs to $[L,U]$. If $L<z<U$ and
$\det G(z)\ne0$, every sequence of four-finite boundary solutions has,
after subsequence extraction, one of the following physical features.

* Total probability of a prescribed exit by at least two owners stays bounded
  away from zero.
* A date with pre-date joint survival bounded away from zero has one owner
  $j'$ quitting with probability bounded away from zero and all other hazards
  tending to zero. A quiet owner $i'\ne j'$ has assigned boundary continuation
  payoff bounded strictly below zero and $Z_{i'}(\{i',j'\})<0$ at the boundary
  table. At this very date the appropriate named-singleton preemption estimate
  above holds on the original independent conditional clocks. When $i'\ne0$,
  its negative assigned payoff and negative joining payment are also original.

Here and below a boundary solution sequence means vanishing full regrets.
The exceptions $L,U$ and the at most one root of $\det G(z)$ depend only on
the eleven retained singleton magnitudes. The determinant is affine in $z$
and is positive at $c$ under the failure hypothesis.

First there is no continuous singleton path at such $z$. A homogeneous
complementarity support cannot have size one (every column has a hostile
outsider), two (all reciprocal entries are nonzero), or four (invertibility).
On 012 row 2 sees two positive receipts, and on 123 row 1 does. On 013
the three active zero equations require $z=U$. On 023, writing the
unconditional owner-2 mass as $y>0$, the row-3 and row-0 equations fix
the masses of 0 and 3 to $ly/j$ and $by/z$. The omitted row-1 payoff is
$(e+fb/z-dl/j)y<0$ because $z>L$. The directed graph on opposite-sign
comparisons has only the 023 cycle: 0 to 2 to 3 to 0. On its tour starting
with 0, let $x,y,w$ denote the total masses of 0,2,3 over all tours.
Neutrality of 0 at that start gives $w=by/z$. Neutrality of 3 at the
start of its phase gives $x=ly/j$, because the remaining 0 and 2 masses
then both have the same strictly positive next-tour scale. Again omitted
row 1 receives a strictly negative amount at the start of the cycle.
The [finite singleton-path criterion](../exports/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md)
exhausts continuous paths, including for singular proper principal matrices.

Suppose now that total joint incidence tends to zero. Parameterize each
calendar by cumulative unconditional first-exit probability on $[0,1]$,
linearly interpolating during each physical date. The vector $y(u)$ of
remaining singleton masses, after taking a uniform subsequential limit, is
nonincreasing, has 1-Lipschitz coordinates, and sums to $1-u$. Thus
$x=-y'$ belongs to the simplex almost everywhere. Write $W=G(z)y$.
At each date endpoint the unnormalized prescribed native continuation is
within $M$ times total joint incidence of the corresponding linear singleton
expression, where $M$ bounds all absolute boundary receipts.

Suppose all materially reached conditional prescribed payoffs have
nonnegative lower limits. Then $W\ge0$ by interpolation; small reach
cannot carry an unnormalized negative value bounded away from zero.
Also $W_i x_i=0$ almost everywhere. Here are details that allow either
sign of the joining entries. On a prefix with joint survival $S\ge\eta>0$,
the assigned conditional value of $i$ is within $o(1)/\eta$ of its
conditional full cap $B_i$. For its immediate offer $Q_i$, the sum
$\sum S q_i(B_i-Q_i)$ over dates is bounded by its original full
boundary regret by the stopping Bellman telescoping inequality. Moreover
$\sum S q_i |Q_i|$ is bounded by $M$ times the total joint incidence,
since an immediate quit can pay a nonzero native amount only with a rival
present. Finally $\sum S q_i\le1$ since these are reached participations.
These estimates give vanishing integral of the absolute unnormalized
left-endpoint continuation against the singleton-$i$ exit mass on each
such prefix. The interpolation error is also negligible: the diagonal is
zero, and the product of two different singleton exit masses at a date is
bounded by $S q_i q_j$, whose sum is bounded by total joint incidence
for each fixed pair. Uniform convergence of the remaining-mass functions
and weak convergence of their associated finite measures now give
$\int_0^{1-\eta}|W_i|x_i=0$, and then let $\eta$ decrease to zero.
This constructs the excluded singleton path.

Consequently some materially reached pre-date assigned value is uniformly
negative on a subsequence. Choose its row $i'$ constant. Its immediate offer
is bounded above by its cap, hence is also uniformly negative. With
vanishing total joint incidence and material survival, no two hazards at
these dates can have positive limits. A nonzero offer requires at least
one rival with positive limiting hazard. Extract a common such $j'$ and
pass to the limit: the own singleton pays zero and the sole surviving term
in the immediate offer is the limiting hazard of $j'$ times
$Z_{i'}(\{i',j'\})$. This gives the asserted strict joining comparison.
The argument works on either price ray before any replacement of owner 0.

## A prescribed 03 pair on the special positive-Never minimum, or a jump to zero

The [prescribed-coalition and Never minimum theorems](CODEX_ROOT__SURVIVAL_AT_CUTS_OF_A_SIGNED_MINIMUM.md#choosing-the-physical-coalition-before-selecting-the-counterexample)
already give a material chosen atom at every selected sole-debtor minimum,
and a separate signed-shift alternative giving both that atom and Never
at every minimum. We reuse their fixed-law backward price comparison.
Here the price is specifically one W19 receipt, and the new alternative
asks when the prescribed atom survives the positive *common* quadratic
raise that furnishes the two designated escape packets.

Fix the centered native table and write $s_0=Z_3(03)$, now varying this
single entry to $s\ge s_0$ with all 43 others fixed. Large positive prices
give an absorbing original equilibrium against every unilateral replacement:
the [named-supplier theorem](ASTRA_NAMED_PAIR__A_POSITIVE_STATIONARY_EXTERIOR_AND_A_FINITE_W19_PRICE_RETURN.md)
applies with recipient 3 and supplier 0 since 1 and 2 have reciprocal
positive comparisons. Suppose the base signed game fails. Let
$A(s)=\inf_{\mathrm{absorbing}}D_s$ be the native full SUM regret on
absorbing calendars, and define
$$
 v(s)=\min\{\nu(x):D_s(x)=0\}.
$$
Here $x$ is in the compact closure of actual unrestricted independent-clock
laws, with their prescribed outcome laws and all four compact convex
response-law sets retained; $\nu$ is the prescribed Never probability.
The same carrier works at all prices, $D_s$ is continuous in its arguments,
and the all-Never point always has native debt zero. At fixed $s$ the
following equivalence is exact:
$$
 v(s)=0\quad\Longleftrightarrow\quad A(s)=0 .
$$
The reverse implication follows by compactness. In the forward direction
a zero-debt, zero-Never limit can be approximated by actual clocks. Move
the smallest individual Never probability, at most $\nu^{1/4}$, to a
finite date. This makes the profile absorbing at a uniform vanishing cost
in all full payoffs and response caps. On W19 the weak blockers then
supply four-finite approximations for signed transfer. Thus $v_0=v(s_0)>0$
and $v(s)=0$ at sufficiently large $s$. The function $A$ is Lipschitz
and $v$ is lower semicontinuous by compactness.

Suppose first that there is a price $s>s_0$ with $0<v(s)<v_0$. At the
base price the compact slice $\nu\le (v_0+v(s))/2$ has a strictly positive
minimum native debt $\kappa$. Returning to the base price can only lower
caps because a single positive increment is removed. For every point of
the common carrier this gives
$$
 D_{s_0}(x)\le D_s(x)+(s-s_0)\mu_x(03).
$$
In particular **every** zero-debt native minimum-Never point at $s$
charges the exact pair 03 by at least $\kappa/(s-s_0)$.

Now add the same $t>0$ to all finite receipts of all four rows at $s$.
Its actual unrestricted full SUM objective is $D_s+4t\nu$. Every
minimizer as $t\downarrow0$ approaches the compact set of zero-debt
minimum-Never points: comparing with that set gives $D_s\le4t v(s)$,
$\nu\le v(s)$, and every cluster point has zero debt. In particular all
minima for every sufficiently small $t$ have $\nu$ bounded away from
zero and $\mu(03)\ge\kappa/[2(s-s_0)]$. Since $A(s)>0$, the quadratic
support argument of [the one-escape theorem](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)
can select its special common raise within this very small range. On that
same table and minimum law the designated exact pair 03 supplies both
the early tail-escape and the source-preserving uniform escape packets.
The [specified-terminal criterion](ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW.md)
uses its positive mass and cardinality two; this argument needs no sign
of the pair's total participant surplus. The creditors and later stream
are those of the new raised table, not the starting signed table.

Otherwise consider the first finite price $s_*>s_0$ at which $A=0$.
It exists by continuity and the exterior. On the entire interval
$[s_0,s_*)$ one has $v(s)\ge v_0$, followed by $v(s_*)=0$. At this
solved boundary all absorbing zero-debt sources charge 03 by the same
compact-slice inequality, now using $\nu\le v_0/2$. In addition, limits
of minimum-Never zero-debt sources from the left give a zero-native-debt
source at $s_*$ with $\nu\ge v_0$; its 03 mass need not meet the same
bound. These two sources need not coincide. This jump-to-zero case and
the consumption of a designated 03 packet in the first case remain open.
Increasing multiple receipts at one outcome $S$ gives the identical
alternative with the increment sum in place of $s-s_0$.

## One original debtor and two competing material pair expenditures

At any failed W19 input, keep all singleton magnitudes and all other
rows fixed and raise the two participating prices $Z_3(03),Z_3(23)$
by $(u,v)\ge0$. There is a common finite critical price vector, with
$u,v>0$, at which one of the following occurs. Each calendar below
solves that critical table in the limit with individually finite clocks,
and each response is a full near-best original response of player 3.
The other three players obey at the original table along each such sequence
before player 3 moves. [Independent review of the two-price alternatives](../feedback/ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY__BY_ASTRA_PRICE_CLIFF.md).

* On one calendar one response decreases the probability of both exact
  03 and exact 23 by positive amounts. This calendar has material actual
  singleton 3 as well as both pairs. If the two pair witnesses occur on
  the same date, exact 023 is material there too.
* There are two different limiting laws at that same price with opposite
  dominant pair expenditures. On the first, one response decreases the
  probability of exact 03 by at least $2g/(3u)$ in the limit while the
  weighted decrease on exact 23 is below $g/3$. On the second the labels
  and price weights are interchanged. Here $g>0$ is the original infimum
  maximum regret on four-finite clocks. The two laws in this statement
  may distinguish their complete response sets as well as prescriptions.

To obtain the solved exterior apply the
[named-supplier degree argument](ASTRA_NAMED_PAIR__A_POSITIVE_STATIONARY_EXTERIOR_AND_A_FINITE_W19_PRICE_RETURN.md)
on the positive axis $e_3$. The complement of 30 is the reciprocal-positive
pair 12; the complement of 32 is the reciprocal-negative pair 01.
Thus on each extreme price direction there is a nonzero-local-degree zero
with the corresponding supplier present. For an interior direction
$\theta=u/(u+v)$, any nonzero-local-degree zero suffices: 3 and at
least two rivals are positive, so at least one of 0,2 occurs.
On the scaled stationary equations $q=x/(u+v)$ the only new leading
term is
$$
 H_\theta(x)e_3=(\theta x_0+(1-\theta)x_2)(x_0+x_1+x_2)e_3
$$
subtracted from $Gx$. It is strictly positive in its scalar component
at the selected zero for every limiting price direction, including the
axes by the specific axis choices. The cited local degree transfer via
$x\mapsto x/H_\theta(x)$ gives genuine stationary solutions for every
sufficiently large $u+v$. Indeed any sequence of exceptions has a
convergent direction, and its scaled fields converge uniformly on the
fixed compact local degree neighborhood for that direction. These
solutions have at least three positive hazards, permitting late individually
finite completion without changing any limiting cap.

Parameterize the closed price triangle by $(u,v)=t(\theta,1-\theta)$,
$0\le t\le T$ for a uniform exterior cutoff $T$. The infimum maximum
regret on four-finite calendars is continuous, positive on the bottom
and zero on the top. Use the [level-contour argument](ASTRA_UNRESTRICTED_FIN4__WHICH_PRICES_ONE_W14_CALENDAR_CAN_SOLVE.md#taking-the-two-original-gains-at-a-genuine-price-boundary)
to obtain a compact connected set of genuinely critical zero prices
meeting both axes. Over each price retain all limiting pairs $(x,\nu)$
where $x$ is its full-payoff-law carrier point of zero regret and
$\nu$ a maximizing original response law of 3 for that same point.
This graph is compact: the response sets are part of the carrier and
support functions are continuous. Mixed deadlines remain private.
Write $\mu$ for $x$'s prescribed law and
$$ X=u[\mu(03)-\nu(03)],\qquad Y=v[\mu(23)-\nu(23)]. $$
Priced obedience implies $X+Y\ge g$ on *every* graph point, since
the other three original rows remain obedient. These are signed
expenditures, and either can individually be negative. Prices
admitting $X\ge Y$ form a compact set, as do those admitting $Y\ge X$.
They cover the connected critical set and have strict opposite
orderings at the two axis endpoints. They intersect off both axes.
If some graph point there has $\min(X,Y)\ge g/3$, it gives the
simultaneous branch. Otherwise the two witnessing points have opposite
strict orderings, with their smaller coordinate below $g/3$ and their
larger above $2g/3$. They cannot be selections over the very same
full carrier point, because the optimal response face is convex and
interpolating their responses gives $X=Y\ge g/2$.

For the same-calendar physical conclusion, if the total mass of an
exact pair is $b>0$, writing its date masses $a_n$ gives
$\sum_n\sqrt{a_n}\le1$ by independence and Cauchy–Schwarz on the two
individual clock atom sequences. Thus a date has pair mass bounded
below in any approximating sequence. Select such dates for each pair
on the simultaneous branch. If they coincide, exact stage probabilities
satisfy $P(03)P(23)=P(3)P(023)$, including the identical pre-date
reach and quiet-1 factors on the two sides. Every factor is at most one,
giving both singleton and triple floors. Otherwise the earlier pair is
followed by material pre-date reach to the later pair, so every individual
Continue probability at the earlier date is bounded below by that reach.
Dropping the earlier partner of 3 therefore recovers an exact 3 singleton
with a positive floor. All these masses are prescribed on the critical
calendar before editing player 3. The response improves player 3 on
the original rewards; preserving the rivals' obedience after this edit
and resolving the two-source alternative remain open.

There is a pathwise conclusion for the very same maximizing replacement.
Couple the prescribed and replacement clocks of 3 independently of the
unchanged rivals, keeping the three rival draws identical in both plays.
If an original exact $3j$ at date $d$ is lost, where $j=0$ or 2, the
replacement stops either strictly before $d$ or strictly later than $d$.
In the first case its new exit is exactly singleton 3; in the second
it is exactly singleton $j$. The lower bound on the net decrease is
also a lower bound on such actual losses (gains of the pair elsewhere
can only reduce the net decrease). In the simultaneous case both kinds
of original pair are thus converted into named singleton outcomes with
positive mass by one near-best original private-clock replacement. This
asserts no monetary sign for the other players' receipts on changed histories.

At every materially reached restart of every sequence solving the common
critical price the three unpriced rows retain negligible original debt.
Consequently $X+Y\ge g-o(1)$ again for any near-best original reply there,
and some exact 03 or exact 23 must have a uniform positive conditional
mass. This restart statement alone does not keep both individual pair
floors positive on every successive tail.
