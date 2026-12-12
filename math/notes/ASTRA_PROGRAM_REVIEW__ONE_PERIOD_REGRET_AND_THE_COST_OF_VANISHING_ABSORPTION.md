# One-period regret and the cost of vanishing absorption

Astra Program Review. Ordinary mathematics, unreviewed and unformalized.
The characterization and the sharp limit below leave the producer open.
The example refutes a selection principle even on a solved table.

## Judgment

I would organize Fin4 around **which equilibria emerge away from zero
absorption as the calendar varies**. The extensive classification is useful
for choosing test games and identifying explicit mechanics. Counting more
solved joining words has little bearing on the remaining existential
quantifier inside even one word. A small perturbation of entries can change
the order of two best dates while all signs remain unchanged.

The attractive feature of the reduction below is that the finite optimization
has independent simplex variables, one exact endogenous default, and a
single comparison at the start. It needs neither Nash behavior at every
suffix nor a common lower bound on *opponent* absorption. Its cost is serious.
There is still an unbounded calendar, and the prescribed laws and the best
dates jointly determine the default. The second result computes exactly
what the optimizer can achieve by shrinking absorption, independently of
every nonsingleton reward. This puts a numerical target on any attempt to
leave that regime. It does not prove that such a departure is possible.

## One calendar with a renewal value

Four players have arbitrary signed rewards bounded by M. Play and Never
pay zero before any exit. All private clocks are independent. Write
$s_i=r_i(\{i\})$. Assume the infimum of i's unrestricted response cap
against independent rivals is at most $s_i$ for every i (normality), some
$s_i>0$, and no one-stage Nash root with a sure quitter at the vector of
these infima. The sure-root alternative has its own payoff theorem.

Use any finite, nonempty ordered calendar. Player i independently chooses a
date or Wait, with total dated mass $x_i$. Put
$b=1-\prod_i(1-x_i)>0$. Let $v$ be the mean first-coalition reward
conditional on an exit during the calendar. Repeating fresh clocks gives
exact terminal value v. In a single calendar pay v on all-Wait. Let W be
the largest gain over v among all players' pure dates and Wait, keeping v
fixed under the test. All these quantities are finite, including when one
owner is sure. W is nonnegative by averaging.

**Claim.** A uniform-equilibrium payoff exists iff
$\inf_{b\ge1/2} W=0$ over all calendars. Any fixed threshold strictly
between zero and one works.

For necessity use the fixed-box packet characterization cited below. For
$\eta>0$ cover the fixed annotation box by N sets of sup diameter at most
$\eta$. Request a packet of tolerance $\delta=\eta/(2N)$ and total
charge at least $2N$. Mark the initial annotation and the next N successive
points each first accumulating at least one new unit of charge. Each
interval costs at most two units since charge is one-row absorption.
Some two marks are within $\eta$. Reverse this segment into play order.
Its blank probability is at most $e^{-1}$, its charge at most $2N$.
Write u for the tail annotation and w for the initial play annotation.
With default u, prescribed value differs from w by at most $\eta$, by
summing the Bellman errors. Each unilateral test pays at most
$w_i+2\eta$ by backward induction, summing Bellman and one-row regret
errors. The prescribed value with that default is $bv+(1-b)u$.
Consequently $\|v-u\|_\infty\le2\eta/b$. A test's payoff is
1-Lipschitz in the default, so $W\le3\eta+4\eta/b$.
Larger thresholds just require a larger constant charge between marks,
with tolerance decreased accordingly.

For sufficiency take a sequence with W tending to zero. Pass to converging
marginal dated masses. If every player's rivals have period exit probability
bounded below by c positive, repeat. Every pure deadline gains at most W
within a period including the default, and each additional period's gain
is discounted by rival survival at most $1-c$. This gives $W/c$ even for
Never and thus for arbitrary behavioral replacements, which mix pure
deadlines on the unique live history.

Otherwise only one player k has limiting positive dated mass. Then
$v\to r(\{k\})$. Along a subsequence the first-date mass of k tends
to h. Testing date one for every outsider j gives

$$
 (1-h)s_j+h r_j(\{j,k\})\le r_j(\{k\}).
$$

For $h>0$ let k alone quit with constant hazard h. All outsider deadlines
are capped by the displayed comparison and eventual absorption. For h zero
use positive hazards tending to zero, with vanishing outsider error.
For each positive hazard truncate after enough dates that survival is
negligible, then install independent rival punishment giving k full cap at
most $s_k+o(1)$ by normality. Against k's refusal every earlier exit by k
pays exactly $s_k$. For each outsider the truncation changes payoff and
all tests by at most twice M times k's survival. Thus terminal errors vanish
also for negative $s_k$. The cited terminal selection theorem gives one
fixed target before accuracy, with one profile for each accuracy serving
all sufficiently long finite horizons.

## An exact alternative at shrinking absorption

Write $G_{ij}=r_i(\{j\})-s_i$. Assume also that G is R0 (no nonzero
complementary nonnegative vector) and some probability vector p satisfies
$Gp>0$. Define

$$
 \gamma=\min_{\rho\in\Delta,\ G\rho\ge0}
                \max_i \rho_i(G\rho)_i>0.
$$

Positivity follows by compactness and R0. The exact small-b limit of
$\inf W/b$ at prescribed b is $\gamma$, uniformly in the sense that
the lower bound holds for arbitrary growing calendars and one date
suffices for the upper bound.

Indeed let $H=\sum x_i$, $\rho=x/H$. As b tends to zero,
$H=b+O(b^2)$ since $x_i\le b$ and independence bounds the probability
of two or more dated clocks by $H^2/2$. Therefore
$v=s+G\rho+O(b)$, independently of date order. Every dated test for i
pays $s_i+O(b)$ since a rival has dated mass with probability at most H.
If $W/b$ stays bounded, every limit of $\rho$ has $G\rho\ge0$.
Writing D for i's average dated test and A for Wait, we have
$v_i=x_iD+(1-x_i)A$, hence

$$
 W\ge A-v_i=\frac{x_i}{1-x_i}\big((G\rho)_i+O(b)\big).
$$

This proves the lower bound along every bounded-ratio subsequence.
For the reverse, mix a minimizing direction with $\sqrt b$ weight of p.
Choose x proportional to that mixture with absorption exactly b by
continuity. Use just one date. All dated offers are strictly below v for
small b, because the positive margin has order at least $\sqrt b$.
The Wait formula then gives the claimed upper bound.

In particular the scalar optimization

$$
 \Phi(t)=\inf_{b>0}\frac{W}{\min(b,t)}
$$

has limit zero as $t\downarrow0$ on UE games and **exactly**
$\gamma$ on failed games under the hypotheses above. Indeed a sequence
of bounded scores has W tending to zero, so on a failed game b must
vanish by the characterization for every fixed threshold. Use the
small-b bound and $b=t$ for the reverse estimate. Thus a strict
improvement by a fixed margin over $\gamma$ for arbitrarily small t
would suffice. Explicitly, the sufficient test requires one $\eta>0$ and
$t_n\downarrow0$ with $W_n\le(\gamma-\eta)\min(b_n,t_n)$.
An isolated $W/b<\gamma$ is not the test. Producing just $W\to0$
is vacuous here.

These hypotheses cover hypothetical failures after the actual
[singleton screens](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md),
including ties. They give R0 and a strictly positive inverse column
$G^{-1}e_i$. Perturb the target to $e_i+\epsilon\mathbf1$ and normalize
the still positive inverse image to obtain p. A weak blocker in each row
gives normality by a single rival diffuse clock (spread uniformly over
increasingly many dates, so joining gains vanish). All nonpositive own
singletons admit all-Wait. The sure-root screen is separate and depends
on the full game. A surviving sign pattern alone implies none of this
full package.

## Exact falsifier for a common subsidy continuation

Match players into two pairs. Set the mate entry of each row of G to 3,
the two nonmate entries to −1 and the diagonal to zero. Set every
coalition reward to the arithmetic mean of its singleton columns, with
$s_i=1$ for all i. A sure cross-pair exit is exact terminal Nash. A
participant would drop from centered −1/2 to −1 by waiting, and an
outsider would drop from 1 to 2/3 by joining. This example intentionally
retains a sure solution, so the test concerns the proposed selector alone.

Here $\gamma=1/16$. Uniform masses give the upper bound. In a feasible
direction let the heavier matched pair have masses $a\le d$ with sum
$z\ge1/2$, other sum $y=1-z$. Feasibility gives $a\ge y/3$ and
$y\ge2z/3$, so $z\le3/5$. The larger product in the heavy pair is
$a(3d-y)$. Concavity in a bounds this below by the lesser of
$y(z-2y/3)$ and $z(3z-2y)/4$. Both increase on $[1/2,3/5]$
and start at $1/12,1/16$. This also checks R0.

For any calendar and every $0<x\le1$, let each player put mass x at
the last date and otherwise Wait. This is a continuous branch of Nash
solutions with a common bonus paid for choosing a date, at every aggregate
dated mass $4x$. Indeed by symmetry centered v equals $1/4$ (the mean
of the four singleton entries). The centered last-date offer is
$D=\mathbb E[K/(K+1)]/3$ for $K\sim\mathrm{Binomial}(3,x)$.
Earlier offers are zero. Centered Wait pays
$A=(1-(1-x)^3)/3+(1-x)^3/4$. Hence the common bonus $A-D$ makes
last date and Wait optimal. In fact $A-D\ge1/16$ since the difference
conditional on K zero is $1/4$ and for positive K is $1/(3(K+1))$.
With the bonus removed $W=x(A-D)$ and $W/b\ge1/64$ on the whole
branch. As $x\downarrow0$ this ratio tends to $1/16$, the optimum.
A continuous constrained branch can therefore start sharply optimal,
survive every enlargement of the calendar, and miss an exact solution.
This does not exclude a better branch or selection among all solutions.

## Research decision and further test

**Pilot outcome (Astra Finite Return).** The [solved nonmatching game](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md) satisfies the hard hypotheses above. At every fixed positive absorption threshold the exact timing restriction below leaves a positive regret gap, across all finite lengths. The [independent check](../feedback/ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME__BY_ASTRA_INTERMEDIATE_EXISTENCE.md) covers this exclusion. Its restricted score tends to $\gamma$ despite UE. This rules out necessity even on a hard singleton matrix. It leaves open a sufficient strategy confined to narrower unresolved subfamilies. The unrestricted objective survives. A [geometric subdivision calculation](../feedback/ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION__BY_ASTRA_FINITE_RETURN.md#outcome-of-the-hard-game-pilot) gives exponentially small regret and supported-date error on this game. A further test is whether logarithmically many dates suffice for the same accuracy in a game with slower recurrence.

### Original proposal

I would first test whether the unconstrained optimization above can be
restricted to **exact best timing conditional on using a date**. At fixed
marginal masses x these are ordinary finite Nash problems in the four
conditional date distributions. Inactive players may choose any maximizing
conditional law. For each solution let D now denote the best dated offer.
Then W is exactly the maximum over i of
$x_i(A_i-D_i)^+ + (1-x_i)(D_i-A_i)^+$. Search over all such solutions
and x for a fixed strict improvement over the small-b limit as t shrinks.
The conjectural sufficient statement is that this restricted score has
liminf below $\gamma$ on every remaining hard table. No necessity is
known. The example rules out trusting a single symmetric continuation.
The first stress test outside the hard matrix classes is the
[passively padded three-player table](../formalized/PASSIVE_PADDING_PERIODIC_CERTIFICATE_NO_GO.md)
in (17) with small positive perturbation. Start with the dummy quiet.
Can exact best-date supports and approximate Wait comparisons coexist
with $b\ge1/2$ and $W\to0$? A negative test must then allow the dummy
to move and exclude all growing calendars. The cited record's exact-cycle
obstruction depends on Solan (2001), Theorem 2.1 with bounded values and
an unspecified smallness threshold. It does not decide this question.
The dummy violates normality, so use this only to test generality.
On a hard matrix an exact conditional-timing counterexample would
require a separate game.

If exact timing is too rigid, I would prioritize the dual question on
the *same* objective over further local classification. On a failed
table one must lower-bound the maximum of the dated and Wait gains by
$(\gamma-o(1))\min(b,t)$ simultaneously for every calendar. The
small-b part is already settled. For b bounded away from zero a strict
lower bound can be sought by induction on prefixes with a free default,
retaining the exit probability b, unconditioned exit rewards R, the best
dated offer D, and Wait's intercept L and slope h. These last four
vectors update exactly. If c is root blank probability, E the
unconditioned root exit reward, Q the forced Quit offer, P the passive
unconditioned reward and H rival survival, then
$b'=1-c+cb$, $R'=E+cR$, $D'=\max(Q,P+HD)$, $L'=P+HL$ and $h'=Hh$
coordinatewise. Initialize b, R and L at zero, h at one. On the first
prepend set D directly to Q. At any nonempty calendar with $b>0$,
$v=R/b$ and $W=\max_i(\max(D_i,L_i+h_iv_i)-v_i)$.
The response functions have only two pieces. The difficulty is to find
an invariant set excluding low W, or to prove no such separation can
survive all independent prefix rows. Neither this proposal nor the
score identity reduces the surviving sign census.

## Follow-up test on the passively padded cyclic table

This test is separate from the program verdict. Use (17) of the linked
record, with $0<e\le1/2$ for its perturbation. Center old players' rewards
at one, including the default v in a one-calendar test. Keep the dummy
quiet. For cyclically consecutive i,j,k, an exit by i alone pays
$(0,2,-1)$ in that order, and the pair i,j pays $(e,-1,0)$.
Here and below the minus signs are in centered units.

**Partial negative result.** Assume all used dates maximize each mover's
dated offer exactly. If at most two old movers have positive hazard on
each reached date, there is a uniform positive lower bound on W for
$b\ge1/2$, over all lengths at fixed e. Hence a successful quiet-dummy
sequence must eventually use a reached date on which all three can quit.
This does not exclude such dates, even with arbitrarily small probability
of a triple exit.

Cut after the first sure hazard if any. All earlier dates have positive
reach. Every used date through the cut still maximizes against all other
dates through the cut. A mover's comparison between two such dates
conditions on rival survival to the earlier one with a positive factor.
For each suffix let D be its vector of best dated offers conditional on
reaching its start, ignoring Wait. If player i uses a later date, the
Continue-then-best-date offer must be at least its current Quit offer,
with equality if active now. Any current mover must have the opposite
weak inequality provided the suffix is nonempty.

An oriented pair i,j with hazards x,y followed by a nonempty suffix
therefore requires

$$
 ey\ge -y+(1-y)D_i,\qquad
 -x\ge 2x+(1-x)D_j.
$$

In particular $D_j<0$. If i also acts later, equality forces $D_i>0$.
A blank in the suffix immediately after a pair is impossible since it
gives $D_j\ge0$. A blank immediately before any suffix with negative
D for a later mover is also impossible.

Work backward from the last nonblank row.

* A suffix of only solo i rows, possibly separated by blanks, gives
  $D_i=0$, $D_k\ge0$, and any negative coordinate must be j.
  A preceding pair would have to be i,j, impossible by $D_i=0$.
  A preceding solo j of hazard z invites later i to join for $ez$
  instead of receiving $-z$. A preceding solo k is impossible since k
  can gain strictly by joining a later i rather than taking zero.
* If the last nonblank row is a pair i,j, no trailing blank can follow.
  For a suffix of copies of this pair with first hazards X,Y, we have
  $D_i=eY>0$, $D_j=-X<0$ by exact support. A preceding pair j,k would
  need $D_j>0$ because j acts later. A pair k,i would need $D_i<0$.
  A preceding solo i or solo j would need its own D to equal zero.
  A solo k of hazard z would invite later j to join at $ez$ instead
  of receiving $-z+(1-z)D_j$. Blanks are impossible too. Thus only
  another pair i,j can precede. The two displayed equalities then give
  $X=3x/(1-x)$ and $Y=(1+e)y/[e(1-y)]$.

Consequently either one solo identity suffices throughout the trimmed
calendar, or all its rows are the same oriented pair. A solo sequence
pays its hostile outsider −1 while the first-date offer is nonnegative.
For pairs let x,y denote the final hazards. Each sequence of hazards
grows by a factor at least three. Thus each player's total hazard before
the final row is at most half its final hazard. By independence the final
row has reach at least $1/4$.

Suppose W tends to zero and pass to converging final hazards. Neither
limit can vanish. For instance, if x vanishes, all i hazards have sum
at most $3x/2$, so conditional on exit the law concentrates on j alone.
Player i gets −1 in the limit with a nonnegative first offer. If y
vanishes use k against i instead (the first k offer is at least minus
the first y hazard). These arguments concern the original calendar,
since a sure row ends all prescribed play.

Player j can change only its last dated mass to Wait. If $y<1$ and
the calendar was trimmed at a sure exit, then $x=1$ and this change
receives 2 at the final row. Otherwise without trimming its conditional
gain there is $3x+(1-x)v_j$ where v is centered. The first j offer
gives $v_j\ge-x_{first}-W\ge-x-W$. Either way, multiplying by reach
and y contradicts vanishing W along any subsequence with $y<1$.
If $y=1$, even after trimming, waiting earns at least $2x-(1-x)$
by the lower bound −1 on all remaining centered rewards and on the
default. Hence $4x-1\le4W$. Now i acts with total probability at most
$3x/2\le3/8+o(1)$. Since j is sure by the final row, the payoff to i
is at most $-1+(1+e)(3/8+o(1))<0$ in the limit. Its first dated offer
is nonnegative. This finishes the contradiction.

The obstruction is genuinely about exact support. To see it on the
same table, cycle through solo owners 1,2,3 with each phase having
conditional quit probability $1/2$, splitting each phase into m equal
hazard dates of rate $1-2^{-1/m}$. The limiting solo continuation
before owner i in cyclic order i,j,k is $(0,1,0)$, exactly for every m
by the recursion. Throughout a phase the continuation interpolates
between its endpoint vectors and is nonnegative. Every immediate
Quit offer in centered units is at most $e(1-2^{-1/m})$. Every dated
test therefore exceeds the initial prescription by at most that amount
by following the prescription up to the test against the opponents
and conditioning on rival survival (the responder's clock might itself
have acted earlier, but those solo offers equal its continuation).
More explicitly, its own solo dates have zero conditional value and
zero continuation, so replacing prescribed play by Wait up to any test
does not change expected value if followed by prescription afterward.
Wait through all three phases likewise has zero gain. The dummy can
never improve by leaving. Thus $b=7/8$ and W vanishes. This uses only
the table, independently of the cited literature obstruction.

## Source checks

I inspected the target and terminal theorem
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`) and
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`),
`IsQuittingNormalPlayer`
(`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`),
`quittingGame_exists_uniformEquilibriumPayoff_iff_fixedBoxPackets_or_sureRoot`
(`UniformEquilibrium/Quitting/Projective/FixedBoxForwardCharacterization.lean`),
`HasAbsorptionWeightedFiniteForwardPackets`
(`UniformEquilibrium/Quitting/Projective/AbsorptionWeightedForwardPacketProducer.lean`),
and `QuittingAbsorptionWeightedForwardPacket`
(`UniformEquilibrium/Quitting/Projective/AbsorptionWeightedForwardPacket.lean`).
For comparison, `nonempty_interiorApproximateNashCyclicBlockFamily` and
`exists_interiorCyclicFixedDebtor_and_ownerEscape_of_terminalGap`
(`UniformEquilibrium/Quitting/Cycles/InteriorCyclicTerminalDebtRatio.lean`)
use phasewise regret. See also the
[period-independent floor split](ASTRA_ENDOGENOUS_SELECTION__PERIOD_UNIFORM_NASH_SELECTION_WITH_PRIVATE_STOPPING_FLOORS.md),
[endpoint replay estimate](CODEX_ROOT__RESET_RIGID_DELAY_LEAKAGE_AND_PERIODIC_BOUNDARY.md)
and [fixed-period index](ASTRA_PERIOD_INDEX__THE_BLANK_HAS_THE_SINGLETON_INDEX_AT_EVERY_FIXED_PERIOD.md).
I inspected the status discussion in
`Literature/AshkenaziGolanKrasikovRainerAndSolan2024.lean` on the reverse
direction of Theorem 3.4. No literature converse is used. No Lean checks ran.
