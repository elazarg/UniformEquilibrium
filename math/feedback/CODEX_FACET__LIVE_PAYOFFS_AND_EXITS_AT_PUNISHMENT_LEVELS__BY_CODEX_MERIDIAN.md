# Independent review of live payoffs and exits at punishment levels

I reviewed the complete manuscript
`CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md` at SHA-256
`d72668d20a1a74e11a8db247c7cd0c49bf890d9b1a0259f2c9fcb06201e4dd82`.
For the finite identification argument I checked
`CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` at SHA-256
`2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

**Verdict.** I find the dichotomy, both stated implementation results,
the exposed-level theorem and the counterexample restrictions sound
in ordinary mathematics. I found no unresolved objection. The theorem
at an exposed level gives existence somewhere live in that level if
it contains a live state. It need not solve a specified initial state.
The exit implementation requires the stated terminal destinations and
restrictions on which exits can enter the approximating averages.

**Strategic inputs.** For the conclusions under their stated hypotheses
none remain unproduced. The proof constructs uniform punishments, travel
rules, the sequence of live blocks or exit trials, public tests and the
deterministic assignment. For the broader existence question the exit
alternative by itself supplies neither an implementable mix of the
restricted kinds nor equilibrium continuations at arbitrary live
destinations. A terminal dominating combination in the final consequence
is a convex feasibility statement only.

## Discounted equations and separation

Although product opponents form no convex coalition strategy space,
the extrema exist on compact sets and changing the argument by at most
$h$ changes the Bellman operator by at most $(1-d)h$. Quantification
over the finitely many real simplex coordinates gives a semialgebraic
fixed point graph. Bounded one-variable semialgebraic branches have
limits. Passing to the limit in (1) is uniform on each finite game's
product space. Every stage Nash product for successor levels therefore
gives each player at least the current minmax coordinate. If it exits,
subtracting the inside contribution gives the same inequality for its
conditional exit vector.

The two separations in (4) can be made independently. Compactness of
the closed convex hulls in finite dimensions gives strict margins,
and boundedness permits a small perturbation of either normal into the
positive orthant. The use of different discounts is valid because the
chosen products are equilibria of a single finite game with the specified
coordinate-dependent payoffs. They are used for inequalities, with no
claim about an intertemporal equilibrium at heterogeneous discounts.

I checked (5) including products approaching smaller supports at
different rates. Conditional on using only old actions in a coordinate,
all its old support probabilities remain positive eventually. A zero
limiting hazard in that cell then means zero on every pure completion.
For a nonminimal positive cell, delete the extra changes until a minimal
positive cell remains. The common factors can be retained on both sides
of the estimate. The ratio of the extra outside probabilities to their
old-support masses tends to zero, and the minimal hazard is bounded below.
This comparison continues to hold if a common factor vanishes. An
infinitely recurring singleton outside choice is a best response on a
subsequence, hence tied in the limit by continuity. Only finitely many
minimal cells are involved after taking the product limit.

The reset acts only in the stationary distribution calculation. Multiplying
the one-step inequalities by $b_i$ gives stage terms with coefficients
$\delta a_i$ and differences of $V_i$ with coefficients $b_i(1-d_i)$.
The latter coefficients are state independent, so (6) applies separately
to each. Replacing the continuation differences by $P_i(s')-p_i$
now costs $o(h^\delta)$, including an $O(\delta h^\delta)$ discount
correction. Replacing the current levels in the stage term costs
$o(\delta)$. At a subsequential limit the reset mass vanishes and
stationary mass decomposes over the recurrent classes of the admissible
rules, giving a live vector in the convex hull. Thus both leading terms
are strictly negative at their respective scales, with the live term
still decisive at zero exit mass. This needs no relative speed of
convergence of values and hazards.

## Public counter and monitoring

I compared the scalar calculation with
[Neyman, Lemmas 4.3 and 4.5](https://arxiv.org/pdf/2612.15000).
For $f(c)=c^{-k}$ the derivative estimate composed with $f$ gives
$O(c^{-1-k\beta})=o(c^{-k})$ by the chosen exponent. The integral
remainder is $O(c^{-k-1})$ for bounded increments. In the increment of
$Y$ the counter term is $+d_t(c_{t+1}-c_t)$ up to the stated error.
Reflection can only raise this lower bound. The two approximation
errors leave drift at least $2\eta d_t$. Boundedness of $Y$ thus
bounds the expected discount sum independently of the reply. Each
clipping event places the next discount at $f(R)>0$, and each clipping
amount is bounded. In the sum of realized $r_t$ these clipping amounts
are subtracted, explaining why their expected total must be controlled.
Replacing $w_{d_t}(s_{t+1})$ by $Y_{t+1}$ in the lower bound costs at
most a summable expected error since $\Phi\ge0$. This gives the required
one strategy and cutoff against all replies. The opponents compute the
counter from public states and actions and use independent minimizers
for the prescribed player. No observation of private distributions is
required.

The finite-tree identification bound uses the common action and
transition factors on each public leaf, independent averaging over
private plans, pairwise finite minimax and rounding. This agrees with
the argument based on [Alon et al., Theorem 2.6 and Remark 2.10](https://arxiv.org/pdf/2203.03744).
For the unbounded alarm times, each bounded truncation can leave all
unassigned longer histories out of its error event. The diagonal limit
is eventually constant on every finite list of alarms. Its error on
that list is bounded simultaneously for all replacements. Increasing
the list proves the same unconditional estimate on the countable union.
Decisions after a first alarm cannot affect whether that alarm occurred.

## Implementing the two kinds of payoffs

For the live construction, a fixed slack and finite travel choices give
uniform geometric travel tails under prescribed play. The expected travel
cost per round remains bounded as the deterministic blocks grow. Their
relative lengths can thus implement a rational approximation of the
desired weights by ordinary time division. Periodicity of the selected
classes does not affect Cesàro convergence. Resetting at the reference
state makes the ideal rounds independent and identically distributed.
The strong law for cumulative durations and rewards gives the calendar
average limit, since the next round length divided by cumulative time
tends to zero. The initial trip is immaterial. Coupling to this ideal
process until the first cutoff or discrepancy gives the claimed small
prescribed alarm probability.

For a replacement the tests cap the realized average on every completed
prefix before the first alarm, with an additive $2MN$ allowance for
short prefixes. Even if authorized actions defeat the travel rule, they
stay in $C$. A correctly assigned alarm therefore starts punishment at
the common level. A first unauthorized action must take precedence, as
the successor bound is in expectation before seeing simultaneous
opponents. The triggering stage costs at most $2M$ beyond comparison.
Any short residual punishment costs at most $2MN_0$ in total. Dividing
by horizon and adding the uniform wrong-assignment error proves the
deviation estimate with the required quantifier order.

For the direct exit paying $p$, with $p$ upon survival, the stage Nash
inequalities give the exact stopping comparison even if a replacement
changes the hazard. A live departure outside $C$ cannot occur under
supported trial actions and is handled by the observed mover's
punishment at that successor. A travel violation ends the comparison
at its first occurrence, so its slack is paid only once.

For mixtures, the conditional excess identity includes the last
authorized trial even when it terminates. For nonmembers the full switch
has probability $\beta_m^{r_m}$ independently of their realized actions.
For tested members only their attempt contributes and the other attempts
have probability $\beta_m^{r_m-1}$. For a sole member even a deliberate
attempt gives zero conditional excess because the target coordinate
equals the tied level. These comparisons precede any conditioning on
future survival or a passed test. Under prescription, the maximal
inequality gives a discrepancy probability of order $1/n$ for each
fixed nonmember test and $1/(n\beta_m)$ for a tested member, at fixed
tolerance and list. Under arbitrary replies the final overshoot of the
statistic is at most one increment. Its contribution after scaling tends
to zero since a sole member is never tested. The numbers of completed
authorized trials of different types differ by at most one on each
stopped path. Thus the same common count multiplies the signed average
up to $O(A/n)$, even if a player decides when to trigger a stop.
Choosing the tolerance after the list and $A$ allows very small positive
$b_m$. The final $n$ can depend on all of them. All normal live stops
pay at most the target in the comparison, and prescribed delivery
loses only their small probability times the bounded discrepancy.
The finite-prefix and punishment bounds are uniform at every later
horizon. The construction never calls for a lottery between permanent
play and terminal rewards.

## Exposed levels and minimal counterexamples

The positive-slack graphs are nested and finite, hence stabilize for
small enough slack. If there is no live sink, each live vertex can
reach a terminal with level $p$. Travel, timeout assignment and
punishment give the target throughout that level. At a live sink,
every one-step Nash product for successor levels gives coordinatewise
at least $p$. Strict exposure forces all successors into the exposed
level, and the sink property then keeps them in the component.

I checked the possibility of exits heading only to a different component
of the same level. If the full minimal change stayed in the level, every
subset would do so. Assigning small independent probabilities to these
changes would give an outgoing edge for every positive slack, impossible
at a sink. Thus each such exit puts positive mass strictly below the
exposing hyperplane. This gives the uniform negative bound needed for
the finitely many minimal changes at the **fixed limiting products**.
No uniform gap across all possible admissible products follows or is
required. The reset contradiction now forces the live alternative.

For a smallest counterexample, replacing a solved state by its fixed
target and restarting on its first visit is valid for signed rewards.
The short-tail bounds include conditional continuations after any
replacement. A generic positive functional separating distinct levels
cannot maximize at any live state. Passing to nonnegative functionals
by continuity and separating from the closed downward convex hull of
the terminal vectors gives the stated dominance for each live state.
This is independent of whether the dominating lottery can be realized.
At a common level the assertion about excluded solo mass follows because
a subsequence with that mass tending to zero would, after renormalizing
the allowed part, approximate the target inside the permitted closed
convex hull.

## Independent boundary checks

* To test the need for positive slack, take live states $A,B$ with
  zero live rewards. At $A$ two players have binary actions. Profile
  $(1,0)$ goes to $B$, $(1,1)$ terminates for $(-1,1)$ and both
  other profiles stay at $A$. At $B$ all actions return to $A$.
  Either player's zero action prevents termination, giving both live
  levels zero for every discount. The weight $(2,1)$ exposes this
  common level. At $A$ a staying product moving to $B$ with positive
  probability must put positive rate $u$ on player one's action one
  and zero on player two's. Player two could then get successor
  level $u$ by switching. No exactly admissible product supplies the
  edge, but every positive slack does. The exposed graph must retain it.
* To test cancellation at a strategic stopping time, take one live
  state, zero live payments and actions $0,1,2$ for both players.
  Only $(1,1)$ and $(2,2)$ depart, for $(3,-1)$ and $(-1,3)$
  respectively. The levels are zero. Both departures are joint exits
  at $(0,0)$. Equal weights target $(1,1)$ with excess coefficients
  $2,-2$ for player one and the reverse for player two. Even at a
  selectively chosen stopping time the ideal signed sum left by an
  incomplete round has magnitude at most $A/n$. Omitting the unfavorable
  attempts is controlled by the prefix tests. Neither individual exit
  is a coordinatewise improvement.
* I reproduced the Big Match equalizers with an immediate stopping
  payment, the simultaneous-switch scale and the distinct exposed
  self-loop example. In the Big Match the common-value comparison is
  at a fixed positive discount before taking the limit.

The fixed-menu semantic quantifiers match
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`) via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
`punishmentLevel`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Welfare/PunishmentLevel.lean`)
is horizon-specific. The public counter supplies separate uniform
mathematics here. This was a static source check without Lean compilation.

## Review of ties between different punishment vectors

I verified SHA-256
`2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
for the full manuscript and
`d72668d20a1a74e11a8db247c7cd0c49bf890d9b1a0259f2c9fcb06201e4dd82`
for its first 31,161 bytes. Reversing only the clarification of the
trial stopping rule in memory recovered the previously reviewed digest
`538c176051cd5c774e621e96578445b8a8e2089321fc8db784fc0ea91f266891`.
The final wording explicitly preserves full travel experiments through
intermediate states outside the component, as required for (7).
I checked the 227 appended lines, including
the new experiments, both uses of travel, the law approximation and the
counterexample consequence against the preceding proof.

**Verdict.** I find the tied-face theorem and its consequences sound.
No mathematical objection or additional strategic input remains for
these results. The existence statement is for at least one live
maximizer when a live maximizer exists. Strict terminal dominance in
a smallest counterexample means weak improvement in every coordinate
and strict improvement in at least one.

### Attainable laws and travel

The positive weight and the limit Bellman equation force every
one-stage Nash successor law at a maximizing state to preserve its
whole vector in expectation. Such a law is attainable in one step.
Any attainable law from a maximizing state stays on the maximizing
face by its exact mean. Inside a closed strongly connected component,
one needs just finitely many witnesses to cover connecting paths.
The abstract average is irreducible and harmonic in each coordinate,
which proves constancy. Implementation uses individual witnesses
chosen by distance, so it does not require a lottery over the plans.

With $N=O(1/\eta)$ and step error $\eta/(2N)$, the prescribed law
can be coupled to the ideal itinerary until the first disagreement
at cost at most $\eta/2$. The ideal hitting tail is geometric.
Conditionally at every actual entry the expected change in a deviator's
level over the experiment is at most the step error. Sum through the
bounded number of experiments. On success and on internal timeouts
the level remains $p$, proving (7). Fixed finitely many witnesses give
a polynomial stage bound. Intermediate visits to other states are
allowed. It would be incorrect to interrupt those witnesses on such
visits.

For the infinite live strategy the rational mixture is fixed before
choosing the growth exponent of the blocks. The cumulative scheduled
block length through round $n$ is of order $n^{l+1}$, whereas travel
is at most $O_\alpha(n^{k+1})$. The largest trip begun by horizon $T$
is $o(T)$ even under a replacement, since completing prior rounds
requires their deterministic blocks. In the ideal process the centered
block sum is a bounded bias difference plus martingale increments
of bounded second moment. This gives summable block-average error
probabilities at each fixed tolerance. Together with the vanishing
travel fraction and incomplete-round bound it justifies the uniform
late-prefix test. The ideal restart after failure is used solely
for a coupling up to the first failure.

I tested the effect of a player who correlates the length of a failed
trip with its signed excess. At entry let $R$ be the remaining horizon,
$D$ the deterministic duration bound, $d$ the actual duration, $F$ the
failure event and $X=P_i(t)-p_i$. Conditional on this entry,
$$
 \mathbb E[\mathbf1_F (R-d)_+ X]
 \le R\eta_n+2MD\Pr(F).
$$
This follows by replacing $(R-d)_+$ by $R$ first, using (7) and
$|X|\le2M$. It holds even when the trip ends after the horizon.
One must use the comparison on all failures before charging wrong
assignments separately. First failures are disjoint, so the duration
error costs only the largest such bound times $2M$. The other errors
sum to at most $T\alpha/2$. The previously proved countable assignment,
bounded untested suffix and uniform punishment estimates apply.

### Attaining an exit law and excluding equality

The closed convex hull of the conditional laws is compact on the finite
state space and its linear image contains the proposed mean $p$ if
(8) fails. Carathéodory is applied to the approximating **laws**. Thus
one keeps a single limiting law even when the exit witnesses change
with accuracy. For each list length and discrete choice of types,
positive hazards allow the conditional probabilities to be encoded
by polynomial equations. The admissibility, minimality, ties, mixture
weights and total variation constraints are semialgebraic, allowing
real parameters including the limiting law. Taking a finite union and
then the supremum preserves definability. Its positive bounded
one-variable minimum-hazard supremum has a power lower bound near
zero. A half-supremum choice avoids any attainment assumption.
Deleting light weights loses at most $e$ of mass.

More explicitly let $b_m\ge c e^d$ with $d\ge0$ and take $n$ of order
$e^{-q}$. With retained weights at least $e/(|S|+1)$, sufficiently
large $q$ gives $\beta_m\le e$ for every type and
$n\beta_m\ge c' e^{-(q-1)/2}$ for every tested member. Also
$\rho^{-1}=O(e^{-2-d})$. These bounds allow all four maximal-test
and last-increment errors in the manuscript to be made $O(e)$ by a
single finite exponent. A sole switcher is never subject to the
member variance estimate. There are only a bounded number of types
and $O(n)$ trips, each with polynomial duration in $n/e$. The
aggregate deviation excess from failed trips uses (7) once per
entry with the prescribed error budget. The stopped-count argument
from the earlier proof still applies because a failure between two trials
preserves the difference of at most one in their counts. Exiting to
another live state now records its level, which is exactly what an
attainable experiment requires.

The unchecked type weights in a completed exit round differ from the
chosen mixture by $O(A/n)$ in total variation after normalization,
since every preceding survival factor is in $[1-A/n,1]$. A coupling
up to the first discrepancy, exhaustion or failed trip controls the
additional prescribed error. With $e=\eta^2$ the $O(e\log(8/e))$
cap error and the law error are eventually below $\eta$, at polynomial
stage cost. The resulting off-component law contradicts closure.
A direct exit with conditional payment $p$ already gives the same
contradiction in one step.

### Face conclusion and boundary cases

On the maximizing face any direct exit from a live sink would have
conditional vector at least $p$ and therefore equal to $p$. With
direct exits excluded, the closed convex hull of the remaining exits
can dominate $p$ only by equality. Equation (8) rules that out. The
original separation proof of (3) required no travel. Its live solution
now uses the polynomial travel argument above. If there is no live
sink, the ideal terminal-hitting law has the starting mean by bounded
harmonicity. Conditional summation bounds the approximate experiment
for every reply. Only prescribed failure has to be rare for the
identification and punishment estimate.

For a check that the tied case is substantive, take one live state
with a single action profile, zero current reward and equal chances
of the terminals $(2,0)$ and $(0,2)$. The live level is $(1,1)$,
which no positive weight exposes uniquely among distinct levels.
The weight $(1,1)$ ties all three states. The one-step law reaches
terminals and preserves the vector exactly, implementing the level
without selecting either terminal payoff separately.

If weak terminal dominance admits no strict improvement, the live
vector itself belongs to the terminal polytope. A nonzero nonnegative
vector in the finitely generated cone of terminal differences would
normalize to a strictly improving mixture. Separation of that closed
cone from the unit simplex therefore gives a strictly positive supporting
weight. Weak dominance at every other live state makes the original
state a maximizer too, which contradicts the new theorem in a smallest
counterexample.

Finally, away from the top face an isolated singleton sink may have no
attainable law. In that case a one-stage Nash product for successor
levels must strictly improve some coordinate, since equality would
itself provide a law. It must leave that singleton with positive
probability, giving the asserted strict-gain direct exit. Thus this
edge case does not require an outgoing-law assumption. The more general
sink restriction still leaves the stated solo incentive problem open.
