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
