# Adversarial review of all absorbing games and nonnested regions

**Verdict.** I find the ordinary proof sound. I checked the full
23,535-byte [manuscript](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
at SHA-256

```text
f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a
```

I verified the dependencies against these previously reviewed versions.

* [J](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md),
  SHA-256 `0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`
* [M](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md),
  SHA-256 `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [D](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
  SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`

## Scope and payoff contract

The result covers arbitrary finite absorbing games with one live
state, including nontermination, signed terminal payments, and signed
action-dependent live rewards. With several live states it assumes
no proper nesting of live end components by state sets. No condition
on the shapes of the staying action sets remains. It requires public
states and realized actions and independent behavioral choices. The
targets precede the accuracy quantifier. The profile and threshold
work simultaneously from every initial state for all longer expected
averages and all unilateral behavioral replacements. The conclusion
does not require high absorption or a uniform return bound in a
general nested game.

For fixed menus this matches `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
No action padding is used. The table in
`quittingGame_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/FinitePlayer/Existence.lean`)
has binary quitting actions with only the all-continue profile staying.
The result here permits arbitrary hazards and staying sets. I found no
unproduced strategic witness or outstanding mathematical objection.
This is a review of the notebook and its cited ordinary proofs. I made
no Lean or Lake check.

## Slice convexity and genericity

I tried to defeat the one-player draw by letting its owner choose
the favorable branch with probability one, and by letting a different
player force a timeout only on the unfavorable branch. Fix the
nearby price $w$, the shift $h$ and the small direction increment
$t$. The draw uses a fixed small mixture of two actions that both
stay against the entire support of the other players at that state.
All supported joint outcomes therefore stay. The owner has identical
own cap $w_i+h_i$ in both branches because the slice direction has
zero coordinate there. For a different player, conditional on the
past and any one supported action, the draw still has its prescribed
mean zero. After the draw the continuation cap holds **separately**
at every successor and every branch. Conditional selection of a
timeout by a deviator cannot improve it.

More precisely M's return comparison gives the live level bound
$P_j(s)\le x_j+\xi$ and the same bound for expected successor levels
under each pure unilateral move. A sufficiently small change at the
draw preserves strict slack below the translated cap by continuity
of the **unconditional** action expectation. This works even if
the change creates a new small positive hazard. The nearby input and
the two varied branch prices can be kept within that slack. A timeout
pays the actual state level and an unsupported move uses the successor
level before conditioning on the outcome. These estimates work on
both travel legs. For prescribed costs the probability of each
timeout can tend to zero with $t$ fixed. Near-minimizers can be
chosen separately for each shift before integrating. Since the branch
mean of the caps equals the initial cap, the costs and tilt give
$H(w)\le\mathbb E H(w+tZv)$. The draw can be arbitrarily biased,
but its variance is positive and independent of $t$. Taylor expansion
therefore gives a positive semidefinite Hessian on the slice locally.
This supplies no assertion in directions changing the owner's price.

The extra generic tilt is legitimate. On a face with $k$ free
coordinates the projected gradient into those coordinates and
one additional coordinate is Lipschitz on the closed face.
Its image has $(k+1)$-dimensional measure zero by a cube covering.
Negating those coordinates of the tilt and allowing arbitrary other
coordinates still excludes a null set in the bounded open tilt box.
The finite union is compatible with the simultaneous differentiability
conditions on rational subbox minima and their pairwise minima.
At a critical point every free derivative vanishes, so every active
face has its strict inward sign. With a mobile player on a lower
face, the criticality inequalities minimize the convex restriction
to that slice locally. Project any nearby point in the box onto the
slice in just that coordinate. Returning from the slice increases
height by the persistent positive partial derivative. This proves a
relative local minimum even at corners. Equal-height points tending
to a local minimum would themselves be local minima once in its
minimizing neighborhood, contrary to the generic distinct heights.

## Immobility and the ordinary root tuple

Suppose $i$ is immobile at the root with $x_i=P_i-\xi$. Its sole
staying action at each state is played surely. For a minimal change
by other players at $s$ with $G_i<P_i$, give each changed player an
independent probability $a>0$ of the specified action. Against the
sole staying response every proper subchange has zero hazard. The
new hazard is $a^{|J|}p_*$ and the conditional payment is exactly
$G_i$. All other actions at $s$ already had positive hazard with
conditional payment at most $P_i-\xi$. Their strict gaps persist
for small fixed $a$. At all other states the old conditional solo
bounds still hold. Thus every reply, conditional on the history
and its chosen action, has the same strict upper bound below $P_i$
whenever it departs.

The order of limits is important. Fix $a$ first. The minimum hazard
at $s$ is then positive over all actions. The uniform hit-or-depart
bound gives a fixed positive chance of departure in a bounded block
from every state under arbitrary replies, including those trying to
avoid $s$. Consequently expected duration to departure is uniformly
bounded for this fixed perturbation. The discounted error in comparing
to the terminal payment is at most $2M_0\lambda\mathbb E T$ for
duration $T$. Sending $\lambda$ to zero now contradicts the discounted
minmax lower bound against the fixed opponents. A joint change
involving $i$ itself would require a different action that stays
when used alone. This is impossible under immobility.

At a critical point that is not a local minimum, the slice argument
rules out mobility of any lower-endpoint player at every staying root.
The preceding comparison then makes every minimal joint or tied solo
direction feasible at all lower coordinates, with zero displacement
for a tied owner. Upper endpoints allow every terminal mean. Thus
(1) forbids all these exits.

I tried to introduce a new solo hazard by enlarging supports slightly.
Old support actions remain supported. If a formerly zero-hazard
action now departs against some new supporting opponents, take a
pure witness and extract a minimal subset of changes from the old
product giving positive hazard. Without the solo mover all subsets
stay, since the old supports and the new witnessing actions are
contained in the nearby staying support rectangle. The mover
alone could not depart. This gives the forbidden joint exit.
Existing positive solo hazards have persistent strict gaps. Hence
the roots are open in the tuple and closed by ordinary optimality.
The product supports connect to vertices and each adjacency gives
a segment, so the tuple is connected. Every vertex is now a root.
A missing combination of individually staying actions would give
a minimal joint exit. Combining each such action with an edge in
both directions shows neighboring vertices have identical menus.
Their product fills the component, contradicting nonrectangularity.
This establishes the claimed strict local minimum at every critical
input with even one ordinary nonrectangular staying root.

## The contact deformation, including corners

This step uses criticality with respect to the original box $K$.
The smaller box $R$ can have boundary minima relative to $R$
that admit descent in $K$. The proof never needs to classify those
as critical. If $x$ is critical in $K$ and lies in $R$, the stated
contact property implies $f(x)>0$. A sufficiently small relative
sphere about the strict minimum misses contact and has a fixed
positive gap. The path minimax level $l$ is consequently strictly
above $H(x)$.

The most direct attack is a path ending at a corner where the
only available descent immediately crosses a second threshold.
At each contact choose a short descent endpoint $w'$ keeping
one active coordinate fixed. Thus $f(w')\le0$, even if $w'$
is outside $R$. The segment derivative stays strictly negative
on its whole unit parameter interval after making the step small.
By continuity the same endpoint works from nearby starts with a
uniform negative bound. Finitely many neighborhoods cover contact.
All points of $R$ with $f=\eta$ belong to this cover for sufficiently
small $\eta>0$ by compactness. Cutting a path at its **first**
such point and joining toward the indicated endpoint ensures
the first subsequent contact cannot occur before parameter
$\eta/\operatorname{diam}_\infty K$ since $f$ is 1-Lipschitz.
With a diameter bound at least one this gives a fixed drop independent
of the path. Thus arbitrarily near-optimal paths have both endpoint
heights below $l$ by a common gap.

At level $l$ in $R$ at most one critical point remains. Its strict
minimum has a small relative sphere missing both endpoints and with
positive height gap above $l$. Near-optimal paths avoid that ball.
On the remaining compact part of the level, choose feasible descent
endpoints in $K$, using open neighborhoods separated in height from
the path endpoints. For the averaged direction $V$, the derivative
bound is $-c\alpha$ and the size bound is $D\alpha$, with $\alpha$
the total weight on genuine descent directions. Uniform continuity
of the gradient gives a common short step with decrease at least
half the derivative gain. The complement weight vanishes on the
compact set, so there is a uniform drop in a neighborhood. Any path
points approaching height $l$ outside that neighborhood would have
a subsequential limit in the compact level portion just covered.
This proves the deformed maximum is below $l$ for close enough
paths. The deformation may leave $R$, but it fixes both endpoints
in $K$. The initial segment to first zero of $f$ is an admissible
path in $R$. This contradicts the minimax level and resolves the
corner issue without a tangent-cone assumption for $R$.

## Closure and transfer of the earlier arguments

For the sequence of protected roots one tuple persists along a
subsequence. It is closed since all its support profiles belong to
specified finite components. The retained indices include one with
limiting threshold at least $P_i-\rho$, by failure of the stationary
implementation, so contact is nonempty. At every point $w$ in the
smaller box, all positive-denominator actions of the limit product
obey the ordinary inequalities. Another check is to raise each
coordinate of $w$ to its approximating threshold when necessary.
These prices converge back to $w$ and the ordinary optimality
conditions are closed. Thus the strict-minimum lemma applies on
the **whole** box, regardless of whether the limit is protected.

At a retained contact choose the active coordinate exactly equal
to its approximating threshold. The remaining coordinates can
still be raised as just described. The corresponding maximizing
exit payment vectors have a converging subsequence. The derivative
inequality has the same gap $\gamma$ in the limit, since the
trial argument first applies separately at each positive hazard.
There is no need for a uniform trial count as that hazard vanishes.
Every other lower coordinate has approximating threshold eventually
strictly below $P_j-\rho$, since $\rho<\xi$. Protection gives the
required inward payment there and the active coordinate stays
fixed. The contact argument therefore excludes critical points
from the full exceptional closure.

I checked where J used its extra rectangle test. The only needed
replacement is exactly this exclusion, including the closure.
In particular the following steps still apply.

* J's occupation comparison uses uniform excursion tails, not a
  public draw. Its nonnegative excess at $P_i-\rho$ transfers to
  a weakly lower return price. Exact perturbed roots dominate
  their comparison policies by one-step projection and iteration
  to stopping. Thus a vanishing positive departure has a feasible
  limiting conditional direction without dividing an additive
  regularization error by the hazard.
* For (1), M's level comparison prices each unilateral action
  before conditioning on the transition. R's minimal-change
  trial estimates sum conditional excess on reached trials before
  subsequent checks. Count limits handle repeated attempts, and
  translated slack covers the interruption probability. The
  procedure is valid for history-dependent replies, including
  those that force travel timeouts. L supplies state-specific
  uniform punishments. Failure assignment controls wrong blame
  unconditionally, and bounded finite prefixes vanish in long
  averages. No live payoff is discarded during indefinite staying,
  which instead uses the empirical average tests.
* On all-rectangular tuples M's comparison choices only use the
  selected components. On other tuples the closure above and J's
  positive-hazard argument give strict feasible descent on the
  exceptional set. Taking the regularization order large and then
  the approximation fine at that fixed order preserves J's uniform
  gap away from the set. Uniform convergence of residuals gives
  A's ordinary endpoint degrees by homotopy with clipped outputs.
  On the high arcs the positive-hazard limit has height in the
  lower sublevel. Strict fixed products contribute one apiece.
  Thus A's identity (10) still transports the remaining degrees,
  and persistence contradicts the floor of a globally strict
  fixed product. If there are no fixed products the diagonal count
  at the top already contradicts degree one.
* M's switch truncation bounds the tail under all joint policies
  by comparing discounted counts to finitely many deterministic
  stationary policies. Conditional replacements after a switch
  remain legitimate replies to the downstream profile. Bounded
  short remainders and the finite list of starts permit a common
  horizon threshold. Taking a converging subsequence of truncated
  targets before selecting accuracy is essential here.

## Exact tests of coverage

Take three binary players. Stay exactly at the origin and unit
vectors, terminate surely elsewhere. Player 1 has live reward
$-a_1$ and terminal payment $-1$ on $011$, $+1$ on the other
exits. The other players have all rewards zero. The staying
component is a star with three mobile players at the center.
Every maximal rectangle is a line. This fails M's rectangular
condition and J's draw test. D's signed comparison also fails
at level zero against opponents $11$.

For completeness the previous [intersecting-lines result](../notes/CODEX_FACET__INTERSECTING_SETS_OF_CONTINUING_ACTIONS.md)
does not recover this case even via its relaxation. Player 1's
discounted limit is zero. Opponents $00$ cap it at zero. For
attempt probabilities $a,b$ of the opponents write $p=a+b-ab$.
At continuation zero and discount weight $\lambda$, action one
gives $-\lambda+(1-\lambda)p$. If this is negative, action zero
gives $-(1-\lambda)ab\ge-\lambda^2/(1-\lambda)$. Contraction
bounds the discounted value below by $-\lambda/(1-\lambda)$.
At the origin there is no solo exit and the live inequality
forces the center for player 1 to be zero. The pair of switches
by players 2 and 3 then gives player 1 less than its level.
The present slice proof does not need the missing comparison.
The same geometry can be used at two live states alternating
deterministically on every staying profile. Neither singleton
can then be an end component. These tests distinguish the
structural criteria. The example itself also has the direct
solution of staying at the origin.

Conversely if the reference state allows waiting there forever
as well as moving to another live state with a possible return,
a fixed positive hazard at that second state need not imply
departure under every reply. The shorter closed class breaks
the uniform duration and visit arguments. No conclusion for
general signed nested games follows from this review.
