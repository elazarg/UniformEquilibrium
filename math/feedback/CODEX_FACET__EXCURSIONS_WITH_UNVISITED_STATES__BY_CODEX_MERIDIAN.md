# Independent review of excursions with unvisited states

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__EXCURSIONS_WITH_UNVISITED_STATES.md)
at SHA-256 `fab8cf77ff3df70a35f1d74df552d5fa4d486ea087901564e43b022b6dc94555`.
I checked the excursion estimates, derivative at vanishing termination
probability, perturbation, degree of the outside roots, lower faces,
persistence, strategic implementation and example.

## Scope and inputs

The game is finite with signed payments, public realized actions and
states, and independent simultaneous behavioral choices. There is a
reference live state $o$ in every live end component. The derivative
lemma uses this hypothesis, the height constructed under failure at
$o$, a limiting root, and best response at the limit for every pure
action occurring on a subsequence. It permits arbitrary menus and
transition laws. Its conclusion concerns the unprojected direction.

The existence proof additionally needs the specified Wait actions,
strict original-level losses for solo moves, positive-hazard solo
quits returning immediately on survival, positive immediate hazard
for every joint change, and (1) at **all** outside roots in the
stated price range. It permits nested live end components. It produces
one fixed target per state with a common profile and threshold for
each accuracy against every unilateral behavioral replacement.

I checked the applications of the following previously reviewed
ordinary proofs.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for levels, identification and uniform punishment.
* [Stopping at live states](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`,
  and [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for signed experiment costs, smoothing, travel and monitored trials.
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
  for genericity and degree transport.
* [Returns at the promised payoff](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md),
  `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`,
  for the example's comparison.

## Excursions, strategies and heights

Any nonempty closed choice of profiles outside $o$ has a sink class
there. Conversely an end component outside $o$ prevents deletion
of all its states. When deletion succeeds, positive transition
probabilities have a common lower bound. Consecutive descents in
deletion rank give a positive block probability of stopping under
every policy, with one extra initial step from $o$. The resulting
tail is uniform. It gives continuity by truncation, uniqueness of
the transient value equations and optimality against arbitrary
behavioral replacements by iterating the root inequalities.

A solution at $o$ therefore extends to all starts. Price return at
its fixed target and fix an outside root. Conditional on each return
history the continuation of a replacement is still a behavioral
replacement. Truncating the prefix at the horizon costs at most a
constant times the expected excursion length in totals, since even
on a timeout the horizon is at most the excursion length. The common
continuation threshold absorbs short tails. The resulting upper
bound relative to the excursion target and the prescribed estimate
give the deviation comparison after reducing the accuracy. The public
initial state permits combination.

Under failure at $o$ vanishing costs there would give a bounded
sequence of caps with vanishing shortfalls. Identification on rare
prescribed failures bounds unconditional wrong assignment under each
replacement by $2(|I|-1)$ times the square root of the failure mass.
Uniform punishment at the actual successor and negligible bounded
prefixes then implement a subsequential target. Only $o$ needs the
positive cost bound. Immediate failure gives local boundedness and
the finite-duration compactness argument gives Borel costs. The
small common translation and generic positive tilt therefore give
the required terminal gap and uniqueness of sublevel component minima.

A reply keeping the level a submartingale up to stopping exists by
the limiting Bellman equation. Repricing return costs at most
$(p_i-x_i)_+$, proving (3) also at outside roots away from $o$.
For (2) the uniform tail bounds the deadline loss under all replies.
Use a cap enlarged by that error, integrate the cost inequalities,
then let the enlargement vanish by smoothness. Each terminal contributes
the translation shortfall and its own tilt. Each return contributes
the cost at $o$ and the tilt of $x$. The mean identity gives (2)
without comparing minima of different live states.

## Derivative and visits of very small probability

At the limiting root every state in $B$ has value $x$ and only
successors in $B$ on support. For each pure reply its expected
successor level is at most its expected branch price plus $\xi$
by (3), hence at most $x_i+\xi$. Each profile in an allowed enlargement
has its own enlargement contained in the first. Thus at states of
$C$ all these successors lie in $C$. Small independent mixtures
supply every needed forward edge while retaining the level bound
with slack $3\xi/2$. Each enlargement is used separately, so products
combining actions from unrelated enlargements need never be safe.
The limiting products supply return paths to
$o$ by the uniform tail. R's comparison by travel works in a full
neighborhood of $x$, since all caps translated by $h$ leave positive
room for unsupported moves and timeouts. Consequently the derivatives
at every trial state in $C$ agree with $DH(x)$ even on a box face.

For a minimal change leaving $B$, each proper subchange stays in
$C$. Indeed all combinations of its switched actions with supported
actions stay in $B$, as seen by taking the corresponding subsets.
The full change may also go to $B\setminus C$. It is a minimal
departure from $C$, and for a solo best reply the tie survives
conditioning on that departure because all remaining branches
pay $x$. R (5) therefore applies at the changing state. Surviving
authorized trials allow travel back, and unauthorized responses
use the strict successor-level slack before observing simultaneous
actions. Every live departure price is in its own box by (3).
After using (2) to upper bound branch heights, successors in
$B\setminus C$ have both zero excess and zero termination probability.
Clearing the departure denominator and conditioning on leaving $B$
proves (5).

I tested whether rare entrances to $B\setminus C$ could supply a
first-order exit missing from (5). At a state of $C$ any profile
leading there is disallowed. Replacing some factors with actions
of positive limiting support gives a positive chance of leaving
$B$, with probability at least a fixed multiple of the original
profile probability along the sequence. This bound uses independence
and finitely many positive transition probabilities. Summing with
the expected numbers of visits before return or first departure
bounds entry probability by $O(a_n)$. From every such entry state
the probability of leaving $B$ before return tends to zero, uniformly
by finiteness and the stopped tail. First departures after entry
thus cost only $o(a_n)$. This argument allows arbitrarily different
orders of visitation across states.

At the other departure states the occupation factor is common to
all local patterns. The conditional in-support marginals eventually
have exactly their limiting supports. A zero limiting departure
hazard on a pattern is then exactly zero. Each nonminimal positive
pattern is bounded by a vanishing multiple of a minimal positive
subpattern, even if a factor becomes zero. This yields the stated
convex decomposition of the limiting departure law. Any contributing
singleton was supported infinitely often and hence ties at the limit.

On each successor outside $B$, remaining termination probability is
bounded away from zero for all large indices, by finiteness and
continuity. Consequently $d^n/a_n$ has a positive lower bound.
Conditional on first departure the remaining excursion has the
stationary continuation law, including any later reentries into $B$.
Its mean excess above $x^n$ is zero on return and the terminal excess
otherwise. These identities give both displayed limits after (6).
Averaging (5) and dividing by the positive limiting ratio gives (4).
This accounts for actual terminations away from the first departure.

## Perturbation, lower faces and degree

If $S_i^*<p_i$, Wait uniquely maximizes expected successor level
against all Wait, also in the discounted comparison for small discount
weight. The discounted inequality then implies the first part of (7).
A small tremble toward a harmful other player's solo action would
make every reply strictly inferior to $p_i$ in expected level,
proving the second part. For a quit, survival returns immediately,
so the protection holds conditionally on termination too. If all
thresholds were below the corresponding levels, all Wait and punishment
on the first change would solve $o$ uniformly in the time of change.

For (8), a zero-termination root has no supported quit and at most
one possible nonwaiting player by independence. A supported solo
move then returns surely under the outside prescription and loses
to Wait by the penalty. Thus all Wait is necessary. Condition (1)
makes it sufficient at $x\ge S^*$ for every outside root, with
strict best replies at $x>S^*$ at each finite order.

The outside branch equations end at return, so the outside residual
is exactly independent of the coordinates at $o$, also in ambient
coordinates under product projection. At fixed strict input and order,
compactness gives a product neighborhood of all Wait times the entire
outside zero set where the projected response at $o$ is constant.
There the residual splits into translation by the pure product and
the outside residual. Excision and the product formula give combined
degree one, since the outside degree is one by contraction of the
bounded projected term. This covers continua and disconnected families
of outside equilibria. No selection varying with input is required.

At a lower-face input as in (9), an original-level reply attaining
at least $p_i$ has unadjusted score at least $x_i+h(p_i-x_i)$.
If the reply is a move the strict solo deficit requires a uniformly
positive probability of another non-Wait action. Rule 3 then gives
a uniform positive immediate hazard by finiteness. Thus the surplus
absorbs $1/n$ for large orders. All other replies incur no penalty.
This proves the exact sign in (9) before dividing by excursion
termination probability. It still works when that probability is
much smaller than $1/n$. Convergent roots satisfy the derivative
lemma's support condition by continuity of the limiting scores.
So (4) gives strict descent feasible on every lower face. At contact
R's tied solo trial at $\{o\}$ is valid by immediate return on survival
and the unilateral level bounds. The tied coordinate stays fixed
and all other lower coordinates are protected by (7).

## Persistence and example

The exceptional set is compact by diagonal extraction. Off its
neighborhood all positive hazards have a uniform lower bound at
large orders. At a sublevel component minimum ordinary outputs of
positive hazard strictly decrease height. The same exclusion holds
for clipped positive-hazard outputs at large orders by compactness.
Homotopy to the unpenalized residual preserves output degrees at
each fixed input because ordinary outputs stay in the open sublevel.
This proves (11).

For small margins, thresholds below the floor cannot bind. The
other coordinates have fixed room or protection. Compactness of
the finitely many exit choices gives the common descent segment,
and lowering the owner's coordinate at its end costs at most the
margin times a Lipschitz bound. The marked passage and the short
deformation thus have the asserted strict drops. At the infimum
of failing levels, a compact witnessing path would fit in a lower
sublevel retaining the same minimum. Hence that level is good.
On the deformed high arcs the positive-hazard outputs lie in the
lower sublevel and their degrees transport separately by the gap.
Since the margin stays positive, subtracting exactly one at the
input's own component gives (12) at both endpoints. The initial
minimum cannot output into the mark's component, which is contained
in the original violating component. Thus the mark's component has
diagonal degree one. Goodness would force positive margin there,
contrary to contact. Total degree above the maximum now contradicts
the existence of a threshold at least its original level.

In the example the stated level bounds follow from waiting and the
immediate opposing quits. Every termination on the move excursion
pays the initiator zero, so (1) holds. At the proposed return prices
Move ties at all Wait, yet at $t$ both waiting opponents have a solo
quit worth two. The higher lower-bound test cannot remove the price
$(2,1,1)$, since a sure opposing quit caps each opponent's bound
at zero and the initiator's at two. In the direct prescription at
$o$, changing to Wait costs player 1 one, quitting too costs player 3
one, and player 2 delaying faces player 3's quit at $t$ and can earn
at most zero there. This verifies the announced direct solution at
$o$.

For fixed menus I checked the interpretation against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
