# Adversarial review of signed absorbing games with rectangular components

**Verdict.** I find the ordinary proof sound for the stated class.
I reviewed the full [manuscript](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
at 26,715 bytes with SHA-256

```text
4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b
```

The result allows arbitrary signed action-dependent stage rewards,
stochastic termination and signed terminal payments in one live
state. Every connected component of the pure profiles with zero
termination, using unilateral adjacency, must be rectangular.
The conclusion fixes the target before the accuracy, with one
profile and threshold covering all longer expected averages and
all unilateral behavioral replacements. There is no requirement
of high absorption, observation of mixed actions or public
randomization. I found no missing strategic input or remaining
mathematical objection.

I checked the uses of the previously reviewed notes at these digests.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [D](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
  SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`
* [The generic tilt argument](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  SHA-256 `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`

For fixed menus the conclusion matches `IsUniformEquilibriumPayoff`
and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
Multiple continuing actions and stochastic hazards go beyond the
quitting table in `quittingGame_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/FinitePlayer/Existence.lean`).
The signed test of D can fail even for one rectangle, as checked
below. I did no Lean or Lake run.

## Selection and implementation

The discounted equation of L yields (1) by uniform convergence of
its finite tables. Against any opponents some pure action has
nonnegative discounted excess. To test the converse use of this
fact in the selection proof, I allowed the separating functional
to put zero weight on the live coordinate. Strict negativity on
finitely many pure actions survives a sufficiently small positive
increase of that weight. After normalization the outside weights
are finite, so the proposed independent probabilities are valid for
small discount parameters. For an inside action the ordinary
product contributes exactly zero to the termination term. A single
opponent change has probability $\lambda c_{j,a_j}+O(\lambda^2)$.
The limit after division by $\lambda$ therefore uses only
$P_i^\lambda\to P_i$, with no rate assumption. All outside actions
have strictly negative limiting excess before division, by the
uniformly positive solo hazard. This contradicts the Bellman
inequality and proves simultaneous feasibility of (2).

An outside action against a pure inside opponent profile cannot
stay by adjacency. This also makes the denominators uniformly
positive under any inside mixing. Strict triggering and continuity
give the closed graph, including at a threshold equal to $P_i$.
On a face with one choosing player the opponents of that player
are fixed and every other correspondence has just its sole menu
action. One fixed selection works at every point of that face.

When every solo threshold is below $P_i$, protection implies a
stationary mean at least $P$. Against that product every unilateral
action with continuation $P$ yields at most $P_i$, so the singleton
meets L's admissibility condition. Its average test sees changes
within support, while the first unsupported action is priced before
observing the simultaneous opponents. L supplies the independent
uniform punishments. For the alternative finite-experiment argument,
a replacement may force a failure almost surely. R's leaf assignment
bounds the unconditional mass of failure with wrong blame by
$2(|I|-1)\sqrt\alpha$ and the feasibility condition already charges
$P$ on those leaves. Correct punishment works after each realized
prefix. The finite duration and short-tail errors in the manuscript
then hold for signed rewards. Bounded caps along small-cost
experiments supply the fixed target by subsequential convergence.

## Derivative and the two-player draw

At a Nash root the response in (1) gives the mover at least
$x_i+\mathbb E d\,(P_i-x_i)\ge\min(x_i,P_i)$.
This proves the lower box bound in (4). Upper bounds follow by
averaging and the common translation accounts for terminal
shortfall in the cost. The positive cost lower bound makes it
possible to separate all heights from the terminal heights.
The countable rational-box tilt argument includes minima relative
to lower-dimensional faces of the box.

For (5) I tried a player reacting to the history by changing only
the supported actions that influence a solo exit's conditional
law. With attempt probability $t/(Np_*)$, the other player's
expected excess over all authorized departures is bounded by
$t/p_*$ times the expectation of R's stopped statistic. The
current solo attempt is independent of that player's action given
the past. The stopped statistic is bounded even on exceptional
paths. Monitored departure has probability $O(t)$ under this
replacement. The interruption probability $u$ contributes at most
$O(tu)$ to the error, absorbed by the translated slack on failure
or an unsupported move. Against the solo mover the conditional
departure excess is nonpositive on every attempt, even if this
player attempts immediately and repeatedly. Thus no law is
conditioned on later checks passing. For any direction the inputs
to the unsmoothed cost have at least the translation slack minus
$O(t)$ above $P$. Taking the limits of R in order, including the
last limit in the test tolerance, proves the derivative inequality
also for outward directions. Feasibility for use at protected
products follows separately by (3) and the zero owner coordinate.

On a face with two players able to mix, perturbing the product
within the face preserves slack for the unsupported-action test.
The product of two nonconstant centered indicators has positive
variance even under biased probabilities. Conditioning on any
one supported action leaves at least one independent centered
factor. Every supported reply therefore preserves the average
branch cap, and an unsupported reply is priced by the slack.
The smoothed inequality gives nonnegative Hessian in each
direction throughout a relative neighborhood of the region.
If there is no feasible first-order descent, local convexity
gives a relative local minimum. Equality with a threshold is
excluded by feasible descent. Strict thresholds make any initial
part of a segment of tied minima on the region also relative
local minima of the box, contradicting the tilt. A contact exists
by failure of the stationary implementation. The lowest contact
can be moved to lower height keeping one active coordinate fixed.
The whole segment from the unique minimum to that new point stays
in the convexity neighborhood by compactness and convexity of
the original region. It must meet contact, giving the claimed
contradiction.

## Perturbations and extremely small hazards

The finitely many staying faces are disjoint compact sets. A
staying product has a rectangular support whose vertices are
connected by single-player changes. Thus each nearby normalization
is well defined within its own neighborhood. The partition
construction needs only a closed graph with compact convex values.
Any chosen values at centers tending to a point approach its
value set in distance, and convex combinations preserve this
distance bound. This works for sequences approaching the face
from outside.

At a root the projection variational inequality is precisely
optimality in (7) with the center fixed. In particular
$$
 W_i(q,x)-p_i^n(q)\cdot L_i(q,x)
 \ \ge\ \frac{1}{2n}\|q_i-p_i^n(q)\|^2 .
$$
No additive $1/n$ error remains. On a staying face comparison
with the inside center forces equality of the actions, restoring
ordinary Nash optimality there. On a fixed face at strict margins
the projected term maps a neighborhood into that face. Its
restriction is $(1-1/n)q+p/n$. The homotopy to $p$ therefore has
no other local zero, including at boundary points of the face.

For $q^n$ approaching a staying face with outside masses $h_i^n$,
the probability of the event that exactly one player is outside is
at least $(1-\sum_i h_i^n)\sum_i h_i^n$ by independence. Every
such profile has a common positive lower hazard. Multiple outsiders
therefore contribute $o(d_n)$. A strictly inferior action cannot
remain in support since the correction to marginal payoffs is
bounded by $1/n$. The limit conditional payment is a mixture of
tied solo vectors, so linearity gives (8). At a lower coordinate
the limiting product itself need not be protected. Comparing
instead with the inside center uses (2) at the limiting opponent
product. Conditional on one outside opponent action, the other
inside laws converge to their limiting coordinates. Negative
excess is at most $o(1)$ for each of these finitely many cases,
weighted by total probability $O(d_n)$. Cases with no outsider
contribute zero and multiple outsiders cost $o(d_n)$. The exact
comparison above gives the required lower bound after division
even when $nd_n\to0$.

### Exact attempt to break the comparison

Use the manuscript's Row and Column example. Waiting caps Row at
zero and Row playing B guarantees at least zero. Column can exit
for one from the next stage and nothing higher is available in
the long run. Thus $P=(0,1)$. D's signed test at zero compares
$-1$ with $1$ against Exit, and the terminal iteration of the
[signed terminal note](../notes/CODEX_FACET__TERMINAL_EXPERIMENTS_AND_SIGNED_REWARDS.md)
for Row stays at $-1$ since Column can wait.

Take $\xi=1/4$, $x^n=(-1/4,1-2/n^3)$ and the protected center
$(\mathrm B,\mathrm{Wait})$. For large $n$ a root near the
center has Column maximizing $2e/n^3-e^2/n$ up to an additive
constant, where $e$ is the probability of Exit. Its unique choice
is $e=1/n^2$. Row prefers B by $2e$ and the center reinforces that
choice. Thus indeed there is this root and $d_n=1/n^2$. Row's
excess divided by $d_n$ is $5/4$. An arbitrary center could
invalidate the conclusion. With center A for Row, the probability
of B instead maximizes $2eb-b^2/n$, giving $b=1/n$.
The normalized excess is then $-3/4+2/n$, strictly negative for
$n\ge4$. This wrong center violates (2). The example tests the
perturbation locally without assuming the game is unsolvable.

## Degree transport and the last contradiction

The diagonal definition of the vanishing positive hazard set
gives a closed subset of the box. The other two parts of $Z$ are
compact projections. Their feasible descent rules exclude all
relative local minima. Away from a fixed neighborhood of $Z$ a
sequence of orders tending to infinity with vanishing positive
hazards would itself yield a point in $Z$. The same limit argument
for other staying roots uses the graph approximation and equality
to the center. Strict fixed faces are consequently the entire
staying contribution there.

At any fixed input in an open sublevel, the homotopy switching
off the perturbation keeps the clipped outputs in that sublevel
for all sufficiently large orders. Otherwise compactness gives
an ordinary root violating (4). Thus component degrees at such
inputs agree with ordinary degrees. At a component minimum the
positive hazard gap and (4) force all large-order positive-hazard
outputs strictly below the component minimum. The remaining
strict fixed roots each contribute one, proving (9). In
particular this reasoning requires no exact height estimate for
a perturbed root of arbitrarily small positive hazard.

For the passage to contact the finite choice of $\xi$ leaves
a fixed positive separation from thresholds below $P_i$ on
fixed faces. Near zero margin only an index with threshold at
least $P_i$ can be minimizing. The exit direction has uniform
room and a strictly negative derivative by compactness at contact.
One can mark by half the uniform time and before displacement
$\eta/2$, leaving enough drop for the possible final coordinate
correction. In the deformation near $Z$ all selected endpoint
directions are feasible by convexity of the box. The common
negative derivative bound times the nonzero weight dominates the
step error uniformly, since the norm also scales by that weight.
Local minima are fixed. Choose the step small enough that landing
near $Z$ implies starting where the nonzero weight is at least
one half.

A violation at the infimum bad level would restrict to a lower
sublevel containing its compact witnessing path. In the nearby
bad level, the deformed path to the mark keeps positive margin.
Its endpoints lie in distinct lower components by goodness and
contact. A finite subdivision subordinate to the two open sets
and loop erasure need no global finiteness of components. Along
a retained arc the positive-hazard selection has a uniform gap,
and a compactness limit using (4) puts every such clipped output
in the lower sublevel for sufficiently large orders. Open and
closed selections of the compact zero graph transport degree
there. Endpoint comparison only needs those two fixed inputs.
Removing the $k$ strict fixed roots gives (10) with the stated
signs. For a future component the initial entry is zero, and
every earlier arc leaves it zero regardless of its own count.
The incoming arc raises the diagonal to its count $k$. Goodness
then propagates exactly those $k$ strict faces to that entire
component, since all are strict at the endpoint and its count
is $k$. The last component cannot contain contact.

Finally above all heights the total degree is one, forcing a
strict fixed face throughout the box. Its protecting product
would have to violate this at a lower endpoint since at least
one threshold is at least $P_i$. With no fixed face (9) already
contradicts total degree one. For a nonrectangular component
such as the three staying vertices of a binary square the
exactly-one hazard estimate can fail, so this review gives
no conclusion for arbitrary staying sets.
