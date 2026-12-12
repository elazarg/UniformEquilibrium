# Adversarial review of nested end components and public transitions

**Verdict.** I find the ordinary proof sound under the stated hypotheses.
No unresolved mathematical objection or missing strategic witness remains.
I checked `CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md`
with SHA-256

```text
550451afdce4709f3e043591cbd2b48e699f325262265243b016d97bb6f135ce
```

For the finite-tree argument and component degrees I checked the invoked
parts of `CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` with
SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

The conclusion covers finite games with public realized actions and
successors, nonnegative terminal rewards and zero live rewards. For
nonpositive live rewards the proof requires terminal reachability from
every live state. No strongly connected set for the sure edges may
contain a proper live end component. Initial states are observed. Each
target is fixed before the accuracy, and the horizon threshold is common
to all unilateral behavioral replacements. I did no Lean or Lake run.

## Cost, smoothing and choice of a common minimizer

* I tried to use a history that is negligible under prescription and
  likely after replacement. The feasibility constraints of (1) price
  every unilateral reply. Only the prescribed law weights successor
  costs. On failure the actual state is public, so a separate approximate
  infimum for that state and the identified player suffices. A finite
  average is bounded above pathwise by the terminal evaluation because
  all live rewards are nonpositive and terminal rewards are nonnegative.
  This includes never arriving. Thus the continuation cap is uniform
  in the remaining horizon. No single punishment against multiple
  players is needed.
* The finite-tree argument applies with early deadlines. For two pure
  replacements, the product of their two separate probabilities of
  any fixed leaf equals the prescribed probability times the probability
  with both replacements. Each side contains the same transition factors.
  Independent mixing preserves the identity. Cauchy–Schwarz on failure
  leaves, finite minimax, rounding and a union bound give the stated
  unconditional wrong-assignment probability. No division by a leaf
  probability or estimate conditional on failure is required. The
  resulting costs of wrong assignment, failure under prescription and
  the bounded prefix are respectively bounded by
  $4M(|I|-1)\sqrt\lambda$, $2M\lambda$ and $2MN/T$. Small cost bounds
  the promises by $M+\lambda$, giving the required compact selection.
* For measurability I rely on the manuscript's fixed-duration argument.
  Any converging sequence of promises with bounded fixed-duration cost
  has a subsequence of minimizing experiments converging in the finite
  product of simplexes and discrete stopping decisions. Feasibility
  persists and the objective is continuous. This gives lower
  semicontinuity for fixed duration and a Borel countable infimum.
  A wording caution is that coordinatewise monotonicity alone would
  not prove Borel measurability. The upper set consisting of $x+y>1$
  and an arbitrary non-Borel subset of $x+y=1$ illustrates the issue.
  The compactness proof resolves it independently.
* Immediate failure bounds the cost on bounded promise sets. The
  common shift has a full positive margin above the domain boundary,
  so ordinary convolution is smooth on a neighborhood of each box.
  If one state has cost bounded below by $a>0$, its tilted minimum
  is at least $a-\xi\sum_i b_i$, while terminal heights are at most
  $3|I|\xi+M\sum_i b_i$. There is an open set of admissible positive
  tilts. For a pair of states the pointwise minimum of their minimum
  functions is the infimum over the union of their affine families.
  At a differentiability point all attaining affine slopes coincide.
  Taking all states and pairs simultaneously by Rademacher therefore
  gives the common minimizer at ties. Above $M$ reducing a coordinate
  to $M$ leaves that shifted reply constraint redundant and strictly
  reduces the cost.

## Transfer, travel and an adaptive attempt to break the monitor

The one-step equilibrium bounds the expected unshifted successor
payment of every pure move by $w_i$. Replacing each live promise by
the punishment value costs at most $\xi$ per coordinate in expectation,
by separate approximate punishments and passage to the infimum. This
gives the lower box bounds. Appending experiments with the common shift
adds at most $h_i$ to any reply cap. A terminal branch leaves exactly
$\sum_i h_i$ of artificial slack in the prescribed cost, as used in
(2). For a uniformly transient stopping game the uniform tail controls
both the cost and the excess in every reply bound. A small common
increase of the cap can be taken to zero after smoothing. No continuity
of the unsmoothed cost is needed.

Travel requires a geometric tail only under prescribed play. A shortest
positive path policy gives a common probability of success over a bounded
number of stages by finiteness. A replacement staying inside the support
can change the hitting law arbitrarily. If it prevents a hit, the timeout
pays at most $x_i+\xi$. On the first unauthorized move, conditioning on
the prior history and that player's action leaves the other players'
current draws independent and intact. Thus (4) bounds the whole
transition, including immediate terminal outcomes. Successful travel
resets an experiment whose cap holds after every past. Letting the
prescribed timeout probability vanish gives equality of the potentials
by travel in both directions.

**Exact delaying and censoring test.** Take three players, live states
$o,d,z$ and terminal vectors zero and $(0,0,1)$. All live rewards are
zero. At $o$ the first two players choose bits and the third chooses
$L,R$. Unless both bits are 1, the successor is uniformly $o$ or $d$.
With two 1s, $L$ leads to the positive terminal and $R$ leads to $z$.
From $z$ play goes to the zero terminal. At $d$ only the third player's
choice matters, with $L$ leading to $o$ and $R$ to $d$. Then $\{o,d\}$
contains the end component $\{d\}$ but there is no sure edge from $o$
to $d$. All punishment values at $o,d,z$ are zero.

Use $B=\{o,d\}$, $x=(0,0,1/2)$, $u_z=0$, two prescribed zero bits and
a fair third action. The joint switch has $p_*=1$, $G=x$. Under ordinary
play each trip from $d$ takes more than $k$ stages with probability
$2^{-k}$. The third player can force it to last forever. The timeout
then gives zero and satisfies the replacement cap regardless of the
trip duration. Alternatively the third player could always choose $L$
at trials. The statistic increments before normalization are $1/2$
at $L$ and $-1/2$ at $R$, with $c_3=0$. On a full sample with all $L$
the discrepancy is $1/2$. Front-loading $L$ and compensating later can
conceal this choice if a departure censors the sample, but the chance
of any monitored departure for that player is at most $N\beta^2=t$.
For a tested member who front-loads attempts the bound is instead
$(2N\beta+1)\beta=2t+\beta$. This test concerns the local travel and
trial estimates, without assuming that the hypothetical minimizing
state set occurs in this game.

In general the monitored estimates withstand the following attacks.

1. For a nonmember of the exit, conditioning on each reached trial
   and her action leaves probability $\beta^r$ of all attempts. The
   conditional expected excess uses the statistic of that very trial,
   including when it ends in departure. For a member the coefficient
   on her attempted action is $\beta^{r-1}p_*(G_j-x_j)$. Thus the
   total excess is bounded by $t\mathbb E_j S_j/p_*$. An actual
   terminal payment can only reduce the bound compared with its
   shifted promise. The untested sole member has zero conditional
   excess bound by the tie, even if she tries at every opportunity.
2. A deliberate unauthorized act ends the procedure before any other
   decision. Relative to (4) perturbing the simultaneous opponents
   costs at most a constant times $\beta$, by coupling their current
   actions. The shift leaves at least $\xi/4$ of slack for large $N$.
   Count triggers and timeouts within $B$ have the same slack.
   Hence the entire trigger contribution is bounded by $-(\xi/4)u$.
   The count cutoff includes at most one excess attempt. For fixed
   $t$ and large $N$ the tested member counts are bounded after
   normalization, and the same holds for nonmember sums. On the
   complement of triggers and monitored departure the test passes.
   This yields the claimed $C(u+t)$ error for the stopped statistic,
   of either sign, before multiplication by $t$. Choosing $t$ small
   absorbs the $Ctu$ term uniformly in the replacement.
3. Prescribed trials can be generated afresh after each successful
   trip. Coupling to a full independent sample changes the outcome
   law only by the vanishing probability of a check or timeout.
   In particular the ideal departure law is used unconditionally.
   Relative to $v=x+h$, the cap increment is $t(G-x)+e\mathbf1$.
   The average ideal branch cap increment is $w_N(G-x)$, with the
   terminal shift charged as above. Their difference gives precisely
   the stated cost slack up to the vanishing prescribed errors.
   Even if the new unshifted point is just outside the box, the
   shifted inputs remain above $P(d)$ for sufficiently small $t$.
   Adding back the tilt cancels the linear contribution of $G-x$.
   The extra tilt times $e$ vanishes after division by $t$ and the
   final $\tau\downarrow0$ limit. This verifies (5).

## The two sinks and the public draw

At a state of $D$ the right side of (2) is at most $m$. Equality
and uniqueness force the full equilibrium law to stay in $D$ with
value $y$. For any unilateral action with positive departure chance,
the conditional mean on leaving is at most $y_i$, since all other
successors carry exactly $y_i$. Punishing at the first outside state
and assigning zero on no departure gives (3), taking approximate
infima separately. If a coordinate is on any lower face, (3) forces
it to be $-\xi$. All outside assignments are at least $-\xi$. This
justifies the needed short feasible directions at $y$.

The first sink uses **strict** travel inequalities. If a proposed
change and all its subsets stay in $D$, independent small mixtures
make each combination occur while retaining the strict inequalities.
The sink property forces them all to stay in $B$. Therefore a minimal
exit from $D$ remains minimal for $B$, even if the changed move has
additional destinations in $D\setminus B$. The latter pay $y$ and
have height $m$. A tied solo exit remains tied, and the strictly
lower outside height on positive mass makes (5) contradict minimality.
This excludes joint exits and all solo ties from $D$ at Nash products
of states in $B$.

A newly positive solo denominator near such a product would have a
pure witness. A minimal subset of changes giving departure must include
the solo mover, since the nearby staying support contains the old
support. It cannot consist of that mover alone. This excluded joint
exit proves openness of the Nash subset within a staying component.
Closedness follows by continuity. At a pure vertex, all combinations
of individually staying changes must stay by the same minimal-subset
argument. Combining each change with an adjacency in either direction
proves equality of the menus throughout the component, hence the
rectangle claim.

The second sink uses the Nash transitions alone. All products in the
selected rectangles stay in $C$. Any outside action against pure
opponents on a rectangle must have positive departure from $D$, or
adjacency puts it in the rectangle. Thus all these outside actions
are strictly inferior on leaving $C$, including the possible extra
mass at $y$. Finite pure menus and compactness give uniform gaps and
preclude new equilibria under sufficiently small perturbations. A
path to a terminal state precludes every menu being full everywhere.

For a pure public draw, any changed action is unauthorized. For the
parity draw, conditional on any supported action chosen by the deviator
one fresh independent fair bit still masks the parity. The subsequent
state can be correlated with that bit, but travel from **every** resulting
state has the required branch cap. Choosing an unsupported action
instead is bounded at the central promise. Prescribed timeouts vanish.
The common translation and affine tilt therefore preserve the Jensen
inequality. For a fixed branch weight $0<\theta<1$, taking arguments
$x+(1-\theta)td$ and $x-\theta td$ gives second derivative coefficient
$\theta(1-\theta)/2>0$. This establishes convexity on the needed
segments even for a biased transition.

For each nonsentinel threshold, (6) gives strict distance above the
common floor if the largest punishment value is positive. Otherwise
the floor is $-\xi$ and every outside assignment is strictly above it.
A sentinel coordinate has zero punishment throughout $C$. The contact
set is nonempty because there is at least one outside move. Its distance
from $y$ stays positive as the perturbation vanishes by the original
strict gaps. This gives the strict height comparison by compactness
and uniqueness, without requiring the new outside heights to be below
$m$. A maximizing tied solo action at a minimizing contact gives
strict descent with its tied coordinate unchanged. A short displacement
stays in $K$, and the segment from $y$ stays in the travel neighborhood
by proximity to the original segment in $R$. The segment must meet a
first zero margin even if other margins become negative. Convexity
would violate the minimum on that boundary. Thus each supported pure
transition has one certain successor, and at most one menu at a time
is nontrivial on a selected rectangle. The selected transitions already
connect $C$, giving the required strong connectivity by sure edges.

## Final degree argument and scope

If $C$ contains no proper end component, a closed choice set away from
$o$ would contain a recurrent class of one stationary selection. Rank
deletion therefore gives uniform tails for return or departure even
under adaptive play. Every stationary staying rule is irreducible by the
same argument. The projected residual on all state-player simplexes
has degree one by scaling its projected term. Root inequalities hold
from every state and iterate up to stopping. At the unperturbed input
$y$ the stopping comparison applies from **each** state, forcing every
evaluated vector to equal its own unique minimizer $y$. Hence every
root lies on the original rectangles. A convergent sequence of roots
as inputs and outside perturbations approach these data cannot use
off-menu actions near its limit because all such gaps are strict.
Thus near $y$ there is no positive departure, joint exit or solo tie.
Away from that fixed neighborhood the gap above $m$ is uniform, while
outside heights approach at most $m$. This proves (7) and supplies
the common positive constant in (8).

I checked the distinction between the input box $K_o$ and the smaller
intersection $K$. Zero departure forces a staying rule at every state
by irreducibility of any supported completion. For such a root each
nonsentinel solo bound and (6) put the input above every corresponding
lower face. For a sentinel the lower faces all equal $-\xi$. The
short directions used at contacts are therefore feasible in $K$, and
travel identifies the derivatives along them. In the limiting exceptional
set compactness preserves both feasibility and strict descent.
For rectangular faces only a positive gap above the lower endpoint
is needed for the passage correction. There are finitely many faces,
so the earlier construction works using their minimum positive gap
in place of any specific numerical room.

For clarity, outside the exceptional set every contributing staying
component is a whole rectangular face. Projection near such a face
suppresses outside actions. Contracting the projected term to a point
of the face keeps all local zeros inside it, giving degree one.
Compactness separates positive-departure roots uniformly away from
the exceptional set. After scaling by $1/\gamma$, (7) and (8)
supply the drop and contact estimates in the earlier proof. Its
partition-of-unity descent uses convex combinations of strictly
decreasing feasible directions, with Taylor error proportional to
their total weight. The deformed upper path is covered by the lower
sublevel and the set separated from the exception. Loop erasure leaves
distinct lower components joined by separated arcs. On each arc the
active faces are constant and all positive-departure outputs stay in
the lower sublevel. The selection returning to a fixed lower component
is clopen there, so its degree transports after subtracting the active
face count at either endpoint. For the next destination, earlier arcs
retain zero entry from the original minimizer. Its own degree consequently
equals the current arc's face count. Goodness at the infimum and equality
of these counts keep the lost face strict through the destination,
contradicting the final contact. This works even if counts differ
between arcs. If no rectangular faces exist, total degree one already
contradicts the count at the global minimum. Otherwise a face strict
on all of $K_o$ contradicts its negative margin at a lower coordinate.
This proves the proper-end-component obstruction.

Any sure-strongly-connected witness lies in a maximal strongly connected
component of the sure graph, where its proper end component remains
proper. Conversely such a maximal component is itself a witness. The
test permits the random nested example above and excludes a sure cycle
with an additional sure self-loop. Failure of the test makes no prediction
of nonexistence. The fixed-menu assertion agrees with
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`) via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
`GameTheory.RecursiveAbsorption.game`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/RecursiveAbsorption/Game.lean`)
uses two players and one live state. The finite-tree comparison is the
direct public-transition variant of [Alon et al., Theorem 2.6 and Remark 2.10](https://arxiv.org/pdf/2203.03744).
The present result is ordinary mathematics for the stated subclass.
It gives no conclusion for unrestricted signed rewards or all finite
stochastic games.
