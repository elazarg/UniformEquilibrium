# Adversarial review of nested end components and public transitions

**Verdict.** I find the ordinary proof sound under the stated hypotheses.
No unresolved mathematical objection or missing strategic witness remains.
I checked `CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md`
with SHA-256

```text
82ee524bfe6938037f6efb50b12799b2292cbe8adc8beec035a711c1515617ca
```

For the finite-tree argument and component degrees I checked the invoked
parts of `CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` with
SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

The conclusion covers finite games with public realized actions and
successors, nonnegative terminal rewards and zero live rewards. For
nonpositive live rewards the proof requires terminal reachability from
every live state. I approve both the graph test and the stronger
necessary obstruction. Failure requires a strongly connected selection
of whole staying rectangles, one per state of a live set. Each selected
profile has a certain live successor, at most one player has a choice
per rectangle, and at least one such choice changes the successor.
Initial states are observed. Each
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

## Testing an action cut that returns inside

I checked the revised stopping argument without assuming a bound on
the time to return under arbitrary profiles. In the one-stage successor
game all Nash products lie on the finitely many disjoint rectangles
already identified. At any such product the projection threshold in
each simplex is the common payoff of its inside actions, even at a
boundary point of the face. Outside actions are strictly suppressed.
Compactness gives a neighborhood mapping into the face. Contracting
the projected term to a point in the face keeps all zeros inside it
and gives degree one. Total degree one and additivity now force exactly
one Nash rectangle per state. This uniqueness concerns Nash rectangles
at the original promises. Other pure staying components may exist.

For an exact test take two live states and two binary players. Use
zero live rewards. At either state $00$ switches states and $11$ stays
put, both surely. Each mismatch returns to the current state with
probability $1/2$. Otherwise $01$ exits for $(2,0)$ and $10$ exits
for $(0,2)$. At common internal promise $(1,1)$ action zero strictly
dominates action one for both players. Hence $Q_s=\{00\}$. The two
self-loops defeat a return bound based only on physical departure.
If both players instead choose fresh fair bits, from the reference
state the cut and return probabilities are

* an internal cut with probability $1/2+(1/4)(1/2)=5/8$,
* a terminal cut with probability $1/4+(1/4)(1/4)=5/16$,
* an uncut return with probability $1/16$.

In particular a mismatch cuts even when it returns immediately to the
reference state. A unilateral outside move against zero has expected
cut payment $1/2$ for its owner at those cut promises, incorporating
both the terminal and internal possibilities. This tests the stopping
formula locally without asserting a positive minimum cost in this game.

## The stronger degree and graph obstruction

If each selected rectangle has a single destination, strong connectivity
makes the successor map one cycle. Before the first cut every reached
state follows this cycle. Thus the excursion has length at most $|C|$
under every deviation and a state appears at most once before stopping.
Backward induction applies to arbitrary history-dependent replies.
Prescribed and replacement paths both use the public joint action
to distinguish a cut from an uncut return. A cut inside $C$ appends a
fresh experiment priced at $w_t+h$, exactly as for any other live
successor. This permits the stopping comparison (2) even when two
leaves have the same state and different continuation promises.

At $x=y$ with the original promises, work backwards from the state
preceding $o$. Its entire payoff table is the original successor game,
so its value is $y$ and all its roots use its selected rectangle. This
repeats at each predecessor. Compactness of the root graph and strict
outside gaps exclude off-menu support near these data, even after
small changes in all live cut payments. Thus no root near $y$ cuts.
On the remaining compact inputs $H_o$ exceeds $m$ uniformly. The
maximum cut height can be made arbitrarily close to or below $m$,
including for internal cuts, which proves (7).

A zero-cut rule must use the selected menus at every state because
the uncut cycle visits them all. Against its opponents an outside
move cuts with certainty. A player cannot gain from evading this
stop forever in the punishment comparison since indefinite nonarrival
has terminal evaluation zero. The strict slack between cut promises
and successor floors, also at internal cut destinations, therefore
gives (6) with cuts. A nonsentinel threshold is uniformly above
$-\xi$ and, when the maximum punishment value is positive, at least
that maximum minus $\xi$ plus the strict slack. With no outside move
the punishment is zero at all cycle states. Thus every zero-cut root
input lies in the intersection $K$, though the degree is taken on
$K_o$. This gives the short feasible directions in $K$.

At a tied outside move the sole member's authorized attempt ends the
trials with probability one. Even a reply choosing this move immediately
has conditional excess at most zero because the expected **entire**
cut vector has the required coordinate, with terminal translations
only reducing the upper bound. For a nonmember the statistic must
sum over every possible successor of the attempt. The monitored-cut
probability under that replacement is bounded by $N(t/N)=t$. A
deviation outside the currently authorized support can trigger failure
even if it would stay on the cycle. Its cap uses (4), conditioning
before the simultaneous opposing draws. The previous computation of
(5) thus applies, and cycle travel identifies the derivatives along
feasible segments in $K$. Separation from $y$ at all ties gives (8).

The tied-root set $Z$ is compact by projection over the compact face
and finitely many outside actions. Away from $Z$ the zero-cut root
subset is clopen in the connected face $Q$, hence empty or all of it.
In the latter case every outside action is strictly worse, so local
projection gives degree one and excludes nearby positive cuts. On any
compact region separated from $Z$, positive cuts at roots consequently
have uniform positive probability. There is a nonsentinel coordinate
since otherwise all pure profiles at every state remain in $C$,
contrary to terminal reachability. Its maximal threshold exceeds
the corresponding lower endpoint of $K_o$. The margin is therefore
negative somewhere. Scaling by $1/\gamma$ gives the two descent
estimates of the earlier proof, including passage using the positive
room at each nonsentinel threshold. At all inputs of nonnegative
margin every rule on $Q$ is a root.

In this one-face application the upper path after deformation has
positive margin throughout. Each separated arc therefore removes
exactly one face of degree one at both endpoints. All positive-cut
outputs on the arc are in the lower sublevel by (7), so selection by
any fixed lower component is clopen. In the loop-erased walk the degree
entry to the next destination starts at zero by minimality and stays
zero until the current arc. Restoring the excluded face gives degree
one at the destination. Goodness at the infimum propagates strictness
over that lower component, contradicting the final contact. Hence
total degree one on the full box would force strictness everywhere,
contradicting the negative margin.

It follows that a selected rectangle has two certain successors reached
by profiles differing in only one player's action. A simple directed
cycle through the branching state either already omits a state or can
be shortened by taking the other outgoing edge and following the cycle
back. This includes a possible self-loop. Its states form a proper end
component. For the original graph test, containment in a maximal sure
strongly connected component preserves proper containment of this end
component. The stronger test applies to the two-state example above
because the only distinct sure destinations require changing both bits.
Failure of either sufficient test alone makes no nonexistence prediction.

The fixed-menu assertion agrees with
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

## Additional review of the reduction to deterministic transitions

**Verdict.** I find the universal equivalence sound in ordinary
mathematics, with no unresolved objection. I verified the extended
manuscript's SHA-256

```text
22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2
```

and the unchanged first 38,269 bytes with the digest at the start of
this review. The reduction uses **zero live rewards and nonnegative
terminal rewards**. It preserves the players and does not increase
the number of live states. The deterministic class has one continuing
rectangle per state with at most one player having a choice, a strongly
connected continuing graph with a genuine choice of destination, and
a common positive assigned vector giving exactly those Nash faces with
strict outside gaps. All other profiles terminate for strictly positive
payoffs. The equivalence leaves existence on that class open.

### Minimality and survival

The immediate implication uses inclusion of this deterministic class
in the original class. For the converse, minimization of the number
of live states is available with the players fixed. Replacing a solved
state by its target as terminal is legal because every coordinate of
the target belongs to $[0,M]$. In the implementation the replacement
is undone **once**, at the first visit. The restarted strategy handles
any later visits to the same state itself. Conditional on each entry
history the remaining reply is admissible, even when the history is
unreachable under prescribed play. The stated bounds for short and
long remaining horizons then transfer both delivery and incentives.
Minimality therefore excludes even one individually solved live state.

For the game on $C$, an uncut profile has its original successor in
$C$, with assigned payment $y$. A cut receives the conditional mean
of the original assigned vector given that profile, plus $k\mathbf1$.
Thus every entry of the new one-stage table at $Y$ is translated by
the same vector, preserving all products and strict gaps. Every cut
coordinate is at least $k-\xi>0$ and all are bounded by $M+1+2\xi$.
The values $Y$ need not be realized in the equilibrium.

I tried to sustain a positive probability of no eventual cut. At fixed
$k$ use a sequence with terminal regrets tending to zero. Such profiles
follow from uniform payoffs by taking limits for each fixed replacement.
If survival is at least $c>0$ along a subsequence, choose a separate
finite date for each profile with remaining finite-cut probability
tending to zero. Let $p_h$ be the prescribed probabilities of the
still-live histories there and $B_i(h)$ the conditional best values.
Following the prescription and optimizing separately on that finite
set of histories gives
$$
 \sum_h p_h\sum_i B_i(h)
 \le |I|\big((M+1+2\xi)\Pr(\text{later finite cut})
                 +\text{maximum initial regret}\big).
$$
Approximate optimizers suffice. Since $\sum_h p_h\ge c$ and values are
nonnegative, a common history makes all the conditional caps small.
Pass to a fixed current state. Resetting there with the chosen public
prefix as a parameter preserves the law through the first cutting
action under every replacement. In the original game even arbitrary
post-cut play gives each average at most $M B_i(h)/(k-\xi)$ against
that player's replacement. Prescribed play has the same bound. With
zero live rewards this solves the state at target zero, contradicting
minimality. Keeping $k$ fixed in this argument is essential. The proof
selects the small-survival profiles separately before sending $k$ to
$\xi$, so it requires no uniform rate in the shrinking positive floor.

### Pulling back an adaptive reply and its cost

For (9) an arbitrary live history of the reduced game defines opponents
starting afresh at its final state. They mimic the prescribed opponents
to the cutting action, then punish the designated player separately at
each actual successor. A cut going back to the same state also restarts
the punishment. Conditional on the realized cutting profile, the
terminal cap is at most the transition mean of $u_{t,i}+\xi$ plus
the punishment error. This is bounded by the reduced reward plus that
error. Infinite survival pays zero. Taking the supremum over replies
and then letting the error vanish proves (9) even off path.

The important deadline attack is to steer an originally rare unfinished
history to high probability. For one such replacement, let $E$ be a
cut by $N$ and let $d$ be the state at the unfinished deadline.
In the reduced game follow the replacement to $N$ and then optimize
separately on every unfinished history. In expectation,
$$
 \mathbb E_i[\mathbf1_E R_i^k+
             \mathbf1_{E^c} B_i^{\rm rem}]\le B_i.
$$
In the original experiment (9) covers the unfinished payment $P_i(d)$.
On a cut the successor experiment adds at most $h_i-k$ relative
to $R_i^k$ in conditional expectation. Since $h_i>k$, the total is
at most $B_i+h_i-k=x_i^k+h_i$ even if $E^c$ becomes certain. The
comparison uses conditioning on the action before drawing the actual
successor. The continuation may depend on that successor arbitrarily.

Only under prescription is the missing mass $\le2\eta$ needed.
Expanding the full prescribed terminal payment gives
$B=\sum_t\pi_t^k(u_t+k\mathbf1)+O(\eta)$, hence
$x^k=\sum_t\pi_t^k u_t+O(\eta)$. In the cost, the missing shift on
terminal branches contributes exactly the artificial translation
charge. Unfinished failure, its bounded payment, missing shift and
near-minimizing continuation errors all cost $O(\eta)$ uniformly.
The lower bound $x^k\ge P(s)-k\mathbf1$ and $k\downarrow\xi$ put
the limit in $K_s$ and all translated arguments in the domain.
Convolution permits passage to the limit even if some $x^k$ lie
outside $K_s$. The affine tilt error is also $O(\eta)$. The limiting
successor weights sum to one, so equality with the maximal minimum
forces all mass onto $D$. Adding back late finite cuts changes this
by at most $2\eta$. Using the original outside promises, before any
increase, is necessary for the strict height comparison.

### An attempted escape by simultaneous cuts

For an exact local test use two live states and three binary players.
With players 2 and 3 both choosing zero, player 1 chooses between
staying put and switching states. If players 2 and 3 both choose one,
stay put surely. For $10$ and $01$ by those players, terminate for
$(2,1,3)$ and $(2,3,1)$ respectively. At assignment $y=(2,2,2)$,
zero strictly dominates one for both 2 and 3, so their zeros and
either first-player action give precisely the required rectangle.
If 2 and 3 independently choose one with probability $1-e$ each, then
$$
 p=1-e^2,\qquad \ell=2e(1-e).
$$
Almost all cuts lead back inside as $e\downarrow0$. Yet player 2
choosing zero has immediate reduced expected payment $(1-e)(3+k)$,
exceeding $Y_2$ by $1-e(3+k)$. This tests the local estimate without
asserting that the example is a counterexample or produces these
minimizers.

In general the exactly-one lower bound gives
$\ell\ge c(1-p)p$ for some fixed $c>0$ by adjacency and independence.
If $\ell/p\to0$, then $p\to1$. At a limiting product with $p=1$,
$\ell=0$, at least two players must choose outside actions surely.
Otherwise the only forced outsider would sometimes be alone.
Consequently **every** unilateral change still cuts. The original
assigned payoff is $y$ for this product, and its failure of Nash yields
a strict pure gain realized immediately after shifting. Continuity of
the maximum immediate gain and compactness, including the endpoint
$k=\xi$, prove the common positive margin. Strict positivity of shifted
rewards at this limiting endpoint is unnecessary.

Finally sum over all live histories, weighting each by the probability
of reaching it before a cut. Where $\ell\ge c_0p$, total first-cut mass
is bounded by the probability of cutting to a state outside $D$ divided
by $c_0$. Hence a first qualifying history is reached with probability
tending to one. The public history and fixed prescribed strategies
determine its product and the assigned player. No private mixing draw
is observed. The first qualifying histories give disjoint cylinders,
and one fixed player receives a positive mass along a subsequence.
Her deviation follows prescription to that first history and intervenes
only if assigned there. Thus all prefix probabilities and the law on
the other cylinders stay unchanged. On her cylinders, future rewards
are nonnegative so the immediate lower bound suffices. Under prescribed
play the terminal expectation on those cylinders is at most $Y_i$
times their mass plus a bounded constant times the **unconditional**
probability of leaving $D$ at the cut, by sampling the original successor
at that point. Never cutting contributes zero. This yields the fixed positive
regret contradiction. I found no dependence on a public random source,
an optimizer at an infinite history, or a simultaneous punishment plan.
