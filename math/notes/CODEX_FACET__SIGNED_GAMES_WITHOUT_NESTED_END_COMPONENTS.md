# Signed stochastic games without nested end components

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
The [signed absorbing game proof](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
(**A**) selects actions to protect a player who can influence
an opponent's conditional exit payment. With several states the
choice can change visit frequencies. We select stationary policies
using their occupation measures, then compare the perturbed roots
with those policies through a whole excursion.

## Statement and reduction

Consider any finite stochastic game with finite nonempty action
menus, independent behavioral choices given public history and
public observation of the states and realized simultaneous actions.
There is no further signal. Stage rewards $g$ can be arbitrary
bounded real vectors. A terminal is a state paying a fixed vector
forever. Designate any set of such terminals, calling other states
live.

An end component is a nonempty set $C$ of live states admitting
some pure profiles at every state that keep the successor in $C$
surely and whose combined transition graph on $C$ is strongly
connected. At $s\in C$ call any pure profile keeping the successor
in $C$ surely a staying profile. Assume

1. no end component properly contains another, and
2. for each end component and at each of its states, in the graph
   of staying profiles with unilateral adjacency, each connected
   component is a product of action subsets.

**Theorem.** There is a vector $v(s)$ for each state such that
for every $\epsilon>0$ there are one profile $\sigma$ and a
threshold $N$ satisfying
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for all states, players, unilateral behavioral replacements and
$T\ge N$, where $g_T$ is the expected average reward in the
first $T$ stages.

For the reduction to one region use “Reducing to one region”
in [the excursion proof](CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
(**D**). The regions are the disjoint end components and leftover
singletons, and visits to different regions can alternate only a
uniformly bounded expected number of times under arbitrary play.
Indeed a joint controller maximizing the discounted count has an
optimal deterministic stationary policy. Each such policy makes
only finitely many switches in expectation since every recurrent
class is confined to one region. Take the maximum over the finite
list and let the discount tend to zero. Truncating at $n$ switches
therefore changes expected averages by at most $2M$ times a
uniformly vanishing tail, where $M\ge1$ bounds absolute rewards.
Solve the truncations by induction on the switches remaining,
assigning perpetual zero at the last switch. On leaving a region
use the downstream equilibrium vector as a fixed terminal payment
from the next stage. Upon restoration, conditional on the exit
history, with $k$ stages left downstream errors for prescribed
totals and deviation upper bounds are at most
$2\lambda k+2MN_0$ for accuracy $\lambda$ and threshold $N_0$.
This permits arbitrarily small errors uniformly in long horizons
and all replacements. Compact selection of a limiting vector
before choosing the accuracy gives the result. The reduction
does not change which profiles stay in a region. Leftover
singletons have uniformly geometric departure tails and use D's
stationary stopping equilibrium. We assume there is a player.

Henceforth fix one end component $C$, a reference state $o$ in
it, and terminal vectors $r(t)$ on departure of either sign.
Write $d(s,a)$ for the probability of departure. All transitions
within $C$ and rewards through the departing stage are retained.
Every stationary choice of staying profiles induces an irreducible
chain, since a proper recurrent class would be a smaller end
component. From any state the first hit of any prescribed state
or departure has uniform geometric tails under arbitrary play,
including for first positive return. Indeed delete successively
states different from the destination where no pure action profile
keeps play surely among the remaining states. A nonempty remainder
would contain an end component. In a bounded number of steps
there is a fixed positive chance of reaching the destination
or leaving by decreasing deletion rank.

For player $i$ write $P_i(s)$ for the limit of the normalized
discounted minmax with independent opponents, as in
[the live payoff proof](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
(**L**). Put $P_i=P_i(o)$. We use L for existence of the limits
and uniform punishments at all the state levels. Also, against
any fixed stationary opponents an optimal discounted reply can
be taken pure stationary and its payoff is at least the discounted
minmax. This follows from the discounted Bellman contraction,
using the fixed opponents instead of minimizing.

## Occupation measures for the selection

At each state choose one of the rectangles in the hypothesis.
Use $Q$ for the product over states of their mixed product faces,
and $A_i(s)$ for the chosen menus. All stationary staying products
belong to one of these disjoint compact faces by connectedness
of the pure support rectangle at each state. Against any pure
opponents from the chosen menus at $s$, any outside action
$a_j\notin A_j(s)$ leads to departure with probability bounded
below by a fixed positive constant by adjacency and finiteness.
Call this a solo exit. For $q\in Q$ denote its conditional payment
given departure by $G(s,a_j,q_{-j}(s))$. Write
$$
 S_j(q_{-j})=\max_{s,\,a_j\notin A_j(s)}G_j(s,a_j,q_{-j}(s))
$$
with sentinel $-M-2$ as in A. These are continuous functions.

Fix $i$ and stationary inside opponents $u\in Q_{-i}$ with
$S_i(u)<P_i$. We claim there exists a stationary policy $p_i$
on the inside menus with both properties below.

* The stationary mean of $g_i$ under $(p_i,u)$ is at least $P_i$.
* For every state $s$ and every outside action of another player
  $j$, its conditional exit payment to $i$ against $(p_i,u)$
  is at least $P_i$.

Use variables $m(s,a_i)$ with nonnegative entries, total one
and state sums equal to corresponding inflows under the transition
kernel with opponents $u$. These are the occupation measures of
inside stationary policies. Indeed normalizing each positive
state row recovers the policy and the balance equations make
the row sums stationary. No row can be zero by irreducibility,
even if an arbitrary policy is specified at zero rows first.
The state masses are uniformly bounded below over all inside
profiles by compactness. In these variables the first requirement
has linear excess
$$
    \sum_{s,a_i} m(s,a_i)\mathbb E_{a_i,u(s)}[g_i(s,a)-P_i].
$$
The second has one linear excess per $(s,j,a_j)$,
$$
 \sum_{a_i}m(s,a_i)\,
 \mathbb E_{a_i,a_j,u_{-j}(s)}
       [\mathbf1_{t\notin C}(r_i(t)-P_i)].                   \tag{1}
$$
Here $u_{-j}$ omits $j$ from the opponents and $t$ is the
successor. The positive state mass and positive conditional
hazard justify this multiplication.

If the requirements are incompatible, strict separation from
the nonnegative orthant gives nonnegative weights with strictly
negative weighted sum for every such measure. As in A perturb
the first weight to be positive if needed and normalize it to
one. Denote the other weights by $c_{s,j,a_j}$. For small
$\lambda>0$, let opponent $j$ at $s$ independently use each
outside action with probability $\lambda c_{s,j,a_j}$ and use
$u_j(s)$ with the remaining probability. Choose a pure stationary
best reply for discount $\lambda$ (weight of the present stage)
and pass to a sequence with fixed reply.

If the reply uses an outside action anywhere, the limiting chain
leaves $C$ almost surely with geometric tails. Otherwise it would
have a closed recurrent class inside, necessarily avoiding the
outside action's state by the positive hazard, contrary to the
first hypothesis. The tail bound persists along the sequence by
continuity on a fixed sufficiently long block from all states.
The discounted payoff from $o$ tends to an average of the limiting
conditional solo exit payments of $i$, at most $S_i(u)<P_i$.
This contradicts the best reply lower bound.

Otherwise let $m_\lambda(s,a_i)$ be the expected occupation before
departure from $o$ under this reply and the perturbed opponents,
weighting stage $n$ by $\lambda(1-\lambda)^{n-1}$ and including
the departing stage. The total has a positive lower bound since
conditional departure probabilities are $O(\lambda)$ uniformly.
Every subsequential limit is a positive multiple of a balanced
occupation measure against $u$, by the discounted flow equations
with initial term $\lambda\mathbf1_o$. The discounted payoff
minus $P_i$ equals the sum against $m_\lambda$ of the conditional
expectations of
$$
       g_i(s,a)-P_i+
       \frac{1-\lambda}{\lambda}\mathbf1_{t\notin C}
                                  (r_i(t)-P_i).
$$
This accounts for all subsequent terminal payments. In the limit
one gets the live excess and the weighted terms (1), as multiple
outside changes have probability $O(\lambda^2)$. The strict
negative sign again contradicts the lower bound. This proves
the claim.

### Simultaneous selection and fixed choices

For each $i$ require the two properties just proved when
$S_i(u)<P_i$. Otherwise impose only the occupation constraints.
The correspondence in occupation variables has nonempty compact
convex values and closed graph, since the trigger is strict.
There is a simultaneous selection. Apply Kakutani on a product
of compact convex spaces of probability arrays with every state
mass at least the common positive lower bound above. For each
input normalize opponents' rows and use the indicated occupation
correspondence against them. Normalize a fixed point to get the
selected product. Call any product satisfying the two requirements
whenever triggered protected.

For a face where at each state at most one player has a choice
in the chosen menus, we need a **fixed** protected product $p$
with an extra property. For every $i$ for whom $S_i(u)<P_i$
is possible somewhere on the face, require the local exit
inequalities (1) at every state where $i$ has a choice, even
when the current opponents do not trigger the requirements.
This is possible. At these states all inside opponents are fixed,
so (1) after row normalization is independent of opponents'
policies elsewhere. For a triggering input the extra constraints
already hold. For a nontriggering input use the policy found at
any triggering input at the states in question, then take its
occupation measure against the current opponents. These extra
constraints are closed and linear in the occupation variables,
so Kakutani still applies. Fix such a $p$ on each of these faces.
We will call them fixed faces.

Consequently for **every** $q$ in a fixed face with
$S_i(q_{-i})<P_i$, the fixed $p_i$ against $q_{-i}$ protects
$i$ against all other players' solo exits. At the states where
$i$ has no choice this follows by the original selection claim
for $q_{-i}$ since it cannot change the action there. This
consequence does not assert a live mean guarantee at arbitrary
opponents.

## Returning to the reference state

For a product $q\in Q$ with $S_i(q_{-i})\le x_i$ and
$x_i\ge P_i-\xi$, one has
$$
                    P_i(s)\le\max(x_i,P_i)\le x_i+\xi
                              \qquad(s\in C).                 \tag{2}
$$
Indeed use the stationary inside opponents until hitting $o$
or departing and then use discounted minmax opponents after a
hit. Any departure before the hit is a solo exit with conditional
payment at most $x_i$, even for a history-dependent reply.
The uniform time bound makes the discounted prefix negligible,
proving (2) in the limit. At any state every unilateral move
against $q$ thus has expected successor level at most $x_i+\xi$
with actual rewards at terminals, by the same conditional bound.

If a protected product has $S_i<P_i$ for all $i$, then
$P_i(s)\le P_i$ for all $s$ by (2) with $x_i=P_i$. Its
stationary mean dominates $P$ and gives a uniform equilibrium
payoff. Indeed use the average tests in L for this single
irreducible chain. Under prescription the empirical average
converges almost surely by the finite-chain ergodic theorem.
Starting tests sufficiently late gives a small total probability
of ever triggering at any fixed tolerance. A first unsupported
action triggers immediate punishment, taking precedence over
the test. The expected successor level of its owner is at most
$P_i$ before conditioning on the outcome. On a failed test use
the assignment from L on the disjoint stopping histories and
punish from the new state. Under any replacement, the preceding
tested prefix is bounded by the target plus tolerance per stage
and a bounded initial error. The remaining average is bounded
in expectation using the successor level, uniform punishment and
L's unconditional wrong-assignment error. These errors tend to
zero with the tolerance and alarm probability and then the
horizon. Henceforth suppose no solution from $o$ exists. Every
protected product has some $S_i\ge P_i$.

Use the finite public experiments and smooth potential of
[the nested component proof](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
(**R**), now with $P(s)$ from L at live failure and actual
terminal vectors on departure. As in A, arbitrarily small costs
at $o$ would give a solution there, since L provides all needed
punishments and a deterministic duration bound makes the finite
prefix negligible. Use $H=H_o$ on
$K=\prod_i[P_i-\xi,M+1]$, with $0<\xi<1$ smaller than every
positive gap $P_i-S_i$ for the finitely many fixed products.
Take the common random translation supported compactly in
$(2\xi,3\xi)^I$ and the small positive tilt as in A. Ensure
distinct relative local minima of $H$ have different heights
and $H$ is at least $c>0$ above all terminal heights throughout
$K$. No separation assumption on the other live minima is used.

An excursion from $o$ stops on departure or first positive
return to $o$, paying the terminal reward or $x$ respectively.
Ignore the stage rewards during the excursion. Use D's stationary
roots formed from the vector $L(q,x)$ of one-action payoffs at
every state followed by $q$ until stopping. These depend
continuously on $q,x$ by uniform tails. The unperturbed projection
residual has total degree one and its roots are optimal against
all unilateral behavioral replacements until stopping by
iteration of the one-stage inequalities. Let $W(q,x)$ be the
expected payment from $o$ and $d(q)$ the probability of departure
in the excursion. Zero departure is equivalent to a staying
product at every state. Indeed all states reached before return
would otherwise give a proper closed set for some staying
choice, as in D.

For unperturbed roots,
$$
                 W(q,x)\in K,\qquad
                 H(W(q,x))\le H(x)-c d(q).                  \tag{3}
$$
The lower bound uses the same discounted comparison as (2) with
these opponents followed on return by discounted punishments.
With $P_i$ on return the best expected payment is at least
$P_i$. Replacing that payment by $x_i$ reduces the supremum
by at most $\xi$. For the second inequality use R's averaging
argument for a uniformly transient stopping game. Append the
chosen experiment of cap $x+h$ on return. Truncating the
excursion and failing with the current level raises any reply
cap by at most a uniform vanishing error by the geometric tail.
Add this error to the cap and pass to the limit after smoothing.
The shift at terminal branches is counted as shortfall, exactly
as in R.

A staying product $q$ is a root precisely when $x\ge S(q)$.
At every such point a tied solo exit with conditional vector
$G$ gives
$$
                         DH(x)[G-x]\le-c.                    \tag{4}
$$
Use R's monitored exit inequality at the state of the exit.
The whole region permits travel at $x$ by irreducibility,
(2) and the ensuing unilateral bound. One can start the trials
from $o$ by traveling to the exit state and finish at $o$
by traveling back before appending the experiment at $x+h$.
Each trip has arbitrarily small prescribed timeout probability
and uses the slack above (2) on a timeout or unsupported move.
This gives (4) directly for $H_o$. Equivalently, on a full
neighborhood of $x$ the translated caps are still above all
state levels and the travel inequalities still have slack,
so the smoothed functions agree there. The derivative estimate
holds even before checking feasibility of the direction in $K$,
as explained after (5) of A.

Whenever the root $q$ is protected, the tied exit direction is
feasible. Its owner's coordinate is fixed. A coordinate with
$S_i\ge P_i$ has room $\xi$, while for every other nonowner
the second selection property gives $G_i\ge P_i$. The same
uniform short-segment property near small positive margins for
the fixed products follows as in A by the choice of $\xi$.

If some state of the face has at least two players with choices,
$H$ is locally convex on a relative neighborhood of the common
region $x\ge S(q)$ in $K$. Indeed at that state perturb the
two players slightly within the menus so they can draw nonconstant
actions. Use the centered product $Z$ of the indicators in A,
of zero conditional mean given each single supported action.
Travel there using $q$, make the draw and travel back to $o$.
After the draw use the branch cap $x+h+tZv$ in direction $v$.
Supported actions conserve the conditional mean cap at the draw.
Unsupported moves at the draw use (2) with the small change of
opponents, and travel uses (2) with the small variation of branch
prices. All have slack for the same neighborhood and sufficiently
small perturbations. Letting prescribed timeout probabilities
go to zero gives $H(x)\le\mathbb E H(x+tZv)$ locally, hence
the asserted convexity. This requires no public randomness at
the reference state itself. As in A, at an input admitting a
protected staying root on this face there is a feasible direction
of strict descent. Otherwise the input would be a local minimum,
strictly above all thresholds by (4). Convexity and the generic
tilt make it the unique minimum on the common region. The lowest
contact with a threshold admits strict descent by (4) keeping the
active coordinate fixed. The segment back to the minimum remains
in the convexity neighborhood and contradicts minimality at
contact. Contact exists since some $S_i\ge P_i$.

## The small exit comparison through an excursion

Use A's residual (6) over all state-player pairs, with the present
$L(q,x)$. For a fixed face take the fixed protected product as the
center $p^n(q)$ on its neighborhood. On other faces approximate
the occupation correspondences by continuous centers. More
precisely, first normalize opponents' mixed actions to the chosen
menus. On each face take a finite partition of unity for balls
of radius $1/n$, choose occupation arrays for each player at
the centers against those opponents, **average the arrays and
then normalize their rows**. The common lower bound on row mass
ensures continuity. Along any sequence tending to a face point,
all limiting arrays satisfy the correspondence there, by closed
graph, compactness and convexity of each value. Use disjoint
neighborhoods and continuous cutoffs as in A. Thus whenever
$q^n\to q\in Q$ the centers near that face have limits along
subsequences. For each $i$ with $S_i(q_{-i})<P_i$ any limit
$p_i$ against $q_{-i}$ satisfies the local exit inequalities.
On fixed faces this is precisely the extra property proved above.

Projection gives the regularized maximization (7) of A at every
state, holding the center and continuation fixed. When $q$
is staying at a perturbed root, all inside action payoffs are
$x_i$. Therefore $q=p^n(q)$, the root is an unperturbed one,
and any limit of such roots is protected. On fixed faces with
strict thresholds the fixed root has local degree one exactly
as in A. Indeed the projected term maps a neighborhood into the
face, and on the face near the root the projection averages
the input rule with the center in proportions $1-1/n$ and $1/n$.
The face in question is the product over **all** states.

Take a convergent sequence of perturbed roots $q^n\to q$ at
$x^n\to x$ with $0<d_n=d(q^n)\to0$. Then $q$ is an ordinary
staying root. Let $e_n$ be the largest individual probability
of an outside action over states and players. Along this sequence
$$
                         e_n=O(d_n).                         \tag{5}
$$
In fact the expected number of visits before stopping, including
the stopping stage, to each state converges by uniform tails to
a strictly positive number. For the limit chain a simple path
from $o$ to that state has positive probability before first
return. At a state attaining $e_n$, the exactly-one-outside
probability is at least $e_n(1-o(1))$ and its conditional
hazard has a positive lower bound. Sum these conditional hazards
over visits. Multiple outside actions contribute $O(e_n^2)$
to the departure probability by the uniform expected duration.
Thus a subsequential limit $G$ of conditional departure vectors
is a convex combination of solo exits at $q$. Each contributing
outside action must tie at the limit. Indeed it is in support
along the approximating subsequence, and the one-step payoff
vectors converge. At the staying rule the continuation from
every nonterminal successor is $x$, so the tie is exactly for
the conditional exit coordinate. By (4),
$$
                         DH(x)[G-x]\le-c.
$$

At $x_i=P_i-\xi$ we have $S_i(q_{-i})<P_i$. Pass to a
subsequence with converging centers. At each state the perturbed
root gives at least the unregularized expected one-action
payoff of the comparison center $p_i^n(q^n)$ followed by $q^n$.
Iterating these inequalities to the stopping time bounds
$W_i(q^n,x^n)$ **below** by the payment when $i$ uses the
comparison policy throughout the excursion. This iteration
uses the bounded evaluations and the uniform tail under the
comparison policy. No regularization error is accumulated.

Under the comparison policy at any state the expected immediate
departure excess over $x_i^n$, counting zero on survival, is
at least $-o(d_n)$. With no outside opponent the profile stays.
With one outside opponent the limiting conditional expected
excess before conditioning on departure is nonnegative by the
selected inequality (1) and $x_i<P_i$. These events total
$O(d_n)$ per stage by (5). Multiple outside opponents contribute
$O(d_n^2)$, and the finite list gives uniform errors. Summing
over the uniformly bounded expected number of visits under
the comparison policy gives
$$
                         W_i(q^n,x^n)-x_i^n\ge-o(d_n).
$$
Since $W(q^n,x^n)$ uses $x^n$ on return, $G_i\ge x_i$ follows.
This proves feasibility at every lower face. Upper faces are
automatic.

## Applying the degree argument

We now have all hypotheses used in “Transport and persistence”
of A. For clarity take $Z$ to consist of the limits of inputs
with vanishing positive excursion departure at perturbed roots
of orders tending to infinity, inputs supporting protected roots
on faces with simultaneous choices at some state, and inputs
supporting fixed roots at contact. This is compact by diagonal
selection and the closed occupation graphs with positive state
masses. All its points admit strict feasible descent by the
preceding arguments. Away from any neighborhood of $Z$ the only
staying perturbed roots at large orders are the strict fixed
products. All other roots there have a uniform positive lower
bound on departure probability by compactness.

Use the components of $\{H<l\}$ in $K$ and the degrees of ordinary
excursion roots with output in each component. Formula (3) gives
invariance along input paths in a component. The ordinary degree
at fixed endpoints is computed equally by sufficiently high
orders of the perturbed residual with outputs clipped to $K$,
since the limiting roots along the homotopies are ordinary
roots and have outputs strictly below $l$. At a component
minimum there is no same-component output from a positive
departure root, and $Z$ is avoided. Thus the diagonal degree
counts exactly the strict fixed products. The uniform contact
passage for these finitely many products uses (4) and the
short-segment property above. The small deformation in A uses
strict feasible descent on $Z$. On its arcs away from $Z$ the
positive departure roots have clipped outputs in the lower
sublevel by (3) and the uniform positive departure bound in the
limit. Thus equation (10) of A applies, subtracting the number
of strict fixed products on each arc. Its infimum-of-bad-levels
argument proves every face strict at a component minimum stays
strict throughout that component. At a level above all heights
the total degree is one. A fixed product must therefore be
strict throughout $K$. This contradicts $S_i\ge P_i$ for some
$i$. This proves the claim from $o$, hence the theorem by the
region reduction.

## Checks and scope

* In two states let the only way to stay in the region be to move
  to the other state, with possibly many different action profiles
  causing that move. If at each state the staying components are
  rectangular, the result allows arbitrary signed live and exit
  rewards. More generally a transition from the first state can
  return there with probability strictly less than one and otherwise
  move to the second. Its holding time can depend on the first
  player's choice. A policy's live mean weights the first state's
  payoff by its stationary mass, which need not be one half.
* A deterministic choice to wait forever at one of two communicating
  states can destroy (5). For instance let the first state permit
  waiting or going to the second, and let the second allow a return
  or a terminal exit. If the rule goes to the second with probability
  $t$ and exits there with probability $t$, departure before first
  positive return to the first state has probability $t^2$. This
  example concerns the comparison of probabilities for stationary
  rules alone. It makes no claim about equilibrium.
* At a single live state the occupation measures reduce to mixed
  actions, the fixed-face condition reduces to that of A, and the
  visit count through the stopping stage is one.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proof uses actual state menus throughout. It makes no Lean
claim.

**Next question.** Can the occupation comparison handle policies
that deliberately avoid a state? One would need to control both
the probability of visiting an exit state and the exit probability
there. The same product of two small probabilities occurs for
joint exits in a single nonrectangular component.
