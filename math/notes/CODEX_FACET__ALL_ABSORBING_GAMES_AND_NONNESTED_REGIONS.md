# All finite absorbing games and stochastic games without nested end components

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We remove the maximal-rectangle test of
[the simultaneous-exit proof](CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md)
(**J**). A single player who can choose between two continuing
actions gives convexity with *that player's* coordinate fixed.
If this player is on a lower face at a critical point, the
restricted convexity suffices to make the point a local minimum.
The other possibility forces a rectangular component of
continuing actions. We apply this observation along an entire
region of continuation prices, including prices where the
protocol selecting the original product would change.

## Statement

Consider a finite stochastic game with finitely many players,
states and nonempty action menus. At each stage players choose
actions simultaneously, randomizing independently conditional
on public history. States and realized actions are public.
There is no further signal, and private mixes are unobserved.
Stage rewards can be arbitrary real vectors. Designate any
collection of states with fixed perpetual rewards as terminals
and call the remaining states live.

A live end component is a nonempty set of live states admitting
at every state some pure profiles keeping the successor in the
set surely, such that the union of their transition graphs is
strongly connected. We compare end components by state sets.

**Theorem.** Suppose no live end component properly contains
another. There exist vectors $v(s)$ such that for every
$\epsilon>0$ there are a behavioral profile $\sigma$ and a
threshold $N$ with
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for all initial states $s$, players $i$, unilateral behavioral
replacements $\tau_i$ and $T\ge N$. Here $g_T$ denotes the
expected average reward in the first $T$ stages.

In particular this includes **every finite absorbing game**
with one live state, arbitrary signed and action-dependent
stage rewards, arbitrary termination probabilities and arbitrary
signed terminal payments.

## What is needed from the excursion proof

The reduction, comparison lemma, projected residuals, approximation
by continuous centers and degree argument are those of J. We
specify the interfaces to make clear where its extra assumption
was used. We also use
[the multistate comparison](CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md)
(**M**) and
[the signed one-state degree proof](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
(**A**) as in J.

By M reduce to one end component $C$ with payments on departure,
each such payment a perpetual vector at the successor. The
reduction bounds the expected number of switches between distinct
regions uniformly over joint policies and truncates at a large
number of switches, with downstream vectors substituted on
each switch. It passes to a fixed limiting target before choosing
the accuracy. Leftover singletons have uniformly transient play
up to departure. We can assume there is at least one player.

Fix a reference state $o\in C$. An excursion stops on departure
or first positive return to $o$. Against arbitrary play, the
time to any chosen state or departure has a uniform geometric
tail. Also every stationary staying rule visits every state
in its irreducible chain. Both facts use absence of proper
end components in $C$.

At each state call a pure profile staying if it keeps the
successor in $C$ surely. Join the staying pure profiles by
unilateral adjacency. A component at that state is rectangular
if its pure profiles form a product. A stationary staying
product rule $q$ specifies independent mixed actions at every
state with zero chance of departure. Its pure support at
each state belongs to a single component since a product
support is connected. Call the resulting tuple of components
nonrectangular if at least one of them is nonrectangular.

Let $P_i$ be the limiting discounted minmax from $o$ with
independent opponents, and use the corresponding levels from
each state for punishments. Bound absolute payments by $M_0\ge1$.
Under failure at $o$ we have J's smooth function $H$ on a
neighborhood of
$$
                  K=\prod_i[P_i-\xi,M_0+1],\qquad 0<\xi<1.
$$
This is the smoothed cost of finite experiments with a small
positive linear tilt. A small cost would give the required
uniform payoff by identifying a deviator on rare failure
histories and using uniform punishments. This cost controls
all replies even at stopping histories favored by a replacement.

For a staying rule $q$ let $S_i(q)$ be the largest conditional
payment to $i$ on departure by a unilateral action of $i$
with positive departure probability at any state against $q$,
or $-M_0-2$ if none exists. In the excursion game paying $x$
on return and the terminal vector on departure, a staying
rule is an ordinary stationary root precisely if $x\ge S(q)$.
When this holds, M's inequality (2) and the bound following
it imply that, at every state, every unilateral action has
expected successor punishment level at most $x_i+\xi$ for its
owner. The terminal reward is used as the terminal level.
Travel under $q$ is therefore possible with strict slack below
the smoothed caps, which use a common translation with coordinates
in $(2\xi,3\xi)$.

Recall J's inequalities (5) and (6). Ordinary roots send
inputs into $K$ and drop the height by at least a positive
constant $\gamma$ times their excursion departure probability.
At a staying root at $x$, a minimal change giving positive
departure probability at a state with conditional exit
vector $G$ satisfies
$$
                         DH(x)[G-x]\le-\gamma               \tag{1}
$$
if it changes at least two players, or if it changes one
player $i$ with $G_i=x_i$. Minimal means every proper
subchange has zero departure probability against the remaining
prescription. The derivative bound uses monitored trials with
returns and holds before checking the direction is feasible
in $K$.

A point of $K$ is called critical if no direction along a short
segment in $K$ has strictly negative derivative. We must prove
the following fact in place of J's use of the maximal-rectangle
test.

> **Required exclusion.** Fix $0<\rho<\xi/2$ as in J. No
> critical point is a limit of inputs admitting protected
> staying roots on nonrectangular tuples.

Here protection means that, for each $i$ with
$S_i(q)<P_i-\rho$, the stationary mean for $i$ is at least
$P_i$ and every solo exit by a different player pays $i$ at
least $P_i$ conditionally. Under failure, every protected
product must have some $S_i(q)\ge P_i-\rho$, since otherwise
the average tests of M implement its live mean. J uses the
extra test only to supply convexity for this exclusion,
both at the protected roots and on passing to their closure.
Its comparison lemma and the treatment of **positive** but
vanishing departure probabilities hold for arbitrary staying
sets. We return to the application below.

## Critical points with an ordinary nonrectangular root

Use the following harmless genericity condition in addition
to J's choice of the tilt. At any critical point $x$, each
coordinate at a lower endpoint has strictly positive partial
derivative, and each at an upper endpoint has strictly negative
partial derivative. Indeed for the untilted smooth function
and a face with $k$ free coordinates, vanishing derivatives
in the free coordinates and in one further coordinate prescribe
$k+1$ entries of the tilt. The corresponding gradient image
of that closed face has measure zero in $\mathbb R^{k+1}$
by Lipschitz continuity on this compact box, for example by
a cube covering. Exclude these null sets for the finitely many
faces and choices of the further coordinate. First-order
optimality gives the weak signs and the exclusions give
strictness. We keep J's generic property that distinct relative
local minima in $K$ have distinct heights, so in particular
each relative local minimum is strict.

Call a player mobile at $q$ if at some state the player has
at least two pure actions that each stay surely against the
other marginals of $q$ there. They need not both be in support.

**Slice convexity.** If $q$ is a staying root at $x$ and $i$
is mobile, $H$ is locally convex near $x$ on the slice with
coordinate $i$ fixed at $x_i$.

Indeed travel under $q$ from $o$ to the indicated state.
Modify only $i$'s distribution there by a small amount to
give positive mass to two staying actions. The product stays.
Let $Z$ be a centered nonconstant indicator of $i$'s realized
action. Travel back to $o$ under $q$. For a nearby price $w$,
direction $v$ with $v_i=0$ and small real $t$, append experiments
with caps
$$
                            w+h+tZv
$$
on successful return, with $h$ the common translation. For
$i$ both branches give the same own cap regardless of how that
player chooses the draw. For any other player the conditional
law of $Z$ given a supported action of that player at the draw
is unchanged, by simultaneous independence. All supported
actions keep the successor in $C$.

Use the unsupported-action and timeout rules of M's travel
proof. The unilateral successor bounds retain slack under the
small change at the draw, variation of $w$, and variation of
branch caps on the return trip. Thus the cap before the draw
and on the initial trip is $w+h$ for every replacement. In
particular an adaptive change in the probability of a timeout
cannot improve on the branch cap. As prescribed timeout
probabilities go to zero the cost comparison gives
$$
                         H(w)\le\mathbb E H(w+tZv).
$$
This follows by taking near-infima on the branches for fixed
$h$ and then integrating, as in M. The common tilt is linear
and $\mathbb E Z=0$. Taylor expansion gives a nonnegative
second derivative in each direction of the slice, throughout
a relative neighborhood of $x$. The comparisons also apply
just beyond the box where the translated caps retain slack.

Consequently, at a critical point with a mobile player at
a lower endpoint, $H$ has a relative local minimum. On the
slice this follows by convexity and the criticality inequalities.
The strictly positive partial derivative persists nearby.
Moving from the slice into the box in that coordinate can
only increase the height locally.

**Immobile players.** Suppose at a staying root $q$ at $x$
that $x_i=P_i-\xi$ and $i$ is not mobile. Every minimal exit
by other players, with any number of them changing actions,
has $G_i\ge P_i$.

Otherwise the following fixed opponents hold $i$ strictly
below $P_i$. At the indicated state $s$ give each of the
changing players independent small positive probability of
making the specified change and otherwise follow $q$. Elsewhere
use $q$ unchanged. Player $i$ has exactly one staying action
at each state against the original opponents. At $s$ this
action now has positive departure probability with conditional
mean $G_i<P_i$ by minimality. Every action that could already
depart had conditional mean at most $x_i<P_i$ and retains a
strict gap below $P_i$ by continuity for small enough changes.
All possible departures under unilateral play thus give a
uniformly strict conditional upper bound below $P_i$, conditioning
on the history, the player's action and departure. At $s$
every action now has a uniformly positive hazard. The uniform
time bound to $s$ or departure, iterated after each visit,
gives a uniform finite expected time to departure under every
reply. The normalized discounted prefix and the error in
replacing the terminal discount multiplier by one therefore
vanish uniformly as the discount tends to zero. This contradicts
the discounted minmax limit. Finally, an immobile player cannot
itself be a member of a minimal joint change, because its
specified action would have to stay alone and be outside the
original support.

**Lemma.** Every critical point with an ordinary staying root
on a nonrectangular tuple is a strict relative local minimum.

Suppose it is not a local minimum. Then for **every** staying
root at that price, no lower-endpoint player is mobile, by
slice convexity and the strict tilt signs. Thus at every
such root all directions in (1) are feasible. At a lower
endpoint use the immobile-player result, or zero displacement
for the sole owner of a tied exit. Upper endpoints allow
motion toward any conditional payment. Criticality therefore
excludes all minimal joint exits and all tied solo exits.

For completeness, within the tuple of any one such root the
set of roots is closed by continuity of the ordinary
best-response inequalities. It is open relative to the
staying products as well. Positive solo hazards persist with
strict gaps. If at a nearby staying product a new solo hazard
appears, take supporting actions witnessing it and extract
a minimal departure-causing subset of the changes from the
old product. The old supports persist nearby, so all changes
except the solo mover together, and every subset of them,
would stay against the old product. Thus the minimal subset
includes the mover, who could not depart alone before.
This would be a joint exit. The set of products in the tuple
is connected. Each product joins a pure vertex through its
support rectangle, each unilateral edge joins adjacent vertices,
and the statewise sets are combined by a finite Cartesian
product. Thus the whole tuple consists of roots.

At every vertex of each state component, any combination of
individually staying changes must now stay, or a minimal failing
combination gives a joint exit. Adjacent vertices consequently
have identical menus of individually staying actions, by
combining each change with the adjacency in both directions.
These menus are constant over each component and their product
is the entire component. This contradicts nonrectangularity.
The local minimum is strict by the generic choice above.

## Why a protected root cannot be at such a minimum

We will use an elementary fact about a smooth function on a
compact box. Let $R$ be a smaller closed box cut out by finitely
many additional constraints $w_i\ge a_i$ on a nonempty set of
indices $J$, with $a_i$ in the corresponding original coordinate
intervals. Put $f(w)=\min_{i\in J}(w_i-a_i)$, and call $f=0$
in $R$ contact. Suppose every critical point of $H$ **in the
original box** lying in $R$ is a strict relative local minimum
and distinct such minima have distinct heights. Suppose at
each contact point $w$ we have a strict feasible descent along
a segment in the original box keeping at least one active
coordinate fixed. Then there is no critical point in $R$.

To prove this, a critical point $x$ there must be a strict
local minimum with $f(x)>0$. Consider paths in $R$ from $x$
to contact, a nonempty collection by convexity and the endpoint
condition on $a_i$. Let $l$ be the infimum of their maximum
heights. It exceeds $H(x)$ by the positive gap on a small
relative sphere around the strict minimum missing contact.

There are paths in the original box from $x$ to a point of
contact, remaining in $R$ up to contact, with maximum heights
arbitrarily close to $l$ and with **endpoint height bounded
strictly below $l$ by a common gap**. Here are details that
also cover corners. Fix a contact point $w$ and use its descent
to reach $w'$ of strictly lower height, stopping at a small
positive time on the segment of strictly negative derivative.
We have $f(w')\le0$ since an active coordinate was fixed.
For starting points $u$ sufficiently close to $w$ the segment
from $u$ to $w'$ has strictly negative derivative throughout,
by continuity. A first contact on this new segment might be
very early if another threshold is crossed. To ensure a drop,
first choose a finite collection of such neighborhoods covering
contact. Shrink them, retaining a cover, so the entire segment
to the corresponding endpoint has derivative at most $-c$ with
a common $c>0$, parametrized on $[0,1]$. For a sufficiently
small fixed $\eta>0$ all points of $R$ with $f=\eta$ belong to
the cover, and $f(x)>\eta$. Truncate a near-optimal path at its
first point with $f=\eta$, and use the indicated segment to
first contact. That last part takes parameter time at least
$\eta/D$ where $D\ge1$ bounds the diameter of the original
box in sup norm. This supplies the common drop.

On the compact level $H=l$ in $R$ there is at most one
critical point. If there is one, it is a strict local minimum.
Choose a small relative closed ball about it missing $x$ and
contact, with height strictly above $l$ on its relative
sphere. All sufficiently near-optimal paths avoid that ball,
by the fixed positive gap on the sphere. Thus after discarding
an open ball of half the radius if needed, the part of the
level still to consider is compact and has strict feasible
descent everywhere.

For clarity, deform the paths **in the original box**. At each
point of this last compact set choose a feasible endpoint with
negative directional derivative toward it. The same endpoint
works with a strict bound on a neighborhood, chosen away from
the two endpoint heights, which are bounded below $l$ by a
common gap. Average a finite cover's directions with a continuous
partition of unity using the zero direction off the compact
set, as in A. A sufficiently short common step in the averaged
direction is feasible by convexity. It is nonincreasing in
height everywhere and gives a uniform strict drop on a
neighborhood of the compact set. Indeed the derivative is
bounded above by a negative constant times the weight of the
nonzero directions, and the norm is bounded by the diameter
times that weight. Uniform continuity of the derivative gives
the step. The deformation fixes the endpoints. By compactness
all points of the paths sufficiently close in height to $l$
are in that neighborhood, since the paths avoid the excluded
ball. If the compact set is empty there are already no such
path points. Hence a path initially close enough to optimal
is deformed to have maximum strictly below $l$. It still
reaches contact and can be stopped at **first** contact, so
its initial part lies in $R$. This contradicts the definition
of $l$ and proves the fact.

### Applying the fact, including at disappearing hazards

Take a convergent sequence of inputs $x^n\to x$ with protected
staying roots $q^n$ on nonrectangular tuples. Pass to a fixed
tuple and limits $q^n\to q$ and $S_i(q^n)\to S_i^*$.
Keep the list $J$ of indices with $S_i(q^n)\ge P_i-\xi$
constant along the subsequence. At least one is present by
the live alternative above. Use
$$
                   R=\{w\in K:w_i\ge S_i^*\ (i\in J)\}.
$$
We have $x\in R$. At **every** $w\in R$, $q$ is an ordinary
staying root on this same nonrectangular tuple, since every
positive-hazard unilateral move at the limit has its conditional
payment converging along the sequence. Equivalently one can
take ordinary Nash inequalities along $w^n\to w$ with
$w^n\ge S(q^n)$ in $K$. The set of products in the tuple is
closed. Thus the lemma gives the required property of critical
points throughout $R$, without assuming $q$ is protected.

At contact take any index $i\in J$ with $w_i=S_i^*$. Choose
$w^n$ as above with $w_i^n=S_i(q^n)$, possible by the definition
of $J$. For each $n$ take an exit attaining this threshold and
pass to a limit $G$ of the conditional payment vectors. By
(1) we have
$$
                G_i=w_i,\qquad DH(w)[G-w]\le-\gamma.
$$
In each other coordinate $j$ at its lower endpoint, the
thresholds $S_j(q^n)\le w_j^n$ are eventually strictly below
$P_j-\rho$. Thus $G_j\ge P_j$ by protection. Upper faces
pose no problem. This gives the required feasible descent with
a fixed active coordinate, even if the limiting exit probability
is zero.

The elementary fact now excludes every critical point in $R$,
in particular $x$. This is exactly the required exclusion.

## Completing the proof

Apply J with this replacement for its public draw assumption.
We spell out the remaining dependencies.

* On the all-rectangular tuples M gives the fixed products and
  the exclusion for the other protected roots, using public
  draws only when two players have choices in the same rectangle.
* For all other tuples the comparison lemma (2) of J applied
  at $P_i-\rho$ gives an exact nonnegative excursion excess
  for the comparison policy. It also supplies protection on
  exact perturbed staying roots. At small positive departure
  J's (8) gives a strict feasible descent at the limit, even
  for a joint change. This uses (1), the minmax comparison
  and uniform excursion tails. The new exclusion handles
  the closure of the zero-departure inputs.
* Thus the whole compact exceptional set in J has strict feasible
  descent. First taking the regularization order sufficiently
  large and then approximating the occupation correspondences
  at that fixed order gives the uniform positive departure
  bound away from the exceptional set. Only the strict fixed
  products of M remain there at zero departure, each with
  local degree one.
* The sublevel degree argument of A applies as in J. Ordinary
  outputs stay in the box and drop in height by at least
  $\gamma$ times departure probability. At component minima
  only strict fixed products contribute to diagonal degree.
  The contact passage for those products, deformation at the
  exceptional set and positive-departure gap transport these
  degrees by (10) of A. Persistence forces a product strict on
  the entire box since total degree is one. This contradicts
  M's threshold bound for every fixed product.

This excludes failure in each region and proves the theorem.

## Checks and scope

* The three-player binary game with staying profiles the origin
  and the three unit vectors has no staying square. At the origin
  a player not making either of two changes may be hurt by their
  joint exit. If that player's coordinate is on its lower face,
  the player can vary an action there. The corresponding slice
  is precisely where convexity was needed. The proof imposes
  no comparison on the exit table.
* If all mobile players have coordinates strictly above their
  lower endpoints, simultaneous changes involving only those
  players still affect the payments of other players. The
  immobile-player argument uses independent small probabilities
  for **all** members of the minimal change, so the small
  conditional hazard does not have to be first order.
* The no-nesting hypothesis is essential to this reasoning.
  If a player can choose to enter a smaller recurrent class,
  a fixed positive hazard at one state need not force eventual
  exit under all replies. The geometric hit bound and the
  occupation argument of J then both require replacements.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
Menus at each state are used directly. The result is in ordinary
mathematics only.

**Next question.** Can one apply the same exclusion to a
component of highest minimum in the statewise degree argument
for [nonnegative recursive games](CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md)?
One would have to handle a player who can keep play inside a
smaller set and avoid the state where the exit is offered.
