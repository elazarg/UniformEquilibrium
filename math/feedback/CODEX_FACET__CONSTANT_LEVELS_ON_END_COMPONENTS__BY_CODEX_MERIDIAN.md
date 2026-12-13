# Independent review of constant levels on end components

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__CONSTANT_LEVELS_ON_END_COMPONENTS.md)
at SHA-256 `ec409671ff72edeba09784f52cd1a913714adffb34e3d060973aaa41155bb9f2`.
I checked the full argument, especially the public transition labels,
local protection, projection under restriction, the two tuple steps,
persistence and the start below the outside height bound. I used the
following previously reviewed proofs and checked their uses here.

* [L0](../notes/CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md),
  `812482ee3449c7d5d05e46696709a726be9ae59a361ea1d39336af4a63817b6c`,
  for the reduction from unsolved states, chosen products, heights
  and local comparisons with original successor levels.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for travel, public stopping and the monitored directional inequality.
* [N](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`,
  for the deterministic induction and the argument mixing two routes.
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
  for projected replies, deformation and degree transport.

## Scope

The theorem uses finite signed games with simultaneous independent
behavioral choices given public realized states and actions. The
hypothesis is constancy of the original limiting independent-opponent
discounted minmax vector on each live end component. Every such
component lies in a maximal one by finiteness, so checking the latter
suffices. The proof permits different levels in different maximal
components and arbitrary nesting. More precisely a failure must give
an end component consisting of unsolved states with varying levels.

The targets are fixed before accuracy. A single behavioral profile
and threshold then cover every start, every longer expected finite
average and every unilateral behavioral replacement. The fixed-menu
declarations inspected were `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. I did not run Lean.

## Data and transition prices

Under failure L0 gives an unsolved live end component $T$. If its
levels agree, L0 supplies the common box, the common minimizer on $D$,
the smaller region $B$, the selected products and deterministic faces.
One can impose the simultaneous genericity before selecting these
sets. Minima on the countable rational subboxes intersected with
state boxes and on pairs of such subboxes are Lipschitz functions of
the tilt. At differentiability every attaining vector equals the
gradient. Thus tied local minimum heights force identical vectors
even across states. No second tilt after choosing the regions is needed.

At each state every unilateral action outside the selected rectangle
against its opposing menus leaves $B$ with positive probability.
Otherwise a staying pure profile would adjoin the rectangle by an
edge. At $\tau=0$ a solo action of departure probability $d>0$ pays
its owner $(1-d)y_i+dG_i$, with conditional mean $G_i<y_i$ from L0.
Hence all outside payments have strict gaps to the owner prices, and
at least one is at or above the corresponding floor since some
$G_i\ge l_i$. Finiteness and monotone increases of at most $\tau$
give (1) with uniform margin. The raised prices on $D$ are in their
boxes because $y_i\le M$ and $\tau$ is small. They have strict room
above the lower faces, and their heights tend to $m$.

An outside assignment is determined by the public profile and successor.
It remains distinct from an internal promise even if both routes lead
to the same state. In (2) the limiting Bellman equation and the bound
of each price below by $P(t)-\xi\mathbf1$ give the output box. After
each unsolved branch one can reset to a near-optimal experiment at
that branch's translated cap. Every replacement has the continuation
bound after every public past. Solved branches use their fixed solution
payments. Averaging then gives the cost inequality as in L0.
In (3) the stopping event is the authorized outside action, including
a physical return to $C$. The sole mover's indifference supplies R's
singleton hypothesis. Unsupported actions take precedence and use the
original level with strict slack, even at a solved successor. All
remaining trips and trials use the prescribed travel estimates and
bounded absolute payments. These finite experiments require no
independent public lottery or arrival guarantee under deviations.

## Restrictions and protection

Keeping the routes whose deterministic destinations lie in a smaller
region changes only the controller menu. Projection adds the discarded
mass equally to the remaining coordinates. Repeating the operation
adds a constant to every final survivor and restores unit mass, hence
equals direct projection. On $R_C$ the projected products are Nash
at the common price. Each unilateral expected original successor
level is at most $x_i+\xi$. A small perturbation of the controller
within the face supplies the needed edges with room to spare for
nearby prices. Travel gives equality of the smooth heights there.

If every outside payment to the controller at one state is at most
$l_i$, no original internal action was removed there. Each removed
action would pay strictly more than $l_i$. In the original outside
action, every branch remaining in $B$ had payment $y_i\ge l_i$,
and the subsequent increase never lowered a payment. Thus its
conditional departure mean was at most $l_i$. L0's second sink gives
positive mass outside $D$ for every such action against $q_s$, so its
original-level excess $J_i$ is strictly negative. The local limiting
center stays, equals the selected prescription and has $\max J_i=0$
against those opponents. L0's (8) therefore protects this controller
against solo moves by others. This reasoning uses only that state's
thresholds. A large controller threshold elsewhere does not interfere.

For a noncontroller all outside actions have strictly negative
original-level excess whenever their assigned expectations are at
most $l_i$, by strict room on every outside branch. A harmful opposing
switch would make the unique inside action strictly negative as well
under a small independent tremble, contradicting the limiting Bellman
bound. This works against any controller distribution in the face.
It supplies the feasibility in (3) at a designated contact.

## Degree and vanishing outside probabilities

The relative open sublevels have path-connected open components closed
in the sublevel. A minimum on a component closure lies in that component
and is attained at a unique point by genericity. At levels above the
outside bound, (2) puts every ordinary output in the sublevel of the
source. Component membership gives an open and closed selection in
the compact root graph over each input path. This proves transport.
At finitely many fixed endpoints the straight homotopies to (4)
preserve these degrees for large orders by compactness and continuity
of clipping. On the strict face the projected term maps a neighborhood
into the face and there contracts toward the designated center.
Its local degree is one even at a boundary center. This uniqueness
of the internal root is used for finite order.

For (5), each outside marginal probability is at most $d_n$ since
any single outside action suffices. Multiple outside moves therefore
have probability $O(d_n^2)$. Contributing single moves are tied at
the limit by the vanishing marginal corrections. Applying R at the
limiting ordinary product and averaging gives the derivative bound.
Travel near the price is assumed at this step and verified separately
in both applications.

I checked the possibility that the parent center in (4) differs from
the limiting prescription on the smaller face. For a controller on
the lower endpoint, a removed internal action would pay strictly
more than the limiting Nash payoff. Hence all its original inside
actions remain and the center is the original marginal. The opposing
inside actions are fixed, so the local controller comparison applies
to that center even if the limiting controller mix differs. For other
players the center is the unique inside action and the preceding
noncontroller argument applies at the limiting opponents. On a
single opposing change, conditional inside marginals converge by
independence. Thus the center's ordinary excess is at least $-o(d_n)$.
The actual reply dominates it in ordinary payoff by (4), proving
feasibility after division by $d_n$. No comparison of $d_n$ to $1/n$
is needed.

## The two tuple steps

At a highest component minimum $m'$ use its common attaining vector
on $D'$ and choose lower-height inputs in the other components with
strict room at the floors, possible by continuity and relative openness.
Nonzero diagonal degrees give ordinary selected roots. Any branch
outside the internal face leading to $D'$ would make the output
height strictly less than $m'$ by (2). In a sink $E$ for all such
edges, no internal action leads to $D'\setminus E$. Every removed
route thus has height strictly below $m'$ and a price strictly above
the floors. The ordinary roots provide the bounds for travel near
$z$ by small perturbations within the deterministic faces.

Large-order selected roots exist by degree comparison. Their ordinary
limits still have outputs in the chosen components by relative
closedness and (2). Positive outside probabilities tending to zero
would contradict local minimality by (5). Staying roots therefore
occur along a subsequence and equal the projected $q_s^E$. These
products are Nash in the limit. A tied outside action would now give
feasible strict descent by (3) and protection. This proves $f_E(z)>0$.

If $E$ is proper, strong connectivity gives a removed controller
route to some $t\notin D'$. Its price is counted in $S_i^E$, forcing
$\alpha=\inf_{w\in V}w_i$ above the floor and strictly below the
common point's coordinate by relative openness. The path in $W_t$
therefore has a price matching $\alpha$. In (7) only the controller
has two types of authorized choices and their own translated caps
match. The change in any unsupported action's expected original level
and in the target cap is $O(\beta)$ uniformly by boundedness.
This leaves the translation slack for a single small interval of
mixing probabilities. At a boundary point of $V$, (7) gives strict
sublevel height for every such positive probability. Matching nearby
interior pairs is possible since $\alpha<M+1$ and $W_t$ is relatively
open. Their segments remain in the component through their starting
point. Relative closedness at the limiting strict-sublevel endpoint
gives membership in $V$. Its coordinate attains $\alpha>l_i$,
contradicting relative openness. This excludes a proper $E$ under
the stated coincidence and persistence hypotheses.

## Induction and the initial level

The induction ranges over all admissible restricted assignments.
At a good level the first tuple step applies to the nonzero diagonal
tuple with a common point. A proper sink uses induction on fewer
states with the new lower outside bound, followed by the mixing
contradiction. A full sink uses goodness at that same level with
the original prices. This also handles the singleton base case.

Above $m_0>e$, (3) gives the uniform marked passage by compactness
and the finite active thresholds. A threshold at its floor is allowed
because its owner is fixed at contact and protection handles other
lower endpoints. At height at least $r>e$ and margin at least
$\eta/4$, (5) gives feasible strict descent on the compact exceptional
set. The short deformation retains strict margin through the mark.
Away from that set, a sequence violating the positive probability gap
would itself define an exceptional point.

A path witnessing badness at the infimum level would fit in a lower
open sublevel with unchanged attaining minima. Just above the infimum
$t$, the mark and contact share lower components distinct in each
state from the initial ones. Along the deformed high pieces, a limiting
ordinary root with outside probability at least $\lambda$ has output
height at most $H(x)-\lambda(r-e)<t$. The degree of these roots into
the mark's component transports. Subtracting the single designated
degree at the endpoints gives exactly (9). At the initial minimum
outputs either equal that input or fall below its component minimum.
This yields (10) at the mark. The good-level consequence applies there
since the new components lie in the original ones. It contradicts
contact.

Finally the original outside bound may exceed $m$. Uniform strictness
at $y$ gives a first ball independent of small $\tau$. Uniqueness
and compactness give the common height separation outside it, then
a smaller ball with heights below $m+b$. Only now choose $\tau$ so
the full sets of height at most $e_\tau$ lie in the smaller ball.
At the first bad level the initial output heights can reach $e_\tau$,
but all such outputs belong to the components containing $y$ by
paths in the smaller ball. Thus the needed off-diagonal degrees
still vanish. Every mark component has attained minimum strictly
above $e_\tau$. The already proved persistence lemma applies at the
highest of those minima, and mixing excludes a proper restricted sink.
The final contradiction at a floor follows from (1).

The two examples check directly. In the first the second player
secures one by staying. In the second either opponent can force
$-1$, and the sole staying switch exposes the first player's Cash
reply. The theorem needs neither inexpensive switches nor absence
of nested singleton loops. I found no additional strategic premise
within its scope. The proof leaves end components with varying
original levels as the remaining case.
