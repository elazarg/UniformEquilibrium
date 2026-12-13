# Independent review of moves from high level regions

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md)
at SHA-256 `e5c50b8797aeb15986c20f565aea4e3a226d875d6dec2a800191b9a5356d0bea`.
I checked the full proof, including the offsets, both minimality
arguments at the highest level, the discounted estimate, protection on
restrictions, the degree argument with different boxes and the examples.
I checked the applications of these previously reviewed proofs.

* [L0](../notes/CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md),
  `812482ee3449c7d5d05e46696709a726be9ae59a361ea1d39336af4a63817b6c`,
  for the unsolved states, original-level comparisons, the two sinks,
  selection and deterministic rectangles.
* [C0](../notes/CODEX_FACET__CONSTANT_LEVELS_ON_END_COMPONENTS.md),
  `ec409671ff72edeba09784f52cd1a913714adffb34e3d060973aaa41155bb9f2`,
  for assignments on realized profiles, projections, degree transport
  and persistence.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for travel and the monitored directional inequality.
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for the generic tilt, paths to contact and slice convexity.

## Scope

For finite signed games with public states and realized actions and
independent simultaneous behavioral choices, a failure implies two
strictly nested live end components of unsolved states. A player has
constant level on the smaller component and a strictly lower level
somewhere in the larger one. The first alternative requires that
player's unilateral change at a pure profile, with the changed profile
staying in the larger set and reaching a lower level with positive
probability. The second requires both the specified square and the
minimal change by other players at the same state, with the player's
level on the smaller set maximal on the larger set. The square and the latter
change may use different profiles. Rectangular components of the
larger set's staying profiles exclude the square by adjacency.

Excluding both patterns in the game data gives fixed targets before
accuracy. One profile and threshold per accuracy cover all starts,
all longer expected finite averages and all unilateral behavioral
replacements. The public start permits combining the finitely many
prescriptions. I compared the fixed-menu quantifiers with
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. I did not run Lean.

## The first sink and the offset

L0 uses original levels even at solved successors, with failure
available on an unsupported move. Successful arrival there resets to
a fixed solution. Identification on rare failures and uniform
punishment at the realized successor give positive cost at every
unsolved state. The state boxes and all their intersections are fixed
before choosing the tilt. They have full dimension, and the finite
extra list is compatible with the countable genericity requirements
for subboxes. Travel in the first sink gives equality of the smooth
potentials near $y$ on the intersection and hence equality of their
gradients there, including at the boundary. A positive partial must
be at a lower endpoint in every individual box. Thus on that
coordinate $P_i(s)=y_i+\xi$ throughout $T$ and $L_i\ge J_i$ even
on transitions outside $T$. R supplies (1) for minimal joint changes
and tied solo changes, since independent small trembles would
otherwise contradict the first sink if the change stayed in $D$.

Separation is used within classes of equal vector levels. A balanced
occupation dominating the common level would solve those states by
L0's monitored blocks and travel. At every source all successors
use the same source discounts in (3). Each $d_i$ is $O(\sqrt\delta)$,
and $b_id_i=\delta\ell_i^A$. Uniform convergence and nonnegative
maximal discounted score suffice for the separation and independent
replacement proof of (4). At positive $\delta$ all the offset
parameters in (5) are continuous. Holding them fixed in the reply
maximization gives continuous unique replies and leaves the center
correspondences compact convex with closed graph, as needed for
Kakutani.

First pass to the discount limit at fixed order. If positive
departures persist at arbitrarily large orders, their probabilities
tend to zero along a converging subsequence since all marginal
corrections vanish and the ordinary Nash limit stays. Splitting
actions by limiting supports gives a mixture of minimal conditional
exits. Extra outside factors vanish relative to minimal subpatterns,
and singletons contributing along a subsequence must be tied.
For positive gradient coordinates both score corrections involving
$c_\alpha$ and $\beta_i$ vanish exactly. Comparing with the center
gives nonnegative $L_i$ at each fixed-order limit, contradicting
(1) after conditioning on exit. This needs no hazard bound uniform
in the original discounted profiles.

At a staying fixed-order limit, supported actions have vanishing
offset since $h_\alpha\le h/q_i(\alpha)$ there. To check the delicate
case where the center assigns mass outside the limiting support,
put $d=\sum_\alpha(q_i(\alpha)-w_i(\alpha))_+$. If the supported
marginal $\lambda>0$, then
$$
 d\le\sum_{q_i>w_i}q_i(\alpha)c_\alpha/\lambda
    \le\sigma_i/\lambda,\qquad
 \lambda\le\sigma_i+d/n .
$$
The latter uses equality of the positive and negative masses of
$q_i-w_i$. Thus $\lambda^2-\sigma_i\lambda\le\sigma_i/n$, implying
$\lambda\le\sigma_i+\sqrt{\sigma_i/n}$. A supported action with
$q_i\ge w_i$ also gives $\lambda\le1/n$. For $\lambda\le0$ the
bound by $\beta_i$ is immediate. A positive limiting hazard action
is unsupported and receives the full offset, so its marginal bounds
$L_i(\alpha)+\beta_i$ from above and is at most $\lambda$. Actions
with zero limiting hazard have $L_i=0$. This proves ordinary Nash
even when an inside action strictly improves the successor level.

## Highest levels and the square

At the second sink all allowed support enlargements stay in $B$.
A minimal change leaving $B$ must also leave $T$ with positive
probability, since otherwise its proper subchanges and the full
change supply an allowed enlargement. It is then minimal for leaving
$T$, so some mass leaves $D$. At a state maximizing $P_i$ in $B$,
a conditional solo payment at most $l_i$ therefore gives negative
$J_i$ on that action. All inside replies have nonpositive $J_i$.
The limiting Bellman bound and (4) force the center to preserve the
maximum surely. On inside actions $c_\alpha=0$, and $\sigma_i=0$
kills the entire offset, including on actions whose hazard tends
to zero slowly. The prescription equals the center on that simplex.
This proves protection at the high states.

For (7), the chosen support at each high state lies in one component
of the pure profiles staying in the high set. Its sink $C$ has an
outgoing edge in the graph defining $B$. A face providing that edge
must have a profile going below the maximum, or the whole face
would be connected inside the high component and thus stay in $C$.

I checked separately the two minimality choices. Starting from a
fixed support vertex, every proper subchange of a minimal move to a
lower outcome connects back through high profiles and hence stays
in $C$. If $i$ changes, undoing just that change gives pattern 1.
Otherwise this gives the pure group move required in pattern 2.
For the tremble argument choose a minimal set $J$ against the remaining
mixed marginals instead. Every switched action is outside its support,
and every realization of any proper subchange stays in $C$ by the
same path argument. Again $i$ cannot be a mover without pattern 1.

Fix the support witness of a lower outcome on the full switch.
For any formerly staying reply $\beta$ of $i$, the comparison with
the witness row starts inside $C$ by adjacency and absence of
pattern 1. At each added opposing action, an escape from $B$ by
the second row gives the square, whose separate group-move
requirement has already been verified. At each proper subset the
second row must then stay high and hence in $C$. At the full switch
it cannot stay high at the witness, since adjacency to the preceding
column would put it in $C$ and switching back would give pattern 1.
Identical rows already have the lower outcome. Repeating the
no-escape argument for every other remaining support realization
rules out compensating successor levels outside $B$. Independent
trembles therefore make every formerly staying reply strictly
negative in $J_i$. All other replies remain strictly negative by
continuity and finiteness. This contradicts the limiting Bellman
equation. Both sets in the patterns are end components of unsolved
states, and $C$ is proper when this argument is used.

## The threshold and deterministic reduction

If all thresholds were strictly below the floors, (7) gives constant
levels on $B$, and the allowed enlargements give travel at all
positive slack. Thus all its states use one part's discounts.
Outside actions have strictly negative limiting marginals and
eventually disappear from support. The center projection raises the
discounted score weakly and minimizes the penalty on the remaining
simplex. Clipping there is inactive at fixed order. The comparison
therefore incurs no error proportional to the comparison reply's
own hazard.

For the prescription, $\sigma_i=O(h_B)$ since both increments
vanish on $B$. The extra offset in expectation is bounded by
$$
 O(\sqrt{h_B})\,h/(h+\delta)^{1/4}=O(h_B^{5/4}).
$$
This stays negligible even if $h_B$ is much smaller than $\delta$
or departures from $T$ occur on only a fraction of the departures
from $B$. At zero hazard it vanishes. The weighted continuation
differences on $B$ have the sign of the maximizing potential
bound. Off $B$ they cost $o(1)h_B$. The current term uses
$b_i d_i/(1-d_i)=\delta\ell_i^A+o(\delta)$. The conditional law
of positive departures now has only minimal joint contributions.
On the support of $a$, $R_i=u_{t,i}-y_i$ and vanishes on $T$.
Every contributing minimal exit puts a positive fraction outside
$T$ and satisfies (1) there. Finiteness at the fixed limiting
product gives a strict negative bound surviving $b\to a$.
If there are no such exits, positive hazards cannot persist.
This proves the contradiction in (9) and hence (8).

The contact argument uses constant levels only for coordinates
at the common floor, supplied by (7). Protection makes the
direction feasible there, and some mass outside $D$ gives strict
descent. F yields the higher critical point. At that point all
outside heights are strictly lower. A mobile lower-face player
would give a slice minimum and a tied exit confined to $D$ would
give the feasible direction toward $y$. Thus the strict original
level comparison for already departing actions and the independent
tremble argument for immobile players both apply as in L0.
The connected-component argument then yields rectangles, and the
centered indicators exclude two controllers or a random successor.
The rectangles contain the faces connecting $B$.

## Restricted prices and different boxes

Outside moves are priced by the public action profile, including
physical returns to $B$. Removed deterministic routes use the
destination's individual box. Strict room above the original level
minus $\xi$ holds on every outside branch. At a highest state,
nonpositive inside increments and strictly negative outside ones
force an inside reply preserving the maximum. A noncontroller's
unique inside action is protected against every opposing switch,
since otherwise a small tremble makes all actions strictly negative.
In particular all retained controller edges then stay high.

For (11) a sink of the retained high edges is an end component.
If it has to be left for a lower state, the edge is controlled by
$i$ and gives pattern 1. For observation 3 a removed controller
choice priced at most at the common floor must lead to a lower
original level. Switching from a retained action gives pattern 1
with sets $E,B$. Here it matters that pattern 1 imposes no maximum
condition on the larger region. Thus there is no removal at this
state. Comparing whole assigned payments gives strict negativity
of $J_i$ outside the menu, while all menu actions have $J_i=L_i=0$.
The original center is consequently protected by (4).

The implication of (11) for paths holds coordinatewise. A varying
coordinate has threshold strictly above the common floor, and a
constant coordinate has that floor in every box. Thus nonnegative
margin in one individual box implies membership in their intersection.
For arbitrary inputs (12) still places outputs in the source box,
since every price is at least the successor level minus $\xi$.
C0's component degrees, endpoint homotopies with clipping and the
unit local degree at a strict projected product apply in these
individual boxes.

For (14), two outside actions have probability $O(d_n^2)$ and every
contributing singleton is tied. A controller at a lower endpoint
cannot have a removed choice there by (13) and observation 3. Thus
even a parent center uses the original protected marginal. A
noncontroller uses the unique protected action at the limiting
opponents. Conditioning on single opposing changes gives the
center's lower excess bound $-o(d_n)$, which passes to the actual
reply by the quadratic maximization. This proves feasibility for
the limiting direction.

In the highest-minimum tuple step the ordinary roots give travel
before any assertion about designated products. Agreement of
gradients near $z$ on the full-dimensional intersection makes a
varying binding coordinate impossible by the strict derivative at
a highest state and zero derivative at a lower state. This proves
(13) without circularity. Nonzero diagonal degrees, (14) and
projection under further restriction then give the strict designated
products as in C0.

For the proper-sink mixing step, the price of a removed route might
lie below a common floor. Nevertheless its controller threshold
strictly exceeds that floor by (11) and observation 3. This gives
(15) and permits matching the controller coordinate in the individual
destination component. In any other coordinate with no uniform
threshold gap, the player is a noncontroller with constant level on
$E$. The deterministic route preserves at least this level by
observation 1. Thus every point of the destination box respects
that coordinate's common floor. In all remaining coordinates the
fixed gap allows a uniformly short mixing interval, also along
the matched approximants. C0's translated cap argument and relative
closedness put the limiting mixture in the common component at its
coordinate infimum strictly above the floor, contradicting openness.

Finally the marked passage and deformation run inside $K_E$ while
the margin stays positive. Each state's output selections transport
in its own box. The high arcs retain the uniform outside probability
gap by (14) and the first failing level argument gives diagonal
degrees one at the mark. Proper sinks invoke induction on fewer
states, full sinks use goodness at the lower level. The initial
balls intersect the individual boxes identically by (10)–(11).
Thus even if the outside height bound slightly exceeds $m$, every
initial output remains in the component of $y$ at the transport
level. C0's initial argument yields the final contradiction at a
common floor.

Both examples check. In the first, only player two has varying
levels and has no second staying action. In the second, Cash and
Stop give the claimed levels for player one, with the unilateral
Switch from the high singleton exhibiting pattern 1. The direct
solution there confirms that a pattern alone does not imply
failure. I found no unproduced strategic input within the theorem's
scope.
