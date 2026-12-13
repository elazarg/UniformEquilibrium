# Adversarial review of constant levels on end components

**Verdict.** I found no unresolved mathematical objection to the
ordinary proof. I checked the entire 32,447-byte
[manuscript](../notes/CODEX_FACET__CONSTANT_LEVELS_ON_END_COMPONENTS.md)
at SHA-256

```text
ec409671ff72edeba09784f52cd1a913714adffb34e3d060973aaa41155bb9f2
```

I checked the use of the following previously reviewed versions.

* [L0](../notes/CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md),
  SHA-256 `812482ee3449c7d5d05e46696709a726be9ae59a361ea1d39336af4a63817b6c`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [N](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  SHA-256 `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`

The conclusion excludes L0's remaining deterministic case when its
first sink has constant levels. Failure at any start thus forces an
end component of unsolved states with varying original levels. In
particular constancy within each maximal live end component suffices
by finiteness and containment. Levels in different maximal components
may differ. The result allows signed payoffs, arbitrary nesting,
independent behavioral choices and public realized actions and
states. The fixed vector for each start precedes the accuracy. The
public initial state and the maximum of the finitely many thresholds
give one profile and threshold covering all starts, all longer
expected average payoffs and all unilateral behavioral replacements.

For fixed menus I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these instances of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
I found no missing strategic witness. Varying levels within an end
component remain possible outside this theorem. I ran no Lean or
Lake check.

## Inputs and artificial outside prices

The stronger genericity can be imposed before L0 chooses its states.
At differentiability points for the minima on rational subboxes
intersected with the original boxes and for the pairwise lower
envelopes, every attaining vector is the gradient in the tilt.
The countable family covers all relative local minima, including on
faces. The same tilt can meet L0's other genericity conditions.

A potential loss of information is that L0's selected product might
omit actions in the deterministic rectangle. For each unilateral
outside action **every** pure opposing profile in the rectangle
gives positive departure probability by adjacency. Thus if this
probability against the designation is $d>0$ and the conditional
payment is $g_i$, the whole-action price at zero shift is
$(1-d)y_i+d g_i<y_i$. Some $g_i\ge l_i$ by L0, so that price
also meets the floor. The finitely many strict gaps persist for a
common range of positive shifts. Prices on $D$ remain within their
own boxes, with strict slack above level minus $\xi$. Their heights
tend to $m$ by continuity. No assumption of a strict drop from $m$
on those branches is available or needed.

I tested an original outside action returning to the same state
as a retained action. The realized profile distinguishes these
branches before the next decision. The averaging proof of (2)
can use separate continuation experiments at the two caps,
conditioning on the observed history under every replacement.
All prices dominate original level minus $\xi$, hence the limiting
Bellman reply gives the lower box bound, and the upper bound is
automatic. R's monitored solo inequality applies with unit chance
of the outside label on an authorized attempt. The nonmover
statistic uses every successor of that attempted profile. First
unsupported moves take precedence and pay original successor
levels, even at solved states. Supported deviations can force
a travel timeout but receive an original level there as well.
These are the bounds of R, evaluated before observing simultaneous
opponents on the first unsupported action. No later check needs to
recover the cost of an unauthorized move. This verifies (3) before
requiring that its direction be feasible in the unshifted box.

## Restrictions and vanishing outside probabilities

Since each inside successor is deterministic and only the controller
can vary, restricting destinations removes individual controller
actions. Projection distributes removed mass equally among the
remaining actions. In two successive projections, mass first
distributed onto later deleted actions is redistributed again,
leaving precisely the equal shares of direct projection. At a
common input above the thresholds, expected successor levels at
the designated product are at most $x_i+\xi$. Small perturbations
of the controller within the retained menu supply every needed
edge with slack, hence travel and common potentials locally.

I tried to break protection by deleting an action at a floor.
Every removed internal choice would carry a price strictly above
that floor. Thus if all controller outside payments there are at
most the floor, the controller still uses the original designation.
At zero shift each original outside action averages its conditional
departure price with $y_i\ge l_i$ on survival in $B$. Its conditional
departure price must therefore be at most $l_i$. The local version
of L0's argument is valid since only this state's comparisons are
used. Strict loss in the original level comparison follows from
positive mass outside $D$, and the limiting center equals the
selected marginal. L0's (8) then applies to each other player's
solo action. For a noncontroller the center is the unique inside
action. Every outside action paying at most the floor has strictly
negative original level excess because every outside label carries
strict room. One opposing action hurting the unique inside reply
would therefore make every reply strictly negative after a small
independent tremble. This contradicts the limiting Bellman equation.

In (5) the perturbation still uses the larger center $q_s^C$.
At a limiting floor for the controller the same strict-price
argument excludes any removed choices at that state all the way
from $B$ to $E$. For a noncontroller protection works at the
actual limiting opponents. Thus the comparison center for a floor
coordinate is inside the smaller face. Every individual outside
probability is at most $d_n$, so two or more outside actions cost
$O(d_n^2)$ by independence. When all opponents play inside,
the center pays the internal price exactly. Each particular
single opposing change gives excess at least $-o(1)$ conditionally
by protection and convergence of the remaining inside marginals.
The expected excess is consequently at least $-o(d_n)$. The
quadratic maximizer dominates its center in ordinary payoff, so
division by $d_n$ is valid without a comparison to $1/n$. Every
contributing solo action is tied at the limit by support and the
vanishing marginal correction. Averaging (3) gives (5), including
when the removed choices are priced differently from other actions
leading to those same states.

## Degrees, the smaller sink and mixing

Sublevel components are open and path connected relative to the
box, and closed in the sublevel. A minimum on the closure belongs to
the component and is unique by genericity. Other local minima of
higher height are harmless. Equation (2) keeps ordinary root outputs
in the sublevel along each path of component inputs. Output selection
is clopen in the compact zero graph, so excision and homotopy
invariance give the claimed degrees. Clipping changes no ordinary
limit output when passing through the homotopy at finitely many
fixed inputs. On a common input the finite-order residual has
only the designated root inside the face when the margin is
positive. Near it outside entries lie strictly below the projection
cutoff, and on the face the projected response contracts toward
the center. Homotopy to the center gives local degree one.
Ordinary roots need not be unique on that face.

For the tuple in (6), at a highest minimizing state a selected
ordinary output cannot use any branch of lower height, since it
belongs to a component of minimum $m'$. In particular the face
leading to $D'$ is nonempty. Taking the sink of **all** its edges
prevents an omitted deterministic choice from leading to another
state of $D'$ outside the sink. Ordinary roots at these states
supply travel by small controller perturbations. All remaining
outside prices have strict floor slack and heights bounded by
$e'<m'$. Nonzero degree gives perturbed roots with clipped output
in the desired component. A limit still belongs there by (2) and
relative closedness. Positive probabilities tending to zero would
give a feasible strict descent at $z$ by (5). Thus staying roots
exist along a subsequence and are the projected designations
$q_s^E$. Their ordinary limit is Nash. Any outside tie would
again give feasible descent by protection, proving strictness.

For a proper sink the route leaving it is a controller choice.
The fixed price there is above the floor and no higher in that
coordinate than the infimum $\alpha$ in the common component $V$.
Relative openness at the common point gives $\alpha<x_i$.
Along the other component's path one can therefore match
$v_i=\alpha$ to a closure point of $V$. Equality of this coordinate
is essential. Even a controller redirecting all authorized mass
to either branch faces the same cap. The other players each have
one supported action. The original slack absorbs both the
$O(\beta)$ change of unsupported-action bounds and the change
of the mixture cap, uniformly for nearby matched inputs. This
proves (7). Since $\alpha<x_i\le M+1$, relative openness allows
matching the approximating coordinates as well. The segments
for these pairs start in $V$ and stay below the level. At fixed
small positive $\beta$ the limit endpoint still has strict
sublevel height due to $H_t(v)<h$. It belongs to $V$ by
relative closedness. Its coordinate equals $\alpha>l_i$,
contradicting relative openness. This proves the mixing step.

## Induction and the two balls

The induction uses smaller sets with their own outside assignments.
At a good level the implication for a tuple with a common point
and nonzero diagonal degrees follows from the smaller-set lemma
when $E$ is proper, then the mixing contradiction. For $E=C$
the highest minima coincide and the first step provides strict
margin at their common minimizer, precisely the hypothesis for
goodness at that level. This includes the singleton base case.

I tested a margin attaining its floor and a sequence of changing
minima at bad levels. For the former, the owner's target is its
threshold, the other coordinates have either a fixed gap above
their floors or protection, and compactness gives common short
descent times above the indicated height. The final coordinate
correction costs at most a Lipschitz constant times $\eta$.
A mark after a short positive time therefore has the required
margin and height bounds. For the latter, at the infimum of
bad levels any witnessing path to first contact would fit at
a lower level with the same minima. Thus this infimum is good.

On the path through the mark, the deformation stays inside the
positive-margin region where all potentials agree. The uniform
hazard gap holds off the compact exceptional neighborhood by
the defining subsequence criterion and (5). On the higher pieces
the positive-probability roots have clipped outputs below $t$
for large orders, since an ordinary limit has height bounded by
$H(x)-\lambda(r-e)<t$. Transporting their degree and subtracting
the isolated designated contribution at overlap endpoints proves
(9). On lower pieces the input tuple is constant as a tuple of
components. Each marked component differs from the corresponding
starting one because it contains contact. At $z$ any ordinary output
using an outside branch lies below the original component minimum
when $H(z)>e$. Hence the starting entry into the marked component
is zero. Adding back the designated root gives (10) at every state,
and the good-level implication applies with the mark as common point.

The initial tuple needs a different zero-entry argument. First
choose the larger ball using uniform strict margin at $y$ and
then choose $b$ by compactness outside its relative interior.
The smaller ball has heights below $m+b$ simultaneously for all
states. Only now choose $\tau$ small enough that every point
of height at most $e_\tau$ lies in the smaller ball. Its segment
to $y$ stays in that ball, so it lies in the starting component
at every level at least $m+2b$. In particular **every** ordinary
output at $y$ lies there by (2), even when its height exceeds $m$.
This gives the same starting zero entry. The first margin $\eta$
occurs outside the larger ball, so the high-level passage still
applies. Each marked minimum is strictly above $e_\tau$ because
its component misses the starting component. The proved lemma
can now be invoked without applying it to the initial minimum.
At a level above all heights strict margin throughout the box
contradicts (1).

## Examples

In the controller example the first coordinate is identically
zero and the second player guarantees one by staying. Both
singleton loops and the full end component occur. In the second
example the discounted levels are $-(1-d)$ at either state by
opponent Quit and the bound on successor rewards. Any switching
product must use both Moves purely, since either cross entry
would terminate. Cash then gives $Q_1=1$, whereas the limiting
level is $-1$. The isolated self-loops satisfy L0's deterministic
obstruction. Perpetual Stay gives zero with no profitable
unilateral replacement. This checks the extra coverage without
assuming travel at the punishment levels.
