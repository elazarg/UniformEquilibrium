# Independent review of signed absorbing games with rectangular components

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the complete [ordinary proof](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
at SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`.
I checked the statement, selection, implementation, potential inequalities,
convexity, perturbation, small-exit limits, degree transport, final
contradiction and boundary examples. I relied on the following previously
reviewed proofs for the steps imported here and checked their hypotheses.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for discounted limits, uniform punishments and staying.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for finite experiments and the monitored solo derivative.
* [D](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
  `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`,
  for public identification and the earlier component argument.
* [The arbitrary nesting proof](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`,
  for the generic tilt at relative minima.

The theorem assumes one live state, finite data and rectangular connected
components of the pure staying set under unilateral adjacency. Live stage
payoffs and perpetual terminal rewards may be signed. Actions and states
are public and behavioral choices independent given history. A single
payoff target precedes the accuracy, after which one profile and threshold
cover all longer expected finite averages and all unilateral behavioral
replacements. This agrees on fixed menus with
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This review makes no Lean claim. The conclusion does not require high
absorption and leaves arbitrary nonrectangular components open.

## Selection and strategic estimates

Equation (1) follows by keeping the opponents fixed in L's discounted
inequality, maximizing over finitely many pure replies and taking the
limit. At $s_i(u)<P_i$ the outside actions have strictly negative
limiting excess by the positive denominators. If (2) is infeasible,
separate the compact convex hull of inside excess vectors from the
nonnegative orthant. The separating weights are nonnegative and the
gap is strict for every inside action. This permits a positive live
weight even when the first separator had zero there. The independent
perturbations of the opponents then reproduce the normalized weighted
excess to first order. On unperturbed inside profiles the hazard is
zero. On the one-opponent changes it is multiplied by a probability
of order $\lambda$, and collisions cost $O(\lambda^2)$. Convergence
of $P_i^\lambda$ suffices without a rate. Making all replies strictly
negative is impossible at the discounted value.

The strict trigger gives a closed graph including at equality, and the
constraints are affine in the selected player's law. On a face with
at most one chooser the other players' singletons are feasible against
every inside product by the lemma, so the fixed choice is protected.
On larger faces the interpolation only claims a limiting selection
against the **input** opponents. A self-consistent limit follows when
the perturbed staying equations force equality with the centers.

At a protected product with all thresholds strictly below $P$,
each unilateral action has expected successor level at most $P_i$ and
the live mean dominates $P$. L's singleton staying argument therefore
applies. The prefix realized average test bounds undetected deviations.
At an unsupported move one averages over simultaneous opponents before
any other test. At a public discrepancy the unconditional wrong-blame
estimate allows arbitrary replacements after any past. The live mean
can thus be implemented even if the stationary product itself would
reward an unmonitored change of action.

In a bounded experiment, failure costs at most $2M\alpha$ on path.
Under a replacement wrong assignment on failure has mass at most
$2(|I|-1)\sqrt\alpha$ by D's deterministic identification estimate.
Correct assignment uses the uniform punishment of L, with the stated
short-tail and prefix costs. This handles signed payments on the
terminating stage as well. The caps are bounded as cost vanishes,
so the fixed-target subsequence argument is valid. No hypothesis on
the complexity of the deviating strategy is needed.

## Derivatives and convexity

For (4) the reply from (1) earns at least
$P_i+(1-\mathbb E d)(x_i-P_i)\ge P_i-\xi$. Appending a translated
experiment on survival and recording translation as terminal shortfall
gives the height bound. In (5) the translated cap has a uniform
neighborhood above $P$ even if the unshifted direction points out of
the box. The one-stage inequalities imply usability with slack after
replacing the survival payment by $P$. R's stopped statistics estimate
expected excess before conditioning on later checks, including the
terminating trial. Taking the trial length large, then the small step
limit and discrepancy tolerance limit, gives the derivative inequality
with bounded signed rewards. In particular it is legitimate to average
these derivative inequalities before showing feasibility of the average.

Equation (3) follows from (2) by division by the positive hazard. Thus
at an active solo tie at a protected product, the mover's coordinate is
fixed while each other coordinate has either room or a safe conditional
mean. For the finitely many fixed products choosing $\xi$ below every
strict positive gap $P_i-S_i$ ensures a near-active index must satisfy
$S_i\ge P_i$. This supplies uniform room for the marked passage.

For two choosing players, a nearby inside product gives strict slack
and centered indicators with positive variance. Their product $Z$ has
conditional mean zero after **each** supported unilateral choice, even
at biased probabilities. Unsupported changes are capped separately.
Consequently the branch caps average correctly for all replies and
the prescribed costs average with weights given by actual actions.
Taylor expansion is valid beyond the box in the common smooth
neighborhood. The nonnegative directional second derivatives give
convexity along each segment in the stated neighborhood.

If a protected point on such a face had no feasible negative derivative,
it would be a relative local minimum. Equality of an active threshold
is ruled out by the feasible solo descent. With strict thresholds the
point minimizes on the convex region above them. A second minimizer
would give nearby equal relative local minima, excluded by the generic
tilt. A contact exists by some $S_i\ge P_i$ under the failure hypothesis.
The descent at lowest contact can violate another threshold, but the
segment from the first minimum stays uniformly close to the region
for a short enough step and meets contact at or before its end. Both
endpoint heights lie below the contact minimum. This proves the
claimed contradiction even on the boundary of the box.

## Perturbed roots and an attempted falsifier

Distinct staying faces are disjoint compact sets. The normalization
near each face is continuous there. Shrinking interpolation radii,
closed graphs and convex values give the asserted limit property
without requiring a continuous exact selector. The projected residual
has degree one globally. At a root, the projection optimality condition
is precisely the first-order condition for (7) with center fixed.
In particular comparison with that center incurs **zero additive
error** in the lower bound on the ordinary payoff. Inside ties on a
staying face force equality with the center and then ordinary Nash.
On a strict fixed face the projection eliminates outside coordinates
locally. Its restriction to the face is the indicated contraction
toward the fixed product. During the homotopy any nearby zero must
remain on that face and hence equals the fixed product. This computes
degree one even at a boundary product.

The delicate case is an exit probability much smaller than $1/n$.
In the manuscript's Row and Column example, choose B and Wait as a
permitted protected center.
Take $x=(-\xi,1-2/n^3)$ and prescribe B, with Column exiting with
probability $h=1/n^2$. For large $n$ this lies in the fixed neighborhood.
Column's objective as a function of exit probability $z$ is
$x_2+z(1-x_2)-z^2/n$, maximized at $h$. Row strictly prefers B, also
the center. Thus these are actual perturbed roots. At the limiting
input the ordinary A and Wait product would allow a tied exit paying
Row $-1<-\xi$. Comparing with B at positive hazard forces at least
$h(1+\xi)$ excess over Row's floor, excluding that harmful limit.
An additive $O(1/n)$ loss in this comparison would destroy the inference.

In general, exactly one outside action has probability at least
$(1-h^n)h^n$ and uniform positive hazard there makes multiple changes
negligible relative to $d_n$. Strictly inferior actions cannot survive
in support since the adjusted payoff vector converges to the ordinary
one. The limiting exit vector is therefore a convex average of tied
solo vectors satisfying (5). At a lower floor the center satisfies (2)
in the limit against the input opponents. Conditional on a particular
sole outside opponent and action, independence gives the other inside
laws converging to their original limits. The negative part of the
comparison excess is $o(1)$ for each such case, whose total probability
is $O(d_n)$. Multiple changes cost $o(d_n)$ and all-inside play has
zero excess. Equation (7) now gives the required $-o(d_n)$ bound,
so division proves feasibility of the average. The limit product need
not itself be protected.

## Transport and conclusion

The exceptional set is compact by diagonalization for the small positive
exit limits and by compact graph projection for protected roots. Every
point has feasible strict descent. Away by a fixed distance, compactness
therefore gives both the uniform positive hazard gap at large orders
and the classification of remaining staying roots. A change of strict
fixed faces must cross the corresponding equality set.

The unperturbed degree for each component pair is well defined by the
ordinary height inequality. The clipped output comparison for perturbed
roots uses compactness at fixed inputs throughout the straight homotopy.
Every limiting output belongs to the strict sublevel and clipping is
then immaterial. At a component minimizer the uniform positive hazard
gap forces all positive-hazard perturbed outputs below that component's
minimum for large orders. The strict fixed roots contribute exactly
(9). The proof needs no general descent inequality for perturbed roots.

The passage uses a fixed maximizing exit and a uniformly negative
derivative near contact. The last coordinate adjustment costs at most
a Lipschitz constant times the starting margin. The map $J$ uses a
convex combination of feasible endpoints. Its derivative estimate and
its displacement bound both scale with the total weight of nonzero
directions, allowing a common short time. Taking the step small enough
makes an image near the exceptional set originate where that weight
is bounded below. This preserves the endpoints' lower components and
the positive margin through the mark.

A compact witness path excludes failure at the infimum bad level.
Just above it the adjusted path has a finite subdivision into low
pieces and pieces away from the exceptional set. Erasing loops leaves
distinct lower components. On each intervening arc the uniform hazard
bound and (4) at limiting ordinary roots put all positive-hazard clipped
outputs in the lower sublevel at sufficiently large orders. The gap
isolates this selection along the arc. Endpoint comparison and
subtraction of the strict fixed roots give (10). For a future component
the degree stays zero along all earlier arcs, irrespective of changes
in the counts between arcs. The entering arc gives exactly its count
as self-degree. Goodness at the lower level and (9) therefore propagate
the lost face through the final component, contradicting contact.
At a level above all heights total degree one would force a fixed face
strict on the entire box, impossible at the floor of a player with
$S_i\ge P_i$. This also handles absence of fixed faces.

I found no missing strategic input on this subclass. For the three
staying vertices of a binary square with only the opposite corner
terminating, the hazard can instead have the order of a product of
two small probabilities. Extending the comparison at that scale is
the outstanding question.
