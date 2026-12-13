# Independent review of all absorbing games and nonnested regions

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
at SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`.
I checked the entire manuscript and the use of the following previously
reviewed dependencies at these digests.

* [J](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md),
  `0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`,
  for the comparison lemma, exact roots and two successive approximations.
* [M](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md),
  `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`,
  for the region reduction, stopping comparisons and rectangular tuples.
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
  for perturbation, degree transport and persistence.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for finite experiments, travel and monitored minimal exits.

I also use the previously reviewed [uniform punishments](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
and [identification and stopping argument](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
at `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

## Claim and strategic scope

The theorem covers finite games with public states and realized
simultaneous actions, independent behavioral choices and arbitrary signed
stage rewards, provided no live end component properly contains another.
There is no remaining condition on the staying profiles. In particular
any game of the stated one-live-state absorbing form meets the
non-nesting assumption, including with random absorption and separate
payoffs on the terminating stage. Each state's target precedes accuracy.
For each accuracy one profile and threshold cover every start, every
longer expected finite average and every unilateral behavioral
replacement. On fixed menus I checked this against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. It makes no Lean or export
claim and leaves general signed games with nested end components open.

Intersecting live end components have a union that is an end component,
so the regions in M are disjoint. Maximizing the discounted sum of region
switches over joint play and bounding each deterministic stationary
controller gives a uniform expected switch bound. Thus truncation costs
a uniformly vanishing tail even under arbitrary changes of strategy.
After a switch, a conditioned continuation of a replacement is still a
legal reply. Restoring a downstream profile incurs its accuracy cost
times the remaining duration plus a bounded short-tail term. Signed
payments only change the absolute error bound. A convergent subsequence
of target vectors, conditioning on the initial state and taking the
largest of finitely many thresholds give the quantifiers above. A
leftover singleton has uniformly transient play before departure.
None of these reductions uses the internal geometry of staying profiles.

Inside a region, the absence of a proper end component gives a uniform
geometric tail to a chosen state or exit even under adaptive play.
Any proper closed class of a staying rule would itself supply a smaller
end component. This justifies irreducibility and positive visits to every
state before first return. M's state-specific level bound uses only
the conditional solo payment bounds and this duration estimate. The
discounted prefix vanishes uniformly, giving the slack below translated
caps needed by R. Finite experiments price failures by those levels.
Under a replacement, failure with wrong assignment has unconditional
probability at most $2(|I|-1)\sqrt a$ at cost $a$. Correctly assigned
failures use uniform opponents from the actual state. The bounded
experiment prefix and any short punishment tail have vanishing average
effect. The alternative implementation by staying uses realized-average
tests, with unsupported actions taking precedence over the tests.
These arguments require no observation of the mixed actions.

## New exclusion of critical points

**Generic tilt.** The untilted function is smooth on a neighborhood
of the box by translation slack. On a face with $k$ free coordinates
the projected gradient in those coordinates and one further coordinate
is Lipschitz. Its image in dimension $k+1$ has measure zero by covering
the face by $O(\delta^{-k})$ cubes of diameter $O(\delta)$. Taking
products with the remaining tilt coordinates preserves nullity. The
finite list of exclusions is compatible with the countable genericity
conditions for local minima and the small positive open range of
tilts. At a critical point the free derivatives vanish, so the weak
endpoint signs must be strict. Distinct local minimum heights imply
strict local minimality because a nearby equal-height point in the
minimizing neighborhood would be another local minimum.

**Slice convexity.** At the designated state, adding mass on a second
staying action of $i$ still keeps every supported combination inside.
The expected successor-level bounds on unilateral moves persist with
slack under this small change. The centered indicator has positive
variance. Player $i$ may change its distribution arbitrarily among
the supported actions, but both continuations have the same own cap
when $v_i=0$. A different player cannot condition a current action on
the draw, so its conditional mean remains zero given that player's
supported action. A successor state or a subsequent timeout can depend
on the draw. The continuation bound holds separately at every successor
for the corresponding branch. A timeout pays the current level, and
an unsupported move is priced before conditioning on the simultaneous
opponents. Thus neither dependence invalidates the estimate. On
prescription the cutoff errors vanish. Taking near-infima for fixed
translation and integrating yields the displayed height inequality.
Taylor expansion gives a positive semidefinite Hessian on the slice
throughout a neighborhood, including just beyond a box face where
needed.

At a lower face reset the mobile coordinate of a nearby point to its
floor. This stays in the box. Slice convexity and the first-order
inequalities bound its height below by the critical value. Restoring
the coordinate increases height locally by the strictly positive partial
derivative. The sign condition matters. For example $H(a,b)=b^2-a^2$
on $[0,1]\times[-1,1]$ has a critical point at the origin and convex
slices at fixed $a$, but no minimum there. The genericity argument
excludes exactly this flat lower derivative.

**Immobility.** If $i$ is immobile, the prescription uses its unique
staying action at every state. For a proposed minimal change by others
at state $s$, perturb the opponents independently there as in the
manuscript. Every proper subchange stays. Thus for the unique original
action the perturbed conditional payment on departure is precisely
$G_i$, even if the hazard is a product of many small probabilities.
Every other action at $s$ already had positive hazard and conditional
payment below $P_i$ by at least $\xi$. Finiteness allows a fixed small
perturbation preserving strictness. If $G_i<P_i$, every departure
under any reply has a common strict conditional gap. At $s$ every
response now has hazard bounded below by some $b>0$. A uniform chance
of hitting $s$ or exiting in a bounded block, followed by that trial,
gives a uniform positive exit chance in a block one stage longer.
The resulting finite expected duration makes both discount errors
vanish, contradicting the limiting minmax. This proof fixes the
perturbation before sending the discount to zero. An immobile player
cannot be in a minimal joint change, whose members each have an
alternative action staying on its own.

**Adjacency.** If a critical point were not a local minimum, every
staying root there would have all its lower-face players immobile.
All minimal joint and tied solo directions would then be feasible by
the previous argument, with a tied owner fixed. R's monitored estimate
excludes them. Its trial counts and discrepancy bounds are taken before
conditioning on any eventual test outcome, and the derivative precedes
any feasibility restriction on the direction.

At each root the positive solo hazards persist with strict gaps. If
a new solo hazard appeared nearby, complete it by actions in the nearby
supports. The old supports persist there, so any subset of the other
changes alone stays against the old product. A minimal change causing
departure must include the solo mover and at least one other player,
a contradiction. Thus roots are relatively open and closed on the
connected tuple. At every pure vertex any collection of individually
staying changes must stay, by the same minimality test. Transporting
each such menu across an adjacent edge in both directions makes the
menus constant throughout the component. All their combinations are
present. This proves rectangularity, contradicting the tuple hypothesis.
In particular the new lemma pertains to **ordinary** roots throughout
the price region, independent of which centers are selected.

## Contact deformation and disappearing hazards

I tested the corner case where a descent fixing one active coordinate
leaves the smaller box immediately. For $H(a,b)=a+b$ on $[-1,1]^2$
with smaller box $[0,1]^2$, the lowest contact is the origin and such
a descent need not stay in the smaller box. The manuscript avoids a
tangency assumption at this corner. Each contact supplies a short
descending segment in the full box to an endpoint with $f\le0$.
Continuity gives the same strictly negative derivative, with the
segment parametrized on $[0,1]$, from all sufficiently nearby starting
points to that fixed endpoint. Compactness gives a finite cover with a
common negative bound. A sufficiently small positive margin $\eta$
lies in this cover throughout the smaller box. From first reaching
that margin, first contact on the appended segment takes parameter
time at least $\eta/D$ by the sup norm bound. This gives the common
endpoint drop even if a different coordinate reaches contact first.

A hypothetical critical point must be a strict local minimum away
from contact. A small relative sphere gives a strict gap to the infimum
of path maxima. At the infimum level there is at most one critical point
in the smaller box, also a strict local minimum. Near-optimal paths
cannot cross its sufficiently small relative sphere, whose minimum
height strictly exceeds the infimum. Removing a smaller open ball
therefore leaves a compact level set containing all possible limiting
near-level points of these paths. Its points have feasible strict
descent in the full box. The weighted endpoint construction in A
gives a common short feasible deformation. Both the displacement and
the strict derivative bound scale with the total weight of the nonzero
directions. The endpoint height gaps allow the descent neighborhoods
to miss both path endpoints. Compactness now gives a uniform drop
where needed and no increase elsewhere. The deformed path still joins
the starting point to contact. If it leaves the smaller box it already
passed contact, so truncation at the first such point contradicts the
infimum. I found no need for a deformation preserving the smaller box.

For the limiting thresholds in the application, a positive denominator
at the limiting product persists. Thus every price in $R$ supports
that same ordinary root. The tuple is closed even if the support
shrinks. A protected root must have some threshold at least $P_i-\rho$
under failure, so $J$ is nonempty. For an active index use its actual
approximating threshold and set each other coordinate to the maximum
of its proposed value and the approximating threshold. These prices
belong to $K$ and converge. The conditional exit vectors have a
subsequential limit. The derivative bound is uniform after taking
the derivative separately for each exit, even when the hazards go to
zero. Each other binding lower coordinate eventually triggers protection
since $\rho<\xi$. This yields the required feasible direction with
the active coordinate fixed, without requiring continuity of the
conditional vector at zero hazard.

## Remaining proof interfaces

I checked that J's maximal-rectangle test was used to obtain convexity
at protected staying roots and for their closure. Both uses are
replaced by the argument just reviewed. Its comparison lemma uses
the flow polytope, uniform excursion tails and independent substitutions.
In its separation argument the baseline term alone is compared at
$P_i-\rho$ after expanding the single-change terms at the limiting
level. This preserves the sign after scaling. Exact staying roots
are ordinary roots by projection onto the zero-hazard actions. For
low solo thresholds the comparison arrays must themselves have zero
departure and positive visits at all states. Their constraints give
the required protection. At vanishing positive departures, minimal
changes supply the derivative inequality. Comparison to the exact
center at every state iterates to stopping without additive loss.
At binding lower coordinates the excess at the actual return payment
dominates the nonnegative excess at $P_i-\rho$. Thus division by the
departure probability is legitimate at arbitrarily small scales.

The new exclusion completes the compact exceptional set. Away from
it, exact centers give a positive departure gap for large regularization
orders on the nonrectangular tuples. Fixing each such order before the
continuous approximation transfers the gap, including for limits with
empty occupation rows. On rectangular tuples M's selections, fixed
centers, convexity for simultaneous choices and local degree one
remain local to their respective faces. Unilateral moves outside such
a rectangle have positive hazard by adjacency regardless of other
components. The clipped endpoint homotopies in A use the uniformly
vanishing corrections. Only strict fixed products contribute to
diagonal degree at minima. Positive departure outputs on the high arcs
are below the lower level by the gap and the height inequality for
ordinary limiting roots. Consequently A's degree subtraction and
persistence apply. At a level containing the whole box, total degree
one forces a fixed product strict even at a floor where its threshold
is at least $P_i$. This is the contradiction claimed.

I found no remaining strategic premise to supply in the stated class.
With nesting, a smaller closed choice set could avoid the perturbed
state indefinitely. The immobility and excursion arguments would then
both need further work.
