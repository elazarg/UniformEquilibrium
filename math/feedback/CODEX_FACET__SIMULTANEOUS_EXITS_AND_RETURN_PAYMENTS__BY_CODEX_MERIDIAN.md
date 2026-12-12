# Independent review of simultaneous exits and return payments

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md)
at SHA-256 `0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`.
I checked the whole manuscript, including the excursion comparison,
separation estimates, closure at disappearing hazards, feasible descent,
the two approximation indices and degree transport. I used the following
previously reviewed proofs and checked the hypotheses of their uses here.

* [M](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md),
  `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`,
  for regions, stopping, state levels and rectangular tuples.
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
  for local convexity and the sublevel degree proof.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for experiments, travel and the monitored derivative for minimal exits.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for discounted limits, uniform punishments and alarm implementation.

The result assumes finite games with public states and realized actions,
independent behavioral choices, arbitrary signed rewards and no nested
live end components. In each end component **every** tuple of maximal
staying rectangles having some proper rectangle in its adjacency component
must provide either a random successor at a pure profile or two players
with choices on one rectangle. The theorem fixes one vector per state
before accuracy. One profile and threshold per accuracy work at every
longer horizon against all unilateral behavioral replacements, jointly
for all initial states. The fixed-menu comparison is to
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean check.

## Excursion comparison

The region truncation of M uses only the uniform expected switch count
and bounded payments. Restoring downstream play at the first exit gives
the same conditional short-tail bounds for any replacement. Absence of
nesting gives the uniform geometric tail to return or departure, and
an excursion with zero departure under a stationary rule must stay
at every state. Indeed the set reached before return, including the
reference state, would otherwise have a closed choice of profiles on
a proper subset, containing a smaller end component. These arguments
need no rectangularity.

The nonstopping transition matrix has a uniformly bounded fundamental
matrix by the duration bound from every state. Normalizing any array
satisfying the flow equations gives that array back by uniqueness of
the flow, including with arbitrary actions assigned on empty rows.
The resolvent identity gives the uniform Lipschitz estimate for a
fixed policy. Compact policy space and joint continuity give continuity
of the feasible array sets and of the maximum defining $B$.
For fixed opponents the discounted Bellman lower bound iterates until
stopping at the discounted return price. A pure stationary optimizer
exists, and uniform tails permit passing to a limiting reply. The
excursion excess at $P$ is nonnegative. Replacing $P$ by $c=P-\rho$
in the excess adds $\rho$ times departure probability, proving $B\ge0$.

I checked the scaling in the separation argument as follows.

* The image of the flow polytope under $(D,E)$ is compact and convex.
  Separation from the translated upper orthant gives nonnegative
  coefficients. The $E$ coefficients have positive sum because
  $D\ge0$ is achievable. Normalizing gives precisely (3).
* For unbounded multipliers, $\lambda=\tau(\beta_0+\tau)$ is positive
  and $O(\tau)$ even when the live coefficient vanishes. The pure
  reply can be fixed on a subsequence. With $B\to0$ the limiting
  excesses satisfy $0\le D_P\le D_c\le0$, forcing zero departure.
  Thus the conditional hazards at the chosen actions tend to zero
  **at every state** for both original and perturbed opponents.
* Writing $T$ for duration, removing the discount from the stage sum
  costs $O(\lambda^2\mathbb E T^2)$ and replacing its level costs
  $O(\lambda |P_i^\lambda-P|\mathbb E T)$. Removing the discount
  from the departure payment costs at most a constant times
  $\lambda\mathbb E[T\mathbf1_{\rm departure}]$. This last expectation
  tends to zero by the second moment bound and vanishing departure.
  All three errors are $o(\tau)$.
* The visit change is $O(\tau)$ on the chosen policy. Its product
  with the vanishing conditional hazards is $o(\tau)$. Expanding
  the perturbed product then leaves the original departure term,
  the individual replacement terms and an $O(\tau^2)$ remainder.
  The subtracted original terms in the linear part vanish after
  division by $\tau$. In each individual replacement term convergence
  to $P$ suffices. Only in the original term is the one-sided bound
  $D_{P_i^\lambda}\le D_c$ used. This yields the contradiction to
  (3) with no rate assumption on discounted convergence.
* A bounded subsequence of multipliers gives a limiting bound at
  $B=0$ by compact policy continuity. Increasing the coefficient
  on the now nonpositive $D$ preserves that bound, reducing to the
  unbounded case. The least tolerance is attained by compactness.
  Its monotone supremum below each $B$ tends to zero and the indicated
  interpolation at consecutive powers of two majorizes it. Thus (2)
  has nonempty compact convex values and closed graph.

## Staying roots, protected coordinates and closure

The state-level inequality in M holds whenever the solo payments
satisfy the thresholds, even for an unsupported action with zero
hazard. The resulting travel slack and the common translated domain
permit R's monitored directional estimate at the reference state for
joint changes and tied solo changes. Minimality puts each changed action
outside the current support. R controls stopped counts and conditional
excess before conditioning on subsequent checks. Bounded signed terminal
payments are sufficient. The derivative can be evaluated before feasibility
in the box is known. Conversion of small experiment costs uses state-specific
punishments, unconditional wrong-assignment control and a bounded prefix.
If all thresholds of a protected rule are low, the stationary mean can
instead be implemented by L's realized-average tests with M's upper bounds
on all successor levels. Neither route restricts behavioral replacements.

At a staying exact root, write $A$ for the zero-hazard actions of one
player at a state. Restricting (7) to this simplex gives the center's
coordinates on $A$ plus its omitted mass divided by $|A|$. Hence the
common supported marginal is at most the return payment. A positive-hazard
action has marginal at least its ordinary payoff, proving ordinary
optimality. For $S_i<P_i-\rho$ every unilateral departure has strictly
negative excess at $c$. Staying is attainable, so $B_i=0$ and the selected
array has zero departure. All rows are then visited, the center uses
only zero-hazard actions, and the projection fixes it. The inequalities
(1) give protection after division by positive row mass and hazard.
Adding the one return to the flow equations gives stationarity of the
normalized state masses for the live mean.

A supporting rectangle can always be extended to a maximal one in
the same component. On the relevant tuples the test therefore provides
a draw arbitrarily close to the given product. For a random successor,
centering the indicator conditional on the full action profile gives
mean zero conditional on every individual supported action. For two
choosers, independence gives the same property to the product of
centered indicators. Branch caps remain valid from every successor
using travel. Taylor expansion gives convexity on a relative neighborhood
of the region above the thresholds. No public signal is being added.

I checked closure without assuming continuity of the threshold when
its denominator disappears. A positive denominator at the limit persists,
so the limiting product is a staying root everywhere on $R_*$. Coordinates
outside $J$ need only the box floors. For a contact indexed by $i\in J$
one may take the $i$th approximating coordinate equal to the actual
threshold, and each other coordinate the maximum of its proposed value
and the corresponding actual threshold. These converge to the desired
point. The maximizing conditional vectors have a convergent subsequence.
Their uniform derivative bound survives even if their hazards vanish.
Every other binding lower coordinate eventually triggers protection
since $\rho<\xi$. Thus the limit direction is feasible and keeps the
active coordinate fixed. Some limiting threshold is above its floor
by at least $\xi-\rho$. A critical point would minimize locally with
strict inequalities for the indices in $J$. Convexity and the generic
tilt give a unique minimum on $R_*$. Descending at lowest contact and
joining back to that minimum contradicts convexity. This handles
the closure of inputs as required.

## Small positive exits and continuous approximations

Splitting by outside actions relative to the limiting supports keeps
the remaining supports fixed. A zero limiting hazard in such a class
is eventually identically zero. Each nonminimal positive class loses
a vanishing product of additional outside probabilities compared with
a minimal positive subclass. The expected visit factor is common at
that state. Hence (6) averages to (8), with contributing singleton
actions tied by convergence of the regularized marginal conditions.

At a binding lower coordinate, comparison with the center in (7) has
no additive loss. Iteration under that same comparison policy up to
the return or departure is justified by the uniform tail. Lowering
the return and comparison level from $c$ to $x_i^n\le c$ adds the
nonnegative quantity $(c-x_i^n)$ times the comparison departure
probability. Thus the original excursion excess is nonnegative at
each sufficiently large order, before division by $d_n$. This
establishes feasibility at the actual joint-exit scale.

As a stress test, in the three-player binary example give player
three zero live rewards and terminal reward $+1$ or $-1$ according
as her action is one or zero. Her discounted limit is zero. If
the other two each attempt independently with probability $t$,
a policy choosing one with probability $p$ has
$D=t^2(2p-1+\rho)$ and $B=t^2(1+\rho)$. For $t>0$ the exact
comparison forces $p\ge(1-\rho)/2$. At zero attempts even $p=0$
satisfies (2). An error on the scale of $t$ would wipe out the
needed restriction. This checks why one cannot simply divide an
approximate selection error by the departure probability.

For fixed $n$, the averaged arrays plus entrywise $1/k$ have limit
points in the exact correspondence by closed graph, compactness
and convexity of its values. Normalization agrees with the limiting
array at each positive row and arbitrary zero-row policies are legal.
Thus fixed-order limiting zeros satisfy the exact relations. Away
from the compact exceptional set, exact roots on the smaller closed
neighborhoods of the nonrectangular tuples have a uniform positive
departure gap for large orders by the two preceding limit arguments.
At each such fixed order compactness transfers half the gap to all
sufficiently large $k$ depending on that order. The other tuples
use M locally and the complement of the neighborhood interiors is
compact without staying profiles.

Finally the continuous residual corrections are uniformly $O(1/n)$
in $k$. Ordinary component degrees can be recovered by homotopy at
fixed endpoints with outputs clipped to the box. At a component
minimum only the strict fixed products contribute. Along the compact
arcs away from the exceptional set, the gap and (5) for limiting
ordinary roots put all positive-departure outputs below the lower
level. The order can be chosen first and the approximation index
second. The fixed products have local degree one and the same
contact passage as in M. A's subtraction and persistence argument
therefore forces a strict fixed product on the entire box, impossible
at a player's floor. I find no unproduced strategic premise under
the stated assumptions. The binary missing corner without a second
chooser or random successor still lacks this convexity argument.
