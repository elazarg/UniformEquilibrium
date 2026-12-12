# Adversarial review of simultaneous exits and return payments

**Verdict.** I find the ordinary proof sound for the stated class.
I reviewed the full 31,271-byte [manuscript](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md)
at SHA-256

```text
0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579
```

I checked the uses of the previously reviewed proofs at these digests.

* [M](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md),
  SHA-256 `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`

The game has public states and realized actions, independent behavioral
choices, signed rewards, and no proper nesting of end components.
The test is universal over tuples of maximal staying rectangles.
Whenever one is proper in its unilateral component, the tuple must
allow a genuinely random transition on a staying profile or two
players to vary on one rectangle. The comparison lemma and the
vanishing positive hazard argument do not need that test. The
descent proof at staying roots uses it.

The targets precede the accuracy and one profile and threshold
cover all starts, longer expected averages and unilateral behavioral
replacements. For fixed menus this matches
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for the indicated subclass of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
No unsupplied strategic input or unresolved mathematical objection
remains. I did no Lean or Lake check.

## Testing the excursion comparison

The stopping time $T$ has geometric tails uniformly over policies
by the deletion argument of M. The row vector of visits before and
including the stopping stage is $e_o(I-Q)^{-1}$. Its product with
the stationary action laws gives the state-action array. Conversely,
after normalizing the nonzero rows of a flow solution and filling
the other rows arbitrarily, uniqueness of this inverse solution
recovers the array. Thus zero rows cause no spurious policies.
The same tail bound from every state bounds the inverse uniformly,
so the resolvent identity and finite polynomial transition table
give a uniform Lipschitz bound in the opponents. A fixed compact
policy domain yields compact-set continuity. In particular maxima
of the continuous linear objectives used in the proof are continuous.

Against any given stationary opponents the discounted stopped
Bellman operator dominates the discounted minmax vector when
evaluated at that vector, with its coordinate at $o$ on return.
Monotonicity and contraction give the pure stationary response used
in the proof. Passing to a subsequence of these replies for fixed
opponents gives nonnegative excursion excess at $P$, hence also at
$c=P-\rho$ because the difference is $\rho$ times the departure
probability. This justifies $B\ge0$ without a discount convergence
rate.

I tried to make the separating functional concentrate on $D$ and
let the weight on the live term vanish. In the finite-dimensional
strict separation, all weights are nonnegative by unboundedness of
the translated orthant. Some weight on the $E_l$ is necessary by
$B\ge0$. Normalizing their sum to one gives (3), including its
right-hand side $-a$. For $\theta\to\infty$ let $\tau=1/\theta$.
The choice $\lambda=\tau(\beta_0+\tau)$ is positive even when
$\beta_0=0$, has $\lambda=O(\tau)$, and implements the desired
first-order weight. Simultaneous opponent changes have probability
$O(\tau^2)$.

Pass to fixed pure replies and converging opponents and coefficients.
The limiting reply earns nonnegative excess at $P$ by geometric
tails. Its excess at $c$ is at most zero by $B\to0$. Thus it
cannot depart before return. The states reached before stopping,
including $o$, admit staying choices closed within that set.
A proper set would contain a smaller end component. Hence every
state is reached and the departure probabilities at the chosen
actions tend to zero state by state for both opponent sequences.
A bound just at $o$ would not justify replacing the occupation
array in the next step.

For the live term of (4), removing the discount and switching the
level costs at most a constant times
$$
 \lambda^2\mathbb E T^2+
 \lambda |P_i^\lambda-P|\mathbb E T=o(\tau).
$$
For the terminal term the cost of removing the discount is at most
a constant times $\lambda\mathbb E[T\mathbf1_{\rm departure}]$,
also $o(\tau)$ by the uniform second moment and vanishing departure
probability. The level here is still $P_i^\lambda$. The $O(\tau)$
change in visits multiplies $o(1)$ coefficients on every row used
by the fixed reply. In the product expansion subtracting the old
conditional departure term in each first-order change also costs
$o(\tau)$. Only the single-change terms replace the discounted
level by $P$. The unperturbed term is bounded above by $D_c$ since
$P_i^\lambda>c$ eventually. The live term becomes
$\tau\beta_0 E_0+o(\tau)$ by continuity. Dividing by $\tau$ now
contradicts (3). Replacing the level by $c$ throughout would lose
a first-order contribution.

For bounded separating coefficients the limiting opponents have
$D\le0$ for every reply. Increasing the limiting coefficient of
$D$ can only decrease the maximum, reducing this case to the
unbounded argument with a fixed positive separation. The least
tolerances are uniformly bounded and their supremum over $B\le b$
tends to zero. On each dyadic interval both proposed interpolation
endpoint values majorize the supremum at its right endpoint.
This gives a continuous majorant vanishing at zero. The resulting
array correspondence is compact convex with closed graph.

## Staying roots and disappearing hazards

The tuple partition uses entire unilateral components, not a
partition into maximal rectangles. A product support is connected
by single-coordinate changes. The finite list of tuples thus gives
disjoint compact sets, even at intersections of maximal rectangles.
On all-rectangular tuples the outside solo hazard bounds and the
fixed choices of M only involve the chosen components. They survive
additional nonrectangular components elsewhere.

At an exact staying root let $A$ be the set of actions at a state
that have zero hazard against the current opponents. All such actions
pay $x_i$ before regularization. Projecting the center onto this
simplex gives each its center mass plus
$(1-p_i(A))/|A|$. The common supported marginal is at most $x_i$.
An unsupported positive-hazard action has marginal at least its
ordinary payoff. Optimality therefore gives an ordinary staying
root. If $S_i(q)<P_i-\rho$, every departure has strictly negative
conditional excess over this level and following $q_i$ yields zero.
The comparison array must have zero departure. Every state is then
visited before return with positive probability. The center uses
only zero-hazard actions and equals $q_i$ by the projection formula.
At $B=0$ the exact exit inequalities of (1) give protection by
division by the positive visit mass and the positive hazard. The
live inequality gives the stationary mean bound since the missing
inflow at the reference state is one certain return.

For any support in a tuple with a nonrectangular component, enlarge
each local support to a maximal rectangle. At the nonrectangular
state this remains proper in its component. Thus the test supplies
the draw even if the original support is a single profile. A
centered successor indicator conditional on that entire profile
has zero conditional mean given any one player's supported move.
The two-action draw has the same property by independence. The
perturbation stays inside the rectangle. The expected successor-level
bounds use finite unconditional expectations and preserve the
translated slack by continuity even when a solo denominator
appears. Travel under the original rule works for every successor
and for the slightly varied branch caps. This gives the local
convexity around the region required in the contact argument.

A limit of protected roots can lose a high conditional threshold.
Taking the subsequence with constant $J$ retains at least one
limiting threshold at least $P_i-\rho$. Each positive-denominator
move at the limit persists, so $q$ is feasible on $R_*$. At an
active threshold of $R_*$ use the approximating thresholds there
and raise other coordinates only as needed to cover their own
approximating thresholds. This stays in the box and converges to
the given point. Compactness gives a conditional vector limit
even when the hazard goes to zero. The derivative bound passes
by continuity. Each other coordinate at its floor has thresholds
eventually strictly below $P_j-\rho$ because $\rho<\xi$.
Protection then gives feasibility. Thus a critical point must
be strict in all the retained constraints. Convexity makes it a
minimum on $R_*$ and the tilt makes it unique, since a second
minimum yields a segment of relative local minima near the first.
The lowest retained contact can be moved down while keeping the
active coordinate fixed. The segment back to the unique minimum
would cross contact at lower height. This deals also with a
retained threshold equal to the box floor.

## Positive hazards and two approximation indices

At a fixed state a nonminimal departing pattern is dominated by
a minimal positive-hazard subpattern. The same expected visit
factor multiplies both, so no ratio of visit masses at different
states enters. The additional outside factors vanish, the original
support masses tend to one, and the limiting positive hazard of
the subpattern stays bounded below. A zero limiting hazard is
eventually zero for the fixed pattern by identical finite supports
of the remaining inside laws. Each contributing singleton must
tie because marginal corrections vanish and it occurs in support.
Thus (6) applies termwise to the limiting mixture, yielding (8).

The key lower-coordinate check is exact. Equation (7) implies
the ordinary one-action payment under the root exceeds or equals
the center's one-action payment followed by the root, even after
dropping the nonnegative squared-distance gain. Iteration under
the center with the actual opponents uses only bounded payments
and the uniform tail. For $x_i^n\le c_i$ its total excess is
$D_{c_i}+(c_i-x_i^n)\Pr_{p_i,q^n_{-i}}(\mathrm{departure})\ge0$.
The root excess thus has the correct sign before division by
$d_n$, with no comparison of the two policies' hazards. This
avoids a possible loss exceeding the entire simultaneous exit
probability.

I tried allowing arbitrarily small or zero rows in the partition
construction. The exact graph is closed by the policy times row
mass identities. As $k\to\infty$, all sampled arrays with
centers tending to the same opponent rule approach that rule's
compact convex value in distance. Averaging the arrays preserves
this fact. The added entries vanish and any limiting normalized
policy agrees on the positive rows. The others are unrestricted.
Consequently at **fixed order** $n$ a limiting zero on a closed
inner neighborhood satisfies (7) exactly. Away from $Z$ exact
roots for large orders have a uniform positive gap on those
neighborhoods. Otherwise a vanishing sequence has a staying
subsequence handled by protection or a positive subsequence
covered by (8). For each such $n$ the $k$ limit gives half that
gap for all sufficiently large $k$. No simultaneous limit with
a prescribed rate for $k$ is taken. On all-rectangular tuples
M supplies the gap after removing strict fixed roots. The compact
remainder misses every staying product.

The residual corrections vanish uniformly in $k$ as $n$ grows.
Endpoint homotopies therefore compute the ordinary sublevel
degrees with clipped outputs. On A's compact high arcs, the
uniform departure gap and (5) put all positive-departure outputs
in the lower sublevel for sufficiently large $n$ and then $k$.
The gap makes these roots an open and closed selection, and
strict fixed roots have local degree one. The finitely many
endpoint conditions can be met at the same indices. The descent
deformation and contact passage have the required hypotheses,
so subtracting the strict fixed count in A's (10) transports the
remaining degree and gives persistence. At the top, total degree
one forces a fixed face strict throughout the box, contradicting
its threshold bound. No degree of a set-valued residual is used.

## Exact attempts at falsification and semantic checks

Consider the manuscript's three-player binary example with
termination exactly when players 1 and 2 both choose one. Give
the third player stage rewards $1,-1$ for A,B respectively, and
terminal rewards $-1,1$ respectively. Its discounted level is zero
for small $\lambda$. Mixing A and B equally ensures zero and the
opponents can produce hazard $\lambda/(1-\lambda)$ to make both
actions indifferent at zero. If players 1 and 2 each attempt with
probability $h$, and the third chooses B with probability $p$, then
$$
 D=h^2(2p-1+\rho),\qquad B=(1+\rho)h^2,\qquad E_0=1-2p.
$$
For every $h>0$ exact comparison requires $p\ge(1-\rho)/2$,
while at $h=0$ even $p=0$ satisfies all constraints since neither
opponent can exit alone. At the lower box coordinate the minimal
allowed probability gives excess $h^2(\xi-\rho)>0$. This tests
why one cannot rely on selecting an arbitrary limiting policy
at the zero-hazard profile.

For a separate disappearing-threshold example use zero live
rewards and terminal payments $(1,1,-1)$ in the same geometry.
The levels are $(0,0,-1)$. Let player 1 stay at zero and player 2
attempt with probability $h>0$. These are protected staying roots
at $x=(1,0,-1)$ with first threshold one. At $h=0$ that threshold
is absent. The retained constraint in $R_*$ still gives contact
at one. Both examples have intersecting maximal staying rectangles
and lie outside M's rectangular-component assumption. In the
two-player missing-corner example neither rectangle supplies the
draw, so the theorem does not treat that case by this argument.

Finally the region and stopping bounds of M use absence of nesting,
independently of rectangularity. Against a replacement forcing a
deadline, the experiment prices failure at the actual state level.
The public identification inequality is unconditional and L gives
the individual continuation punishments. For joint changes in (6),
minimality places all changed actions outside the original supports.
R's count checks bound the number of tested attempts under adaptive
replies. Departure takes precedence over a count trigger, and
the conditional excess is summed over reached trials before any
conditioning on later test outcomes. The translated slack covers
interruptions and unauthorized moves. The argument uses bounded
artificial payments and finite prefix errors even for signed
stage rewards. If all protective triggers hold, average testing
and state-specific punishment instead implement the stationary
mean directly. I found no dependence on a public lottery or on
an unproved strategy-class restriction.
