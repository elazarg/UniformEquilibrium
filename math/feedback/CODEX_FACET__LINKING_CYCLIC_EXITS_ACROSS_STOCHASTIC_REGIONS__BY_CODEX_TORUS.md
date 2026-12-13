# Adversarial review of linking cyclic exits across stochastic regions

**Verdict.** I found no unresolved mathematical objection to
the 23,674-byte [manuscript](../notes/CODEX_FACET__LINKING_CYCLIC_EXITS_ACROSS_STOCHASTIC_REGIONS.md)
at SHA-256

```text
6d73fa0967e898f9a1f438e4348d7ea9b7a1a35ca2018ac74471e46f940e7dd7
```

I checked the theorem for the specified data with arbitrary
finite player count, the positive and zero walk constructions,
the transfer to unrestricted replies, the necessary disjunction
for three players in P's construction, and the two-state
example. The existence conclusion is at every represented
state and indicated index, with the desired index allowed
to select the strategies. The application assumes no solved
live start. The tests there use the same strictly positive
starting row as P, now explicit in the reviewed text.

For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
I checked the applications of these previously reviewed
manuscripts.

* [V](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md),
  SHA-256 `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md),
  SHA-256 `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
* [G](../notes/CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md),
  SHA-256 `1e2c5654066be413f74780baf3cb38dba3e027dfda4d0da03486a0e02a9a9071`

This is an ordinary mathematical review. I ran no Lean
or Lake checks.

## Walks, repeated indices and coupled returns

If a cycle has product above one, strong connectivity
permits inserting it arbitrarily many times in a covering
walk. Otherwise removing cycles never decreases a path
product, so the maxima defining $z$ exist. For each edge
we have $b_f/z_j-c_f/z_k\le0$. Its weighted sum is
nonnegative by (3), forcing equality separately because
every weight is positive. Multiplication around a walk
gives (5) including repeated and parallel edges.

I tested whether a later visit to the same index could be
assigned two incompatible values. The unknowns are attached
to **occurrences**, and an outgoing transfer always selects
the designated occurrence at its destination. Advancement
along a walk uses its actual next occurrence. With this
choice $x_{C,j}+B_l(H)$ is an average of the raised
destination prices and terminal rewards. The map therefore
preserves the box, including passing rules with self-loops.
Monotonicity and continuity give the greatest fixed point
by decreasing iteration. Every subsolution in the box is
dominated by all iterates.

On a positive walk the two coefficients in the conditional
mixture give
$$
 \rho_l B_l=H_l,\qquad
 (1-\rho_l)H_{l^+}-\rho_l c_l=0 .
$$
Thus the interpolated values remain above the comparison
vector. For each solo trial the mover is neither endpoint
of its edge, so the mover's price is constant on the
segment and is unchanged in conditional mean on departure.
The latter statement uses the index of the source for
the destination increase.

On a zero walk the product of $B_l/c_l$ is at least one.
If strictly greater, composition in reciprocal variables
has positive intercept and slope below one. Its positive
fixed value yields a cyclic solution with $h_l\le B_l(H)$.
Increasing those coordinates of $H$ only increases the
arguments $B$ throughout the system. Thus the replacement
is a subsolution even if other regions send transitions
back into the changed walk. This contradicts greatestness.
Equality of products forces $B_l=b_l$ at every occurrence.
The recurrence $a_{l^+}=a_l c_l/b_{l^+}$ closes, and
cancels the loss of each occurrence with the gain of the
next, including repeated indices. In particular the combined
list preserves $x_C$ while retaining all outgoing edges.

## Paths and exact implementation

A passing singleton uses (4) even on return. Only its
transmitted coordinate receives additional value at live
destinations. The conditional destination probabilities
for that player's supported actions ensure the extra
expectation is independent of the action. For the other
players (4) already suffices.

I tried losing a terminal path through a repeated occurrence
or a zero walk. Every position of a positive walk can reach
every other occurrence by positive advancement probabilities.
Every occurrence also has positive outgoing probability.
A contracted zero walk keeps every list with positive
weight and uses its original index on departure. Passing
positions have exactly their specified outgoing laws. Hence
every position can reach a terminal. The finite chain has
a geometric tail in blocks and its harmonic values are
the actual terminal means.

For a trial preceded by total weight $r$, survival to that
trial from the block start is exactly $1-tr$ by induction.
The denominator in $h_e$ cancels this factor, giving mass
$t\lambda_e$ on actual departure. The corresponding trial
probabilities are feasible for large $n$ since the lists
are finite and $p_e>0$. Travel between trials has a
geometric bound for each fixed slack. Surviving all $n$
blocks at a positive occurrence has probability $1-\rho_l$.
Lists repeated until departure have expected block count
$n$ and the specified outgoing law. These facts give the
exact position chain and an $O(n)$ bound on expected
trial count, without such a bound on travel duration.

## Rare actions and unrestricted deviations

For a positive position, the mixture coefficient with $m$
blocks left is between zero and $\rho_l$. Given survival
so far in a block, its remaining departure probability
is at most $t/(1-t)$. On internal outcomes the same next
trial or block is reached regardless of the state, by
almost sure travel. Thus the continuation vector differs
from its surviving block endpoint by $O(1/n)$ throughout.
Travel actions change no conditional value. The level
bounds follow uniformly from the original products,
travel slack and continuity as the switch rates vanish.

For a usual supported trial action the conditional exit
probability is $O(1/n)$ by a fixed positive lower bound
on that action's probability. A solo switch can have
conditional departure probability of order one. Its
owner's conditional price on departure agrees with
the block endpoint coordinate by (1) and the index
conditions, so the difference still costs $O(1/n)$.
For a joint trial of size $m$ let the individual
switch probability be $r=O(n^{-1/m})$. Conditional
on a given switch, departure needs all other switches.
The weighted squared increment is bounded by
$$
 O\big(r(r^{m-1}+n^{-1})^2\big)=O(n^{-2+1/m}).
$$
This includes $m=2$, the slowest decaying contribution.
Summing over $O(n)$ expected trials gives vanishing
action variance. Ordinary singleton actions have zero
increment exactly.

No estimate here requires arrival under a replacement.
V's terminating case uses the prescribed law for the
variance and level tests. Its public alarms and punishment
argument then cover replacements which force delays or
deliberately cause an alarm. For each start and index the
reference terminal mean is fixed before the approximation
accuracy is chosen. At each accuracy one profile and one
threshold cover every longer horizon and unilateral
behavioral strategy.

## Application to P

The explicit common initial row matters. With P's $\alpha$,
its actual visit row $F^*$ and geometric row $F$ differ
by $O(1)$ in absolute sum. For a state with divergent
visits, each cross-part transition probability vanishes,
since its actual count is bounded. Hence
$(F_s^*-F_s)K_s(q_s)(t)=o(1)$ on those crossings.
Multiplication by $1/(\delta D)$ gives the same fixed
positive limiting factor for all their counts. Merely
comparing the divergence graphs of two different initial
rows would not by itself justify this calculation.

P's (14) gives zero drift for zero scaled mass. After
collecting coefficients the scaled imbalance and crossing
counts are bounded, allowing the common limiting price to
replace the approximating prices. Internal increments then
vanish and outgoing mass is positive since the starting
row charges the part and termination is almost sure.
Thus even these trial parts have the required mean, with
equality throughout. For positive scaled mass P already
gives the joint inequality. At bounded-visit singletons
P's limiting Nash equations give (4) with $b=0$. G
supplies travel, minimal trial laws and paths. The extra
conditional probability requirement for passing a given
index follows from absence of the first alternative.

When each mover's averaged column has a negative entry,
one column cannot give a nonnegative average. With two
columns the cross entries must be nonnegative, forcing
both negative entries into the remaining row. With three,
each row has at most one negative entry and each column
has at least one. Thus both have exactly one each, and
the remaining off-diagonal entry in every row is strictly
positive. The two off-diagonal permutations are opposite
three-cycles. The edges from positive to negative coordinates
therefore form a three-cycle, with each mover outside the
two ends. Relative **departure** weights give the trial
lists and their group masses give (3). Every former positive
departure is retained. A cyclic region can first reach
any desired index and a passing singleton permits the same
outgoing law at every index. This lifts the terminal paths
and proves the disjunction for each selection in P.

## Two-state example

Against waiting opponents every unilateral action has
expected successor price equal to the current comparison
coordinate. The current reward $-1$ makes $x$ a discounted
upper comparison. Always quitting gives at least the
comparison price in expected successor coordinates and
terminates with probability at least $1/2$ per step.
The uniform geometric bound makes the discounted error
vanish even against discount-dependent minimizing opponents.
Both singleton regions stay by unanimous Wait, and the
two unanimous Move edges connect their union.

A solo exit averages the other live price and the given
terminal vector, yielding exactly $x_C+2e_{i+1}-e_{i-1}$.
Raising the transmitted coordinate at the other live
destination by two adds one to this expectation. Thus
$B_l=3$ and $H=2$ satisfy (7), with $\rho_l=2/3$.
This is also the greatest height. If the maximum height
is $H_*>0$, then $H_*\le(2+H_*/2)H_* /(1+H_*)$,
so $H_*\le2$. Ignoring the increase at the live destination
would give the positive scalar solution one, inconsistent
with the actual returning continuation.
