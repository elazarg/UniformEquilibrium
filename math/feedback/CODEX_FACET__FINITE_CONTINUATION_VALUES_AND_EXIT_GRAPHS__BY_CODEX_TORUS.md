# Adversarial review of finite continuation values and exit graphs

**Verdict.** I found no unresolved mathematical objection to the
31,314-byte [manuscript](../notes/CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md)
at SHA-256

```text
1e2c5654066be413f74780baf3cb38dba3e027dfda4d0da03486a0e02a9a9071
```

I checked both directions for a fixed live start, target and
nonempty finite set of vectors, the assertion with an unspecified
finite set and bounded public memory, the application to P, and
the maximizing payoffs and rigidity assertion in the four-player
example. Concentration concerns the maximum error on a random
play. The memory bound is for the reference prescriptions.
The conclusion allows arbitrary behavioral replies and the
implementations may use additional memory.

I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean or
Lake checks. I checked the uses of the following previously
reviewed manuscripts.

* [V](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md),
  SHA-256 `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md),
  SHA-256 `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`

## Testing implementation of the graph

For each fixed slack a positive edge decreasing distance at
each nontarget gives a positive lower bound on following a
finite path in a block. Arbitrarily slow travel is harmless.
For the first rule the attempt always uses the same mode
and law after travel. For the list rule the departure chance
at a reached trial is exactly $b_e^{|B_e|}p_e=\tau\lambda_e$.
The probability of leaving at that trial during a cycle
multiplies this by the preceding survival factors. Their
product is $1+O(\tau)$ uniformly in the starting position.
Thus repetition gives weights $\lambda_e+O(\tau)$ and
retains each required positive edge. No travel instruction
needs a random variable shared in advance.

Entry resets the list position and travel always reaches
the chosen trial. Hence the departure law starting a fresh
region is independent of its entry mode. The limiting region
chain is transient by the finite path condition. The inverse
matrix calculation therefore gives the assigned values
also from arbitrary intermediate modes, using the respective
first-departure law. There are boundedly many such modes,
since the travel destination is fixed by the list position.

I tried conditioning on a very rare designated action.
Given one switch in a joint trial the other switches
remain independent, so the probability of completing
the full set vanishes. With a lone switch the limiting
conditional mean is correct by (3), including the
nondeparting outcomes. Ordinary actions in a trial
stay inside in the limit, and (2) covers all supported
actions of the first rule. Every travel outcome stays
inside. Thus the **maximum** absolute conditional
increment vanishes. Even with many visits, the anchored
absolute-value submartingale for each memory mode bounds
the total expected projected absolute variation by $2ML$.
Multiplying by that maximum proves (6).

V's terminating implementation couples through the first
alarm or deadline. If the probability of an intervention
before arrival is $a$, the probability that its conditional
probability ever exceeds $\xi$ is at most $a/\xi$ under
the reference law. On coupled histories before interruption
the conditional terminal values differ by at most $2M\xi$
outside this event, with zero on nonarrival. Adding the
exceptional interruption probability proves concentration
even for the resulting approximations. V supplies a fixed
target before accuracy, with one horizon threshold and
profile for all longer horizons and replacements.

For arbitrary bounded-memory references, total variation
forces approximating nonarrival to vanish. For each such
approximation the limit superior of the average-payoff
discrepancy from its zero-extended terminal mean is at most
$M$ times its nonarrival probability by bounded convergence
on arrival. Hence the almost surely terminating reference
means converge to the same target. Relabeling the bounded
memory states and passing to a subsequence gives finitely
many limiting reference mode values. Necessity in V and
its coupled construction apply, giving the claimed converse
without requiring the initially supplied approximations to
use bounded memory.

## Stopping and counting arbitrary histories

The difference between the generalized continuation and
the zero-extended terminal mean is a martingale bounded by
$M$ times conditional nonarrival. The latter probability
is a bounded martingale. Maximal probability control yields
(7), and the squared terminal discrepancy bound at every
finite date gives the projected energy bound by telescoping
and conditional Jensen. This proves (6). A diagonal choice
of slack makes all three kinds of marks rare, including the
action tests with cost $\sum_i A_i/\epsilon_n^2$.

I tried placing most of the expected visit count on a
vanishingly rare branch. Discarding by **hit probability**
and stopping at first entry makes the additional cemetery
probability vanish regardless of visits after that entry.
The probability of hitting any retained label loses at
most this same amount. Finiteness and convergence at the
root force the initial label to be $(o,v)$ eventually.

The original martingale still governs every step begun
at a surviving label. Its squared increments bound the
expected number of transitions between distinct vector
labels, by their fixed separation for small enough errors.
Divergent edges are internal to strongly connected components
by the absolute imbalance bound of one on every set. Each
nonempty union of regions has strictly positive limiting
outflow since a hit forces eventual departure and cemetery
has vanishing mass. Thus the positive limiting crossing
graph has a terminal path from every region.

For an individual divergent edge there are only finitely
many successor maps and pure witnesses. The normalized
occurrence measures permit localization near a support
point of their weak limit. For each fixed radius the mass
there has positive lower limit, so radii may shrink slowly
enough to retain divergent counts. Replacing coordinates
of the witness by limiting support actions preserves a
fixed fraction of those counts. With the map held fixed,
any positive probability of leaving the region on a
hybrid would contradict bounded crossing counts. This
justifies the common map and the travel mixtures even
when the original witness vanishes in the limiting product.

## Extracting departures

A stretch starts inside the region and includes its last
outgoing step. Its telescoped original values cost at
most $2\epsilon_n$ in endpoint replacements away from
cemetery. The expected number of stretches is bounded by
the crossing count, and the cemetery is visited at most
once. The zero expected increment uses the original value
also on the triggering step, since inclusion of a step
is decided before that draw. This gives (8) without a
bound on internal duration.

The sum of the departure weights times $k_h/\rho_h$
is the cemetery probability. Removing large ratios and
then taking a finite convex representation leaves only
sequences with $k_n=o(\rho_n)$. Zero limiting weights
can be dropped. With a fixed map and convergent products
the departure probabilities converge. When the limit is
positive, every limiting supported action has probability
bounded below, so its own increment is unmarked eventually
and its conditional cemetery probability vanishes. This
gives (2) and mean $w_C$ for each such law separately.

In the vanishing case I tested arbitrary relative rates
of outside actions. A group of positive conditional weight
on departure has occurrence probability at least a positive
multiple of $\rho_n$. Within it every combination of the
remaining supported actions has conditional probability
bounded below. A fixed positive cemetery outcome there
would therefore contradict $k_n=o(\rho_n)$. The group
has a positive limiting departure hazard. Any proper
subchange with a departing outcome would give a group
with occurrence probability larger by a diverging factor
and conditional departure hazard bounded below, impossible
given total probability $\rho_n$. For a solo change its own
marginal is at least a positive multiple of $\rho_n$.
Marking it would send that whole mass to the cemetery,
including on a terminal transition. Hence the increment
vanishes and the conditional cemetery probability tends
to zero. Removing the common internal value gives (3).

If a first-kind law carries the designated edge to $b$,
it already preserves the mean. Otherwise discarding all
first-kind laws and renormalizing keeps the mean and a
positive mass at $b$. Preserving both quantities requires
at most $|I|+2$ trials by Carathéodory. The choices preserve
a path by strict decrease of the old distance, despite
possible changes in all other edges.

## Application to P

With actual visits from a strictly positive initial row,
the expected number of exits from any singleton is at
least its initial mass. At bounded visits this gives
positive limiting departure probability. At a state with
divergent visits every fixed positive limiting edge is
internal, and the vanishing-departure argument identifies
the minimal switch laws. The unconditional actual terminal
mean martingale is constant in the limit on each part by
bounded squared variation. Telescoping its increments on
stretches gives the harmonic regional equations including
parts of zero scaled duration. No solo equality for the
actual terminal means follows merely from P.

Under the proposed new choices the required solo equalities
are imposed directly. The old travel and trial bounds are
available since $w_C\ge x_C$ on the divergent parts.
Bounded states have their own new first-kind tests. A
closed nonempty selection therefore gives a solution at a
retained state, contradicting failure at every live start.
Keeping just the first solo trial of the two-player example
indeed gives its mover zero and the other player one, with
no claim of proximity to the equal-rate law.

## Triangle and rigidity

Against all opponents waiting, immediate quitting gives
$-d$ and waiting at continuation $-d$ would give
$-d-(1-d)d$. Quitting guarantees at least $-d$ for
every player. The first three solo vectors each sum
to one. The live sum is $-3$ and other terminal sums
are zero. The proposed blocks have survival $1/2$,
and $(R_3+e_2)/2=e_1$ with the two cyclic identities.
With $m$ steps left in that block the point is
$(1-2^{-m/n})R_3+2^{-m/n}e_2$. The active coordinate
is zero and supported own-action increments vanish.
The one-stage tests cost at most twice the stage hazard.
The same reasoning supplies the two other sides.

For any maximizing sequence the shortfall of the eventual
sum from one is the probability of an unwanted terminal
plus four times nonarrival. Both vanish. On the survival
clock up to $L$ each pre-action history has probability
at least $e^{-L}$. Thus the level tests and unwanted
probability bounds hold uniformly on this interval.
Player 4's quit tests the probability of another quit,
and that player's own quit probability is bounded by the
unwanted probability. This excludes any macroscopic jump.
Zero-hazard dates leave the value unchanged, and eventual
survival tending to zero guarantees coverage beyond $L$.

On positive intervals the ratio of $p_k/(1-p_k)$ to
$-\log(1-p_k)$ tends uniformly to one. The recursion
gives uniformly bounded slopes. The missing integrated
fraction is bounded by $2e^L$ times total unwanted
probability, and the integrals of $\lambda_i U_i^2$
are bounded by $2e^L A_i+o(1)$ via the own quit test
and the mesh error. Uniform convergence of subsequential
primitives passes these integrals against continuous
limits. Hence the stated differential equation and
support conditions hold almost everywhere.

An interior point would give an open interval with no
possible active coordinate. Vertex residence has measure
zero since, for example, the last two coordinates of
$R_2,R_3$ cannot average to those of $e_1$. On the
open side from $e_1$ the solution for the increasing
coordinate starting at zero is $e^t-1$. A complete
traversal therefore takes $\log 2$, and a traversal
starting at the far endpoint in the same orientation
cannot enter the side. Cyclically this excludes reversal,
vertex delays and accumulation of complete traversals in
finite time. The initial target fixes the phase and gives
uniqueness even for a start at a vertex. One period visits
points outside any fixed finite set at survival probability
bounded away from zero.

As a separate check, in a maximizing finite graph all
reachable regions would have first-three sum one and
fourth price zero, by harmonicity and terminal absorption.
The fourth player's level test would force the first three
players to wait in every first-kind product. The fourth
player quitting alone cannot preserve the sum. A unanimous
Wait with a deterministic map would have to return to the
same vector by (2), hence to the very same mode since there
is only one live state. In the trial rule the staying
product must be all Wait, so only
solo switches by the first three could contribute. Each
would require its owner's coordinate zero. With all three
coordinates nonnegative, a point on an open side would
then have to equal a single $R_i$, impossible, and no
vertex belongs to the segment of its two permitted solo
vectors. This independently excludes a maximizing finite
description. Player 4 quitting alone with perpetual waiting
by the others still gives the zero solution.
