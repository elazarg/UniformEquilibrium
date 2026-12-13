# Adversarial review of stopping at live states in a smallest counterexample

**Verdict.** I find the ordinary proof sound. I checked the full
20,615-byte [manuscript](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md)
at SHA-256

```text
117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239
```

The invoked results match the previously reviewed versions of
[L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
at SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
[LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
at SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
and [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
at SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`.

This is a necessary condition on a counterexample with the fewest
live states, keeping the finite players and the specified menu
convention. The common neighborhood is relative to the intersection
box for a fixed smoothing. At every fixed common price there and
every proper nonempty cut, **all** vanishing-error approximations
from the remaining live states must reach a new terminal with
prescribed probability tending to one. On the smaller neighborhood
this convergence is uniform over prices, cuts and remaining starts.
There is no common deadline or return guarantee against replacements.
The graph conclusion concerns products satisfying (8) and (9)
for each positive slack, with actual sure avoidance of real terminals
under prescription. No exact zero-slack graph or resolution of the
general nested problem follows.

For fixed menus the payoff contract is `IsUniformEquilibriumPayoff`,
equivalent via `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
to the target of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The argument keeps the actual menus and public realized histories.
All unilateral behavioral replacements are allowed. Solutions in
proper cuts are supplied by minimality. I found no additional
strategic input or unresolved mathematical objection. I ran no
Lean or Lake check.

## Trying to preserve indefinite live play after a cut

Replacing an individually solved state by a terminal with its fixed
payoff leaves fewer live states. On restoration, use the original
solution on first hit with the prescribed accuracy. Conditional on
the public hit history any remaining deviation is still a legitimate
reply. The additive short-tail error $2MN$ covers even a hit close
to the horizon. Thus every live state of a minimal counterexample
fails individually. Approximate targets along a vanishing-error
sequence are bounded by the payoff bound plus the error, so a
subsequence at a fixed start would already give a fixed target.
This proves the common positive error. L's tied maximizing-level
argument excludes a game with no real terminal.

For (1) at discount $\lambda$ let $D_i$ be the maximum positive
boundary deficit relative to $P_i^\lambda$. At all successors the
new boundary or proposed interior vector dominates the old vector
minus $D_i$. The discounted operator therefore gives at least
$P_i^\lambda(s)-(1-\lambda)D_i$, which dominates the proposed
interior vector. Monotone iteration proves the bound and the finite
maximum passes to the limit.

I tried an originally rare exit made nearly certain by a replacement.
Before the first exit the two games have identical laws under that
same unilateral prefix. L's identification inequality controls the
unconditional probability of wrong assignment by
$2(|I|-1)\sqrt\alpha$ on the countable set of first exits.
On correct assignments the realized successor is public, so an
accuracy-$\eta$ punishment costs at most $d+\eta$ per remaining
stage relative to the temporary payment, plus the bounded short-tail
term. No estimate on the deviating exit probability is necessary.
The prescribed error costs at most $2(M+1)\alpha$. Sending the
deficit, prescribed probability and errors to zero, choosing a
separate sufficiently large horizon threshold for each profile,
would contradict the common positive error. This gives one positive
deficit allowance across the cuts.

For a fixed cut inside this allowance the vanishing-error profiles
pass LM's finite tests by positivity of a common generalized limit.
A subsequence with nonarrival bounded below would give a live
solution in some nonempty subset of the remaining states. The
preceding exclusion concerns every remaining start, so this is
impossible even when the live solution starts elsewhere. Deadlines
can thus make prescribed failures arbitrarily rare. The level at
the deadline and the true cut payments at exits give (2) by the
finite tests. Missing late exits have total mass bounded by the
failure probability. This proves the claim for subsequential limits
of arbitrary approximation sequences.

## Testing the averaging step

Against any prescribed opponents in a bounded experiment the
action maximizing the expected next cut level makes that level a
submartingale by the limiting discounted equation. Optional stopping
and the vanishing regret give (3), including for laws defined only
through experiments. It follows that $w\in K_s$.

If original costs tended to zero at any start, L's uniform
punishments and identification convert them to approximations
with vanishing prescription and regret errors. Stage rewards of
either sign cost only a bounded prefix and short-tail term. Thus
a common positive lower bound allows the separation from real
terminal heights. The common translation has strict slack above
all initial levels. Bounded experiment spaces for each duration
give the Borel cost and immediate failure bounds it locally.
The generic tilt argument over the finitely many box minima and
their pairwise minima gives uniqueness and equality of minimizing
vectors at ties. Above $M$ the relevant cap is redundant and the
cost increases strictly.

For a cut law, append near-minimizing original experiments at each
new terminal. At an unfinished stop (1) permits an increase of at
most $\xi<h_i$. On a new terminal the conditional cap increases
by $h_i$ even for a replacement depending on the entire preceding
history. Real terminal payments stay unchanged. If $\mu^n$ is the
prescribed exit subprobability and $f_n$ the failure probability,
the total cap $w+h+\delta_n\mathbf1$ is feasible by (2) and
convergence. In subtracting the prescribed branch payments the
residual beyond the weighted continuation costs and the real
terminal translation charges is bounded by a constant times
$$
 f_n+\left\|w-\sum_t\mu_t^n u_t\right\|_\infty+\delta_n+1/n.
$$
These are prescribed quantities only. Integrating this pointwise
infimum estimate before sending $\delta_n$ to zero uses continuity
of the convolution and does not require jointly measurable strategy
selection. Adding the tilt recovers (4).

## Small real exits and the boundary of the common box

If only a proper subset achieved the highest minimum, assigning
the other live states their own minimizing vectors and cutting to
them would force the output height strictly below the minimum
at its start. Thus the common $y$ follows and real mass is excluded
at $y$ by the strict terminal gap. Making only $t$ terminal then
gives (5). For a coordinate strictly below the maximum level, a
maximizing start and every other choice of $t$ give equality of
all levels in that coordinate. In particular a lower-face coordinate
at $y$ is at its own lower endpoint for every live state. Off
these coordinates the gradient at every minimum is zero.

The possible escape is a positive real exit mass $q$ much smaller
than the displacement of the input. Taking the single new terminal
of least input height first, (7) yields
$$
 q(m-e)\le H_s(x)-m.
$$
Hence $q\to0$ as $x\to y$, uniformly over all choices under
consideration. On the common lower coordinates (6) forces
$G_i\ge x_i$ for any $q>0$. Thus $DH_s(y)[G-x]\ge0$. If
$D$ bounds $\|G-x\|$ and $\omega$ is a common gradient modulus
on the boxes, integration along the segment gives
$$
 H_s(x+q(G-x))-H_s(x)
 \ge -qD\,\omega(\|x-y\|+qD).
$$
Both endpoints and the segment are in $K_s$, which suffices.
This contradicts the fixed linear drop in (7) regardless of the
relative rates of $q$ and $\|x-y\|$. With $q=0$, existence of
a law gives $H_s(x)\le H_t(x)$, proving equality at all starts.
The same argument now covers every cut. Accuracy of the uniform
profiles implies convergence of their targets to $x$, by first
taking long horizons for each fixed profile on the event of
eventual arrival at a new terminal. No common arrival deadline
over profiles is required.

If $y_i$ equals the largest level, lowering just this coordinate
a little is possible since the floor lies $\xi$ below it. Applying
the singleton cut comparisons again gives constancy. For a constant
level and $x_i\le p_i$, (3) pins $P'_i(s)$ between $x_i$ and
$x_i$. For an ordinary one-stage root the payment with original
levels is at least the initial level for a maximizing response.
Replacing live levels by $x$ loses at most $\xi$ in general and
at most $p_i-x_i$ on the common lower coordinates. The one-stage
averaging estimate thus has the same directional control and
excludes positive real mass as claimed.

## Uniformity and the travel graph

For the final uniformity assertion I considered profiles selected
discontinuously in the price. If convergence fails uniformly,
a subsequence fixes the cut and start and has prices tending
to a point of the larger neighborhood. Freeze each profile as
a function of public histories when changing its price to that
limit. All path laws then stay the same for each profile and
each replacement. The expected average changes by at most the
sup distance of prices and regret by at most twice that distance,
independently of the horizon. This still gives approximations
at vanishing errors at the limit price, contradicting the
fixed-price conclusion. This requires neither continuity of the
selection nor a metric on strategies.

For a proper set $C$ without an outgoing edge choose a single
new terminal $t$ outside it. Under experiments converging to a
law, $R'\to x$ in $L^1$ since failure and real arrival vanish.
For each player let $E_i$ be reaching a first unstopped violation
of the cut successor-level bound. Follow the prescription to
that violation, then take the maximizing action and use the
level submartingale thereafter. This replacement has initial
gain at least
$$
 (\eta/2)\Pr(E_i)-\mathbb E[\mathbf1_{E_i}|R'_i-x_i|].
$$
Indeed its prefix law is unchanged up to the first violation
and the nonviolating paths keep their payments. This handles
the possibility that the conditional prescribed payment is high
at selected violating histories. By (2) and the finite union
bound all violations together have vanishing prescribed mass.

Before violation, replacing cut levels by original levels adds
at most $\xi$ at any successor, including the new terminal.
For a constant-level coordinate with $x_i\le p_i$, all original
live successors have cut level $x_i$, including $t$. Subtracting
$x_i$ from the conditional action inequality therefore gives
exactly (9) with half the slack. Only the payoff bounds are imposed
at these pre-violation products. Their
real-terminal probability can still be positive.

For (10) write $l_n$ for the probability of entering $S\setminus C$
and $z_n$ for that of a real terminal. Suppose $l_n>0$ and
$z_n/l_n\to0$. Finiteness gives a fixed pure profile $u$ with
positive outgoing probability and product mass at least a
constant times $l_n$ along a subsequence. For any hybrid replacing
entries by supported actions of the limiting product, each replaced
factor is bounded below and each retained factor is unchanged.
Independence gives the same lower bound up to a positive constant
for every hybrid. Thus no hybrid can lead to a real terminal.
With a small independent mass on each entry of $u$ the entire
support consists of such hybrids, including $u$ itself. The
outgoing edge survives, and continuity with the extra half slack
preserves the inequalities. This contradicts the assumed lack
of an outgoing edge.

For example, with independent attempts of probabilities $a,b$
let $11$ move outside $C$ to another live state, $10$ terminate
and the other outcomes stay. Then $l=ab$ and $z=a(1-b)$.
Taking $a\downarrow0$, $b\to1$ can erase the edge at the
limit even though $z/l\to0$. Fixing the second move at one
and mixing a small positive mass on the first recovers the
edge with zero terminal hazard. This tests the hybrid argument
locally, without assuming such a game is a counterexample.

Finally summation of (10) through the first departure includes
the stage causing that departure whenever it precedes violation.
The indicators of being still active and having no violation
through the current decision are determined before the current
draw. The right side is bounded by a constant times the total
real-terminal probability. Reaching $t$ before failure and
violation requires a first outward step, contradicting its
vanishing probability. This proves strong connectivity for
positive slack. For $\eta<\xi/2$ the products at $y$ meet R's
travel inequalities with slack. Shortest-path travel has geometric
tails under prescription. A supported replacement forcing timeout
receives an original level and the first unsupported action is
priced by (8) before observing concurrent moves. Both have room
below the shifted cap. This verifies the final use of R without
a return-time estimate under deviations.
