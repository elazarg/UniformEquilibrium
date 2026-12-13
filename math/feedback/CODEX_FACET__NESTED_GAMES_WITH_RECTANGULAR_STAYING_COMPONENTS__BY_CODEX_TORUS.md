# Adversarial review of nested games with rectangular staying components

**Verdict.** I find the ordinary proof sound. I checked the full
14,245-byte [manuscript](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md)
at SHA-256

```text
d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31
```

I verified the corrected attribution in the boundary example and
checked the mathematical dependencies against these reviewed versions.

* [A](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md),
  SHA-256 `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`

Arbitrary nesting is allowed under common limiting levels on the
live set, strong connectivity of the permitted travel graph at
every positive slack, and rectangular unilateral components of
pure profiles staying in the **whole** live set at each state.
No bound on discounted spread or extra strategic witness is
assumed. The result gives one fixed target over live starts,
with a profile and threshold for each accuracy covering every
longer expected average and every unilateral behavioral replacement.
For fixed menus this matches `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for the specified cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The proof uses the actual menus. I found no unresolved mathematical
objection. I did no Lean or Lake check.

## Scale comparison

The discounted inequality (2) is exact. Subtract the value $v$,
use the live value differences in $b^d(t)-b^d(s)$, and divide by
$1-d$. Common limiting levels imply $dF_d\to0$ over the finite
table even with unbounded $F_d$. In the limiting equation the
live successor differences disappear, giving a pure reply with
$D_{p_i}\ge0$ against every product.

I tried to violate (1) by taking opponent probabilities tending
to zero at unrelated rates. Hold $\delta,\eta$ fixed and take
a failing $d$. For all sufficiently small auxiliary discount
weights the scalar fixed point is below $c$. Monotone contraction
therefore gives an operator value strictly below $c$ at $c$.
After division by $1-\lambda$, the resulting strict inequalities
are exactly (3). At a subsequential opponent limit $u$ every
action has $D_c\le0$. Since $D_c-D_{p_i}=h\delta\eta$, at
least one action must stay. All such actions times the pure
opponent supports form a connected staying rectangle. The entire
component containing it is a rectangle by assumption.

An outside action against pure opponents inside this component
has hazard at least the common $\kappa$ by adjacency. Thus an
outside reply has $D_{p_i}\le-\kappa\delta\eta$ at $u$.
The nonnegative limiting-level reply against $u^\lambda$ must
eventually be inside. For that reply, the probability of exactly
one outside opponent is at least $e^\lambda(1-e^\lambda)$
by independence. Consequently
$$
 \frac{e^\lambda}{\tau}\le
 \frac{2(F_d+|p_i|+\eta)}{\kappa\delta\eta}.
$$
The constants are independent of $d$ even if the limiting
component varies. If there are no outside opponents the sum
is zero. Taking $\lambda$ to zero at this **fixed** $d$
makes $(e^\lambda)^2/\tau$ negligible. On no outside change
the hazard vanishes exactly. Conditional on one specified
change the other inside laws converge to their marginals at
$u$. This proves (4) simultaneously for all inside replies.

For the reconstruction at discount $d$, $kB=O(kF_d)=o(1)$
makes the proposed substitutions valid. An outside reply still
has strictly negative excess because $v-c\ge\delta\eta/2$,
the old hazard is at least $\kappa$, and the perturbations cost
$O(kB+kF_d)$. For an inside reply each first-order substitution
has the same hazard lower bound. Replacing its $D_v$ by $D_c$
therefore saves at least $kB\kappa\delta\eta/2$ in total.
The multiple-change error, the corrections to exactly-one
probabilities and the shift of the adjusted reward are together
bounded by
$$
 C kB(kB+kF_d).
$$
When $B=0$ this vanishes identically. Otherwise it is absorbed by
the strict saving for all small $d$. This handles even $F_d$
of size $d^{-3/4}$, where a naive quadratic error could be
larger than $k$. The remaining term $k(p_i-v-\eta)$ is strictly
negative. No rate of convergence of $v$ to $p_i$ is needed.
All replies now contradict (2). The proof takes the auxiliary
discount limit before moving along the allegedly failing $d$'s,
then chooses the diagonal across $\delta,\eta$ only after (1).

## Separation and the choice of a state

The image of admissible products with their state labels is
compact, and so is its finite-dimensional convex hull. A balanced
point with nonnegative reward excess has a finite representation.
In its occupation polytope each extreme point with $k$ occupied
states sends its positive entries only to those states. Restricted
balance gives at most $k-1$ independent equations plus normalization.
Thus at most $k$ entries are positive, and one product per occupied
state results. Multiple recurrent classes split the point. This
is exactly the hull needed by L's time-sharing implementation,
using the positive-slack graph for travel.

If the intersection is empty, strong separation from the closed
orthant times zero gives nonnegative reward weights with a strict
gap. Bounded rewards permit a small positive perturbation of every
weight while retaining a gap. The empty-hull case is vacuous.
Compactness of the staying sets and continuity of $Q$ imply
the relaxed bound, since a sequence violating it at shrinking
slack would converge along a subsequence to an admissible violation.

The sign of the state potential is important. At a maximizing
state for $l\cdot b^d-z$, every live successor satisfies
$l\cdot(b^d(t)-b^d(s))\le z(t)-z(s)$. Therefore (6) holds
without an error for every staying product at that state.
Finiteness gives a common state on a subsequence. A uniform
upper bound on the scalar product alone could hide a large
positive coordinate offset by a negative one. But the live
alternative gives $m_{n,i}-p_i\ge-\eta_n$ separately, so
$$
 m_{n,i}-p_i\le
 \big(C_0+\eta_n\sum_{j\ne i}l_j\big)/l_i .
$$
This bounds the **mixture** means, which suffices because each
used product has its own incentive bound relative to the same
$w_n$. Replacing the auxiliary level by $p_i$ costs at most
$\delta_n\eta_n$ on live successors. Hence every used product
enters the relaxed separating inequality. Averaging now gives
the incompatible lower bound tending to zero and upper bound
$-\gamma/2$. No joint lottery is required.

## Unbounded auxiliary rewards and travel

A's alternatives use F and LM separately at each index. Each
auxiliary table is finite with finite rewards, so there is no
need for bounds uniform in the index to obtain these alternatives.
In the finite-experiment case, choose the prescribed failure mass
small relative to $1+\|\widehat P\|_\infty$ as in the proof.
A coupled timeout changes the simulated payment by at most
$2(M+\|\widehat P\|_\infty)$, so its total probability can
also be taken below $1/[n(1+M+\|\widehat P\|_\infty)]$.
The number of trips is bounded after the experiment is fixed.
The resulting prescribed means are bounded since actual terminal
rewards are uniformly bounded.

Under an adaptive replacement the failure and timeout
probabilities need not be small. A's backward induction gives
a best stopped reply value of at least $\widehat P_i$ at
every simulated live history, including null histories. A first
unsupported travel action is priced before the simultaneous
opponents and transition, and a timeout pays $p_i$. They are
covered by the same continuation cap plus the travel slack
and $\delta_n\eta_n$. Supported trip moves preserve the
simulated history. At each simulated stage, conditioning on
any extra travel observations still leaves the specified
auxiliary opponent law. Maximization propagates a single error
through all stages. The actual bounded calendar duration and
L's identification and uniform punishments convert these
stopped estimates to the required expected averages. The
finite common live start set allows a single threshold.

## Exact checks of strictness

In the missing-corner game the limiting levels are $(1,0)$
and Wait against R and Return at the other state give the
permitted edges. At a fixed positive R-probability $q$ the
limiting pure stationary values in the auxiliary game at $s$
are $1-\delta+\delta q B$ and $-1$ for bias difference
$B=b_1(t)-b_1(s)$. Taking $q$ down to zero after the discount
limit gives the upper bound $1-\delta$ even for a different
finite $B$ at each scale. This confirms the corrected citation
to the [written review of A](CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES__BY_CODEX_MERIDIAN.md).

In the changed game Try against L pays a terminal one, exactly
the original discounted continuation value at $t$. The two
successor expectations at $s$ still intersect at
$q=D/(2+D)$. Thus $1-D=(1-d)(2-D)/(2+D)$ and
$D^2+dD=2d$. The spread is asymptotic to $\sqrt{2d}$.
The staying profiles at $s$ are Wait times either opponent
move, and all profiles stay at $t$. Both components are
rectangles, travel still works at zero slack, and singletons
are end components inside the full live set.

Now $q=\delta$ gives limiting pure stationary values
$1-\delta+\delta^2 B$ and $1-2\delta$. For every fixed finite
$B$ their maximum is at most $1-\delta/2$ at sufficiently
small positive scales, ruling out A's alternative test as
well. As an independent check, for $B>0$ the exact auxiliary
limit in this changed game is
$$
 \min_{q\in[0,1]}\max(1-\delta+\delta qB,1-2q)
 =1-\frac{2\delta}{2+\delta B}.
$$
The discounted stationary values converge uniformly in $q$
because Wait always returns and Try now always terminates.
The growing bias $(1-d)D/d$ therefore restores the desired
level at each fixed scale. This exhibits genuine enlargement
relative to both tests of A. The example also has a direct
solution, as stated. The theorem gives no conclusion when
the common-level, travel or rectangularity hypothesis fails.
