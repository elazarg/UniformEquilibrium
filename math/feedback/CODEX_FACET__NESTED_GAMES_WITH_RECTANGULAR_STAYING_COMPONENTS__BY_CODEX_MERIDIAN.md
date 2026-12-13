# Independent review of nested games with rectangular staying components

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md)
at SHA-256 `d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31`.
I checked the hypotheses, both scale limits, separation and state
selection, implementation under arbitrary deviations and the examples.
I used the following previously reviewed arguments.

* [A](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md),
  `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`,
  for the individual auxiliary game alternatives and transfer.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for discounted limits, uniform punishment and implementation of live means.
* [The absorbing theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  and [the finite tests](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for the existence and nonarrival inputs used by A.

The result assumes a common limiting discounted minmax vector across
live states, strong connectivity from surely live products satisfying
the expected successor-level bounds for every positive slack, and
rectangularity of every unilateral adjacency component of profiles
staying in the **entire live set** at each state. It permits arbitrary
nesting, signed rewards and public realized actions and states with
independent behavioral choices. One common live target precedes accuracy.
Each accuracy has a single profile and threshold for every start, every
longer expected average and every unilateral behavioral replacement.
Terminal starts have their own payments. On fixed menus this implies
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The review concerns ordinary mathematics without a Lean check.

## The two scales

Common limiting levels imply $dF_d\to0$ by finiteness, allowing $F_d$
itself to diverge. Subtracting $v=P_i^d(s)$ in the original Bellman
equation gives (2) because the live successor differences have exactly
the factor $(1-d)/d$ in $f^d$. At the limiting level the same equation
gives a reply with $D_{p_i}\ge0$ against every product of opponents.

Fix $\delta,\eta$ first and a putative failure at a fixed original
discount $d$. For sufficiently small auxiliary discounts the scalar
fixed point lies below $c$. The contraction then sends $c$ strictly
below itself, giving (3) against one minimizing product for all replies.
Pass to a limit of these opponents as the auxiliary discount vanishes.
All $D_c$ are nonpositive there. Since
$D_c=D_{p_i}+\delta\eta h$, a reply with nonnegative $D_{p_i}$ stays.
All staying responses paired with the opposing support form a connected
rectangle, so the rectangular component includes them all. Against any
inside pure opponents an outside action of one player has hazard at
least $\kappa$ by adjacency. In particular no outside response to the
limiting opponents has nonnegative $D_{p_i}$.

By continuity the chosen nonnegative-excess reply against the
approximating opponents must be inside for small auxiliary discounts.
The probability of exactly one outside opponent is at least
$e^\lambda(1-e^\lambda)$ by independence. This gives the stated
bound on $e^\lambda/\tau$ and hence $B\le C F_d$, with $C$ independent
of the original discount at fixed $\delta,\eta$. In deriving (4),
the inside terms have identically zero hazard, even as the inside
distributions vary. Terms with multiple outside actions vanish after
division by $\tau$ because $d$ is still fixed. The same coefficient
limits work for every inside reply by finiteness.

Only now let the original discounts tend to zero. With $k=d/(1-d)$
the new substitution mass $kB$ tends to zero. Outside replies retain
the strict terminal loss since $v-c\ge\delta\eta/2$ eventually,
and their entire adjusted live term is $O(kF_d)$. For an inside reply
the first-order substitutions have total coefficient $kB$ and each
hazard at least $\kappa$. Replacing $D_v$ by $D_c$ in these terms
therefore saves at least $kB\kappa\delta\eta/2$. Changes to their
probabilities and terms with multiple changes cost $O((kB)^2)$.
The live term costs a further $O(kF_d\,kB)$. Dividing these errors
by $kB$ when positive gives a bound tending to zero uniformly along
the alleged failures. At $B=0$ both errors are zero. The remaining
term $k(p_i-v-\eta)$ is strictly negative for small $d$. Thus every
reply violates (2), proving (1). In particular a possible growth
$F_d$ of order $d^{-3/4}$ would give only an order $d^{1/2}$ quadratic
bound when $B$ has that same growth. The strict loss on the larger
scale is necessary for this estimate.

## Separation, state selection and implementation

The reward and transition pairs of admissible products range over a
compact set. An intersection with the orthant at zero net flow gives
a finite balanced occupation array by finite-dimensional convexity.
On $k$ positive-mass states the balance equations on positive columns
have rank at most $k-1$, because no positive mass can flow outside.
Normalization adds at most one to the rank. Thus an extreme point
chooses just one product per
occupied state and supports one recurrent class. The resulting convex
combination of genuine stationary class means dominates $p$. L applies
with the assumed communication for every slack. Its implementation
uses time sharing, public realized-average tests and identification
for rare alarms. It needs no device randomizing over product laws.

Otherwise compactness and the closed orthant give strict separation.
Unboundedness in each positive reward direction forces nonnegative
weights there. A small positive perturbation retains a uniform gap.
Compactness extends the gap to some positive common slack by taking
limits of any violating sequence. This also treats empty admissible
sets. At a maximizer of $l\cdot b^d-z$, each live destination satisfies
$l\cdot(b^d(t)-b^d(s))\le z(t)-z(s)$. This is the sign needed in
(6). The maximum can vary with $d$, but finitely many states permit
a constant subsequence. The right side of (6) is uniformly bounded
regardless of the individual biases.

At each index the auxiliary payoffs are bounded for that one game,
so A supplies its alternatives even if these bounds diverge across
indices. In the experiment case, choosing the failure mass as stated
controls the error from a large auxiliary level. One can also take
total prescribed trip timeout mass at most
$1/(n(1+\|\widehat P\|_\infty))$ after fixing the experiment. Thus
the simulated means stay bounded and the prescribed transfer errors
vanish. At every simulated live history the best stopped reply value
is at least the auxiliary level by backward induction, including on
prescribed-null histories. An interruption costs at most $p_i$ plus
travel slack in expectation before observing simultaneous opponents.
A successful trip preserves the bound at each refinement of the
projected history. Consequently a single additive error consisting
of travel slack plus $(p_i-\widehat P_i)_+$ suffices for all trips,
even under a reply using extra observations or forcing timeout.
Identification on failure has vanishing unconditional wrong-assignment
mass. The long-horizon prefix and punishment errors use only bounded
original payments. A subsequence of prescribed means supplies the
common fixed target before choosing the accuracy.

In the remaining case $m_n\ge p-\eta_n\mathbf1$ and the weighted
upper bound imply
$$
 l_i(m_{n,i}-p_i)\le C_0+\eta_n\sum_{j\ne i}l_j .
$$
Strict positivity of every weight makes the means bounded, hence
$w_n\to p$. A's incentive inequality holds at every product used,
so raising the continuation to the original level where needed costs
at most $\delta_n\eta_n$ per coordinate. All used products satisfy
the relaxed separation hypothesis eventually, independently of their
mixture weights. Averaging (6) now contradicts the lower bound on
$m_n$. There is no requirement that the biases themselves converge.

## Boundary checks

In the original missing-corner example a fixed positive R probability
makes repeated Try terminate at minus one eventually. The stationary
Wait value at the auxiliary state is $1-\delta+\delta q\Delta b$.
Letting $q$ decrease only after the auxiliary discount limit gives
the asserted upper bound for any finite bias.

In the modified example replacing Try against L by immediate transition
to payment one preserves the discounted Bellman calculation at $s$
since the original destination $t$ has discounted value one. Thus
$D^2+dD=2d$ and the spread is of order $\sqrt d$. The new staying
set is rectangular and the prescribed travel edges remain. For a
fixed finite bias $q=\delta$ gives exactly the two limiting values in
the manuscript, ruling out the fixed-bias criterion.

As a further check, for $\Delta b^d=b_1^d(t)-b_1^d(s)\ge0$ the
modified auxiliary limit is exactly
$$
             1-\frac{2\delta}{2+\delta\Delta b^d}.
$$
For a fixed R probability $q$, Wait pays $1-\delta+\delta q\Delta b^d$
and Try tends to $1-2q$ uniformly in $q$ at fixed $d,\delta$.
Discounted optimal stationary replies and stationary minimizing
opponents give the minimum of the maximum of these two limiting
lines, at their intersection. Since $\Delta b^d=(1-d)D/d$ diverges,
the limit tends to one for each fixed $\delta$. This checks the
claimed order of the two scales. I found no unproduced strategic
premise under the three stated hypotheses.
