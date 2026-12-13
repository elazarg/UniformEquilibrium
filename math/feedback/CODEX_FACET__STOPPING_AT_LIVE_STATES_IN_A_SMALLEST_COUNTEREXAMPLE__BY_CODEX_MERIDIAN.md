# Independent review of stopping at live states in a smallest counterexample

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary reduction](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md)
at SHA-256 `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`.
I checked the full argument, including varying cut payments in the
initial lemma, terminal laws, transport, the common neighborhood,
uniformity over prices, one-stage products and simultaneous travel
constraints. The
previously reviewed sources used are

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for discounted levels, exposure, punishments and identification,
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for the finite tests and live solution on persistent nonarrival,
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for the finite experiment construction, smoothing and travel.

The [nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
at `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
covers the one-live-state case mentioned in the checks.

## Scope and minimality

The assertion is conditional on a counterexample with the smallest
number of designated live states for fixed players, allowing arbitrary
finite signed games with public states and realized actions, independent
behavioral choices and nonempty finite menus. Keeping state-independent
menus throughout is permissible. A solution fixes the target before
accuracy and works over every sufficiently long expected finite average
against every unilateral behavioral replacement. For fixed menus I
compared this with `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This review supplies no Lean check and the argument by itself leaves
existence in general nested games open.

Replacing a solved live state by a terminal at its bounded target saves
one live state. Restoring the profile at first entry costs the stated
linear accuracy term plus a bounded threshold term, conditional on each
entry history even under a replacement. Therefore no live start is
solved. Arbitrarily small approximation errors at freely chosen targets
would yield a recurring start and convergent targets by boundedness,
giving a solution. The common positive error follows. L's generic
positive exposing weight supplies a solved state if all states are
live, so there must be a designated terminal.

## Cutting, stopping and terminal laws

At fixed discount the original Bellman fixed point restricted to $B$
has the original discounted levels as exterior values. Subtracting the
maximum positive exterior deficit from the interior values decreases
the continuation terms by at most the deficit times the continuation
factor. Thus the lowered vector is a subsolution for the new interior
operator. Comparison by iteration and passage to the limit give (1).

If the low-departure implementation in the lemma existed at arbitrarily
small deficits, choose one implementation per cut with errors and
prescribed departure probabilities tending to zero. First exits form
a countable disjoint family, including leaves potentially reached
only by a replacement. L's deterministic assignment bound holds there
without any time cutoff. On correctly assigned temporary exits the
conditional upper error is at most the deficit plus punishment accuracy
per remaining stage and a fixed short-tail allowance. Real terminal
payments need no change. Wrong blame costs at most twice the common
payment bound times its unconditional probability. On prescription
the change is bounded by twice that bound times the exit probability.
For each member of the sequence the threshold can absorb its own
short-tail allowance. This contradicts the common original error.

For fixed cut data in the boxes, minimality supplies a solution at
every remaining live start. Uniform approximations at vanishing errors
pass LM's finite tests at vanishing errors by positivity and pasting
the lower replies. A subsequence with positive nonarrival mass would
therefore supply a live solution in the cut game with ever leaving
$B$ asymptotically negligible, contrary to the lemma. The reasoning
permits varying targets. Truncate such a sequence at increasing
accuracy-dependent deadlines. The test paying cut levels everywhere
bounds each reply payment by the prescribed generalized mean plus
the approximation error. The stopped prescribed payment differs from
that mean by at most $2(M+1)$ times the small unfinished mass. Thus
every subsequential first-exit law qualifies under (2). This gives
existence, while subsequent arguments apply to any law meeting (2).

Against the prescribed opponents in a bounded experiment, maximizing
the expected next cut level stage by stage gives a submartingale by
the limiting Bellman equation. Bounded stopping and the vanishing
regret in (2) give (3). This is an expected-payment bound and requires
no lower bound on the probability of arrival under a replacement.

## Cost transport and the common minimum

The positive original cost bound follows from identification and
state-specific uniform punishments. For signed rewards it is important
to use L's long-horizon punishments with a short-tail allowance. The
bounded experiment prefix and any short remaining tail are negligible
after the threshold is chosen. Immediate failure and compact finite
duration problems give local boundedness and Borel measurability.
The common positive lower bound permits separation at every live
minimum simultaneously by choosing the translation scale and then
the tilt small. The joint genericity argument uses differentiability
of the box minimum functions and their pairwise minima. Above $M$
a cap coordinate is redundant and lowering it decreases both cost
and tilt.

For transport, at an unfinished history replacing $P'$ by $P$
increases the coordinate by at most $\xi<h_i$. At a temporary
exit the appended experiment has cap $u_t+h$, after any history.
At a real terminal the increase is zero. These branch bounds give
the cap in the proof uniformly for replacements. On prescription
subtracting the branch caps adds the translation shortfall on real
terminals and a bounded error times failure mass on unfinished
histories. The actual exit weights are prescribed probabilities.
Near-optimal experiments can be chosen separately for each shift
since only the cost inequality is integrated. Convolution continuity
after integration handles the small cap enlargement. The tilt then
passes by the mean identity, proving (4).

Taking the highest-minimum set for $B$ if it is proper makes every
exit destination strictly lower by choosing its own minimizing vector.
This contradicts (3) and (4). Genericity therefore gives the common
minimizer $y$. At $y$ any law has zero mass on real terminals. The
one-state cuts give (5), which forces all levels in a coordinate to
be identical if $y_i$ is below their maximum. Thus the lower faces
at $y$ of the common box are lower faces of every individual box.
All other coordinates are interior since $y_i\le M$.

I checked the possible failure of the neighborhood argument when
the real terminal mass $q$ tends to zero arbitrarily fast. First
stop just at a live state minimizing the height at $x$. Inequality
(7) gives $q\le (H_s(x)-m)/(m-e)$. For positive $q$ the conditional
real mean $G$ satisfies $G_i\ge x_i$ on the common lower faces by
(6). Therefore $DH_s(y)[G-x]\ge0$. Over the segment to the law's
mean the derivative differs from that at $y$ by a uniformly vanishing
amount. The length is at most a fixed constant times $q$, so the
possible loss is $o(1)q$ even at these rates. This contradicts the
fixed drop per unit $q$ in (7). With $q=0$ existence of laws gives
equality of all heights. Repeating with equal heights covers all
proper cuts. Lowering a coordinate slightly when $y_i$ equals the
maximum level proves constancy in the equality case as well. For a
constant level $p_i$ and $x_i\le p_i$, (3) and $w=x$ sandwich the
cut level at $x_i$.

The same calculation works at every ordinary one-stage equilibrium.
Replacing live successor levels with $x$ costs the best reply at most
the largest positive deficit, exactly $p_i-x_i$ in a binding
coordinate near $y$. This gives the necessary bound for (6) and the
lower box bound. Appending the translated experiments gives (7).
All solution targets in a fixed cut at these prices equal $x$ since
positive arrival at the temporary terminals tends to certainty along
all vanishing-error approximations, and the bounded generalized mean
must then approach $x$.

The uniformity paragraph is valid after shrinking the neighborhood
to have compact closure inside the original one. A countersequence
would have fixed cut and start on a subsequence and prices approaching
a limit in that original neighborhood. Keeping all behavioral rules
fixed preserves the full play laws. At price distance $r$ the
prescribed target error rises by at most $r$ and the gain bound by
at most $2r$ simultaneously for all replacements and horizons.
Thus fixed-price convergence rules out the countersequence. This
controls eventual prescribed arrival without a common arrival time.

## Travel and its limits

In the cut at $t$ the prescribed experimental payment converges to $x$
in probability and hence in mean absolute error. At a first violation
of the cut-level inequality, taking the maximizing action and then
using the submartingale rule gives a gain of at least the half-tolerance
times its prescribed probability minus that mean absolute error.
This uses the unchanged law until the violation. Thus violations are
rare even across a sequence of growing duration bounds. Before any
violation, (1) transfers the original level inequalities. For constant
coordinates with $x_i\le p_i$, every originally live successor has
cut level $x_i$, including $t$, so the cut inequality also gives (9)
with half tolerance.

For (10) the issue is an outgoing probability that also vanishes.
A fixed pure profile contributing a positive fraction of it has
product probability at least that fraction of the outgoing probability.
Replacing any subset of its coordinates by actions supported at the
limiting product keeps at least a fixed positive multiple of this
probability by independence. Any positive real hazard of any such
combination would contradict the assumed ratio. Consequently the
independent small additions preserve sure live play, recover an
outgoing edge and satisfy the looser inequalities by continuity.
For example a transition requiring two simultaneous attempts of
probability $t$ has probability $t^2$. If a single attempt alone
can reach a real terminal with fixed positive probability, the real
risk dominates that outgoing probability as $t$ decreases. If all
the hybrid profiles stay live, the mixing construction retains the
edge even though it disappears in the limit.

Summing the ratio estimate until departure, failure or first violation
counts the departure stage and excludes a violating stage. A visit
to $t$ requires departure from the proposed closed subset. Its high
prescribed probability contradicts the vanishing bound from (10).
This proves strong connectivity with both inequalities. Choosing
slack strictly below $\xi/2$ gives the travel and monitoring inputs
of R. The resulting geometric travel bound concerns prescription.
The proof gives neither a deadline uniform over approximation
profiles nor forced arrival against arbitrary replacements. I found
no additional strategic input needed for the stated reduction.
