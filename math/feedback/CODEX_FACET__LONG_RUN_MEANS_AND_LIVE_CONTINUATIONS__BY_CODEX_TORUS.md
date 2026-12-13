# Adversarial review of long-run means and live continuations

**Verdict.** I found no unresolved mathematical objection to the
ordinary proof. I checked the full 22,298-byte
[manuscript](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
at SHA-256

```text
7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0
```

I verified the uses of [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
at SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
the [finite identification proof](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
at SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`
and the [finite cost definition](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
at SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`.

For a fixed initial state in any finite stochastic game under the
specified public monitoring and independent behavioral randomization,
the payoff equivalence allows arbitrary unilateral behavioral
replacements. The right-hand test uses one common positive linear
extension of the limit, applied to sequences of expected averages.
The functional may vary with accuracy. Even the bounded stopping
tests with target approximation suffice. The converted profile may
change. For fixed menus the uniform side matches
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This gives an equivalent criterion for
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
It does not construct profiles passing the tests in all games.
Their existence remains the strategic input for an application of
the converse. Neither direction needs an additional witness. I did
no Lean or Lake check.

## Evaluation and bounded stopping tests

A norm-one extension sending the constant one to one is positive by
applying the norm bound to $1-f$ for $0\le f\le1$. It ignores
finite changes and sequences tending to zero. For a fixed prefix of
length $k$, comparing its full $T$-stage average with the next $T$
fresh stages costs at most $2Mk/T$ for $T\ge k$. Thus even functions
lacking shift invariance work here. Positivity immediately transfers
the uniform inequalities in the forward direction.

Against specified opponents, at each public history a pure maximizer
of the current discounted expression gives L's conditional lower
inequality with $r=g_i$ and $w_d=P_i^d$. Its counter uses only
public rewards and states. The derivative estimate, bounded increments
and drift $2\eta d_t$ give the same bound on the expected sum of the
discounts and number of clips as for upper punishment. Thus one
reply achieves the lower estimate for every sufficiently long horizon.
It may depend on the given strategy functions, without observing the
opponents' next random choices. This distinction is needed when a
replacement reaches an originally null history.

A bounded test has finitely many stopping leaves. Resume the
prescribed strategy at positive leaves taking $V_i$, and a separate
approximate lower reply at those taking $P_i$. This is one legal
behavioral replacement. Conditional laws after resumption at a
positive leaf are unchanged because strategies use the public
history. Finite linearity and the prefix bound transfer its value
to the test, then the lower approximation error vanishes. The
immediate stop also tests the initial level.

## Martingale and rare recurring moves

The finite conditional atom decompositions commute with $\Lambda$,
so $V(h_n)$ is a bounded martingale. Its limit gives (2) first on
the increasing finite history fields, then on all path events by
approximation in probability. Both sides change by at most $M$
times the symmetric difference probability per coordinate.
This is why no countable additivity of $\Lambda$ is needed.
Stopping at the first $Q_i>V_i+a$ through a fixed date, following
the prescription until that history and taking a maximizing
action there, earns at least $a$ times the violation probability
above the initial mean. This uses optional stopping for the
**prescribed** martingale before that move. Letting the date
increase gives (3) after summing over players.

I tried to disconnect the limiting dynamics by making essential
edges increasingly rare. For example, with two states, let two
independent players each attempt with probability $1/\sqrt n$ at
stage $n$, switching states only on joint attempts. With zero
rewards the level tests hold. The limiting product only self-loops,
yet switches occur infinitely often since $\sum 1/n$ diverges.
Thus limiting products alone need not connect the recurrent set.

The proof retains rare edges correctly. For a predictable conditional
probability $p_n$ and $S_n=\sum_{j\le n}p_j$, the normalized
martingale increments have summed expected variances at most
$\mathbb E\sum_n p_n/(1+S_n)^2\le1$. Kronecker's lemma on divergence
and summation by parts on bounded $S_n$ give the claimed conditional
recurrence equivalence. The single full-measure event for the
countable basis allows a path-dependent limiting product. On a
sufficiently small basis neighborhood each substituted support
action has probability bounded below. By product independence the
new profile probability dominates a fixed multiple of the original
one there. Every positive successor of each hybrid profile recurs.
Consequently adding small independent masses to the limiting
product creates only transitions inside $B$ and preserves the
$Q$ bounds with the extra $a$ slack. All infinitely traversed edges
belong to the allowed union. After the last transient edge this
finite graph connects every pair of recurring states in both
directions.

## Occupations and the common linear functional

The martingale differences for realized rewards and transitions
have vanishing Cesàro averages on one common full-measure set.
This works along path-dependent subsequences as well. Weak limits
of the empirical state and product laws are supported on allowed
products since every accumulation point along a recurring state
satisfies the bounds and stays. Flow balance follows by telescoping.
Carathéodory is used on the joint reward and transition vector,
so the same finite mixture preserves all coordinates. At a vertex
of the resulting occupation polytope, nonnegative flows forbid
transitions from positive entries to zero-mass states. With $k$
positive states, restricted balance has rank at most $k-1$.
Normalization therefore permits at most $k$ positive entries
under extremality. This gives one product per state in support.
Two recurrent classes would split the occupation into a proper
convex combination. Thus the payoffs lie in the asserted class
hull without requiring a shared random draw by the players.

On a positive-mass part $E$ the common compact convex hull $F$
contains all pathwise limit points. The distance to $F$ tends to
zero, hence so does the distance of the conditional expectation
by convexity and bounded convergence. Equation (2) puts the
conditional mean of $V_\infty$ in $F$ by separation. A single
functional is essential. For instance let an indifferent player
select either $(1,0)$ or $(0,1)$ for two passive players in one
state. Alternating sufficiently long blocks gives zero regret
but separate limit superiors would assign $(1,1)$, violating
the sum constraint at every horizon. The common linear functional
preserves that constraint.

## Implementation, unrestricted replies and consequences

The allowed products give $P_i(s)\le w_i+b$ everywhere in $B$
by the limiting Bellman equation. Rational time sharing, long
deterministic class blocks and returns to a reference state give
independent rounds with finite second moments before the addition
of alarms. Periodicity causes no problem for Cesàro means. The
round strong law and negligible unfinished round yield the desired
test threshold. Trip cutoffs have summable prescribed timeout
risks. Before an alarm the prescribed play stays live, so
nonarrival has probability at least $1-b$.

A replacement could force a rare timeout, steer travel into another
class or exploit a favorable successor at the triggering stage.
The prior prefix passes the average tests up to the bounded initial
error. An unsupported action takes precedence and its successor
level is averaged over the simultaneous opponents and transition
before further conditioning. Every supported alarm remains inside
$B$. Correctly assigned punishments then cost at most $w_i+2b$
per remaining date with a bounded short-tail adjustment. Wrong
assignment has unconditional probability at most
$2(|I|-1)\sqrt b$ by the finite-tree argument and L's countable
extension. This suffices for $e(b)$ at long horizons. No travel
tail bound under a deviation enters.

The deterministic splice date is chosen by convergence in
prescribed probability. The rule on histories needs only an
available pair with the indicated state and distance, so it
does not consult the future recurrent set. Include zero-mass
terminal histories among failures. Their actual payment equals
$P$, making the finite test valid even if a replacement sends
substantial mass there. For the same deviating prefix take $V_i$
on success and $P_i$ on failure. Prefix error at most $a$,
continuation error $2a+e(3a)$, correct-failure error $a$ and
wrong-assignment cost $4M(|I|-1)\sqrt\delta$ give precisely the
claimed upper estimate. For prescription use $2M\delta$ on
failure. With $a=\sqrt\epsilon$ both errors vanish. Combining
the upper cap with the prescribed lower estimate supplies the
uniform regret bound against the converted profile.

A nonarrival probability bounded below along vanishing test errors
gives a positive recurrent part at each sufficiently small error.
Fix $B$ by subselection, pass to a limit of its bounded representatives
and use the live implementations. This produces a solution from
every state of that $B$, which need not contain the original start.
In the absence of any such live solution the statewise converse
applies from each start admitting a uniform payoff. A subsequence
with nonarrival bounded away from zero is impossible, so finite
deadlines can make failure probabilities vanish. Taking $P$ at
all stops gives feasible caps by the finite tests. Prescribed
shortfall is at most the test error plus $2M$ times failure
probability per coordinate by finite conditioning. This verifies
the signed finite-cost conclusion. Finally, if there were no fixed
positive finite-test gap in a game and start with no uniform payoff,
a sequence of profiles and common functionals with vanishing test
errors would have converging means along a subsequence. The splice
would give the forbidden payoff. No bound on test lengths follows.
