# Adversarial review of action variance and uniform equilibrium

**Verdict.** I found no unresolved mathematical objection to the
22,903-byte [manuscript](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
at SHA-256

```text
6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969
```

I checked both directions of Theorems 1 and 2, both likelihood
bounds, the additional corollary for the stationary comparisons
of P, and the examples. The first theorem allows a new strategy
after monitoring or the deadline. The second concerns laws of
full public histories up to first terminal arrival, with a
single additional nonarrival outcome. The original prescriptions
in Theorem 2 must terminate almost surely, individually. No
uniform bound on their durations is required.

For the fixed-menu target I inspected
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This review concerns ordinary mathematics. I ran no Lean
or Lake checks. I checked how the proof uses these previously
reviewed manuscripts.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md),
  SHA-256 `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`

## Finite changes with two-sided prefix bounds

The common positive linear limit commutes with each finite
conditioning sum. Thus the continuation vector is a bounded
martingale. Conditional on any positive prefix, the expected
remaining squared increments in coordinate $i$ sum to at most
$M^2$ by telescoping second moments. Projecting each increment
onto the information of that prefix and the next own action
only decreases the expected square. This is uniform even
at prefixes of arbitrarily small positive probability.

For the upper bound in (2), the likelihood increment depends
only on the current history and the player's own draw. All
other factors cancel pathwise. After a fixed date $N$ the
original continuation is used, so finite conditioning gives
the gain as the covariance with $V_i(h_N)$. Orthogonality
of increments, projection onto the own action and
Cauchy–Schwarz give the claimed bound.

For the reverse direction I checked whether the likelihood
can be implemented by a behavioral strategy at every history.
The stopped $D_i$ sum is centered at each stage conditional
on the past. Its overshoot at the first crossing is at most
$2M$. Thus the likelihood stays between $1-\eta$ and
$1+\eta$, with strictly positive denominator, and each
action update is known before the opposing draw. The
probabilities sum to one. If $\tau<N$, the conditional
future squared sum bound at $h_\tau$ applies. Its expected
contribution is at most $M^2\Pr(\tau<N)$, bounded by the
second moment of the stopped sum because the sum remains
frozen after crossing. The stopped gain is therefore at
least $\eta/(6M)$ times the unstopped truncated variance.
Taking the supremum over finite dates proves (2).

A uniform approximation caps generalized gains by its error,
as a bounded initial segment has zero generalized mean.
For the level test the first pre-action violation followed
by the maximizing action and a level claim is an LM finite
test. Optional stopping gives gain at least $b$ times the
hit probability. Taking increasing dates then finitely many
players proves necessity without optimizing an infinite
stopping time.

## Alarms and extreme changes of law

I tried steering a replacement onto an originally very rare
violation, and conditioning an alarm on the opposing action
most favorable to the deviator. At a positive prefix after
a violation the conditional probability of the exceptional
event is one, so $W_i\ge M$. At every other prefix the
current comparison holds with slack $b$. Thus $W_i+b$
dominates $P_i$ everywhere it is used. The extra expected
squared projected increments cost at most $8M^2p$ after
the factor two in the square inequality. The maximal
inequality then bounds the prescribed alarm probability
over all dates.

Before any trigger the past is in the prescribed support
almost surely under a replacement. An unsupported own
action or own threshold crossing forces the stop regardless
of the other draws. Its price bound is taken in expectation
before seeing those draws. Otherwise the formal successor
comparison is defined at every possible successor and
dominates the level there, even when **another** alarm
occurs. This pointwise dominance allows arbitrarily strong
correlation of the other alarm with the successor reward.
The conditional expectation given the own action cancels
its $D_i^W$ increment exactly. Large negative values of
the running sum cause no integrability issue on a bounded
tree. Iteration proves (3) for arbitrary replies, including
ones which make a prescribed rare stop certain.

I checked the input to LM separately. Its recurrence and
occupation argument applies on the event of no violations
and no terminal arrival. The probability-one statements
about conditional frequencies hold after restriction to
this event. Vanishing-probability moves are handled by
the support replacements in LM. Its positive-part mean
argument uses the common generalized limit and the
martingale limit, so it still works with a different
common functional for each prescription. No separate
hypothesis on deviation payments is used there.
At the late deadline only existence of an available
implementation within $2b$ of $V$ is needed. The choice
can be made from the observed history without predicting
the eventual recurrent set. Early stops and unused
deadline histories are disjoint. Their prescribed total
probability tends to zero. L's unconditional identification
error, the bounded prefix and finitely many continuation
thresholds give the required delivery and cap. The target
is fixed before choosing accuracy, with one threshold for
all longer horizons and all unilateral behavioral replies.

## Stability on the space of terminal histories

Sufficiency uses the same stops and deadlines chosen so
prescribed survival is rare. Coupling up to the first
intervention preserves the entire stopped history except
on a set of vanishing probability.

For necessity I tried offsetting large opposing likelihood
changes by inverse own changes and placing substantial mass
outside the other profile's support. The two separate
hybrid profiles give $\mathbb E_\mu A,\mathbb E_\mu B\le1$
on the original support. Its common mass with $\nu$ gives
$\mathbb E_\mu\sqrt{AB}\ge1-a$, hence both squared estimates.
The positive part of $\mu-\widehat\mu$ lies entirely on
the original support. Its mass is exactly
$\mathbb E_\mu(1-B)_+$, so the estimate (4) already
accounts for any missing mass or nonarrival.

For a finite likelihood change the original modified
law has total mass one on that support by absolute
continuity through the fixed date and resumption of the
original strategy. Its law there is $L\mu$. Using the
same strategy against the approximating opponents gives
$LB\mu$ there even if the approximating own probabilities
are zero. The distance $t$ of these two changed laws is
therefore at most $(1+\eta)2\sqrt{2a}$. For either
comparison with an almost surely terminating reference,
the generalized means differ by at most $3M$ times the
distance, counting the zero-extended terminal reward and
the nonarrival error. This gives the explicit upper bound
$e+3M(a+t)$ on the original gain, independent of the
deadline and the smallest prefix probability.

For the mark argument the revised qualification matters.
The first mark requires an originally supported prefix
before the simultaneous actions. Later departure from
support does not erase the mark. Under $\nu$ the opposing
actions at this prefix give the correct expectation of
the counterfactual transition. The comparison on paths
which never arrive costs at most $2M\Pr_\nu(\text{nonarrival})
\le2Ma$, covering both the omitted switch valuation and
the original generalized continuation. The bounded
statistic costs a further $4Ma$ in passing to $\mu$.
This proves the stated bound $(e+6Ma)/b$ without dividing
by the probability of a rare marked history.

## Stationary corollary and examples

For P's prescribed profiles the conditional terminal mean
is $u^n(s)$. The finite collection of limiting inequalities
$Q\le v\le u$ therefore excludes violations for each fixed
positive slack eventually. P's actual and geometric counts
differ by $O(1)$ under the original averaging row and
$\delta D$ has a positive finite limit. Any two strictly
positive initial rows give counts comparable by fixed
factors. Thus the divergent edges give the stated parts.
Bounded squared variation of $u^n$ forces constancy of $u$
on those parts. Every action used infinitely often is
a limiting best reply for $v$ by P (7).

For an individual start, projection and the convex functions
$|z-u_i^n(s)|$ bound the sum with absolute first powers by
$2M|S|$. For each action with $d_i=0$ its squared term
in (5) is therefore at most $2M|S||d_i^n|$, even at
arbitrarily large expected counts. For the remaining
actions the counts are bounded. Positive limiting count
at a finite state requires limiting support. At a state
of diverging visits an action with nonzero increment must
leave the part on its own. Constancy inside and the limiting
best reply equation give the conditional comparison at
departure. A joint minimal exit instead has each lone switch
stay, giving zero own increment there. This accounts for
every term without deleting states of zero scaled duration.
Any positive limiting term yields a positive restricted
gain by (2), with a possibly different finite date at
each index.

In the two-player example the per-stage hazard is $a(2-a)$
and the conditional own mean is $(1-a)/(2-a)$. The one-step
expected square is $a u^2/(1-a)$, hence the full sum tends
to $1/8$. This rules out a vanishing-distance repair by
Theorem 2 despite the direct solo-quit solution. In the
always-wait example the prescribed mean and variance are
zero while immediate quitting obtains one in the limit.
The level violation occurs already at the first history
for $b<1$.
