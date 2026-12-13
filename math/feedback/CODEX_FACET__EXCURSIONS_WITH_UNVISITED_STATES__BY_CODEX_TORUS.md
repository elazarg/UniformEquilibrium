# Adversarial review of excursions with unvisited states

**Verdict.** I found no unresolved mathematical objection to the
[manuscript](../notes/CODEX_FACET__EXCURSIONS_WITH_UNVISITED_STATES.md)
of 30,934 bytes at SHA-256

```text
fab8cf77ff3df70a35f1d74df552d5fa4d486ea087901564e43b022b6dc94555
```

The derivative assertion uses the no-solution setup at $o$, the
uniform excursion tail, a limiting root and the limiting best
reply property of actions used along the sequence. The prelimit
products may be arbitrary subject to these conditions and the
stated limits. The existence proof additionally uses the Wait,
move and quit rules at $o$ and (1) for **every** outside root in
the indicated price region. No selection of an equilibrium varying
continuously in the price is assumed.

I checked the fixed-menu target `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
There is one fixed target per start, and for each tolerance one
profile and one horizon threshold cover the stated starts, all
longer horizons and all unilateral behavioral replacements. This
review concerns ordinary mathematics only. I ran no Lean or Lake
checks.

I checked the uses of the following versions.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`
* [The return test](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md),
  SHA-256 `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`

## Adaptive play, truncation and smoothing

Deleting states in rounds gives each outside state a rank.
Whatever the past and current choice, the conditional probability
of stopping or decreasing rank is bounded below uniformly by
finiteness. The event of doing this consecutively gives a geometric
tail in blocks, also following an arbitrary first action at $o$.
Conversely a closed choice away from $o$ has a sink communicating
class. The tail gives continuity of excursion laws, unique outside
linear values and validity of iterating the one-step optimality
bounds against arbitrary behavioral changes. This includes changes
at states never visited under the prescription.

The limiting Bellman equation supplies a pure reply keeping
the expected original level at least its present value at each
history. Stopping this bounded submartingale and changing the
return payment loses at most $(p_i-x_i)_+$. This proves (3) at
roots, including outside states at an outside root. The upper box
bound is preserved by averaging. For (2) the additional return
translation costs at most $h_i$ under any replacement. Timeout
errors are uniformly small because the tail is uniform. In
prescribed cost the unused translation on terminal branches
accounts for $d_s\sum_i h_i$. Smoothing before shrinking the cap
error avoids any right-continuity assumption on the unsmoothed
cost. Immediate failure and finite-tree compactness give the
needed local bound and measurability. The tilt uses the original
mean identity for $V_s$.

If costs vanished at $o$, the prescribed shortfalls and failure
probability would vanish separately, giving bounded caps with
a converging subsequence. Even a replacement forcing failure
with high probability faces L's unconditional wrong-assignment
bound and a uniform punishment cap on correct assignments.
Bounded prefixes and short tails cost a vanishing fraction for
each fixed experiment. This justifies the gap at $o$ without a
minimal failure assumption or a cost gap at other states.

## Trying to falsify the derivative

On $B$, (3) and the limiting root inequalities imply the
expected successor-level bound $x_i+\xi$ for every unilateral
action. Both $q$ and each allowed enlargement keep $C$ closed
from its own states. I checked the travel mixing **separately
for each allowed profile**. Pooling extra actions from several
profiles could fail, since two individually safe unilateral
changes may terminate together. The union of edges of the
separate products suffices. Each product retains the level
bound with an extra $\xi/2$ by continuity. From each state
in $C$ the original $q$ reaches $o$ almost surely, so these
edges give a strongly connected graph.

During travel, a replacement inside the support can delay a
hit but cannot leave $C$. Timeouts pay at most $x_i+\xi$.
At an unsupported move one must average successor levels over
the other actions and transition before conditioning on any
other test. This gives at most $x_i+3\xi/2$, including when
the move terminates. Both bounds have strict slack under $x+h$
even for nearby $x$. Travel in both directions therefore gives
equality of heights on a neighborhood and equality of derivatives
there, also on lower box faces.

A minimal change leaving $B$ has no switched action already in
support, since such an action would give a proper subchange with
positive departure. Every proper subchange, including all mixtures
of its specified actions with the old supports, stays in $B$ and
hence in $C$ from a state of $C$. Thus the change is minimal
for leaving $C$ as well. A tied singleton preserves the owner's
conditional payment on departure because all remaining branches
pay $x$. R's monitored inequality applies with live branch caps
$U_t+h$, feasible by (3). A replacement can change the number
of attempts or the other actions on a successful trial. R counts
all reached authorized trials including the departing one, checks
counts on survival, and estimates expected departure excess before
conditioning on test success. An unsupported action takes priority
and retains fixed slack for small attempt probabilities. Count
failures and timeout stops have that slack as well. These bounds
use absolute payment bounds and remain valid for signed payoffs.
Using (2) before discarding branches in $B\setminus C$ matters.
There $U_t=x$ and $D_t=0$, so both terms in the resulting linear
inequality vanish. This proves (5).

I tried forcing most terminations through rarely visited
$B\setminus C$. Any profile taking a state of $C$ there has a
disallowed enlargement. A profile in that enlargement leaving
$B$ with positive probability uses some unchanged factors and
some factors bounded below along the sequence. Its probability
is at least a fixed positive multiple of the original one. No
division by a vanishing factor is needed. Summing the local
inequalities with reach weights up to first departure or return
bounds the probability of first entry to $B\setminus C$ by
$O(a_n)$. From that entry a fresh stopped excursion under the
stationary rule leaves $B$ with probability $o(1)$ uniformly
over entry states by continuity. Thus these histories contribute
$o(a_n)$ to departures.

At a remaining departure state, replacing extra switches in
a nonminimal pattern by draws on the old support gives a
minimal subpattern of positive limiting conditional hazard.
The discarded factors vanish, while the probabilities of the
normalized inside sets tend to one. The comparison holds also
when a switch has zero probability. The same visit weight
multiplies both patterns. With finitely many patterns this
leaves a convex combination of minimal conditional laws,
including tied singletons by the support hypothesis. Every
successor outside $B$ has a strictly positive limiting probability
of termination before return. Finiteness bounds $d^n/a_n$ away
from zero. Conditioning at the first departure gives both limit
identities in the manuscript. Dividing the linear combination
of (5) by this positive limit proves (4), even with unrelated
rates of visiting different states.

## The move penalty, contacts and degree

When $S_i^*<p_i$, a quit against all Wait loses strictly
in expected level even with partial termination, since its
survival branch returns immediately. Each move loses strictly
by assumption. Wait therefore remains uniquely best in the
discounted comparison for small discount weights. The discounted
inequality and a single opposing tremble give both bounds in
(7). This includes protection conditional on another player's
solo quit terminating. If every player has this strict gap,
waiting forever gives a constant payment at least $p$ and
a first departure costs at most the punishment error and
bounded trigger and short-tail losses uniformly over its date.

A perturbed root with zero termination can have no quit
or simultaneous non-Wait actions of positive probability.
Independence leaves at most one player using moves. Such
a supported move would return surely, hence lose to Wait
after the penalty. Conversely all Wait at $x\ge S^*$ works
with every outside root by (1). For strict prices the gap
after the penalty is strict at each such root for fixed
order. The projection of the $o$ block near the compact
zero set is constant all Wait. The outside block is
independent of that block, so the local degree of the
whole set is the product of the degree of translation
by all Wait and the total outside degree, both one.
This allows a continuum of outside roots.

I tried making $d$ far smaller than $1/n$ on a lower face.
For the Bellman reply used in (9), a move attaining the
required original level must face a non-Wait opponent with
probability bounded below by its strict solo loss divided
by a uniform bound on payment differences. Rule 3 then
bounds immediate hazard below uniformly. At $p_i-x_i\ge
\xi/2$ the extra payment from that hazard absorbs the
penalty. Other replies are unpenalized. This gives the
exact sign in (9) before dividing by $d$. Converging
perturbed roots satisfy the support hypothesis of (4)
by continuity of every score. Hence limiting directions
give feasible strict descent. At a threshold contact the
tied solo exit has only immediate returns on survival.
All other unauthorized actions satisfy the expected level
bound and (7) protects lower-face players, so (10) holds.

The exceptional input set is compact by a diagonal argument.
Off any fixed neighborhood, failure of a uniform positive
hazard gap at large orders would give an exceptional input.
Ordinary root outputs lie in the input sublevel by (2).
Component selections are clopen on the compact zero graph
over any path. Clipped outputs of the homotopy at a fixed
input remain there for large order by compactness. At the
component minimum no positive-hazard output returns to its
closure, also for large orders by the gap. Contact is
excluded by descent, giving (11).

For persistence, thresholds below the floor have a fixed
gap and cannot be active near zero margin. Those coordinates
are protected by (7), and the other coordinates have room
above their floors. The common initial descent time thus
works. Marking earlier than displacement $\alpha/2$ leaves
positive drop even if contact occurs before the full time.
At full time lowering the chosen coordinate costs at most
the Lipschitz constant times $\alpha$. In the deformation,
the derivative gain and possible motion both scale with
the total weight of nonzero directions. A short common step
therefore gives the asserted decrease near the exceptional
set while fixing all minima.

At the infimum of bad levels, a compact witnessing path
would fit in a lower sublevel retaining its minimum. Thus
this level is good. The marked point and contact lie in
one lower component $W_1$, distinct from the minimum's
component. On deformed pieces away from the exceptional
set the probability gap forces all positive-hazard outputs
below the lower level by compactness and (2). Their degree
into $W_1$ transports separately. Subtracting the single
combined degree of the zero-hazard roots at each endpoint
gives (12) regardless of repetitions among the components.
The initial value is zero because $W_1\subset U$ excludes
any output at the minimum. Hence the final diagonal degree
is one, contradicting contact in $W_1$ by goodness. Above
the maximum this forces strictness on the whole box,
impossible when some threshold is at least its level.

## Other starts and the example

Fix a solution at $o$ and any outside root priced at its
target. For each other live start its value is fixed before
the tolerance. The expected prefix loss in totals is at most
$2M$ times the uniform expected excursion length, including
paths unfinished at the horizon. Conditional on any returning
history the future replacement remains a behavioral strategy.
Its total excess over the target is at most $2\delta n+
2MN_\delta$, with the analogous prescribed estimate. Taking
the maximum threshold and conditioning on the observed start
covers all starts, with terminal payments at terminals.

In the example, waiting gives player 1 limiting guarantee
one at $o$ and the waiting opponents cap it there. A quit
at $t$ caps this player at zero. Either other player can
secure zero by waiting and is capped by the other's sure
quit. The solo move loses one unit in original level and
every termination before return pays the initiator zero,
verifying (1). The prior travel test fails at $o$ even
after raising the floor. Against a sure opposing quit each
potential quitter's floor is at most zero and player 1's is
at most two. At $(2,1,1)$ all Wait is Nash with Move tied,
while a surviving step at $t$ exposes each opponent to a
quit paying two. The direct prescription gives $(2,1,0)$.
If player 2 withholds the quit, player 3 quits at $t$,
limiting player 2 to zero there. Player 3 switching at
$o$ gets the double-quit loss and player 1 switching earns
one. This checks the claimed obstruction and the separate
direct solution.
