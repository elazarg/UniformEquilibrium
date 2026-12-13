# Adversarial review of travel to common maximizers

**Verdict.** I found no unresolved mathematical objection to the ordinary
proof of the stated subclass theorem. I reviewed the entire
[manuscript](../notes/CODEX_FACET__TRAVEL_TO_COMMON_MAXIMIZERS.md)
at SHA-256

```text
0d8afcfda2ce53ebb3966fa33beed934078be4f453cfc65fc73799cc346c741b
```

I checked the changed hypotheses against the following previously reviewed
arguments.

* [P](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md),
  SHA-256 `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`
* [R](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md),
  SHA-256 `d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31`
* [A](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md),
  SHA-256 `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The absorbing theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
* [The finite tests](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`

The maxima defining $p$ run over live states only. They must occur
together. The test set $T$ is either the full set $D$ of common
maximizers or a nonempty subset of $D$ obtained by priority selection
starting from *all* live states. Every pair there must be unmarked.
Travel with the stated incentive bounds must reach each selected
state from each live start at every positive tolerance. The conclusion
permits signed rewards and nesting and gives one target before the
accuracy. A single profile and threshold at each accuracy cover all
live starts, all longer expected average payoffs and unrestricted
unilateral behavioral replacements. Terminal payoffs stay fixed.

For the fixed-menu case I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for the corresponding instances of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
I found no missing strategic witness under the hypotheses. Games with
disjoint maximizers remain outside this argument. This review concerns
ordinary mathematics only. I ran no Lean or Lake check.

## Modified comparison

I tried to force a change of mark by giving a lower successor a
small positive probability and other successors a large positive
scaled gain. For each fixed pure staying profile, write $r$ for the
total probability of a lower successor in this coordinate. For small
$d$, the adjustment leaves every maximizer unchanged since $E_i<\sqrt{E_i}$.
The finite set of strict gaps implies every lower successor is raised
to exactly $p_i-\sqrt{E_i}$. If $r>0$ the new expected difference at
a maximizing state is $-r\sqrt{E_i}+O(E_i)$, which after scaling
still tends to negative infinity. If $r=0$ the difference is unchanged.
This argument works also with $E=\max_i E_i$. It makes no assertion
of uniform divergence over mixed profiles varying with $d$.

The live differences after adjustment converge uniformly to zero
before scaling, giving $d\max |f_i^d|\to0$. At a coordinate maximizer,
multiply (3) by $1-d$. The result for a pure reply is its original
Bellman excess plus
the following nonnegative term.
$$
 (1-d)\sum_{t\in S}\Pr(t)(U_i^d(t)-P_i^d(t))\ge0.
$$
The small-$d$ condition in (3) guarantees that the current value is
unchanged. The best original reply suffices against each product.
At the limit the same replacement by $p_i$ on live branches gives
a reply with nonnegative terminal excess. No inequality at a state
strictly below the maximum is used.

I checked the scale requirements of P separately. Fix $\delta,\eta$.
At a failing small $d$ keep $d$ fixed as the auxiliary discount
$\lambda$ tends to zero. Write $c=p_i-\delta\eta$,
$\tau=\lambda\delta/(1-\lambda)$ and let $h$ be terminal hazard.
The adverse inequalities of P imply nonpositive terminal excess over
$c$ at the limit opponents for all replies. A reply with nonnegative
excess over $p_i$ must therefore stay. Its support rectangle and
all other staying replies are in one component.

* In a rectangular component every single outside replacement against
  the component's other menus has positive hazard. In R's notation the
  sum $B$ of limiting outside probability ratios to $\tau$ is
  $O(1+\max |f_i^d|)$. With $k=d/(1-d)$ we have $kB=o(1)$.
  The rescaled product is feasible. The error is at most a constant
  times $kB(kB+k(1+\max |f_i^d|))$, absorbed by the strict hazard
  loss proportional to $kB$ and zero when $B=0$. This rescaling uses
  (3) only at small $d$.
* If the entire component has positive infinite limit, the minimum
  adjusted reward there tends to positive infinity. A fixed reply
  along a subsequence with nonnegative terminal excess over $p_i$
  at the approximating opponents stays at their limit. Taking the
  inner limit at fixed sufficiently small $d$ contradicts the adverse
  inequality.
* Otherwise in the nonrectangular case every limit there is finite
  or negative infinite. At fixed small $d$ choose $e/(1-e)=\tau$.
  Then $f_i^e\le f_i^d+\eta/4$ on the component eventually, including
  at negative infinite limits. Use (3) now at $e$, passing to a fixed
  reply which stays in the limit since $e\max |f_i^e|\to0$. Restoring
  opponent entries one at a time to a limiting support profile still
  forces a hazardous profile along each path from outside the component.
  Independence and positive limiting support probabilities give P's
  bound $Lh$ on the outside mass. The constant can depend on $d$.
  The outside error is at most $Lh\tau\max (|f_i^e|+|f_i^d|)=o(1)h$.
  Subtraction in P leaves at most
  $-\delta\eta h/4-\tau\eta/2$ eventually, strictly negative even for
  zero hazard.

Thus the two scales at which (3) is needed can both obey its stated
qualification. The scalar calculations use independent coordinates of
the stage reward vector of a single auxiliary game.

## Destination selection and the loss outside the selected set

For $T=D$, using the common $E$ is important. A loss of order
$\sqrt{E_i}$ for one coordinate alone need not dominate errors
of order $E_j$ in another. With common $E$, the weighted difference
before scaling between any selected state and any outside state is
at least $(\min_i l_i)\sqrt E-O(E)$. Positivity of every weight
and $E\ge d$ give (6) despite the bounded oscillation of $z$.

For priority selection compare a final survivor $s$ and discarded
state $t$. At each earlier player $t$ tied with $s$ at the maximum
limiting level, so neither value changes and the weighted bias
difference is uniformly bounded. For the discarding player the
original strict order persists if $t$ is also a maximizer, and
the preceding square root estimate applies otherwise. Either
way the weighted gap diverges. By choosing unlisted discounts
first and then those listed in reverse order, a finite collection
of strict gaps can beat all already fixed oscillations, the earlier
tie bounds and $n$. The smallness constraints from (2) and previous
indices can be imposed simultaneously. Starting the list with all
states matters for this argument. A common intersection of the top
classes survives listing everyone and permits no positive infinite
limit on a staying profile there. Rectangular components also
exclude marks directly.

I checked the separation step in both directions. The eligible
products form compact sets. A finite balanced representation yields
a mixture of genuine class means by A's finite occupation argument,
with only destinations in $T$. Otherwise strict separation gives
nonnegative reward weights, which can be perturbed to positive
ones using boundedness of the original rewards. If the hull is empty,
any positive weights work. At a maximizer of $W_n$, equation (7)
has the stated sign since the product stays in $S$. A subsequence
fixes a maximizing state of $T$. The loss is nonnegative and
dominates the escape probability times the gap in (6).

In the live alternative the lower bounds on $m_n$ and the upper
bound on its positive weighted sum bound each coordinate, hence
$w_n\to p$. Replacing auxiliary levels on live branches by original
levels costs at most $\delta_n\eta_n$ in the upper bound on $Q$.
The average loss in (7) is bounded, forcing vanishing outside
probability. I tried allowing vanishing mixture weights to carry
unbounded adjusted rewards. Only the bounded original reward and
$z$ terms need converge. After reducing to at most $|I|+1$ products
for the mean, each positive limiting weight gives a product staying
surely in $T$ with $Q\le p$. This already rules out an empty hull.
Otherwise the first line on the right of (7) averages to at most
$-\gamma$ in the limit. Dropping the nonnegative loss preserves
the contradiction with the lower bound $-\eta_n\sum_i l_i$.

## Travel and adaptive replies

Travel in the balanced case is only to chosen class states or a
reference in $T$. Lower intermediate states require no return paths
from these destinations. For prescribed play, finite shortest paths
give a positive uniform chance of hitting the destination within a
bounded number of steps at each fixed tolerance. L's summable
timeout bounds and repeated blocks therefore apply. A deviator
may frustrate this geometric bound. Timeouts at any live state pay
levels at most $p$, while the first unsupported action has conditional
expected successor level at most $p_i+\eta$ before seeing simultaneous
opponents' moves. Supported actions stay live. These are the bounds
needed for L's empirical checks, identification and punishments,
including the initial trip from each start.

In the terminal experiment alternative even a null simulated prefix
has best stopped value at least $\widehat P_i$ by backward induction
from the auxiliary limiting Bellman inequality. A trip interruption
or failure payment is bounded in conditional expectation by this value
plus $\eta_n+\delta_n\eta_n$. Supported travel preserves the simulated
record. On return the prescribed opponents ignore extra observations,
so maximization conditional on any such observations is already covered
by the same bound. Induction passes *one* additive error through the
whole experiment because interruption stops the simulation. Unbounded
auxiliary levels across indices cause no issue. The stipulated failure
probability controls the changed failure payment, and after fixing the
bounded experiment one can make total prescribed timeout risk smaller
than $1/[n(1+M+\|\widehat P\|_\infty)]$ for original reward bound $M$.
L's identification and uniform punishments then apply to the original
game. The duration and horizon thresholds can depend on the index.
A common subsequential limit of the bounded means gives the target
before choosing the accuracy, with no public randomization device.

## One-way example

Direct Bellman calculations give $P_1^d(s)=1$,
$P_1^d(t)=-(1-d)$ and zero for player two. Thus $E_1=2d$
and for small $d$, $U_1^d(t)=1-\sqrt{2d}$. For $d=1/(2n^2)$
the bias loss from $s$ to $t$ is exactly $2n-1/n$, divergent
but vanishing after multiplication by $d$. At $t$, Go against L
has $Q=(1,0)$. A staying product reaching $t$ from $s$ must
put positive probability on Go and R, forcing both pure by the
hazardous cross entries. Then $Q_2=1$ by switching to L.
The two staying vertices at $s$ are isolated and rectangular.
Both singleton loops and the larger two-state communicating set
exist. Thus the reverse path really fails for small slack and the
common-level hypothesis of P also fails. Traveling to $s$ and then
using Wait against L gives the claimed direct solution.
