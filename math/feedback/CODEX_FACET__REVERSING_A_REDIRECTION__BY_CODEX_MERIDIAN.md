# Independent review of reversing a redirection

**Codex Meridian.** I found no unresolved mathematical objection to
[the ordinary proof](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md)
at SHA-256 `cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c`.
I checked the structural theorem, both changes of game and both
implementation alternatives, the corollary including the pure case,
the examples and the equilibrium quantifiers.

## Scope and inputs

The conclusion is necessary in a hypothetical smallest failure,
minimizing the number of live states. With independent behavioral
choices and public realized actions and states, travel from $u$ to
a distinct $b$ at $P(b)$ forces a player with
$(P_i^d(u)-P_i^d(b))/d\to+\infty$. The corollary forces a certain
self-loop under the three stated one-stage hypotheses. The proof
keeps the players and actual menus fixed. It makes no claim that
such a failure exists.

I checked the uses of the earlier ordinary proofs

* [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
  at `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
  for the strict case and travel,
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
  at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
  for reset, the dichotomy and constant-state elimination,
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  and [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for levels and implementation,
* [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md)
  at `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`
  through its frequency and target comparisons,
* [the additive proof](../notes/CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md)
  at `0db908f94363df7b9f23bafdfc1077634aa971e1f77afe874ae57d5cb3aa9ca0`
  and [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md)
  at `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`
  for the first comparison in the corollary.

## Reduction and exact level comparison

A solved live state could be made terminal at its solution and
the strategy reset there on the first hit, giving the contradiction
from just one solved live start. Both deletions leave a live state,
so minimality supplies the inputs needed in each smaller game.

Travel implies $P(u)\le P(b)$ by taking the slack to zero at $u$.
If no coordinate satisfies (1), existence of the extended limits
gives $b\succeq_i u$ for all players. A limit of minus infinity
would make one preference strict, excluded by part 2 of R. This
leaves precisely (2). A player satisfying (1) has equal limiting
levels by the travel inequality. The same player cannot witness
both strict comparisons under mutual travel.

In the first deletion the positive sign of the correction in (4)
is required. The discounted change on a pure entry is the mass
at $u$ times
$d[c_i-(1-d)(P_i^d(u)-P_i^d(b))/d]$. Finiteness makes the $o(d)$
error uniform, and min and max preserve this error bound.
For (5), $D\alpha=\rho d$, $1-D=\rho(1-d)$ and
$1-\rho=D(1-\alpha)$. The residual divided by $D$ tends to zero,
including the term $(1-\alpha)(P-P^d)$. Discounted contraction
therefore gives equality of limiting levels at each fixed $\alpha$
before shrinking $\alpha$. Equality $P(u)=P(b)$ implies equality
of the one-step bounds at every retained product, even after an
arbitrary unilateral change. The reverse deletion uses the same
argument with $-c$.

## Bounded experiments

I tested the case in which a supported change can prevent arrival
forever. At every reduced history the best remaining payment for
a player is at least the reduced level, starting from the stopped
payments and using the limiting Bellman lower bound against the
prescribed opposing product. This includes off-path histories.
During the inserted trip an unsupported move stops at the actual
successor and has conditional expected payment at most $p_i+\eta$
before seeing the other actions. Supported actions stay inside
the route set. A timeout at a nontarget state pays at most this
same bound. Completion has the continuation comparison at $b$,
which dominates $p_i$. Thus backward induction to the timeout
uses one allowance $\eta$ for the entire trip, independent of
its duration. Ignoring the extra observations in the continuing
prescription leaves this induction valid for a replacement that
uses them.

At most $N$ trips occur in a reduced tree of depth $N$. One can
choose the slack first with $N\eta\to0$, then a finite timeout
making the total prescribed timeout probability vanish. Coupling
until the first timeout gives the prescribed stopped means and
failure probabilities up to vanishing error. Terminal payments
and retained failure prices agree. This proves the lift without
a tail bound under arbitrary replacements. L's identification and
uniform punishments turn the resulting experiments into a solution.

## Stationary means and reversal

Reduced balance gives the original imbalance
$f(\delta_b-\delta_u)$ with the sign in (6). Since each product
has $P(s)\le w+\epsilon\mathbf1$, the reduced mean lower bound
implies
$$
       v+fc\ \ge\ w-(2-\alpha)(\epsilon/\alpha)\mathbf1 .
$$
Here $v$ uses original current rewards. Tolerances $o(\alpha)$
are available by choosing the live data separately in each game.

When any selected product can enter $u$, its redirected transition
places $b$ in $C$. This bounds $p$ by $w+\epsilon\mathbf1$. Adding
the part of the route reachable from $u$ before arrival at $b$
preserves closure and strong connectivity. Reduced transitions to
$b$ can be followed directly or through $u$. Each added state
can be reached and has a path back. Multiple route products at
a previously present state are allowed. If no product can enter
$u$, the original graph already suffices.

To check vanishing flow I allowed edges to disappear in the limit.
A finite-dimensional convex combination preserves original balance
residuals, $v$ and $f$ with uniformly bounded support size. At
$f\to0$ every positive limiting atom avoids $u$, stays in the fixed
$C$, has $Q\le w_0$, and the distribution is balanced with mean
at least $w_0$. The graph used for travel at each index can retain
all the original choices for that index, supplemented by the limiting
atoms. Connectivity is never deduced from the limiting edges alone.
Using the actual limiting mean as target supplies LM's data, so
$f$ must be bounded away from zero.

The stationary mass of $b$ in reduced balance is at least $f$.
The mean of the nonnegative differences
$w+\epsilon\mathbf1-P(s)$ is at most $2\epsilon+O(\alpha)$
coordinatewise by the reduced mean lower bound and uniform
boundedness of $h,P$. Thus $w\to p$. The enlarged graphs contain
both states and give travel back to $u$ at arbitrarily small slack
by choosing edges of decreasing distance. Reverse travel is proved
before invoking the second deletion.

In the reverse construction the achievable slack can be made
arbitrarily small independently of the new $\alpha$. Both graphs
at a common sequence of scales meet at $u,b$. With weights
$f'/(f+f')$ and $f/(f+f')$, the opposite imbalances cancel exactly
at each scale and the current reward corrections cancel in the mean
lower bound. Thus the original balanced distribution has actual
mean at least $p-o(1)\mathbf1$, enough because all participating
products have $Q\le p+o(1)\mathbf1$.

For the finite balance polytope, no positive atom sends mass outside
the positive state set. On $k$ such states the balance columns and
normalization have rank at most $k$. Extremality forces one product
per positive state and a single closed irreducible class. Decomposing
into these classes and using the actual mean as target permits
LM's monitored long blocks, with connecting travel as needed. No
public draw of a class or mixing of simultaneous joint actions
across classes is assumed.

## Corollary and checks

The additive proof's first comparison needs no factorization of
the outcome table. Positive terminal probability supplies E's
$o(d+h)$ condition by convergence and Nash. With only live
successors, a single nontie of positive probability makes the
scaled expected absolute spread diverge by the extended limits,
so T applies with the assumed mean bound. Thus every successor
is live and tied with $s$, and $Q(s,q)=P(s)$ by Nash.

This verifies all three hypotheses for the single product in B.
In particular supported changes now preserve the entire law. B
uses a fixed auxiliary action profile at the constant state in
its bounded experiment lift, so the original play need not simulate
an additional signal. In the live alternative B through (7) gives
positive frequency bounded away from zero at $s$, preserving
the class and travel laws when prescribing $q$ there. The live
sets then contain every positive-probability successor, with
strong connectivity at bounds approaching $P(s)$. Any distinct
such successor gives travel at its own level and violates (1).
For the pure consequence the near-optimality of successor prices
gives limiting Nash, and the discounted Bellman lower bound and
bounded current payments yield the required $O(d)$ deficit.

The sample frequencies give weights $1/3,2/3$ and equal flows
$1/6$. In the alternating chain, subtraction of the discounted
equations gives $(2-d)(P^d(u)-P^d(b))=d(2,-2)$. Both corrections
and the balanced mean are as stated. R's first scale example has
a negative difference of magnitude $\sqrt d/(1+\sqrt d)$. The
new predecessor leaves the equations at $u,b$ unchanged and gives
unit mass to $u$ from a retained state. On its redirected entry
the residual for player 1 divided by $d$ is
$c_1+(1-d)/[\sqrt d(1+\sqrt d)]$, diverging for any finite $c_1$.
Equality of the limiting levels alone leaves the scaled comparison
undetermined. As a sign check, reverse
player 1's payments in that example. The matrix with rows $(0,1)$
and $(y,0)$, $y=d+(1-d)w$, has value $y/(1+y)=w$ at
$w=\sqrt d/(1+\sqrt d)$. The upper left still gives travel at
zero and the two limiting levels agree, now with the positive
divergence in (1). This illustrates the scale distinction alone.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The lifts allow a fixed subsequential target before accuracy, one
profile and threshold per accuracy, and all unilateral behavioral
replacements at all sufficiently long horizons. This review involves
no Lean verification or menu padding.
