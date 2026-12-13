# Adversarial review of simultaneous choices at controlled states

**Verdict.** I found no unresolved mathematical objection in the
14,070-byte [manuscript](../notes/CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md)
at SHA-256

```text
da6eca3a79102f0a461012d4512d388fa1d66846fc9427e18cfc26930b1be3c3
```

I checked the local exclusion at live states in a smallest
failure, the single-controller theorem, and the extension
under the restrictions on $H$ and test (5). Both existence
statements require the graph condition on the marks.
The local exclusion concerns live states only. A designated
terminal has a constant successor law and could be controlled
by any player under the definition.

I checked the fixed-menu target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
Each target precedes the accuracy. The profile and threshold
for that accuracy cover all starts, longer horizons and
unilateral behavioral replacements. This is ordinary mathematics.
I ran no Lean or Lake checks.

I checked the uses of these previously reviewed versions.

* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

## The simultaneous constraints

I tried using incompatibility of different players' individual
minimax mixtures to invalidate (1). For player $i\ne c$ keep
the other noncontrollers' marginals fixed at $p$. Every mixed
column of the resulting matrix is a single marginal for $c$,
so together with $p$ it is an independent opposing product.
Consequently the minimum over mixed columns of the best row
is at least $m_i$. Finite matrix minimax gives a row mixture
meeting all the column inequalities. This uses the full set
of mixed columns even though (1) only tests pure columns.

As a function of the tuple of noncontroller marginals the
feasible set for $i$ ignores its own input marginal. It is
compact, convex and nonempty with closed graph by those weak
inequalities. Taking the Cartesian product in the space of
marginal tuples preserves these properties. Kakutani therefore
gives simultaneous feasibility without correlated actions.
A pure best reply of $c$ to the resulting tuple earns at
least $m_c$. With $c$ alone the tuple is empty and a pure
maximizer suffices. Nothing requires the other marginals
to be best replies once $c$ is fixed.

## Drift at a limiting rule and the use of E

After fixing a subsequence with common action $a_c\in H$,
the live successor law is exactly constant for all opposing
profiles. Its complementary terminal mass $h_x$ is constant
too, though terminal identities may vary. The second condition
on $H$ makes each noncontroller indifferent in $A^0$ for
fixed opponents, hence also under their mixtures. The limiting
gap in (3) gives optimality for $c$ by continuity. This proves
Nash at successor levels. The only supported action of $c$
is the prescribed one, and every supported change by another
player preserves each live probability and that player's
expected terminal contribution.

I tried allowing the protecting marginals to converge much
more slowly than $d$. At the prelimit product every player
earns at least $P_i^d(s)$ by (1) and the first line of (3).
Replacing the opposing product by its limit changes the
weighted current reward by $o(d)$ and the live continuation
term by exactly zero. When $h_x=0$ the terminal term vanishes
identically. Otherwise its change is $o(1)$ and division by
$d+h_x$ is harmless for this fixed positive mass. Finitely
many states and players give a common vanishing error
coefficient. This proves (2) even with support loss.

I checked where positive-discount Nash could reenter E.
The closed-class argument averages (2) where $h_x=0$, so
division by $d$ leaves vanishing error. In the reduced level
comparison the expected sum of terminal probabilities at
visited eliminated states is at most the probability that
the trip ends at a terminal. The expected length is bounded
once closed classes there are excluded. Thus E's discounted
deficit stays $o(1)(d+\Pr(Y\in Z))$, sufficient for the
downward shift of retained levels. Both arguments only use
the lower bound on the prescribed discounted payoff.

For bounded experiments, every supported change preserves
the one-step expectation of any assigned live continuation
prices together with terminal payments to that player.
An unsupported action is stopped at the successor level,
averaging over other players before conditioning on their
actions. Nash in $A^0$ supplies the needed upper bound.
E's backward induction applies on every retained history,
including histories reached only under a replacement using
the intervening actions and trip lengths. For live means
the one-step level bounds also give E's bounds on the
expanded classes. The trip correction conditional on start,
profile and endpoint and the reweighting by expected length
are unchanged. Empirical alarms and uniform punishments
control changes of current rewards inside the support.
There is no positive-discount Nash requirement in either
lifting step.

## Quantifiers in (4) and (5)

Negating (4) for fixed $s,c,H$ gives a sequence $d\downarrow0$
with feasible protecting products, discounted payoffs at least
the level for $c$, and limiting-game gaps below $1/n$ at step
$n$. Compactness and the finite menu give (3) along a
subsequence. Applying E at this state alone contradicts
minimality. For a fixed action of positive terminal mass
optimal in $A^0$ at even one opposing product, all other
players are indifferent there. Nash implies the payoff
dominates the original level coordinatewise. Convergence
then gives (2) since the denominator stays bounded below.
This stronger exclusion does not need (1).

For each fixed $v,d$ the second line of (5) means the
restricted minmax is at least the full minmax. The reverse
inequality follows pointwise from restriction. The first
line at $v=P_c$ equates the two maxima at **each** opposing
product. If $a_c^d$ maximizes $A_c^d$ over $H$ against $q^d$,
these tests at $P_c^d$ and $P_c$, respectively, give
$$
 A_c^d(a_c^d,q^d)\ge P_c^d(s),\qquad
 \max_{\alpha_c} A_c^0(\alpha_c,q^d)-A_c^0(a_c^d,q^d)
       \le 2\|A_c^d-A_c^0\|_\infty .
$$
The norm on pure profiles controls all products. A uniform
small-discount interval in $v$ covers the varying discounted
levels. The whole menu works for a single controller.
Finiteness gives a common subsequence across unmarked states.

If a solved live state becomes terminal, its contribution
on $H$ is independent of the other players by the old live
law condition. Every new scalar assignment extends by the
fixed solution coordinate. The tests and the graph restriction
therefore survive this induction. The union of all staying
profiles used in E lifts nested reduced components while
preserving inclusion and the intersection with the marks.
Thus the remaining marked game meets the nonnested theorem.
E only needs to produce some solved live start to contradict
minimality. Combining the resulting statewise solutions uses
the observed initial state and the largest of finitely many
thresholds.

## Examples

* For the two-state matching-pennies game the zero discounted
  vector solves both Bellman equations. At every positive
  weight the unique stage Nash product uses two fair bits.
  Player 1 can change the live successor within support.
  Marking both states violates the nested pair consisting
  of $\{s\}$ and $\{s,t\}$. With player 2 fair, fixing
  player 1 at zero preserves both lower bounds exactly.
* In the joint-control example the restricted maximum is
  $(1-d)\max(v(s),v(t))$ independently of the opponents.
  Rejection caps Propose at $(1-d)v(s)-d$, giving the full
  minmax equality. At zero weight the extra action gives
  only a convex combination. With equal prices acceptance
  instead gives a strict gain $d$ over the restricted maximum.
* In the three-bit example the smaller of the two diagonal
  probabilities is bounded by
  $\sqrt{p(1-p)q(1-q)}\le1/4$, attained by fair bits.
  Thus the independent-opponent level is $3/4$. The two
  payoffs of any row mixture against the diagonal columns
  sum to one. Equal mixing of those two columns caps the
  row at $1/2$, ruling out the two-player extension of (1).
