# Adversarial review of lotteries after travel and discounted differences

**Verdict.** I found no unresolved mathematical objection to the
26,467-byte [draft](../notes/CODEX_FACET__LOTTERIES_AFTER_TRAVEL_AND_DISCOUNTED_DIFFERENCES.md)
at SHA-256

```text
84f758a5e2f60293042cc1f18be8897bc67f059871c3b5aaf1c735e17e5d7b45
```

I checked both local conclusions, the stronger exclusion for arbitrary
laws whose support contains a significant state, the two exceptional
states application and both examples. I contributed the final example,
so my check of it is a transcription check and a fresh calculation. The
theorem review is independent. The application covers whole behavioral
replacements, with a fixed payoff per initial state. The local result
requires both the unsolved game and the stated solvability of its
reductions. The general conjecture remains open.

I compared the contract to `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
`IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean or Lake checks.
I checked the uses of the previously reviewed LM, E, B, R, H and
promised-payoff travel arguments cited in the draft.

## Attacks on the lottery and the transfer

* I tried choosing the player's action from the full trip history,
  using the realized transition to infer the branch, and refusing
  to complete unfavorable branches. At a fresh draw the other centered
  indicator has zero conditional expectation even after fixing either
  participant's action. For an outsider the pair still has product
  law. The interpolation is affine, so hitting a boundary and assigning
  the next subtree mean gives the exact one-step comparison. Conditional
  on prescription a boundary is hit with probability at least the smaller
  extreme mass. The bounded martingale therefore gives the required
  binary law, since the prescribed returns succeed almost surely.
* During travel a supported move cannot leave the prescribed live set,
  by positivity of the other marginals on their supports. It can delay
  arrival or select a different route. The comparison price is constant
  until arrival and dominates the level at a deadline. The unsupported
  move test is conditional before the simultaneous opponents and successor
  are seen. The extra slack is paid once per lottery. No lower bound on
  the arrival probability against a reply is needed.
* Even when the mean signed difference is negative and much larger in
  magnitude than the discount, the kink in the increasing convex
  comparison gives a positive limiting margin of at least
  $\delta\min_{t\in B}\mu(t)$ in units of the active scale. This uses
  the actual support and a fixed law. Jensen applies to the original
  mixture of current and future prices before changing the rewards.
  The inactive correction works for both signs of the difference.
  Taking the discount limit for fixed penalty and kink, then removing
  the kink, suffices for the limiting comparison.
* At a simulated history of probability zero the reduced best
  continuation still dominates its level by backward induction, including
  immediate failure. Conditional on each actual prefix the opponents
  resume the same prescribed reduced product. Thus knowledge of the
  redirection flag, intermediate labels and duration cannot invalidate
  the bound. With at most $N$ insertions the error is at most $N\eta$.
  For each finite tree choose deadlines with total prescribed timeout
  probability tending to zero. Coupling to the untruncated procedure
  controls prescribed payoffs even though conditioning on no timeout
  could bias the destination law. Repricing a reduced failure can only
  lower the reply bound.
* In the live alternative an active coordinate forces
  $k\alpha_k\le 2M+2\epsilon_k$. Positive corrections disappear in
  mean, while the negative correction can leave a favorable gap when
  returning to original rewards. Preserving balances, original means
  and the redirection mass before taking limits avoids any need to
  pass to a limit of unbounded rewards. Positive limiting atoms avoid
  $u$ and satisfy the original balance. R's extremal argument uses
  at most one product per positive state in each extremal class.
  Edges can disappear in the limit, so the separate use of the
  connecting products at each finite index matters. A single such
  transition to $u$ puts all of $B$ in $W$. Hence its price permits
  the added routes, including excursions outside $W$ on the way to a
  selected destination. Each reachable added vertex has a path back
  to $W$. No positive limiting mass is required there.

## Forcing significant departures

For nonsignificant pure profiles every successor difference is
$O(d)$, including zero on a self-loop. Substitution in B's surplus
formula gives (3) with the displayed sign. In B's auxiliary game
a certain self-loop gives the singleton directly. Otherwise the
constant law exits geometrically, and E's trip endpoint on departure
has precisely that law conditioned on leaving. E changes retained
current rewards, allowed here, and can use a fixed action label at
the constant state. Thus the mixture obstruction needs no further
minimality assumption.

A separating weight on the leading rows may have zero coordinates.
Compactness and strict separation allow the perturbation to positive
coordinates. For each independently fixed positive test weight
$\ell$, the discount equations can then be solved separately by
continuity, with all solutions tending to zero if taken in a fixed
small interval. An inactive row contributes only bounded amounts.
I tried a Nash product putting vanishing mass on significant profiles.
Even arbitrarily small mass cannot make the weighted expectation
nonnegative unless some nonsignificant profile has nonnegative weighted
payoff. Finiteness suffices for subsequence extraction separately for
each $\ell$. If all profiles are significant the contradiction is
immediate. If none is significant the same argument needs no leading
separation. The second separation uses only the finite surplus list.

Every law in the specified hull has significant support somewhere.
A negative restricted mean for a law passing the full test implies
that the ratio of scales tends to zero, since it lies in $[0,1]$
and has a limit. Meeting the leading nonzero set prevents that ratio
from vanishing. Alternatively, if all leading zeros are of order at
most $d$, restriction to them precludes activity.

## Application and examples

The ratio criterion from H uses only the two disjoint destination
categories. A strictly positive level gap times the probability of
staying in $A$ outside the maximizing set beats the outside gain
simultaneously for every reply, even if both probabilities tend to
zero. Once the maximum includes $u$, common conditional support and
the first test rule out any strict drop. Small product trembles give
the graph edges without opening an outside transition under
prescription. The travel reset uses a payoff at least $p$ and late
deadlines. Replacing solved states outside $A$ by terminals preserves
all three support tests. Both terminal substitution and redistribution
are linear on the stated outcome vectors and preserve single control.
With just one possible mark, B's nesting restriction is automatic.
This checks both branches of the reduction.

In the triangle example no-switch opponents ensure the two return
conditions. For the possible larger end component choose a profile
at $b$ returning surely to $u$. A positive return probability alone
would not suffice if every return risked a terminal.

For the last example, player 3's forcing action worsens the minimizing
opponents' comparison for each of the first two players. Removing it
in their equations restores matrix duality. The quadratic has constant
term $-dz(1-h)+d^2h$ and linear coefficient $d(z+1+\beta h)$.
As $z/d\to\infty$ the linear contribution at the candidate square-root
scale is negligible uniformly. This gives the two square-root gaps
and then the three-quarter power at $A$. The determinant has limiting
coefficient $-4x$ with opposite endpoint signs. The third player's
discounted differences at $A,B$ are exactly $-d^2$. At the upper
left the only unilateral terminal moves pay their authors at most
zero. Consequently only the point mass at $A$ passes the leading
test and it loses on restriction. A nonnegative live mean would have
to concentrate at $u$ on the return entry, losing one for player 2.
At $B$ the forced terminal is a solution since the first two players
already receive their maximal payment and player 3 can never receive
a positive payment. The example demonstrates compatibility of the
numerical restrictions without furnishing a smallest failure.
