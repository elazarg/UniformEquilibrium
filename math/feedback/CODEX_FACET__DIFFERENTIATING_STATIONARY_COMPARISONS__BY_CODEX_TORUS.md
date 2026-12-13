# Adversarial review of differentiating stationary comparisons

**Verdict.** I found no unresolved mathematical objection to the
21,317-byte [draft](../notes/CODEX_FACET__DIFFERENTIATING_STATIONARY_COMPARISONS.md)
at SHA-256

```text
4439bb8c3c81aa030d67c035de2ef809c85af2526900e2c10143faa275637098
```

I checked the scalar and potential theorems, the finite test, the
stationary construction, (1)–(10), the obstruction and both examples.
The existence claims use the no-trap hypothesis for every positive
coefficient, with at least one such player. The forest obstruction
assumes all coefficients are nonzero. It gives necessary conditions
for an unsolved start. The general game question remains open.

I checked the uses of L, F and T in the draft. For fixed menus I
inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean or Lake checks.

## Boundary policies and coefficients

* If opponents can hold a live set against every action of $j$,
  its highest-level subset gives a trap. Deleting states therefore
  works even if the opponents change at each history. At the state
  removed at each step a fixed floor on the actions of $j$ gives
  a uniform positive conditional chance of moving to an earlier
  state or terminating. Following decreasing removal ranks gives
  the geometric bound. A terminal tying the live level still leaves
  the live set.
* I tried breaking the rectangle test with proper endpoints and
  improper intermediate arrays. On fully mixed profiles the
  interchange proof is valid, and changing $j$ last keeps all
  intermediate arrays proper even at boundary targets. That single
  formula is bounded by a finite sum of terminal reward ranges
  divided by absolute nonzero coefficients. Each denominator is
  nonzero locally at every proper target. Approximating both ends
  with common unaffected policies therefore extends the equality
  to the whole proper domain. This also justifies clearing
  denominators on the open simplex coordinates, including when
  some menus are singletons.
* A zero coefficient need only imply invariance of one weighted
  expectation under that player's own changes as stated before
  fixing. In (4) the derivative of the value vector with the next
  prices frozen gives a single changed row, propagated by
  $(I-K)^{-1}$. Its visit multiplier is at least $\alpha_s>0$.
  A small move toward each pure action remains proper, so zero
  derivative forces every such action to tie at each state, even
  after fixing that player's pure policy. This works for several
  fixed players at once. In the conditional affine case the last
  live profile is sampled with its actual probability of a terminal
  transition. The scalar representation follows by conditioning
  on that last profile and state, including constant coordinates.

## Positive charges, the derivative and arbitrary replies

The floor makes the compact fixed-point domain proper. With next
values frozen each marginal maximizes a linear function over a
fixed compact convex set. Continuity of the inverse gives closed
graphs. Uniform mixing remains feasible for $j$ and yields
$v_j\ge -M-\delta L_0$, giving the duration bound in (3).
For a nonpositive
coefficient the response maximizing next $P_i$ has submartingale
levels and terminates under the floor. Its subsidy is favorable.
Iteration of the comparison bounds that response from above, giving
$v_i\ge P_i$. The common bound on duration from every state at
fixed charge gives a geometric tail in blocks uniformly as the
floor vanishes. This prevents a closed live class appearing at
that limit. No corresponding assertion for unilateral deviations
after the limit is needed.

I tried a supported action losing all its probability at the
endpoint $\delta=0$. On the open interval of fixed supports the
velocity of an absent action is zero, and supported row velocities
sum to zero on tied actions. Thus (5) holds even if the derivatives
grow without bound toward the endpoint. Dividing an equality by a
negative coefficient does not change stationarity. The smooth
rectangle formula transfers each separate player's derivative
to the same potential. The explicit derivative of the charge
contributes exactly $-D$ after the other terms cancel. Integrating
on compact subintervals gives a bounded nonnegative integral toward
zero, since (3) bounds $\delta D$. Semialgebraic regularity then
turns the zero lower limit of $\delta D$ into a limit. Each
$\delta D_s$ is bounded by $\delta D/\alpha_s$.

For a positive coefficient, equality in the maximal-gap argument
requires the same positive gap at every successor. Terminals have
zero gap, even at tied levels. A highest-level gap state thus gives
the required trap alternatives for every pure reply. This argument
for $v^0\ge P$ only needs convergence and (2)–(3), so remains
available in the obstruction section. With the proposed deadline,
$d_*/N\le\sqrt{\delta d_*}$ and
$\delta N\le\sqrt{\delta d_*}+\delta$. Iterating (2) conditional
on arbitrary reply histories up to the bounded stop gives the
claimed cap even for a player who can prevent termination forever.
The unconditional identification error on live failures and the
uniform punishments in L absorb histories rare only under prescription.
Selecting the experiment before the horizon threshold gives one
profile per accuracy and the fixed target $v^0$. The same proof
from $o$ needs only the duration bound tending to zero after scaling
at $o$, since the failure comparison uses convergence of prices on
all states.

## Cycles and omitted rows

I checked (10) with self-loops, cycles off the path from $o$ and
a missing row at $o$ itself. For a deterministic map the cycle rows
sum to zero even after replacing a column by the realized terminal
contribution. A forest gives determinant one and the indicated
terminal value by backward substitution. In the unit-column term
for duration, expansion down that column removes row $b$. Its
other entries can therefore be chosen to make it a new terminal
edge paying one. This counts paths to $b$ and forbids cycles
elsewhere. No probability factor from row $b$ remains. The root
choices are summed without dividing by the number of states.

Properness gives positive sums for both collections. Finite sums
of positive leading weights prevent cancellation in their minimum
powers. Signed payments in the numerator may cancel, so one must
differentiate the weighted sum itself. The logarithmic derivatives
in (8) apply only to supported factors and converge to their powers,
also at exponent zero. Products outside the minimum have vanishing
normalized contribution even to the differentiated sum. The quotient
rule yields the covariance for $U_i$ and the difference of means
for the duration, with $\delta$ held fixed under policy variation.
The visit formula from $o$ still gives zero for a supported velocity
when a visit multiplier vanishes. Summing after division by $c_i$
uses the two minimum powers differing by exactly one. In the scalar
case $\sum_i L_i$ is constant on the first minimum, so the summed
covariance vanishes.

### An independent signed check of (9)

At $s$ let player 1 choose terminal $(0,0)$ or move to $t$. At
$t$ let player 2 choose terminal $(2,2)$ or move to $s$. Use zero
live rewards and $c=(1,-1)$. Player 1 has no trap. The terminal
at $s$ ties the zero level, and at $t$ every action of player 2
leaves that singleton without lowering the expected level. Both
controllers exiting with probability $p=2\delta/(2+\delta)$ give
$v_1(s,t)=(-\delta,0)$ and $v_2(s,t)=(2,2+\delta)$, satisfying
(2) for small charges. From $s$ the two forest sums are
$2p-p^2$ and $2-p$, so $w=1$. The minimum forests put equal
mass on exactly one exit at either state. Both missing-row
exponents are zero on their minimum. The two covariances are
$-1/2$ and $1/2$, summing after division to $-1$. The game is
solved by going to $t$ and taking the high terminal. Positive
scaled duration on this branch does not establish failure.

## Manuscript examples

Cash rules out a trap for $j$ despite the exact tie. Wait with
one No holds the other opponent to the live level $-1$. Move
with two No choices gives travel and both individual Yes changes
tie. The joint exit has the price change required in T with
$b=1$. Immediate Cash and two No choices solve both starts.
In the two-copy example the shift for $k$ is twice the total
probability of starting in or entering the second copy, independent
of $k$'s unilateral policy at proper endpoints. The other normalized
increments agree with those of $j$. The terminal differences
$(1,-1,-1)$ and $(0,2,0)$ span dimension two. This checks the
claimed distinction between a stationary potential and affine
terminal rewards.
