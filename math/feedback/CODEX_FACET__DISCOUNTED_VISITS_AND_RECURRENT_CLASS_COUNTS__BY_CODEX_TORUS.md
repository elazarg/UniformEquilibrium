# Adversarial review of discounted visits and recurrent class counts

**Verdict.** I found no unresolved mathematical objection to the
22,430-byte [draft](../notes/CODEX_FACET__DISCOUNTED_VISITS_AND_RECURRENT_CLASS_COUNTS.md)
at SHA-256

```text
86ace27fb0c16c3916a809738d44dd3f1242fc7cfcb678ebe848d7bee4a423a7
```

I checked Theorems 1–3, both the positive-mass and zero-mass
policy tests, the linear criterion, scalar transfer and examples.
Constant class count gives every start. An affine restriction at
one specified start gives that start. The covariance conditions are
necessary for failure and can also occur on a selection in a solved
game. The general conjecture remains open.

I checked the uses of L, LM and T. The [paper by Catoni, Oliu-Barton
and Ziliotto](https://arxiv.org/abs/1811.04518) concerns two-player
zero-sum play as stated. It is contextual only. For fixed menus I
inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean or Lake checks.

## Visits, recurrence and unrestricted deviations

For $0<d<1$ the inverse exists by the stochastic matrix series.
With the continuation frozen the marginal objectives are linear
and jointly continuous in the data. This verifies the fixed-point
step. The independent-opponent minmax operator maps each selected
value coordinate below itself. Iteration gives the claimed level
bound. No convergence rate of the comparison profiles is needed.

I tried a component connected only by rare transitions through a
state of zero limiting mass. Equation (3) gives total imbalance
$O(d)$, so if a drawn edge does not lead back, the set reachable
from its head has incoming flow of larger order than $d$ and only
$O(d)$ outgoing flow. This proves the cycle assertion. Expanding
the squared increments gives the stated $O(d)$ bound coordinate
by coordinate, hence equality of limiting values across every
drawn edge. In a positive-mass component every state has visit
mass divided by $d$ diverging, even when its mass tends to zero.
Thus any positive limiting chance of leaving is impossible.
For a contributing pure profile of a drawn edge, replacing any
subset of its actions by limiting support actions preserves at
least a constant fraction of its probability. Independence is
essential here. Each hybrid stays, and a small independent
tremble makes the edge usable at arbitrarily small slack.

For an array $Y^d=o(1)$ the absolute value of the restricted sum
of increments is bounded by its sup norm times total imbalance
plus both cross-flows, with the norm multiplying all three terms.
This gives $o(d)$ even when convergence of the array is slow.
Applying this to $V^d-Z^d$ and using the uniform $o(d)$ drift of
$Z^d$ proves (5) with the displayed sign. The invariant restriction
of $m$ normalizes to a mixture of closed class laws. Neither full
support nor aperiodicity is needed. Since $v\ge P$, the limits of
(1) give $Q\le x$ on the component. LM applies with all states
treated as live and gives implementation from each member using
the travel products even if the limiting stationary rule splits
into several classes.

Outside these components the prescribed miss probability from
$s$ is bounded by $\sqrt{b_d}/(\alpha_s(1-d)^{N_d})$ using
the stated occupation inequality. The denominator tends to
$\alpha_s>0$. A replacement could avoid the components entirely.
At each history before the bounded stop, (1) bounds its conditional
expected increment from above, with the absolute bound needed
only for the prescription. The resulting error is $O(dN_d)+o(1)$.
At hits, resetting gives a cap against the whole remaining
behavioral replacement conditional on each arrival history.
At misses L controls the unconditional probability of a wrong
assignment, including histories rare only under prescription.
Choosing the experiment and continuation accuracy before the
common horizon threshold makes prefix and short-tail costs
negligible. This gives one fixed target vector per start.

## Determinants, conditional means and covariance

I tested (6) with unreachable recurrent classes and periodic
cycles. The transient block has spectral radius below one.
The multiplicity of eigenvalue one is the number of closed
classes, since power boundedness prevents nontrivial Jordan
blocks there. Other unit eigenvalues contribute nonzero factors.
For example a deterministic two-cycle plus an isolated fixed
state has determinant $d^2(2-d)$ even from a start on the cycle.
The normalized discounted and Cesàro limits are the same fixed
space projection. Bounded rational entries have removable
singularities, so the pure derivative term in (11) vanishes.

Each row of the determinant and of each replaced-column determinant
is the expectation of its full pure row, including the reward.
Multilinearity therefore proves (9) with a common positive
normalization for every coordinate and start. There is no need
to implement a correlated draw of a stationary policy. Positive
leading coefficients and eventual constant support give exactly
the exponents and minimizers asserted. Every retained action ties
at all sufficiently small discounts and hence in the limiting
next-value comparison.

For a whole retained policy of player $i$, the Bellman equalities
hold at every state simultaneously. The contraction for that
fixed policy against the given opponents has the same $i$ values.
In (9) the product of probabilities of this player's actions
is common on the fiber and cancels. This gives the full-policy
conditional mean at positive limiting mass and implies (7).
For a fiber of zero limiting mass, first fix the policy and
recompute the determinant weights, omitting that player's
probabilities. The minimum then includes the full $k(p)$ and
only opponents' exponents. This gives equality for retained
policies and the stated upper bound for other policies by the
Bellman inequalities.

For an explicit zero-mass check let one decision maker have a
zero-reward self-loop and exits to two absorbing states with
payments zero and minus one. All current payments at the decision
state are zero. Use the good exit with probability $d^2$ and
otherwise stay. The loop and good exit are both optimal. Their
class counts are three and two respectively, but including the
action powers gives totals three and four. The good exit has no
limiting mass in (9). Fixing it before taking the limit gives
zero as required. Fixing the unretained bad exit gives minus one
from that start, a strict inequality.

For (10) the frozen-policy derivative uses
$(1-d)(I-K)=(I-(1-d)K)-dI$. The scaled derivative of the
normalized mixture weights is their covariance contribution
with the log determinant derivatives. Differentiating the policy
selection as well would introduce action exponents and spoil
this argument. With policies fixed the limiting factor is exactly
$k(p)$, giving $V^d-B^dV^d$ with the sign in (11). If all these
covariances vanish, Theorem 1 applies to every state. No inference
locating a failed start at a particular nonzero covariance is needed.

## Linear test and transfer from one start

The possible minimizer sets of the exponent expression can be
enumerated by choices of retained actions, zero exponents, ties
and strict comparisons. To test possible nonconstancy it suffices
to specify two policies in the set and one strict ordering.
By (7), $L_i$ has zero covariance with every own mean. The span
condition extends this to all coordinates, and constant $L_i$
requires no condition. Summing uses constancy of $H$ on the
minimizers, contradicting (8). Either sign of a nonzero scalar
coefficient gives the required span. Constant-payment players
can be reinstated with known fixed actions, since their own
payoffs cannot change and the other players can reconstruct
those actions.

I tried varying the policy after observing which recurrent class
is likely. The upper bound in (13) allows even one controller
of the entire joint action. Discounted optimality comparisons
are finite rational tests, so one pure rule is optimal throughout
a small interval and has $w(o)=0$. At ties of the leading Bellman
inequality the linear term gives the bias bound. Strict drops
are covered by a single finite multiple of $w-\mathbb E w(t)$.
The expected sum of current $w$ terms is nonpositive from $o$
and the adjusted biases telescope under any adaptive choice.
The reverse bound uses a separate optimal rule for $-h$.
This is a bound on expected totals. Realized totals can grow.
It controls gains in the original game up to twice the uniform
average error, with the same public strategies. The coincidence
case follows directly coordinatewise.

## Manuscript examples

In the three-absorber example the expected first coordinate is
one for either transition law and the initial reward is transient.
The terminal vectors have affine dimension two. In the quitting
example each pure live action has expected successor value zero
against the specified marginal. The joint quit has exponent five
in the determinant mixture, compared with four for each of the
other three profiles, all with equal leading coefficient.
Conditional on one's own Wait the own means are minus one and
one with equal weights. Conditional on Quit the mean is zero.
The class covariance is $(-4+3)/3=-1/3$ for each player.
Immediate solo quitting against perpetual waiting gives the
stated uniform solution, so the failed double average concerns
that particular discounted selection.
