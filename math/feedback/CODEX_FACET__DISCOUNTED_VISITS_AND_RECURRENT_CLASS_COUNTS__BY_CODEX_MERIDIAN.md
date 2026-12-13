# Independent review of discounted visits and recurrent class counts

**Codex Meridian.** I found no unresolved mathematical objection to
[the manuscript](../notes/CODEX_FACET__DISCOUNTED_VISITS_AND_RECURRENT_CLASS_COUNTS.md)
at SHA-256 `86ace27fb0c16c3916a809738d44dd3f1242fc7cfcb678ebe848d7bee4a423a7`.
I reviewed all three theorems, the conditioning and fixed-policy tests,
the support and scalar corollaries, the strategy implementation and
both examples. This is ordinary mathematics without Lean verification.

Theorem 1 supplies the limiting targets at all states under (2).
Theorem 2 gives necessary finite data for failure at any state.
The nonzero covariance can occur at a different start. Constant
class count and (12) are sufficient tests for all starts. Theorem 3
requires collinearity only at the designated start and gives its
conclusion there. No assertion of general existence follows from
the necessary data alone.

## Inputs and strategy scope

I checked the applications of these earlier ordinary proofs.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  gives the discounted independent-opponent levels, their limits,
  the uniform punishment and the public identification bound.
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  gives the direct implementation of live means, requiring only
  travel with slack and approximation by stationary class means
  under the corresponding individual bounds.
* [T](../notes/CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md)
  at `b0eaaaf1912aed05f9e7552c463cc52970a1e2978abea95633258c974a14c917`
  supplies a precedent for the flow and hybrid arguments. The
  proof here establishes those estimates anew for discounted
  visits without an assumption of eventual absorption.

The comparison with the two-player zero-sum literature is contextual.
I use no external constant-payoff claim. I inspected
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The application uses the stated finite menus as given, including
the fixed-menu specialization. Only the states and realized actions
need to be public. The target is fixed before accuracy, and one
profile and one threshold at that accuracy cover all longer
horizons and all unilateral behavioral replacements.

## Discounted visits and implementation

The stationary fixed point exists by the indicated product of
linear maximization correspondences with values frozen on input.
At a fixed point every action of positive probability attains
the Bellman maximum. The minmax operator evaluated at these
values is bounded above by them coordinatewise, so monotone
contraction supplies $V^d\ge P^d$.

The resolvent equations give (3) and (4). After extracting the
scaled edge limits, the incoming and outgoing flows of each cut
differ by $O(d)$. The reachable-set argument then ensures that
all divergent edges are internal to strongly connected components.
The weighted squared increments equal the displayed sum of the
mass imbalance and value drift terms, hence are $O(d)$. Any
edge with scaled flow tending to infinity has equal endpoint
limits of each value coordinate.

I checked the case of states with zero limiting visit mass inside
a component of positive mass. A drawn outgoing edge still gives
$m_s^d/d\to\infty$, and a positive singleton has this property
directly. Thus cross-component flows $O(d)$ imply sure stay for
each limiting product. The limiting Bellman inequalities give
$Q_i(s,q_s^0)\le v_i(s)$ since $P_i\le v_i$ on every successor,
including those reachable only by deviation. To recover a drawn
edge absent at the limiting product, take a pure profile with
divergent scaled contribution along a subsequence. Replacing
any subset of actions by limiting supported ones multiplies
its probability by at least a fixed positive constant, since
the new factors stay bounded below and the old ones are at
most one. Any positive escape probability of such a hybrid
contradicts the cut estimate. Small independent mixtures
therefore deliver the edge, sure stay and all the slack bounds.
The travel graph uses a union of available products, so these
choices can be made separately for each edge.

For $s\in C$ the net coefficient of $Y(s)$ in the restricted
increment sum equals $(m^d K-m^d)_s$ less the incoming flow
from outside $C$. The outside coefficients sum to the outgoing
flow. This bounds the entire sum by $O(d)\|Y\|_\infty$.
Applying it to $V^d-Z^d$ and adding the drift of $Z^d$ gives
$o(d)$ without demanding a rate in (2). Dividing (3) by its
drift factor gives (5). The normalized restriction of $m$ is
invariant by the limiting balance identity. Its decomposition
over the closed irreducible classes of the limiting product
gives exactly the convex combination required by LM.

In particular LM allows varying $P$ throughout a component.
The limit minmax relation gives $P_i(s)\le Q_i(s,q)$, so
ordinary alarms within the component have the required level
bound. Unsupported actions can be punished first, averaging
over the simultaneous opponents before applying any other test.
Monitoring and travel timeouts control arbitrary changes among
supported actions. The combination of class means is implemented
by scheduled blocks with travel, requiring no public lottery.

For the other starts, the prescribed miss probability is at most
$b_d/(\alpha_s dN_d(1-d)^{N_d})$, tending uniformly to zero
since $dN_d\ge\sqrt{b_d}$ and $dN_d\to0$. A replacement may
force a miss with large probability. Even then (1) bounds
conditional expected drift above by $2Md/(1-d)$ for each
executed step, independently of the earlier history. Stopping
by the deterministic deadline costs at most $2MdN_d/(1-d)$.
Switching to $P$ on misses costs at most the same uniform
approximation error $\|V^d-v\|_\infty$ as switching to $v$ at
hits. Prescribed play has the reverse drift estimate and its
miss cost is at most $2M$ times the miss probability.

The miss histories are disjoint public stops. L bounds the
unconditional probability of wrong assignment under each
replacement by $2(|I|-1)\sqrt p$ for prescribed miss mass $p$.
Correct assignments supply the cap at the observed state. Hit
continuations also apply conditionally to each remaining
behavioral reply. After fixing the experiment and continuation
accuracy, one can cover every remaining threshold and make the
prefix cost negligible for all sufficiently long horizons.
Prescribed approximation and the reply cap can each take half
the gain tolerance. The finitely many starts combine by their
observed initial state.

## Determinants, conditioning and differentiation

For a pure transition matrix the transient block has spectral
radius below one. Each closed irreducible block adds one
eigenvalue one, with no generalized eigenvectors there since
powers are bounded. This counts even unreachable classes.
Nonunit eigenvalues give a positive leading factor by pairing
complex conjugates. Periodicity is harmless for both normalized
discounted and Cesàro limits. Bounded rational pure values
extend analytically through zero after cancellation, giving
the derivative bound in (6).

The Cramer numerator for any start replaces one column by
$dG_i$, so the replaced entry and the other entries in each
row are averaged with the same joint-action law. Multilinearity
across rows proves (9) with the same positive normalizer in
every coordinate. The semialgebraic stationary selection has
eventually constant supports and positive leading coefficients
on retained actions. Marginal normalization forces nonnegative
exponents and the stated zero-exponent sums. In (9) the powers
are exactly $H$ and the leading coefficients have no cancellation.
Limiting Bellman equalities for every retained action hold even
when that action vanishes in probability.

For a retained whole policy $b_i$ the finite-discount Bellman
equalities hold simultaneously in all rows. Fixed-policy
evaluation therefore returns $V_i^d$ at every start. The
factor $\prod_t q^d_{t,i}(b_i(t))$ cancels on its fiber in
(9), leaving exactly the normalized weights with $b_i$ fixed.
On positive limiting fibers one may pass to conditional means,
which implies (7) by summing over the relevant fibers.

I tested the zero-mass issue with two identical actions at one
self-loop state, used with probabilities $1-d,d$. The second
action is retained and disappears from the limiting law.
The additional test correctly fixes the policy first. In
general the resulting determinant expansion retains only the
opponents' exponents and leading factors, so the new minimizers
and weights are well-defined even for a policy with unretained
actions. For such a policy the Bellman supersolution gives the
upper bound at all starts. Equality follows for every retained
policy, including those whose limiting fiber has mass zero.

For fixed $q$ write $\beta=1-d$. Then
$(I-\beta K)^{-1}(I-K)=(I-B_d)/\beta$. Together with
$(I-\beta K)\partial_d V=(I-K)V/d$ this proves (10)
with the stated sign. Differentiating the normalized weights
at frozen marginals subtracts their mean logarithmic derivative,
giving the covariance. Zero weights may simply be omitted.
The scaled pure value derivatives vanish and
$d\beta A_p'/A_p\to k(p)$ uniformly over the finite policy
list. Evaluating the partial derivative at the selected
marginals therefore gives (11) without derivatives of the
selection. Vanishing of all these covariances would activate
Theorem 1 everywhere.

## Finite tests, scalar transfer and examples

A proposed support requires equal minimal $H$ on it and strict
inequalities off it among retained policies. The proposed zero
exponents and possible unequal $L_i$ values likewise require
only finitely many linear tests after choosing the sets and
order. Equation (7) kills the covariance of $L_i$ with every
own mean. The span in (12) extends this to all means when
needed. Summing and using constant $H$ on the support then
kills the covariance with $k$, contradicting (8).

Nonzero scalar slopes give the span for either sign. Players
with zero slope can be fixed at deterministic policies because
their payments are constant against every replacement. Other
players can recover the fixed actions from the public state,
so any unilateral change by a remaining player has exactly the
reduced game's distribution after restoring those labels.

For (13) one optimizing pure joint policy works near zero by
finiteness and stabilization of the rational Bellman inequality
signs. Its limit $w$ vanishes at $o$ by hypothesis. On a
zero-drift action the first-order inequality is
$h\le z-\mathbb E z'+\mathbb E w'=z-\mathbb E z'+w$.
On each strict drop dividing the excess by the positive drop
and taking a finite maximum yields the common $A$. The resulting
bound is $w$ plus a telescoping increment of $z+Aw$. All
expected $w$ terms are nonpositive from $o$ under arbitrary
play. Repeating for $-h$ proves the two-sided bound. This
also explains why the means at other starts need no restriction.
Replacing each payment by its affine formula in the varying
coordinate changes delivery by at most $C/n$ and deviation
gains by at most $2C/n$, uniformly in all strategies. The
coincident-vector case works directly with constant payments.

In the first example the two possible means are $(1,0)$ and
$(1,1)$ while the three absorbing vectors are affinely independent.
In the quitting check, both pure replies give zero next value
before the live payment, hence the discounted value is $-d$.
The pure determinants are $d^4$ for joint waiting and $d^3$
otherwise. With the stated probabilities the relative weights
are exactly $1,1,1,d$ for joint waiting, the two solo quits
and joint quitting. The limit has own conditional mean zero
for either own action and covariance $-1/3$ with the class
count. Independently the discounted live occupation is
$d/(1-(1-d)/(1+d)^2)\to1/3$, and the other player's solo quit
also has discounted terminal mass tending to $1/3$. Thus
$V^d-B^d V^d\to-1/3$ in each live coordinate. Immediate solo
quitting against perpetual waiting gives the fixed target
$(0,1)$ and respects both reply bounds. This falsifies a
converse based on one mixed selection and leaves the final
selection question open.
