# Adversarial review of two destinations and discounted spread

**Verdict.** I found no unresolved mathematical objection in the
29,671-byte [manuscript](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md)
at SHA-256

```text
8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4
```

I checked the local restriction on line outcomes in a smallest
failure, the extra restriction in the tied case and the
existence theorem including its stronger all-$\theta$ test.
The local assertion concerns every possible successor, including
one reached only by a profile outside the eventual prescription.
The existence result requires the stated nesting restriction on
marks. The last example obstructs the two finite requirements
in general and is itself solvable.

I checked the fixed-menu target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
Each start has a fixed vector before choosing an accuracy.
The estimates must cover all longer expected averages and all
unilateral behavioral replacements. This review concerns ordinary
mathematics only. I ran no Lean or Lake checks.

I checked the interfaces against these previously reviewed versions.

* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md),
  SHA-256 `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
* [Controlled states](../notes/CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md),
  SHA-256 `da6eca3a79102f0a461012d4512d388fa1d66846fc9427e18cfc26930b1be3c3`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

## Can a mean-preserving spread buy the penalty?

I tested the case of opposite successor differences canceling
in the mean, with a large self-loop probability. Conditioning
on departure divides both the expected difference and the
absolute spread by the same fixed $1-\nu(u)>0$. Hence (4)
loses only a finite factor and (5) survives. For coordinates
other than $j$ the correction leaves at least
$dC-(1-d)Cd\ge0$ per unit redirected.

For $j$ the two slopes of $f$ are $1-\delta$ and $1+\delta$.
It is increasing and convex, lies below the identity on the
original reward interval and loses at most $2M\delta$ there.
Jensen applies to a mixture that picks the original stage
reward with weight $d$ and the successor level otherwise.
The possibly very negative **new** stage reward is never
used in this interval bound. Keeping true terminal prices
only improves the comparison. At the transformed continuation
prices the correction per unit redirected, divided by $d$,
is at least
$$
 -K+(1-d)\left(-C+
     \delta\,\mathbb E_\pi |P_j^d(t)-P_j^d(u)|/d\right).
$$
This tends to positive infinity for each fixed $K,\delta$.
Monotone contraction then gives a lower bound within
$2M\delta$ of the original levels on retained states in
the discount limit. The reduced game at that $K$ is independent
of $\delta$, so one can send $\delta$ to zero before varying
$K$. No rate uniform in the penalty is required.

## Adaptive replies and live means after redirection

The best remaining reduced payment at every public history
dominates the reduced level by backward induction, even for
histories unreachable under prescription. Fix a retained
history and the realized profile. Assign its exit prices
$v$ and use $F=\mathbb E_\pi v$ for the entire trip.
A supported unilateral action preserves each live probability
and thus has zero terminal probability. Its expected next
price is $\nu(u)F+(1-\nu(u))\mathbb E_\pi v=F$.
For an unsupported move the expected original stop payment
is at most $Q_i(u,q)$ before observing the other actions.
Nash and (4) at the limit give
$Q_i(u,q)=\mathbb E_\nu P_i\le\mathbb E_\pi P_i\le F_i$.
A timeout also respects the cap. This is conditional on
each earlier original history, so information about actual
entry to $u$, its duration and previous intermediate actions
cannot raise the reduced best payment. Geometric tails need
only keep prescribed timeouts rare. At fixed $K$ the cost
of repricing rare failures vanishes, and L's unconditional
wrong-assignment bound and punishment estimates of E apply.

If no fixed penalty supplies the bounded experiments,
minimality and LM give live data at large penalties. The
targets are bounded above independently of $K$ and below by
the comparison of levels. In particular
$K\alpha_K\le2M+2\epsilon_K$. Only $\alpha_K$ must vanish.
Preserving the balance vector, original rewards and entry
mass in the finite compression also preserves the corrected
mean for each $K$. Each positive limiting atom avoids $u$,
so the limiting balance is original balance. The negative
correction can leave a finite deficit, which gives the
desired inequality $w'\ge w$. R's extreme point argument
uses at most one product per positive state in each extreme
array, with a single closed class by extremality.

I tried making every connecting edge vanish in this limit.
The finite-$K$ allowed products remain available for travel
since the original $Q$ is dominated by the reduced $\bar Q$
even after pure unilateral changes. If any such product can
lead to $u$, reduced closure forces the entire support of
$\pi$ into the live set. The product $q$ at $u$ supplies
the missing paths and has $Q\le\mathbb E_\pi P$.
The resulting slack at target $w'$ is at most
$\epsilon_K+\|w^K-w\|_\infty$. Thus the live construction
does not rely on connectivity of the limiting atoms alone.

## Strict endpoints

If all slopes are $O(d)$, every pure profile is Nash at the
limiting successor prices. The discounted comparisons differ
by $O(d)$ across profiles, giving (4) for each one. A terminal
branch can be selected directly. Otherwise any untied successor
has a fixed positive probability under some pure profile.
The extended scaled limit of its difference has infinite
absolute value, which gives (5) despite any cancellation in
the mean.

With strict slopes, a signed-$k$ best reply for a strict
player maximizes that player's discounted successor comparison
for all small $d$. Comparing with any other action costs
at most $2Md$ after including current rewards, enough for
(4). The other slopes have bounded scaled range. Supported
indifference in the auxiliary game preserves expected $k$,
hence each live probability, and every nonzero limiting slope
has the prescribed sign. Positive terminal mass gives (3)
by convergence. If neither this nor (5) applies, all successors
charged by the product are tied. An interior $k(q)$ would
then expose the full support of both endpoints. Both endpoint
terminal masses would vanish by nonnegativity, forcing all
slopes to be $O(d)$. This proves the endpoint alternative.

After reversal a strict player $j$ prefers zero. This is
automatic for opposite strict signs and follows from the
choice of endpoint for a common sign. The entire zero law
is tied, so $P_i^d(u)=B_i^d+O(d)$. If no action forced zero,
uniform opposing marginals would give a common positive
minimum expected $k$ by finiteness. The discounted upper bound
would then give
$$
 \frac{P_j^d(u)-(1-d)B_j^d}{d}
       \le M+\lambda(1-d)\Delta_j^d/d\to-\infty,
$$
contradicting boundedness.

I tried allowing opponents to approach a boundary so fast
that a nonforcing move remained competitive. For each **fixed**
full-support product its expected $k$ is bounded below over
the finite nonforcing actions when there are any. Hence
eventually a discounted best reply forces zero. The maximum
current payoff on forcing actions is at least $l_j$ there
by taking the limit. This continuous finite maximum has the
same lower bound on the closure. For every other player all
own actions face the common law once $j$ is restricted.
At a restricted current Nash product the floors thus hold
simultaneously. Each discounted deficit is $o(d)$ by the
definition of $l_i$, and $j$ cannot improve the limiting
successor payoff outside the restriction since $\Delta_j\le0$.
This supplies exactly E's two inputs.

## Two implementations and preservation under induction

In the tied case subtracting the common intercept and dividing
by $d$ gives uniform convergence of the adjusted arrays.
The independent-opponent minmax is Lipschitz, giving (6) and
the one-sided estimate (7) for $\lambda$. Equal expected $k$
gives the same transition law for $q$ and $\lambda$. If that
law is a self-loop, every positive-weight pure profile stays,
and (7) bounds the mean current reward below by $p$.

Otherwise the arithmetic trip calculation can use the fixed
average reward under $\lambda$ with kernel $\nu$. The
discounted deficit sums to $o(d)$ by the geometric tail.
E's first-order expansion uses the bounded second moment,
and contraction at weight $C_*d$ turns $o(d)$ into $o(1)$.
Bounded experiments instead use the product $q$ and ignore
trip rewards. Both calculations use identical exit laws.

A pure profile charged by $\lambda$ could keep play at $u$
forever despite $\nu(u)<1$. This poses no problem for live
data. The pure profiles stay in the enlarged set and each
has $Q=p$. The product $q$ gives travel out. Splitting the
expected counts at $u$ in the proportions of $\lambda$
preserves every inflow and gives exactly the prescribed
total reward in expectation. Decomposition of balanced
counts permits separate stationary classes, even a singleton
self-loop. The conditional bound on $C_*$ makes the correction
coefficient nonnegative in expectation at each fixed start,
profile and endpoint. Pooling before dividing by duration
gives $w'\ge w-2C_*\epsilon\mathbf1$. No step requires the
players to draw a correlated profile from $\lambda$.

Redirecting entry to a fixed law acts linearly on outcome
vectors, including the unconditional terminal contributions.
The trip reward gives the old stage reward coefficient
$1/C_*$ and an affine correction on a line. For
$g'_i=\gamma g_i+b_i+a_i k$, the new test at $\theta'_i$
is the old test at $(a_i+\theta'_i)/\gamma$ with positive
rescaling and constant shift. This preserves both requirements
for every price slope. A collapsed line qualifies separately.
For the stated payoff form, a signed-$k$ Nash product is
also Nash for the adjusted rewards, even at zero total
coefficient, and its own law meets both requirements.

Making a solved state terminal also transforms outcomes
linearly and preserves every old terminal branch. For a
reduction removing an unmarked state, lift all reduced
staying profiles. If any enters $u$, its fixed exit law
must stay inside the reduced component, and the supporting
profiles at $u$ keep play inside the enlargement. Every
edge lifts, inclusions persist, and marked intersections
are unchanged. This verifies subclass minimality for each
smaller game, including every fixed penalty. All-marked
games meet the nonnested criterion.

## Examples

At the terminal-branch state a fair opponent gives a change
from zero to one half in termination probability between the
two pure actions. The zero-price matching-pennies comparison
therefore fails E's uniform test. The two nested components
have the same single mark.

In the additive $k$ matrix the row and column increments
are $3/5$ and $2/5$. Thus only pure products preserve $k$
within support. The proposed weights put one half each on
match and mismatch and yield $(1/2)(2/5)+1/5=2/5$.

In the final table the row and column maxima attain minima
zero at $2/3$ and $1/3$ respectively. The payoff sum is
$-1$ except at $11$, forcing that profile to have positive
mass, while its first payoff is negative so it cannot have
full mass. An interior probability of $11$ requires mixing
against positive opposing probability of one, violating
support preservation. The eventual zero payment still
solves this game.
