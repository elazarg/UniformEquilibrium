# Adversarial review of charges for time and joint exit laws

**Verdict.** I found no unresolved mathematical objection to the
24,589-byte [manuscript](../notes/CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md)
at SHA-256

```text
b0eaaaf1912aed05f9e7552c463cc52970a1e2978abea95633258c974a14c917
```

I checked the necessary conditions under the absence of a
trap for $j$, their simultaneous use on all components with
positive scaled occupation, the sufficient test with strictly
subsidized opponents, the nested example and the version with
continuous bounded charges. The data may depend on the charge
choice. Within one construction the **same departure law**
has to satisfy all coordinates for the given component.
This is an ordinary mathematical review. I ran no Lean or
Lake checks.

I used previously reviewed
[F](../notes/CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md),
SHA-256 `e83eb97f23d2a58cc6971ec562f788efa37d1131790eb0b5f839c9888d0db23a`,
for deletion and forced termination, and
[L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
for levels, identification and uniform punishment.
For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).

## Duration, signs and the two limits

At fixed $\rho$ the rank argument in F gives a uniform
geometric tail even against adaptive opponents. This gives
uniform truncation for the **expected duration** as well
as the terminal reward. At fixed input products and charges,
the one-step objective is linear in the new marginal. The
stage charge is constant across its actions. These facts
give the required compact convex values and closed graph
for Kakutani.

With positive $c_i$ a cost the net value is terminal reward
minus the cumulative charge. Thus the prescribed mean next
net value minus the current one equals $+\delta c_i$.
Iterating the inequality for the admissible uniform reply
of $j$ gives a net lower bound $-M-\delta L_0$.
The prescribed net upper bound $M-\delta\mathbb E_sD$
then gives (4) at each state.

I tried letting a rare action lead to a class with very
large residual duration as $\rho$ decreases. At fixed
$\delta$, let $L=\lceil2(2M/\delta+L_0)\rceil$.
Conditional on still being live after any block, stationarity
and the bound from **every** state give chance at most
$1/2$ of surviving the next $L$ steps. This supplies
uniform integrability and passes to the limit on finite
blocks. Hence the convergence of products gives the stated
convergence of means and durations. Approximating each
pure action by its constrained version gives (5) after
removing the floor. Termination under arbitrary replacements
of $j$ at this limit would be an unwarranted inference.

For $i\ne j$ with a subsidy, the response maximizing the
expected next level is feasible at positive $\rho$ and
gives a bounded submartingale in $P_i$. It terminates
almost surely, so its expected terminal reward covers
the level, and the subsidy has favorable sign. For a
player without a trap, maximizing $P_i$ among maximizers
of a positive limiting deficit gives the two successive
equality conditions in the proof. Every reply attaining
the level would stay on this set surely. Thus all the
claimed level comparisons hold.

## Short deadlines and unrestricted replies

At $w(o)=0$ the prescribed failure probability is at most
$w^n(o)/(\sqrt{w^n(o)}+\sqrt{\delta_n})$, while
$\delta_n N_n\le\sqrt{w^n(o)}+\sqrt{\delta_n}+\delta_n$.
The expected stopped reward approaches $u(o)$ even if the
late paths have very different terminal means. Under any
history-dependent replacement the conditional drift of
$v_i^n$ at each played step is at most $\delta_n K_i$,
where $K_i$ bounds the absolute charge. At a live stop
substituting $P_i$ costs at most $\|v^n-v\|_\infty$
once by (1). Thus even a replacement causing certain
deadline failure respects the cap. L bounds the
unconditional probability of wrong assignment under
that replacement. The deterministic prefix and common
punishment threshold can be absorbed into all sufficiently
long averages for the selected accuracy. The fixed
target is $u(o)=v(o)$ and the same profile and threshold
cover all unilateral behavioral strategies and longer
horizons. The assumption of failure at the given start
therefore forces positive $w$ there.

## Infinite counts, horizons and travel

For any live set the difference between cumulative
departures and entrances is its initial probability,
since each sampled chain ends outside. After passing to
extended limits for finitely many counts, a nonreturning
infinite edge would enter a reachable set with bounded
outflow. Hence every infinite edge is on a cycle, and
all cross-component counts are bounded. Averaging over
initial states is only an operation on expectations.

I checked the effect of large counts on small price errors.
For one coordinate $Y^n$ with conditional drift $d_s$,
the expected sum of squared increments is the expected
change of the square from start to terminal minus
$2\sum_s F_s^n Y^n(s)d_s$. For $u^n$ the drift vanishes,
for $w^n$ it is $-\delta_n$, and for $v_i^n$ it is
$\delta_n c_{s,i}^n$. The arrays are bounded along the
sequence and $\delta_n\sum_sF_s^n$ is bounded. Thus a
fixed nonzero limiting difference across an edge rules
out infinite expected count. For (6), the contribution
of a single stretch is bounded by twice the sup norm of
the array error, independent of the stretch length.
The expected number of stretches is uniformly bounded
for any union of components. This avoids a rate assumption
relative to $\delta_n$.

On the maximum set $A$ the sign in (7) comes from reversing
the negative drift of $w^n$. Its outgoing differences are
at least a fixed positive gap and its expected departures
are at least $|A|/|S|$. This identifies a component with
$a_C>0$. Even a state with $a_s=0$ in such a nonsingleton
component has diverging visits by its infinite outgoing
edge. On a singleton the positive $a_C$ suffices directly.

An infinite edge has a pure witness with unbounded count
on a subsequence. Replacing any of its coordinates by a
limiting support action costs only a fixed positive factor
in probability, by independence. Positive escape probability
on any hybrid would contradict bounded outflow. Independent
small perturbations toward the witness thus stay in $C$
and preserve $Q\le v_C+\eta\mathbf1$ by continuity and
$P\le v$. This proves the stated travel property even
when all the connecting probabilities tend to zero.

## Minimal switches and the joint law

For support sets $U_i$ at $s$, the occurrence count for
a specified group is
$$
 F_s^n\prod_{i\in B}q_{s,i}^n(\beta_i)
         \prod_{i\notin B}q_{s,i}^n(U_i).
$$
A departing group has a fixed positive lower bound on
conditional departure probability whenever used at large
indices. Hence its count is bounded. For a group with
positive limiting count, restoring any nonempty collection
of switches multiplies that count by a diverging factor,
so no proper subchange departs. Its switched actions are
all best replies by (5), including those of $j$ because
the floor was already removed. All group counts needed
here admit simultaneous subselection over the finite
list of components.

I tried weighting groups by their occurrences when their
exit probabilities differed. Only occurrences times their
conditional departure probabilities give the cross-component
flow. That flow has finite positive total $B_C$, at least
$|C|/|S|$. With this normalization (6) and (5) give the
three mean differences in order
$-a_C/B_C$, zero and $+c\,a_C/B_C$ for constant charges.
The same reasoning works off the maximum whenever $a_C>0$.
A solo best reply earns its owner's current price also
conditional on departure, since the complementary branch
retains that price.

## Sufficient test and nested example

Since $v_j=u_j-w$, the maximum terminal reward bounds
all live prices for $j$ from above. Cases 1 and 2 cannot
supply the required strict increase. In case 3 a solo
exit of $k$ identifies $v_{C,k}=d$. All other solo exits
of $k$ in the law give that same conditional owner mean,
and the remaining switches have mean at least $d$ by
the level bound. This contradicts the strict negative
drift for the subsidized $k$. The choice of $k$ need
only be made for one exit improving $j$.

In the example Cash and two Yes with Stay bound $P_j$
from opposite sides at one. Cash prevents a trap. Stop
and Cash give the corresponding two bounds for $P_k$.
At a staying product at least one of the two Yes actions
has zero probability. A new Yes can thus be a solo exit
or part of a pair. In either case departure through that
event pays zero to $j$. At a singleton a change to Move
already departs by itself. On the pair no such change
is needed for an opposing exit. Stop alone always departs
at owner price one, and all other minimal exits give at
least one to $k$ including on live destinations.

With $a=\rho/3$ the constrained per-step terminal hazard
is $2a-a^2$, and the unconditional terminal contribution
for $j$ is $4a-3a^2$. The ratio exceeds one and tends
to two. Continuing is strictly better than Cash, the
opponent $k$ is indifferent, and a lone Yes has no
effect. Omitting Cash gives three eventually against
the fixed opponents. The immediate Stop prescription
also solves both starts directly, since $j$ gets the
maximum terminal payment, $k$ cannot induce two Yes,
and neither remaining player affects the outcome alone.

## Variable charges

Input charges are fixed when evaluating a marginal reply.
Adding their continuous update to the fixed point map
preserves convexity of each output and the closed graph.
The bound $|v_i-u_i|\le K_iw$ comes from summing charges
to absorption. For a player with a trap, a positive
deficit at positive $\rho$ implies nonpositive charge
until exit from the strict deficit set. The maximizing
level reply then makes $P_i-v_i^{\delta,\rho}$ a
submartingale up to that exit. Boundedness for fixed
parameters and almost sure exit contradict its positive
initial value. No condition on the charge after exit
is needed.

Finally the scaled visit equations discard the initial
mass and bounded incoming flows. They give
$a_t=\sum_{s\in C}a_s K_s(q_s)(t)$ on $C$.
Normalization yields an invariant distribution, possibly
with zero weights. The drift is weighted by these scaled
visits before division by the departure count, giving
$b\sum_s\lambda_s c_s(v,u,w,q)$ as claimed.
