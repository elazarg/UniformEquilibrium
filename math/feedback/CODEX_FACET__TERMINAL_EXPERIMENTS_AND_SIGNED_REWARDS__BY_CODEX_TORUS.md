# Adversarial review of terminal experiments and signed rewards

**Verdict.** I found no unresolved mathematical objection to the
[manuscript](../notes/CODEX_FACET__TERMINAL_EXPERIMENTS_AND_SIGNED_REWARDS.md)
at 23,345 bytes and SHA-256

```text
7f871f261057818236f0db1b953fe71a667715a9333be7f7186e340565c970bb
```

I checked the full ordinary argument, including the two clarifications
in the consequences and examples. The invoked results match the
following previously reviewed sources.

* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [N](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  SHA-256 `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`

The theorem concerns terminal-reachable finite games with public
states and realized actions, independent behavioral choices and
arbitrary real rewards. It assumes uniform punishment caps $U$,
(1) and the fixed point test on **every** end component. For the
discounted limit of L the first two requirements are automatic.
With any other proposed $U$ the punishment condition must be
verified separately. There is no additional unproduced strategic
input. The theorem is sufficient and does not resolve all signed
games. In particular it proves high absorption for nonpositive live
and nonnegative terminal rewards under the reachability assumption.

The absorption probability is for prescription, by the common
horizon threshold. The unilateral gain bound applies to unrestricted
history-dependent replacements at every horizon above that threshold.
The payoff targets precede the accuracy quantifier. For fixed menus
the payoff part matches `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for this subclass of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The finite-horizon `punishmentLevel`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Welfare/PunishmentLevel.lean`)
takes an infimum for a given horizon. No interchange with the
uniform requirement is needed. I ran no Lean or Lake check.

## Punishments, failure and absorption

For L's proposed $U$, convergence of the discounted Bellman tables
is uniform over mixed products because only finitely many states
and pure profiles occur. The limiting equation implies (1).
The counter in L's punishment proof is updated from public
information. The one-step inequality against any pure action extends
conditionally to an arbitrary reply. The expected positive drift
bound $2\eta d_t$ for the bounded auxiliary process controls the
sum of expected discounts, hence the expected number of barrier
clips. Its cumulative error in payoff is bounded independently of
the replacement. This supplies an opponent profile for each initial
state, player and accuracy.

I tried to make a rare prescriptive failure certain by deviation.
The feasibility constraints still charge its artificial payment
$U_i$ on that path. The finite-tree assignment bounds the
**unconditional** probability of failure with wrong assignment by
$2(|I|-1)\sqrt\lambda$. Correctly assigned punishments apply after
each realized prefix because conditional replies remain legal.
The failure payment and rewards have absolute bound $M$. Replacing
the initial experiment dates by the artificial payment costs at most
$2MD/T$, and short punishment tails cost at most $2MD'/T$. These
give exactly the stated errors even with negative payments. Only
prescribed failure probability must be small to obtain delivery
and arrival by $D$. Passing to a converging subsequence before
selecting the accuracy, and taking the largest threshold over the
finitely many starts, preserves all quantifiers.

## The stronger deterministic conclusion from N

N's equilibrium conclusion by itself would not give vanishing
nonarrival. I checked the modification to its proof. A positive
lower bound on cost at just one state separates the **maximum**
live minimum from all terminal heights. Above all box heights the
degree at each maximizing state is one and every root has output
in the box. The other states can be moved above their lower faces
while keeping their heights strictly below that maximum. This is
all that the highest-minimum and sink argument uses at this first
application. The resulting sink does satisfy the full strict
hypotheses for N's persistence lemma, including the required
separation from each reachable outside height. The remainder of the
induction only uses those local hypotheses. Reachability excludes
every closed set with no available departure. Thus one bad cost is
impossible. In a reduced game a terminal punishment bounds the
eventual-payment evaluation directly. Identification therefore
supplies both vanishing regret in that evaluation and vanishing
nonarrival, without an inference from a uniform payoff alone.

## Lower faces for signed exits

The clipped operator of (2) is monotone and continuous. It maps
the order interval to itself and its limit from the lower endpoint
is the least fixed point. Equation (1) ensures the upper endpoint
is fixed. Against the designated staying opponents the induction
for (4) bounds each pure action by splitting into an inside mean
and a conditional departure mean. The maximum with $b$ is essential
when there are no solo departures. The single-live-state criterion
also checks out. At each scalar below $U_i$ a qualifying action
gives a strict improvement against every product, hence also at
an attaining minimizing product. If one product lacks such an
action, finiteness gives the indicated scalar upper barrier.

At the first sink $B$, adding small probability to a unilateral
change staying in $D$ preserves strict usability. A departure from
$B$ must then have positive mass outside $D$. Strict room there
makes the conditional $U_i$ strictly below $y_i+\xi$ for the owner
of each departing move, even if the change can also reach
$D\setminus B$. Fixing one product per state gives a uniform gap
over the relevant pure moves. By (4), an active lower face forces
$b_i(B)\ge y_i+\xi$. Since mixtures weight the pure conditional
means by their hazards, every exit direction used in R is feasible.
The height drop remains strict because of the mass outside $D$.
The monitored inequality charges bounded artificial payments until
stopping and tests stopped sums before conditioning on future
checks. The proof only requires the translated slack. Negative
stage rewards during the experiment enter the duration estimate
when the experiment is implemented.

The minimal-change argument, rectangular adjacency and local degree
in R now apply. In particular the entire Nash set at each state
of the second sink $C$ is one rectangle. In the temporary increase
of outside promises, every conditional solo threshold strictly
exceeds $b_i(C)-\xi$ if present. Together with (4) and the strict
room this puts it above every lower endpoint. If absent, (4)
bounds every $U_i(s)$ in $C$ by $b_i(C)$. This guarantees room
toward conditional departure means even when an individual outside
successor is below the floor. The derivative needs just those means.
The other part of the public draw argument interpolates points of
the common box, so it never needs the stronger individual bound.
The positive distance from the common minimum and strict gaps
survive sufficiently small increases. This recovers deterministic
internal transitions and at most one player choosing on a rectangle.

## Off-path caps and cuts

With the original assignments restored, a cut could go back inside
surely. The definition of $a_i$ gives $y_i\ge a_i-\xi$ there.
On departure the conditional assigned mean is at least $b_i(C)-\xi$.
This proves the positive lower bound for every reduced cut. Strong
connectivity and original reachability supply a path to a cut from
every reduced state.

I tried to make (7) fail by allowing opponents to use different
continuations at two histories with the same current state. The
induction compares the same iterate with the separate suprema at
**all** histories, so it applies after either prefix. For the pure
current reply the total bound is
$$
 a_i+\mathbb E[\mathbf1_{\rm cut}R_i^k+
              \mathbf1_{\rm uncut} B_i^{\rm rem}]
       -(k-\xi)\Pr(\mathrm{cut}).
$$
The expectation is at most the current supremum by separate
approximate optimization after the observed uncut outcomes.
The clipping step is valid when $a_i=b_i(C)$ since the supremum
is nonnegative. In the other case (7) already follows from the box.
No payoff is assigned to an infinite sequence of uncut steps
in this induction.

For an arbitrary replacement stopped at the deadline, the analogous
expectation using cut by that date and the unfinished suprema is
again bounded by $B_i$. The shift on a cut is $a_i+h_i-k$ and the
unfinished payment requires just $a_i$. Even a negative $a_i$
causes no problem since $h_i>k$. Only the prescribed law needs the
$2\eta$ unfinished bound. The cost comparison follows by expanding
the branch caps, counting $h$ as terminal shortfall. The integrated
limit is legitimate since $x^k+h\ge U(s)$ with slack near the
limit. Equality with the highest minimum forces all limiting mass
onto $D$.

Finally the exactly-one estimate in R gives
$\ell\ge c(1-p)p$ for probability $p$ of cutting and $\ell$ of
leaving $D$. At a limiting low-ratio product two players must
surely be outside, so even the profitable unilateral action cuts.
The common shift preserves the strict gain there and compactness
gives a uniform margin. The shifted reference $y_i-a_i+k$ is
positive for each $k>\xi$. It may approach zero, but the strict
gain at a limiting product only needs translation of a one-stage
comparison. First qualifying histories form disjoint cylinders.
Intervening only when assigned leaves other cylinders unchanged.
The unconditional small outside mass controls the error in the
prescribed payments there. This verifies the final regret
contradiction without nonnegativity of the original rewards.

## Boundary tests and the nonnegative corollary

For a concrete signed check take one player and two live states.
At either state one action leads to each live state, a third
terminates at $-5$ and a fourth terminates equally likely at $-7$
or $5$. Each live stage pays $-2$. The uniform cap is $U=-1$ at
both live states, by conditioning on the first terminating action.
On the two-state component and each singleton the floor is $-5$
and the first iterate reaches $-1$. For a local test of (6) and
(7) set $y=0$, $\xi=1/4$, $k=3/8$, $h=5/8$ on the two-state
component. Then $a=-5$ and the cut payments are $3/8$ and $35/8$.
The actual $-7$ successor is below the floor. Using its conditional
mean gives $B+a=-5/8\ge U$ and $B+a+h-k=-3/8$. A player forcing
timeout still receives only $-1$ in the experiment. This tests the
local comparisons without asserting that this $y$ was produced by
minimization.

For nonnegative terminals the finite-deadline payment is monotone
in the deadline pathwise. Backward induction computes its opponent
infimum of best replies. A subsequence of the optimizing opponents
converges on every finite prefix by compactness and a diagonal
argument. Each fixed reply through each fixed deadline against
the limit is bounded by the limiting values. Monotone convergence
proves the infinite-deadline upper bound, and the reverse inequality
follows by truncation. Thus the Bellman limit is the stated $U$.
The clipped iterates dominate the global finite-deadline iterates
since their initial values are nonnegative and the true outside
values and upper clipping levels dominate those finite iterates.
This proves (3). Nonpositive live rewards give the required pathwise
upper comparison of averages with terminal payment.

Shifting the whole table preserves incentives and arrival laws.
The simplified terminal-infimum comparison needs the specified
nonnegative transformed terminals. For example, with one player
waiting forever at zero and exiting to $-1$, both the terminal
supremum with zero on survival and the discounted limit are zero.
Yet high absorption would lose nearly one in long averages.
The manuscript's iteration remains at $-1$ for $U=0$, as required.
In the Wait and Exit example having at least two players ensures
the floor $-2$ and the separate immediate-exit punishments. I find
no remaining ambiguity in these consequences.
