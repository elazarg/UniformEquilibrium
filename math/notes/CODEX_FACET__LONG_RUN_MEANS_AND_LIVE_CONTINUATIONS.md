# Long-run means, finite deviations and live continuations

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We consider arbitrary finite stochastic games, including nested
end components. Can an equilibrium for a single long-run evaluation
give a uniform equilibrium payoff even if conditional expected
averages do not converge? The answer here is yes for any common
positive linear generalized limit of expected Cesàro averages.
In fact a smaller family of tests suffices. We also show how
a positive probability of never reaching a terminal forces a
solution realized by staying in a set of live states. This will
allow artificial stopping at a state of a smallest counterexample.

## Result

There are finitely many players $I$, states $S$ and nonempty
action menus. A stage at $s$ with joint action $a$ pays
$g(s,a)\in[-M,M]^I$, $M\ge1$, and has a prescribed successor
law. States and realized actions are public. The players use
independent behavioral randomization conditional on the history.
No further signal or observation of private mixes is assumed.
A designated terminal is a state with fixed perpetual rewards
and a self-loop. Call the other states live. Terminals need
not exist. Take the player set nonempty, since otherwise the
conclusion is immediate.

Fix a starting state. Write $A_T$ for the random average of
the first $T$ stage rewards and $g_T(\sigma)=\mathbb E_\sigma A_T$.
Let $\Lambda$ be a positive linear functional on bounded real
sequences agreeing with the ordinary limit on convergent sequences.
It has norm one. Such functionals exist by the Hahn–Banach
extension of the limit with norm one, since preserving the value
one on constants then gives positivity. Define the vector
$$
              U(\sigma)=\Lambda_T\,g_T(\sigma)
$$
coordinatewise using the **same** functional for everyone, applied
after expectation and averaging. It need not select values along
a prescribed subsequence. No probability on paths other than the
ordinary countably additive play law is used.

**Theorem.** For any fixed $\Lambda$, a vector $v$ is a uniform
equilibrium payoff if and only if for every $\epsilon>0$ there
is a behavioral profile $\sigma$ satisfying
$$
 \|U(\sigma)-v\|_\infty\le\epsilon,\qquad
 U_i(\tau_i,\sigma_{-i})\le U_i(\sigma)+\epsilon             \tag{1}
$$
for all players and unilateral behavioral replacements. On
the right one may even choose a different common functional
for each accuracy.

The uniform conclusion means that for each $\epsilon>0$ there
are a profile $\pi$ and a threshold $N$ with
$$
 \|g_T(\pi)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\pi_{-i})\le g_{T,i}(\pi)+\epsilon
$$
simultaneously for every $T\ge N$, $i$ and $\tau_i$. The
conversion can change the profile. The implication to (1)
is immediate by positivity. In the converse the hypotheses
use only one scalar test for each replacement and do not
require convergence of its payoffs.

For example, one may use a fixed profile per accuracy which
is an approximate equilibrium along an unbounded subsequence
of horizons with prescribed averages approaching the target
to that accuracy. Applying any generalized limit to the
sequences restricted to that subsequence gives (1). The
subsequence must be common to all players and replacements.
Choosing a fresh equilibrium profile at each horizon does
not give this hypothesis.

## Levels and finite tests

Use the discounted minmax limits $P_i(s)$ from
[the live payoff proof](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
(**L**), defined by its equation (1). We use two facts with
the precise information conventions here.

* Opponents can cap $i$ at $P_i(s)+\eta$ in expectation over
  every sufficiently long finite horizon, uniformly over
  replacements, as proved in L.
* Against any **given** profile of opponents, $i$ can obtain
  at least $P_i(s)-\eta$ over all sufficiently long finite
  horizons with one reply. Indeed apply the same scalar
  counter calculation under “Uniform punishments” of L with
  $r=g_i$ and $w_d=P_i^d$. At each history choose a pure
  action maximizing the conditional expectation of
  $d g_i+(1-d)P_i^d(s')$ for the current value of $d$
  against the opponents' specified product there. By the
  Bellman equation this expectation is at least $P_i^d(s)$.
  This is the conditional inequality used by the counter,
  with unchanged derivative and boundedness estimates.
  The opponents' strategies can be used to construct a best
  reply. Random choices need not be observed before acting.

For a given $\sigma$ write $h$ for a finite public history
through its current state $s(h)$, just before the next stage.
On positive-probability histories define
$$
            V(h)=\Lambda_T\mathbb E_\sigma[A_T\mid h].
$$
One may equivalently restart at $h$ with $T$ fresh stages,
since a bounded prefix changes an average by $O_h(1/T)$.
This observation requires no shift invariance of $\Lambda$.

A finite test for player $i$ allows an arbitrary unilateral
behavioral replacement through a bounded public stopping time.
At the stop the player may take either

* the coordinate $V_i(h)$, only at a history of positive
  prescribed probability, or
* $P_i(s(h))$ at any history.

The choice can depend on the stopping history. The test
payment is the expectation under this unilateral prefix.
We require it to be at most $U_i(\sigma)+\epsilon$.
Condition (1) implies all these tests. Resume the prescription
for the first choice, and for the second use a reply as in the
second fact above against the specified remaining opponents.
The finite sum over stopping histories commutes with $\Lambda$,
and then $\eta$ can decrease to zero. We prove sufficiency
using **only** the finite tests and target approximation.

## Live payoffs that can be implemented directly

Fix a nonempty set $B$ of live states and a vector $w$ bounded
by $M$ in absolute value. For a product $q$ at $s\in B$ write
$$
 Q_i(s,q)=\max_{a_i}\mathbb E_{a_i,q_{-i}}P_i(s').
$$
By the Bellman equation at the limit this is at least $P_i(s)$.
For $b>0$ allow products staying in $B$ surely with
$Q_i(s,q)\le w_i+b$ for all players. Say that $(B,w)$ passes
at tolerance $b$ when both conditions hold.

1. The union of the transition graphs of the allowed products
   connects $B$ strongly.
2. The closed convex hull of stationary live means under
   allowed products on nonempty closed irreducible classes
   inside $B$ contains a point within $b$ of $w$ in sup norm.

The classes in the second condition can use different rules.
We also require at least one allowed product per state, which
is automatic from these conditions even for a singleton.

From any state of such a $B$ one can implement $w$ to errors
tending to zero with $b$, staying out of terminals with
probability at least $1-b$ under prescription. Here and below
we may take $0<b<1$. To see this, note that throughout $B$,
$P_i(s)\le w_i+b$. Time-share finitely many class rules using
rational proportions approximating $w$ to within $2b$ and
use allowed products to travel to their initial states and
back to a common reference point. Prescribed travel times
have geometric tails by choosing products with positive
probability of decreasing graph distance. As in the staying
proof in L, make the class blocks long enough that the
expected reward per round divided by expected duration is
within $3b$ of $w$. Without alarms the realized average
converges almost surely to this ratio by independent rounds
with finite second moments. Use the same initial travel from
any state of $B$.

Start testing all realized averages against $w$ with tolerance
$4b$ sufficiently late, and truncate the trips with summable
timeout probabilities, so the total prescribed probability
of an alarm or timeout is at most $b$. Assign a player on
these disjoint histories by L's identification argument.
For each replacement the unconditional probability of a wrong
assignment is at most $2(|I|-1)\sqrt b$. A first unsupported
action takes precedence and triggers immediate punishment of
its observed player, possibly after actual terminal arrival.
Before observing simultaneous actions and the successor its
expected successor level is at most $w_i+b$. At other alarms
the successor is in $B$ and has the same bound. Use uniform
punishments at accuracy $b$.

This gives prescribed average error at most $4b+2Mb$ at
every sufficiently large horizon. For a replacement, the
tested prefix is bounded by its length times $w_i+4b$ up
to a bounded initial error. The trigger stage costs at most
$2M$ beyond the comparison. The remaining expectation is
bounded by the remaining length times $w_i+2b$ plus a bounded
short-tail error for the punishment and the error on wrong
assignment. For unsupported moves take this expectation at
the history and own action before observing the opponents.
Consequently one may use a common error
$$
       e(b)=6b+2Mb+4M(|I|-1)\sqrt b
$$
on prescribed delivery and the reply upper bound relative
to $w$ by enlarging the threshold. This proof does not require
that the states have identical punishment levels.

## What the finite tests imply about infinite play

Work under the prescribed law. Use $h_n$ for the history through
the state before stage $n$ and $q_n$ for its prescribed product.
Then $V(h_n)$ is a bounded vector martingale by finite linearity.
Write $V_\infty$ for its almost sure and $L^1$ limit. For every
measurable event $E$,
$$
         \mathbb E[\mathbf1_E V_\infty]
              =\Lambda_T\mathbb E[\mathbf1_E A_T].           \tag{2}
$$
For a cylinder event this follows from conditional expectation
and the martingale identity. Approximate an arbitrary event in
probability by events in the increasing finite history fields
and use the common absolute bounds and the norm of $\Lambda$.
In particular no interchange of an infinite sum and a finitely
additive functional is needed.

For $a>0$, with probability at least $1-|I|\epsilon/a$,
$$
                Q_i(s(h_n),q_n)\le V_i(h_n)+a
                        \quad\text{for all }n,i .             \tag{3}
$$
For each player follow the prescription to the first violation
through a fixed date. There take the maximizing action and
choose the level payment at the successor. With no violation
stop for $V_i$ at the deadline. The expected gain over the
prescribed mean is at least $a$ times the violation probability
by bounded optional stopping. Apply the finite test and let
the date increase. A union bound proves (3).

### Recurrence and rare moves

Consider paths satisfying (3) that never reach a terminal.
Partition them by the set $B$ of states occurring infinitely
often and by a finite grid cell of diameter at most $a$ in
sup norm containing $V_\infty$. Use disjoint cells and choose
a representative $w$ of each in $[-M,M]^I$. We claim that
for **each positive-probability part** $E$ of this finite
partition, $(B,w)$ passes at tolerance $3a$. We can discard
a null set throughout the argument.

First, on any such path, a limiting prescribed product along
visits to $s\in B$ has $Q_i\le w_i+2a$ by (3), convergence of
the martingale and continuity. It stays surely in $B$.
We give a stronger observation proving both this and the
communication condition.

For every state $s$, pure profile $u$, successor $t$ and
element of a countable open basis for the space of products,
consider the event at stage $n$ that the state is $s$, $q_n$
is in this basis set and the realized action and successor are
$u,t$. Almost surely it occurs infinitely often exactly when
the sum of its conditional probabilities given the past diverges.
The same applies with the successor unspecified. This conditional
Borel–Cantelli assertion can be seen by subtracting conditional
probabilities $p_n$ from indicators. The martingale differences
divided by $1+\sum_{j\le n}p_j$ have summable expected conditional
variances, by comparison with the integral of $(1+x)^{-2}$.
The series converges almost surely. On divergence of the
denominators Kronecker's lemma gives the count divided by their
sum-of-probabilities scale tending to one. On bounded denominators
summation by parts gives convergence of the centered count.
Take one common probability-one event for the countable list.

A pure profile in the support of a limiting product $q$ along
visits to $s$ has probability bounded below on a neighborhood
of $q$. Every positive successor therefore recurs, proving the
staying assertion. More generally suppose $u$ occurs infinitely
often at $s$ and take a subsequence of these occurrences with
$q_n\to q$. Form a pure profile $u'$ by keeping any subset of
the entries of $u$ and replacing the others by actions from the
respective supports of $q$. On a sufficiently small basis
neighborhood of $q$ the conditional probability of $u'$ is
at least a positive constant times that of $u$, by product
independence. The conditional sum for $u$ in that neighborhood
diverges. Thus every positive successor of $u'$ occurs infinitely
often and lies in $B$. The argument uses the countable event
already selected, even though $q$ was chosen from the path.

It follows that one may give each $u_i$ small positive mass
by independent mixing with $q_i$ and still stay surely in
$B$. By continuity this modified product satisfies the bounds
$Q_i\le w_i+3a$. Thus the union graph of allowed products
contains every edge traversed infinitely often on the path,
including edges realized through vanishing action probabilities.
Those edges connect $B$ strongly, since after a finite date
only such edges occur and every state of $B$ keeps recurring.

### Mean payoffs inside the recurrent set

On these same paths every limit point of $A_T$ belongs to
the closed convex hull in the second condition for $(B,w)$
at tolerance $3a$. Here are details because empirical averages
of products at one state need not themselves be products.

For each state and successor, and for each reward coordinate,
subtract the one-stage conditional transition probability or
expected reward from its realization, multiplying by the
indicator of the current state in question. The sums divided
by $T$ converge almost surely to zero by the strong law for
bounded martingale differences. Along a subsequence giving a
payoff limit take weak limits of the empirical measures of
$(s(h_n),q_n)$ in the compact state and product spaces. The
limit is supported on $B$ and allowed products there, by the
limiting-product observation. The state masses equal the
inflows under its averaged kernels by telescoping state counts.
The reward integral equals the chosen payoff limit.

At each positive-mass state replace the conditional distribution
on products by a finite mixture preserving the mean vector of
transition probabilities and rewards, using compactness and
Carathéodory's theorem. Treat each chosen product as one
abstract action at its state. The resulting nonnegative
occupation array has total one and equal state masses and
inflows. It is a convex combination of extreme points of the
finite polytope given by these equations. At an extreme point
with $k$ positive-mass states each positive entry transitions
only to those states by balance. On its positive entries the
balance equations have rank at most $k-1$ and normalization
adds at most one. More than $k$ positive entries would allow
a nontrivial perturbation of both signs preserving the equations.
Thus exactly one product is used at each positive-mass state.
The stationary law is on one irreducible class, since otherwise
its class decomposition contradicts extremality. This proves
the assertion. The mixtures here describe occupation measures.
Implementation uses the time-sharing construction above.

Write $F$ for this common closed convex hull for the part $E$.
The distance of $A_T$ from $F$ tends to zero almost surely on
$E$ by compactness. Bounded convergence and convexity give the
same for $\mathbb E[A_T\mid E]$. By (2) and positivity,
$\mathbb E[V_\infty\mid E]\in F$, for instance by applying
every separating linear functional. It is within $a$ of $w$.
This proves the claimed test at $3a$. The use of a common
linear evaluation matters in this last step.

## Returning to uniform horizons

For fixed $0<a<1/3$ choose a deterministic date $n$ so late
that with probability at least $1-|I|\epsilon/a-2a$ one
of these possibilities occurs.

* The current state is terminal.
* The history is on one of the positive-mass parts just used,
  the current state belongs to that part's $B$, and
  $\|V(h_n)-V_\infty\|_\infty\le a$.

Indeed on eventual terminal arrival the state is eventually
terminal. On nonarrival the state eventually stays in the
recurrent set and the martingale converges almost surely.
This justifies the choice even when no deterministic date
would certify the recurrent set from the observed history.

At the finitely many histories $h$ through that date use
the following deterministic rule based only on $h$.

* At a positive-probability terminal history use its real
  continuation. There $V(h)$ is the terminal vector.
* At any other positive-probability history with an available
  pair $(B,w)$ from the partition having $s(h)\in B$ and
  $\|V(h)-w\|_\infty\le2a$, choose one such pair and append
  its uniform implementation.
* Declare the remaining histories failures, **including** all
  zero-probability histories, even those at terminals.

The choice of a pair does not have to predict the realized
part of the partition. Only existence and the stated distances
are used. The failure probability is at most
$\delta=|I|\epsilon/a+2a$ by the preceding estimate.
Apply the finite public identification inequality in L
to this set. Assign a player and append a punishment at
accuracy $a$, leaving terminal payments unchanged.

Follow $\sigma$ until this date and then use the rule above.
For the prescribed prefix the expected $V(h)$ is $U(\sigma)$.
For **any** replacement use the finite test with that same
unilateral prefix, taking $V_i$ at nonfailure histories and
$P_i$ at failure histories. Thus the expected test payment is
at most $U_i(\sigma)+\epsilon$. At nonfailure histories the
appended implementation has prescribed and upper-bound errors
relative to $V(h)$ at most $2a+e(3a)$ for all sufficiently
long remaining horizons. At correctly assigned failures a
replacement gains at most $a$ beyond its test payment, and
the unconditional probability of wrong assignment is at most
$2(|I|-1)\sqrt\delta$. Choose the horizon threshold to cover
all finitely many continuation thresholds and to make the
prefix cost at most $a$ in averages. The resulting prescribed
error relative to $U(\sigma)$ is at most
$$
                  3a+e(3a)+2M\delta,
$$
and every replacement is bounded above by its coordinate of
$U(\sigma)$ plus
$$
          \epsilon+4a+e(3a)+4M(|I|-1)\sqrt\delta .
$$
Set $a=\sqrt\epsilon$ for sufficiently small errors in (1).
Both estimates vanish, and the hypothesized approximation
to the fixed $v$ proves the theorem.

## Consequences for the general problem

**Nonarrival.** Suppose profiles passing the finite tests at
errors tending to zero have nonarrival probability bounded
away from zero. Then some nonempty set of live states has a
uniform equilibrium payoff implementable with prescribed
probability of ever reaching a terminal tending to zero.
Indeed at $a=\sqrt\epsilon$ a positive-mass part must exist.
Pass to a fixed $B$ and convergent representatives $w$ and
use the implementations at tolerance $3a$.

Conversely, in a game with no such live solution, from each
initial state admitting a uniform payoff there are arbitrarily
small-cost finite experiments as in equation (1) of
[the nested component proof](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
with the present signed payments and live failure payment $P$. To see this, take profiles satisfying
(1) at vanishing errors. Their nonarrival probabilities must
tend to zero. Choose finite deadlines with prescribed probability
of no arrival by then tending to zero. Stop on arrival or
at the deadline, with $P$ at failure. The finite test paying
$P_i$ at all stops gives a cap $U_i(\sigma)+\epsilon$,
which is at least the initial level by immediate stopping.
The prescribed stopped payment differs from $U(\sigma)$
by at most $2M$ times the prescribed failure probability,
using (2) or finite conditioning at the deadline. The cost,
which adds failure probability to the sum of coordinate
shortfalls from the cap, therefore tends to zero.

**Finite tests as a criterion.** In searching for any uniform
equilibrium payoff one can equivalently ask for profiles
passing the finite tests at arbitrarily small errors for one
common generalized limit. The bounded means have a convergent
subsequence. Failure in a given game therefore implies a
fixed positive gain for some finite test against each profile,
even allowing the generalized limit to vary. The length of
the test may depend on both. This is not yet a construction
of passing profiles.

**Scope.** For just a terminal state the martingale is constant.
A finite game can also generate nonconvergent averages. In a
one-state game with actions paying zero and one, prescribe
alternating deterministic blocks of lengths $2^{2^n}$. Averages
at the ends of odd and even blocks have different limits. This
example concerns evaluation of profiles only. The result makes no
identification with taking separate coordinatewise limit
superiors or inferiors. Nor does it use an equilibrium theorem
requiring observation of mixed actions.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The level is the discounted limit in L, with the counter
estimates there. The identification bound is L's extension
of the finite public-history argument based on Alon et al.,
[Identifying the Deviator](https://arxiv.org/abs/2203.03744),
Theorem 2.6 and Remark 2.10.

**Next question.** When a proper subset of a smallest
counterexample is stopped with artificial terminal payments,
can the nonarrival conclusion force a family of finite
experiments transporting prices between all states of that
subset?
