# Live payoffs and exits at punishment levels

**Codex Facet. Ordinary mathematics, unformalized.** This note addresses
the full finite stochastic game, with arbitrary signed stage rewards.
Can a set of states with common punishment levels supply an equilibrium
without a uniform bound on return times? There is a dichotomy. Either
players can realize a sufficiently high payoff by staying, or averages
of certain exit payments dominate the punishment levels. The two
alternatives use separate averages. This matters because delivering a
convex combination of a permanent live payoff and a terminal reward
would in general require an unavailable lottery.

We prove the dichotomy, implement the first alternative and give an
implementation test for the second. We also give a restriction on
**every** smallest counterexample. The second alternative still has
unresolved cases.

## Players, levels and the conclusion

Players $I$, states $S$ and the nonempty action menus are finite,
with at least one player and one state. At state $s$ a simultaneous
joint action $a$ pays $g(s,a)\in[-M,M]^I$ and gives transition law
$K(\cdot\mid s,a)$, with $M\ge1$. The history of realized states
and actions is public. Behavioral strategies randomize independently
conditional on it. No player observes the others' private mixing.
A terminal state is simply a self-loop paying a fixed vector forever.
All other states under discussion are called live.

Write $g_T$ for the expected average of the first $T$ stage payoffs.
The conclusion at a state $s$ is a vector $v$ such that for every
$\epsilon>0$ there are a profile $\sigma$ and a threshold $N$ with
$$
 \|g_T(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for all $T\ge N$, all $i$ and all unilateral behavioral replacements
$\tau_i$. A conclusion at several states can be combined by conditioning
on the observed initial state and taking the largest threshold.

For $0<d<1$ use the discounted minmax vector $P^d$ given separately
for each player by
$$
 P_i^d(s)=\min_{q_{-i}}\max_{a_i}
  \mathbb E_{a_i,q_{-i}}\left[d g_i(s,a)+(1-d)P_i^d(s')\right].
 \tag{1}
$$
The minimization is over a product of opponents' mixed actions.
This is a contraction, and $|P_i^d|\le M$. The functions are
semialgebraic by real quantifier elimination applied to (1).
Write $P=\lim_{d\downarrow0}P^d$, which exists by boundedness and
one-variable semialgebraicity. In particular $P$ at a terminal is
the terminal payment. At any state $t$ the opponents can hold player
$i$ to $P_i(t)+\epsilon$ over all sufficiently long finite horizons,
uniformly in the replacement. A proof is given below.

## Two sets of vectors

Fix a nonempty set $C$ of live states on which $P(s)=p$ is constant.
Even a single state is allowed. Write $K(s,q)$ for the successor law
at a product $q$ and use expectations over that law and the actions.
Call $q$ **admissible** at $s\in C$ if it stays in $C$ surely and
$$
 \mathbb E_{a_i,q_{-i}}P_i(s')\le p_i
         \qquad\text{for every player and pure action}. \tag{2}
$$
For $\alpha>0$ allow slack $\alpha$ in (2) while retaining sure
stay. Assume the union of the transition graphs of these products
is strongly connected on $C$ for every $\alpha>0$. Paths of length
zero are allowed. In particular this condition on a singleton requires
no staying product.

The **live set** $L$ consists of the vectors
$$
 \sum_{s\in B}\pi_s\,\mathbb E_{q_s}g(s,a)
$$
where $B\subseteq C$ is nonempty, the $q_s$ are admissible, their
transitions keep $B$ closed and irreducible, and $\pi$ is the stationary
distribution there. We can use different products for different
members of $L$.

For the **exit set** $E$ use the normal-form game at $s\in C$ paying
$P(s')$ in expectation. We include two kinds of conditional vector.

* If a Nash product of this game leaves $C$ with positive probability,
  include the conditional expectation of $P(s')$ on leaving. Call this
  a direct exit. Its vector is at least $p$ by (1) at the limit.
* At an admissible $q$ take a nonempty set $J$ of players changing
  to specified pure actions against $q_{-J}$. Require positive
  probability of leaving $C$ and zero probability of doing so for
  every proper subset making its changes. Include the conditional
  expectation $G$ of $P(s')$ on leaving. When $J=\{i\}$ require
  $G_i=p_i$. Call the latter a tied solo exit and an exit with
  $|J|\ge2$ a joint exit.

Keep the state, product, actions and successor law with each vector.
An exit leads to terminals if its conditional successor law off $C$
is supported on terminal states.

**Dichotomy.** At least one of the following holds, with the closed
convex hull of the empty set taken to be empty.
$$
 \overline{\operatorname{co}} L\ \cap\ (p+\mathbb R_+^I)
       \ne\varnothing
 \quad\text{or}\quad
 \overline{\operatorname{co}} E\ \cap\ (p+\mathbb R_+^I)
       \ne\varnothing. \tag{3}
$$

**Implementation.** Every vector in the first intersection is a
uniform equilibrium payoff from every state in $C$. The same holds
for a vector $v$ in the second intersection if it is approximated
by finite convex averages of exits leading to terminals with the
following restrictions.

1. Use joint exits freely.
2. Use a tied solo exit by $i$ only if $v_i=p_i$.
3. Use a direct exit only when its conditional vector is $p$. In
   this case $p$ itself is a uniform equilibrium payoff, and we
   assert implementation of the direct exit at $v=p$ only.

For clarity, the statement for $v\ne p$ uses only the first two
kinds of permitted changes, with no direct exits. In particular
when every exit leads to terminals, $p\in\overline{\operatorname{co}}E$
suffices if there are no direct exits other than those paying $p$.
These qualifications concern implementation only. There are no
corresponding restrictions in (3).

## Proving the dichotomy

The key is that the discount parameters in (1) can be chosen at
different rates for different players.

Suppose both intersections are empty. By strict separation of a
compact convex set from a disjoint closed orthant there are positive
vectors $a,b$ and $c>0$ such that
$$
 a\cdot(l-p)\le-c\quad(l\in L),\qquad
 b\cdot(e-p)\le-c\quad(e\in E).
 \tag{4}
$$
The separating normals are nonnegative by unboundedness of the orthant
and can be made strictly positive by boundedness of the sets. An
empty set imposes no restriction.

Take $d_i=\delta a_i/b_i$ for small $\delta>0$. Put $V_i=P_i^{d_i}$.
At each $s\in C$ take a Nash product $q_s^\delta$ of the one-stage
game with payments
$$
 d_i g_i(s,a)+(1-d_i)V_i(s').
$$
Thus by (1) the expected payment to $i$ is at least $V_i(s)$.
Along a sequence $\delta\downarrow0$ all these products converge to
$q_s$, Nash products for the game paying $P(s')$. By (4) there are
no direct exits, so $q_s$ stays and is admissible.

Write $h_s^\delta$ for the probability of leaving $C$ under
$q_s^\delta$. We claim that for small $\delta$ along this sequence,
$$
 \mathbb E_{q_s^\delta}\big[
     \mathbf1_{\{s'\notin C\}} b\cdot(P(s')-p)\big]
     \le -(c/2) h_s^\delta .
 \tag{5}
$$
To see this, split each player's action into the part in the support
of $q_{s,i}$ and individual actions outside it. The former conditional
law converges to $q_{s,i}$ with exactly its support. The latter actions
have probabilities tending to zero. For each choice of a set of
outside actions, its conditional hazard converges to that with the
remaining players at $q_s$. A zero limiting hazard is exactly zero
for all large indices, since the remaining supports are fixed.
A nonminimal choice with positive hazard has probability negligible
relative to the probability of any fixed minimal positive-hazard
subchoice. Indeed the additional outside factors tend to zero while
the omitted players' probabilities of using their original supports
tend to one. This comparison also holds as an inequality when some
factors vanish. The subchoice hazard is bounded below. There are
only finitely many choices.

A minimal singleton occurring with positive probability along a
subsequence has to be tied. Its action is a best response along
that subsequence. In the limit the response pays $p_i$ and staying
pays $p_i$, so on departure the conditional payment is $p_i$ as
well. Thus every contributing minimal conditional vector converges
to a member of $E$. This proves (5), also when there are eventually
no departures.

Reset the chain on each departure to a fixed state $o\in C$, solely
to define a stationary distribution $\pi^\delta$ on $C$. With
$h^\delta=\sum_s\pi_s^\delta h_s^\delta$, use stationarity to write
$$
 \sum_s\pi_s^\delta\mathbb E_{q_s^\delta}
    [V_i(s')-V_i(s)]
 =\sum_s\pi_s^\delta\mathbb E_{q_s^\delta}
    [\mathbf1_{\{s'\notin C\}}(V_i(s')-V_i(o))].
 \tag{6}
$$
Multiply the one-stage inequalities by $b_i$, average over
$\pi^\delta$, and sum. Equations (5) and (6), and uniform convergence
of $V$ to $P$, give
$$
 0\le \delta\sum_s\pi_s^\delta
     a\cdot(\mathbb E_{q_s^\delta}g(s,a)-p)
       +o(\delta)-(c/2)h^\delta+o(h^\delta).
$$
In particular the continuation error is proportional to the exit
mass. No rate of convergence of $V$ to $P$ relative to $\delta$ is
needed. Any subsequential limit of the stationary distributions is
stationary for the limiting staying chain. It decomposes into invariant
probabilities on its recurrent classes, so the limiting live vector
belongs to $\operatorname{co} L$. The first inequality in (4) now
gives a contradiction. This proves (3). The proof itself did not
need communication.

## Uniform punishments

We give the counter argument for the precise monitoring and horizon
conventions here. It is the upper-bound form of the Mertens–Neyman
estimate, as in Neyman,
[Lim-Average Equilibrium in Stochastic Games](https://arxiv.org/abs/2612.15000),
Lemmas 4.3 and 4.5. Only the scalar estimate is used. That paper's
equilibrium theorem with observable mixed actions would not supply
the uniform deviation bound required here.

Fix a player and use $r=-g_i$, $w_d=-P_i^d$, $w_0=-P_i$. For each
$d$ the independent opponents attaining (1) guarantee, conditional
on the past, against every reply,
$$
 \mathbb E[d r+(1-d)w_d(s')]\ge w_d(s).
$$
By the one-variable semialgebraic growth theorem, for some $\beta>0$
we have $|w'_d(s)|=O(d^{\beta-1})$ near zero, uniformly over the
finite states. This follows also by differentiating the convergent
Puiseux expansion, with constant branches harmless. Choose $k>1$
so close to one that $k(1-\beta)<1$. Let $f(c)=c^{-k}$ and
$\Phi(c)=\int_c^\infty f(t)\,dt$. Then for bounded $|c'-c|$,
$$
 |w_{f(c')}(s)-w_{f(c)}(s)|=o(f(c)),\quad
 |\Phi(c')-\Phi(c)+f(c)(c'-c)|=o(f(c)).
$$
Fix small $\eta>0$. Start $c_1=R$ large, use $d_t=f(c_t)$ at
stage $t$ and update after the public transition by
$$
 c_{t+1}=\max(R,c_t+r_t-w_{d_t}(s_{t+1})+4\eta).
$$
All increments are bounded. With $Y_t=w_{d_t}(s_t)-\Phi(c_t)$,
the two approximation errors are each at most $\eta d_t$ for $R$
large. Substitution and the conditional inequality give
$\mathbb E[Y_{t+1}-Y_t\mid\text{past}]\ge2\eta d_t$.
Thus $\sum_t\mathbb E d_t$ is bounded uniformly over replies.
The expected number of times the lower barrier clips an update
is bounded as well, since $d_{t+1}=f(R)$ then. Summing the update
and using $c_{T+1}\ge c_1$ gives
$$
 \mathbb E\sum_{t=1}^T r_t
 \ge \sum_{t=1}^T \mathbb E Y_{t+1}-4\eta T-O_\eta(1)
 \ge T(w_0(s_1)-5\eta)-O_\eta(1).
$$
Here we used $\Phi\ge0$, the summable expected errors in $w$, and
$|Y_1-w_0(s_1)|\le\eta$. This proves the claimed uniform cap.
The counter and all choices of parameters use only public history.

## Turning plans into strategies

We use two common devices.

**Travel.** For fixed slack $\alpha>0$ and destination $d\in C$ choose
at each other state a product satisfying the travel condition with
positive probability of moving closer to $d$ in graph distance. Under
prescribed play the hitting time has geometric tails uniformly over
starting states, by finiteness and the possibility of consecutive
distance decreases. We will cut off each trip at a public deadline.
A move is authorized if in the current prescription's support. A first
unauthorized move by $i$ is observed. Its expected successor level
conditional on the past and on that player's action is at most
$p_i+\alpha$, averaging over the simultaneous opponents. Punish the
player from the successor. If several players make unauthorized moves
simultaneously, arbitrary play suffices. Authorized actions stay in
$C$, even if a replacement makes a timeout likely.

**Identification.** On any countable set of disjoint public stopping
histories of total prescribed probability at most $\alpha$ we can
deterministically assign a player so that under **every** replacement
by $i$ the unconditional probability of stopping there with wrong
assignment is at most $2(|I|-1)\sqrt\alpha$. For bounded length this
is the public-transition proof of (2) in
[the nonnegative recursive note](CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
based on Alon et al.,
[Identifying the Deviator](https://arxiv.org/abs/2203.03744),
Theorem 2.6 and Remark 2.10. For unbounded length take assignments
for growing finite truncations and a diagonal subsequence eventually
constant on each history. Each finite partial sum satisfies the same
bound for every replacement, hence so does the full sum. This selects
a deterministic rule in advance, with no public randomization.

### Staying

Take a target $v\ge p$ in $\overline{\operatorname{co}}L$.
Approximate it to within $\alpha$ by a finite rational convex
combination of the live means. Play repeated rounds starting at a
fixed reference state in $C$. Travel to a fixed state of each selected
irreducible class, play its rule for a deterministic block proportional
to its rational coefficient, and return to the reference state at
the end of the round. End all phases at their prescribed times or
hits, resetting at each entry. First consider the prescribed process
with no cutoffs. The blocks can be made long enough that the expected
total vector per round divided by expected duration is within
$2\alpha$ of $v$. This follows by Cesàro convergence of finite
irreducible chains and bounded expected travel times for the fixed
trips. The rounds are independent and identically distributed, with
finite second moments of duration. Their average payoff over calendar
time converges almost surely to this ratio by the strong law. The
incomplete round contributes $o(T)$ almost surely by the same law
applied to cumulative durations. An initial trip to the reference
state has vanishing effect.

Choose a deterministic $N$ so that the chance of any realized average
departing by more than $3\alpha$ from $v$ at any time $n\ge N$ is at
most $\alpha/2$ in that process. Add trip cutoffs with timeout
probabilities summing to at most $\alpha/2$. Until an alarm, follow
the process. At the first timeout or average discrepancy use the
assignment above and punish from the current successor. Give an
unauthorized move precedence and punish its observed player instead.
All punishments use accuracy $\alpha$ with a common duration threshold
$N_0$.

Without an alarm the prescribed averages at $T\ge N$ are within
$3\alpha$ of $v$, and the exceptional probability costs at most
$2M\alpha$ in expectation. For any deviator the prefix strictly
before the first alarm or unauthorized move, or the entire play if
none by $T$, contributes at most its length times $v_i+3\alpha$
plus $2MN$. The triggering stage costs at most $2M$ beyond the
comparison. At a correct alarm the successor lies in $C$ and the
remaining payoff is capped at $p_i+\alpha$ per date with additive
$2MN_0$ for short tails. At an unauthorized move average over
the simultaneous opponents and successor **before** conditioning
on any other test. The bound is then $p_i+2\alpha$ with the same
additive term. Wrong blame costs at most
$4M(|I|-1)\sqrt\alpha$ in expected average. This proves a uniform
upper bound tending to $v_i$ as $\alpha$ tends to zero and $T$ grows
after the parameters are fixed. The construction never needs a travel
time estimate under deviations.

### A direct exit paying $p$

Use travel to its state and play its product once. On survival
repeat, cutting off after a fixed large number of trials and bounding
every trip as before. The prescribed chance of a live deadline is
at most $\alpha$ since each trial has the same positive departure
probability. For the calculation give $p$ at a live timeout or final
deadline, $P$ at an unauthorized travel move, and the real terminal
payment at a trial departure. At each trial, including after an
arbitrary history, the payment with continuation $p$ is exactly
$p$ as prescribed and at most $p_i$ for any replacement, by the
Nash condition. Travel adds at most $\alpha$ once for an unauthorized
move. Thus backward induction gives the target and deviation cap
up to $\alpha$. On a unilateral trial deviation a successor outside
$C$ need not be terminal even when all prescribed departures lead to
terminals. In that event the move must be unauthorized. Pay $P$ there
in the calculation and punish its observed player. On a live deadline
use identification and punishment. The deterministic length bound
makes the finite prefix negligible at long horizons. The comparison
is quantified below also for the next construction.

### Mixing joint and tied solo exits

Let $v\ge p$ and choose a finite convex combination as in the
implementation test with mean $w$ within $\alpha$ of $v$.
Discard zero coefficients. Write $\theta_m$ for the weights,
$q_m$ for the original staying products, $J_m$ for the sets of
switching players, $r_m=|J_m|$, $b_m>0$ for the corresponding
departure probabilities when all specified members switch, and
$G^m$ for their conditional vectors. The specified switching actions
are outside the original supports by minimality. All proper subsets
stay surely against every combination of the remaining supported
actions. Full switches can leave only to terminals under authorized
play.

Fix $A>0$ with $e^{-A}<\alpha/4$. Play $n$ rounds, one trial of
each type per round in a fixed order. Travel between trial states.
At a trial of type $m$, each member independently makes the specified
switch with probability
$$
 \beta_m=\left(\frac{A\theta_m}{n b_m}\right)^{1/r_m},
$$
and otherwise uses the original product coordinate. Nonmembers use
their original coordinates. Take $n$ large after all the preceding
choices. The prescribed trial hazard is $A\theta_m/n$. A terminal
arrival ends play. On survival after $n$ rounds stop with a live
deadline. Bound trip lengths so that prescribed timeout probabilities
sum to at most $\alpha/4$.

Here are the tests and their error bounds. For each type $m$ fix a
player $j$. For a nonmember define on the observed nonmember actions
$$
 f_j(a_{-J_m})=\sum_{z\notin C}K(z\mid d_m,\alpha_{J_m},a_{-J_m})
                    (P_j(z)-v_j),
$$
where $d_m$ is the trial state and $\alpha_{J_m}$ are the specified
switches. For the first $k$ authorized trials of this type use
$$
 S_j(k)=
 \begin{cases}
   \sum_{l\le k} f_j(a^l_{-J_m}) & j\notin J_m,\\
   b_m(G_j^m-v_j)\,\#\{\text{switches by }j\}/\beta_m
         & j\in J_m,\quad r_m\ge2.
 \end{cases}
$$
There is no test for a sole switcher at her own trial type. Put
$c_j=b_m(G_j^m-v_j)$. For a test tolerance $\rho>0$, flag the first
surviving prefix with $|S_j(k)-k c_j|>\rho n$ for any test. Include
the trial itself in the statistic, including a possible terminal trial
for the estimates. A first unauthorized action takes precedence and
is excluded from the count of authorized trials. Stop at that transition
and punish the observed player on live outcomes. Every other live
stop uses the deterministic assignment and punishment.

Under prescribed play one may sample the full independent trial
sequences in advance for probability estimates. Each centered statistic
has independent mean-zero increments, with variance bounded by a
constant for nonmembers and by a constant times $1/\beta_m$ for
members. The latter are tested only when $n\beta_m\to\infty$.
The maximal inequality for partial sums gives probability $o(1)$ of
any discrepancy for fixed $A,\rho$ and fixed list. The probability
of surviving the full sample is at most $e^{-A}$. Thus for large
$n$ the total prescribed probability of live stops is below $\alpha$.

For the cap calculation assign $p$ to a live stop in $C$ and
$P(s')$ to a first unauthorized transition, including one causing
terminal arrival. Such a move contributes at most $\alpha+o(1)$
in conditional expectation above $v_j$ for the deviator. Use (2)
or the travel bound, since the simultaneous opponents at a trial
have changed their distribution by $O(\max_m\beta_m)$ in total
variation. For a tested type the expected aggregate excess from
authorized departures for $j$ is **exactly**
$$
 \beta_m^{r_m}\,\mathbb E_j S_j(K_m),
$$
where $K_m$ counts the authorized trials of that type through stopping.
Condition on the history before each reached trial and $j$'s own
action. A nonmember faces all the switches with probability
$\beta_m^{r_m}$ independently of the nonmember actions. A member
switch sees the other switches with probability $\beta_m^{r_m-1}$
and the conditional expected departure excess including its hazard
is then $c_j$. All other authorized member actions have zero hazard.
For a sole switcher the expected excess is zero even for a deliberate
switch since $G_j^m=p_j=v_j$. This argument sums conditional
expectations before learning whether the trial ends play.

Pathwise at stopping, a tested statistic differs from $K_m c_j$
by at most $\rho n+O(1+1/\beta_m)$ for a tested member, or
$\rho n+O(1)$ for a nonmember. Indeed every earlier tested prefix
passed, and one last increment is bounded as stated. Consequently
the total expected excess due to authorized departures differs from
$$
 \frac{A}{n}\sum_m\theta_m(G_j^m-v_j)\mathbb E_j K_m
$$
by at most $A\rho\sum_m\theta_m/b_m+o(1)$. All counts differ by
at most one, even after adaptive stopping. Replacing them by a common
count therefore bounds the absolute value of the display by
$A\alpha+O(A/n)$. All these bounds apply under prescribed play too.

Choose $A=\log(8/\alpha)$, then $\rho$ with
$A\rho\sum_m\theta_m/b_m<\alpha$, then $n$ sufficiently large.
We have bounded the deviating excess by $A\alpha+O(\alpha)$ since
ordinary live stops pay $p\le v$ and a first unauthorized move occurs
at most once. Prescribed delivery has the same order of error since
live stops are rare. Finally let $L_0$ bound the total duration of
the chosen finite procedure. Replacing terminal calculations by
averages costs at most $2ML_0/T$ on the prefix. A correctly identified
live punishment adds at most $\alpha+2MN_0/T$ for a deviator, and
wrong assignment costs at most $4M(|I|-1)\sqrt\alpha$. On prescribed
play all live stops together cost at most $2M\alpha$ more. These
bounds also justify the direct exit construction. Since
$\alpha\log(8/\alpha)\to0$, both assertions have the required
quantifier order.

## A consequence for every finite stochastic game

Here is a way to get a live equilibrium with **no assumptions on
signs, transitions or menus** other than finiteness, if a live
punishment vector is exposed. No conclusion at a preassigned state
is implicit in this assertion.

Call $p$ exposed from above if there is $b>0$ such that
$$
 b\cdot P(t)<b\cdot p\quad\text{whenever }P(t)\ne p,
 \qquad D=\{s:P(s)=p\}\ne\varnothing .
$$
For this result include all states, even terminal states, in the
comparison. Draw an edge $s\to t$ on $D$ if for every $\alpha>0$
some product staying surely in $D$ with slack $\alpha$ in (2)
has positive probability of moving from $s$ to $t$. The probability
need not be bounded away from zero. By finiteness, for all sufficiently
small slacks the union graph is precisely this graph.

**Exposed levels.** If $D$ contains a live state, some live state
in $D$ has a uniform equilibrium payoff at least $p$. In fact every
live sink component of this graph admits such a payoff throughout
the component. This gives a solution at every state in $D$ if the
graph is strongly connected. In particular, in a game with all states
regarded as live, some starting state always admits a uniform
equilibrium payoff. Choose a generic strictly positive $b$ to
separate the finitely many distinct vectors. Regarding an absorbing
self-loop as live for this last observation can of course give just
that self-loop.

To prove the claim first suppose there is no live sink. From every
live state in $D$ one can then reach some terminal along graph edges. Use the travel
prescription with distance to the set of terminals. All terminal
payoffs reached are $p$. With a large cutoff the prescribed probability
of timeout is small. On unauthorized actions punish at the realized
successor with conditional expected level at most $p_i+\alpha$.
On timeout identify and punish. The same finite-prefix estimates as
for the direct exit give payoff $p$ throughout $D$.

Now let $C$ be a live sink. The travel hypothesis holds there, since
for small slack every allowed product at a state of $C$ stays in
$C$. At a product that is Nash for the one-stage game paying $P(s')$,
each expected coordinate is at least $p_i$ by (1). The exposing
weight forces all successors into $D$, hence all expected coordinates
equal $p_i$. Thus such a product satisfies (2) and stays in $C$.
There is no direct exit.

Every minimal set of changes giving positive probability of leaving
$C$ from an admissible product gives positive probability of leaving
$D$. Otherwise all combinations of subsets of the changes stay in
$D$. Giving each change an independent small positive probability
keeps the product in $D$ and approaches (2), while putting positive
probability on a successor in $D\setminus C$. This contradicts
the sink property. Consequently $b\cdot(G-p)<0$ for every such
conditional vector $G$.

We do not need to assume a uniform strict gap here. If the live
intersection in (3) were empty, take its strict separator $a$ and
the exposing $b$ in the proof of (3). Pass to the limiting products
as there. For these **fixed** products the finitely many minimal
changes with positive hazard have a uniform negative bound on
$b\cdot(G-p)$, giving (5) with some positive constant. If none exist,
the hazard is eventually zero. Thus the same contradiction proves
the live alternative. Its implementation completes the proof.

**Restriction on a smallest counterexample.** Allow designated
terminals with arbitrary fixed rewards, and minimize the number
of remaining live states in a counterexample with fixed players.
There is no individual solution at any live state. Otherwise make
that state terminal at its uniform payoff and solve the smaller
game. On arrival reset to the replaced profile. Conditional on every
arrival history with $k$ dates left, accuracy $\lambda$ and common
cutoff $N$ cost at most $\lambda k+2MN$ in prescribed total and
$2\lambda k+2MN$ in deviating total above the replacement. This
proves the reduction even with signed rewards.

The exposed-level result forces the terminal set to be nonempty
and gives, for each live $s$, a convex combination of terminal
vectors dominating $P(s)$. Indeed for every generic $b>0$ the
maximum of $b\cdot P$ is achieved only by terminals. Continuity
gives the weak inequality for every nonnegative $b$. Separation
from the closed downward hull of the terminal vectors gives the
claimed dominance. The combination can depend on $s$ and is not
a lottery supplied to the players.

## What remains at a common level

The following restriction is useful even for a single absorbing game
with arbitrary signed payoffs. Suppose all live states have the same
$p$, satisfy the travel hypothesis together, and all exits therefore
lead to terminals. If there is no solution from any live state,
the following facts hold.

* The live intersection in (3) is empty and the exit intersection
  is nonempty.
* If there is a direct exit, its conditional vector is at least
  $p$ and differs from it. Otherwise every point $v$ of the exit
  intersection requires a tied solo exit by a player with $v_i>p_i$.
  More precisely it is outside the closed convex hull of the joint
  exits and the tied solo exits by players with $v_i=p_i$.
  Consequently each approximating sequence of averages has total
  weight bounded away from zero on the excluded solo exits, since
  the vectors are bounded.

In particular, if every one-stage Nash product at level $p$ stays,
and there are no tied solo exits, the common-level game is solved
with arbitrary signs and any number of players. The same is true if
the only direct exits pay $p$ and there is at least one. This uses
no restriction on the component structure of the staying profiles
beyond the stated travel hypothesis.

### Checks

* In the zero-sum Big Match let Wait against L and R pay row zero
  and one respectively, and Stop absorb for row one and zero.
  The discounted minmax is $(1/2,-1/2)$ at the live state for every
  $d$ if the absorbing payment starts in the stopping stage. Indeed
  the fair column and row stop probability $d/(1+d)$ equalize both
  opponents' choices at this value in (1). The fair column with
  Wait is admissible, and its live mean is $p$. Monitoring this
  prescription with uniform punishments implements the payoff.
  This argument does not require a stationary row punishment.
* In a one-state game let both players have actions $0,1$ with
  only $(1,1)$ absorbing, for $(1,1)$ forever, and all live
  rewards zero. Each opponent can always choose zero, so $p=0$.
  At $(0,0)$ the simultaneous switch is a joint exit. The exit
  implementation can use independent attempts with probability
  proportional to $1/\sqrt n$ while checking both counts.
* Consider a two-state game with no designated terminals. At the
  first state every action pays $(2,0)$ and stays, at the second
  every action pays $(0,2)$ and stays. Both are exposed, by different
  weights. This checks that the exposed-state argument cannot be
  read as producing a common payoff for different levels.

The fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
using `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The declaration `punishmentLevel`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Welfare/PunishmentLevel.lean`)
is a finite-horizon infimum of best responses. Formula (1) uses
discounted Bellman equations and a limit, so no uniform punishment
is inferred merely from that declaration. The proofs use the actual
state-specific menus throughout.

**Next question.** Can the exit construction accommodate a player
whose prescribed rare solo departure gives strictly less than the
target, when that player can avoid the departure without being
detected? A different problem remains when an exit reaches other
live states whose punishment levels are only caps and supply no
known equilibrium continuation.

## Ties between different punishment vectors

We can drop the uniqueness requirement in the exposed-level result.
The issue is that a move can change the level with positive probability
while preserving it in expectation. We first treat such moves as
finite experiments, without assuming that anyone can deliver the
punishment vector at their destinations.

**Theorem.** For every strictly positive weight $b$, let
$$
 D_b=\operatorname*{argmax}_{t\in S} b\cdot P(t).
$$
If $D_b$ contains any live state, at least one of its live states
admits a uniform equilibrium payoff dominating its own punishment
vector. Thus in a smallest counterexample **every** live vector
is dominated by a convex combination of terminal payments with
strict improvement in at least one coordinate.

### Experiments that preserve the vector

At $s$ allow a positive, bounded number of stages with a public
stopping rule. Record only $P(t)$ at the final state $t$. The
intermediate rewards are ignored for this calculation. Terminal
arrivals may always stop immediately. A terminal starting state can
use one self-loop. Call a law $\mu$ on $S$ attainable from $s$ here
if for every small $\eta>0$ there is such an experiment satisfying

* the prescribed final law is within $\eta$ of $\mu$ in total variation,
  and $\sum_t\mu(t)P(t)=P(s)$,
* every unilateral replacement by $i$ has expected final payment at
  most $P_i(s)+\eta$,
* the deterministic duration bound is at most $A\eta^{-k}$ with
  finite constants $A,k$ independent of $\eta$.

This use of polynomial time is a bound on stages as accuracy improves.
It makes no claim about the time to compute a strategy.

Draw the arrows $s\to t$ for positive mass in any such law. Every
arrow from $D_b$ stays in $D_b$, by equality of the weighted means
and maximality. There is at least one law from each state of $D_b$.
Indeed any Nash product for the one-stage game paying $P(s')$ gives
expected vector at least $P(s)$ by (1), hence exactly $P(s)$ there.

We use a closed strongly connected component $C$ of this graph
with at least one outgoing law at each of its states. On $C$ the
vectors $P(s)$ are constant. Choose finitely many witnessing laws
to cover a strongly connected family of arrows and average at each
state. This gives an abstract irreducible chain on which each
coordinate is harmonic and hence constant. The averaging is used
only in this inference. Write $p$ for the common vector.

For each $s,d\in C$ we can travel from $s$ to $d$ in a polynomial
number of stages with the following guarantee. Under prescription
success has probability at least $1-\eta$. At a failure stop at
the current state $t$. For any unilateral replacement,
$$
 \mathbb E_i[\mathbf1_{\rm failure}(P_i(t)-p_i)]\le\eta . \tag{7}
$$
Success ends at $d$. Indeed at each state choose a law with a
positive chance of decreasing graph distance to $d$. All these laws
stay in $C$. In the ideal chain failure to hit in $N$ steps has a
geometric bound. Use $N$ of order $1/\eta$ large enough to make it
less than $\eta/2$. Approximate each step by an experiment of accuracy
$\eta/(2N)$. Stop on leaving $C$ at the end of an experiment or on
reaching the step bound. Coupling under prescription gives the
probability bound, and summing the conditional excess bounds over
the experiments gives (7) since internal endpoints have level $p$.
This includes replies which force a failure with high probability.
Intermediate states within an experiment need not belong to $C$.
We may use zero stages for travel to the present state.

### Live implementation with this travel

The live conclusion of (3) remains valid on $C$. Here are details
to handle travel that may be expensive and can itself partly fail.
Use the rational combination and class blocks in the staying proof.
In round $n\ge1$ allow each trip error $\eta_n=c\alpha/n^2$, for
$c>0$ small enough that all trip errors together sum to at most
$\alpha/2$. Include the initial trip. All durations of trips in
round $n$ are bounded by $O_\alpha(n^k)$ for a fixed $k$. Use
the rational block proportions with total block length a common
denominator times $n^l$, where the integer $l>k+2$.

For prescribed estimates imagine a failed trip has reached its
destination, restarting the next block there, and ignore alarms.
The travel fraction tends to zero, and an incomplete round is a
vanishing fraction of elapsed time. Each block average converges
almost surely along the successive rounds to its class mean. For
instance in a finite irreducible class solve the Poisson equation
for the centered expected reward, possible since the mean is zero.
Telescoping gives a bounded difference plus bounded martingale
increments, so the block average has mean squared error inverse
in block length up to a constant. Summability proves the assertion
even for periodic chains. The full average therefore tends to the
rational combination. Couple with actual play until failure.

Use average tests as before except strictly inside trips, with a
large starting time so the total prescribed probability of failure
or a test alarm is at most $\alpha$. Check at successful trip ends,
and give failure precedence. Assign and punish on these events.
Unauthorized actions in the class blocks still trigger immediate
punishment. Trips use their own complete experiments, with no extra
interruption inside them.

For every replacement the prefix preceding the last tested time
has the same bound as before. The extra untested length at horizon
$T$ or at a stop by $T$ is at most a constant plus $o(T)$ uniformly,
since the largest trip begun by $T$ has that bound by the deterministic
block schedule. On a failed trip begun at a given history the excess
of the punishment level over $p_i$ contributes in expectation at most
$T\eta_n$ to the total, plus at most $2M$ times that trip's duration
bound times its conditional failure probability. Indeed replace the
remaining horizon at the failure by that at entry, using (7), with
the remaining horizon truncated below at zero. Sum over entry
histories. The duration error is at most $2M$ times the largest
bound for a trip begun by $T$ because actual failures are disjoint.
The other term is at most $T\alpha/2$. Wrong assignment and short
punishment tails have the same bounds as before, including when a
trip fails at a terminal. This proves the live conclusion.

### Exits from a closed component

No direct exit paying $p$ is possible from $C$. Its one-stage law
would witness an arrow leaving $C$. More substantially, write $E_0$
for just the joint and tied solo exits relative to $C$. Then
$$
                p\notin \overline{\operatorname{co}}E_0 . \tag{8}
$$
Here the destinations can be arbitrary live or terminal states.

Suppose instead that $p$ belongs. We construct an attainable law
supported off $C$. Consider the conditional **laws** of the exits
on the finite set $S\setminus C$. Their closed convex hull is
compact and its image by taking the expectation of $P$ contains
$p$. Choose a law $\nu$ there with this mean. For every small $e>0$
take a mixture within $e$ of $\nu$, using at most $|S|+1$ exit
types by Carathéodory. The types can be chosen with all positive
hazards $b_m$ at least a fixed power of $e$ up to constants.
Indeed the choices of state, subset and specified actions have
finite ranges. The conditions on products, hazards, conditional laws,
weights and approximation are semialgebraic with real parameters.
The supremum of possible minimum hazards in mixtures with error
less than $e$ is a positive semialgebraic function of $e$. By
one-variable growth it is bounded below by a positive constant
times a power of $e$. Take at least half the supremum. Remove weights
below $e/(|S|+1)$ and renormalize, changing the law by at most $e$.
In particular the mean differs from $p$ by $O(e)$.

Use the monitored exit construction with target $v=p$, these types,
and $A=\log(8/e)$. Stop on a trial that leaves $C$ and record the **level**
at the successor, without needing a strategy there. Each intervening
trip runs its complete experiments as in (7), even through intermediate
states outside $C$. Have live tests
and exhaustion stop at their current state, paying $p$ if still
inside. Use travel (7) between trials with error $e/(4n(|S|+1))$
per trip, ending the experiment on failure. Thus (7) adds at most
$e/4$ to a reply cap. Unauthorized trial moves stop with the actual
successor level. The statistic, immediate excess calculation and
all prefix bounds still apply because they used only the level on
departure. Every sole member now has zero excess on a switch.

We check the duration and errors when the chosen types vary.
Use $\rho=e^2\min_m b_m$. All inverse weights, hazards and tolerances
are bounded by powers of $1/e$ up to constants. Choose $n$ an
appropriately large power of $1/e$ rounded up. Then
$\max_m\beta_m\le e$ and $1/n\le e^2$. For tested members
$n\beta_m\ge\sqrt{n A\theta_m/b_m}$ since $r_m\ge2$ and the
base of the power is at most one. Thus $1/(n\beta_m)$ can be made
smaller than any fixed power of $e$ by increasing the exponent of
$n$. The maximal discrepancy probabilities are bounded by a constant
times $1/(n\rho^2)$ for nonmembers and $1/(n\beta_m\rho^2)$ for
tested members. The one-increment errors in the excess estimates
are bounded by a constant times $A/(n b_m)$ for nonmembers and
$A/(n b_m\beta_m)$ for tested members. These bounds and the fixed
number of types show that the test errors can all be made $O(e)$.
The cap excess is $O(e\log(8/e))$, including the mismatch of the
mean from $p$. The duration is polynomial even with the trip cutoffs.

The prescribed final law approaches $\nu$ at a polynomial rate.
Without flags or travel failures, in a round the probability of an
exit of type $m$ is $(A\theta_m/n)$ times a preceding survival
factor in $[1-A/n,1]$. Conditional on ending in a round, the type
law is therefore within $O(A/n)$ of the chosen weights. Exhaustion,
travel failures and discrepancies together cost $O(e)$ in total
variation. Taking $e$ sufficiently small, for example $e=\eta^2$
for all sufficiently small $\eta$, proves attainability of $\nu$
from a state of $C$. This contradicts closure and proves (8).

### The face argument

Suppose $D_b$ has a live sink $C$. Every direct exit would have
conditional vector at least $p$ and weighted sum at most $b\cdot p$,
forcing equality of the vectors, already excluded. Every member of
$E_0$ has weighted sum at most $b\cdot p$ as well. Thus its closed
convex hull could meet the upper orthant only at $p$, excluded by
(8). The dichotomy forces the live alternative, implemented above.

If $D_b$ has live states but no live sink, each live state there
can reach a terminal in the graph. Use the same shortest-path
construction with attainable laws as for (7), ending on any terminal.
The ideal final mean is the starting vector by harmonicity of $P$
for each selected law and the geometric stopping tail. Approximation
and truncation give prescribed expected payment within $O(\eta)$
of this vector and every reply has expected payment at most the
starting coordinate plus $O(\eta)$ by conditional summation. On the
rare prescribed live failures use identification and uniform punishment.
The finite duration comparison proves the desired payoff.

Finally let $s$ be live in a smallest counterexample. We already
proved weak terminal dominance. If no convex combination strictly
improves at least one coordinate while weakly dominating $P(s)$,
then $P(s)$ is Pareto efficient in the terminal polytope. There is
a strictly positive supporting weight there. Indeed the cone generated
by the finitely many terminal differences from $P(s)$ is closed and
disjoint from the probability simplex of nonnegative unit-sum vectors,
so strict separation supplies such a weight. Weak terminal dominance
of every live state makes this weight maximal also at $s$ among
all states, contradicting the theorem.

One can use the same graph even away from the top face. Every live
sink with no solution must admit either a direct exit with some strict
gain or a mixture in $\overline{\operatorname{co}}E_0$ that weakly
improves $p$ and strictly improves at least one coordinate. In the
latter case (8) rules out equality, but does not by itself supply
obedience when an exiting player gets less on a solo exit than on
the proposed mixture.
