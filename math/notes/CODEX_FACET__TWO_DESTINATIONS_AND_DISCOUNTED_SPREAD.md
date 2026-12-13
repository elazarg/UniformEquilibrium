# Two destinations and discounted spread

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Suppose at a live state $u$ there are just two possible
successors. The players can have arbitrary simultaneous
control over their probabilities, and the current rewards
can depend on the entire action profile. We prove that
in a smallest failure **both successors must be live
and tied with $u$ for every player**. Here a tie means
an $O(d)$ difference of the discounted punishment levels
at weight $d$, even when the limiting levels coincide.

The same conclusion applies to any number of successors
when the outcome vectors lie on a line. We give an
existence theorem allowing such states with terminal
branches, a further test for the tied case, and a
two-by-two obstruction to always passing that test.
The key new estimate uses the spread of a lottery
to justify charging an arbitrary fixed cost on entering
the state. A gain in its mean is unnecessary.

## Model and results

Take finite nonempty player, state and action sets.
Players choose simultaneously and independently given
the public history of realized states and actions.
There is no other signal. A pure profile $a$ at $s$
gives current payments $g(s,a)$ and a law for the next
state $t$. Terminals $z\in Z$ have self-loops and
fixed perpetual payments $r(z)$. Write $S$ for the
other, live states. Bound absolute payments by $M\ge1$.

A solution from a state is a fixed vector $v$ such that
for each $\epsilon>0$ some behavioral profile $\sigma$
and threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and behavioral replacement
$\tau_i$. The payoffs are expected averages of the first
$n$ payments from that start. Solutions from every start
combine by the observed initial state.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
$$
 P_i^d(s)=\min_{p_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,p_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],
 \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
Here $p_{-i}$ is a product. Write $A^d$ for the
one-stage game inside the comparison at the state
being discussed, and $A^0$ for the one-stage game
paying $P(t)$. At terminals $P^d=P=r$. All scaled
differences of linear combinations of discounted levels
divided by $d$ have extended limits, by semialgebraicity
as in [the player discount proof](CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md).

The outcome vector of $a$ at $s$ is
$$
 X_s(a)=\left((\Pr(t=y\mid s,a))_{y\in S},
                   \sum_{z\in Z}\Pr(t=z\mid s,a)r(z)\right).
$$
It records every live probability and the unconditional
contribution from terminals. The **line condition** at
$s$ is that for two outcome vectors $X^0,X^1$ and
numbers $k(a)\in[0,1]$,
$$
            X_s(a)=(1-k(a))X^0+k(a)X^1.                      \tag{1}
$$
For a nonconstant list take its two extreme vectors,
so both endpoints occur. The condition holds if there
are at most two possible successors in total. The
endpoints can also be arbitrary lotteries. A terminal
branch means some pure profile gives positive terminal
probability.

**Local theorem.** In a game failing somewhere with
the fewest live states, at any live state $u$ with
(1) there is no terminal branch, and for every
possible successor $t$ and every player $i$
$$
                     P_i^d(t)-P_i^d(u)=O(d).                 \tag{2}
$$
Moreover the outcome vector cannot be constant.
We will give an additional necessary restriction in
the tied case (2).

**Existence theorem.** Mark a subset $B$ of the live
states. A live end component is a nonempty subset of
$S$ having some pure profile at each state that keeps
play in the set surely, with the combined graph of
**all** such profiles strongly connected. Assume
$$
 C\subsetneq F\text{ live end components},\quad
 C\cap B\ne\varnothing
             \quad\Longrightarrow\quad C\cap B=F\cap B .
$$
At each unmarked live state allow any of the following.

* One player's action determines the successor law.
* The outcome vectors are constant, or satisfy (1)
  with at least one terminal branch.
* Condition (1) holds and for each $i$ the current
  payoff has the form $h_i(a_{-i})+\theta_i k(a)$.

Then all starts have solutions. In particular the
graph condition allows one unrestricted state per
live end component. In the second case the current
payoffs are arbitrary. The terminal branch can be on
just one profile.

The proofs work also under a fixed player set and
state-independent menus. They do not add action labels.

## Elimination facts

Write
$$
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)
$$
for a product $q$. This is at least $P_i(s)$ by the
limiting Bellman equation. We use the following results
of [E, state elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
and [R, redirection](CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md).

* In a smallest failure no live state is solved. A
  solved state could be made terminal at its solution,
  with a reset on the first hit. For minimality within
  a subclass one checks preservation under this change.
* If a game has a solution at some live start, it
  supplies at least one of two inputs from
  [LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
  Each input also suffices for a solution at some live
  start. The first is a sequence of bounded public
  experiments to terminal payments or failure paying
  the live levels, ignoring current payments. From a
  fixed live start the prescribed failure probability
  and all best unilateral gains in expected stopped
  payment tend to zero. The second consists of live
  data at tolerances $\epsilon\downarrow0$. For a
  bounded target $w$ and nonempty live set $C$, use
  products staying there surely with $Q\le w+\epsilon
  \mathbf1$. Require such products at each state,
  strong connectivity of their combined graph and a
  finite mixture of stationary class mean rewards
  within $\epsilon$ of $w$ in sup norm. Each mean
  uses such products on a closed irreducible class.
  Use each game's own levels. These are the two
  implementation facts stated in R.
* Suppose a product $q$ at $u$ is Nash for $A^0$ and
  has the following property. Against $q_{-i}$ every
  action supported by $q_i$ preserves the probabilities
  of all live successors, for every $i$. We call this
  property (L). If $h$ is the probability of reaching
  a terminal at $q$, it suffices for E that on some
  sequence $d\downarrow0$
  $$
            A_i^d(q)\ge P_i^d(u)-o(d+h)\quad(i\in I).          \tag{3}
  $$
  As detailed in [the controlled-state proof](CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md),
  these are the inputs after selection in E. With
  $h>0$, (3) follows at once by convergence and Nash.
  With such inputs, either a solution at a live start
  follows directly or E removes $u$ and lifts a
  solution at a live start of the smaller game to
  one at some original live start. E also supplies
  these inputs when $A^d$ has Nash products satisfying
  (L) along a sequence to zero.

For the local theorem, any such elimination contradicts
minimality. In particular a constant outcome vector is
excluded by applying (L) to Nash products of $A^d$.

## Using the spread of a lottery

Here we do not require (1). Suppose $q$ at $u$ is Nash
for $A^0$, satisfies (L) and has zero terminal probability.
Write $\nu$ for its successor distribution, possibly
including $u$. Assume for some finite $C\ge0$
$$
      \mathbb E_\nu P_i^d(t)\ge P_i^d(u)-Cd\quad(i\in I)
                                                               \tag{4}
$$
for all small $d$. Suppose for some $j$ that
$$
     \mathbb E_\nu|P_j^d(t)-P_j^d(u)|/d
                              \longrightarrow+\infty .       \tag{5}
$$
Then $u$ can be removed. In particular, this works
when the mean comparison (4) is an equality.

Indeed $\nu(u)<1$ by (5). Let $\pi$ be $\nu$ conditioned
on leaving $u$. Then (4) holds with $\pi$ in place of
$\nu$ upon increasing $C$ by the factor $1/(1-\nu(u))$,
and (5) persists. At the limit $\mathbb E_\pi P\ge P(u)$.

Delete $u$ and redirect every transition into it to
the lottery $\pi$. At each retained live state $s$ put
$$
       \bar g_i(s,a)=g_i(s,a)+\Pr(t=u\mid s,a)c_i,
       \qquad c_j=-K,\quad c_i=C\ (i\ne j),
$$
using the increased $C$ and an arbitrary fixed $K>0$.
Only the destination is observed after the retained
action profile in the new game.

### Comparison of levels

The reduced levels satisfy $\bar P\ge P$ on the
retained states. For $i\ne j$ apply (4).
At the original discounted levels the change of the
discounted comparison on redirection per unit of
redirected probability is
$$
        d C+(1-d)(\mathbb E_\pi P_i^d(t)-P_i^d(u))\ge0 .
$$
Thus the restriction is a subsolution and monotone
contraction gives the claim on taking limits.

For $j$ fix $0<\delta<1$ and, separately at each $d$,
use the convex increasing function
$$
     f(x)=x+\delta(|x-P_j^d(u)|-2M).
$$
On $[-M,M]$ it is at most the identity and within
$2M\delta$ of it. In the original game the transformed
levels $f(P_j^d)$ are a subsolution. In fact against
each product of opponents take a reply giving
$\mathbb E[d g_j+(1-d)P_j^d(t)]\ge P_j^d(s)$. Then
$$
 \mathbb E[d g_j+(1-d)f(P_j^d(t))]
    \ge f\big(\mathbb E[d g_j+(1-d)P_j^d(t)]\big)
    \ge f(P_j^d(s))
$$
by $g_j\ge f(g_j)$ and Jensen's inequality. Keeping
the true terminal prices can only increase the comparison.

At these transformed prices, the change per unit
redirected is at least
$$
 -dK+(1-d)\left[-Cd+
                \delta\mathbb E_\pi|P_j^d(t)-P_j^d(u)|\right].
$$
This is nonnegative for all sufficiently small $d$
at fixed $K,\delta$ by (5). Hence the transformed
subsolution survives in the reduced game. Pass to the
limit in $d$ and then let $\delta$ tend to zero. This
proves the level comparison for every fixed $K$.

### Lifting

For a bounded experiment in any one of these games,
whenever $u$ is reached in the original game play $q$
repeatedly up to the first departure from $u$.
Feed that destination to the reduced tree. On an
unsupported move stop at the actual successor with
its terminal reward or failure at its original live
level. Impose the same stop at a late timeout.
Use the original level on reduced failure.

Given a retained history and its next joint action,
let $v(t)$ be the vector of best remaining reduced
payments at the possible redirected destinations.
By the reduced limiting Bellman comparison and backward
induction $v(t)\ge\bar P(t)\ge P(t)$. Use price
$F=\mathbb E_\pi v$ throughout the trip at $u$.
A supported unilateral move leaves the law $\nu$
unchanged by (L), so its one-step expected price
with $F$ on a return is exactly $F$. For an unsupported
move the upper bound at the stop is
$$
         Q(u,q)=\mathbb E_\nu P\le\mathbb E_\pi P\le F
$$
in the acting player's coordinate, by Nash, (4)
at the limit and conditioning on departure. The
timeout comparison also follows, with price at
least the level on each possible successor. Thus
E's backward induction bounds every original reply
by its reduced best payment, including replies
conditioning on the intermediate observations.
Under prescription the law of the destination is
$\pi$ and the duration has geometric tail. Take
timeouts with vanishing total prescribed probability,
separately for each bounded tree. Repricing failures
costs vanishing prescribed error for fixed $K$.
This proves the first lift.

Otherwise take $K\to\infty$ through smaller games
with live data at tolerances $\epsilon_K\to0$.
The argument of R under “If the smaller games supply
live data” applies with the following details.
Take a subsequence with fixed live set $D$. The
targets $w^K$ are bounded above by bounded upper
rewards up to tolerance, and bounded below because
$P\le\bar P\le w^K+\epsilon_K\mathbf1$ there. Take
$w^K\to w$. For the mixture of stationary class
laws the average $\alpha_K$ of the original
probability of entering $u$ satisfies
$$
                 -M-2\epsilon_K\le M-K\alpha_K
$$
by the mean comparison for $j$. Thus $\alpha_K\to0$.
Preserve the state balance equations, the original
mean rewards and $\alpha_K$ using a bounded number
of state-product atoms by Carathéodory's theorem.
In a limit of these distributions every positive
atom avoids $u$ and the balance equations hold for
the original law. The original limiting mean $w'$
dominates $w$, since the positive corrections have
mean tending to zero and the negative correction
can only lower the reduced mean. The balanced atoms
give a finite mixture of stationary class means by
the extreme point argument in R. This uses no
correlating device.

For every retained product original $Q$ is bounded
by reduced $\bar Q$, using $\mathbb E_\pi\bar P\ge
P(u)$ on each redirection, also after deviations.
Thus the limiting atoms have $Q\le w$. For travel,
use the reduced allowed products at each $K$ in
the original game. If any can lead to $u$, then
$\pi$ is supported on $D$. Adjoin $u$ with $q$.
It has $Q\le\mathbb E_\pi P\le w^K+\epsilon_K\mathbf1$.
All reduced paths lift since every positive atom of
$\pi$ can be reached from $u$, which is itself reached
from $D$. If none can lead to $u$, use $D$ alone.
These products and the limiting mixture give original
live data at $w'$ with vanishing tolerances. This
proves the second lift. Thus solutions in all the
smaller games yield a solution at some original live
start.

## Applying the comparison on a line

At $u$ suppose (1) holds with distinct endpoints.
Write $k(q)$ for the expectation of $k(a)$. For each
player the expected successor price under a pure
profile has the form
$$
        \mathbb E_a P_i^d(t)=B_i^d+\Delta_i^d k(a).
$$
This includes all terminal contributions. Denote
the limits by $B_i,\Delta_i$.

If $\Delta_i^d/d$ is bounded for every player, then
all $\Delta_i=0$. Every pure profile is Nash for
$A^0$ and satisfies (L). A terminal branch therefore
allows elimination by (3). Without one, every pure
profile satisfies (4), since the range of its
successor comparisons over profiles is $O(d)$ and
the discounted Bellman equation adds only $O(d)$
to this range. Any violation of (2) now gives (5)
on a pure profile reaching the indicated successor,
by existence of the extended limits. This eliminates
$u$ as well.

Suppose next that at least one $\Delta_i^d/d$ tends
to signed infinity. Call these players strict, with
the corresponding sign. In an auxiliary game each
strict player maximizes $k$ for a positive sign or
minimizes $k$ for a negative sign. Give each remaining
player either sign. If all strict signs agree, use
that sign for everyone and take a pure profile at
their preferred endpoint. Otherwise take any Nash
product $q$ of this auxiliary game.

In both cases $q$ is Nash for $A^0$ and satisfies
(L). Indeed all supported moves preserve the expected
$k$ by indifference in the auxiliary game, and every
nonzero $\Delta_i$ has the specified sign. Moreover
(4) holds. For a strict player, $q_i$ is a best
reply at successor prices $P^d$ for all small $d$.
Including current rewards can change the comparison
by at most $2Md$. For other players use the bounded
range argument above.

Positive terminal probability now suffices by (3),
and (5) suffices by the spread argument. Otherwise
all successors with positive probability at $q$ tie
with $u$ for every player. This forces $k(q)$ to be
an endpoint. Indeed at an interior $k(q)$ the live
probabilities contain the supports of both extreme
vectors. Both extremes have zero terminal probability
by affinity of total terminal mass. Thus their prices
differ by only $O(d)$ for every player, contradicting
strictness.

### A player can force the endpoint

Reverse the coordinate if needed so $k(q)=0$.
Some strict player $j$ prefers zero, by the choice
when all strict signs agree. In particular
$\Delta_j^d/d\to-\infty$. All outcomes at zero are
live, with a common law, and
$P_i^d(u)=B_i^d+O(d)$ for every $i$.

Player $j$ has a pure action forcing $k=0$ against
all profiles of the others. Otherwise against uniform
opponents every action has positive expected $k$,
bounded below by a common $\lambda>0$. The discounted
upper bound for $j$ would be
$$
        P_j^d(u)\le dM+(1-d)(B_j^d+\lambda\Delta_j^d),
$$
contradicting $P_j^d(u)=B_j^d+O(d)$.

Restrict $j$ to the nonempty set of all these forcing
actions. We show that some Nash product $x$ for the
**current** rewards in this restricted game satisfies
(3) with $h=0$. Define
$$
          l_i=\lim_{d\downarrow0}
               \frac{P_i^d(u)-(1-d)B_i^d}{d}.
$$
These limits are finite by the ties and semialgebraicity.
For $i\ne j$, against each product of opponents with
$j$ restricted, some action gives current reward at
least $l_i$ in expectation. This follows directly
by the unrestricted discounted equation because
every action faces the same successor comparison.

For $j$, first take any fixed full-support opposing
product. Every nonforcing action gives strictly
positive expected $k$. Since $\Delta_j^d/d\to-\infty$,
for all sufficiently small $d$ a discounted best
reply must force zero. The discounted equation then
gives a maximum current reward over forcing actions
at least $l_j$ on passing to the limit. This extends
to all opposing products by density and continuity
of the finite maximum. No uniform discount cutoff
over opposing products is needed.

Thus at a Nash product $x$ of the restricted current
game each expected current reward is at least $l_i$,
giving (3). Player $j$ optimizes also at $A^0$ since
$\Delta_j\le0$, and all others face the fixed law
under every change. This gives Nash for $A^0$ and
(L), so E applies. It proves the local theorem.

## Different choices for the two implementations

We now strengthen the local conclusion in the
remaining case of (1)–(2), with all successors live
and a nonconstant outcome vector. Define
$$
 \theta_i=\lim_{d\downarrow0}(1-d)\Delta_i^d/d,\qquad
 U_i(a)=g_i(u,a)+\theta_i k(a),\qquad
 m_i=\min_{p_{-i}}\max_{\alpha_i} U_i(\alpha_i,p_{-i}).
$$
The limits are finite. By subtracting $(1-d)B_i^d$
and dividing by $d$ in the discounted equation,
$$
         (P_i^d(u)-(1-d)B_i^d)/d\longrightarrow m_i .         \tag{6}
$$
Indeed the arrays after adjustment converge uniformly,
and the minmax is Lipschitz in the uniform norm.

Consider these two finite sets of requirements.

1. A product $q$ has $k(q)=k_*$, and every supported
   action of each player gives the same expected $k_*$
   against the other marginals.
2. A probability distribution $\lambda$ on pure
   profiles has $\mathbb E_\lambda k=k_*$ and
   $\mathbb E_\lambda U_i\ge m_i$ for every player.

**Additional restriction.** In a smallest failure there
is no common $k_*$ satisfying both requirements.
The distribution in the second requirement can
be arbitrary. It is used in an occupation measure,
never as a choice of a correlated joint action in play.

To prove this, suppose both exist. All successors
have the same limiting vector $p=P(u)$, so all
products at $u$ have $Q=p$ and are Nash for $A^0$.
The product $q$ satisfies (L). Its law $\nu$ of the
next state equals the law under $\lambda$, by (1).
By (6)
$$
             \mathbb E_\lambda A_i^d\ge P_i^d(u)-o(d).       \tag{7}
$$

If $\nu(u)=1$, every profile of positive $\lambda$
mass keeps play at $u$ and (7) gives an average
current reward at least $p$ on passing to the limit
after subtracting $(1-d)P^d(u)$ and dividing by $d$.
The mixture of these pure stationary means on the
singleton therefore gives live data.

Otherwise construct E's reduced game using the
common successor law at $u$ and **the current reward
averaged under $\lambda$** for visits there. Namely
from a retained state and pure profile, take the
first stage and any ensuing visits to $u$ until the
next retained or terminal state $Y$. Write $L$ for
the number of stages and $G$ for the sum of their
current payments with that convention. The tail is
geometric. Use successor law of $Y$ and current reward
$$
      \bar g(s,a)=\frac{\mathbb E_{s,a}
                          [G+(C_*-L)P(Y)]}{C_*},
      \qquad
      C_*\ge\max_{s,a,y}\mathbb E_{s,a}[L\mid Y=y],           \tag{8}
$$
including only positive conditioning events.
E's discounted comparison uses (7) at the removed
state, giving $\bar P\ge P$. In detail, telescope
the discounted inequalities up to $Y$, using a
level reply at the retained state. The total error
is $o(d)$ by the bounded expected duration. Expansion
to first order using the bounded second moment of
$L$ agrees up to $o(d)$ with the comparison in (8)
at weight $C_*d$ and continuation $P^d(Y)$, because
$\mathbb E[(C_*-L)(P(Y)-P^d(Y))]\to0$. The resulting
$o(d)$ subsolution deficit costs $o(1)$ by contraction.

For bounded experiments use $q$ at $u$ and E's
lift unchanged. It uses (L), Nash for $A^0$ and
the common law. Current rewards in the trips play
no role.

For live data at tolerance $\epsilon$ and target
$w$, use E's enlarged live set, adjoining $u$ if
any allowed retained product can reach it. If so,
every successor outside $u$ under $\nu$ must be in
the retained live set and has level $p$. Hence
$p\le w+\epsilon\mathbf1$. The product $q$ supplies
the paths through $u$. Every pure profile used by
$\lambda$ also stays in the enlarged set with $Q=p$.
At retained products the original $Q$ is bounded by
$\bar Q$ because after a transition to $u$ the
reduced endpoint has levels at least $p$. This
comparison also applies to unilateral changes.

For each reduced stationary class, start a trip
with its invariant law and form expected visit counts,
using at $u$ the weights of $\lambda$ for the split
over pure profiles. These counts balance because
the average law there is $\nu$ and the initial and
endpoint laws agree. Pool counts with the given
mixture weights and divide by the pooled expected
duration. As in R this balanced distribution on
state-product pairs decomposes into a finite mixture
of stationary class laws. With pooled expectations
the actual mixture mean satisfies
$$
  (\mathbb E L)w'_i=\mathbb E G_i
       \ge C_*(w_i-\epsilon)-(C_*-\mathbb E L)(w_i+\epsilon).
$$
This is E (7), since the coefficient of $P_i(Y)$
subtracted in recovering $\mathbb E G_i$ from (8)
is nonnegative in expectation conditional on the
retained start, profile and endpoint. Thus $w'\ge
w-2C_*\epsilon\mathbf1$. The products and paths
above give original live data with vanishing errors.
This proves the additional restriction.

## Proof of the existence theorem

We may even replace the last case of the theorem
by (1) and the two finite requirements above for
**every** choice of $\theta\in\mathbb R^I$, using
$U_i=g_i+\theta_i k$ and recomputing $m_i$. This
is a test on the arrays with only real quantifiers.
It holds for the last case stated in the theorem.
Indeed against any opponents the own-action comparisons
are those of $(\theta_i+\theta_i^0) k$, where
$\theta_i^0$ denotes the original coefficient in
the current reward. Give each player the sign of
this sum, choosing either sign for a zero. A Nash
product for the resulting signed $k$ game preserves
$k$ on supported changes and is Nash for $U$.
Take its own product law for $\lambda$.

Suppose a failure in this class has the least number
of live states. Making a solved live state terminal
and dropping any mark on it preserves the class.
In fact the transformation of each outcome vector
drops one live probability and adds this probability
times the fixed solution to the terminal contribution.
It preserves (1) with the same $k$, allowing collapse
to a constant. Every old terminal branch persists,
and every live end component still present was one
originally. Single control is preserved. Thus there
is no solved live state.

If all live states are marked, the graph condition
excludes proper nesting and the
[nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
applies. Otherwise eliminate one unmarked live state
$u$. For single control use the controlled-state
proof. For (1) with a terminal branch or a constant
outcome vector use the local proof above. For the
remaining unmarked states the same proof works up
to (2), and in that case the two finite requirements
give the last reduction.

We check that every smaller game used here belongs
to the class, keeping the marks. In every construction
the transition into $u$ from a retained state is
replaced by a fixed distribution on retained states
and terminals, with direct transitions unchanged.
Thus the new outcome vector is linear in the old
one. This preserves single control, constant outcomes
and (1), again allowing collapse. Terminal branches
persist. At each retained state the new current
payment has the form
$$
        g'_i(s,a)=\gamma g_i(s,a)+b_i+\ell_i(X_s(a)),
                    \qquad\gamma>0
$$
with constants and a linear functional. For the
penalty this follows from the formula for $\bar g$.
For (8) and the same formula in E, the original first
payment has coefficient $1/C_*$. On a direct transition
the correction uses only the expected endpoint level,
including the recorded terminal contribution. The
additional terms on entering $u$ are fixed conditional
expectations times its probability of entry. On (1)
the added terms are therefore affine in $k$. Hence
the finite requirements for all $\theta$ persist
by rescaling and shifting $\theta$ and adding a
constant to each player's comparisons. The case of
a collapsed line needs no such test.

Finally each reduced live end component lifts to an
original one by adjoining $u$ if any of its staying
profiles could enter $u$. In that case the fixed
rule there reaches the component surely without
any terminal, since its exit distribution was used
for redirection. The support of that rule stays in
the enlargement, and every reduced edge can be
followed, possibly through $u$. Use all staying
profiles at the retained states in this construction.
The enlargement preserves inclusions and has the
same marked intersection as the reduced component.
Thus the graph condition passes to the smaller game.

Minimality now supplies solutions to the smaller
games and the lifts contradict failure. This proves
the existence theorem.

## Small tests and the remaining obstruction

**Terminal branch with arbitrary current incentives.**
Take live states $s,t$ and a zero terminal. Two players
choose bits at either live state. On $11$ terminate,
otherwise go to the other live state at $s$, and at
$t$ stay at $t$ on $00$ and go to $s$ on $01,10$.
At $s$ give matching pennies as current payments,
one to player 1 on a match and minus one otherwise,
with the opposite to player 2. At $t$ use arbitrary
current payments. Mark just $t$. The theorem applies.
At $s$ neither player determines transitions and
pricing the successor $t$ at zero gives, for every
positive weight, a unique fair Nash product in the
one-stage comparison. Each player can change the
live probability within support. Thus the uniform
test in E for leaving $s$ unmarked fails. The sets
$\{t\}$ and $\{s,t\}$ are nested end components.

For the next two tests let $u$ lead to $b$ with
probability $k$ and to $c$ otherwise. At $b,c$ go
to a zero terminal with current payments zero, so
the endpoints are tied and $\theta=0$.

**Different choices help.** Take matching pennies
as above at $u$, and
$$
               k=\begin{pmatrix}
                     0&2/5\\3/5&1
                  \end{pmatrix}.
$$
Both minmax levels are zero. Every product preserving
$k$ on supported moves must be pure, since each
player's change of bit strictly increases $k$ from
0 to 1 in that bit with the other fixed. No pure
profile meets both current floors. Take $q$ pure
at $01$. The distribution putting masses $3/10$,
$1/2$, $1/5$ at $00,01,11$ respectively gives both
players zero and the same $k_*=2/5$. The two
requirements therefore pass.

**They need not suffice for all tables.** Set
$$
 k=\begin{pmatrix}0&0\\0&1\end{pmatrix},\qquad
 g_1=\begin{pmatrix}-2&1\\1&-1/2\end{pmatrix},\qquad
 g_2=\begin{pmatrix}1&-2\\-2&4\end{pmatrix}.
$$
Player 1 chooses rows. Against probability $x$ of
column 1 the two rewards are $-2+3x$ and $1-3x/2$.
Their maximum has minimum zero at $2/3$. Against
probability $y$ of row 1 player 2 has rewards
$1-3y$ and $-2+6y$ with minimum of the maximum
zero at $1/3$. Thus both $m_i$ and both discounted
levels at $u$ are zero.

Every distribution meeting the two floors must give
$11$ positive mass, because $g_1+g_2=-1$ at all
other profiles. It cannot concentrate on $11$ since
$g_1(11)<0$. But $k(q)$ is the product of the two
probabilities of playing 1. When this product is
strictly between zero and one, some player mixes
against positive probability of 1, and can change
$k$ within support. Thus no common $k_*$ exists.
This is a failure of the proposed selection for
tied states. The game itself is solved by eventual
zero payments under every profile.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proofs use actual action labels throughout.

**Next question.** Can the reduced game keep a
separate choice of exit probabilities for each
incoming profile, or use the continuation prices
at its actual histories, when no single $k_*$ meets
both requirements? In the last example all actual
long-run prices are zero, so a change of exit odds
is harmless at those prices.
