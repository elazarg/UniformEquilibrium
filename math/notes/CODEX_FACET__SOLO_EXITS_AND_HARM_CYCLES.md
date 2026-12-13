# Solo exits and cycles of harm

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can one remove a move to a lower punishment level even
when the move becomes very attractive upon an opponent's
quit, and the other players can hurt one another by quitting?
We give a necessary cycle of **strict** losses in a region
controlled by one player. We obtain existence when the
cycle is absent. In particular there is no comparison
required on the payments at simultaneous quits.

The main device is to raise some terminal payments without
bound. We first exclude excessive continuation payments
for the controller at each fixed price. We then track
the law of the terminal profile, including the rare events
that carry payments of the order of the price.

## Problem

Take finite nonempty sets of players, states and action
menus, with independent simultaneous behavioral choices
given public history. States and realized actions are
public, with no further signal. A profile $a$ at $s$ gives
a current payment $g(s,a)$ and a law for the successor $t$.
Designated terminals are self-loops with fixed perpetual
payments $r(z)$. Call the other states live. Allow signed
payments, bounded in absolute value by $M\ge1$ before
modification.

A solution at $s$ is a fixed vector $v$ such that for every
$\epsilon>0$ there exist a profile $\sigma$ and a threshold
$N$ giving
$$
 \|g_n(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,j}(s,\tau_j,\sigma_{-j})\le g_{n,j}(s,\sigma)+\epsilon
$$
for every $n\ge N$, player $j$ and unilateral behavioral
replacement $\tau_j$. The payoffs are expected averages
of the first $n$ payments. Use the original levels
$$
 P_j(s)=\lim_{d\downarrow0} P_j^d(s),\qquad
 P_j^d(s)=\min_{q_{-j}}\max_{\alpha_j}
   \mathbb E_{\alpha_j,q_{-j}}[d g_j(s,a)+(1-d)P_j^d(t)]
$$
with independent opponents. We use the level and punishment
results of [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
and the finite tests of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).

## Region and finite test

Fix a nonempty set $H$ of live states and one player $i$.
At each $s\in H$ impose the following conditions.

* The pure profiles staying live are a product of nonempty
  continuing menus. All other profiles terminate surely.
  Call actions outside the continuing menus quits.
* Mark a nonempty proper subset of the continuing actions
  of $i$. Against every pure combination of continuing
  opponents, each mark gives $\mathbb E P_i(t)<P_i(s)$.
  Each quit of $i$, if any, also gives strictly less than
  $P_i(s)$ against every such combination.
* The **retained profiles**, those continuing profiles with
  no mark, keep play in $H$ surely. The destinations of
  marked moves need not be in $H$.

A label $a=(s,j,\beta)$ consists of a state in $H$, a
player $j\ne i$ and one of this player's quits there.
Write $s_a,j_a$ for the state and player. Let $R_a$ be
the finite set of expected terminal vectors obtained by
replacing $j$'s action in a retained profile at $s$ by
$\beta$. Write
$$
 d_a=\max_{r\in R_a} r_{j_a},\qquad
 l_a=\min_{r\in R_a} r_{j_a}.
$$
Draw an arrow $a\to b$ if some $r\in R_b$ has
$r_{j_a}<d_a$. Self-loops count. Different retained
actions may give different vectors for the same quit,
so even a single label can have a loop.

Here is the stronger test. Fix **any** positive weights
$c_j$ for $j\ne i$, normalized so $c_j\ge1$, and put
$c_i=0$. Seek a nonempty set $A$ of labels such that
for every $a\in A$ there are $G^a,\lambda_a$ with
$$
 \begin{split}
 &G^a\in\operatorname{conv}\bigcup_{b\in A} R_b,\qquad
   \lambda_a>0,\qquad w^a=G^a+\lambda_a c,\\
 &w^a\ge P(s_a),\qquad w^a_{j_a}\le d_a,\qquad
   w^a_{j_b}\ge l_b\quad\text{for all labels } b
                                      \text{ at }s_a .
 \end{split}                                                   \tag{1}
$$
For fixed weights this uses finitely many linear feasibility
tests. Each member of $A$ has an outgoing arrow within
$A$ because $G^a_{j_a}<d_a$. Hence (1) requires a directed
cycle.

**Theorem.** In each of the following situations (1)
is necessary, for every choice of the weights. The set
$A$ may depend on the weights.

1. The game minimizes first the number of live states
   and then the number of positive live triples
   $(s,a,t)$ among games failing to have a solution
   somewhere.
2. Under the retained profiles, $H$ has no nonempty
   proper subset in which one can stay surely by some
   choice of retained profile at each of its states,
   and some state of $H$ has no solution in the original
   game.

Thus in the second setting, exclusion of (1) for even
one choice of weights gives solutions **throughout**
$H$, regardless of the game outside it. For instance
the retained transitions could be a single directed
cycle. All such solutions can be used as terminal
payments when solving the remaining game by the
substitution argument of L. If that game has no nested
live end components, the
[existence theorem for that case](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
(**F**) finishes the construction.

## Modified game

Fix $c$ and an integer $K>2M$. Leave current payments
unchanged. On every mark make the successor a terminal
recording the original triple. Give the following perpetual
payments from the next stage.

* Against continuing opponents the controller $i$ gets
  $P_i(t)$ and every opponent $j$ gets $Kc_j$.
* If any opponents quit, $i$ gets $K$. Each quitting
  opponent keeps the original payment and each continuing
  opponent gets $Kc_j$.

All payments on marked profiles dominate the original
successor levels. Others are unchanged. The new levels
$P^K$ on $H$ satisfy $P^K\ge P$, by (1) of
[the removal argument](CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md)
(**D**) and monotonicity in the payments on old terminal
branches. From $H$ the only live states needed in this
modified game are in $H$.

In case 1 every original live state is unsolved by
[the minimality argument](CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
and the modified game has solutions everywhere by
strict decrease of the triple count. No menu is changed.
In case 2 fix an unsolved state $o\in H$. The modified
game restricted to $H$ and terminals has solutions by F,
since its only possible live end component is $H$.
Furthermore, in case 2, from any state in $H$ one hits
$o$ or terminates within a common finite number of steps
with probability at least $1/2$ against any joint policy.
Indeed successively delete from $H\setminus\{o\}$ all
states with no retained profile staying in the remaining
set surely. The set empties by hypothesis. At each step
there is a uniformly positive chance of terminating or
descending in deletion rank, so repetition gives the bound.

### Transfer at small probability

At fixed $K$ the modified game restricted to $H$ and
terminals has no solution implemented with prescribed
probability of ever terminating tending to zero.
Otherwise transfer these uniform approximations to the
original game as in D. Follow the prescription up to
the first mark. At a live successor there identify and
punish, with error tending to zero. The prescribed loss
is $O_K(\rho)$ where $\rho$ is the probability of a mark,
and the unconditional chance of a wrong assignment under
any replacement is at most $2(|I|-1)\sqrt\rho$. Correct
punishment caps at the payment on the mark up to vanishing
error on sufficiently long horizons, and the actual
payments at coincident quits can only be smaller. Thus
we have an original solution, impossible in case 1.

In case 2 the original approximations so obtained hit
$o$ within the fixed bound with probability at least
$1/2-o(1)$, by coupling up to modified termination.
Along a subsequence some bounded first-hit history has
probability bounded away from zero. Condition there
using [the continuation proof](CODEX_FACET__CONSISTENT_CONTINUATIONS_AT_A_CUT.md)
(**C**). For clarity, fix the generalized limit of LM
and use tests allowing bounded unilateral prefixes
followed by the level, or by the prescribed conditional
generalized mean at histories of positive prescribed
probability. Original uniform approximations pass these
tests at vanishing errors by LM. The conditional errors
at the chosen history also vanish by C (3). Take a
convergent subsequence of the conditional means. The
finite test criterion of LM now gives a solution at $o$,
again impossible.

It follows by LM's nonarrival result that the following
finite experiments exist at every start in $H$.

## Terminal laws at fixed price

In the modified game stop at the first terminal or at
a finite deadline. Pay the terminal vector upon arrival
and $P^K$ on failure to arrive by the deadline. Ignore
stage rewards in these experiments. Let $U$ be the
prescribed expected vector, $B_j$ player $j$'s best
unilateral payment against the prescription and $f$ the
prescribed failure probability, all also defined in
conditional experiments. Use the error
$$
                e=f+\sum_j(B_j-U_j).
$$
LM gives experiments with $e\to0$, with no common
deadline required. Let $X_s^K$ be all limits of pairs
$(U,\nu)$ from such sequences at $s$, where $\nu$
is the prescribed subprobability law of the terminating
triple, remembering the original action profile and
successor. These sets are nonempty and compact by a
diagonal argument. In a limiting pair $(w,\nu)$ the
law has mass one, $w$ is its mean modified payment,
and the conditional distribution of the successor
given the terminating state and profile is the game's
original kernel. Indeed in $H$ termination in the
modified game is determined by the state and profile.

Write $\mu(\nu)$ for the probability of a mark in this
law. We will use
$$
                 K\mu(\nu)\ge\gamma>0                         \tag{2}
$$
for every sufficiently large $K$, every $s\in H$ and
every pair in $X_s^K$, with fixed $\gamma$. We prove
this after bounding the one-step hazards.

### Exact products and estimates along play

At a nonterminal node let $q$ be the prescribed product.
Give each child the vector of its $B_j$'s and let $D$
be the sum of one-stage regrets at $q$ for those payments.
Backward induction gives $B_j\ge P^K_j$ everywhere by
the limiting Bellman inequality. At each internal node
$B_j$ equals the best one-stage payment and $e$ exceeds
the prescribed conditional expectation of child errors by
exactly $D$. Thus
$$
 \sum_h \Pr(h)D(h)\le e_0,\qquad
 \Pr(\text{some }e(h)>\eta)\le e_0/\eta,                       \tag{3}
$$
where $e_0$ is the initial error and the sum is over
internal nodes. These are telescoping and stopping at
the first violation. In particular $w\ge P^K(s)$.

Along any sequence of live nodes with $e\to0$ at this
fixed price take limits of the products, child best
values and conditional pairs, passing to subsequences.
These nodes are eventually internal since a failed leaf
has $e=1$. The limiting root pair belongs to $X_s^K$.
The product is Nash for the limiting child payments
since $D\le e$. Every supported retained profile has
child values on each positive branch given by pairs in
$X_t^K$, since the child errors vanish there by (3).
Unsupported child best values may simply be kept at
their limits. The prescribed expected child value equals
$w$. Call these data an exact representation. Every
pair has such a representation. All pure terminal
actions have their actual modified payments also off
support.

## A maximum principle for the controller

Write $m$ for the product probability of a mark and
$h$ for the probability that at least one opponent quits.
These events are independent. At any exact representation
$m<1$. Indeed against sure marking each opponent strictly
prefers continuing to quitting, leaving the controller
strictly below $P_i(s)$ on every mark. Let $\Delta>0$
be a common lower bound on the strict gaps for marks
and controller quits against continuing opponents.
If $h\le b=\Delta/(2(K+M))$, each mark pays at most
$P_i(s)-\Delta/2$, so has pure regret at least
$\Delta/2$. This last estimate holds also at internal
nodes of actual experiments.

We claim
$$
                   V=\max_{s,(w,\nu)\in X_s^K} w_i\le M.       \tag{4}
$$
Suppose $V>M$. In every exact representation a supported
unmarked action of $i$ gives at most $(1-h)V+hM$ by
the child bounds and the original terminal payments.
Hence for some $0<\delta<V-M$ with
$2\delta<b(V-M)$, every exact representation with
$w_i\ge V-2\delta$ has $h<b$. By compactness at fixed
$K$, at actual live nodes with $e$ sufficiently small
and $B_i\ge V-\delta$ one has $h<b$ as well. Otherwise
taking limits would contradict this conclusion.

Take experiments approximating a maximizing pair. Stop
at the first terminal, failure, node with $e>\eta$ or
node with $B_i<V-\delta$, taking $\eta\downarrow0$
with $e_0/\eta\to0$. Before stopping, each mark has
regret at least $\Delta/2$, so the chance of taking any
such mark is at most $2e_0/\Delta$ by (3). Except on
this event, failure and the error violation, the stopped
conditional $U_i$ is at most $\max(M,V-\delta)$.
The exceptions have vanishing probability, and the
price is fixed. Since $U_i$ is a martingale under the
prescription, this contradicts convergence to $V$.
This use of the finite experiments rules out an
indefinitely repeated high continuation value.

At exact representations, deviation to any mark gives
at least $hK-M$, so
$$
             h\le 2M/K,\qquad m\le 2M/K.                     \tag{5}
$$
For the second bound, if $m>0$ then $h>b$. A supported
opponent quit pays at most $M$, while continuing gives
that player at least $mK-M$ because all child payments
are at least $-M$. For sufficiently large $K$ every
controller quit has regret at least $\Delta/2$ by the
first bound and the original bound $M$ on its payments.

Fix any such $K$, increasing the lower cutoff so
$3M/K<1/2$. By the same compactness argument, at
actual nodes with $e$ sufficiently small we have
$h,m\le 3M/K$ and all controller quits have regret
at least $\Delta/3$. The required smallness of $e$
may depend on $K$. In experiments giving any pair,
discard play from the first violation of this error
threshold, at probability cost tending to zero by (3).
Controller quits have total probability tending to
zero by (3). At the remaining nodes the probability
of two or more opponent quits is at most $C h/K$
by independence and (5) with $3M$ in place of $2M$,
with $C$ independent of $K$. The probability of a
mark and an opposing quit is at most $3M m/K$.
Each of these hazards refers to immediate termination.
Summing and taking limits at fixed $K$ gives
$$
 \begin{split}
 &\nu(i\text{ quits})=0,\qquad
 \nu(\text{multiple opponent quits})\le C/K,\\
 &\nu(\text{mark and opponent quit})\le 3M\mu(\nu)/K .
 \end{split}                                                   \tag{6}
$$

### Proof of (2)

If (2) fails, take $K\to\infty$ and pairs with
$K\mu\to0$. In case 1 pass to a fixed starting state.
In case 2 we can take the pairs at $o$. Indeed an
exact representation averages the child laws on the
support, by finite conditioning in the defining
sequences. Iterate for the bounded hitting time above,
choosing a new representation at each live child.
By (5) and absence of controller quits the chance of
termination in this bounded time is $O(1/K)$. Hence
we reach $o$ with probability bounded below, and some
conditional pair there still has $K\mu\to0$.

At this unsolved start take actual experiments with
$e_0\to0$ and $K$ times the prescribed mark probability
tending to zero. In the original game stop also at marks.
Use the original level on any live stop, including at
the deadline, and the actual payment on any old terminal.
Each leaf payment only decreased, so no unilateral best
payment increased. The change in prescribed means tends
to zero, bounded by $O(K)$ times the mark probability
plus $O(K)$ times the failure probability, which we choose
$o(1/K)$ in the approximation. Thus original failure
probability and regret vanish. The bounded experiments
give a solution by L. Explicitly, at live stops identify
and punish with vanishing error. Wrong assignment under
a replacement has probability at most $2(|I|-1)$ times
the square root of prescribed failure probability.
For each experiment the finite prefix and the common
punishment threshold cost vanishing fractions of all
sufficiently long horizons. Take a convergent subsequence
of prescribed original payments before choosing the
accuracy. This contradiction proves (2).

## Passing from terminal laws to a cycle

At each sufficiently large fixed $K$ there is an exact
representation with a supported opponent quit. Indeed
take any limiting pair and approximating experiments.
By (2) the total mark probability has positive limit.
Nodes with $h\le b$ contribute vanishing mark probability
by (3) and the mark regret bound. Discard also the nodes
after or at the first error violation as in (4). Select
nodes with $h>b$ and take a limit at this fixed price.
Then $h\ge b>0$.

More generally, if a label $a$ occurs with positive
probability as the only quit against retained actions
in any limiting law at fixed $K$, there is an exact
representation at $s_a$ in which the indicated quit
is a best reply. Its probability in this representation
may be zero. Indeed the total prescribed probability
of using this quit, summed over visits before termination
and before the first error violation, stays bounded
away from zero in the approximating experiments.
The same sum weighted by its pure regret tends to
zero by (3). Select nodes with vanishing error and
vanishing pure regret, and pass to a limit. The quit
is terminal even off support.

Consider any exact representation at $s_a$ with this
best reply and associated pair $(w,\nu)$. Then
$$
 w_{j_a}\le M,\qquad
 w_{j_a}\le d_a+O(1/K),\qquad
 w_{j_b}\ge l_b-O(1/K)\quad(s_b=s_a).                          \tag{7}
$$
Indeed each opponent quit always keeps its original
payment, and against the prescribed others faces only
retained actions except with probability $O(1/K)$
by (5) and absence of controller quits. Moreover on
a mark without opposing quits, $j_a$ gets at least
$K$, and otherwise at least $-M$. Hence
$$
            \gamma\le K\mu(\nu)
                    \le \frac{2M}{1-3M/K}                     \tag{8}
$$
by (2), (6) and $w_{j_a}\le M$.

Let $A$ consist of all labels having probability bounded
away from zero as the sole quit against retained actions
along **some** sequence of limiting laws with $K\to\infty$,
allowing any starts in $H$. This is nonempty. At each
large $K$ choose the representation with a supported
opponent quit proved above. Its law satisfies (8), so
the mass on solo quits against retained actions tends
to one by (6). There are only finitely many labels.

For each $a\in A$ take a witnessing sequence. At each
of its prices pass to the pair at $s_a$ obtained from
the best-reply selection above. These new laws still
satisfy (8). Pass to a subsequence with $K\mu\to
\lambda_a>0$ and with converging laws and means.
The means are bounded since only marks can pay more
than $M$. In the limit all probability is on solo quits
against retained actions with labels in $A$. Hence the
contribution of the unmarked profiles tends to some
$G^a$ as in (1), using the conditional successor kernel.
Coincident marks and opposing quits have expected
contribution $O(K\mu/K)=o(1)$ by (6). All other marks
contribute $\lambda_a c$ in the limit. Now (7) and
$w\ge P^K(s_a)\ge P(s_a)$ give precisely (1).
This proves the theorem.

## Example

Take live states $s,t$. Player 1 can Wait or Switch,
and players 2 and 3 can each Stay or Quit. Without any
quit, Wait stays and Switch changes state. The only
nonzero live stage payment is $(1,0,0)$ on Wait with
both others staying at $s$. Every quit terminates.
At $t$ every terminal payment is zero. At $s$ the
terminal payments are
$$
 \begin{array}{c|ccc}
 &2\text{ alone}&3\text{ alone}&\text{both}\\ \hline
 \text{Wait}&(1,1,0)&(1,2,1)&(1,-3,-3)\\
 \text{Switch}&(3,-1,-1)&(3,-1,-1)&(3,0,0).
 \end{array}
$$
The first player's levels are $1$ at $s$ and $0$ at
$t$. Wait gives the lower bounds. Both opponents
always staying gives the upper bound at $s$ and an
immediate quit gives it at $t$. Use $H=\{s\}$ and
mark Switch. The only arrow goes from player 3's
label to player 2's. The theorem solves $s$ and
substitution leaves a one-live-state game at $t$.
Here C's sufficient condition on the payments to a
continuing opponent fails, since player 3 gets zero
upon player 2's solo quit against Wait. One direct
check prescribes Switch and both quits at $s$, Wait
and both quits at $t$. A single change cannot prevent
termination, and cannot increase the terminal payment
of its author.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This work is ordinary mathematics only.

**Next question.** When there is a cycle, can the
strictly positive term in (1) be eliminated by changing
the payments on marks depending on the history?
