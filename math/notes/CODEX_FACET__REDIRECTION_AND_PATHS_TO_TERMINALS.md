# Redirection and paths to terminals

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can a smallest failure have a region with arbitrary joint
control but only one way back to the rest of the game?
We show it cannot. Play inside the region could in principle
last forever. We also give two restrictions that involve
the discounted punishment levels and apply beyond this
graph test.

## Model and conclusions

Consider finite nonempty sets of players, states and actions.
The players make simultaneous independent behavioral choices
given public histories of states and realized action profiles.
There is no other signal. A pure profile $a$ at $s$ pays
a signed reward vector $g(s,a)$ and gives a law on the
next state $t$. Designate terminals $z\in Z$ having fixed
perpetual payments $r(z)$ and self-loops. Write $S$ for
the remaining live states. Bound absolute payments by
$M\ge1$. The graph uses **every** edge of positive
probability under some pure profile.

A solution at a start is a fixed vector $v$ such that
for each $\epsilon>0$ some profile $\sigma$ and threshold
$N$ satisfy
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and behavioral replacements
$\tau_i$ at that start. Payoffs denote expected averages
of the first $n$ rewards.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P_i^d(z)=P_i(z)=r_i(z)$,
$$
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,q_{-i}}
            [d g_i(s,a)+(1-d)P_i^d(t)],
 \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
Put $Q_i(s,q)=\max_{\alpha_i}
\mathbb E_{\alpha_i,q_{-i}}P_i(t)$ for a product $q$.
By the limiting equation $Q_i(s,q)\ge P_i(s)$.
As in [the player discount proof](CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md),
use the total preorder for each $i$
$$
 t\succ_i s\quad\Longleftrightarrow\quad
       (P_i^d(t)-P_i^d(s))/d\longrightarrow+\infty .
$$
A tie means difference $O(d)$, and $\succeq_i$ allows
ties. All scaled differences have extended limits by
semialgebraicity of the discounted levels.

For distinct live states $u,b$ say there is travel from
$u$ to $b$ at $P(b)$ if for every $\eta>0$ there is
a live set containing both and a choice of one product
at each of its states $s\ne b$ keeping play in the set
surely, with $Q(s,q_s)\le P(b)+\eta\mathbf1$, and with
a path to $b$ from every such state using these products.
The choice may depend on $\eta$. This is the reachability
test of [the return proof](CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md).

**Theorem.** In a game failing to have a solution somewhere
with the fewest live states, all three properties hold.

1. For each player separately, every live state has a path
   to a terminal nondecreasing for $\succeq_i$. More
   generally this holds for the lexicographic order
   for any nonempty ordered list of distinct players.
2. If there is travel from $u$ to $b$ at $P(b)$ and
   $b\succeq_i u$ for every $i$, then $b$ and $u$ tie
   for every $i$.
3. Before and after deletion of any one live vertex, each remaining
   live vertex still has a path to a terminal. Equivalently,
   no nonempty set of live states has just one possible
   outside successor, itself live, or no outside successor
   at all.

In particular from a state with no direct terminal edge
there are two paths to terminals having no live vertex
in common except the start. This follows by merging the
terminals and applying the directed vertex form of
Menger's theorem. The paths in this last assertion need
not respect any player's order.

Minimality can be taken with a fixed player set and the
same action menus throughout. We use
[the elimination proof](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
(**E**) and its reset argument. A smallest failure has
no solved live state, since one could otherwise make it
terminal at its solution, solve the smaller game and
reset on first arrival.

## Two implementation facts

We recall the dichotomy used in E, from
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
In each game use its own $P,Q$.

* In a bounded public experiment stop at a terminal,
  paying its reward, or declare failure at a live state,
  paying its level. Ignore current rewards. Each experiment
  has a deterministic time bound. If from some live start
  there are such experiments with prescribed failure
  probability and each player's best gain in expected
  stopped payment tending to zero, there is a solution.
  Use identification and punishment on failure, and a
  subsequential limit of prescribed means.
* For tolerance $\epsilon$ take a nonempty live set $C$
  and vector $w$. Use products staying in $C$ surely with
  $Q\le w+\epsilon\mathbf1$. Require some such product
  at each state, strong connectivity of the union of
  their edges, and a finite mixture of stationary class
  means of such products within $\epsilon$ of $w$ in
  sup norm. The means are on closed irreducible classes.
  Such data for $\epsilon\downarrow0$ with bounded
  targets give a solution at a live start. LM implements
  long blocks with monitoring and travel.

Conversely if some live start has a solution, at least
one of these two inputs exists, possibly at another
live start. LM uses its nonarrival argument if the
prescribed probability of never reaching a terminal
stays bounded away from zero along a subsequence.
Otherwise truncate at deadlines of vanishing failure
probability and apply the finite tests of LM. E's
section on the solution dichotomy details this use of
the two results.

## Paths nondecreasing in lexicographic order

Fix a nonempty ordered list of distinct players and
append any missing players, numbering the full list
$1,\ldots,m$. Compare states using the first player
**on the original list** who does not tie them,
declaring a tie if there is none.

We prove a stronger statement about edges used in
specific one-stage games. For each $j$ put
$$
 r_j(d)=\max_{s\succ_j t}
            \frac{d}{P_j^d(s)-P_j^d(t)}
$$
over all pairs of states for small enough $d$, with
empty maximum zero. Every $r_j(d)$ tends to zero.
Choose sequences of weights $d_j\downarrow0$ so that
$$
    d_1\le\cdots\le d_m,\qquad r_j(d_j)=o(d_k)\quad(k>j).
$$
One may choose in reverse order at each index $n$,
taking $d_j<1/n$ and each required ratio below $1/n$.

At each live $s$ take any Nash product $q_s^n$ of the
one-stage game giving each $j$ their own comparison
$d_jg_j+(1-d_j)P_j^{d_j}(t)$ in expectation. For
each $j$ the expected comparison is at least
$P_j^{d_j}(s)$. We claim that for some $\kappa>0$
and all sufficiently large $n$, **every** such
selection gives nondecreasing paths to terminals
from all live states, using only edges of probability
at least $\kappa d_1$ under the selected products.

Suppose otherwise. Along a subsequence take products
and a fixed starting state with no such path at
threshold $\kappa_n d_1$, where $\kappa_n\to0$ is
positive. Pass to a further subsequence with the graph
of edges meeting this threshold fixed and with
$q_s^n\to q_s$ at every live state. Let $D$ be the set
reachable from the start by nondecreasing paths in
this graph, including the start. Every state of $D$
is live. Every outside successor in this graph is
strictly below the highest states of $D$ in the
listed order, since an edge to it goes strictly down
from its source.

Set $T_0$ equal to $D$ together with all these outside
successors. Let $T_j$ be the highest states of
$T_{j-1}$ for player $j$ in that player's order.
By the end of the original list only states of $D$
remain. Thus $T=T_m$ is a nonempty set of live
states. For $s\in T$ define
$$
   \beta_j(s)=\lim_{d\downarrow0}
            (P_j^d(s)-P_j^d(o))/d
$$
using a fixed $o\in T$. These are finite, and
$P(s)=p=P(o)$ on $T$.

At every $s\in T$ we have under $q_s^n$
$$
         \Pr(t\notin T_j)=O\Big(\sum_{\ell\le j}
                                      r_\ell(d_\ell)\Big)+o(d_1).
                                                               \tag{1}
$$
Inductively the probability outside $T_{j-1}$ is
$o(d_j)$, starting with $o(d_1)$ outside $T_0$ by
finiteness and the edge threshold. Its contribution to
the expected difference
$P_j^{d_j}(t)-P_j^{d_j}(s)$ is thus $o(d_j)$. On
$T_j$ the difference is $O(d_j)$. In the remaining
layer it is at most $-d_j/r_j(d_j)$ when the layer
is nonempty. The expected difference is bounded
below by $-2Md_j/(1-d_j)$ by the payoff comparison.
This bounds the probability of the layer by
$O(r_j(d_j))$ and proves (1).

Consequently $q_s$ stays in $T$. It is Nash for
successor payments $P(t)$ by passage to the limit,
so $Q(s,q_s)=p$. In the comparison for $j$, divide
by $d_j$ after subtracting $P_j^{d_j}(s)$. Terms
from outside $T_{j-1}$ in the scaled successor
difference are negligible. Discard the nonpositive
differences in $T_{j-1}\setminus T_j$, and take
limits on $T_j$, where all scaled differences are
bounded and only successors in $T$ keep positive
mass. This gives
$$
  \mathbb E_{q_s}[g_j(s,a)-p_j+\beta_j(t)-\beta_j(s)]
                                                \ge0 .
$$
Average on a closed irreducible class of the limiting
products. Its mean reward dominates $p$ since the
differences cancel. The second implementation above
on that class contradicts failure. This proves part 1.

## Redirecting arrivals when one comparison is strict

Suppose the hypotheses of part 2 hold with
$b\succ_j u$ for some $j$. The point of a strict
comparison is that it allows an **arbitrarily large
negative current payment** on the redirected transitions.
It is a parameter of the smaller game only.

For $K>0$ set $c_j=-K$. For each other $i$ take
a fixed nonnegative finite $c_i$ large enough that
$$
        d c_i+(1-d)(P_i^d(b)-P_i^d(u))\ge0                   \tag{2}
$$
for all sufficiently small $d$. This is possible by
the preorder assumption. For each fixed $K$, (2)
holds also for $j$ for sufficiently small $d$.

Delete $u$. At every remaining live state redirect
each transition to $u$ to $b$ and replace the current
reward by
$$
          \bar g_i(s,a)=g_i(s,a)+\Pr(u\mid s,a)c_i.
$$
The other transitions and terminal payments are
unchanged. The new game need not distinguish a direct
arrival at $b$ from a redirected one. By (2) on
every pure profile the original discounted levels
restricted to retained states are a subsolution of
the reduced discounted equations. Use monotonicity
and contraction and then take limits for fixed $K$.
Thus the new levels satisfy
$$
                       \bar P\ge P.                         \tag{3}
$$

### If the smaller game supplies bounded experiments

Fix any $K$ for which the first implementation input
exists in the smaller game. At each retained decision
follow the reduced prescription. If play goes to $u$,
use travel to $b$ at $P(b)$ with slack $\eta$, then
resume the reduced history as if $b$ had occurred
directly. At a first unsupported action during travel
stop at its actual successor, paying the real terminal
reward or declaring failure at the original level.
Impose a late deterministic timeout on each trip with
the same stop payments. Reduced failure pays the
original level. Intermediate histories are ignored
by the subsequent prescription.

In the reduced tree each player's best remaining
payment at a live history is at least the reduced
level there by backward induction from the stopping
payments and the reduced limiting Bellman equation.
This holds even at histories reached only by a
replacement. Thus at $b$ these prices dominate $P(b)$.
During a trip every non-target state has level at
most $P(b)+\eta\mathbf1$ by the travel condition.
An unsupported action gives in conditional expectation
at most this same bound, using $Q$ before observing
the opponents' simultaneous actions. A supported
action keeps play in the travel set. Consequently
by induction to the timeout a trip costs at most
$\eta$ in the upper bound relative to the prices
at $b$ apart from any already budgeted future error.
This works even if a replacement uses every earlier
action and the fact of redirection. Backward induction
over a tree of depth $N$ gives total upper error at
most $N\eta$.

Under prescription, travel has a geometric tail in
blocks for each fixed choice of the products, by the
paths to $b$ in a finite chain. Choose $\eta$ for
each tree with $N\eta$ tending to zero and then the
timeouts with total prescribed timeout probability
tending to zero. The prescribed reduced law is
reproduced until a timeout. Repricing reduced failure
has vanishing cost by its probability and boundedness
for fixed $K$. The lifted experiments therefore give
a solution, a contradiction.

### If the smaller games supply live data

By minimality and the dichotomy we may now take
$K\to\infty$ and in each smaller game the second
implementation input at tolerance $\epsilon_K\to0$.
Take a subsequence with the same set $C$, and write
$w^K$ for the targets. By (3) and the $Q$ bounds,
on $C$
$$
               -M\mathbf1\le P\le\bar P
                             \le w^K+\epsilon_K\mathbf1 .
$$
The targets are bounded above independently of $K$
by the upper bounds on $\bar g$ and vanishing errors.
Take $w^K\to w$.

For the given mixture of stationary means let $\mu_K$
be its probability distribution on pairs $(s,q)$ of
state and allowed product, using invariant probabilities
inside each class. Write $\alpha_K$ for its average of
$\Pr_q(u\mid s)$ in the original game. Since
$$
    -M-2\epsilon_K \le \int\bar g_j\,d\mu_K
                         \le M-K\alpha_K ,
$$
we have $\alpha_K\to0$. Here and below rewards at
products denote expectations.

We can use at most a fixed number of atoms in
$\mu_K$, retaining the mean of each original reward,
$\alpha_K$ and the state balance vector
$$
       \int(\bar{\Pr}_q(\cdot\mid s)-\mathbf e_s)
                                           \,d\mu_K=0
$$
by Carathéodory's theorem. Each atom can be chosen
from the original support. Pass to a limit of the
weights and pairs by compactness with fixed state
labels, discarding zero limiting weights. Each
surviving product stays in $C$ also in the original
game, since its chance of reaching $u$ is zero.
State balance thus holds there for the limiting
distribution $\mu$. For each coordinate
$$
                   w'_i:=\int g_i\,d\mu\ \ge\ w_i.            \tag{4}
$$
For $i\ne j$ the correction $c_i\alpha_K$ tends to
zero. For $j$ it can only decrease the reduced mean.
This is why the correction in (2) has the indicated
sign on a strict coordinate.

Every reduced allowed product used for travel or
means has original $Q$ bounded by its reduced
$\bar Q$. Indeed (3) applies after every pure action,
and $P(u)\le P(b)\le\bar P(b)$ on the redirected
outcome. Thus every limiting atom has original
$Q\le w$. Its balanced distribution gives a finite
mixture of original stationary class means with
mean $w'$. For clarity, consider the polytope of
balanced probability weights on just the surviving
state-product pairs. At an extreme point with $k$
positive-mass states all positive pairs stay in those
states by balance. The balance equations there have
rank at most $k-1$, so with normalization at most
$k$ pairs can be positive. Otherwise a nonzero
perturbation on the support preserves the equations
in both directions. Hence there is one product per
positive state. Its invariant law is on one closed
irreducible class by extremality. Decomposing into
extreme points proves the assertion without replacing
a mixture of products by its averaged joint action.

Finally, the paths needed for travel may use products
of zero limiting weight. For each $K$ use the reduced
allowed products at $C$ in the original game. If any
of these can go to $u$, necessarily $b\in C$. Adjoin
the states reachable from $u$ up to $b$ on a route
of slack $1/K$, and include the route products there,
even at intermediate states already in $C$. Their
$Q$ bounds are at most $P(b)+\mathbf1/K$. All products
stay in the enlarged set. Every reduced edge can be
followed directly or via $u$ and its path to $b$.
Every added state can be reached and has a path back.
If no product leads to $u$, no enlargement is needed.

These products and the limiting atoms therefore
supply live data in the original game with target
$w'$ and vanishing tolerances by (4). They give a
solution. This contradiction proves part 2.

## A region with one destination

Suppose now that after deletion of $b$ some other
live state has no path to a terminal. Let $D$ be the
nonempty set of all such states. Every successor of
a profile at $D$ is in $D\cup\{b\}$. By part 1 every
state of $D$ can reach $b$ and
$$
                  b\succeq_i s\quad(i\in I,\ s\in D).
$$
In particular every product at $D$ satisfies
$Q\le P(b)$. Choose at each such state a pure profile
with an edge of decreasing distance to $b$. These
give travel to $b$ at $P(b)$, so by part 2 all the
comparisons are ties.

Write $p=P(b)$, so $P(s)=p$ throughout $D$, and set
$$
       \beta_i(s)=\lim_{d\downarrow0}
                     (P_i^d(s)-P_i^d(b))/d\quad(s\in D\cup\{b\}).
$$
All these numbers are finite. At each $s\in D$ take
a Nash product in the game paying
$d g+(1-d)P^d(t)$ in expectation and pass to joint
limits $q_s$ along a sequence. Subtract $P^d(s)$
from the Nash comparison to the discounted levels,
divide by $d$ and use the ties to obtain
$$
         \mathbb E_{q_s}
            [g_i(s,a)-p_i+\beta_i(t)-\beta_i(s)]\ge0 .       \tag{5}
$$
If the limiting products have a closed irreducible
class in $D$, averaging (5) on it gives a mean at
least $p$, and $Q=p$ there. This yields a solution.

Otherwise use these fixed products to $b$. There is
a geometric tail in blocks under prescription since
every state of $D$ has a path to $b$ under these
products. A supported unilateral action may change
all the probabilities **inside** $D$ and the time
to reach $b$. We verify precisely why E still applies.

Use E's game of trips on $S\setminus D$. A retained
stage with profile $a$ and any subsequent prescribed
play in $D$ until the next retained or terminal state
$Y$ take $L$ stages with total current reward $G$.
Use the law of $Y$ and the reward
$$
   \bar g(s,a)=\mathbb E_{s,a}[G+(C_*-L)P(Y)]/C_*,
   \quad C_*\ge\max_{s,a,y}\mathbb E_{s,a}[L\mid Y=y]
$$
over positive conditioning events. The conditional
bound is finite by the tail and finiteness of the
sets. We check the three uses of the removed rules.

* Equation (5) implies for the **fixed** products
  $$
      \mathbb E_{q_s}[d g_i+(1-d)P_i^d(t)]
                              \ge P_i^d(s)-o(d)
  $$
  by the same expansion. This is E (3) with terminal
  probability zero. E's discounted comparison therefore
  gives $\bar P\ge P$ on retained states. It uses only
  this inequality on removed stages, telescoping until
  $Y$ and comparing with the reduced discount $C_*d$
  to first order using the bounded second moments.
* In a reduced bounded experiment, given a retained
  history and its next realized joint action, give
  $b$ its vector of best remaining payments after this
  stage. That vector dominates $\bar P(b)\ge p$.
  The expected price on every removed state is this
  same vector, because the only exit is $b$. Thus
  all supported moves preserve the one-step price.
  On an unsupported move or a late timeout declare
  failure at the actual successor level $p$, also
  if that successor is $b$. This gives E's backward
  induction against all replacements, regardless
  of their own hitting-time laws. Only prescribed
  timeouts must be rare.
* For live data, the retained $Q$ is bounded by the
  reduced $\bar Q$ since an arrival in $D$ is replaced
  by $b$ at level at least $p$. If a trip from the
  reduced live set visits $D$ with positive probability,
  $b$ belongs to that live set. Thus $Q=p$ at the
  added states satisfies the target bound. E's path
  lifting, stationary visit counts and length reweighting
  apply to the prescribed trips. In particular E (7)
  uses the bound on $\mathbb E[L\mid s,a,Y]$ to obtain
  an original mixture mean at least the reduced target
  minus $2C_*$ times the tolerance in each coordinate.

The smaller game has solutions by minimality, and the
two lifts give an original solution at some live start.
This proves part 3. The equivalent formulation follows
by taking the set unable to reach any terminal before
or after the deletion, or conversely deleting the sole
outside successor of a region.

## Checks of the scales

Take two players. Let live state $b$ go to a zero
terminal with zero current rewards. At $u$ use two
rows and two columns. On the diagonal go to $b$
with current reward zero. At the upper right go
to a terminal paying player 1 minus one, also paying
minus one currently. At the lower left return to $u$
paying minus one currently. Player 2 gets zero
throughout. There is travel to $b$ at zero by the
upper left. Writing $P_1^d(u)=-w$, player 1's
discounted matrix is
$$
     \begin{pmatrix}0&-1\\-y&0\end{pmatrix},
                  \qquad y=d+(1-d)w .
$$
Its minmax is $-y/(1+y)$ by equalizing the two
rows. Thus $w=\sqrt d/(1+\sqrt d)$ by substitution
and discounted uniqueness. Both limiting vectors
are zero, but $b\succ_1 u$. In particular (2) permits
every fixed negative correction in this coordinate.
The example tests the comparison, and the diagonal
itself solves this game.

For the all-tied case use matching pennies as the
current game at $u$ with opposite rewards one and
minus one. Go to $b$ only on the upper left and
return to $u$ otherwise. Both discounted levels
are zero. The unique Nash product for the positive
discount comparison uses independent fair actions.
Each player can change the chance of going to $b$
within support. Under prescription the chance of
hitting $b$ on each step is $1/4$, whereas a player
can prevent the hit forever. The bounded experiment
argument still applies since failure at the deadline
pays zero. With no strict coordinate, (2) would fail
for any negative correction. This is the reason for
the separate use of (5).

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The argument uses actual action menus throughout.

**Next question.** With two possible destinations,
when can a lottery over them take the place of $b$?
The law of the lottery would have to handle changes
within support at the prices of the remaining experiment.
Its mean at the original levels alone does not give
this comparison.
