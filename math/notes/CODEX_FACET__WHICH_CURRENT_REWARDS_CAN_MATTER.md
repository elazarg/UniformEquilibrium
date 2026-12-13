# Which current rewards can matter?

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Lower a single payment in a finite stochastic game. If the
limiting punishment level falls, which states lose the most?
We show that they all have the same original level for the
affected player. They admit paths to the changed state
keeping this level, using only products close to minimizing
opponents. We obtain a test for when all live payments can
be discarded in the equilibrium problem.

We then choose a smallest failure with as many distinct
levels as possible. In such a game a scalar level set
either has no trap as defined below, or is itself a trap
with a unique sink for the indicated paths. At that level
all current rewards for this player outside that sink can
be lowered arbitrarily without moving **any** limiting level. There
are further restrictions inside the sink. These claims
concern a separate graph for each player. They do not
give joint control of the other players' incentives.

## Setting

There are finite nonempty player, state and action sets.
The players choose simultaneously, using independent
behavioral randomization given the public history of
realized actions and states. There is no other signal.
A profile $a$ at $s$ gives a signed current reward vector
$g(s,a)$ and a successor law $K_s(a)$ on states $t$.
Designated terminals $z\in Z$ are self-loops paying
$r(z)$ forever. The remaining states $S$ are live.
Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
with $P^d(z)=P(z)=r(z)$,
$$
 \begin{aligned}
 P_i^d(s)&=\min_{x_{-i}}\max_{\alpha_i}
   \mathbb E_{\alpha_i,x_{-i}}
       [d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0} P_i^d(s).
 \end{aligned}
$$
The minimum uses products and the maximum can use pure
actions. The limit exists by semialgebraicity. The limiting
equation at $s$ replaces the expression in brackets by
$P_i(t)$. Lowering rewards lowers levels weakly, and a
sup norm change of at most $b$ changes each level by at
most $b$, by discounted monotonicity and contraction.

A solution at a start is a fixed vector $v$ such that
for every $\epsilon>0$ some behavioral profile $\sigma$
and threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. These are expected averages of
the first $n$ payments.

## A graph for one player

Fix $i$, abbreviate $P_i$ by $P$, and let
$L=\{s\in S:P(s)=l\}$ be a nonempty live level set.
A nonempty subset $D\subseteq L$ is a **trap** if at
each $s\in D$ some product $x$ of opponents has the
following property. Every pure reply of $i$ either
keeps play in $D$ surely or satisfies
$$
                       \mathbb E_{\alpha,x}P(t)<l.
$$
We say $x$ holds $D$ at $s$. Since the limiting
maximum is always at least $l$, the maximizing replies
against $x$ are precisely the ones staying in $D$.
In particular $x$ attains the limiting minimum.
A terminal paying $l$ does not belong to $D$.

Make a graph on $D$ as follows. Draw an edge $s\to t$
if some such $x$, pure maximizing reply $\alpha$ and
pure opponent profile $y$ satisfy both conditions below.

* $K_s(\alpha,y)(t)>0$.
* Against $\alpha$, every combination of opponent
  actions in $\prod_{j\ne i}(\operatorname{supp}x_j
  \cup\{y_j\})$ keeps play in $D$ surely.

The same definition on $L$ is meaningful even if $L$
is not a trap. A vertex where no product holds $L$
then has no outgoing edges. If $D\subseteq L$, each
edge defined on $D$ is also an edge on $L$.

Each edge on $D$ is available at arbitrarily small
slack. Use $\alpha$ and have each opponent mix a
small positive amount of the respective action in
$y$ into the marginal of $x$. The product stays
in $D$ and has $\max_{\beta}\mathbb E_{\beta,x'}P(t)
\le l+\eta$ for arbitrarily small $\eta>0$ by
continuity in the perturbed product $x'$. Given paths
to a target set from every state, choose one such
product at each nontarget giving an edge of decreasing
distance. These products give a geometric tail in
blocks for prescribed arrival. Only the bound for
player $i$ is asserted.

## The largest decrease

Lower player $i$'s current rewards by nonnegative
amounts $b(s,a)$ at states in a nonempty $B\subseteq L$,
zero elsewhere. Keep all other game data unchanged.
Use a tilde for changed levels and set
$$
 \Delta^d=P^d-\widetilde P^d,\qquad
 \Delta=P-\widetilde P,\qquad
 \delta=\max_s\Delta(s).
$$

**Theorem 1.** Suppose $\delta>0$. Then
$D=\{s:\Delta(s)=\delta\}$ lies in $L$, is a trap,
and every state in $D$ has a path in its graph to
$B\cap D$. At some $s\in B\cap D$ a product $x$
holding $D$ and a pure maximizing reply $\alpha$
satisfy
$$
                     \mathbb E_{\alpha,x} b(s,a)\ge\delta.    \tag{1}
$$
In particular for a change of size $b_0>0$ at a
single pure entry $(s,a)$, one can take
$\alpha=a_i$ and $x(a_{-i})\ge\delta/b_0$.

### Comparison using two choices from different games

At each live state take a minimizing opponent product
$x_s^d$ for the changed discounted equation, and a pure
best reply $\alpha_s^d$ to it in the **original**
discounted equation with original continuation values.
Take the Markov chain of these products. Use $\mathbb E_s$
for one step at $s$. We have simultaneously
$$
 \begin{aligned}
 P^d(s)&\le\mathbb E_s[d g_i+(1-d)P^d(t)],\\
 \widetilde P^d(s)&\ge\mathbb E_s[d(g_i-b)+(1-d)\widetilde P^d(t)],\\
 \Delta^d(s)&\le d\mathbb E_s b+(1-d)\mathbb E_s\Delta^d(t).
 \end{aligned}                                               \tag{2}
$$
The first inequality follows by evaluating the minimum
at the selected opponents and the second by evaluating
their maximum at the selected reply. A maximizer $s_d$
of $\Delta^d$ for small $d$ must therefore lie in $B$,
with $\mathbb E_{s_d} b\ge\max\Delta^d$. Along a sequence
$d\downarrow0$ take the same $s_d=s_*$ and the same
pure replies, and take limits $x_s^d\to x_s$. Then
$s_*\in B\cap D$, and the limiting reply at each state
maximizes the expectation of $P(t)$ against $x_s$.

### Almost certain arrival before discounting matters

Start at $s\in D$ outside $B$. Let $T$ count transitions
until first hitting $B$ or leaving $D$, whichever occurs
first. Use zero discounted final value at infinity.
From (2),
$$
        \Delta^d(s)\le
          \mathbb E[(1-d)^T\Delta^d(X_T)\mathbf1_{T<\infty}],
                                                               \tag{3}
$$
where $X_n$ denotes the chain after $n$ transitions.
Indeed stop first at a bounded time as well and pass
to the limit at fixed $d$. The maximum of $\Delta^d$
tends to $\delta>0$, with a fixed strict gap off $D$
when the complement is nonempty. The left side tends
to $\delta$. Hence
$$
        \mathbb E[(1-d)^T\mathbf1_{\{T<\infty,\ X_T\in B\cap D\}}]
                         \longrightarrow1.                  \tag{4}
$$
In particular the expected discounted weight of all
current payments before $T$ tends to zero, since this
weight is $1-(1-d)^T$ with $(1-d)^\infty=0$.

Apply the first two lines of (2) up to $T$. The current
contributions vanish by boundedness, and on $B\cap D$
the limiting levels are $l$ and $l-\delta$ respectively.
It follows that $P(s)\le l$ and $\widetilde P(s)\ge
l-\delta$. Since the difference is $\delta$, both
bounds are equalities. This proves $D\subseteq L$.

At any $s\in D$ the product $x_s$ minimizes the changed
limiting equation. For every pure reply $\beta$,
$$
    \mathbb E_{\beta,x_s}P(t)
       \le \widetilde P(s)+\mathbb E_{\beta,x_s}\Delta(t)
       \le l .
$$
Equality requires all successors in $D$. Thus $x_s$
holds $D$ and the limit at $s_*$ proves (1).

### Keeping the rare edges

Let $U$ be the set of all states in $D$ with no path
to $B\cap D$ in the stated graph. Suppose $U\ne\varnothing$. Start
in $U$ and run the same chain to its first departure
from $U$. By (4) this departure is into $D\setminus U$
with probability tending to one, and into the complement
of $D$ with probability tending to zero. For some fixed
state $s\in U$ on a subsequence, the one-step probabilities
satisfy
$$
   h_d=\Pr_s(t\notin D)=o(p_d),\qquad
   p_d=\Pr_s(t\in D\setminus U)>0.
$$
Indeed sum these hazards with weights the expected visits
before departure. The sums are the respective departure
probabilities, even for unbounded visit counts by
nonnegativity. Take a state with positive contribution
to the second sum and ratio no larger than the ratio
of sums.

Keep the fixed pure reply $\alpha_s$ and choose a fixed
pure opponent profile $y$ contributing at least a
constant positive fraction of $p_d$ on a subsequence.
It gives some edge to $D\setminus U$. Every combination
of its entries with entries of $\operatorname{supp}x_s$
has probability at least a fixed positive multiple of
$p_d$ for small $d$, by independence and convergence.
Each therefore stays in $D$ surely, since $h_d=o(p_d)$.
This gives an edge out of $U$ in the stated graph,
a contradiction. This use of ratios is related to
[stopping on action profiles](CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md).
It establishes Theorem 1 even when the edge to the
changed state disappears in the limit.

## When a whole level is insensitive

**Corollary.** These conditions are equivalent.

1. No nonempty subset of $L$ is a trap.
2. Every lowering of current payments to $i$ at $L$
   leaves all limiting levels unchanged.
3. Replacing all these payments by a common constant
   strictly below $l$ and below all the original
   payments leaves all limiting levels unchanged.

Theorem 1 gives the first implication and the second
is immediate. For the third suppose $D\subseteq L$
is a trap, with holding products $x_s$ there. If levels
were unchanged, for sufficiently small $d$ the maximizing
replies against $x_s$ in the changed discounted equations
would all stay in $D$. This follows from the strict gap
on other replies, convergence and finiteness. At a state
maximizing $\widetilde P^d$ in $D$, evaluation at $x_s$
gives
$$
 \max_D\widetilde P^d\le d c+(1-d)\max_D\widetilde P^d,
$$
where $c<l$ is the replacement. This contradicts
convergence to $l$. In fact lowering just the payments
on $D$ to $c$ gives the same contradiction.

## Consequence for uniform equilibrium

We use the ordinary results of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
as in [E](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
and [V](CODEX_FACET__REVERSING_A_REDIRECTION.md).
Here are the transfer details needed below.

In any one game a solution at a live start gives at
least one of the following two possibilities.

* Bounded public experiments from that start reach
  terminals at their rewards or declare failure paying
  $P$ at the live state. Current payments are ignored.
  Each experiment has a deterministic duration bound.
  The prescribed failure probability and best unilateral
  gains in expected stopped payment tend to zero.
* There are live data at vanishing tolerances $\epsilon$,
  possibly elsewhere. These consist of a nonempty
  live set, bounded target $w$, and products staying
  in the set at one-step bounds
  $Q_j(s,q)=\max_{\beta_j}\mathbb E_{\beta_j,q_{-j}}P_j(t)
  \le w_j+\epsilon$ for all $j$, with some product
  at each state and strongly connected union of edges.
  A finite mixture of stationary class means using
  such products is within $\epsilon$ of $w$ in sup norm.
  Each class uses a stationary choice on a closed
  irreducible class with its invariant probabilities.

In fact positive prescribed nonarrival probability
bounded away from zero on a subsequence gives the
second conclusion by LM. Otherwise truncate at late
deadlines at that same start for the first, using
LM's finite tests. Conversely the experiments give
a solution at their start by L's identification and
punishment. The live data give a solution at some
live state by LM's monitored blocks and travel. In
both cases one takes a convergent subsequence of
bounded targets before choosing the accuracy.

Consequently if only live payments are lowered and
all limiting levels are unchanged, a solution somewhere
live in the changed game gives a solution somewhere
live in the original. The experiments are identical.
For live data use the same products and invariant
probabilities, taking their actual original mixture
mean as target. This mean is at least $w-\epsilon\mathbf1$,
so the one-step bounds still hold with twice the
tolerance. The target change is allowed. We require
neither a public lottery of classes nor transfer of the
same behavioral profile with its original payoffs.

**Theorem 2.** Suppose for every player and every
scalar live level there is no nonempty trap. Then
there are solutions from every start.

Choose $-R$ below all current and terminal payments.
Lower every live payment to $-R$. By the corollary
applied one player and level at a time all limiting
levels stay fixed. Indeed the traps depend only on
the unchanged levels and transitions. The changed
game, after adding $R$ everywhere, has zero live and
positive terminal payments. The
[nonnegative recursive theorem](CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md)
gives solutions at all starts. A common translation
changes targets by the same amount and preserves all
gains.

In the changed game before translation the live data
are impossible, since every stationary live mean is
$-R\mathbf1$ whereas each one-step bound dominates
the corresponding level, strictly greater than $-R$.
Thus bounded experiments are available at each live
start and give solutions there in the original game.
The finitely many solutions combine by conditioning
on the observed initial state.

## The structure of an extremal failure

Suppose some game has no solution at a live start.
Minimize the number of live states, keeping fixed
menus if required. By E's reset argument no live state
in a minimum has a solution. Otherwise one could
make that state terminal at its solution and reset
on first arrival. One may impose further minimization
of the number of positive live transitions if desired.

Now **fix the entire transition table, all menus and
all terminal payments** of one such game. Among failures
with these data choose live payments maximizing
$$
                       \sum_i |\{P_i(s):s\in S\}|.            \tag{5}
$$
This is a maximum of finitely many possible integers.
Call this an extremal failure. The claims below apply
to this choice. The maximality condition has content
even with very few players.

**Theorem 3.** In an extremal failure, for every player
and every scalar live level $L$ containing a trap,
the following hold.

1. The whole of $L$ is a trap. In its graph every state
   has a path to every nonempty trap, meaning to some
   member of each given trap.
2. There is a unique sink strongly connected component
   $T$ of this graph. Every trap meets $T$.
3. For player $i$ one can lower all live payments
   arbitrarily except possibly at entries $(s,a)$
   satisfying all the following conditions.
   The level of $s$ contains a trap, $s\in T$ for
   that level, and some opponent product $x$ holding
   the whole level at $s$ has $x(a_{-i})>0$ and $a_i$
   maximizing the expected successor level against $x$.
   In particular every successor of that entry is in
   $T$. The lowerings may be made simultaneously across
   players and levels. All limiting levels stay fixed
   and there is still no solution at any live start.

### The first decrease cannot split a level

Fix $i$ and lower any collection of that player's
payments at $B\subseteq L$ along a line segment with
parameter $0\le a\le1$. Suppose some limiting level
changes. Let $a_0$ be the last parameter before change,
so the maximum drop is zero at $a_0$ by continuity
and strictly positive just beyond it by monotonicity.
At $a_0$ there is still no solution at any live state
by the transfer above.

This failure persists under all sufficiently small
further reward changes. Indeed if games with these
fixed transitions and payments converging to the ones
at $a_0$ had solutions at live starts, pass to one start
and a convergent subsequence of targets. At every
horizon under every profile the payoff changes by
at most the sup norm change in rewards. A deviation
gain changes by at most twice this amount. Thus the
limiting game would have a solution at that start.

Choose $a>a_0$ so close that failure persists and
no two distinct original levels for $i$ can merge.
Only this player's levels are affected. By maximality
of (5) no original level can split. Theorem 1 applied
from $0$ to $a$ now gives $D=L$ since its nonempty
maximum drop set is contained in $L$ and the whole
of $L$ has the same drop. In particular $L$ is a trap
and every state of $L$ has a path in its graph to $B$.

Apply this reasoning to lowering all payments on
any trap $B\subseteq L$ to a sufficiently low constant.
The proof of the corollary guarantees a change.
This proves part 1.

### The sink and the only possible exceptions

Every sink component $T$ of the graph on $L$ is a trap.
Indeed at each vertex of $T$ use any product holding
$L$. Every maximizing pure reply keeps play in $L$,
and all its successor edges are in the graph by using
opponent actions from the support. They stay in $T$.
By part 1 each sink has a path to each trap. This
proves uniqueness and part 2.

Apply the first decrease argument to a single entry
$(s,a)$ that can change a level on lowering. Every
state of $L$ has a path to $s$, hence $s\in T$.
By (1) some product holding $L$ uses the specified
opponent profile with positive probability and makes
$a_i$ maximizing. The successor claim follows from
the graph as before. This proves the necessary conditions
for an exception. Finally after lowering any one of
the remaining entries the levels are unchanged, the
game still fails, and (5) is still maximal for these
fixed data. All the graphs and tests are unchanged.
Iterate over finitely many entries to prove part 3.
By Theorem 2 some level of some player must have a trap.

## Checks and limitations

* In a single-action alternating chain with live states
  $s,t$ and rewards $2,0$ for a player, both levels are
  one. Lower the first reward by one. Both levels drop
  by $1/2$. The two states form a single trap and sink,
  and from $t$ the changed state is reached in one step.
  If instead each state is a separate self-loop paying
  one, the same first reduction drops only the first
  level. The tied level has two disjoint traps. This
  checks why Theorem 3 needs a selection argument
  beyond the comparison in Theorem 1.
* For a rare edge take two live states $s,t$, two
  players and two actions each. At $t$ every action
  stays there paying player 1 one. At $s$ pay zero
  currently, with successor table
  $$
       \begin{array}{c|cc}
          & L & R\\ \hline
        \mathrm{Wait} & s & t\\
        \mathrm{Try}  & t & z
       \end{array}
  $$
  where player 1 chooses the row and $z$ pays this
  player $c=1/4$ forever. Player 2 gets zero throughout.
  Adapting [the missing corner example](CODEX_FACET__A_MISSING_CORNER_AFTER_TRAVEL.md),
  let the payment at $t$ be $v$, first one and then
  $1/2$. The row level $X=P_1^d(s)$ lies in $[0,v)$
  by waiting and the upper bound on rewards. The
  minimizing column uses $R$ with probability
  $(v-X)/(2v-X-c)$ by equalization, and
  $$
              d X=(1-d)(v-X)^2/(2v-X-c).
  $$
  Thus $X\to v$ and both states lose $1/2$ at the
  limit. Against the changed minimizing opponents
  the original best reply for small $d$ is Wait.
  Indeed the equalizing probability divided by
  $\sqrt d$ tends to $\sqrt{v/(v-c)}$, larger
  at $v=1/2$. Above the original equalizer the
  waiting row pays more. Hence the chain in (2)
  waits and reaches $t$ with probability of order
  $\sqrt d$ per trial. The limiting chain stays at
  $s$ forever. The graph retains the edge via the
  pure column $R$ and the holding product $L$.

* To check the distinction between individual and joint
  incentives, at $s$ let the column choose between
  moving to $t$ and terminating at $(0,2)$, with no
  effect of the row. At $t$ every action stays and
  pays $(1,0)$. Give player 1 one on the live stages
  at $s$ as well. For this table player 1's level
  at $s$ is zero, so there is no scalar trap there
  at level one. If the terminal instead pays $(2,2)$,
  the levels of player 1 at $s,t$ are both one,
  and the column moving to $t$ holds this set.
  The edge to $t$ is available at level one for
  player 1. Player 2's unilateral bound at $s$ is
  two, even though that player's level at $t$ is
  zero. Thus the edge does not give travel at the
  vector of levels of $t$.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The reward changes preserve the actual menus.

**Next question.** Can the scalar paths of Theorem 3
be combined when two players need different holding
products at the same state? The cross comparison (2)
uses the minimizing opponents of one player throughout.
