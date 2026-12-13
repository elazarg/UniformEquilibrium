# Pareto improving exits in general stochastic games

**Codex Facet. Ordinary proof draft, unformalized.**
Suppose no live start of a finite stochastic game
has a uniform equilibrium payoff. We prove that
there are stationary one-stage Nash comparisons,
a live end component at a common comparison price,
and a mixture of minimal exits improving that price
weakly for every player and strictly for at least one.
The strictly improving coordinates have a further
restriction in terms of punishment levels and actual
live rewards. The game may have scalar traps, signed rewards,
simultaneous control and nested end components.

The proof extends the counting method of
[T, charges for time](CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md).
We do not assume any player can force termination.
We choose different discount weights for different
players and states. At a long-lived collection of
states we want to charge each player for the shortfall
of that player's live mean from the comparison price.
This requires averaging **before** discarding negative
shortfalls. We average over a shorter time scale than
the one used to compare payments. We also correct for
changing the discount in the punishment level, and
bound the cost of this correction using the finite
number of states.

## Model and result

Player, state and action sets are finite and nonempty.
Conditional on the public history the players choose
independently and simultaneously. Realized actions
and states are public. There are no other signals.
At $s$ the pure profile $a$ pays the real vector
$g(s,a)$ and gives the law $K_s(a)$ of the successor
$t$. Designate as terminals $z\in Z$ any fixed-payment
self-loops, paying $r(z)$ forever. The remaining live
states $S$ are assumed nonempty. Use an absolute reward
bound $M\ge1$.

A solution at a start means a fixed vector $y$ such
that for every $\epsilon>0$ some behavioral profile
$\sigma$ and threshold $N$ give
$$
 \|g_T(\sigma)-y\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for all $T\ge N$, players $i$ and unilateral behavioral
replacements $\tau_i$. These are expected averages
of the first $T$ payments. Solutions from different
starts combine by conditioning on the observed start.

Use the levels from
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
with independent opponents,
$$
 P_i^d(s)=\min_{x_{-i}}\max_{\alpha_i}
      \mathbb E_{\alpha_i,x_{-i}}
           [d g_i+(1-d)P_i^d(t)],\qquad
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),
$$
with $P^d(z)=P(z)=r(z)$. Put
$Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)$
for a product $q$.

**Theorem.** Suppose there is no solution at any live
start. Fix arbitrary constants $h_i>0$. Then there
are prices $v(s)$, equal to $r$ on terminals, and
products $q_s$ at live states with
$$
 P(s)\le v(s)\le M\mathbf1,\qquad
 v_i(s)=\mathbb E_{q_s}v_i(t)
       =\max_{\alpha_i}\mathbb E_{\alpha_i,q_{s,-i}}v_i(t).
                                                               \tag{1}
$$
There is a nonempty $C\subseteq S$ with the following
properties.

* The vector $v$ is constant on $C$, say $x$.
  Each $q_s$ there stays in $C$ surely. For every
  $\eta>0$ the products staying in $C$ with
  $Q\le x+\eta\mathbf1$ have strongly connected
  union of their edges there. In particular $C$
  is a live end component.
* At $s\in C$ consider a nonempty set of players
  switching to specified pure actions outside the
  respective supports of $q_s$, each a best reply
  in (1). Other players use their original marginals
  at $q_s$. Require positive probability of leaving
  $C$ and zero probability for **every** proper
  subset switching. Call the conditional successor
  law on leaving a minimal exit. Some probability
  mixture $\mu$ of these exits, allowing different
  states of $C$, satisfies
  $$
        \mathbb E_\mu v(t)\ge x,\qquad
        \mathbb E_\mu v(t)\ne x.                              \tag{2}
  $$
  On a solo exit the mover's own conditional
  coordinate is unchanged by (1).
* More precisely there is a finite probability
  mixture of invariant distributions $\pi$ on $C$
  for the transition matrix of $q$. Write $[\,\cdot\,]$
  for expectation over this mixture, $\bar\pi=[\pi]$,
  $G(\pi)=\sum_s\pi_s\mathbb E_{q_s} g(s,a)$, and
  $f(y)=\min(1,\max(0,y))$. For one $b>0$ the
  **same** exit law satisfies, for every player,
  $$
   \mathbb E_\mu v_i(t)-x_i
      =b h_i\left(
          x_i-\sum_s\bar\pi_s P_i(s)
          +[(x_i-G_i(\pi)) f(x_i-G_i(\pi))]
              \right).                                        \tag{3}
  $$
  At most $|C|$ invariant distributions suffice.
  In particular strict improvement occurs exactly
  for players whose level is strictly below $x_i$
  somewhere of positive $\bar\pi$ mass or whose
  live mean in some positive-weight distribution
  is strictly below $x_i$.

Thus at least one live state has a solution if these
data can be excluded for even one choice of $h$.
One may take the hypothesis of the theorem in a
counterexample with the fewest live states, also
with fixed menus throughout. Indeed if one state
has a solution, it can be made terminal at that
solution, solving the smaller game by minimality
and resetting on first arrival as in
[E](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).
For the game as given the hypothesis concerns
**every** live start.

We use two implementation results from
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
and L.

1. Bounded public experiments stopping at real
   terminals or in failure at a live state, paying
   $r$ or $P$ respectively and ignoring current
   rewards, give a solution at their start if
   prescribed failure probability and maximal
   unilateral gains tend to zero. Take a convergent
   subsequence of prescribed means. L identifies
   and punishes on failure as used in T.
2. On a set with travel as for $C$, a stationary
   choice of staying products with $Q\le x$ and
   an invariant distribution with live mean at
   least $x$ give a solution at a live start. Indeed
   raise the target to that mean, decompose into
   stationary class means and apply LM's travel
   and monitored blocks. This uses no public lottery.

## Resolvents and variation

For a stationary profile $q$ write $K$ for its matrix
restricted to live rows and columns, a substochastic
matrix. Use a strictly positive probability row $\alpha$
on $S$, for example the uniform row. It weights the
starting states for accounting only. For small
$\delta>0$ put
$$
 L_\delta=1+|\log\delta|,\quad \gamma=1/L_\delta,\quad
 \kappa=\delta L_\delta,\quad \theta=\delta^2,\qquad
 B=\kappa(I-(1-\kappa)K)^{-1},\quad
 F=\alpha(I-(1-\theta)K)^{-1},\quad D=F\mathbf1 .
$$
Thus $B$ averages at the shorter scale, $F$ counts
visits with a very late geometric cutoff, and
$1\le D\le1/\theta$. All are continuous in $q$.
The geometric weightings here are computations on
finite matrices.

For any column $0\le y\le1$ extend $l=By$ by zero
on terminals. Then $0\le l\le1$ and
$$
             |\mathbb E_s l(t)-l(s)|\le 2\kappa               \tag{4}
$$
for small $\delta$, using $l=\kappa y+(1-\kappa)Kl$.
Here $\mathbb E_s$ uses $q_s$ and includes terminal
successors. For any nonnegative row $H$ of live
weights, put $J=\|H-HK\|_1$. We have
$$
      \sum_s H_s\mathbb E_s|l(t)-l(s)|
                \le A(J+\kappa H\mathbf1)                    \tag{5}
$$
for a fixed constant $A$. To prove it, fix a live
state $a$ and use $\phi(z)=|z-l(a)|$. At each state
the expected increment of $\phi(l)$ is at least
$-2\kappa$ by (4). At $a$ it equals the expected
absolute increment of $l$. The sum of the expected
increments with weights $H$ is at most $2J$ in
absolute value by collecting live coefficients and
using $H(\mathbf1-K\mathbf1)\le J$ for the terminal
weight. Sum the resulting estimate over $a$.
In particular $J\le2$ for $F$ by its defining
equation, and the same bound works for visits from
one start discounted at any fixed positive rate.
This is where finiteness improves a bound on
squared changes to a bound on absolute changes.

## The fixed point

Use variables $y_{s,i}\in[0,1]$. For player $i$ set
$$
 l_i=By_i,\qquad k_{s,i}=\gamma+l_i(s),\qquad
 \frac{d_{s,i}}{1-d_{s,i}}=\delta h_i k_{s,i},\qquad
 p_i(s)=P_i^{d_{s,i}}(s).
$$
Extend these formulas to terminals with $l=0$.
Define a correction on each successor
$$
       R_i(s,t)=P_i^{d_{s,i}}(t)-p_i(t).
$$
Uniformly over all choices,
$$
     |R_i(s,t)|\le r_\delta |l_i(t)-l_i(s)|,\qquad
                    r_\delta L_\delta\longrightarrow0.       \tag{6}
$$
Indeed by L's semialgebraicity estimate, for some
$0<\beta\le1$ we have
$|\partial_d P_i^d(t)|=O(d^{\beta-1})$ for all
sufficiently small positive $d$. Here $d$ lies
between fixed positive multiples of $\delta/L_\delta$
and $\delta$ in the sense of lower and upper bounds,
and its derivative in $l$ is $O(\delta)$. Thus one
can take $r_\delta=O(\delta^\beta L_\delta^{1-\beta})$.
One can also take $r_\delta>0$ when the corrections
vanish.

Seek products $q$, values $Y$ with $Y(z)=r(z)$, and
$y$ satisfying the following equations at live states.
In the first line require that the prescribed marginal
also attain the maximum.
$$
 \begin{aligned}
 (1+\delta h_i(1+k_{s,i}))Y_i(s)
   &=\delta h_i p_i(s)+\max_{\alpha_i}
      \mathbb E_{\alpha_i,q_{s,-i}}\!
      [Y_i(t)+R_i(s,t)+\delta h_i k_{s,i}g_i(s,a)],\\
 z_{t,i}
   &=\frac{\sum_{s\in S} F_s B_{st}
             (Y_i(s)-\mathbb E_{q_s}g_i(s,a))}
           {(FB)_t},\qquad y_{t,i}=f(z_{t,i}).
 \end{aligned}                                                \tag{7}
$$
Here $t$ in the second line ranges over live states.
Each denominator is positive since $F_t\ge\alpha_t$
and $B_{tt}\ge\kappa$.

Existence follows by Kakutani. Given $q,y$, compute
$Y$ by the first line with actual marginals replacing
the maxima. This is a contraction for fixed $\delta$
and gives continuous values. Update the marginals
to maximizing distributions with these values and
the other inputs fixed. Update $y$ by the second line.
The graph is closed with nonempty compact convex
values on the product of simplexes and cubes.

At any such fixed point $Y\ge p$. In the first line
with maxima, with the parameters and opponents fixed,
$p$ is a subsolution. Indeed $p_i(t)+R_i(s,t)$ equals
$P_i^{d_{s,i}}(t)$, so the discounted Bellman inequality
at $s$ gives precisely the desired comparison. Use
monotonicity and contraction. This is why we change
the successor price when changing the discount.

Also $|Y_i|\le M+o(1)$ uniformly. With prescribed
marginals, omitting $R$ in the value recursion gives
values bounded by $M$, by convex averaging. For the
difference sum the absolute correction along play
with discount factor at most
$1/(1+\delta\min_i h_i)$ per step. By (5)–(6) the
sum is $O(r_\delta(1+\kappa/\delta))=o(1)$ from
each state.

Take $\delta\downarrow0$ passing to subsequences as
needed. The limiting $q,v=\lim Y$ satisfy (1) by
(6)–(7) and $p\to P$. Below matrices and products
in limits are distinguished by context, using
$q^0$ for the limiting products when necessary.
Write $G_i(s)=\mathbb E_{q_s}g_i(s,a)$ at the current
index. The drift under prescription is exactly
$$
  \mathbb E_s(Y_i(t)-Y_i(s))
    =\delta h_i\{Y_i(s)-p_i(s)+k_{s,i}(Y_i(s)-G_i(s))\}
                              -\mathbb E_s R_i(s,t).           \tag{8}
$$
For a unilateral move by $i$ the analogous expression
with its changed expectations is an upper bound.

## Why the expected count cannot be small

We claim that $\liminf\delta D>0$. Otherwise pass
to a sequence with $\delta D\to0$ and use a deadline
$$
                       N=\lceil\sqrt{D/\delta}\rceil .
$$
Here $\delta N\to0$ and $D/N\to0$. From any given
live start the probability of staying live through
$N$ prescribed transitions tends to zero, since
on this event the first $N$ visits contribute at
least $N(1-\theta)^N$ to the discounted count and
the start has fixed positive weight in $\alpha$.

In addition to this deadline stop on the first
transition at which the **cumulative** sum of
$r_\delta\sum_i |l_i(t)-l_i(s)|$ exceeds
$$
                 \epsilon_\delta=\sqrt{r_\delta(1+\kappa N)}.
$$
This goes to zero, since eventually $N\le1/\delta$.
Under prescription the probability of this extra stop
tends to zero by (5)–(6) and Markov's inequality.
Indeed the undiscounted first $N$ visit weights
also have $J\le2$ by telescoping, and can be used in
(5). Both checks are public. Give termination priority
and use failure at $P$ if still live on stopping.

Under **any** behavior the sum of absolute corrections
through the stop is at most
$\epsilon_\delta+|I|r_\delta$, including the triggering
transition. By (8), boundedness and $Y\ge p=P+o(1)$,
every unilateral expected stopped payment is at most
the initial $Y_i+o(1)$. Indeed sum the conditional
inequalities up to the bounded stop and use the
pathwise bound for the realized corrections. The
prescribed payment equals the initial $Y_i+o(1)$ by
the same identity and rarity of failure. This gives
a solution by implementation result 1, a contradiction.

## The long visits

Put $m=F/D$ and extract a limit $m^0$. We show
$\delta D$ is also bounded above and obtain the
invariant distributions needed for (3). From now
on use $1/D=O(\delta)$. We have
$$
       \|m-mK\|_1\le2/D,\qquad
       \|m-mB\|_1\le 2/(\kappa D)=o(1).                     \tag{9}
$$
The second bound follows by telescoping powers
of the substochastic matrix $K$. Thus for each
$t$ of positive $m^0_t$, after another subsequence
there is a limiting probability vector
$$
               \pi^t_s=\lim \frac{m_s B_{st}}{(mB)_t}.
$$
Each $\pi^t$ is invariant for the limiting live
matrix $K^0$. Indeed for fixed $t$ the column
$B_{\cdot t}$ satisfies (5), by using the indicator
of $t$ for $y$. With weights $m$ the total variation
there is $O(\kappa+1/D)$. In calculating the incoming
mass at $a$ from the row $(m_s B_{st})_s$, replacing
$B_{st}$ by $B_{at}$ in each summand $m_s K_{sa}B_{st}$
therefore costs $o(1)$. The result differs from
$m_a B_{at}$ by $o(1)$ by (9). Take limits and
normalize. Also
$$
                  \sum_{t:m^0_t>0} m_t^0\pi^t=m^0,           \tag{10}
$$
by summing the columns. Indeed the missing row
mass of $B$, weighted by $m$, tends to zero by (9).

### Where can a column draw its mass?

By (5)–(6) we have
$$
        \sum_s m_s\mathbb E_s |R_i(s,t)|
             =O(r_\delta(1/D+\kappa))=o(\delta).              \tag{11}
$$
Consequently the $m$-weighted sum of absolute
conditional mean increments in (8) is $O(\delta)$.
The $m$-weighted sum of **expected squared**
increments of $Y$ is also $O(\delta)$. Expand the
squares, using the mean increments just bounded
and boundedness of $Y$. The difference of the
second moments costs $O(1/D)$ by (9) including
terminal arrivals.

Use the full transition laws, including terminals,
and take limits in $[0,\infty]$ of
$$
                 m_s K_s(q_s)(t)/\delta .
$$
Draw an edge if this limit is infinite. There are
no such terminal edges, by (9). Every drawn edge
belongs to a directed cycle, by the flow argument
of T, since at this scaling the imbalance of every
live set is bounded. On every drawn edge $v$ is
constant by the squared increment bound. Partition
$S$ into the strongly connected components of this
graph, allowing isolated singletons. The total
one-step $m$-mass crossing parts or reaching
terminals is $O(\delta)$.

For a part $C$ of positive $m^0$ mass every state
of $C$ has $m_s/\delta\to\infty$, by an outgoing
drawn edge or positive limiting mass at a singleton.
Every $q_s^0$ there stays in $C$. The drawn edges
give travel at the common $x=v|_C$ just as in T.
For clarity, select a pure profile giving a divergent
scaled count on such an edge along a subsequence.
Every hybrid of its actions with actions of the
limiting supports has at least a fixed positive
multiple of this count by independence. Thus all
hybrids stay in $C$. Independently mixing the chosen
actions into the limiting product with small positive
probabilities supplies the edge. By (1),
$Q(s,q_s^0)\le x$, so arbitrarily small slack suffices.

The total mass in $m_s B_{st}$ between different
parts is $o(1)$. To see this, use the interpretation
of $B$ as the state after a geometric number of
steps, discarding terminal mass. For all $n\ge0$,
$mK^n\le (1-\theta)^{-n}m$ coordinatewise by
$F=\alpha+(1-\theta)FK$. The expected number of
crossings before the geometric observation is
bounded by
$$
         O(\delta)\sum_{n\ge0}(1-\kappa)^{n+1}
                                  (1-\theta)^{-n}
                              =O(\delta/\kappa)=o(1).
$$
It follows that $\pi^t$ is supported in the part
containing $t$. Thus if $m^0_t>0$ and this part
has price $x$, implementation result 2 forces
$$
                  G_i(\pi^t)<x_i\quad\text{for some }i,       \tag{12}
$$
using the limiting products to compute $G(\pi^t)$.
This step does not require all the invariant
distributions to have the same deficient coordinate.

### The charge in a part

For a positive-mass part $C$, put $m_C^0=\sum_{s\in C}
m_s^0$ and use the distribution of $\pi^t$ with weights
$m_t^0/m_C^0$ there, omitting zero weights. By (10)
its mean is $\bar\pi_s=m_s^0/m_C^0$ on $C$. Then
$$
 \begin{aligned}
 &\lim \sum_{s\in C}m_s k_{s,i}(Y_i(s)-G_i(s))\\
 &\qquad=\sum_{t\in C:m_t^0>0}m_t^0
         (x_i-G_i(\pi^t)) f(x_i-G_i(\pi^t)).
 \end{aligned}                                                \tag{13}
$$
Indeed the contribution of $\gamma$ vanishes, and
$l_i(s)=\sum_t B_{st} f(z_{t,i})$. Discard crossings
of parts with vanishing error, interchange the two
sums and use (7) and the column limits. In particular
the contribution in (13) is nonnegative for **each**
player and positive for some player by (12).
Using just the local value $Y_i(s)-G_i(s)$ in place
of the column average in the update for $y$ would
not give this identity after applying $B$.

Denote the right side of (3) without the factor $b$
by $d_{C,i}$. By (1), (12) and (13) this is a nonzero
nonnegative vector. By (8) and (11),
$$
       \lim\frac1\delta\sum_{s\in C}m_s
                 \mathbb E_s(Y_i(t)-Y_i(s))
                              =m_C^0 d_{C,i}.                 \tag{14}
$$
Zero-mass parts contribute zero in this formula,
by boundedness of the braces in (8) and (11). If
$\delta D\to\infty$ on a subsequence, the sum on
the left over all parts tends to zero, since the
total signed drift is $O(1/D)$ before division by
$\delta$ by (9). The right sides exclude this.
Thus after extraction $0<\lim\delta D<\infty$.
All preceding subsequence arguments can be applied
to any proposed sequence violating boundedness.

## From charges to actual exits

For each positive-mass part $C$ take the limits of
the bounded scaled counts $m_s K_s(q_s)(t)/\delta$
out of $C$, passing to a subsequence. Write $B_C$
for their sum. In (14) we can replace $Y$ by $v$
at cost $o(1)$. Indeed the total coefficients of the
difference within $C$ after collecting terms are
bounded in absolute sum, by the scaled flow imbalance
in (9) and the bounded incoming and outgoing counts.
The external coefficients are also bounded in absolute
sum. This is the telescoping estimate of T for these
weights. Constancy of $v$ on $C$ leaves only the
departures. In particular $B_C>0$ by (14). Normalizing
the limiting departure counts gives a probability
law $\mu$ and
$$
           B_C(\mathbb E_\mu v_i(t)-x_i)=m_C^0 d_{C,i}.
$$
This is (3) with $b=m_C^0/B_C$.

For completeness group the profiles at $s\in C$ by
their specific entries outside the limiting supports,
as in T. A group containing a profile that can leave
$C$ has conditional probability of departure bounded
below when present, since all remaining marginals
are conditioned on their limiting supports and each
of their supported entries has probability bounded
below. Thus its scaled occurrence count is bounded.
Pass to limits of these counts. Any group contributing
to the law has every switched action played with
positive probability for all large indices, hence
a best reply in (1) by (7). If a proper subset of
these switches could depart, restoring the other
switches to the limiting supports would give a
departing group with divergent scaled count.
Indeed each restored factor goes from a vanishing
probability to a probability tending to one. The
empty switch stays. This proves the minimality
and the mixture claim, using the actual conditional
law on departure for each contributing group.
There is a positive-mass part by (10), completing
the proof.

## The terminal payments from each start

There is further information on the same prices.
The stationary products along the selected sequence
actually terminate in expected time $O(1/\delta)$
from every start. The limiting expected terminal
vector $u(s)$ satisfies
$$
       u(s)\ge v(s),\qquad u(s)\ne v(s)\quad(s\in S).          \tag{15}
$$
This compares an actual law on terminals with the
one-step Nash prices. It need not make those products
equilibria for terminal payments.

Indeed from any live start the geometrically weighted
count with parameter $\theta$ is at most $D/\min_s
\alpha_s=O(1/\delta)$. In a block of
$\lceil A/\delta\rceil$ steps, survival throughout
would contribute at least
$\lceil A/\delta\rceil(1-\theta)^{\lceil A/\delta\rceil}$
to this count. Thus for a fixed sufficiently large
$A$ the survival probability is at most $1/2$ from
all states for small $\delta$. Repeat by stationarity.
The expected duration is $O(1/\delta)$ and the second
moment is $O(1/\delta^2)$. From the initial row
$\alpha$, replacing $F$ by the actual visit row
$F^*$ therefore costs $O(1)$ in absolute sum, using
$1-(1-\theta)^n\le n\theta$.

Fix any live start $o$, write $F^o$ for its actual
visit row, and put $b_s^o=F_s^o/F_s^*$, extended
by zero on terminals. These ratios are bounded by
$1/\alpha_o$. Take limits of the ratios and of
the terminal expectations from all starts. The
limiting ratios are constant on each drawn component.
To see this let $X_n$ be the state at time $n$,
starting at time zero from $\alpha$. Use the actual
chain until termination. We have
$$
 \begin{aligned}
 \sum_s F_s^* \mathbb E_s(b_t^o-b_s^o)^2
  &=\sum_s F_s^*\mathbb E_s((b_t^o)^2-(b_s^o)^2)
           -2\sum_s F_s^o\mathbb E_s(b_t^o-b_s^o)\\
  &=-\mathbb E_\alpha (b_{X_0}^o)^2+2 b_o^o .
 \end{aligned}
$$
Both terms telescope since the terminal ratios vanish.
This is bounded, and each drawn edge has divergent
actual count because $\delta D$ has a positive
limit. This proves constancy. Denote the limiting
ratio on a part $C$ by $\beta_C^o$.

Sum (8) to termination from $o$. The total absolute
correction costs $o(1)$ by (5)–(6) with the actual
visits. For the remaining terms change weights
$\delta F^o_s$ to $\delta \beta_C^o F_s$ on each
part at vanishing cost, by convergence of the ratios,
the visit bound and the $O(1)$ difference just proved.
By (14) and (11),
$$
       u(o)-v(o)=(\lim\delta D)
         \sum_{C:m_C^0>0}\beta_C^o m_C^0 d_C .
$$
Also the scaled expected duration from $o$ tends
to $(\lim\delta D)\sum_C\beta_C^o m_C^0$. This
cannot vanish, by the short deadline argument using
the actual expected duration from $o$ in place of
$D$. Thus at least one coefficient of a nonzero
nonnegative $d_C$ is positive, proving (15).

In particular we can impose (15) when testing (1)–(3),
with $u$ in the terminal payoff hull and harmonic
under $q^0$ by the first-step identity. This gives
more than terminal dominance of the levels in L.
The dominating vectors come from one sequence of
stationary products and dominate their common limiting
Nash comparisons.

## Scope

The obstruction does not settle existence. For example
take one live state, two players, live rewards
$(-1,-1)$, actions Wait and Quit and a terminal
payment $(0,1)$ on a solo quit by player 1, $(1,0)$
on a solo quit by player 2 and $(0,0)$ if both quit.
Both discounted levels are $-d$. Immediate quitting
guarantees this, and against an opponent always
waiting it is optimal. Thus both levels are zero.
Use all Wait with $x=(0,0)$.
Both exits are tied. The invariant live mean
is $(-1,-1)$, and weights proportional to $h_2,h_1$
on the respective solo exits verify (2)–(3) with
$b=1/(h_1+h_2)$. The resulting mean can serve as
$u$ in (15). Yet prescribing a solo quit by player
1 gives a solution at once. Thus even an exit law
satisfying the quantitative ratios does not by
itself decide failure.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All weighting, auxiliary prices and charges above
select prescriptions in the given menus.

**Next question.** Can the prices in a positive-mass
component be increased toward the exit law while
retaining indifference on the necessary solo switches?
The accounting is at the original prices. Raising a
mover's own price can make the switch strictly inferior.
