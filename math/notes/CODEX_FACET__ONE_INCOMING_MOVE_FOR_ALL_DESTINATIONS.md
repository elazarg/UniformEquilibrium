# One incoming move for all destinations

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
In a smallest failure, if one can travel from $u$ to $b$
at the punishment levels of $b$, some player must lose
on the discounted scale by
[V, reversal](CODEX_FACET__REVERSING_A_REDIRECTION.md).
We locate the loss on the **incoming** side of $u$.
A single pure move into $u$ must work simultaneously for
all possible destinations. For each destination the losing
player must have constant limiting level across that whole
move, including its source. Even the discounted differences
on it must be at most of the order of that player's loss.
When $u$ has no self-loop we can also require a specific
failure of recognition of the incoming move. The losing
player admits minimizing opponents on a set containing
the source and destination, up to reaching $u$.

The proof uses different destinations on different arrivals.
For each affected player a convex transformation of the
discounted levels pays for a loss small compared with the
spread on the incoming move. A different player's spread
can pay for making the frequency of this move go to zero
in a stationary mean.

## Setting

Use finite nonempty sets of players, states and actions.
Players choose simultaneously and independently given
the public history of realized actions and states, with
no other signal. At $s$ a pure profile $a$ gives a signed
current payment vector $g(s,a)$ and successor law $K_s(a)$.
Designate terminals $z\in Z$ paying fixed $r(z)$ forever
by self-loops. Let $S$ be the live states and $M\ge1$
bound absolute payments.

A solution at a start is a fixed vector $v$ such that for
every $\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and behavioral replacements
$\tau_i$. These are expected averages of the first $n$
rewards. In a smallest failure minimize the number of
live states among games failing somewhere. We may fix
the players and the same state-independent menus throughout,
except where explicitly varying the menus. There is no
solved live state by the reset argument of
[E, elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).

Use the levels of [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
with products of opponents and $P^d(z)=P(z)=r(z)$,
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s),\qquad
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t).
 \end{aligned}
$$
In particular $Q(s,q)\ge P(s)$. Use extended limits of
ratios of semialgebraic functions as $d\downarrow0$,
as in [J, lotteries](CODEX_FACET__LOTTERIES_AFTER_TRAVEL_AND_DISCOUNTED_DIFFERENCES.md).
Write $f\gg d$ for $f/d\to+\infty$.

Fix $u\in S$. Allow every destination $b\in S\setminus\{u\}$
with travel from $u$ at $P(b)$. This means that for every
$\eta>0$ there is a live set containing both, with a
product at each state other than $b$ staying in the set
surely, with $Q\le P(b)+\eta\mathbf1$, and positive
probability paths to $b$ from each such state using these
products. In particular $P(b)\ge P(u)$. Use $\mathcal B$
for all these destinations and suppose it is nonempty.

## One incoming profile

For $s\ne u$ live and $a$ with $K_s(a)(u)>0$ call
$e=(s,a)$ an entry. Write $K_e=K_s(a)$.

**Theorem.** In a smallest failure there is an entry
$e$ with no terminal probability such that for **every**
$b\in\mathcal B$ there is a player $i$ satisfying, with
$L_i(b,d)=P_i^d(u)-P_i^d(b)$,
$$
 \begin{gathered}
      L_i(b,d)\gg d,\\
      |P_i^d(y)-P_i^d(s)|=O(L_i(b,d))
                       \quad(y\in\operatorname{supp}K_e).
                                                               \tag{1}
 \end{gathered}
$$
In particular
$$
 P_i(y)=P_i(s)=P_i(u)=P_i(b)
                       \quad(y\in\operatorname{supp}K_e).
$$
Indeed $P_i(b)\ge P_i(u)$ and the first line forces
equality, so the loss tends to zero. The support contains
$u$. The player can depend on $b$.

If $u$ has no possible transition to itself and minimality
is over arbitrary finite state-dependent menus for the
fixed players, we can require the same entry to satisfy
one more condition. Either $K_e$ has another possible live
successor besides $u$, or another pure profile at $s$
sharing an action of at least one player with $a$ has
a possible live successor. Call such an entry ambiguous.

### A simultaneous test for lotteries

Use all point masses on $\mathcal B$. Allow also **all**
probability laws there under the following additional
condition at $u$. For each $\eta>0$ there is a product
at $u$ with $Q\le P(u)+\eta\mathbf1$ staying live, with
the following properties.

* From any successor other than $u$ under the product
  one can return to $u$ by a live route as above with
  $Q\le P(u)+\eta\mathbf1$.
* There is a real function of the realized profile and
  successor, nonconstant on the support, with mean zero
  conditional on each supported own action of any player.

This holds, for instance, if such a returning product
has two mixing players, by multiplying their centered
indicators. It also holds if nature has a nontrivial
random choice on some supported profile, by centering
an indicator conditional on the joint action.

For an allowed law $\mu$ put
$$
 \begin{aligned}
 H_i(e,d)&=\sum_y K_e(y)|P_i^d(y)-P_i^d(s)|,\\
 A_i(\mu,d)&=\sum_b\mu(b)|P_i^d(b)-P_i^d(u)|,\\
 D_i(\mu,d)&=\sum_b\mu(b)(P_i^d(b)-P_i^d(u)).
 \end{aligned}
$$

**Stronger conclusion.** There is one entry as in the
theorem, with the same qualification on ambiguity, such
that for every allowed $\mu$ some $i$ has
$$
  A_i(\mu,d)\gg d,\qquad
  H_i(e,d)=O(A_i(\mu,d)),\qquad
  \lim_{d\downarrow0}\frac{D_i(\mu,d)}{A_i(\mu,d)}<0.          \tag{2}
$$
Point masses give (1). With the extra randomization
condition take any full-support law. The player furnished
by (2) must have the same limiting level at the source,
every possible successor, $u$ and **all** destinations,
since $P(b)\ge P(u)$ for each. Thus allowing lotteries
can also force a common player for the level equalities.

### Compatibility with minimizing opponents

In fact we may require the following in addition to
(2), for the same entry $e=(s,a)$ and for each allowed
$\mu$ with its own witness $i$. Put $l=P_i(s)$.
There is a product $x$ of opponents at $s$ such that

* each pure reply of $i$ either gives expected successor
  level strictly below $l$ or has only live successors
  of level $l$ for this player,
* against the action $a_i$, **every** combination of
  opponent actions in
  $\prod_{j\ne i}(\operatorname{supp}x_j\cup\{a_j\})$
  gives only live successors $y$ with
  $|P_i^d(y)-P_i^d(s)|=O(A_i(\mu,d))$.

Thus $x$ minimizes in the limiting equation and $a_i$
maximizes against it. The opponents need not play
$a_{-i}$ with positive limiting probability. By mixing
small amounts of those actions into the respective
marginals one can take the whole entry with positive
probability while retaining the level equalities against
$a_i$ and approaching the minimizing bound. This asserts
minimization only for player $i$.

### Continuing the minimizing choices up to $u$

One can further require a set $C\subseteq S\setminus\{u\}$
containing $s$ and $\operatorname{supp}\mu$, all at
level $l$ for this player. At each state of $C$ there
is a product of opponents such that every pure reply
either gives expected original successor level strictly
below $l$ or stays in $C\cup\{u\}$ surely. Use the
same $x$ as above at $s$. Moreover **all** the hybrids
in the second compatibility condition have their
successors in $C\cup\{u\}$. Here $P_i(u)=l$ by (2).

This is a test on the original game. Starting with all
states other than $u$ of this player at level $l$,
repeatedly discard states lacking the required opposing
product for the current set. Every possible $C$ survives,
by induction. In particular every destination in the
chosen support must survive for the same player. The
test stops at $u$ and puts no requirement on play
there. It imposes no bound on time to $u$.

## Choosing changes entry by entry

First prove (2) without the additional compatibility test.
Suppose this conclusion fails. For the basic
version delete $u$ and target all entries for change.
For the ambiguity version retain $u$ and target only
ambiguous entries. Since $u$ has no self-transition
in this version, all transitions into it are accounted
for by entries. In either case, for each targeted entry
with no terminal probability choose an allowed law
$\mu_e$ for which (2) fails for every player. On a
targeted entry with terminal probability choose any
point mass on $\mathcal B$. Change the transition on
the branch to $u$ into a draw from $\mu_e$. Only the
resulting successor is observed after the profile in
the changed game.

For every targeted entry there is at least one player
with $A_i(\mu_e,d)\gg d$. Indeed choose any destination
of positive probability and apply V in the original
smallest failure. We use this before varying the game.

On entries without terminal probability call a player
active if $H_i+A_i\gg d$, suppressing the arguments.
For all other players there $H_i+A_i=O(d)$. On targeted
entries with terminal probability call all players
active. Charge an active player $k>0$ on that entire
pure entry, and add a fixed $C\ge0$ to each inactive
player's current payment there. $C$ will be independent
of $k$. Leave all untargeted entries, all other profiles
and the terminal payments unchanged.

## Comparing levels using both ends of the move

For each $k$ the changed levels satisfy $\bar P\ge P$
on retained states. Fix one player, omit the index and
write $X_y=P^d(y)$. For $0<\delta<1/2$ put
$$
 F(x)=x+\theta\sum_{v\in S}(|x-X_v|-3M),\qquad
                      \theta=\delta/|S|.
$$
This increasing convex function satisfies
$x-3M\delta\le F(x)\le x-M\delta$ for $|x|\le M$.
The centers include $u$ even if deleted. At every live
state $v$ choose the subgradient $\lambda_v$ at $X_v$
using zero for the slope of each absolute value at its
kink. Thus $1-\delta\le\lambda_v\le1+\delta$ and
$$
         F(x)-F(X_v)\ \ge\
             \lambda_v(x-X_v)+\theta|x-X_v| .                \tag{3}
$$

Test the changed discounted equation at prices $F(X_s)$
on retained live states, keeping true terminal prices.
At a pure profile $a$ at $s$, compare its excess over
$F(X_s)$ to $\lambda_s$ times the **original** excess
$$
             d g(s,a)+(1-d)\sum_y K_s(a)(y)X_y-X_s.
$$
Before any change, using $g(s,a)\ge F(g(s,a))$ and
(3) at $s$ gives a nonnegative surplus. On a targeted
entry, write $h=K_e(u)>0$ and $z=K_e(Z)$. In computing
the surplus first use $F(X_u)$ on the original branch
to $u$, then use (3) at $u$ on the redirection. The
surplus after all changes is bounded below by
$$
 d c+(1-d)\left[
      \theta H+z M\delta+h(\lambda_u D+\theta A)\right],
 \qquad
 c=\begin{cases}-k&\text{active},\\ C&\text{inactive}.\end{cases}       \tag{4}
$$
The terminal term uses the gap between $X_y$ and
$F(X_y)$ at real terminals.

At fixed $\delta,k$, (4) is nonnegative for small $d$.

* If $z>0$, the terminal term suffices since
  $\lim D\ge0$ by the destination test.
* If inactive, $|D|\le A=O(d)$ and $\lambda_u\le 3/2$.
  Take $C$ larger than twice a common bound on $A/d$
  for all inactive pairs at small $d$, or zero if none.
* For the remaining active pairs $z=0$. If $H/A\to
  \infty$ or $A$ vanishes identically near zero, use
  $\theta H$ and $|D|\le A$. Otherwise $H=O(A)$,
  hence $A\gg d$ and the failure of (2) gives
  $\lim D/A\ge0$. The term $h\theta A$ then suffices.

There are only finitely many pairs. Against any product
of opponents at $s$, take a reply with nonnegative
original expected excess. The factor $\lambda_s$ is
the same for every profile at this state. Thus the test
prices are a subsolution. Monotone contraction followed
by $d\downarrow0$ and then $\delta\downarrow0$ proves
$\bar P\ge P$. In particular at every retained state
for any product we have $Q\le\bar Q$, since also
$\mathbb E_{\mu_e}P\ge P(u)$ on every changed branch.

### Allowing losses on entries incompatible with minimization

To prove the additional compatibility assertion, argue by
contradiction using the same construction. Now on each
targeted entry without terminal risk choose a law for
which **no** player has (2), compatibility and the set
condition together. Some
pairs can satisfy (2). Call those pairs exceptional. The
charges and corrections are still determined by activity
as before. We prove $\bar P\ge P$ for this choice too.

Keep $\delta,k$ fixed. For a given player, at any profile
at a retained live state let $H$ be the original mean
absolute difference from $X_s$ as above and $z$ the real
terminal probability. Put $B=0$ except at exceptional
pairs, where $B=A_i(\mu_e,d)$. Then $B\to0$ even there.
Indeed the limit of $D$ cannot be negative since every
destination weakly raises the limiting vector. A nonzero
limit of $A$ would give $D/A\to1$.

For constants $c_0,c_1>0$ the surplus over $\lambda_s$
times the original excess is bounded below by
$$
                    c_0(d+H+z)-c_1 B                         \tag{5}
$$
for all sufficiently small $d$. To check this, retain
the additional $d M\delta$ from $g-F(g)$ in deriving
(4). Untargeted profiles have this term and the original
spread and terminal terms. On nonexceptional targeted
pairs the cases following (4) work with half of
$\theta H+zM\delta$ reserved. In the case
$H=O(A)$ with $A\gg d$ and $\lim D/A\ge0$ the remaining
positive $h\theta A$ absorbs $dk$ and any negative
part of $h\lambda_u D$. On exceptional pairs use
$|D|\le A=B$ and $d=o(B)$ to cover all losses by
$c_1 B$. Finiteness gives common constants.

### Following the largest drop

Use the preceding choice of laws, now ruling out for
each targeted entry a witness satisfying (2), compatibility
and the set condition together. Estimate (5) still applies
with exactly the same definition of exceptional pairs.

If $\bar P_i(r)<P_i(r)$ at some retained live state,
fix that player and take $\delta$ so small that
$F(X_r)-\bar P_i^d(r)$ has positive limit. Write
$$
 \Delta^d_v=F(X_v)-\bar P_i^d(v)
       \quad(v\text{ retained live}),\qquad
 \Delta_z^d=0\quad(z\in Z),\qquad
 \Delta^d=\max_v\Delta^d_v .
$$
These quantities have limits, and the maximum has
positive limit. Pass along $d\downarrow0$ to a fixed
live state $s$ attaining the exact maximum. At each
retained live state $v$ choose opponents $p_v^d$
minimizing in the **changed** discounted equation and
take limits $p_v^d\to x^v$ on the subsequence. Let
$W$ be the retained states attaining the limiting
maximum. Write $\bar K$ for the changed transitions,
and put
$$
     J_v^d(a)=\sum_y\bar K_v(a)(y)(\Delta^d-\Delta_y^d)
                                                         \ge0.
$$

For every pure reply $\alpha$ at $v$, write
$E_v^d(a)=d g(v,a)+(1-d)\sum_y K_v(a)(y)X_y-X_v$.
We have
$$
 \mathbb E_{\alpha,p_v^d}
 \left[\lambda_v E_v^d+c_0(d+H+z)-c_1 B+(1-d)J_v^d\right]
             \le (1-d)\Delta^d-\Delta^d_v .                  \tag{6}
$$
Indeed the changed excess at the changed discounted
levels is nonpositive against these opponents. Substituting
the test prices adds $(1-d)(\Delta^d-J_v^d)-\Delta_v^d$
inside the expectation. Apply (5) to the resulting excess.

At $v\in W$ the right side tends to zero. Since
$\lambda_v$ is bounded away from zero, $B\to0$ and the
other terms besides the original excess and $-c_1 B$
are nonnegative, every reply against $x^v$ gives expected
original level at most $P_i(v)$. The maximum equals
$P_i(v)$ by the limiting equation. At equality the
expected $H+z$ and $J_v^d$ tend to zero. Thus all
original successors of such a reply are live at level
$P_i(v)$, and all **changed** successors are in $W$.
In particular every original successor other than $u$
is in $W$, since it is still a possible successor.

At $s$ the right side of (6) is $-d\Delta^d<0$.
Choose at each $d$ a pure reply maximizing the original
discounted comparison against $p_s^d$. Pass to a constant
reply $\alpha$. Its original expected excess is nonnegative.
Consequently
$$
 \mathbb E_{\alpha,p_s^d}
       [c_0(d+H+z)+(1-d)J_s^d]\le c_1\mathbb E_{\alpha,p_s^d} B .
$$
Choose an exceptional profile $a=(\alpha,a_{-i})$
contributing a largest summand on the right and pass
to a subsequence keeping it fixed. Its opponent probability
is positive, possibly tending to zero. By finiteness
the right side is at most a fixed multiple of
$p_s^d(a_{-i}) A_i(\mu_e,d)$ for $e=(s,a)$.

Every hybrid in the second compatibility condition with
$x=x^s$ has opponent probability at least a fixed positive
multiple of $p_s^d(a_{-i})$ for all sufficiently small $d$
in the sequence. This follows by independence since each
replaced factor has positive limit. Divide by this lower
bound. At the hybrid, $H+z+J_s^d=O(A_i(\mu_e,d))$ along
the sequence. Thus $z=0$ and every original successor
difference is $O(A_i(\mu_e,d))$, since the transition
probabilities of the pure profile are fixed. The order
bound holds for all small $d$ by existence of the one-sided
ratio limits. Every changed successor of the hybrid
belongs to $W$ since $J_s^d\to0$.

Take $l=P_i(s)$ and
$C=\{v\in W\setminus\{u\}:P_i(v)=l\}$. The original
successors of the hybrids other than $u$ are in $C$.
For the entry itself the changed successors include all
of $\operatorname{supp}\mu_e$, which have level $l$ by
(2) and $P(b)\ge P(u)$, so they too belong to $C$.
At every member of $C$ the products $x^v$ satisfy the
set condition by the equality case above. This gives
the forbidden witness for $e$, a contradiction. Hence
$\bar P\ge P$ and again $Q\le\bar Q$. The rest of the
proof uses only these comparisons, the specified
transition changes and the charges.

## Where solutions of the changed games come from

In the deletion version minimality applies directly.
In the ambiguity version every remaining entry into $u$
has no other possible live successor, and no other
profile sharing any action with it can have a live
successor. Indeed none of the changes created a live
branch on an originally terminal-only profile. The
transition from $u$ still cannot return to $u$. The
recognition and cycle conditions in
[the list construction](CODEX_FACET__CONTINGENT_MOVES_BETWEEN_RETAINED_STATES.md)
hold for the intervening singleton $\{u\}$. For each
fixed $k$ all its list games have fewer live states than
the original, so their solutions give a solution at
some live state of the changed game by the two lifts
there. The list menus may depend on the retained state.
This is where that minimality assumption enters.

Use the dichotomy of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
as in E. In each game use its own levels. A solution at
some live state gives at least one of the following
inputs, and either suffices for a solution at some live
state.

* Bounded experiments from a fixed live start, each with
  a deterministic duration bound, stop at terminals with
  their payments or declare failure at live states paying
  their levels. Ignore current rewards. Prescribed failure
  probability and best unilateral gains in expected stopped
  payment tend to zero.
* Live data at tolerances $\epsilon\to0$ have bounded
  targets $w$ and a nonempty live set $W$. Use products
  staying there surely with $Q\le w+\epsilon\mathbf1$,
  some product at each state and strongly connected union
  of edges. A finite balanced law on such state-product
  pairs has mean payments within $\epsilon$ of $w$ in
  sup norm. Here balance means zero mean of
  $\delta_s-K_s(q)$. Such laws are equivalent to finite
  mixtures of stationary class means by the extreme point
  argument in [R](CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md).
  LM uses travel and long blocks to implement them.

### Experiments at one fixed charge

On observing a targeted entry and an actual arrival at
$u$, use its own law $\mu_e$. At every other transition
simulate the changed tree directly. After the procedure
ignore the extra observations, including whether it was
used. Reprice changed failures at the original levels.

In detail, after the joint action let $v_i(b)$ be the
best remaining payments in the changed tree at the
destinations. These dominate $\bar P_i(b)\ge P_i(b)$
by backward induction using the limiting equation, even
off the prescribed path. For a point mass use travel
to $b$ at $P(b)$ with slack $\eta$. For a lottery use
J's binary choices before traveling to the selected $b$.
At each draw use the function with zero conditional means
from the hypothesis. Starting at probability $r\in(0,1)$
of the first child, add the largest positive multiple
of the function that keeps the result in $[0,1]$ on
the support, return to $u$ and repeat until at zero
or one. At fixed slack and a fixed drawing product, the
chance of finishing each time under prescription is
bounded below by the smaller probability of the two
extreme values. This realizes the binary probability by
bounded martingale stopping. A finite binary tree gives
$\mu_e$. The return and final routes finish almost surely
under prescription by their finite path tests.

Use the current subtree price interpolated between
the two child means of $v$ during each decision and on
the route back to $u$, and $v(b)$ during the final trip,
all increased by $\eta\mathbf1$. Supported changes preserve
the expected price. On an unsupported action stop at
the successor paying its original terminal reward or
declaring failure there at the original level. On the
first part each price dominates $P(u)+\eta\mathbf1$
since every $P(b)\ge P(u)$, and on the last it dominates
$P(b)+\eta\mathbf1$. Thus the relevant $Q$ test bounds
the expected stop payment to the mover before seeing the
other actions. The same price bounds failure on a late
timeout by $P\le Q$ along routes and the destination
bounds. Consequently the comparison on this insertion
is $\mathbb E_{\mu_e} v_i+\eta$ against every reply.

Inducting back through a tree of duration bound $N$
costs at most $N\eta$ on each reply, including replies
using the extra observations. Without timeouts the
prescribed simulated law is exact. Choose $N\eta\to0$
and total prescribed timeout probability tending to
zero. All payments at stops are bounded for fixed $k$.
Repricing rare prescribed failures and truncating change
the prescribed mean by vanishing error. Thus bounded
inputs at even one $k$ contradict original failure.

### Live data as the charge grows

Otherwise take $k\to\infty$ with live data at tolerances
$\epsilon_k\to0$ and a fixed set $W$ on a subsequence.
Their targets $w^k$ are bounded below by
$P(s)-\epsilon_k\mathbf1$ for $s\in W$, and above by
$(M+C+\epsilon_k)\mathbf1$. Take $w^k\to w$. For each
player $i$, in the balanced law let $\alpha_i^k$ be
the probability of a pure entry charging that player,
averaging the product actions. Then
$$
             -M-2\epsilon_k\le M+C-k\alpha_i^k.
$$
Every targeted entry charges at least one player. Thus
their total probability tends to zero, even if the
charged players are different.

Preserve state balance, original mean payments and these
probabilities with boundedly many state-product atoms by
Carathéodory's theorem. Take limits of weights and atoms
along a subsequence. Every positive limiting atom avoids
all targeted entries. The limiting law stays in $W$
and is balanced in the original game. Its original mean
$w'$ dominates $w$, since the positive corrections have
mean tending to zero. It uses products with $Q\le w$
by continuity and the comparison $Q\le\bar Q$.

Use also the changed connecting products in the original
game for each $k$. If a targeted entry has positive
probability under one of them, every member of
$\operatorname{supp}\mu_e$ belongs to $W$. Include $u$
and routes from it to each of these members $b$ at
$P(b)\le w^k+\epsilon_k\mathbf1$ with slack tending to
zero. For connectivity no drawing procedure is needed.
Retain only states reachable before first arrival along
each such route, and the destination. Every changed
edge lifts to an edge or path, every added state is
reachable from $W$ and can return, and all products stay
in the enlarged set. With the limiting atoms this gives
original live data at $w'$ with vanishing error, again
a contradiction. This proves (2) including compatibility and the set condition.

## Consequence for the two scales in J

In a smallest failure suppose $u$ has only live
successors and the set $T$ of possible successors
other than $u$ is nonempty. Suppose $P(t)=P(u)$
for $t\in T$ and each such state can travel back to
$u$ at this vector. With two players able to mix at
$u$, a full-support product there supplies J's lottery
condition. Also $T\subseteq\mathcal B$ by travel from
$u$ with retries.

For nonempty $B\subseteq T$ set
$m_i^B=\max_{t\in B}|P_i^d(t)-P_i^d(u)|$. J supplies
at least one law $\pi$ in the convex hull of pure
conditional departure laws such that
$$
       \lim_{d\downarrow0}D_i(\pi,d)/m_i^T(d)\ge0
                              \quad(i\text{ with }m_i^T\gg d).
$$
For **every** law on $T$ satisfying these inequalities,
put $B=\operatorname{supp}\pi$. Use the **same** entry
$e=(s,a)$ of (2) for all of them. For each law, some
player has
$$
 \begin{gathered}
 m_i^B\gg d,\qquad m_i^B=o(m_i^T),\qquad
                 \lim_{d\downarrow0} D_i(\pi,d)/m_i^B(d)<0,\\
 \max_{y\in\{s\}\cup\operatorname{supp}K_e}
                  |P_i^d(y)-P_i^d(u)|=O(m_i^B).
 \end{gathered}
$$
Indeed $A_i$ is between the least positive mass times
$m_i^B$ and $m_i^B$. A positive limiting ratio
$m_i^B/m_i^T$ would contradict the displayed nonnegativity.
The last bound uses the positive fixed probability of
$u$ on the entry. Thus a state passing the earlier
two-scale test can still be excluded if every possible
incoming move has larger spread for all potential losers.

## Checks and limits

* If two destinations have disjoint sets of players
  tying with $u$ in limiting level, an entry meeting
  (1) must preserve at least two different players'
  levels over its whole support. If a lottery is
  available, the two destinations already contradict
  (2), by giving positive probability to both.
* In the two-scale example in J the upper left at
  $A$ goes surely to $u$ and the loss toward $A$ for
  player 1 has size asymptotic to $d^{3/4}$. For that
  entry $H_1=A_1(\delta_A,d)$ exactly. Thus in (4)
  an arbitrarily small $\delta$ cannot absorb the
  loss by the incoming spread alone. By contrast at
  the upper left at $B$, $H_1$ has order $\sqrt d$,
  so this comparison does absorb the loss toward $A$.
  The game is solved and only tests the estimates.
* A profile with positive terminal risk never needs
  to serve as the obstruction. Even if a terminal
  price equals the source level, (4) uses the true
  terminal price and the strictly lowered live test
  prices. This is separate from any assumption of a
  nonzero limiting spread.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The basic conclusion preserves these menus. The additional
ambiguity statement uses the larger comparison class
specified above. The general conjecture remains open.

**Next question.** Can one require the minimizing choices
to continue at $u$ as well? The comparison in (6)
uses a changed game which may have lost that state
entirely.
