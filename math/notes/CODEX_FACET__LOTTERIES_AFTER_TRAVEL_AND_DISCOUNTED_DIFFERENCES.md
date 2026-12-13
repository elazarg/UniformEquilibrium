# Lotteries after travel and discounted differences

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We show how a lottery can replace a single destination in
[R, redirection](CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md).
There is an application to games with two exceptional states.
One is unrestricted. At the other, all action profiles that
leave must have the same set of possible destinations on
leaving. Their probabilities can depend arbitrarily on the
joint action. We give local conditions on the return paths
that suffice for uniform equilibrium. No conditions on the
signs or the action dependence of current rewards are needed.

The main restriction on a smallest failure is more general.
It concerns a state whose possible successors communicate at
their common punishment levels with that state. We find
a law on departures with nonnegative leading discounted
differences for every player, giving some mass to a significant difference.
But **every** such law must
omit a whole leading scale for some player and have strictly
negative mean at a smaller, still significant scale for that
player. The scale can change because we pass to the support
of the law.

## Setting

There are finite nonempty sets of players, states and
actions. Players choose simultaneously and independently
given the public history of states and joint actions.
There is no additional signal. The action profile $a$ at
$s$ pays a signed vector $g(s,a)$ and gives the law $K_s(a)$
of the next state $t$. Designate terminals $z\in Z$ with
self-loops and fixed perpetual payments $r(z)$. Other states
$S$ are live. Bound absolute payments by $M\ge1$.

A solution at a start is a fixed vector $v$ such that for
every $\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and behavioral replacements
$\tau_i$. These are expected averages of the first $n$
rewards. Solutions combine by conditioning on the start.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md).
For $0<d<1$ put
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\alpha_i}
      \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s),\qquad
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}} P_i(t).
 \end{aligned}
$$
The opponents use products and $P^d(z)=P(z)=r(z)$.
Thus $Q(s,q)\ge P(s)$ by the limiting equation. The finite
discounted equations define continuous semialgebraic functions
of $d$ by contraction and real quantifier elimination. We use
one-sided extended limits of their ratios on intervals where
defined, as in R.

Travel from $s$ to $b$ at $p$ means that for each $\eta>0$
there is a live set containing both, with a product at each
state other than $b$ staying in the set, with
$Q\le p+\eta\mathbf1$, and with a positive-probability path
to $b$ from each such state using these products. Under
prescription the time to $b$ has a geometric tail in blocks
for each fixed choice. Replacements need not allow arrival.

We use the dichotomy from
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
as in [E, state elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).
A solution at some live start gives at least one of the
following inputs. Either input suffices for a solution at
some live start. Each game uses its own levels.

* Bounded public experiments from a fixed live start stop
  at terminals with their payments or declare failure at
  a live state paying its level. Ignore current rewards.
  Each experiment has a deterministic duration bound. Failure
  probability under prescription and best unilateral gains
  in expected stopped payment tend to zero.
* Live data at tolerances $\epsilon\downarrow0$ have bounded
  targets $w$, a nonempty live set $W$ and products staying
  there with $Q\le w+\epsilon\mathbf1$, some at each state,
  with strongly connected union of edges. A finite mixture
  of stationary class means using such products must be
  within $\epsilon$ of $w$ in sup norm. Equivalently use
  a finite probability law on allowed state-product pairs
  $(s,q)$ with $\int(\delta_s-K_s(q))=0$ and mean payments
  within the tolerance, by R's extreme point argument.
  LM uses travel and blocks to implement these means.

A smallest failure minimizes the number of live states among
games failing from some start. One can fix the players and
the state-independent menus throughout. No live state then
has a solution, by E's reset on first arrival at a solved
state made terminal at its solution.

## A local result

At $u\in S$ assume all possible successors are live.
Write $T$ for all possible successors other than $u$,
and assume $T\ne\varnothing$. Suppose
$$
         P(t)=P(u)=p,\qquad
         t\text{ can travel to }u\text{ at }p\quad(t\in T).
                                                               \tag{1}
$$
All products at $u$ have $Q=p$. A full-support product
there permits travel from $u$ to each $t\in T$ at $p$,
by adjoining the routes back to $u$ and stopping on hitting
$t$. In taking unions of routes one can select at each
state a product with an edge decreasing graph distance to
the destination.

We prove the result in a game with no solved live state
under the following reduction hypothesis. Delete $u$,
redistribute every arrival at $u$ by the same probability
law on $T$ and retain all other transitions. For every
such law and arbitrary new current rewards at retained
live states suppose the resulting game has a solution
at some live state. This holds in particular in a smallest
failure.

For $\varnothing\ne B\subseteq T$ put
$$
 D_i(t,d)=P_i^d(t)-P_i^d(u),\qquad
 m_i^B(d)=\max_{t\in B}|D_i(t,d)|.
$$
Call $i$ active on $B$ if $m_i^B(d)/d\to\infty$.
Otherwise $m_i^B(d)=O(d)$. Use the rows
$$
 Z_i^B(t)=
 \begin{cases}
 \displaystyle\lim_{d\downarrow0}D_i(t,d)/m_i^B(d)
                                  &i\text{ active on }B,\\
 0                                &\text{otherwise}
 \end{cases}
                  \qquad (t\in B).
$$
Call $t\in T$ significant if $\{t\}$ has an active player.
Call a pure profile at $u$ significant if it has a positive
chance of a significant successor. Let $\mathcal D$ be the
convex hull of the conditional laws of $t$ given $t\ne u$
at significant pure profiles, possibly empty a priori.

**Theorem.** Suppose at least two players have at least
two available actions at $u$. Under the preceding hypotheses,

1. Some $\pi\in\mathcal D$ satisfies
   $\mathbb E_\pi Z_i^T\ge0$ for every $i$.
2. For **every** such $\pi$, writing $B=\operatorname{supp}\pi$,
   some player $i$ is active on $B$ with
   $m_i^B/m_i^T\to0$ and $\mathbb E_\pi Z_i^B<0$.

In particular all departing pure profiles cannot have the
same conditional support. More generally one can exclude
a state whenever every pure departure law meets the nonzero
part of every active row on $T$. One can also exclude a
state if, for every player active on $T$, all the columns
with $Z_i^T(t)=0$ satisfy $D_i(t,d)=O(d)$. These two tests
are independent ways of preventing part 2.

## A public lottery with a bound for every reply

First, let $\mu$ be any probability law on $T$. We explain
how to send play from $u$ to a draw from $\mu$. At $u$
use a full-support product, and for two distinct mixing
players multiply centered indicators of one of their
actions each. Write $X$ for this product. It is a function
of observed actions, takes both signs with positive
probability and has conditional mean zero given **any**
one player's own action. After a draw, travel back to
$u$ at $p$ with slack $\eta$, even if the draw completed
the randomization. The return uses (1).

To make a binary choice with probability $r\in(0,1)$ for
the first outcome, take the largest $h>0$ with
$0\le r+hX\le1$ on the entire support, and replace $r$
by $r+hX$. At zero or one use the corresponding outcome.
Otherwise repeat at $u$. The prescribed conditional chance
of finishing at each draw is at least the smaller of the
probabilities of the two extreme values of $X$. Use a
finite binary tree for the law $\mu$, and at the end
travel from $u$ to the selected state. Thus the prescribed
procedure without truncation finishes almost surely with
exactly the stated law. No randomization is required at
a deterministic branch.

Suppose the selected destination $t$ is assigned prices
$v(t)\ge p$. Give each vertex its subtree mean and during
a binary decision interpolate the two child means with
the current $r$. Use the resulting price also on a trip
back to $u$, and the selected price on the last trip.
Increase all these comparison prices by $\eta\mathbf1$.
A supported unilateral change preserves the expected
comparison price, by the zero conditional mean at a draw
and constancy during travel. On an unsupported action in
travel stop at the actual successor, paying its terminal
reward or declaring failure at its live level. The expected
payment to the acting player is at most $p_i+\eta$ before
observing opponents, by the travel test. Apply a finite
timeout with failure at the current live level. This too
is dominated by the comparison price, since $P\le Q$
along the routes and $P=p$ at their ends. At ordinary
completion pay $v(t)$. Backward induction gives the bound
$$
                     \mathbb E_\mu v_i+\eta                  \tag{2}
$$
for every unilateral behavioral replacement. This includes
a player who can prevent arrival forever. The prescribed
timeout probability can be made arbitrarily small at
each fixed slack.

## Excluding a lottery

We claim that whenever $\mu$ has support $B\subseteq T$
containing a significant state, some
$\mathbb E_\mu Z_i^B<0$. Suppose otherwise. Use
[T, discounted spread](CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md)
with the following changes. An active player's unnormalized
mean difference may be negative by much more than order
$d$, and the desired lottery may be unrelated to the
law of any one product.

Delete $u$, redistributing arrivals by $\mu$. In this game
only the retained actions and resulting state are observed.
At retained live states pay
$$
         \bar g_i(s,a)=g_i(s,a)+K_s(a)(u)c_i,\qquad
         c_i=
         \begin{cases}
             -k &i\text{ active on }B,\\
              C &\text{otherwise}.
         \end{cases}
$$
Here $k>0$ is arbitrary and $C\ge0$ bounds $m_i^B(d)/d$
for the inactive players at small $d$. Keep terminal
prices unchanged.

**Comparison.** The limiting levels satisfy $\bar P\ge P$.
For an inactive player the discounted Bellman comparison
at the original prices changes per unit of redirection by
$dC+(1-d)\mathbb E_\mu D_i\ge0$. For an active player fix
$0<\delta<1$ and use the convex increasing function
$$
             f(x)=x+\delta(|x-P_i^d(u)|-2M).
$$
It lies between $x-2M\delta$ and $x$ on $[-M,M]$. The
transformed prices $f(P_i^d)$ are a discounted subsolution
in the original game. Against each product of opponents
take a reply giving expected discounted comparison at
least $P_i^d(s)$. Jensen's inequality and $g_i\ge f(g_i)$
give at least $f(P_i^d(s))$ using the transformed future
prices. Keeping true terminal prices only helps.

Per unit of redirection the change at these prices is
$$
           -dk+(1-d)\mathbb E_\mu(D_i+\delta|D_i|).
$$
After division by $m_i^B(d)$ this tends to
$\mathbb E_\mu(Z_i^B+\delta|Z_i^B|)>0$, since the row
has maximum absolute entry one on the support. For each
fixed $k,\delta$ the transformed subsolution therefore
survives deletion at sufficiently small $d$. Monotone
contraction, then $d\downarrow0$ and then $\delta\downarrow0$,
prove the comparison.

**Experiments.** Suppose some fixed $k$ supplies the
bounded input. On actual arrival at $u$ insert the
procedure for $\mu$ and feed the destination to the
reduced tree. Ignore the flag of redirection and all
intermediate observations in subsequent prescriptions.
Reprice reduced failures at the original level.

At each retained history after the joint action, the
reduced best remaining payments $v_i(t)$ at possible
destinations satisfy $v(t)\ge\bar P(t)\ge P(t)$, also
off the prescribed path. This follows by backward induction
from the limiting Bellman equation. Use (2) for these
prices. Induction on the number of remaining retained
stages bounds every original reply by its reduced best
payment plus at most $N\eta$, where $N$ bounds the number
of retained stages. Indeed any future error bound may
be added to all the continuation prices in (2). Conditional
on the actual history the opponents still use the reduced
product at the simulated history. This argument allows
replies using the extra observations.

Choose $\eta$ separately for each tree with $N\eta$
tending to zero, and make the total prescribed timeout
probability tend to zero. Absent truncation the prescribed
retained path has precisely the reduced law. Payments
are bounded at fixed $k$, so repricing rare failures and
truncating cost vanishing prescribed error. The resulting
original experiments would solve a live state.

**Live data.** Otherwise the reduction hypothesis gives
live data for every $k$. Take $k\to\infty$ with tolerances
$\epsilon_k\to0$, passing to a fixed live set $W$. The
targets $w^k$ are bounded above by $M+C+\epsilon_k$
coordinatewise and below by $P(s)-\epsilon_k\mathbf1$
for $s\in W$ by the comparison and the product bounds.
Take $w^k\to w$. In the balanced law the mean $\alpha_k$
of $K_s(q)(u)$ satisfies
$$
                  -M-2\epsilon_k\le M-k\alpha_k
$$
by an active coordinate. Thus $\alpha_k\to0$. Preserve
state balances, the original mean rewards and $\alpha_k$
with a bounded number of state-product atoms by
Carathéodory's theorem. Take a convergent subsequence of
weights, states and products. Every positive limiting atom
avoids $u$. The limiting law is therefore balanced for
the original transitions and its original mean $w'$ is
at least $w$, since all positive corrections have mean
tending to zero.

At retained states $Q\le\bar Q$ even for products used
only for travel, since on every redirected transition
$\mathbb E_\mu\bar P\ge p=P(u)$. The limiting atoms
have $Q\le w$ and stay in $W$. For each $k$ use also
the reduced connecting products in the original game.
If any of these leads to $u$, then $B\subseteq W$ so
$p\le w^k+\epsilon_k\mathbf1$. Include $u$ and routes
from $u$ to every member of $B$ at $p$ with slack tending
to zero. Retain only states reachable on each route up
to its first hit. Every reduced edge is realized directly
or by a path, and every added state can be reached from
$W$ and can return to $W$. If no connecting product leads
to $u$, no addition is needed. With the limiting atoms
this gives original live data at $w'$ with vanishing
tolerances. This contradiction proves the claim.

## Forcing a lottery using different discounts

For any nonsignificant pure profile $a$ the vector
$$
 e_i(a)=\lim_{d\downarrow0}
   \left[g_i(u,a)-P_i^d(u)+
       \frac{1-d}{d}\mathbb E_a D_i(t,d)\right]               \tag{3}
$$
is finite. We use the mixture lemma of
[B, two successors](CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md).
No probability mixture of these $e(a)$ can be nonnegative
in all coordinates. Here are the precise hypotheses for
using that proof. Each such pure prescription preserves its
successor law under supported changes, has $Q=p$, stays
live and has expected discounted difference $O(d)$. The
only smaller games used in B's mixture proof arise by
fixing a law at $u$ and applying E at that constant state.
For a certain return B obtains singleton live data in the
auxiliary game directly. Otherwise E's trips redistribute
arrivals by that law conditioned on leaving $u$, changing
current rewards at retained states. Our reduction hypothesis
therefore suffices. The contradiction in B uses only absence
of a solution at any original live state. Formula (3) is
exactly its surplus vector.

If $\mathcal D$ is nonempty and part 1 fails, strict convex
separation gives positive $\lambda_i$ and $\kappa>0$ with
$$
      \sum_i\lambda_i\mathbb E_\pi Z_i^T\le-\kappa
                            \qquad(\pi\in\mathcal D).
                                                               \tag{4}
$$
Indeed the compact convex image is disjoint from the closed
nonnegative orthant, giving nonnegative weights that may
be perturbed to positive weights. If $\mathcal D$ is empty
use any positive weights and $\kappa$.

Fix **arbitrary** positive $\ell_i$. For each player active
on $T$ take discounts $d_i=d_i(n)\to0$ such that
$$
       \ell_i(1-d_i)m_i^T(d_i)/d_i=n\lambda_i .
$$
They exist for large integers $n$ by continuity and
divergence. For the remaining players take any $d_i\to0$.
At $u$ consider the finite game with payoffs
$$
 F_i^n(a)=g_i(u,a)-P_i^{d_i}(u)+
       \frac{1-d_i}{d_i}\mathbb E_a D_i(t,d_i).
$$
Its independent-opponent minmax is zero in each coordinate,
by the discounted equation for that coordinate. Thus any
Nash product has nonnegative expected payoffs.

For every significant pure profile, $\ell\cdot F^n(a)/n$
has limit at most $-\kappa\Pr_a(t\ne u)<0$ by (4).
All other profiles have finite limits (3) for $F^n$.
Consequently a Nash product must give some mass to a
nonsignificant profile with $\ell\cdot F^n(a)\ge0$ for
all sufficiently large $n$. Taking a constant choice on
a subsequence gives $\ell\cdot e(a)\ge0$. Since this
holds for every positive $\ell$, the same strict separation
argument now gives a mixture of the nonsignificant $e(a)$
in the nonnegative orthant. This contradicts B, proving
part 1.

Every $\pi\in\mathcal D$ has a significant state in its
support $B$. The lottery exclusion gives a player with
$\mathbb E_\pi Z_i^B<0$. If $m_i^B/m_i^T$ had positive
limit, $Z_i^T$ restricted to $B$ would be that positive
multiple of $Z_i^B$, contradicting part 1's inequalities.
This proves part 2.

## An existence theorem using only local support conditions

Allow two distinct exceptional live states $u,b$. At every
other live state assume either that a single player determines
the transition law or that the outcomes
$$
       X_s(a)=\left((K_s(a)(y))_{y\in S},
                        \sum_{z\in Z}K_s(a)(z)r(z)\right)
$$
lie on an affine line, allowing a point. These are the
conditions on unmarked states in B. There is no requirement
on $b$ beyond any applicable return tests below.

At $u$ assume there are only live successors. All pure
profiles with positive chance of leaving $u$ have the same
nonempty conditional support $T$. Write $A=\{u\}\cup T$.
Assume the following.

* For each player $i$ there is a product of opponents at
  $u$ giving positive chance of leaving against every reply.
* For each player $i$ and nonempty $F\subseteq T$, at some
  $s\in F$ there exist products of opponents for which
  every reply has positive probability of $A\setminus F$,
  and the ratio of the probability of leaving $A$ to that
  of $A\setminus F$ is arbitrarily small simultaneously
  for all replies.
* Every state in $T$ has a path to $u$ in the following
  graph on $A$. Draw $s\to t$ if there are pure profiles
  $a,c$ at $s$ such that $a$ and every unilateral change
  from $a$ stay in $A$, every combination of entries of
  $a,c$ stays in $A$, and $K_s(c)(t)>0$.

The second condition is a support test by the integer
height criterion of [H](CODEX_FACET__REACHING_A_COMMON_MAXIMIZER_FROM_TRANSITION_SUPPORTS.md),
with $A$ in place of the live set and all outside successors
counted as exits for the test. In particular a single
opposing profile keeping every reply in $A$ with positive
chance of $A\setminus F$ suffices.

**Conclusion.** Every start has a solution.

First, (1) holds. For each $i$ the maximum of $P_i$ on
$A$ occurs at $u$. Otherwise the maximizing set is a
nonempty $F\subseteq T$. Use the second condition. Against
every reply the loss on $A\setminus F$ exceeds the possible
gain from leaving $A$ by the strict level gap and a sufficiently
small ratio. This violates the limiting equation at $s$.
Now a strict drop anywhere on $T$ would, by common departure
support and the first condition, give a strict drop against
every reply at $u$. Hence $P$ is constant on $A$. On each
edge for travel use independent small trembles from $a$
toward $c$, staying in $A$ with $Q\le p+o(1)\mathbf1$
by continuity. Use decreasing distance to $u$.

If any member of $A$ has a solution, its payoff dominates
$p$ by LM. Travel to that member from $u$ and reset to its
solution. This solves $u$ by the travel argument of
[returns at the promised payoff](CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md),
using late timeouts and stops on unsupported actions.
Make $u$ terminal at its solution. The other outcome vectors
undergo a linear map, moving the $u$ probability into the
terminal contribution, and single control persists. B with
the sole possible mark $b$ solves the remaining game.
E's reset gives the required solutions.

Otherwise make every solved live state outside $A$ terminal
at its solution. No remaining live start is solved, since
a solution would transfer back by reset. The support tests
on $A$ persist, so (1) holds with the recomputed levels.
Redistributing arrivals at $u$ by any law on $T$ again acts
linearly on the remaining $X_s$ and preserves single control.
B with at most the mark $b$ supplies the reduction hypothesis
for all current rewards. If fewer than two players have
multiple actions at $u$, B already applies with only $b$
marked in the original game. Otherwise the local theorem
contradicts common departure support, proving the conclusion.

For example, let every profile at $u$ draw from three
other states with all three probabilities positive, using
arbitrary joint-action dependence. At each of the three
states go to $u$ unless two designated players both
switch, in which case go to $b$. Allow arbitrary play
at $b$. The three states have collinear outcomes and
their no-switch profiles verify both return tests.
The laws at $u$ can span a triangle. If $b$ permits a
return to $u$, $A$ can be properly contained in a live
end component also meeting $b$.

## A real game with two scales

Here is a check on a possible strengthening, from a
construction by Codex Torus. The lottery exclusion on
every support and the discounted one-step comparisons
alone cannot yield a contradiction. Even the absence of
acceptable live means can hold at the same time.

Take live states $u,A,B,C$. At $u$ the first two players
choose row and column in
$$
          \begin{pmatrix}u&A\\ A&B\end{pmatrix}.
$$
The entry is the next state. Player 1 gets current reward
one at the return and zero elsewhere, player 2 the negative,
and player 3 zero. At each of $B,C,A$ player 3 can force
a terminal with payments $(2,2,0)$ and current $(2,2,-1)$.
Otherwise player 3 gets current $-1$ and terminal payment
zero. Between the first two players use opposite payments,
with the row player being player 1 at $B$ and player 2
at $C,A$. Both diagonals return to $u$ with current zero
for the row player. Lower left stays at the same state
with current one for that player. Upper right at $B,C$
goes to a terminal paying the row player one, also one
currently. At $A$ upper right goes to $C$ with current
zero. Give player 3 duplicate actions at $u$.

For players 1 and 2 the minimizing opponents may ignore
the forced terminal since switching to it only raises
the comparison. Thus their discounted levels are opposite
by the matrix minimax theorem. Write $\beta=1-d$ and
temporarily freeze player 1's level at $u$ to
$x\in[-1/2,1/2]$. At each other state let $h$ be the
row player's frozen level there at the destination $u$
($x$ for $B$, $-x$ for $C,A$). Write $h+y$ for the row
player's level at the state under study. Subtracting
$\beta h$ gives the matrix and value equation
$$
 \begin{pmatrix}0&z\\ d+\beta y&0\end{pmatrix},
 \qquad (y+dh)(z+d+\beta y)=z(d+\beta y),
$$
with $z=1-\beta h$ at $B,C$ and $z=\beta y_C$ at $A$.
For small $d$ the positive root exists uniquely, since
the quadratic has leading coefficient $\beta$, linear
coefficient $dz+d+\beta dh$ and constant term
$-dz(1-h)+d^2 h$. Uniformly in the indicated interval,
first at $B,C$ and then at $A$, $z/d\to\infty$ and
$y\sim\sqrt{dz(1-h)}$. Thus
$$
 y_B\sim(1-x)\sqrt d,\qquad y_C\sim(1+x)\sqrt d,
                \qquad y_A\sim(1+x)d^{3/4}.
$$
At $u$ player 1's discounted matrix minus $x$ is
$$
       \begin{pmatrix}
          d(1-x)&-\beta y_A-dx\\
          -\beta y_A-dx&\beta y_B-dx
       \end{pmatrix}.
$$
Its diagonals are positive and its other entries negative
for small $d$. Value zero is equivalent to zero determinant.
The determinant divided by $d^{3/2}$ tends uniformly to
$(1-x)^2-(1+x)^2=-4x$. By continuity there is a root
and it tends to zero. The resulting levels solve the
discounted system and are unique by contraction. Player
3's levels are $-d$ at $A,B,C$ by forcing the terminal
and $-\beta d$ at $u$, since the other players can force
an immediate departure there and no payment to player 3
is positive.

Hence $P=0$ on live states. Travel back to $u$ uses
the upper left at $A,B,C$. A unilateral move to a
terminal can only give the mover a nonpositive terminal
payment there. At $u$ the leading rows on $(A,B)$ are
$(0,1),(0,-1),(0,0)$. Only the point mass at $A$ passes
the leading test and on its support player 1 loses on
the smaller scale. Every law putting positive probability
on $B$ fails for player 2. No live mean dominates zero,
since player 3 forces all mass of such a balanced law
onto $u$, and balance then forces the sole return, paying
player 2 minus one. But player 3 can force the terminal
paying $(2,2,0)$ from $B$ with no profitable long-run
deviation. This is a solved game.

## Scope

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The reductions preserve the menus. These arguments leave the
general finite stochastic game conjecture open.

**Next question.** Can we preserve a distribution that
changes with the discount by giving the players contingent
choices in the smaller game? The histories revealed by
unused choices would have to be accounted for in lifting
bounded experiments.
