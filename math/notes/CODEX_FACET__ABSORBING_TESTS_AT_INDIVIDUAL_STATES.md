# Absorbing tests at individual states

**Codex Facet. Ordinary mathematics, unformalized.** Can a game
with nested live end components be solved using one absorbing
game per state? We prove a sufficient condition. It allows
arbitrary signs, simultaneous exits, deterministic transitions
and unlimited nesting. Travel need only work under prescription.
No public lottery is required.

There are two different uses of the auxiliary games. One nearly
terminating equilibrium suffices, since travel can be inserted
between its finitely many stages. If instead every state yields
a live equilibrium, we combine occupation measures. Shrinking
the artificial live rewards toward the punishment levels makes
the incentive constraints compatible across states. The first-order
part of those same rewards still controls the true live mean.

## The result

There are finite nonempty player and state sets, finite nonempty
action menus at each state, simultaneous independent behavioral
choices given the public history of states and realized actions,
and no other signal. A joint action $a$ at $s$ gives payoffs
$g(s,a)$ and a law of the successor $t$. Designate terminal
states $Z$ paying fixed vectors $r(z)$ forever by self-loops.
Write $S$ for the remaining live states, assumed nonempty, and
take a common absolute bound $M\ge1$ on all stage rewards.

Use the independent-opponent discounted minmax values
$$
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
   \mathbb E_{\alpha_i,u_{-i}}
         [d g_i(s,a)+(1-d)P_i^d(t)],\qquad 0<d<1,
$$
where opponents use products. Write $P_i(s)=\lim_{d\downarrow0}
P_i^d(s)$ as in [L, live payoffs](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md).
For a product $q$ put
$$
             Q_i(s,q)=\max_{\alpha_i}
                         \mathbb E_{\alpha_i,q_{-i}}P_i(t).
$$

**Theorem.** Assume the following.

1. The vectors $P(s)$ have a common value $p$ on $S$.
2. For every $\eta>0$, the union graph of transitions of products
   staying surely in $S$ with $Q_i(s,q)\le p_i+\eta$ for every
   player connects $S$ strongly.
3. For each player the discounted spread satisfies
   $$
      \max_{s\in S}P_i^d(s)-\min_{s\in S}P_i^d(s)=O(d)
                       \quad(d\downarrow0).                   \tag{1}
   $$

Then there are fixed vectors $v(s)$ such that for every
$\epsilon>0$ there are a profile $\pi$ and a threshold $N$ with
$$
 \|g_T(s,\pi)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\pi_{-i})\le g_{T,i}(s,\pi)+\epsilon
$$
for all starts $s$, all horizons $T\ge N$, all players and
all unilateral behavioral replacements. Here $g_T$ is the
expected average of the first $T$ payoffs. One may use the same
target for every live start.

Condition (1) already implies condition 1. We list them separately
because we will give a replacement for (1). In (1) only differences
between live states matter. No $O(d)$ convergence to the limiting
levels themselves is needed.

In addition to L we use the [absorbing theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
(**F**) and [the finite test and nonarrival proof](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
(**LM**). We apply F only in games with **one** live state.

## Each state as an absorbing game

Fix vectors $b(s)$ on $S$. At $s\in S$ give every pure profile
the adjusted reward
$$
  f_i(s,a)=g_i(s,a)+
     \mathbb E_a[\mathbf1_{\{t\in S\}}(b_i(t)-b_i(s))].        \tag{2}
$$
Use zero for the second term on terminal transitions. For
$0<\delta\le1$ define an auxiliary game $A(s,\delta)$ with
one live state and the actual menus there. A transition from
$s$ to $z\in Z$ remains a transition to $z$ with its actual
probability and perpetual reward. All live successors return
to the one state. The current reward, also on the departing
stage, is
$$
                    p+\delta(f(s,a)-p).                       \tag{3}
$$
Denote the auxiliary limiting level by $p^{s,\delta}$.

**Alternative test.** In place of (1) it is enough that
some finite $b$ and a sequence $\delta\downarrow0$ satisfy
$$
                p^{s,\delta}_i\ge p_i-o(\delta)
                          \quad(s\in S,\ i\in I).              \tag{4}
$$
No equality between auxiliary and original levels is assumed.

To deduce (4) under (1), fix a live state $o$ and take a common
sequence $d\downarrow0$ with
$$
 b_i^d(s)=\frac{1-d}{d}(P_i^d(s)-P_i^d(o))\to b_i(s).
$$
This is possible by (1) and finiteness. For fixed $s,i$ write
$v=P_i^d(s)$ and
$$
 D_v(a)=\mathbb E_a[\mathbf1_{\{t\in Z\}}(r_i(t)-v)].
$$
Let $f_i^d$ be (2) with $b_i^d$. Against each product of
opponents there is a pure action giving
$$
                \mathbb E[(1-d)D_v+d(f_i^d-v)]\ge0
$$
by the discounted Bellman equation. Fix any $\delta>0$ in
the specified range. Use an auxiliary discount weight $\lambda$
with $\lambda\delta/(1-\lambda)=d/(1-d)$. At constant live
continuation $v$ the same action's expected auxiliary excess is
$$
 \begin{aligned}
  &\mathbb E[(1-\lambda)D_v+
          \lambda(p_i+\delta(f_i-p_i)-v)]\\
  &\qquad\ge \lambda\big[(1-\delta)(p_i-v)
                    +\delta\mathbb E(f_i-f_i^d)\big]
                  \ \ge -\lambda\,o(1).
 \end{aligned}
$$
The error is uniform in the actions. The auxiliary Bellman map
has contraction factor at most $1-\lambda$ and is increasing,
so its fixed point is at least $v-o(1)$. Send $d\downarrow0$
along the chosen sequence. Since the auxiliary discounted limit
exists, $p^{s,\delta}_i\ge p_i$ for each fixed $\delta$.

## What one absorbing game supplies

For any one fixed auxiliary game apply F from its live state.
There are two possible conclusions, at least one of which holds.

* There are bounded public experiments stopping at a terminal
  or in failure, paying its real terminal reward or the auxiliary
  level $p^{s,\delta}$ respectively. Prescribed failure probability
  and maximal unilateral gain in this stopped payment tend to
  zero.
* There is a finite convex combination of products $q$ at $s$,
  each staying surely live, with mean auxiliary reward $w$,
  such that $w\ge p^{s,\delta}$ and for **each** product used
  $$
       \max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}
       [\mathbf1_{\{t\in Z\}}r_i(t)
                +\mathbf1_{\{t\in S\}}p_i^{s,\delta}]
                   \le w_i\quad(i\in I).                     \tag{5}
  $$

Indeed take approximations at vanishing errors. If prescribed
nonarrival tends to zero, LM's finite tests give the experiments
by truncation at long deadlines with failure at the level.
Otherwise apply the positive-mass part argument in LM at
tolerances tending to zero. The only possible recurrent live
set is the singleton. Its stationary live means are the stage
means under staying products satisfying (5) up to vanishing
errors relative to the representatives there. Take a converging
subsequence of representatives and convex combinations, using
at most $|I|+1$ products by Carathéodory's theorem. Staying and
the weak inequalities are closed. The level bound also follows
directly from (5) by the limiting Bellman equation.

## Transferring experiments

Suppose the first conclusion is available along a subsequence
in (4) at some state $s$. Passing to a fixed state is harmless
by finiteness. Choose one such experiment per index with failure
probability and regret tending to zero. We show that from every
live start the original game admits bounded experiments with
these same vanishing errors, using original failure payment $p$.

Fix one index and a number $\eta>0$. Travel to $s$ from any
live state by choosing at each other state a product from
condition 2 with positive probability of decreasing graph
distance. Prescribed travel time has a geometric tail, since
in a bounded number of steps there is a fixed positive chance
of success from every state. On the first unsupported action
stop at its successor, paying the terminal reward if terminal
and failing otherwise. Stop also in failure on a live timeout.
On an unsupported move by $i$ the expected payment, conditional
on the past and own action before seeing opponents, is at most
$p_i+\eta$.

Simulate one auxiliary action at $s$, keeping the actual terminal
outcome, and on each live continuation travel back to $s$ before
the next simulated action. In the simulated history record a live
return whenever the actual successor is live. Ignore the travel
observations when choosing subsequent simulated actions. At an
auxiliary failure stop in original failure without further travel.
Use initial travel as needed. Truncate the trips so that their
**total** prescribed probability of timeout is at most $\eta$,
possible since this particular experiment has a finite bound.
The resulting original experiment also has a deterministic bound.
Under prescription it agrees with the simulated one except for
timeouts and the failure payment, so its failure probability and
absolute expected payment difference tend to zero when $\eta\to0$
along the sequence.

The reply estimate does not charge an error per trip. At any
simulated history let $V_i$ be the best expected auxiliary
stopped payment from there against the specified opponents.
At **every** live history,
$$
                         V_i\ge p_i^{s,\delta}.                \tag{6}
$$
This follows by backward induction from the limiting Bellman
equation, including on histories of prescribed probability zero.
The original best reply value before any trip or simulated
action is at most its corresponding $V_i$ plus
$$
                c_i=\eta+(p_i-p_i^{s,\delta})_+ .             \tag{7}
$$
Indeed an interruption ends play with expected payment at most
$p_i+\eta\le V_i+c_i$ by (6), and a successful trip preserves
the same bound by induction. Within a trip apply this argument
backwards one stage at a time. Every supported action keeps play
live and the simulated history unchanged. At a simulated stage
each pure action gives the auxiliary successor distribution after
collapsing the live states. The same additive constant therefore
passes backwards through maximization. The failure and terminal
boundary values also satisfy this bound. This proves (7) for
arbitrary history-dependent replacements.

By (4) the upper errors tend to zero. To finish, on original
failure identify the deviator by L's public-history inequality
and append a uniform punishment at accuracy tending to zero.
For prescribed failure probability $\beta$ the unconditional
wrong assignment probability under any replacement is at most
$2(|I|-1)\sqrt\beta$. Thus prescribed errors and reply upper
errors relative to the original stopped mean vanish. For each
experiment take the horizon sufficiently large to absorb its
bounded duration and the common short punishment tails. Pass
to a convergent subsequence of the simulated prescribed means.
All live starts share its limit. No calendar-time estimate on
travel uniform in the index was needed.

## Combining live means

In the remaining case, for all sufficiently late indices the
second conclusion is available at **every** state. Use it with
$w=w(s,\delta)$ and write $m(s,\delta)$ for the corresponding
convex mean of $f(s,a)$. By (3)–(5),
$$
            w=p+\delta(m(s,\delta)-p)\ge p-o(\delta).
$$
Thus $m(s,\delta)\ge p-o(1)$ and $w=p+O(\delta)$ by boundedness
of the fixed $f$. Also every product used satisfies
$$
                   Q_i(s,q)\le p_i+O(\delta).
$$
Indeed in (5) replace the auxiliary level on live successors
by $p_i$, which increases the left side by at most $o(\delta)$
by (4). Here the original common-level assumption is used.

Take limits of the finite lists and weights, again with the
Carathéodory bound and a common subsequence. At each $s$ we
now have a distribution $\nu_s$ on finitely many products $q$
staying live with $Q_i(s,q)\le p_i$ and
$$
                 \mathbb E_{\nu_s} f_i(s,a)\ge p_i .
$$
This averages first over a product choice and then over its
joint actions. Take an invariant probability $\pi$ of the live
chain with these averaged transition rows. Multiplying the last
inequality by $\pi_s$ and summing cancels exactly the differences
in (2). Consequently
$$
              v=\sum_s\pi_s\mathbb E_{\nu_s}g(s,a)\ge p.
$$

The averaging over products is **only** in a calculation of
occupation probabilities. As in LM, use the chosen products as
abstract actions at each state. The finite array
$\pi_s\nu_s(q)$ has mass one and equal inflows and outflows.
Each extreme point of this polytope uses one product per occupied
state on a single recurrent class. Indeed on $k$ occupied states
the supported columns have at most $k-1$ independent balance
equations plus normalization. More than $k$ positive entries
would allow a perturbation of both signs. A stationary mixture
over distinct classes could also be split. Thus $v$ is a finite
convex combination of genuine stationary class means.

Apply the staying construction in L on $S$ with condition 2.
Time-share the classes in long blocks, travel between them,
monitor realized averages and unsupported moves, and punish
after identification on the rare alarm histories. This gives
$v$ from every live start against all behavioral replacements.
The terminal starts are immediate. This proves the theorem.

## A family with arbitrary nesting

Take $n\ge2$ live states arranged in a cycle and at least
two players. Each player has actions Wait, Advance, Risk.
When nobody uses Risk, stay put unless everyone chooses
Advance, in which case move forward by one. With any Risk
terminate with strictly positive probability, otherwise stay
put. Give a sole risk taker a strictly negative conditional
payment. Simultaneous exit payments can have either sign
subject to the Wait condition below.
Give the all-Wait profile live reward zero. At all profiles
without Risk give every player choosing Wait reward zero
and every player choosing Advance a nonpositive reward,
possibly depending on state. With Risk use bounded
stage rewards. At a sole Risk against all Wait use a nonpositive
stage reward for its owner. Require for each player a
nonnegative conditional exit payment and nonnegative stage
reward whenever that player chooses Wait and someone uses Risk.

Always choosing Wait guarantees zero or more. Opponents all
choosing Wait hold a player to zero or less. Thus $P^d=0$
at every live state. All-Advance permits travel at $p=0$.
Each singleton is an end component inside the whole cycle.
For longer strict inclusion chains one can allow any collection
of additional unanimous advance actions, each specifying a
destination at each state, with the same nonpositive reward
and unilateral risk conditions. Taking one action per destination
allows every nonempty subset as an end component. This family
has a direct all-Wait solution, so it checks the hypotheses
and extent of nesting only. The proof of the theorem did not
assume such a profile.

## Why a bound on differences needs attention

Here is a two-player example in which the common levels and
travel conditions hold but (1) fails. It also shows why
simply forcing returns at fixed deadlines can change the
punishment problem by an amount bounded away from zero.

Player two always receives zero. For player one at $s$ the
current reward is zero, the actions are Wait and Try, and the
opponent chooses L or R. The entries give the successor.
$$
 \begin{array}{c|cc}
       &\mathrm L&\mathrm R\\ \hline
  \mathrm{Wait}&s&t\\
  \mathrm{Try}&t&z
 \end{array}
$$
The designated terminal $z$ pays $-1$ to player one. At $t$
player one receives one and can stay there or return to $s$,
regardless of player two. Use the same menus at both states.
The value at $t$ is one. Writing $D=1-P_1^d(s)$, the opponent
equalizes by using R with probability $D/(2+D)$, since the two
successor expectations are $1-D+D\Pr(\mathrm R)$ and
$1-2\Pr(\mathrm R)$. Hence
$$
                  D^2+dD=2d.
$$
The spread has order $\sqrt d$, although the limiting level
is one at both states. Wait against R and the return action
at $t$ give travel.

Now send every live successor back to $s$ at the end of each
block of $N$ stages, for fixed $N$. From $s$ the limiting
level is zero. Wait guarantees at least zero. To bound the
level above, fix $0<q<1$ and play R with probability $q$
at each visit to $s$. Across the entire game the expected
number of Try actions is at most $1/q$ since each risks
permanent termination with probability $q$. Visits to $t$
attributable to Try therefore contribute at most $dN/q$
to the normalized discounted reward. Visits caused by
Wait against R contribute at most $Nq$, by charging at
most $N$ stages to each such event with the discount weight
of its initiating date. Terminal payments can only lower
the upper bound. First send $d\downarrow0$, then $q\downarrow0$.
This calculation concerns the forced-return construction.
The original game itself is solvable, for example by reaching
$t$ and staying there.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All games used in the proof retain the actual menus at the
states in question. The argument is ordinary mathematics only.

**Next question.** Can one group states with different orders
of discounted variation into longer tests so that the live
means still telescope, without imposing (1) or (4)?
