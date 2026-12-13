# Stopping at live states in a smallest counterexample

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Suppose a finite stochastic game fails to have a uniform
equilibrium payoff. Minimize the number of live states in such
a game. What happens if we turn an arbitrary nonempty proper
subset of those states into terminals?

We prove that there is a common vector $y$ such that, for all
common temporary payments in a relative neighborhood of $y$,
**every** sufficiently accurate solution of **every** such
smaller game must reach the temporary terminals with probability
approaching one. At $y$ all live states minimize their respective
smoothed costs at the same height. The corresponding usable
products for travel connect *all* live states. No bounded return
time under arbitrary play is assumed.

## Conventions and minimality

Fix the finite nonempty player set. Actions at each state are
finite and nonempty. One may fix the same menus across states
from the start. All reductions preserve that restriction.
Conditional on the public history of states and realized actions
the players randomize independently. A joint action $a$ at $s$
pays a vector $g(s,a)$ and determines a probability law for the
successor. A designated terminal $z$ pays $r(z)$ forever with
a self-loop. There is no extra signal. Write $S$ for the live
states and $Z$ for the designated terminals, and bound absolute
stage rewards by $M\ge1$.

A solution from a state is a fixed vector $v$ such that, for
each $\epsilon>0$, there are a profile and a threshold giving
expected average payoffs within $\epsilon$ of $v$ in sup norm
and gain at most $\epsilon$ to every unilateral behavioral
replacement, simultaneously at all horizons above the threshold.
Call a profile with this property for one $\epsilon$ and one
vector an approximation at error $\epsilon$.

Use the following ordinary proofs.

* [L, live payoffs](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  supplies the independent-opponent discounted minmax limits
  $P_i(s)$, uniform punishments and the identification inequality
  on countable disjoint public histories.
* [LM, long-run means](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  gives a live solution if arbitrarily accurate approximations
  have nonarrival probability bounded away from zero.
* [R, nested components](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
  supplies the finite experiment cost, smoothing and travel
  arguments. We use the present signed payments and levels $P$
  throughout.

Suppose $|S|$ is least among games failing at some start.
Every live state then fails individually. Indeed one could
otherwise make a solved state terminal at its solution, solve
the smaller game and reset on the first hit as in L. At a hit
with $k$ stages remaining, accuracy $\epsilon$ and continuation
threshold $N$ cost at most $2\epsilon k+2MN$ in the upper bound
on deviating totals, and at most the same in absolute prescribed
error. In particular there is a **common positive error** below
which no original live state admits an approximation, even at
a freely chosen vector. Otherwise use finiteness and take a
converging subsequence of bounded targets. L's exposed-level
theorem also implies $Z\ne\varnothing$.

## Cutting the game

Keep a nonempty proper subset $B\subset S$ live. Stop at the first
exit from $B$, paying $r(z)$ at $z\in Z$ and $u_t$ at the new
terminals $t\in S\setminus B$. That is, the stop state pays
this vector perpetually beginning at its first stage. Take
$u_t$ in $[-M-1,M+1]^I$. Put
$$
  d_i=\max_{t\in S\setminus B}(P_i(t)-u_{t,i})_+,\qquad
  d=\max_i d_i.
$$
Use $P'$ for the levels of this cut game. At every $s\in B$,
$$
                   P'_i(s)\ge P_i(s)-d_i.                   \tag{1}
$$
Indeed at fixed discount weight $\lambda$ the original
discounted Bellman equations restricted to $B$ have boundary
values $P^\lambda_i(t)$ at new terminals. Replacing these by
$u_{t,i}$ loses at most the largest positive deficit at that
discount. This follows by monotonicity and contraction, since
subtracting the deficit everywhere gives a subsolution. Pass
to the limit.

**Lemma.** For some $\xi_0>0$, whenever $d\le\xi_0$, no cut game
has a solution from any remaining live state implemented at
errors tending to zero with probability of ever leaving $B$
tending to zero.

Suppose otherwise. Use a sequence with $d\to0$, choosing the
implementations with errors and exit probabilities tending to
zero. Transfer them to the original game up to exit. Identify
a deviator on the countable set of first exits, of prescribed
mass at most $\alpha\to0$, and punish at vanishing accuracy
$\eta$ starting at any new terminal, keeping real terminal
payments unchanged. The prescribed average changes by at most
$2(M+1)\alpha$. Under any replacement by $i$ the unconditional
probability of a wrong assignment at exit is at most
$2(|I|-1)\sqrt\alpha$. At correct assignments with $k$ stages
remaining the upper error in totals over the cut payment is
at most
$$
                   (d+\eta)k+2(M+1)N
$$
for the maximum punishment threshold $N$ over players and
states. The thresholds may grow along the sequence. For each
approximation take the original horizon sufficiently large
compared with its $N$. This contradicts the common positive
error. The proof uses no bound on the time of arrival.

Fix $0<\xi<\min(1,\xi_0)$ and write
$$
               K_s=\prod_i[P_i(s)-\xi,M+1]\quad(s\in S).
$$
In the rest of the proof take $u_t\in K_t$. The cut game has
a solution from **each** $s\in B$ by minimality. For fixed cut
data every sequence of approximations at errors tending to zero
has nonarrival probability tending to zero, by LM and the lemma.
This applies also to varying targets.

### Terminal laws

Here is the exact finite object we need from these solutions.
Use bounded public experiments starting at $s\in B$, stopped
on first exit or in failure while still in $B$. Record only
the cut payments on exit and $P'$ on failure. Let $R'$ denote
the random payment. A **law** $\mu$ from $s$ is a probability
on the exit states obtained as a limit of prescribed exit
subprobabilities in such experiments with
$$
 \Pr(\text{failure})\to0,\qquad
 \sup_{\tau_i}\mathbb E_{i,\tau_i} R'_i-\mathbb E R'_i\to0
                    \quad(i\in I).                           \tag{2}
$$
There is at least one law from each $s\in B$. Indeed take
approximations and truncate at deadlines with prescribed failure
probabilities tending to zero. The finite tests of LM with
the level payment at every stop give the cap by the prescribed
long-run mean plus the approximation error. The prescribed
stopped payment differs from the mean by at most $2(M+1)$
times failure probability. Use compactness to pass to a limit.
Consequently for **any** sequence of approximations in this
fixed game with errors tending to zero, each subsequential
limit of prescribed first-exit laws is a law as in (2).

Write $u_z=r(z)$ for $z\in Z$. Every law has mean
$w=\sum_t\mu_t u_t$ satisfying
$$
                 w_i\ge P'_i(s)\ge P_i(s)-d_i.                \tag{3}
$$
Against the prescribed opponents a player can secure at least
$P'_i(s)$ in each bounded experiment. At each history choose
an action maximizing expected successor level. This makes the
level a submartingale by the limiting Bellman equation. Use
bounded stopping and (2). In particular $w\in K_s$.

## Transport of the smoothed costs

For $v\ge P(s)$ let $A_s(v)$ be R's infimum of
$$
        \Pr(\text{failure})+\sum_i(v_i-\mathbb E R_i)
$$
over bounded public experiments in the **original** game
stopping on real arrival or failure with real terminal reward
or original $P$ respectively, with $\mathbb E_{i,\tau_i}R_i
\le v_i$ for every player and replacement. All costs are
bounded below by one positive constant across all live starts.
Otherwise append punishments with identification as in R,
using L's uniform long-horizon bounds and absorbing the bounded
prefix and short punishment tails in the threshold.

Take a common smooth probability density compactly supported
in $(2\xi,3\xi)^I$ for a translation $h$ and a small positive
tilt $b$. Define
$$
 H_s(x)=\mathbb E_h A_s(x+h)+b\cdot x,\qquad
 H_z(r(z))=\mathbb E_h\sum_i h_i+b\cdot r(z).
$$
As in R the live functions are smooth on neighborhoods of the
boxes, since the costs are Borel and locally bounded. Immediate
failure gives the local upper bounds and the infimum is over
countably many duration bounds with compact decision spaces.
Take $\xi$ small enough and then $b$ small enough that
$$
           e=\max_{z\in Z} H_z(r(z)) < \min_{s\in S}\min_{K_s}H_s .
$$
Choose $b$ generically so all box minima are unique and equal
minimum heights imply identical minimizing vectors. R's argument
applies Rademacher's theorem to the minimum functions of $b$
and their pairwise minima. At differentiability every attaining
vector equals the gradient. No minimizing coordinate exceeds $M$
since above $M$ the translated cap in that coordinate is
redundant and the linear cost strictly increases.

**Averaging.** Every law in (2) satisfies
$$
                      H_s(w)\le\sum_t\mu_t H_t(u_t).          \tag{4}
$$
Fix $h$. Use the experiment in (2), declaring its failures
original failures and appending near-optimal original experiments
at $u_t+h$ on new terminals. Under every replacement the new
expected payment increases by at most $h_i$ above its upper
bound in the cut experiment. Indeed $P_i\le P'_i+\xi$ on
failure, on real arrival nothing changes, and on each new
terminal the increase in the cap is $h_i$. Thus a feasible cap
is $w+h+\delta_n\mathbf1$ where $\delta_n\downarrow0$ covers
both the errors of (2) and convergence of the prescribed means.
For this cap the original cost is at most
$$
 \sum_{t\in S\setminus B} \mu^n_t A_t(u_t+h)
     + \sum_{z\in Z}\mu^n_z\sum_i h_i + o(1),
$$
where $\mu^n$ is the prescribed exit subprobability. This follows
by subtracting the prescribed payments branch by branch. The
failure branch costs a bounded amount times its vanishing mass.
The errors can be taken uniformly in $h$ by choosing continuation
costs within $1/n$ of their infima. This is a pointwise inequality
and only the cost functions are integrated. Integrate first,
then let $n\to\infty$ by continuity of the convolution, and add
the tilt using the mean identity. This proves (4).

## A common minimum and forced returns

Suppose $|S|\ge2$. Put $K=\bigcap_{s\in S}K_s$.

**Theorem.** All live minima have the same height $m$ and the
same minimizing vector $y\in K$. There is a relative neighborhood
$U$ of $y$ in $K$ with the following properties.

1. All $H_s$ agree throughout $U$.
2. For any nonempty proper $B\subset S$ and $x\in U$, assign
   $u_t=x$ to every new terminal. From any $s\in B$, **every**
   law in (2) puts mass one on $S\setminus B$. In particular
   all solutions in this cut game from $B$ pay $x$, and along
   any sequence of approximations there with errors tending to
   zero the prescribed probability of reaching a new terminal
   tends to one.
3. For each $i$, either $y_i>\max_s P_i(s)$ over live states
   or $P_i(s)$ is constant over them. In the latter case,
   writing the constant as $p_i$, whenever $x_i\le p_i$ in
   part 2, the cut level $P'_i(s)$ equals $x_i$ throughout $B$.

**Proof.** Let $m$ be the highest live minimum and $D$ the
live states attaining it. If $D$ is proper, take $B=D$ and
assign each new terminal its own minimizing vector. Every
destination now has height strictly below $m$. Existence of
a law and (3)–(4) contradict minimality on any $K_s$ for
$s\in D$. Thus $D=S$ and genericity gives common $y$.
Every law with new payments $y$ has zero real terminal mass by
(4). In particular when only $t$ is made terminal,
$$
           y_i\ge P_i(s)-(P_i(t)-y_i)_+\quad(s\ne t)         \tag{5}
$$
by (3). If $y_i<\max_s P_i(s)$, take a maximizing $s$ and
vary $t$. The levels in this coordinate must be constant.

Write $J$ for the coordinates on the lower faces of $K$ at
$y$. By (5) they are on the lower faces at **every** state.
In particular for each $s$ the partial derivatives of $H_s$
at $y$ are nonnegative on $J$ and zero off $J$, since
$y_i\le M$. For $x\in K$ close to $y$, (3) gives
$$
                w_i\ge P'_i(s)\ge x_i\qquad(i\in J)           \tag{6}
$$
for every cut with all new payments $x$, because $x_i<p_i$.

For such $x$ choose $t$ minimizing $H_t(x)$ among live states.
First make just $t$ terminal. Fix $s\ne t$ and take any law.
If its mass $q$ on real terminals is positive, write $G$ for
the conditional mean there. We have $w=x+q(G-x)$ and
$$
 m\le H_s(w)\le (1-q)H_t(x)+qe
                 \le H_s(x)-q(m-e).                         \tag{7}
$$
As $x\to y$ this forces $q\to0$. But $G_i\ge x_i$ for $i\in J$
by (6), whence $DH_s(y)[G-x]\ge0$. Integrating the derivative
along the segment from $x$ to $w$ gives
$$
                  H_s(w)\ge H_s(x)-o(1)q.
$$
The estimate is uniform since the vectors are bounded, there
are finitely many states and the whole segment tends to $y$.
This contradicts (7) along any sequence $x\to y$ with $q>0$.
Thus near $y$ all such laws have $q=0$, and (4) gives
$H_s(x)\le H_t(x)$. By the choice of $t$, all heights agree.

Now for *every* choice of $B$, (7) holds using the common
height in place of $H_t(x)$. The same proof gives $q=0$
on a possibly smaller relative neighborhood. The assertion
about approximations follows from the terminal law construction.
Their prescribed means approach $x$ by eventual arrival at
the new terminals with probability tending to one.

Finally (5) holds with any $x$ in this neighborhood in place
of $y$. If $y_i=\max_s P_i(s)$ we may lower this coordinate
slightly within $K$, proving constancy also in this case.
When $P_i$ is constant and $x_i\le p_i$, combine (3) with
$w=x$. This proves the theorem.

**Uniformity in the price.** On shrinking $U$ to have compact
closure in the preceding neighborhood, the convergence in part 2
is uniform in $x$, the cut and the remaining start as approximation
errors vanish. Otherwise pass to a fixed cut and start and a
sequence of prices converging to a price in that neighborhood.
Keeping the same strategies at the limit price leaves all play
laws unchanged and alters expected average payoffs under any
profile by at most the price distance in sup norm, for every
horizon. The new regrets therefore still vanish. This contradicts
part 2 at the limit price. This gives no common arrival deadline.

This proof also controls ordinary one-stage Nash products at
**every** live state near $y$. Pay $x$ on every live successor,
including the present state, and $r(z)$ at real terminals.
Every equilibrium stays live surely. In fact the one-stage
averaging inequality (2) of R holds with the present levels by
the limiting Bellman equation and the same cap calculation as
(4). It gives (7), and for $i\in J$ replacing the live levels
$p_i$ by $x_i$ costs at most $p_i-x_i$, giving (6). The same
argument therefore applies after shrinking $U$.

## Travel between every pair of live states

For a product $a$ at $s$ use
$$
  Q_i(s,a)=\max_{\alpha_i}\mathbb E_{\alpha_i,a_{-i}}P_i(s')
$$
with the original levels. For $x\in U$ and any $\eta>0$ the
union of the transitions of products satisfying
$$
  \Pr(s'\in S)=1,\qquad Q_i(s,a)\le x_i+\xi+\eta\quad(i\in I)
                                                               \tag{8}
$$
connects $S$ strongly. One can additionally require
$$
 \mathbb E_{\alpha_i,a_{-i}}
     [\mathbf1_{\{s'\in Z\}}(r_i(s')-x_i)]\le\eta             \tag{9}
$$
for every $\alpha_i$ and every $i$ with $P_i$ constant on $S$
and $x_i\le p_i$. Here the integrand is understood to be zero
on live successors.

Suppose a nonempty proper $C\subset S$ has no outgoing edge
under these conditions. Fix $t\in S\setminus C$ and make
only $t$ terminal at $x$. From a state of $C$ take experiments
in (2) approaching a law. Their payment converges in probability
to $x$ by the theorem. For player $i$ at an unstopped history
write $Q'_i$ for $Q_i$ using the cut levels. With prescribed
probability tending to one,
$$
                       Q'_i\le x_i+\eta/2
$$
for all players at all unstopped dates. Indeed follow the
prescription until the first violation for that player, then
take the maximizing action and guarantee the expected successor
level thereafter by the submartingale strategy of (3).
On histories not reaching a violation the payment remains
unchanged. Thus the gain is at least $\eta/2$ times the
prescribed violation probability minus $\mathbb E|R'_i-x_i|$,
which tends to zero in its error term. Apply (2) and a union
bound. Before a violation the products satisfy the inequalities
of (8) and (9) with $\eta/2$ in place of $\eta$, by (1) and
part 3 of the theorem. They may still have a positive chance
of a real terminal.

There is a finite constant $L_0$ such that at every $s\in C$
and product satisfying these tighter inequalities,
$$
       \Pr(s'\in S\setminus C)\le L_0\Pr(s'\in Z).             \tag{10}
$$
Otherwise pass to a fixed $s$ and converging products $a^n\to a$
with positive left side and right-hand probability negligible
relative to it. A fixed pure profile $u$ leading into
$S\setminus C$ with positive probability contributes a fixed
positive fraction of the left side along a subsequence. Replace
any subset of its entries by actions in the respective supports
of $a$. Each resulting profile has probability under $a^n$ at
least a fixed positive constant times that of $u$, by independence.
None can lead to a real terminal with positive probability.
Mixing each entry of $u$ into the corresponding marginal of
$a$ with small positive probability therefore stays live surely.
It also gives the required outgoing edge and meets the looser
inequalities by continuity. This contradiction proves (10).

Sum (10) until the first violation, stop or departure from $C$,
including the stage causing a departure but excluding any
violating stage. The probability of entering $S\setminus C$
before a violation or failure is bounded by $L_0$ times the
vanishing real terminal probability. Yet $t$ must be reached
with probability tending to one. This proves the claim.

In particular use $\eta<\xi/2$ at $y$. These are products
usable in the sense of R. For each destination choose at every
other state one product with positive probability of decreasing
distance. Prescribed travel has a geometric tail. Stop on the
first unsupported move or a long timeout and pay original
levels then. Every unilateral replacement has expected payment
at most its coordinate of $y+h$ when successful travel is priced
at $y+h$, by the strict slack in (8). Hence R's travel and
monitored exit arguments apply throughout the live set at $y$.
The same products even permit travel for every higher vector
in $K$, and slightly below $y$ within the boxes.

## Checks and scope

* With just two live states, (5) applied in both directions
  forbids a coordinate below the larger of two different
  levels, even if the two states have different maximizing
  players. There is no claim that the full level vectors
  must coincide.
* At a single live state there is no proper nonempty cut.
  The averaging and one-stage arguments at the box minimum
  still apply directly. The [nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
  already excludes this case.
* A limit of products can lose precisely the edge needed
  for travel. For example a choice to move with probability
  $1/n$ and otherwise wait can reach its destination with
  high probability in $n^2$ steps. Inequality (10) retains
  the edge using the strict tolerance difference. No exact
  zero-tolerance communication is asserted.
* The neighborhood and height comparison pertain to a fixed
  smoothing. There is no duration bound uniform over smoothing
  parameters and no return assertion against arbitrary replies.
  The convergence statements concern eventual arrival under
  prescription, including for history-dependent profiles.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary reduction of the class of possible
counterexamples. It does not yet exclude all nested games.

**Next question.** Can the exact cut levels in part 3 replace
the bounded return time used to protect low coordinates against
a simultaneous exit?
