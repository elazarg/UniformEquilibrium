# Finite continuation values and exit graphs

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Suppose uniform approximations reach a terminal with probability
tending to one. How much memory do they need on typical histories?
We prove that concentration of the continuation payoffs near
a fixed finite set suffices for a finite description. No bound
is imposed on the number of visits or the way in which play
depends on the public history. The result also goes in reverse.

The description allows free mixtures of several kinds of rare
departures from a region. Only a departure requiring a single
switch has a constraint on the mover's own conditional payoff.
One can implement the mixtures without any public lottery.
The finite memory bound concerns play **before** the monitoring
and punishment construction. In particular there is no memory
restriction on deviations.

## Setting

There are finite nonempty player, state and action sets, public
states and realized actions, simultaneous independent behavioral
choices given public history and no extra signals. At state $s$
a pure profile $a$ pays a signed vector $g(s,a)$ and gives the
next state $t$ law $K_s(a)$. Designate as terminals $Z$ some
fixed-payment self-loops, paying $r(z)$ forever. The other
states $S$ are live. Write $I$ for the players and $M\ge1$ for
an absolute reward bound. Fix a live start $o$.

A uniform approximation at $v$ of error $\epsilon$ is a profile
$\sigma$ with a threshold $N$ such that
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for every $T\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. Payoffs are expected averages of the
first $T$ rewards. A solution is a fixed $v$ admitting such
approximations for all $\epsilon>0$.

Use [V, action variance](CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
and its references. Recall
$$
  P_i(s)=\lim_{d\downarrow0}P_i^d(s),\qquad
  P_i^d(s)=\min_{x_{-i}}\max_{\alpha_i}
          \mathbb E_{\alpha_i,x_{-i}}
          [d g_i+(1-d)P_i^d(t)],\qquad
  Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}} P_i(t),
$$
where the opponents act independently. Extend $P$ by $r$ on
terminals. At a positive public history $h$ before the next
stage let $V(h)$ be the conditional expectation of the eventual
terminal payment, using **zero on nonarrival**. Write $q(h)$
for the product played there and $h'$ for the next history.

Fix a nonempty finite set $W\subset[-M,M]^I$. Say that the
prescriptions concentrate on $W$ if
$$
      \sup_{h\text{ visited before arrival}}
                \operatorname{dist}_\infty(V(h),W)
                         \longrightarrow0
                   \quad\text{in probability}.                \tag{1}
$$
This controls a maximum along a random play, even when the
arrival time grows arbitrarily fast.

## The finite description

Use a subset of $S\times W$ as modes, including $(o,v)$.
Group them into regions $C$, each with a single common vector
$w_C$. Different regions may carry the same vector.
Write $w$ on modes for this assignment and use $w(z)=r(z)$.
At a mode $(s,w_C)$ we may specify a product $q$ and a map
$d$ from observed pairs $(a,t)$ to modes at state $t$ or to
$t$ itself if terminal. The map need only be specified on
the positive outcomes of the products used in that instruction.
We write $w'$ for $w(d(a,t))$. A departure is $d(a,t)\notin C$.

**Travel.** For every $\eta>0$, at modes in $C$ take the union
of the edges possible with products and maps staying in $C$
surely and satisfying
$$
                        Q(s,q)\le w_C+\eta\mathbf1 .
$$
This graph must connect $C$ strongly. At a singleton no
travel is necessary.

**Departures.** Each region uses one of the following rules.

1. At one mode use a product and map with positive departure
   probability, $Q(s,q)\le w_C$ and
   $$
              \mathbb E[w'_i\mid a_i]=w_{C,i}               \tag{2}
   $$
   for every player and every action of positive marginal
   probability. Take as outgoing law the law of the destination
   conditional on departure.
2. Use a list of at most $|I|+2$ trials with positive weights
   $\lambda_e$ summing to one. Each trial $e$ specifies a mode,
   a product $q$ with $Q(s,q)\le w_C$, a nonempty set $B_e$ of
   players, one pure action outside the respective support for
   each of those players, and a map $d$. Allow any subset of
   $B_e$ to switch to the specified actions, the others using
   their original marginals. Use the **same** map in all these
   cases. Every proper subset, including the empty one, stays
   in $C$ surely. The full switch gives departure probability
   $p_e>0$, with conditional destination law $\mu_e$.
   Require
   $$
             \mathbb E_{\mu_e} w_i=w_{C,i}
                         \quad\text{if } B_e=\{i\}.            \tag{3}
   $$
   The outgoing law is $\mu_C=\sum_e\lambda_e\mu_e$.

In either case write $\mu_C$ for the outgoing law and require
$$
                     w_C=\mathbb E_{\mu_C} w.                 \tag{4}
$$
In the first case this follows from (2) since all internal
destinations have the same value. Draw the positive edges of
these laws from regions to regions and terminals. Require that
**every region can reach a terminal**. All conditions concern
only the game, finitely many real numbers and finite choices.
Even travel can be tested using finitely many edge tests with
arbitrarily small slack, since the graphs are nested as slack
decreases.

## Theorem

For fixed $v,W$ the following are equivalent.

* There are uniform approximations at $v$ of errors tending
  to zero with nonarrival probability tending to zero and
  concentration (1).
* There is a finite description as above.

In fact, whenever the description exists, there are reference
prescriptions terminating almost surely with **uniformly bounded
public memory** and concentrating on $W$, whose expected terminal
vectors converge to $v$. Uniform approximations as in the first
assertion can be obtained at vanishing total variation distance
from the respective reference laws of play through termination.
These laws record the complete public history through first
arrival, with a single extra outcome for nonarrival. Bounded
public memory means a bounded number of modes including the
current state, a prescribed product in each mode and deterministic
updates on the observed action profile and successor.

Consequently, allowing **some** finite $W$, the two assertions
are also equivalent to existence of almost surely terminating
reference prescriptions with uniformly bounded public memory
admitting such approximations at $v$ in total variation, with
no concentration assumption. The number of modes after adding
monitoring, deadlines and punishments need not be bounded.

## From the graph to play

Take $\eta,\tau>0$ tending to zero. To reach a chosen mode in
a region, use one travel instruction at each other mode giving
a positive chance of reducing graph distance to the target.
This works almost surely with a geometric tail at each fixed
accuracy, by taking blocks of length at least the number of
modes. No uniform bound on this time is needed.

In a region of the first kind travel to the given mode and
run the product. On internal outcomes repeat, starting travel
at the resulting mode. This realizes $\mu_C$ exactly. In a
region of the second kind run through the list cyclically,
traveling before each trial. During trial $e$ each designated
player independently switches with probability
$$
                   b_e=(\tau\lambda_e/p_e)^{1/|B_e|},
$$
using the original marginal otherwise. Take $\tau$ small
enough that these are below one. Advance the list on every
internal outcome. Conditional on reaching this trial the
departure probability is exactly $\tau\lambda_e$ with law
$\mu_e$ on departure. In each region start the list afresh
on entry. The only extra memory needed is the list position.
All instructions off the prescribed support may be completed
arbitrarily.

From any starting position the probability of leaving during
one full cycle is $\tau+O(\tau^2)$. The probability of leaving
at $e$ in that cycle is $\tau\lambda_e+O(\tau^2)$. Repetition
therefore gives eventual departure almost surely with law
converging to $\mu_C$, uniformly in the entry mode and position.
All positive edges remain possible. The finite chain on regions
at successive departures terminates almost surely. Its matrix
on live regions converges to a transient matrix by the path
condition. By continuity of the inverse of identity minus
that matrix, the expected terminal vectors converge to the
unique solution of (4), with terminal boundary $r$. This holds
uniformly also from intermediate memory positions by the same
first-departure calculation.

Thus $Q(s,q(h))\le V(h)+o(1)\mathbf1$ throughout the prescribed
histories, by continuity, travel and $b_e\to0$. Furthermore
$$
 D_i(h,a_i)=\mathbb E[V_i(h')\mid h,a_i]-V_i(h)=o(1)            \tag{5}
$$
uniformly for all supported actions, **including** the rare
ones. Travel stays inside. The first rule uses (2). In the
second rule a usual action stays inside in the limit, as does
a single switch from any group of size at least two. A switch
by the sole designated player uses (3), with all nondeparting
outcomes still priced at $w_C$.

As in V after its (5), if there are $L$ memory modes then
$$
             \mathbb E\sum_h |D_i(h,a_i)|\le 2ML
$$
where sums along play use each visited history and its realized
action. Indeed the terminal mean martingale has constant value
$c$ at a fixed mode. The submartingale $|V_i-c|$ has expected
increment on visits to this mode equal to the expected absolute
increment of $V_i$ there. Telescoping bounds the contribution
by $2M$. Sum over modes and apply conditional Jensen. Together
with (5) this proves
$$
                     A_i=\mathbb E\sum_h D_i(h,a_i)^2\to0 .    \tag{6}
$$

Apply V, Theorem 2. Its construction follows the prescription
until a public alarm or deadline with vanishing probability of
interrupting it before arrival. At any live history before such
an interruption the conditional terminal expectations under the
two profiles differ by at most $2M$ times the conditional chance
of interruption. By the martingale maximal inequality the latter
is uniformly small along play with probability tending to one.
This proves (1) for the approximations too.

The same reasoning proves the last assertion of the theorem.
For arbitrary reference prescriptions with bounded memory and
approximations at vanishing distance, the reference terminal
means converge to $v$ by the distance bound and vanishing
nonarrival of the approximations. Indeed their expected averages
at large horizons differ from the approximating terminal means
by at most $M$ times nonarrival in the limit superior, by bounded
convergence on arrival. Pass to a subsequence on which each
reachable reference mode's terminal mean has a limit, first
fixing the finite set of reachable modes. These limits give
a finite $W$. By necessity in V, Theorem 2, the reference laws
pass its tests, so its construction gives approximations as
in the preceding paragraph.

## From arbitrary approximations to the graph

Take the sequence in the first assertion. We first show
that (6) holds and that for each $b>0$
$$
              \Pr\{\exists h,i:\ Q_i(s,q(h))>V_i(h)+b\}
                                \longrightarrow0.              \tag{7}
$$
By necessity in V, Theorem 1, these properties hold with its
generalized mean in place of $V$. The difference is a martingale
bounded in absolute value by $M$ times the conditional probability
of nonarrival, by bounded convergence on arrival. Its maximal
absolute value tends to zero in probability, and its second
moment is bounded at every date by $M^2$ times the original
nonarrival probability. Orthogonality of increments and
conditional Jensen bound the expected sum of squares of its
own-action conditional increments by the same quantity. This
proves (6) and (7). Also $V$ at the start converges to $v$.

### Stop on rare events before counting visits

Choose $\epsilon_n\downarrow0$ sufficiently slowly at index $n$.
At each live history mark it bad if (1)'s distance exceeds
$\epsilon_n$ there or some level inequality of (7) fails at
$b=\epsilon_n$. Also mark the outcome of an action draw if
$|D_i(h,a_i)|>\epsilon_n$ for some player. The probability of
ever seeing a mark tends to zero by (1), (6) and (7), using
$\sum_i A_i/\epsilon_n^2$ for the action marks. Take finite
deadlines with probability tending to zero of still being
live then. Stop with a cemetery symbol on the first mark or
live deadline. For an action mark do this even on a terminal
transition. Every remaining live history has a label $(s,w)$
using a nearest vector in $W$.

Pass to a subsequence so every label's hit probability has
a limit. Keep just labels with positive limiting probability
of a hit. Stop at the cemetery on reaching any discarded label,
at additional cost $o(1)$ in probability by finiteness. Every
retained label still has positive limiting hit probability.
The initial label is eventually $(o,v)$ since $W$ is finite.
All probabilities and values used to define marks and labels
are those of the original profiles.

Record a transition to the cemetery on any such stop. Pass
to a subsequence so all expected counts of edges between
labels and to terminals have limits in $[0,\infty]$. The
total expected count to the cemetery is $o(1)$. Call an edge
divergent if its count tends to infinity. Only live labels
can be joined by divergent edges, and their vectors must
agree. Indeed $V$ is a bounded martingale and different vectors
in the fixed finite set are a positive distance apart. Edges
between different vectors thus have bounded count by the
expected sum of squared increments.

For any set of labels the difference of expected counts out
and in is bounded by one. Thus each divergent edge is on a
cycle of divergent edges. Otherwise the set reachable from
its head by such edges, including the head itself, has a
divergent incoming edge and none outgoing. Use the strongly
connected components of divergent edges as regions, including
isolated singletons. All crossing counts have finite limits.
For every nonempty union of regions the total limiting count
out is strictly positive. Indeed after a hit the process must
leave by the deadline, and cemetery stops have vanishing
probability. It follows that on the graph of positive limiting
crossing counts each region has a path to a terminal.

### Travel along a divergent edge

At a live history of the stopped tree the product is $q(h)$
and the successor map $d_h$ records the next label, terminal
or cemetery. On zero-probability outcomes put the cemetery
for definiteness. Maps range over a finite set. For a divergent
edge, restrict to histories contributing to it through one
fixed map and one pure profile $a$ with divergent expected
occurrences, passing to a subsequence. We may restrict further
to products tending uniformly to a single product $q$ while
keeping divergent occurrences. For example normalize the
occurrence weights to probabilities on the compact product
space, pass to a weak limit and use shrinking neighborhoods
of a point in its support sufficiently slowly.

Every hybrid of $a$ with entries of the supports of $q$ still
has divergent expected count at these histories. For each
replaced factor its probability is bounded below while the
original was at most one. By the fixed map every positive
transition from any such hybrid stays inside the region.
Also $Q(s,q)\le w_C$ by the history tests. Mixing the entries
of $a$ into the corresponding marginals of $q$ independently
with small positive probabilities supplies the edge with
arbitrarily small slack. This proves travel.

### The law leaving a region

For each region $C$ let $L_C>0$ be its total limiting outgoing
count, and let $\nu_C$ be its normalized limiting law on
outside labels and terminals. Then
$$
                         \mathbb E_{\nu_C}w=w_C .              \tag{8}
$$
Indeed sum the increments of $V$ on steps begun inside $C$.
The sum has expectation zero by finite stopping. Telescope
on each consecutive stretch in $C$. Each entrance value is
within $\epsilon_n$ of $w_C$, and each noncemetery departure
ends within $\epsilon_n$ of its destination price. The expected
number of stretches is bounded since each ends with a crossing.
The contribution involving the cemetery vanishes by boundedness.
This proves (8). No error per internal step is being summed.

We need to retain a positive edge from $C$ to some fixed
destination $b$ one step closer to a terminal in the graph of
positive limiting counts. Here $b$ can be a particular outside
label or terminal. We first express $\nu_C$ as a finite mixture
of limits of **individual history** departure laws. For each
history $h$ in $C$ let $\rho_h$ be the conditional probability
of leaving $C$ in one step, including cemetery, and $k_h$ the
conditional cemetery probability. Weight histories with
$\rho_h>0$ by their reach probability times $\rho_h$. The
total tends to $L_C$. Discard histories with $k_h/\rho_h$
exceeding a threshold tending to zero sufficiently slowly.
The discarded weight tends to zero since the weighted sum
of these ratios is $o(1)$. The normalized mixture of the
remaining conditional departure laws converges to $\nu_C$.

At each index use Carathéodory's theorem in the finite
destination simplex to keep a bounded number of histories
with exactly that normalized mixture. Pass to subsequences
so their weights and conditional departure laws converge.
For each positive limiting weight fix the source mode and map
along the subsequence and take the limit $q$ of the products.
In all cases $Q(s,q)\le w_C$. We analyze a single selected
sequence, writing $q_n,\rho_n,k_n$ for its data.

**Positive departure probability in the limit.** If
$\lim\rho_n>0$, the map under $q$ never gives the cemetery
and the limiting departure law is the one under $q$.
Every action in a limiting marginal support satisfies (2).
Indeed the action would force a cemetery mark if its increment
exceeded $\epsilon_n$ in absolute value. Its probability is
bounded below. Conditional on it the next values can therefore
be replaced in the limit by the assigned vectors, using
$k_n\to0$ and the history tests. This gives a rule of the
first kind. In particular its law has mean $w_C$.

**Vanishing departure probability.** Otherwise $q$ stays in
$C$ surely. Group pure profiles by the players choosing actions
outside the respective supports of $q$, recording the particular
outside actions. Pass to limits of the groups' conditional
weights given departure. For a group of positive limiting
weight let $B$ be its switch set. Given the group the others
use their marginals conditioned on the limiting supports,
converging to the corresponding marginals of $q$. The probability
of departure given the group is bounded below. Indeed a pure
profile in the group has a departing outcome, and each profile
in the group has conditional probability bounded below. No
such outcome can be cemetery since $k_n/\rho_n\to0$.
Thus $B$ is nonempty and the limiting law for this group
on departure is the law of the full switch in a trial.

Every proper subset of $B$ stays in $C$ surely against $q$
with the same map. Otherwise its group gives a positive
departure probability conditional on the group for large $n$.
The ratio of its occurrence probability to that of the full
group tends to infinity, since each restored entry replaces
a vanishing probability by support mass tending to one.
This contradicts the positive conditional weight of the
full group on departure. This argument also excludes cemetery
outcomes for all partial switches.

If $B=\{i\}$, the probability of the specified action of $i$
is at least a fixed positive multiple of $\rho_n$. Hence its
increment cannot exceed $\epsilon_n$ in absolute value, by
the action mark and $k_n=o(\rho_n)$. Conditional on this action
the cemetery probability vanishes. Taking limits as in the
positive departure case gives expected next coordinate $w_{C,i}$
conditional on the switch. The internal outcomes already have
that coordinate, so (3) follows.

### Keep only what is needed for a path

We have expressed $\nu_C$ as a mixture of first-kind laws
and individual trial laws. If some first-kind law in the
mixture gives $b$ positive probability, use it alone. Otherwise
the trials have positive total weight. Renormalize them after
discarding the first-kind laws. Their mean is still $w_C$
by (8) since each discarded law has that mean, and the mass
at $b$ is positive. Apply Carathéodory in $\mathbb R^{|I|+1}$
to the pairs
$$
                        (\mathbb E_{\mu_e}w,\mu_e(b)).
$$
At most $|I|+2$ trials suffice. This gives the second kind
of rule. Making these choices at all regions preserves a
path to a terminal by decreasing the original distance at
each chosen edge. This completes the proof.

## Reweighting the exits of a stationary comparison

In the setting of
[P, Pareto improving exits](CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md),
use its stationary sequence under the assumption of no live
solution. Take actual visits from a strictly positive starting
distribution and its partition by divergent transition counts,
as in the corollary of V. The comparison price in P is denoted
here by $x_C$ on a part. The limiting actual terminal vector
is $u_C\ge x_C$.

At every state of bounded visits use the limiting product
and the actual state as the successor label. Such states
are separate singletons. Their departure probability in the
limit is positive since the initial probability of each
state is positive and the expected visits stay bounded.
In each remaining part we have travel at $x_C$ and the
departures with positive limiting counts are mixtures of
minimal switches against the limiting products. Indeed the
hybrid argument above applies, using $Q\le x_C$ from P.
For the mixtures use the vanishing-departure case at each
state, with its one product per index and no cemetery.
For both kinds of part use conditional departure counts
to obtain the outgoing laws, as in (8). The resulting graph
has a path to a terminal from every part by the same crossing
count argument. Its unique harmonic values are $u_C$.
This conclusion includes parts of vanishing scaled duration.

Consequently the following finite system **must be infeasible**
under that assumption. One may keep just a nonempty selection
of parts closed under the new positive transitions apart from
terminals.

* Rechoose products at bounded-visit states and reweight the
  indicated minimal switches in the other parts, allowing zero
  weights. Require positive departure probabilities and paths
  to terminals in the resulting graph. Use (4) to calculate
  new means $w_C$.
* At bounded-visit states test $Q\le w_C$ and (2) with the new
  products. Elsewhere require $w_C\ge x_C$ and (3) for the
  remaining solo trials.

Indeed these choices would give the finite description,
using the same travel and the same trial products at the
latter parts. Large lists can be shortened by the preceding
argument. There is only one mode per retained state here.
For example in P's two-player game with solo payments $(0,1)$
and $(1,0)$ and comparison $(0,0)$, retain just the first
trial. Its mean $(0,1)$ satisfies (3). This is so even though
V rules out repair close to the original equal-rate plans.

## A continuum of values can be necessary

Here is a limitation even with just one live state and four
players. All have actions Wait and Quit. Waiting unanimously
returns to the live state. Every other profile terminates.
The live payments are $-1$ to each player. The terminal
payments to the first three players on their respective
solo quits are
$$
             R_1=(0,2,-1),\qquad R_2=(-1,0,2),\qquad
             R_3=(2,-1,0).
$$
On every other terminating profile these three payments
are zero. Player 4 receives one if quitting together with
at least one other player and zero otherwise. The levels
are zero. Quitting guarantees at least zero in terminal
payment and against opponents always waiting the best
terminal payment is zero. More precisely the discounted
levels are $-d$ since the current live payment is $-1$.

Consider solutions maximizing the sum of the first three
coordinates. The upper bound is one. It is attained at
each of $(e_j,0)$, where $e_1,e_2,e_3$ are the coordinate
unit vectors in three dimensions. Starting at $(e_1,0)$
use blocks of $n$ stages with active players $3,1,2$ in
cyclic order. In each stage the active player quits with
probability $1-2^{-1/n}$ and everyone else waits. Each
block has conditional departure probability $1/2$.
The values at the block starts are $(e_1,0),(e_2,0),(e_3,0)$
in order, since for example $e_1=(R_3+e_2)/2$. These
equations uniquely determine the values by contraction.
Within a block the first three coordinates run on the
segment between the adjacent vertices and the active
coordinate is zero. All own-action increments vanish.
The one-step level test for any of the first three players
is bounded by the current value plus $O(1-2^{-1/n})$,
and the same holds for player 4. Thus V gives the solutions.
Starting partway through a block realizes every point of
the three sides in the limit.

**Claim.** Every sequence of uniform approximations attaining
a fixed target with sum one for the first three players has
the same limiting motion of its conditional values, given the
initial target. Use as time the negative logarithm of survival
probability. The first three coordinates traverse the sides
$$
                  e_1\longrightarrow e_2\longrightarrow e_3
                              \longrightarrow e_1
$$
periodically, each complete side in time $\log 2$. Player 4's
coordinate tends to zero. Convergence on each bounded time
interval is uniform with linear interpolation. In particular
no maximizing solution admits (1) for any fixed finite $W$.

To see this, the probabilities of nonarrival and of all
terminal outcomes except the first three solo quits tend to
zero. Indeed by bounded convergence the limiting expected
sum for each profile equals the probability of one of those
solo quits minus three times the nonarrival probability.
The approximations force these expected sums to tend to one.

On survival there is only one history at each date. Suppress
the sequence index. Write $s_k$ for survival through $k$
stages, $t_k=-\log s_k$, $p_k$ for the probability of some
quit at the next draw conditional on this history, and $U_k$
for the first three coordinates of $V$ there. Work on $t_k\le L$
for any fixed $L$. All estimates below are uniform on these
dates as the approximation error tends to zero. In fact
$s_k\ge e^{-L}$, so the conditional probabilities of eventual
nonarrival or an unwanted terminal outcome are $o(1)$.
In particular $\sum_i U_{k,i}=1+o(1)$ with the sum over the
first three players, and $V_4=o(1)$. By (7) the level violations
are uniformly $o(1)$, since any violation at such a date
would occur with probability at least $e^{-L}$. Thus
$U_{k,i}\ge-o(1)$ since quitting gives the mover zero.
By quitting, player 4 can obtain the probability of at least
one other quit, so this probability is $o(1)$. The probability
of a quit by player 4 is itself $o(1)$ by the unwanted
terminal bound. Hence $p_k=o(1)$.

The times cover $[0,L]$ for large indices, in the sense
that some finite $t_k$ exceeds $L$. Indeed eventual survival
tends to zero and no next draw from this range can have
$p_k=1$. The mesh tends to zero, since
$t_{k+1}-t_k=-\log(1-p_k)$. Repeated times can be omitted,
as $U_k$ then stays unchanged. On each interval with positive
length write $\lambda_i$ for the conditional fraction of
departures at its draw which are solo quits of player $i$,
$i=1,2,3$. The mean recursion is
$$
             U_{k+1}-U_k=\frac{p_k}{1-p_k}
                      \left(U_k-\sum_{i=1}^3\lambda_i R_i\right).
$$
Hence the linear interpolations are uniformly Lipschitz
on compact time intervals. The integrated missing fraction
$1-\sum_i\lambda_i$ tends to zero on $[0,L]$ since the
interval lengths are at most $2p_k$ and the unwanted
departures have total probability $o(1)$ with survival
weights bounded below. Also
$$
                   \int_0^L \lambda_i(t) U_i(t)^2\,dt=o(1)
$$
for the interpolations. Indeed (6) counts at least
$\sum_{k:t_k\le L}s_k p_k\lambda_i U_{k,i}^2$, since the
own conditional payment upon quitting is exactly zero
for these players. The mesh and Lipschitz bounds allow
the replacement by the interpolations.

Take locally uniform subsequential limits of the interpolations
and of the primitives of the three fractions. The limiting
primitives are nondecreasing and Lipschitz, with derivatives
$\lambda_i$ summing to one almost everywhere. The recursion
and integral estimates give
$$
       U'=U-\sum_i\lambda_i R_i,\qquad
       U\ge0,\qquad \sum_i U_i=1,\qquad
       \lambda_i U_i^2=0\quad\text{almost everywhere}.
$$
Indeed the ratio of $p_k/(1-p_k)$ to the interval length
tends uniformly to one, and convergence of the primitives
suffices to integrate against continuous functions by step
approximation. The initial vector is fixed by the target
since nonarrival vanishes.

No interior point of the triangle can occur, by continuity
and the support condition on $\lambda$. On the open side
from $e_1$ to $e_2$ we have $\lambda_3=1$ almost everywhere,
so the increasing coordinate $y=U_2$ satisfies $y'=y+1$.
The other two sides have the same equation cyclically. The
times at the vertices have measure zero. Indeed a Lipschitz
function has derivative zero almost everywhere on a level
set, and $e_1$ is not in the segment between $R_2$ and $R_3$
available there, with the same exclusion at the other vertices.
Thus a path must move forward along each side, taking time
$\log 2$ from one vertex to the next. More explicitly each
open interval away from the vertices follows the side equation
and if it begins at a vertex it must begin at the initial
endpoint of that oriented side. Such complete traversals have
fixed positive duration, so no accumulation of traversals or
delay at a vertex is possible. This proves uniqueness and
therefore convergence of the whole sequence.

Each point on the orbit is approached on live histories of
probability bounded away from zero, by following one period
in the time parameter. This proves the claim and excludes
any finite description for these targets. It leaves open
whether some other solution always admits a finite description.
In this example player 4 quitting alone while the others
wait gives the all-zero solution.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All proofs above concern the original game without additional
signals or extra actions.

**Next question.** Can the harmonic balance (4) be replaced
by motion along a set of prices, as in the example, in a way
that always produces a solution from the exit data of P?
