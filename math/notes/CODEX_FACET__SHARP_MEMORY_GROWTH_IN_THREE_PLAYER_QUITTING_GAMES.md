# Sharp memory growth in three-player quitting games

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
The finite description of
[G, finite continuation values](CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md)
can fail for **every** uniform equilibrium payoff of a game.
We give a family with three players. We determine its full set
of uniform equilibrium payoffs, give direct approximations with
a countable set of continuation values and find the minimum
size of public memory up to an additive constant. In particular
any approach to general existence via G needs to allow the
number of distinct continuation values to grow.

## Games and conclusion

Take three players indexed cyclically, one live state and
actions Wait and Quit. Choices are simultaneous and independent
conditional on the public history of realized actions and
states. There is no other signal. The live reward to each
player is $-1$. Unanimous waiting returns to the live state.
Any other outcome leads to a terminal paying the indicated
vector forever from the next stage. Choose
$$
           a,c>0,\qquad b>c+2a,\qquad L=b-c,\qquad D=1+c/a .
$$

* A solo quit by $i$ pays $R_i=b e_{i+1}-c e_{i-1}$.
* With two or three quitters each quitter gets $a$, and any
  player who waited gets $b$.

For instance take $b=2,c=1,a=1/4$. Then $L=1$ and $D=5$.

The start is live. A uniform approximation of error $\epsilon$
at $v$ is a behavioral profile $\sigma$ with a threshold $N$
such that for all $T\ge N$, players $i$ and unilateral behavioral
replacements $\tau_i$,
$$
  \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
  g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon.
$$
These are expected averages of the first $T$ payments.
A solution is a fixed $v$ admitting such approximations for
all $\epsilon>0$. Public memory counts the modes used before
arrival, with a product in each mode and deterministic updates
from the public observations. In particular an external date
counter is not free. The only live history at each date is
unanimous waiting so far. Deviations are unrestricted.

**Theorem.** The solutions are precisely the three sides of
the triangle with vertices $L e_1,L e_2,L e_3$, including the
vertices. For **each** solution the least number of public
memory modes of a uniform approximation is
$$
                   3\log_D(1/\epsilon)+O(1)                  \tag{1}
$$
as $\epsilon\downarrow0$. The constants can be taken uniform
over the solutions. The lower bound needs only the deviation
inequalities.

More strongly, even with arbitrary memory, along no sequence
of uniform approximations with errors tending to zero can the
conditional terminal means stay uniformly close to a fixed
finite set in probability as in G (1). Nonarrival probability
necessarily tends to zero. Thus even reference prescriptions
with uniformly bounded public memory cannot suffice in the
sense of G's total variation criterion. This last implication
uses G. The other conclusions are proved directly.

## Construction

On the side from $L e_{i+1}$ to $L e_{i-1}$ use price
$$
                  u(y)=(L-y)e_{i+1}+y e_{i-1},\qquad
                  0\le y\le L .
$$
For a step $y<y'\le L$ have just $i$ quit with positive
probability
$$
                p=\frac{y'-y}{c+y'},\qquad
                u(y)=pR_i+(1-p)u(y').
$$
If all wait, continue at $y'$. At $L$ turn onto the next side.
Thus the owners of the quitting probabilities change cyclically.
The survival probability over one whole side is $c/b$ by
telescoping.

For each side use the list
$$
               0,\ L D^{-n},\ L D^{1-n},\ \ldots,\ L .
$$
Start an arbitrary target at its point on the side, using
the next strictly larger grid point for its first step.
Use the periodic lists thereafter. This needs at most
$3(n+1)+1$ live modes. At every step the price is the
conditional expected terminal payment since prescribed
survival tends to zero. Both supported actions of $i$ give
the same own conditional mean, zero. A quit by $i+1$ would
give $ap\le bp\le L-y$. A quit by $i-1$ would give $ap$.
For $y'\le Dy$ this satisfies
$$
                    ap\le a(y'-y)/c\le y .
$$
In any remaining step $y'\le LD^{-n}$, so the excess is
at most $aLD^{-n}/c$.

For completeness these local estimates give the required
unrestricted comparison without any monitoring. Add
$\delta=aLD^{-n}/c$ to each live price and keep the terminal
prices unchanged. For any unilateral action the expected
next adjusted price for its owner is at most the current
adjusted price. Unsupported actions end play, and supported
actions preserve the unadjusted expectation. Even after a
replacement the other two players' blocks give a uniform
geometric tail over full periods, since the prescribed
probability of surviving each of those blocks is $c/b$.
Iterating and passing to termination bounds the gain in
expected terminal reward by $\delta$. The same tail bounds
expected arrival time uniformly over replacements for fixed
$n$, so the errors in expected averages relative to expected
terminal rewards tend to zero uniformly as the horizon grows.
Choose $n$ the least positive integer giving
$\delta\le\epsilon/2$. This proves the upper bound and
attainment. For each fixed target only a countable set of
prices, with possible accumulation at the vertices, is
needed over all accuracies.

## A bound on simultaneous quits

Fix any profile satisfying the uniform deviation inequalities
with error $\epsilon$. Pay the terminal vector on arrival and
$(-1,-1,-1)$ on nonarrival. For each fixed replacement, bounded
convergence identifies this expected payment with the limit
of expected averages. Thus every gain for this criterion is
at most $\epsilon$.

Let $s_k$ be survival through $k$ draws and $U(k)$ the
conditional expected payment on that live history, with
$s_0=1$. Write $q_i(k)$ for the next quit probability. Suppress
$k$ in one-step expressions. Let $W_i$ be the supremum of
conditional expected payments under any replacement from
there on. Write $J_i$ for the payment from quitting now.
Then
$$
       W_i\ge J_i=a(q_{i-1}+q_{i+1}-q_{i-1}q_{i+1})\ge0,
       \qquad s_k(W_i-U_i)\le\epsilon.                        \tag{2}
$$
For the latter inequality follow the prescription until
this history, then use a near-optimal response. In particular
$s_k U_i\ge-\epsilon$. We use live quantities only with
positive survival, setting products with zero reach to zero.

There is a useful cumulative version,
$$
                  \sum_k s_k q_i(k)(W_i(k)-J_i(k))
                                           \le\epsilon .     \tag{3}
$$
Indeed $W_i$ is at least the conditional value of waiting
now and then using $W_i(k+1)$ on survival. Averaging this
inequality and $W_i\ge J_i$ with the prescribed probabilities,
then subtracting the recursion for $U_i$, gives
$$
 s_k(W_i-U_i)\ge s_k q_i(W_i-J_i)
                       +s_{k+1}(W_i(k+1)-U_i(k+1)).
$$
Telescope and use (2).

Waiting pays in expectation at least $b q_{i-1}-c q_{i+1}$
when followed by optimal play, using nonnegative supremum
on survival. In particular, when both opponents quit the
waiter gets $b$. Subtracting the upper bound
$a(q_{i-1}+q_{i+1})$ for $J_i$ gives
$$
       W_i-J_i\ge (b-a)q_{i-1}-(c+a)q_{i+1}.
$$
Weight by $q_i$ and sum over the three players. The two
cyclic sums of products are identical. Thus by (3)
$$
 (b-c-2a)\sum_k s_k\sum_{i<j}q_i q_j\le3\epsilon,\qquad
                 \sum_{k,i}s_k q_i W_i=O(\epsilon).           \tag{4}
$$
For the second assertion add back the $J_i$ terms using
their upper bounds. In particular simultaneous quits have
total probability $O(\epsilon)$.

Nonarrival too has probability at most $\epsilon$.
Indeed $s_k U_i(k)$ tends to minus that probability since
the remaining mass of eventual arrivals vanishes, and (2)
applies. Consequently at any dates with $s_k$ bounded below
by a fixed positive constant we have uniformly
$$
          U_i(k)\ge-O(\epsilon),\qquad
                       \sum_i U_i(k)=L+O(\epsilon).           \tag{5}
$$
Only nonarrival and simultaneous quits can change the sum.

This also excludes all interior targets. If every initial
coordinate is at least a fixed $d>0$, stop the first time
some $s_k U_i(k)<d/2$. This time exists since each weighted
coordinate tends to a nonpositive number. Before the stop
every $W_i\ge d/2$, so by (4) the total probability of
departure through the step causing the stop is $O(\epsilon)$.
Yet losing at least $d/2$ in a weighted coordinate requires
at least $d/(2b)$ departure probability by the conditional
mean identity. This is impossible for small error. Since
$U(0)$ is within $\epsilon$ of the target, (5) proves the
assertion on the set of solutions.

## Each coordinate must go from small to large

We give the details because a time bound alone would allow
reuse of the same memory states. All constants below may
depend on the three parameters. We show that for fixed
$\beta,d_0>0$ and $C_0<\infty$ independent of the profile
and sufficiently small error, for each $i$ there are
dates $m<n$ with
$$
 s_n\ge\beta,\qquad U_i(m)\le C_0\epsilon,\qquad
                                  U_i(n)\ge d_0.              \tag{6}
$$

First there is a fixed $\delta>0$ such that conditional on
survival to any date with survival bounded below, every player
has eventual solo quit probability at least $\delta$ for
sufficiently small error. The error threshold may depend on
the survival bound. Indeed by (4) and the nonarrival estimate
every limiting conditional law puts all mass on solo quits.
Its probabilities $x_i$ satisfy
$$
               b x_{i-1}-c x_{i+1}\ge0
$$
for all $i$ by (5). If one probability vanishes these
inequalities force both others to vanish. Take half the
minimum coordinate on this compact feasible set for $\delta$.
Similarly at such dates
$$
                       s_{k+1}\ge\kappa s_k
$$
for some fixed $\kappa>0$ and sufficiently small error.
Otherwise a limiting product with certain departure and
zero simultaneous quits would give a certain solo quit,
contradicting the lower bounds for the other two players.
For instance any $\kappa<2\delta$ works for small error,
since a limiting product with no simultaneous quits has
at most one player quitting with positive probability.

Partition an initial stretch of play into three successive
windows. Starting a window at $k$, take the first $l>k$
with $s_l\le(\delta/2)s_k$, and use the draws with indices
$k,\ldots,l-1$. Begin the next window at $l$. All three
windows exist and the final survival is at least
$\beta=(\kappa\delta/2)^3$ for small error, by induction
using nonarrival and the one-step bound. Each window contains
unconditional probability at least $\beta\delta/2$ of a solo
quit by each player, by the conditional lower bound and the
choice of cutoff. Hence for each player in each window some
date has $W_i\le C_0\epsilon$ by (4), with a common constant.
The first window supplies $m$.

Fix $i$. In the second window choose $j$ with
$W_{i+1}(j)\le C_0\epsilon$. In the third choose $l$ with
$W_{i-1}(l)\le C_0\epsilon$. Take
$$
                   0<d_0<\min(L/8,cL/(4b)).
$$
If $U_i(j)\ge d_0$ we are done. Otherwise
$U_{i-1}(j)\ge3L/4$ by (5). Let $k$ be the first date
after $j$ with $U_{i-1}(k)\le L/4$, which exists by $l$.
From $j$ through the draw before $k$, the weighted coordinate
$s U_{i-1}$ drops by at least $s_j L/2$. Hence the probability
mass of solo quits by $i+1$ on these draws is at least
$s_j L/(2b)-O(\epsilon)$, by (4) and the terminal payments.
In contrast, solo quits by $i-1$ have mass $O(\epsilon)$
there since $W_{i-1}\ge U_{i-1}>L/4$ throughout these draws
and (4) applies. For coordinate $i$ this gives
$$
              s_k U_i(k)\ge s_j U_i(j)
                            +c s_j L/(2b)-O(\epsilon).
$$
The first term on the right is at least $-\epsilon$, so
$U_i(k)\ge d_0$ for small error. This proves (6).

## Counting distinct modes

For each $i$ put $X_i(k)=s_k U_i(k)+\epsilon\ge0$. The only
negative terminal payment to $i$ comes from a solo quit by
$i+1$. By (2) the threat of joining that quit gives
$$
 \begin{aligned}
      X_i(k+1)&\le X_i(k)+c s_k q_{i+1}(k),\\
       a s_k q_{i+1}(k)&\le s_k J_i(k)\le X_i(k).
 \end{aligned}                                                \tag{7}
$$
Thus $X_i$ grows by a factor of at most $D$ per step.

This already excludes concentration on any fixed finite set.
On the range $s_k\ge\beta$, concentration in probability of
the maximum distance would imply uniform closeness at all
these dates, because there is only one surviving history.
Replacing zero on nonarrival by $-1$ costs at most
$\epsilon/\beta$ here. For a fixed coordinate, (6) would
require both zero and a strictly positive value in the finite
coordinate set. On the first step crossing from values near
zero to a neighborhood of the positive values, $X_i$ would
go from $o(1)$ to a quantity bounded away from zero, contrary
to (7). Negative values separated from zero are excluded at
these dates by (5). This proves the assertion about G.

Now assume finite public memory and fix $m,n$ in (6). Track
a running maximum of $X_i$ starting at $m$ with an initial
floor $(C_0+2)\epsilon$. Stop on reaching a fixed height
$$
                 0<h<\min(\beta d_0,\beta L/12).
$$
This happens by $n$. Call a step a record if the maximum
strictly increases, including the last such step. At the
start of any of these steps $U_i\le h/\beta<L/12$.
Count only records beginning at
$$
                            U_{i-1}>2L/3.                     \tag{8}
$$
For all the other records $U_{i+1}\ge L/5$ by (5). By (4)
and the first inequality of (7) their total increase of
the maximum is $O(\epsilon)$. Each counted record multiplies
the maximum by at most $D$. Thus with $N_i$ counted records
we have
$$
                   h\le D^{N_i} O(\epsilon),\qquad
                   N_i\ge\log_D(1/\epsilon)-O(1).
$$
Indeed all additive increases can be put at the beginning
for this upper estimate on the final maximum.

The starting modes of these records are distinct. On a
repetition of a mode, the mode after unanimous waiting and
hence its continuation vector would repeat too. The new
record ends with $X_i>\epsilon$, so its ending $U_i$ is
positive. The later occurrence could not give a higher
$X_i$ since survival never increases. Moreover no counted
mode for one player can be counted for another, by (8)
and (5). Summing over $i$ proves the lower bound of (1).

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
No private memory lower bound is asserted. The argument
counts modes with public deterministic updates, including
any calendar used by the profile.

**Next question.** The discrete steps in (7) can be replaced
by continuous motion along the sides for purposes of existence.
For a general stochastic game, can the travel and exit data
of G be combined with continuous motion of the prices inside
each region?
