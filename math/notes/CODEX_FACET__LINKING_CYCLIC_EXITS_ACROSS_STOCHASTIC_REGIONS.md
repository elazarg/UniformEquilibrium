# Linking cyclic exits across stochastic regions

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can the Pareto improving exits of
[P](CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
produce a uniform equilibrium when they harm different players
and can lead back to the very region being left?

We prove an existence theorem for a class of these systems,
with arbitrary player count. Within each region we use cycles
of continuation values. A departure can move to another region,
whose own cycle can have different rewards and a different
order. On arrival we start at a vertex of that cycle that
raises only the coordinate already benefiting from the exit.
This keeps the exiting player's own comparison exact even
when the destination's actual terminal mean must exceed its
original comparison price.

For **three players**, suppose in the construction of P that
all rare departures are solo, that each mover's average
departure hurts someone at the comparison prices, and that
at states with bounded visits the supported actions of each
player leave the probabilities of the next live parts unchanged.
We prove these conditions are impossible under failure. In
particular if bounded-visit states use pure products, a failure
with only solo departures requires some mover's departures in
one part to improve the comparison weakly for everybody.

## Setup

Consider a finite stochastic game with nonempty finite player,
state and action sets. Players use simultaneous independent
behavioral choices conditional on public history, observing
realized actions and states with no other signal. At $s$, joint
action $a$ gives current reward $g(s,a)$ and law $K_s(a)$ of
the next state $t$. Designate some self-loops paying $r(z)$
forever as terminals $Z$. The other states $S$ are live.
Allow signed rewards, with absolute bound $M\ge1$.
Write $I$ for the players and $e_j$ for coordinate vectors.

A solution at a given start is a fixed $v$ such that for
every $\epsilon>0$ some profile $\sigma$ and threshold $N$
satisfy
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for all $T\ge N$, players $i$ and unilateral behavioral
replacements $\tau_i$, with expected averages of the first
$T$ payments. Solutions combine over starts by conditioning
on the initial state.

Use [V, action variance](CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
and [G, finite continuation values](CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md).
Their independent-opponent levels and action tests are
$$
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),\qquad
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
         \mathbb E_{\alpha_i,u_{-i}}[d g_i+(1-d)P_i^d(t)],
 \qquad
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t).
$$
Take $P(z)=r(z)$. We will use V, Theorem 1, only in its
almost surely terminating case.

## Data for the theorem

Partition a nonempty subset of live states into regions $C$.
Set a comparison vector $x_C\in[-M,M]^I$ at each region,
writing $x(t)=x_C$ on $C$ and $x(z)=r(z)$. Each region uses
a nonempty set of indices $j\in I$. The meaning of $(C,j)$
is entry into $C$ with the possibility of raising coordinate
$j$ above $x_C$. These indices specify public continuations.
Every positive prescribed transition below is to a represented
state or terminal.

**Travel.** At any slack $\eta>0$ the union of edges in $C$
of products $q$ staying in $C$ surely with
$Q(s,q)\le x_C+\eta\mathbf1$ must be strongly connected.
No travel is required for a singleton.

**Trials.** At $s\in C$ use a product $q$ staying in $C$
surely with $Q(s,q)\le x_C$. Specify a nonempty set of
players, each with one pure action outside that player's
marginal support. When all of them switch to these actions
and the others use their original marginals, the probability
$p_e$ of leaving $C$ is positive. Every proper subset switching
stays surely. Write $\mu_e$ for the conditional law of $t$
on leaving under the full switch. A solo trial, with switch
by just $i$, must satisfy
$$
                         \mathbb E_{\mu_e} x_i(t)=x_{C,i}.     \tag{1}
$$
A list of trials has positive weights $\lambda_e$ summing to
one and outgoing law $\mu=\sum_e\lambda_e\mu_e$. Lists may
use different states and products. Their weights do not
require an external lottery.

### Regions with a cycle

On the indices at $C$ give a finite strongly connected directed
graph with at least one edge, allowing parallel edges. An edge
$f:j\to k$ has distinct ends and a list of trials with
outgoing law $\mu_f$ satisfying
$$
                 \mathbb E_{\mu_f}x(t)-x_C
                             =b_f e_j-c_f e_k,\qquad b_f,c_f>0.
                                                               \tag{2}
$$
Every solo trial on this list must have mover outside $\{j,k\}$.
There is no such restriction on trials requiring several switches.
Require **some** strictly positive weights $w_f$ with
$$
                 \sum_f w_f(b_f e_j-c_f e_k)\ge0              \tag{3}
$$
where $j,k$ are the ends of $f$ in each summand. In particular
equality throughout is allowed.

### Regions passing on an index

For each index $j$ in such a region use one of the following
rules. Different indices may use different rules.

* Use a list of trials as above, but with
  $\mathbb E_\mu x(t)-x_C=b e_j$ for some $b\ge0$.
  No solo trial has mover $j$.
* At a singleton $\{s\}$ use an ordinary product $q$ with
  $Q(s,q)\le x_C$ and
  $$
           \mathbb E_q[x_i(t)\mid a_i]=x_{C,i}+b(e_j)_i
                        \quad\text{for every supported }a_i    \tag{4}
  $$
  for some $b\ge0$. For each live region $D$ the probability
  of $t\in D$ conditional on $a_j$ must be the same for all
  supported $a_j$. Use the full successor law as $\mu$,
  including any return to this same singleton.

### Connections

For every edge beginning at $j$ in a cyclic region and every
rule passing on $j$, each live destination region $D$ of
positive $\mu$ probability must have index $j$. Use the graph

* with vertices $(C,j)$ and terminals,
* with the internal edges $(C,j)\to(C,k)$ of the cyclic regions,
* and with edges from $(C,j)$ to $(D,j)$ or terminals for
  all positive outgoing probabilities just described.

Require a path to a terminal from **every** vertex.

**Theorem.** There are numbers $H_{C,j}\ge0$ such that
$x_C+H_{C,j}e_j$ is a solution from every state of $C$,
for every indicated index $j$. The numbers at a cyclic region
refer to chosen occurrences of indices in a finite closed
walk, specified in the proof. The strategies can depend on
the desired index. The theorem makes no assumption of a
bound on return or absorption times under unilateral play.

## Choosing the order and the values

We first choose one closed walk through every edge of each
cyclic region so that
$$
                      \prod_{f\text{ on walk}} b_f/c_f\ge1,   \tag{5}
$$
counting repetitions. If a cycle has product strictly bigger
than one, take a walk covering all edges by strong connectivity,
inserting enough traversals of that cycle. Otherwise let $z_j$
be the maximum product on any walk starting at $j$, including
the empty walk. Deleting cycles cannot decrease the product,
so the maxima are finite and positive. For $f:j\to k$ we have
$z_j\ge (b_f/c_f)z_k$. Thus the scalar product of the change
in (2) with the vector of coordinates $1/z_j$ on the graph
is nonpositive. By (3) and strictly positive weights each such
scalar product is zero. Then every closed walk has product
one.

Give each occurrence of a departing edge on a walk its own
position $l$, of index $j$ if the edge is $j\to k$. Denote
the following position by $l^+$, of index $k$, with wrap
around. Each rule passing on an index is a single position
as well. For every pair $(C,j)$ choose a designated position
of that index in $C$. All live transitions under outgoing
laws go to the designated position at the destination
with the index of the **source** position. Internal advancement
to $l^+$ on the walk is separate.

For a vector of numbers $H_l$, let $H_{C,j}$ denote the
one at the designated position and set
$$
       B_l(H)=b_l+\sum_D \mu_l(D) H_{D,j}
$$
at a position of index $j$ with its indicated $b_l$ and
outgoing law $\mu_l$. Thus if all destination positions
pay $x_D+H_{D,j}e_j$, the outgoing mean from a cyclic
position is
$$
                        x_C+B_l(H)e_j-c_l e_k.                \tag{6}
$$
The mean for a position passing on $j$ omits the last term.
On the box $0\le H_l\le M-x_{C,j}$ consider the map
$$
      F_l(H)=
      \begin{cases}
        B_l(H) H_{l^+}/(c_l+H_{l^+}) &\text{on walks},\\
        B_l(H) &\text{otherwise}.
      \end{cases}                                              \tag{7}
$$
It is continuous and coordinatewise nondecreasing. It maps
the box to itself since $x_{C,j}+B_l(H)$ is an expectation
of numbers bounded above by $M$. Iterating from the top of
the box gives a decreasing sequence converging to the greatest
fixed point $H$. In particular every vector $h$ in the box
with $h\le F(h)$ is dominated by $H$, by comparison of iterates.

### Walks with positive values

On each walk all $H_l$ are positive or all are zero by (7)
and $b_l>0$. In the positive case define
$$
                U_l=x_C+H_l e_j,\qquad
                \rho_l=H_{l^+}/(c_l+H_{l^+}).
$$
Then $0<\rho_l<1$ and by cancellation of the $k$ coordinate,
$$
         U_l=\rho_l(x_C+B_l(H)e_j-c_l e_k)
                           +(1-\rho_l)U_{l^+}.                \tag{8}
$$
Run this position with probability $\rho_l$ of outgoing
departure and advance to $l^+$ otherwise. The construction
below realizes this probability using many rare attempts.
During the position the conditional price interpolates
between $U_l$ and $U_{l^+}$ at the ends of complete attempts.
Both endpoints dominate $x_C$. Every solo mover's coordinate
is fixed at the original $x_{C,i}$ throughout this segment
and on average upon that trial's departure, by (1) and
the choice of index at the destination.

### Walks with zero values

If the walk has zero values, then
$$
                       \prod_l B_l(H)/c_l=1 .
$$
Indeed the product is at least one by (5). Were it larger,
the system on this walk alone
$$
                h_l=B_l(H)h_{l^+}/(c_l+h_{l^+})
$$
would have a strictly positive solution. Taking reciprocals
gives $1/h_l=1/B_l(H)+(c_l/B_l(H))/h_{l^+}$, a cyclic affine
recursion whose full composition has positive constant and
slope below one. The positive solution is in the box since
$h_l\le B_l(H)$. Replacing just the zero walk by this solution
gives a vector bounded above by its image under $F$, contrary
to the greatest fixed point property. Thus equality holds.
Since each $B_l(H)\ge b_l$, (5) now implies $B_l(H)=b_l$
at every position on this walk.

Choose positive weights $a_l$ summing to one on the positions
with $a_l c_l=a_{l^+}b_{l^+}$. The product identity ensures
consistency. By (6) the weighted mean of all outgoing laws,
using the indicated destination prices, is $x_C$. Hence use
one combined trial list with these weights on the lists and
the original weights within each list. Keep the original
index of each trial's position for its destination, regardless
of the index used to enter the region. This single list runs
until departure. It realizes the price $x_C$ on every entry.

## Implementation and the full deviation test

A position passing on $j$ has entry price $U_l=x_C+H_l e_j$
and runs its rule until one outgoing transition. For a trial
list this is as for the combined list at a zero walk. For
an ordinary product take just one step, even in case of a
return to the same state. Its mean is $U_l$ by (4) and (7).
The conditional mean for every supported action of its owner
also equals that owner's entry price coordinate. Indeed only
$j$ sees the added amounts, and the extra condition on (4)
keeps their expectation unchanged conditional on $a_j$.

Consider first the finite chain of positions using (8), the
combined zero lists, and these other rules with their stated
probabilities. A zero walk can be contracted to one position.
From any position of a positive walk one can reach every
occurrence on it by internal advancement with positive
probability. All listed outgoing edges remain available
in the chain, including those of the zero walks. Thus by
the path hypothesis every position can reach a terminal.
There is a geometric tail in blocks for the number of
positions visited, with repeated visits counted, by the
positive probabilities of finitely many simple paths.
The stated prices are harmonic in this chain. Consequently
they are its actual expected terminal vectors.

We realize the chain by prescriptions indexed by large
integers $n$. As in G, travel to any specified trial state
using slack $1/n$. At each other state in the region select
a staying product giving a positive chance of decreasing
distance to the target. Travel terminates almost surely by
a geometric bound in blocks for fixed $n$. No uniform bound
in $n$ is required.

Use the following **block** for any list, writing $t$ for
a scalar in $(0,1)$ here. Visit its trials in a fixed order,
traveling before each. At trial $e$ put
$$
           h_e=\frac{t\lambda_e}{1-t\sum_{f<e}\lambda_f}.
$$
If $m_e$ players are designated to switch, have each do so
independently with probability $(h_e/p_e)^{1/m_e}$, otherwise
using the original marginal. The others use their original
marginals. For $t$ sufficiently small these are feasible.
On remaining inside, proceed to the next trial regardless
of the internal outcome. By minimality of the switches,
the conditional departure probability at this trial is
$h_e$ with law $\mu_e$ on departure. Hence a block ends
with departure at $e$ with probability **exactly**
$t\lambda_e$, and with no departure with probability $1-t$.
The public date within the list specifies how to enter
the next region. The actual state after an internal step
matters for travel only.

For a positive walk position take
$$
                       t=1-(1-\rho_l)^{1/n}.
$$
After $n$ surviving blocks advance to $l^+$. For any list
run until departure take $t=1/n$ and repeat blocks. In all
cases $t=O(1/n)$. The embedded chain at position changes
is exactly the preceding finite chain. Thus termination
occurs almost surely and entry prices are exact. Moreover
the expected total number of trials is $O(n)$, by the
finite expected number of positions and the bound $n$ on
the expected number of blocks in each. The prescription
uses independent choices and public memory. It may be
completed arbitrarily off its support.

### Prices and incentives within blocks

Write $V(h)$ for the conditional terminal payment vector
at a positive history. At the start of a block with $m$
blocks left in a positive walk position, $1\le m\le n$,
this vector equals
$$
       (1-(1-t)^m)(x_C+B_l(H)e_j-c_l e_k)+(1-t)^m U_{l^+}.
$$
It lies on the segment in (8). For a list repeated until
departure every block begins at the position's price.
Within a block all surviving histories at the same trial
have the same continuation vector, also during travel.
From any such point the chance of departure in the remaining
block is at most $t/(1-t)$. Thus all these vectors differ
from the value after surviving the block by $O(1/n)$.
The same estimate applies to each change conditional on
staying inside at a trial. At travel steps the value does
not change at all.

Consequently $Q(s,q(h))\le V(h)+o(1)\mathbf1$ uniformly
on all prescribed histories. Use the price bounds just
proved, the travel slack, the original product tests and
continuity as the switch probabilities go to zero.

At a trial consider the increments
$$
            D_i(h,a_i)=\mathbb E[V_i(h')\mid h,a_i]-V_i(h)
$$
with $h'$ the next history. On any original supported action
the departure probability conditional on that action is
$O(1/n)$, by a positive lower bound on its probability
over the finite lists for large $n$. Hence $D_i=O(1/n)$.
For a solo switch this same bound follows from (1).
The conditional price on departure for the mover has mean
$x_{C,i}$ since only the transmitted coordinate can have
risen at the destination. The block endpoint prices also
have that coordinate for the mover, since $i$ is neither
index in (8), or is not the transmitted index of the list
passing on $j$, or the walk has zero values.

For a switch in a group of size $m\ge2$ the conditional
probability of departure is $O(n^{-(m-1)/m})$, since all
remaining switches are necessary. Thus $D_i$ is of this
order at most. The switch probability itself is $O(n^{-1/m})$,
so its contribution to the conditional second moment is
$O(n^{-2+1/m})$. All other cases above cost $O(n^{-2})$
per trial. At travel steps and ordinary products the
increments are zero. With $O(n)$ expected trials this proves
$$
                 \mathbb E\sum_h D_i(h,a_i)^2\longrightarrow0
$$
along prescribed play for every player. This use of V
avoids a fixed memory bound. Apply V, Theorem 1, to obtain
the stated solutions, including protection against all
unilateral replacements at all sufficiently long horizons.
This completes the proof.

## Application to P

Suppose no live start has a solution. Use the stationary
sequence of P and its subsequences as in V and G. Partition
by strongly connected components of edges of divergent
expected count, using the actual visits from the same strictly
positive initial distribution $\alpha$ as in P. Write $x_C$ for P's
limiting comparison price on a part. Recall the following
properties.

1. States with bounded expected visits are singletons with
   a limiting product satisfying $Q\le x_C$ and (4) with
   $b=0$. Use the full successor law there.
2. In every other part travel is possible at $x_C$ and
   the outgoing law is a mixture with positive weights
   on minimal trials as above, using the limiting products.
   Solo switches satisfy (1).
3. From each part the resulting graph has a path to a
   terminal. The outgoing mean of $x(t)$ from each trial
   part is at least $x_C$.

For the first two assertions and the path statement see
G under “Reweighting the exits of a stationary comparison”.
For the mean inequality P proves strict improvement in
some coordinate for each part of positive scaled duration.
For a part of zero scaled duration P (14) gives zero drift
in every coordinate. Indeed telescope exactly as under
“From charges to actual exits” there. All incoming and
outgoing scaled counts are bounded and the common limiting
price cancels on internal transitions after telescoping.
The resulting outgoing counts are a fixed positive multiple
of the limiting actual crossing counts from the starting
distribution. At states with divergent visits, replacing
actual visits by P's geometric visits costs $O(1)$ in
absolute count, multiplied here by vanishing departure
probabilities. The normalization $1/(\delta D)$ in P
converges to a strictly positive number. The actual outgoing
count is positive by the initial mass on the part and almost
sure termination. This proves equality of means in this case.

**Three-player consequence.** If there are three players,
then in the data above at least one of these occurs.

* At a bounded-visit state, conditioning on a supported
  action of its owner changes the limiting probability
  of the next state being in some particular live part.
* A positive-weight trial requires several switches.
* In some trial part, for some player with positive total
  weight of solo trials, the conditional average of $x(t)$
  over **that player's trials on departure**, using the
  relative mixture weights of those trials, is at least
  $x_C$ in every coordinate.

To prove this suppose none occurs. At a trial part group
the trials by mover. Write $A_i$ for the column of average
change $\mathbb E x(t)-x_C$ for mover $i$, omitting empty
groups. Each column has its own entry zero and at least
one negative entry, yet their positive weighted sum is
nonnegative.

All three columns must occur. One is impossible, and with
two each must be nonnegative in the other mover's coordinate,
so both would be negative in the third coordinate. With
three columns, each row has at most one negative entry
since the diagonal vanishes. Consequently each column and
row has exactly one negative entry. The remaining off-diagonal
entries must all be strictly positive. The negative positions
are a derangement, hence a three-cycle. The edges from the
positive coordinate to the negative coordinate of each
column form a directed three-cycle as well.

Thus the three lists satisfy (1)–(3) on the full set of
indices. Each bounded-visit state passes on any index
using its original product by absence of the first alternative.
The resulting graph has the required paths because each
cyclic part can move among all indices, every originally
positive departure is retained, and at the remaining parts
the outgoing law is independent of the index. The theorem
gives solutions at all live starts, a contradiction.

This consequence can be used at every choice of positive
charges in P. For instance, even if some trial parts have
no gain in P's mean inequality, there is no need to remove
them before applying the test. The zero-walk argument
deals with ties in the products of the ratios, including
ties broken by gains at other parts.

## Two regions with different levels

Take three players indexed cyclically, two live states $A,B$
and actions Wait, Move, Quit. Each live stage pays $-1$ to
every player. Set $x_A=(0,0,0)$ and $x_B=(1,1,1)$.
From $C$ write $D$ for the other live state.

* Without quits play stays at $C$ except that unanimous Move
  goes to $D$.
* If just $i$ quits, go to $D$ with probability $1/2$ and
  otherwise to a terminal paying
  $2x_C-x_D+4 e_{i+1}-2 e_{i-1}$.
* With several quitters terminate at $(1,1,1)$.

There is nesting, since both singletons and their union
are live end components. The levels equal $x$. Against
opponents always waiting the vector $x$ is a discounted
upper bound for the corresponding players by the one-step
inequality at $x$, using the current reward $-1$. Conversely
always quitting ensures terminal arrival with a geometric
tail and expected terminal payment at least one's coordinate
of $x$, by the one-step comparison until arrival. This is
also a limiting discounted lower bound by the uniform tail.

Use singleton cyclic regions with the all-Wait product and
one solo trial per edge. Each has $b=2,c=1$ and raises the
index $i+1$ at the expense of $i-1$. Equal weights work
in (3). Take one turn around each three-cycle for the walks.
At all positions $H_l=2$ is a fixed point since
$B_l=2+2/2=3$ and $\rho_l=2/3$. These values give solutions
$x_C+2e_j$ for every $C,j$ directly by (8) and the construction.
Without the rise at the destination, the same scalar recursion
with $B_l=2$ would give height one. In that calculation
the price on return would fail to agree with the value
implemented in the other region.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The result concerns independent behavioral strategies
in the original game, with no extra public signals.

**Next question.** At a bounded-visit state with a mixed
product, a player may change the probability of reaching
a part where that player's price is raised. Can the index
of the next position depend on the public action in a way
that preserves all the supported-action equalities?
