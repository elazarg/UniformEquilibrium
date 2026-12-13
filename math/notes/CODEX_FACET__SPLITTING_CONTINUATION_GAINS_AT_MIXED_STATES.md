# Splitting continuation gains at mixed states

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
In [C, linked cyclic exits](CODEX_FACET__LINKING_CYCLIC_EXITS_ACROSS_STOCHASTIC_REGIONS.md),
a player receiving an increase in continuation payoff had to
be unable to change the chances of reaching its destination
by varying a supported action at an intermediate state. We
replace that restriction by a division of the increase between
two players, using the public actions and next state. One
can implement the division by starting inside a side of the
destination cycle. No public lottery is needed.

We give a finite linear test for a separate division at
each destination, allowing arbitrary returns among intermediate
states. There is a simple sufficient condition with a sharp
factor of two for a single step. We then use these tests to
prove existence in a class of finite stochastic games and
strengthen C's necessary condition on a three-player failure.

## Setting

Players, states and action sets are nonempty and finite.
Conditional on the public history the behavioral choices
are independent and simultaneous. Realized actions and states
are public and there is no further signal. At $s$ a profile
$a$ gives current signed reward $g(s,a)$ and law $K_s(a)$
for the next state $t$. Terminals $z$ are fixed-payment
self-loops paying $r(z)$. Bound absolute rewards by $M\ge1$.

A solution at a start is a fixed $v$ such that for every
$\epsilon>0$ some profile $\sigma$ and threshold $N$ give
$$
  \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
  g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for every $T\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. These are expected averages of the
first $T$ payments.

Use C and [V, action variance](CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md),
with the independent-opponent levels and bounds
$$
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),\qquad
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
           \mathbb E_{\alpha_i,u_{-i}}[d g_i+(1-d)P_i^d(t)],
 \qquad Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t).
$$

## A division problem

Use a set $F$ of intermediate live states. At $s\in F$
fix a product $q_s$. Under these products suppose the chain
leaves $F$ almost surely from every state. Thus the exit
time has a geometric tail in blocks. Outside $F$ it reaches
one of several regions or a terminal.

Fix a region $D$ and two distinct players $j,k$. Let $p_s$
be the probability that the first destination outside $F$
is in $D$, taking $p=1$ on $D$ and zero on other outside
states. On arrival in $D$ choose a number $z\in[0,1]$ by
the public history through arrival. The two players get
shares $z,1-z$ on this event, zero on all other destinations.
Require the conditional expectation of each player's eventual
share to be unchanged upon learning that player's own next
action, at every positive history in $F$.

We ask which expected shares $u$ for $j$ are possible at
each starting state. The other expected share is then
$p_s-u$. One can restrict $F$ throughout to states reachable
from the starts being tested, before leaving $F$.

**Lemma 1.** The simultaneous feasibility of such divisions
from all these states, with specified initial expectations
if desired, is a finite linear feasibility problem. The
choices of division may depend on the start.

At each $s\in F$ use an interval $[l_s,h_s]\subseteq[0,p_s]$,
and outside $F$ set $[l_t,h_t]=[0,p_t]$. For each of
$u=l_s,h_s$ use separate variables $y_{a,t}\in[l_t,h_t]$
on the positive outcomes from $s$. Require
$$
    \mathbb E[y_{a,t}\mid a_j]=u,\qquad
    \mathbb E[p_t-y_{a,t}\mid a_k]=p_s-u                     \tag{1}
$$
for every respective supported action, with expectations
under $q_s,K_s$. Any specified initial expectation must
belong to its interval. These are the entire constraints.

Indeed for any interior value interpolate the two tables
linearly to get the same identities. Starting with the
chosen $u$, after observing $a,t$ replace the number by
$y_{a,t}$. At the end this gives the desired share.
The number and its complement in the current $p$ are
bounded martingales by (1), so are the correct conditional
expectations by almost sure exit. Both updates are functions
of the public outcome.

Conversely consider all divisions with the required action
equalities from each state, without constraining their initial
expectations. The choices of terminal shares range over a
countable product of compact intervals. Conditional expectations
at every fixed positive history are continuous in these choices
by uniform truncation of the given exit law. The equalities
are closed linear conditions. The feasible sets are therefore
compact convex, and expected shares range over closed intervals
if nonempty. Take these intervals and restrict an endpoint
division after each outcome. The resulting conditional means
supply (1), since the continuation laws are the same as for
the new start. This proves the lemma.

### A direct sufficient test

At an intermediate state write
$$
   d(a)=\Pr(t\in D\mid a),\qquad R(a)=\mathbb E[p_t\mid a],
$$
and take extrema on the support. Fix $1/2\le\theta<1$.
A division giving $u=\theta p_s$ at every intermediate
state is possible if throughout $F$
$$
          \theta(\max R-\min R)\le(1-\theta)\min d .          \tag{2}
$$
Indeed let
$$
   D_j(a_j)=\mathbb E[R\mid a_j]-p_s,\qquad
   D_k(a_k)=\mathbb E[R\mid a_k]-p_s .
$$
Begin with $y_{a,t}=\theta p_t$. Only on $t\in D$, add
$$
                \frac{(1-\theta)D_k(a_k)-\theta D_j(a_j)}
                     {d(a)}
$$
when the denominator is positive. The absolute numerator
is at most $\theta(\max R-\min R)$, by bounding the two
centered quantities between $\min R-p_s$ and $\max R-p_s$
and using $\theta\ge1/2$. Thus the new values lie in
$[0,1]$. At a zero denominator both centered quantities
vanish by (2). Independence and centering give (1) since
the expected adjustment given $a_j$ is $-\theta D_j(a_j)$
and given $a_k$ is $(1-\theta)D_k(a_k)$.

With just one step to leave $F$ we have $R=d$, so (2)
holds if $\max d\le(\min d)/\theta$. This ratio is sharp
for guaranteeing the prescribed split over all products.
For any larger ratio choose two positive probabilities
$m<M'$ in that ratio with $M'\le1$. Give $j$ a rare action
with $d=m$, and another with $d=M'$, independently of
all opponents. Then $\theta p_s>m$ when the rare probability
is small, contradicting the required expectation on that
action. In particular the universal ratio for an equal
split is two. There can even be no split at all. If reaching
$D$ requires one specified action of each player $j,k$,
both mixing strictly between that action and another one,
each would require mean zero by conditioning on the other
action, whereas $p_s>0$.

## Application to stochastic games

Partition the represented live states into $F$ and nonempty
cyclic regions $C$. All prescribed successors are represented
or terminal. Assign baseline prices $x_s\in[-M,M]^I$,
constant at $x_C$ within each region, and $x_z=r(z)$.
At $s\in F$ use transient products as above with
$$
 Q(s,q_s)\le x_s,\qquad
 \mathbb E[x_{t,i}\mid a_i]=x_{s,i}
              \quad\text{for each supported action}.         \tag{3}
$$

In each $C$ require C's travel at $x_C$. For every $\eta>0$
the union of edges of products staying surely in $C$ and
satisfying $Q\le x_C+\eta\mathbf1$ is strongly connected.
Use a directed simple cycle on a subset of the players,
with distinct successive indices. Each edge $f:j\to k$
has a list of trials as in C. Explicitly a trial at $s\in C$
uses a staying product with $Q\le x_C$. A specified nonempty
set of players switch to specified pure actions outside
their respective supports. All other players keep the
original marginals. The full switch leaves $C$ with positive
probability, giving conditional successor law $\mu_e$ on
leaving. Every proper subset stays surely. For a solo trial
the mover $i$ lies outside $\{j,k\}$ and
$\mathbb E_{\mu_e}x_{t,i}=x_{C,i}$. With positive list weights
summing to one, let $\mu_f$ be the mixture of the trial
departure laws. Require
$$
       \mathbb E_{\mu_f}x_t=x_C+b_f e_j-c_f e_k,\qquad
       b_f,c_f>0,\qquad \prod_{f\text{ in }C} b_f/c_f\ge1 .   \tag{4}
$$
The first expectation uses the **immediate** destinations,
including intermediate states.

After a departure, follow the products in $F$ until reaching
a region or terminal if necessary. From each region require
a path to a terminal by positive probabilities of these
completed departures, allowing the use of any outgoing
list in the region at each step. For every region $D$ reached
with positive probability after $f$, require that $j,k$ be
adjacent on its cycle in **either** order.

For each such $f,D$ use a feasible division of Lemma 1,
on $F$ reachable after $f$, with $j,k$ the indicated pair.
Write $p_s^D$ for $p_s$ and $u_s^{fD}$ for the chosen
initial expectations. Direct arrivals in $D$ use share
one for $j$. Set
$$
  A_{fD}=\mu_f(D)+\sum_{s\in F}\mu_f(s)u_s^{fD},\qquad
  B_{fD}=\sum_{s\in F}\mu_f(s)(p_s^D-u_s^{fD}).                \tag{5}
$$
Omit zero terms and use zero coefficients at unreachable
destinations. These are shares of the probability of
reaching $D$ on a completed departure from list $f$.
The final condition is
$$
                 \sum_D B_{fD}(M-x_{D,k})<c_f.               \tag{6}
$$
This keeps the loss in coordinate $k$ strictly positive
after the division. The size of the gain passed to $j$
needs no such bound. All the division conditions together
with (6) are linear, allowing strict inequalities. For
example (2) can be used with $B_{fD}$ equal to $1-\theta$
times the probability of arrival in $D$ via $F$.

**Theorem.** Under these conditions there are nonnegative
heights $H_{C,j}$ such that every point of every segment
$$
      [x_C+H_{C,j}e_j,\ x_C+H_{C,k}e_k]\qquad(f:j\to k)
$$
is a solution from every state in $C$. In particular there
are solutions at all cyclic regions even if every intermediate
product mixes and every player can change the distribution
of destinations there.

### Choosing the heights

In the box $0\le H_{C,j}\le M-x_{C,j}$ put
$$
  b_f^*=b_f+\sum_D A_{fD} H_{D,j},\qquad
  c_f^*=c_f-\sum_D B_{fD} H_{D,k}.
$$
Suppose we enter $D$ on a completed departure using its
segment between $j$ and $k$, with coefficient $z$ on
the $j$ endpoint given by the division for $D$. Use the
direct convention in (5) if $F$ is bypassed. Then the
mean on completed departure is
$$
                      G_f=x_C+b_f^*e_j-c_f^*e_k .             \tag{7}
$$
Indeed the baseline mean does not change during play in
$F$ by (3) and bounded stopping, and the increases have
exactly the coefficients (5). In particular $b_f^*$ is
at most $M-x_{C,j}$. We have $c_f^*>0$ by (6).

Choose the greatest fixed point of
$$
           H_{C,j}\longmapsto
                 \frac{b_f^* H_{C,k}}{c_f^*+H_{C,k}}          \tag{8}
$$
with all coordinates updated together. As in C (7), the
map is continuous and increasing in the weak sense on the
box. Start at its top and iterate down. In each region
the resulting heights are all positive or all zero.

For a zero region the product of $b_f^*/c_f^*$ around
its cycle must be one. It is at least one by (4).
If strictly larger, freeze the starred coefficients and
solve (8) just in that cycle for positive heights by taking
reciprocals. The full affine recursion has positive constant
and slope below one. The solution lies in the box and
raising these zero coordinates to it gives a vector bounded
above by its image, contradicting greatestness. Hence
$b_f^*=b_f$ and $c_f^*=c_f$ there. The outgoing means (7)
can then be combined to give $x_C$ by positive weights
$w_f$ summing to one with $w_f c_f=w_{f^+} b_{f^+}$,
where $f^+$ is the next edge. Run one combined list in
this region as in C, retaining each trial's source list
for the divisions on its departure.

### Starting anywhere on a side

Write $U_j=x_C+H_{C,j}e_j$ locally in a positive region.
With $\rho_f=H_{C,k}/(c_f^*+H_{C,k})$ the price at
$0\le z\le1$ on the side is
$$
        zU_j+(1-z)U_k=z\rho_f G_f+(1-z\rho_f)U_k.              \tag{9}
$$
Thus start with departure probability $z\rho_f$ in this
position and advance to the full next position on survival.
For $z=0$ go straight to the latter. If the side is oriented
oppositely at a destination, use $1-z$ in its own orientation.
All subsequent positions until departure are full positions.

Here is the prescription at integer accuracy parameter $n$.
Use C's blocks, with travel slack $1/n$. In a positive
region use $n$ blocks in the current position, each with
departure probability
$$
                          t=1-(1-z\rho_f)^{1/n}
$$
and with $z=1$ at a full position. In a zero region repeat
the combined list in blocks of departure probability $1/n$
until departure. To recall the construction, at each trial
$e$ of weight $\lambda_e$ in order, give it conditional
departure probability $t\lambda_e/(1-t\sum_{a<e}\lambda_a)$.
Divide this number by the probability of departure under
the full switch and take the root of order the number of
switching players. Use the result as each switch probability
independently. Travel to the next trial on any internal
outcome. This realizes the list weights exactly and is
feasible for all large $n$ uniformly in $z$, since the
finitely many $\rho_f$ are strictly below one.

From any entry in a positive region there is a uniform
positive chance to survive the possible initial partial
position, then depart at any specified list within one
full circuit. This uses both $\rho_f>0$ and $1-\rho_f>0$.
The zero lists also retain all positive transitions.
Thus there is a geometric tail in blocks of completed
departures for the number until termination by the path
condition. The expected number of positions per region
visit is uniformly bounded by the chance of departure
over a full circuit, counting a combined zero list as
one position. Therefore the expected number of actual
trials is $O(n)$. Travel terminates almost surely for
each $n$. The visits to $F$ have uniformly bounded expected
length by transience there.

These arguments cover histories on which $z$ depends on
the entire preceding intermediate play. On entry into
$F$ after list $f$ run the divisions for all possible $D$
in parallel, updating their numbers on the same observations.
Use only the number for the realized destination on exit.
The other updates introduce no signals. During this play at
$s$ with current division numbers $u_D$, the promised vector
is
$$
        x_s+\sum_D\big(u_D H_{D,j}e_j+
                         (p_s^D-u_D) H_{D,k}e_k\big).         \tag{10}
$$
It is the mean of the prescribed entry prices on exit from
$F$ by (3) and Lemma 1. Moreover its one-step expectation
conditional on **any supported own action** matches the
current coordinate of its owner by (1) and (3).
Equations (7) and (9) and the zero-list balance show the
promised entry prices are the true conditional terminal
means. For example stop after a bounded number of positions
using their promised values on survival. Iterated expectation
gives the starting price, and the survival term vanishes
by boundedness and almost sure termination.

### Uniform incentives

During play in $F$ the test $Q\le V$ holds and own-action
increments are zero by (10), where $V$ is the conditional
terminal mean. For solo trials of $f$ the mover is outside
$\{j,k\}$, so the increases on departure do not change the
mover's conditional mean at all. Both ends of the current
side also preserve this coordinate. Thus C's within-block
estimates apply, including for a partial first position.
Explicitly, at each surviving block boundary the price
lies on the side by (9) with the remaining departure
probability, or equals $x_C$ for a zero list. Within each
block the prices on survival differ by $O(1/n)$ from its
surviving endpoint since $t=O(1/n)$. Consequently on all
positive histories $Q\le V+o(1)\mathbf1$ by the trial
tests, continuity and travel. At original supported actions
and solo switches the owner's conditional mean increment
is $O(1/n)$. For a switch in a group of $m\ge2$ it is
$O(n^{-(m-1)/m})$ since the remaining switches are necessary
for departure. The action itself has probability $O(n^{-1/m})$.
Summed over the $O(n)$ expected trials, the expected squares
of the own-action increments tend to zero. Travel increments
are zero. Applying V, Theorem 1, proves the result.

## Consequence for three players

Use the stationary sequence and partition of
[P](CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
under failure at every live state, as in C's application
to P. Suppose all positive-weight trials are solo and each
mover's group of trials hurts someone in conditional average
at the comparison prices. Then group by mover as in C.
All groups occur at each trial part and their changes give
a directed three-cycle of the form (4). The product condition
follows by multiplying the three inequalities matching the
positive weighted change in each coordinate with its negative
counterpart. Adjacency in any other three-cycle is automatic.

The bounded-visit states form a transient $F$ using the
limiting products since in the graph of C's application
each part has a path to a terminal. The products satisfy (3)
and the remaining path requirement follows by contracting
the portions in $F$. Thus the divisions (1) with (6) **must
be infeasible**. Otherwise the theorem gives a solution at
a trial part, and there is at least one such part by P.
This is a joint linear test on the given data. In particular
with probabilities invariant under the relevant supported
actions as in C, one can take the entire share for $j$ by
(1), since the probability of eventual arrival in $D$
is then unchanged conditional on $a_j$. Here even the
first-step probabilities can vary for every player.

## An example with mixing at the intermediate state

Take three players indexed cyclically and two live states
$A,B$ with baseline zero, current payments $-1$ and menus
$\{0,1,2\}$. At both states unanimous action 2 goes surely
to the other live state. Otherwise treat 2 as 0 in the
following rules.

* At $A$, if nobody plays 1, play returns to $A$. A solo one by $i$ leads
  to $B$ with probability $1/4$, otherwise to a terminal
  paying $\tfrac43(2e_{i+1}-e_{i-1})$. Several ones
  terminate at zero.
* At $B$, for the resulting binary profile $a$, go to $A$
  with probability $d(a)=1/3+(a_1+a_2+a_3)/9$ and otherwise
  terminate at
  $$
                      \frac{(-1)^{a_1+a_2}}{1-d(a)}(1,-1,0).
  $$

Use all zeros at $A$ and independent fair binary choices
at $B$. All unilateral expected successor baseline payments
are zero for each owner, by the cancellation of the factor
$1-d(a)$ at $B$ and fairness of the other binary action.
Thus $P\le0$ by the discounted upper comparison with zero
using these opponents, and the $Q$ tests hold. These products
give (3) and the required trial product. The two live states
together are an end component properly containing $\{A\}$.

Every player at $B$ changes the chance of reaching $A$ by
varying supported actions. The ratio of maximum to minimum
probability is exactly two, so use equal shares. There
is a three-cycle at $A$ with $b_f=2,c_f=1$ at every edge.
The probability of reaching $A$ via $B$ on each departure
is $1/8$, so both coefficients in (5) are $1/16$. With
$M=3$ condition (6) holds. The common height $H=8/7$
solves (8) since
$$
                 H=\frac{(2+H/16)H}{1-H/16+H}.
$$
This positive solution suffices directly in (9). By (10)
the intermediate state reached from a list with indices
$j,k$ has value $(2/7)(e_j+e_k)$. The public actions at
$B$ select the starting point on the next side. Always
entering its $j$ vertex instead would give a strictly
positive difference between player $j$'s conditional
values on the two supported actions at $B$.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The impossibility of some divisions in Lemma 1 concerns
only the prescribed products and the specified form of
the two shares. It does not establish failure of the
equilibrium conjecture.

**Next question.** Can one vary the intermediate products
or the baseline prices to overcome the obstruction when
both recipients can separately prevent arrival?
