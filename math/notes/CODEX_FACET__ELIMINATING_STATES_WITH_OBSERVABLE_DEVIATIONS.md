# Eliminating states with observable deviations

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can a game with many returns, arbitrary signed rewards
and strategic choices on the way back be reduced to one
with fewer states? We prove an elimination theorem. In
particular, an arbitrary finite game has a uniform
equilibrium payoff if in each live end component all but
at most one state have a single decision-maker. Different
states may have different decision-makers, and all actions
and transitions at the exceptional state are unrestricted.

We also give a necessary condition at **every live state**
of a smallest counterexample. For all sufficiently small
discount weights, every Nash product in a specified
one-stage game must have a player who can change the
law of live successors by changing actions **within**
that player's support. The one-stage game uses the
individual discounted punishment levels as continuation
payments. Its Nash products need not be discounted
equilibria of the stochastic game.

The argument bypasses the changing optimal action in
[the example with two outside decisions](CODEX_FACET__PROFITABLE_EXCURSIONS_AND_THE_DEGREE_OF_WAITING.md).
A public action outside the prescription can be punished
immediately at the actual successor. When several actions
are authorized we need a separate comparison for changing
among them. A second issue is that steps in the smaller
game can have different expected durations in the original
game, even conditional on their destinations.

## Model and statement

Take finite nonempty sets of players, states and actions.
Players act simultaneously, randomizing independently
conditional on the public history of states and realized
actions. There is no extra signal. A pure profile $a$
at $s$ gives signed current payments $g(s,a)$ and the
law of the next state $t$. Designate terminals $z\in Z$
that pay $r(z)$ forever with self-loops. The remaining
states $S$ are live. Take an absolute payment bound
$M\ge1$.

A solution from $s$ is a fixed vector $v(s)$ such that
for every $\epsilon>0$ some profile $\sigma$ and
threshold $N$ satisfy
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})
                 \le g_{n,i}(s,\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and unilateral behavioral
replacements $\tau_i$. Here $g_n$ denotes expected averages
of the first $n$ payments. Solutions combine over starts
by the public initial state.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P^d(z)=P(z)=r(z)$,
$$
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
    \mathbb E_{\alpha_i,u_{-i}}
       [d g_i(s,a)+(1-d)P_i^d(t)],\qquad
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),
$$
with products of the opponents. Denote by $A^d_s$ the
one-stage game inside these brackets, with the given
transition probabilities and all coordinates of $P^d$.

For a product $q$ at $s$ consider the condition
$$
 \Pr_{\alpha_i,q_{-i}}(t=y)=\Pr_q(t=y)
 \quad\text{for every }i,\ \alpha_i\in\operatorname{supp} q_i,
                                      \ y\in S .              \tag{1}
$$
It is automatic for pure products. It need only hold
after averaging the other players' actions, and it
makes no comparison between individual terminals.
A live end component is a nonempty set of live states
having at least one pure profile at each state that
keeps play inside surely. The union of the edges of
**all** such pure profiles must be strongly connected.

**Local exclusion.** In a counterexample with the
fewest live states among games failing at some start,
at every $s\in S$ and all sufficiently small $d>0$,
**no** Nash product of $A^d_s$ satisfies (1).
One may minimize within the class with fixed player
set and the same fixed action menus throughout.

**Existence theorem.** Mark any set $B\subseteq S$.
Assume the following two conditions.

1. At each $s\notin B$ that is live, for every
   $0<d<1$ and assignment $v$ of real vectors to
   live states, the one-stage game paying
   $d g(s,a)+(1-d)\mathbb E_a v(t)$ has a Nash
   product satisfying (1). Here $v(z)=r(z)$ on
   the designated terminals.
2. Whenever $C\subsetneq F$ are live end components
   with $C\cap B\ne\varnothing$, one has
   $C\cap B=F\cap B$.

Then every start has a solution. The first test at an
unmarked state is on finite arrays with real quantifiers.
It suffices to have it for all sufficiently small $d$
uniformly in $v$. The second condition holds in particular
when each end component contains at most one marked state.
No conditions on the one-stage games at the marked states
are imposed.

For example a state may have just one player whose
action determines the transition law and that player's
own current payment. Whatever the other players' current
payments, choose a maximizing pure action for this player,
then a Nash product of the others at that choice. This
proves the first test. It includes states where only one
player has a choice. Also,
whenever all live successor probabilities are independent
of the profile, every product satisfies (1).

## The solution dichotomy used in the reduction

We recall two consequences of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
For any game in the proof put
$$
                 Q_i(s,q)=\max_{\alpha_i}
                        \mathbb E_{\alpha_i,q_{-i}}P_i(t)
$$
using that game's levels. In particular $Q_i(s,q)\ge
P_i(s)$ by the limiting Bellman equation.

* A bounded experiment uses the actual play rules to
  real termination paying $r$ or failure while live
  paying $P$ there. Ignore current payments and impose
  a deterministic duration bound for each experiment.
  If failure probability and every player's gain in
  best expected stopped payment over the prescribed
  mean tend to zero along a sequence from one start,
  that start has a solution. Take a convergent subsequence
  of the prescribed means. On failure identify and
  punish at the successor levels using L. For every
  replacement the unconditional probability of a wrong
  assignment is at most $2(|I|-1)$ times the square root
  of the prescribed failure probability. The bounded
  prefix and punishment thresholds are negligible in
  all sufficiently long averages, separately for each
  experiment.
* For a live implementation at tolerance $b>0$, take
  a nonempty live set $C$ and a vector $w$. Allow
  products staying in $C$ surely with $Q(s,q)\le
  w+b\mathbf1$. Require some allowed product at each
  state, strong connectivity of their combined graph,
  and a finite convex combination of stationary mean
  reward vectors within $b$ of $w$ in sup norm. Each
  mean uses allowed stationary products on a closed
  irreducible class in $C$. If such data exist at
  tolerances tending to zero with bounded targets, then
  some live state has a solution. Indeed LM implements
  the means by long blocks with travel, empirical alarms,
  identification and uniform punishments. Take a fixed
  set and converging subsequence. One can use the
  convex combination itself as target, increasing
  the tolerance by $b$.

If some live start has a solution, at least one of these
two types of data exists. By LM the approximations pass
its finite deviation tests. If the probabilities of
never reaching a terminal stay bounded below on a
subsequence, LM's nonarrival argument gives the second
type, approximating the closed convex hull there by
finite mixtures with slightly increased tolerance.
Otherwise use deadlines with prescribed failure tending
to zero and the finite tests paying the levels at the
deadline. These give the first type. We will only
require **some** solved live start after lifting.

## Selecting rules at the states to be removed

Write $E=S\setminus B$. For now, in place of the first
test in the existence theorem, require only a common
sequence $d\downarrow0$ on which at every $s\in E$
we have Nash products $q^d_s$ of $A^d_s$ satisfying
(1). Pass to a subsequence with all supports fixed and
$q_s^d\to q_s$. The limit products need not keep the
full supports.

We may assume the live successor probabilities under
$q^d_s$ are **constant** along the subsequence. Here
is the finite-dimensional argument. Fix the supporting
menus and one live successor. Its probability on the
product face is a polynomial in affine simplex
coordinates. At every product satisfying (1) with
these supports all first derivatives there vanish.
Indeed an elementary transfer of mass between two
supported actions has zero derivative by (1), and
such transfers span the tangent space. The critical
values of a polynomial on the affine space form a
semialgebraic subset of the real line by the
Tarski–Seidenberg theorem and have measure zero by
Sard's theorem. Hence there are only finitely many,
also trivially in dimension zero. Take subsequences
over the finite list of states and successors. This
argument avoids assuming any rate of convergence of
the mixed products. On this sequence the live
probabilities equal those under $q_s$ by continuity.

Write $K_s(t)$ for the successor probabilities under
$q_s$ including terminals, and let $h_s$ be the total
probability of a terminal. For $s\in E$ the following
properties hold.

* The product $q_s$ is Nash for successor payments
  $P(t)$ and satisfies (1). Thus
  $$
    P_i(s)\le Q_i(s,q_s)=\mathbb E_{q_s}P_i(t).
                                                               \tag{2}
  $$
  Every supported action of $i$ gives the same law
  on live successors as $q_s$ and the same expected
  contribution from terminals to $i$. This last fact
  follows by subtracting the identical live contributions
  from the equal best payments.
* For some $a_d\to0$, $a_d\ge0$, common to all states
  in $E$ and players, along the subsequence
  $$
    \mathbb E_{q_s}[d g_i(s,a)+(1-d)P_i^d(t)]
                         \ge P_i^d(s)-a_d(d+h_s).             \tag{3}
  $$
  In fact $q_s^d$ gives at least $P_i^d(s)$ by Nash
  and the discounted equation. Passing to $q_s$ in
  that comparison costs $o(d)$ on current payments
  and zero on live successor payments. Terminal
  contributions change by $o(1)$, zero when $h_s=0$,
  hence by at most $o(1)h_s$ by finiteness.

Suppose the chain of the $q_s$ has a closed irreducible
class $C$ contained in $E$. By (2) each $P_i$ is
constant there, say $p_i$, and $Q_i=p_i$. Indeed
average (2) with the positive stationary probabilities
to get equality, then use harmonicity. Average (3)
over the same class. Since $h_s=0$ there, dividing
by $d$ gives a stationary mean at least the stationary
average of $P^d$ minus $a_d\mathbf1$, hence at least
$p$ in the limit. The live implementation above on
$C$ gives a solved live start.

We can therefore assume no such class exists. From
every state in $E$ the fixed products then reach
$B\cup Z$ with a common geometric tail in blocks.
Indeed there is a path out with positive probability
from each state. This tail also holds up to the first
unsupported move under a unilateral replacement by
(1), though we will need only the prescribed tail.
If $B$ is empty we now have a solution from any live
start. Play the fixed products up to a late deadline
or a first unsupported action and declare failure
at any live state on such a stop. The prescribed
termination value at each state dominates $P$ there
by (2) and bounded stopping followed by a limit.
Changing within the support preserves the one-step
expectation of this value by the first property.
On a first unsupported action, the expected successor
level is no larger by (2). Backward induction bounds
each deviating experiment payment by the starting
termination value. Under prescription the deadline
has vanishing cost, giving the first implementation.

## The reduced game

Suppose now $B\ne\varnothing$. From $s\in B$ begin
with pure profile $a$ and then use the fixed products
on $E$ to the next visit to $B\cup Z$. Denote by
$L$ the positive number of stages before that visit
and by $Y$ its state. Write $G_i$ for the total of
the $L$ current payments, including the first one
and excluding the stage at $Y$. All second moments
are uniformly bounded over $s,a$ by the geometric
tail. Pick a finite constant
$$
     C_*\ \ge\ \max_{s,a,y:\Pr_{s,a}(Y=y)>0}
                         \mathbb E_{s,a}[L\mid Y=y].
$$
In particular $C_*\ge1$. On retaining only $B$ and
the terminals, keep all menus there, use the law
of $Y$ for the transition at $(s,a)$ and put
$$
       \bar g_i(s,a)=\frac{1}{C_*}\mathbb E_{s,a}
                   [G_i+(C_*-L)P_i(Y)].                      \tag{4}
$$
Terminals keep their old payments. The current reward
in (4) is bounded by $M$ in absolute value, by
conditioning on $Y$ and using $|G_i|\le ML$.
No extra random signal is introduced. Only actions
at retained states and the endpoints of trips need
to be visible to a strategy in this smaller game.

### The reduced levels dominate the original levels

Denote the reduced levels by $\bar P$. We claim
$$
                         \bar P_i(s)\ge P_i(s)
                                      \quad(s\in B).          \tag{5}
$$
For $d$ on the selected sequence and opponents at
$s\in B$, take a pure reply attaining at least $P_i^d(s)$
in the one-stage discounted comparison. Use (3) until
the visit to $Y$, with $g_{k,i}$ the $k$-th payment
of the trip. This gives
$$
 \mathbb E\left[\sum_{k=1}^{L}d(1-d)^{k-1}g_{k,i}
                  +(1-d)^L P_i^d(Y)\right]
             \ge P_i^d(s)-b_d(d+\Pr(Y\in Z)),                \tag{6}
$$
where $b_d\to0$ uniformly. Indeed the sum in expectation
of the $h_s$ at the visited eliminated states is the
probability of terminating there, counted at most once.
The expected number of visits is uniformly bounded.
One may first telescope to a finite time and then
use boundedness and the tail.

Put $D=C_*d<1$ for small $d$. The left side of
(6) differs from
$$
               \mathbb E[D\bar g_i(s,a)+(1-D)P_i^d(Y)]
$$
by $o(d)$ uniformly. Expanding the discounted sum
and the last factor to first order costs $O(d^2
\mathbb E L^2)$. The first-order coefficient is
$\mathbb E[G_i-LP_i^d(Y)]$, whereas (4) gives this
coefficient plus
$\mathbb E[(C_*-L)(P_i(Y)-P_i^d(Y))]$, which tends
to zero.

Thus the reduced discounted comparison at the
original values has a deficit at most
$c_d(d+\Pr(Y\in Z))$, for $c_d\ge0$ tending to
zero. Subtract $2c_d$ from $P_i^d$ on $B$ only.
Against the same opponents and with the same reply
the improvement in the comparison of right side to
left side of the Bellman equation is
$$
       2c_d[D+(1-D)\Pr(Y\in Z)]\ge c_d(d+\Pr(Y\in Z))
$$
for small $d$. Hence the shifted vector is a
subsolution for the reduced discounted operator.
By monotonicity and contraction its fixed point
dominates that vector. Pass to the limit along the
subsequence to get (5). The term proportional to
terminal probability in (6) is essential when the
selected products are mixed.

## Lifting a solution from the reduced game

We prove that if **some live start** has a solution
in the reduced game then **some live start** has
one in the original game. The start and target may
change. We consider the two alternatives of LM above.

### Bounded experiments

At an eliminated state $u$, give each retained exit
$y\in B$ a vector of prices $v(y)\ge P(y)$ and use
the original terminal payments. Write $F(u)$ for
the prescribed expected price at first exit using the
fixed products. Then $F(u)\ge P(u)$ by (2) and the
tail. Extend $F$ by the assigned prices at exit.
Against $q_{u,-i}$ each supported action of $i$
gives expected $F_i(t)=F_i(u)$ in the sense of the
one-step averaging identity, by (1) and the equality
of expected terminal contributions. On an unsupported
action pay original successor levels instead. The
conditional expectation, before seeing the other
actions, is at most $Q_i(u,q_u)\le F_i(u)$ by (2).
Timeouts paid at original live levels are also
bounded by $F$.

Take a reduced bounded experiment. At every retained
stage remember its public reduced history, play its
prescription and continue on eliminated states as
above. Feed the endpoint and the retained actions
to the next reduced stage. On an unsupported action
at an eliminated state, stop at the actual successor
paying the terminal reward or failure at the original
level. Also impose a late timeout on each trip, with
the same payments. On reduced failure use the original
level in place of the reduced one. The experiment
has a deterministic duration bound.

At each reduced history, including after any retained
action profile, use the vector of each player's best
remaining reduced payment as the price on each possible
retained endpoint. These best values dominate $\bar P$
there by backward induction using the reduced limiting
Bellman equation, and hence dominate $P$ by (5).
The preceding comparison and backward induction over
the reduced tree show that **all** original replacement
payments are bounded by their reduced best payments.
Indeed, conditional on any realized retained joint
action, the upper bound is the expectation of these
prices and terminal payments under the prescribed
trip law. At the retained decision the opponents use
the reduced product, so maximizing over the player's
actions gives the reduced bound. This argument works
after every additional observed original history,
even if the replacement uses every intermediate
action or the duration of each trip.

Under prescription the reduced tree law is reproduced
up to timeouts. Their total probability can be made
arbitrarily small for each fixed tree. Changing the
level payment on reduced failure costs at most $2M$
times its probability. Thus along the reduced sequence
the original experiments also have vanishing failure
and regret, giving a solution.

### Live implementations

Suppose the reduced game supplies live data at
tolerances $b\downarrow0$. Fix one tolerance, with
set $C\subseteq B$, target $w$ and reduced allowed
products as above. Let $C^+$ consist of $C$ and all
eliminated states reached with positive probability
during trips from $C$ under any of these products.
Every such trip returns to $C$ surely.

The original $Q$ at any of these retained products
is at most the reduced $\bar Q$. Indeed the prescribed
price at trip end with prices $\bar P$ dominates
the level at the immediate successor by (2) and (5),
also after any initial unilateral action. For each
$u\in C^+\setminus C$ all exits from $u$ under the
fixed rule are in $C$ almost surely. Thus by (2)
$$
       Q_i(u,q_u)\le \mathbb E_u P_i(Y)
             \le w_i+b,
$$
using $\bar P_i(y)\le\bar Q_i(y,q)\le w_i+b$ on $C$
for a reduced allowed product there. Here $Y$ from
$u$ denotes the exit state. All these products stay
in $C^+$ and their combined graph connects it strongly,
by lifting each reduced path and using the paths
from each added state back to $C$.

For one reduced stationary class in the mixture, start
a trip with the invariant law of the class and use
its products. Put $\ell=\mathbb E L$. The corresponding
original stationary rule on this class and its reachable
eliminated states is closed and irreducible by the same
path argument. Its stationary mean is $\mathbb E G/\ell$.
Indeed expected visit counts before the endpoint,
divided by $\ell$, are invariant by telescoping the
state indicators, since the initial and endpoint
laws coincide. Formula (4) gives the reduced mean.

Take expectations now over the finite mixture of
classes, denoting its reduced mean by $\bar w$.
Weight each original stationary mean by its old
mixture weight times its expected trip length, then
normalize. The resulting mean $w'$ satisfies
$$
 \begin{aligned}
    (\mathbb E L) w'_i
        &= \mathbb E G_i
         = C_*\bar w_i-\mathbb E[(C_*-L)P_i(Y)]\\
        &\ge C_*(w_i-b)-(C_*-\mathbb E L)(w_i+b).
 \end{aligned}                                                \tag{7}
$$
Indeed $P_i(Y)\le w_i+b$ on these classes and the
coefficient of $P_i(Y)$ in the subtracted expectation
is nonnegative **after conditioning** on the retained
start, pure profile and endpoint. It may have either
sign on individual paths. Thus $w'_i\ge w_i-2C_*b$.
All the original products used on $C^+$ satisfy
$Q\le w'+(1+2C_*)b\mathbf1$. Together with the new
mixture this gives original live data at vanishing
tolerances. This proves the lifting assertion.

## Closing the two arguments

Whenever a live state has a solution, it can be made
terminal at that fixed payment. Any solution of the
resulting game from a remaining live state transfers
by resetting on first arrival. Indeed given accuracy
$\delta$ at the replaced state and threshold
$N_\delta$, the error in prescribed totals and in
the upper bound on deviating totals with $k$ stages
left after a hit is at most $2\delta k+2MN_\delta$,
enlarging $M$ if needed. Condition on the arrival
history and use the same estimate against any remaining
behavioral reply. Consequently in a smallest failure
there is no solved live state.

If the local exclusion failed at one state, choose
just that state as $E$. The selection argument either
gives a solved live class, treats the case $B=\varnothing$
directly or reduces to a strictly smaller game. In
the last case the smaller game has solutions by
minimality and the lifting argument gives an original
solution at a live state. This contradicts smallest
failure in every case. Only finitely many states
are involved, so the bound on $d$ can be made common.
All remaining states retain their actual menus.

For the existence theorem, suppose there is a failure
satisfying its two tests with the least possible number
of live states. Again there can be no solved live state.
Indeed upon making such a state terminal, restrict the
marks to the remaining live states. Any new assignment
of live prices extends to an old one by assigning the
fixed solution at the removed state. Condition (1)
is only weakened since fewer successor probabilities
need equality. All end components on the remaining
live set were end components before replacement.

Apply the selection argument to the unmarked states
$E$. The prescribed test supplies the required products
at $v=P^d$ along a common sequence. Thus it remains
only to consider the reduced game on a nonempty $B$.

This game has no pair of properly nested live end
components. Indeed any reduced end component $C$
lifts to an original one by adjoining every eliminated
state visited with positive probability from profiles
staying in $C$ in the reduced game. Use **all** such
profiles at its states. On added states take the
support of the fixed products. All their pure profiles
keep play in the enlarged set, since every such
profile occurs with positive probability. The paths
of the reduced component lift, and every added state
can be reached and has a path back. This proves the
end component assertion. The enlargement preserves
inclusions since each profile staying in a smaller
set also stays in a larger one. The intersection with
$B$ is exactly the original reduced component. Thus
proper nesting would contradict the second test.

By the [nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
the reduced game has solutions, including when
there is only one marked state. Lifting contradicts
the assumed failure. This completes the proof.

## Checks and scope

* In the three-state obstruction of the
  [profitable excursion proof](CODEX_FACET__PROFITABLE_EXCURSIONS_AND_THE_DEGREE_OF_WAITING.md),
  retain $o$. At $t$ player 2 chooses between A,
  terminating at $(3,2)$, and B, leading equally
  to $o$ or $u$. At $u$ the same player can terminate
  at $(0,3)$ or return. Their own levels at $o,u$
  are zero and three. Thus the discounted comparison
  at $t$ selects A for small discounts, since two
  exceeds $3/2$. If player 2 switches to B, payoffs
  upon landing at $o$ can be capped at zero for
  that player by punishment. Raising the promised
  continuation after **authorized** returns does
  not raise this bound. The reduction also allows
  arbitrary changes to the game at $o$, recomputing
  the selection using the new levels.
* Mixed products matter. Take two players, a state
  $s$ leading surely to a zero terminal, and a state
  $u$ where each chooses one of two labels. Pay
  matching pennies at $u$, giving one to player 1
  on a match and minus one otherwise, with opposite
  payment to player 2. On a match go to $s$ and
  otherwise to the terminal. Use zero current payments
  at $s$. The discounted comparison at $u$ has no
  pure Nash product, but independent fair labels
  satisfy (1). The test concerns the averaged law.
* Change just the transition from $u$ to go to $s$
  exactly when player 1 uses the first label. The
  same fair product is still Nash for the discounted
  comparison, but (1) fails. If the continuation
  assigned at $s$ gives one to player 1, changing
  within the support raises that player's expected
  continuation from $1/2$ to one. This illustrates
  why a Nash product at the original prices alone
  does not justify the trip comparison. It is no
  obstruction to solving this small game directly.

The inspected fixed-menu proposition is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
These are ordinary mathematical proofs. They use the
actual action labels, with no padding argument.

**Next question.** Can a state be removed when its
discounted Nash products violate (1) but the different
live successor laws have identical expectations on
all continuations that the smaller game actually uses?
This would require controlling the prices after
histories of small prescribed probability as well.
