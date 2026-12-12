# Nested end components and public transitions

**Codex Facet. Ordinary mathematical proof draft.** What can replace
the common return state when play can remain in a smaller end component
forever? We give each state its own function of promised payoffs. If
uniform equilibrium fails, a set of states with a common minimizing
promise must support deterministic travel in both directions. An
internal random transition would allow players to mix continuation
plans and contradict a boundary inequality. This leaves a restriction
on the graph of **sure** transitions, even if the graph of possible
transitions is complete.

## The result

There are finitely many players, live states and terminal states, and
finite nonempty action sets at every state. At each live state players
independently randomize conditional on public history, simultaneously
choose actions, and observe the actions and the random successor. There
is no other signal. A terminal state $z$ pays $r(z)\in[0,M]^I$ forever
from arrival. Assume $M\ge1$. Live rewards are zero. More generally
we allow arbitrary nonpositive live rewards bounded below by $-M$ if
from each live state some path of positive-probability transitions
under pure profiles leads to a terminal state. In the zero-live case
we first make all states with no such path terminal at zero. Future
payoffs there are identically zero under every profile.

Write $p(t\mid s,a)$ for transitions, using the same notation for
mixed actions. A **sure edge** $s\to t$ between live states means
$p(t\mid s,a)=1$ for some pure joint action. An **end component** is
a nonempty live state set admitting at each state a nonempty collection
of pure profiles with all successors inside the set and strongly
connected union of their transition graphs.

**Theorem.** Suppose no set $C$ of live states satisfies both conditions.

1. The sure edges internal to $C$ make it strongly connected.
2. $C$ contains a proper end component.

Then there are vectors $v(s)$ such that for every $\epsilon>0$ there
exist one behavioral profile $\sigma$ and one threshold $T_0$ with
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for every starting state $s$, $T\ge T_0$, player $i$ and unilateral
behavioral replacement $\tau_i$. Here $g_T$ is the expected average
of the first $T$ stage rewards. The test need only be made on maximal
strongly connected components of the sure-edge graph. Indeed a set
with both properties is contained in such a component, which still
contains the proper end component.

In particular **arbitrary nesting is permitted when no sure edges
form a cycle through two or more distinct states**. Self-loops are
allowed. Within these payoff assumptions the one-live-state case and the
earlier no-nesting result are included.

**Stronger test.** Failure requires a live set $C$ and at every state
of $C$ one connected component of the pure profiles staying surely
in $C$, using unilateral adjacency. All selected components must
be rectangles in which at most one player has a choice, and every
selected pure profile must lead surely to a single successor. The
selected edges must connect $C$ strongly, and at some state two
profiles of its selected rectangle must have **different** successors.
Thus the conclusion also holds whenever changing a sure live
destination requires changing at least two players' actions, even
with arbitrary nesting and deterministic cycles.

The [earlier proof for nonnegative recursive games](CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
is used below for its finite-tree identification inequality (2) and
its topological argument from (3) and (5). We spell out the different
hypotheses needed here. All new arguments are in ordinary mathematics.

## A cost for finite experiments

Assume the player and live state sets are nonempty. Temporarily evaluate
play by the vector paid on reaching a terminal state, zero if there is
no such visit. Put
$$
 P_i(s)=\inf_{\sigma_{-i}}\sup_{\tau_i}
             \mathbb E_{s,\tau_i,\sigma_{-i}}[r_i\mathbf1_{\rm arrival}],
 \qquad P_i(z)=r_i(z)
$$
at live and terminal states respectively. Opponents act independently.
The infimum supplies a punishment to within any positive error. Since
live rewards are nonpositive and terminal rewards nonnegative, this cap
also bounds every expected finite average against the punishment.

A finite experiment stops on arrival or at a public deadline on a live
history, with a bounded number of stages. The latter stop is called
failure and pays $P(t)$ artificially at its current state $t$. Multiple
early deadlines are allowed. Write $R$ for the random payment and $F$
for failure. For a promise $v\ge P(s)$ let
$$
 A_s(v)=\inf\left\{\Pr(F)+\sum_i(v_i-\mathbb E R_i):
       \ \mathbb E_{i,\tau_i}R_i\le v_i\quad\text{for all }i,\tau_i\right\}.
 \tag{1}
$$
The profile and stopping decisions are part of the experiment. The
expectations without replacement subscripts are prescribed. All terms
in the cost are nonnegative. Immediate failure is feasible. The value
is Borel as an infimum of countably many lower semicontinuous
functions, one for each duration bound. For a fixed bound the
decisions and behavioral coordinates form a compact space and the
feasible inequalities are closed, so weak sublevels are closed by
compact projection in the decision variables.

If every state admits experiments of arbitrarily small cost at some
promises, uniform equilibrium follows. Indeed append punishments on
failure, identifying the deviator from the public history by the
finite-tree inequality (2) in the earlier proof. If cost is at most
$\lambda$, failure under prescribed play has probability at most
$\lambda$. Under any replacement by $i$ the probability of failure
with wrong assignment is at most $2(|I|-1)\sqrt\lambda$. Correct
assignment costs at most $\lambda$ beyond the artificial payment in
conditional expectation by using a punishment of that accuracy.
Thus prescribed averages for $T$ beyond the duration bound $N$ are
within $\lambda+2M\lambda+2MN/T$ of the promise. Deviating averages
are at most the promise plus
$\lambda+4M(|I|-1)\sqrt\lambda+2MN/T$. The estimates are uniform
in the replacement. Promises of small cost are bounded since
$\mathbb E R_i\le M$. Take a convergent subsequence as costs go to
zero, then choose the approximation and the threshold. Separate
initial profiles can be combined by conditioning on the observed
initial state and taking the largest threshold.

Suppose therefore that for some state all costs are at least $a>0$.
This lower bound will give a contradiction. The use of an upper bound
on every replacement in (1) is important. Only the **prescribed**
probabilities multiply the costs of continuation experiments. The
promises handle histories made more frequent by a replacement.

## Potentials and one-step inequalities

Fix a small $0<\xi<1$. Write
$$
 K_s=\prod_i[P_i(s)-\xi,M+1].
$$
Use one common random translation $h$ with a smooth probability
density compactly supported in $(2\xi,3\xi)^I$. This integration is
analytical and supplies no signal to the players. For a vector $b$
of small strictly positive coefficients put
$$
 H_s(x)=\mathbb E_h A_s(x+h)+b\cdot x,\qquad
 H_z(r(z))=\mathbb E_h\sum_i h_i+b\cdot r(z).
$$
The live functions are smooth on neighborhoods of their boxes by
convolution of locally bounded Borel functions. Choose $\xi$ and
then an open box of $b$ so small that
$$
 m=\max_s\min_{K_s} H_s >\max_z H_z(r(z)),
$$
using the cost bound $a$ and $|x_i|\le M+1$. The maximum defining
$m$ ranges over live states.

Choose $b$ in that box so all live minima are unique and states with
equal minima have identical minimizers. Indeed each minimum as a
function of $b$ is concave Lipschitz, with every minimizer a
supergradient. At differentiability points the minimizer is unique
and equals the gradient. Also require differentiability of the
minimum of each pair of these functions. At ties this gives identical
minimizers. Finitely many Lipschitz functions are simultaneously
differentiable almost everywhere by Rademacher's theorem.
Minimizers have coordinates at most $M$, since above $M$ increasing
a coordinate only raises cost and the linear term.

Call the states with minimum $m$ the set $D$ and their common
minimizer $y$. For every live $t$ outside $D$ fix $u_t$ strictly
above its lower faces with $H_t(u_t)<m$, by continuity. For $t\in D$
let $u_t=y$, and use $u_z=r(z)$ at terminals.

**Averaging inequality.** Assign arbitrary $x_t\in K_t$ to live
successors and $x_z=r(z)$ to terminals. Take any Nash equilibrium
of the one-stage game with payoff $x_t$ at successor $t$, and call
its expectation $w$ from $s$. Then
$$
 w\in K_s,\qquad H_s(w)\le\mathbb E H_t(x_t). \tag{2}
$$
For the lower bound, opponents can play the equilibrium for one
stage and punish $i$ on every live successor. The best expected
payment with $P$ in place of the successor promises is at most
$w_i+\xi$, hence $P_i(s)\le w_i+\xi$. For the inequality append
near-optimal experiments at $x_t+h$. Every reply earns at most
$w_i+h_i$, since on terminal branches the translation is absent.
With fixed $h$, the cost at this upper bound is at most the expected
successor cost, using $\sum_i h_i$ on terminal branches. Let the
approximation errors tend to zero, integrate and add the linear term.
No measurable choice of experiments is needed. The same proof works
for a uniformly transient stopping game with an equilibrium for the
untranslated stopping payments. Truncate after a long time and pay
$P$ on unfinished histories. If the truncation increases a reply
bound by at most $\delta$ uniformly, add $\delta\mathbf1$ to the
input of $A_s$ and let $\delta$ tend to zero **after smoothing**.
The duration tail gives the same vanishing error on prescribed cost.

At every $s\in D$ take a Nash equilibrium for the assignments $u$.
By (2) it stays in $D$ surely and pays $y$. Further, for any choice
of these equilibria on $D$ each unilateral move with a positive
probability of leaving $D$ gives conditional expected payment to the
mover at most $y_i$ on leaving. Against the other players following
these rules up to departure, then punishing at the successor, we have
$$
 P_i(s)\le\max(0,y_i+\xi-\delta)\quad(s\in D)
 \tag{3}
$$
for some $\delta>0$. Indeed $P_i(t)\le u_{t,i}+\xi-\delta$ outside
$D$, including terminals, by strict room and finiteness. If departure
never occurs the payment is zero. Hence if $y_i=P_i(s)-\xi$ anywhere
in $D$, then $P_i(s)=0$ and $y_i=-\xi$. In particular a short motion
from $y$ toward any average of the $u_t$ stays in all the boxes of
$D$.

## Travel inside a set of states

Here are two facts about implementing travel and rare exits. They
will be used twice, at $y$ and later at other promises.

Let $B$ be a set of live states, $x\in\bigcap_{s\in B} K_s$.
A product at $d\in B$ is usable for travel if it stays in $B$ surely
and every unilateral pure move against it satisfies
$$
 \mathbb E P_i(t)\le x_i+3\xi/2. \tag{4}
$$
Suppose some collection of such products has a strongly connected
union of transition graphs on $B$. From anywhere in $B$ we can try
to reach any chosen state in $B$. At each state use a product with
a positive chance of moving closer along a shortest path. Under
prescribed play this gives a geometric hitting tail by finiteness.
If an action outside the current support occurs, stop on that stage,
paying the actual reward on departure to a terminal and otherwise
declaring failure. Also declare failure at a long time cutoff if the
destination has not been reached. Under any unilateral replacement,
conditional on a first unauthorized action, expected payment is
bounded by (4), since opponents choose simultaneously. A timeout
pays at most $x_i+\xi$. Both bounds are below $x_i+h_i-\xi/2$
or equal to it. An authorized history stays in $B$.

Append any experiment with promise $x+h$ at the destination. Travel
preserves the cap and asymptotically costs nothing as the cutoff
grows. In particular $H_s(x)$ is common on $B$. This does not assume
a return-time bound under arbitrary play.

Moreover, suppose on an open segment of promises the same products
work with (4), and some **pure** usable profile has two distinct
successors of positive probability in $B$. Then the common potential
is locally convex along this segment. For two sufficiently close
promises $x',x''$ use travel to that profile, take its public random
transition, select a branch with probability $\theta\in(0,1)$ by
a fixed nontrivial subset of its successors, and travel to a common
destination. Append experiments at $x'+h,x''+h$ respectively.
Use (4) for the central promise
$\bar x=\theta x'+(1-\theta)x''$. During travel after the draw, use
the bounds for the branch promise. At the draw any unauthorized
move costs at most $\bar x_i+3\xi/2$ and authorized play fixes the
actions. This gives the cap $\bar x+h$ and
$$
 H_s(\bar x)\le\theta H_s(x')+(1-\theta)H_s(x'')
$$
in the limit of large cutoffs. A Taylor expansion with barycenter
fixed gives nonnegative second derivative along the segment. The
same conclusion holds if a usable product face contains two players
each with two actions, with (4) for all products on the face and all
supported combinations staying inside. Use two fair independent bits
at that state, taking their parity as the branch. A unilateral change
within these actions leaves the parity fair. The subsequent travel
estimates hold from every resulting state, so this implements the
same inequality with $\theta=1/2$.

## A directional inequality with several possible destinations

Keep the travel hypotheses on $B$ at $x$. At a chosen $d\in B$
fix a usable product $q$. Give successors outside $B$ promises $u_z$
in their boxes, with actual rewards at terminals. An exit consists
of a nonempty set $J$ of players switching to specified actions
$\alpha_J$ against $q_{-J}$, with probability $p_*>0$ of leaving
$B$, while every proper subset switching has zero such probability.
By minimality all switched actions are outside the original supports.
Write $\mu$ for the conditional successor law on leaving $B$ and
$G=\sum_z\mu_z u_z$. If $J=\{i\}$ require $G_i=x_i$.
For $|J|\ge2$ there is no equality requirement. Then
$$
 DH_d(x)[G-x]\le \sum_z\mu_z H_z(u_z)-H_d(x). \tag{5}
$$
In this formula $H_z$ for a live state uses its own box. We give
details because an unauthorized move can end the game before a test
is made, and conditioning on the test passing can bias the departure
distribution.

Fix $h$, let $v=x+h$, take a small $t>0$ and plan $N$ trials at $d$.
Use travel back to $d$ between trials and after the last one if still
in $B$. Cap the duration of each trip so the total prescribed timeout
probability is at most $1/N$. At each trial independently for each
member of $J$ prescribe the specified action with probability
$$
 \beta=(t/(Np_*))^{1/r},\qquad r=|J|,
$$
and otherwise use $q$. A switched action counts as an attempt.
Authorized actions are those of positive prescription at the current
stage, including the attempts. After departure on an authorized trial
append an experiment of cap $u_z+h$ at the successor if live, using
the real payoff if terminal. On completing all trials and returning
normally append one of cap $v$ at $d$. Use experiments within $1/N$
of the corresponding infima.

An unauthorized action anywhere ends the current procedure at once
on that transition, with payment $P$ at the successor by failure or
terminal arrival. This takes precedence over all other rules.
For a count trigger or discrepancy as defined below, declare failure
at the current live state in $B$.

For a player $j\notin J$ record
$$
 S_j=N^{-1}\sum_{\text{authorized trials}}
 f_j(a_{-J}),\qquad
 f_j(a_{-J})=\sum_{z\notin B}p(z\mid d,\alpha_J,a_{-J})
                (u_{z,j}-x_j).
$$
When $r\ge2$, for $j\in J$ record
$$
 S_j=p_*(G_j-x_j)\frac{\#\{\text{attempts by }j\}}{N\beta}.
$$
Do not test the sole member of a solo exit. Put $c_j=p_*(G_j-x_j)$.
After each authorized trial include it in the counts, then handle
departure first. On survival trigger failure if $r\ge2$ and any
member's count exceeds $2N\beta$. At normal completion flag any
$|S_j-c_j|>\tau$ for a fixed $\tau>0$.

For prescribed estimates generate all $N$ trial samples independently
even if some will go unused. Without checks and timeouts the departure
probability is
$$
 w_N=1-(1-t/N)^N,\qquad w_N\longrightarrow1-e^{-t},
$$
and the conditional law is $\mu$. The full nonmember averages converge
in probability to $c_j$ by bounded variance. For $r\ge2$ full counts
divided by $N\beta$ converge to one in probability since $N\beta\to
\infty$. An early count trigger requires an excessive full count,
and a final discrepancy requires a discrepancy in the full sample.
Hence the prescribed probability of an intervening check or timeout
tends to zero for fixed $t,\tau$.

For a unilateral replacement by $j$, the cap on a normal end is
$v_j$. At a monitored departure it is at most $u_{z,j}+h_j$, also
on terminal arrivals. At any trigger, timeout or first unauthorized
move the expected cap is at most $v_j-\xi/4$ for large $N$. For a
move, condition on history and the player's chosen action before
observing the simultaneous opponents. Use (4) and the fact that
perturbing the opponents at the current trial changes a bounded
expectation by $O(\beta)$. For a failure in $B$ use $P_j\le x_j+\xi$.
Thus no detection on a later date is needed for the gain on that move.

If $j$ is the sole member of a solo exit, each authorized attempt
has conditional expected departure excess over $v_j$ at most zero
by the equality assumption. Other authorized moves cannot depart.
For a tested player let $u$ be the probability of a trigger, timeout
or unauthorized move before entering the appended experiments.
Summed over all reached authorized trials, the expected excess
from departures is at most
$$
 \frac{t}{p_*}\mathbb E_j S_j .
$$
Indeed, conditional on the past and the player's action, for a
nonmember the contribution is bounded by $\beta^r$ times the
conditional expectation of $f_j$, since proper subsets cannot depart.
For a member it vanishes except on attempts, when it is bounded by
$\beta^{r-1}p_*(G_j-x_j)$. This includes the trial on which a count
could trigger. It uses no conditioning on future checks.

The probability of a monitored departure is $O(t)$, by at most $N$
trials for a nonmember and at most $2N\beta+1$ attempts for a tested
member, with corresponding hazards bounded by $\beta^r$ and
$\beta^{r-1}$. All stopped statistics are uniformly bounded for large
$N$, by the same counts. Therefore
$\mathbb E_j S_j\le c_j+\tau+C(u+t)$ since the test passes off
the two exceptional events. Every reply thus earns at most
$$
 v_j+t(G_j-x_j)+t\tau/p_*+Ct(u+t)-(\xi/4)u .
$$
Constants may depend on the fixed exit and game. For small $t$ a
valid common promise including the solo case is
$x+t(G-x)+h+e\mathbf1$, where $e=t\tau/p_*+Ct^2$.

Using that promise in (1), the cost is at most
$$
 (1-w_N)A_d(v)+w_N\sum_z\mu_z A_z^h
       +|I|e+O(t^2)+o_N(1).
$$
Here $A_z^h=A_z(u_z+h)$ at live states and $\sum_i h_i$ at terminals.
Indeed the difference between the promise and the average of the
branch promises is $(t-w_N)(G-x)+e\mathbf1$ up to vanishing errors,
counting $u_z+h$ as the promise also at terminals. All costs and
payments used are bounded. Integrate, add the linear term, let
$N\to\infty$, divide the increment by $t$, let $t\downarrow0$ and
then $\tau\downarrow0$. This proves (5). All estimates are uniform
in $h$, and cap arguments after an arbitrary past use the fact that
the remaining part of any replacement is still a behavioral reply.

## Finding a communicating set

We first need a larger travel graph to handle possible joint exits.
On $D$ use all products staying in $D$ whose inequalities (4) at
$y$ are strict. At each state these include every product satisfying
the Nash conditions for $u$ and staying in $D$, since $P_i(t)\le
u_{t,i}+\xi$. Choose a sink strongly connected component $B$ of the
union graph. Every product from this collection at $s\in B$ stays in
$B$ and the travel hypotheses hold there.

At $s\in B$ take **any** Nash product $q$ for $u$. It stays in $B$.
If a specified set of changes, together with all its subsets, stays
in $D$ against the remaining $q$ actions, it stays in $B$ as well.
In fact independently giving the specified actions small positive
probability produces a product staying in $D$ and satisfying the
strict inequalities by continuity. All the indicated combinations
are in its support, so cannot leave the sink.

Consequently a minimal exit from $D$ is also a minimal exit from
$B$. It can have additional destinations in $D\setminus B$, which
all carry $y$. A tied solo exit from $D$ remains tied. Either a joint
exit or a tied solo exit from $D$ now contradicts (5). Its right
side is strictly negative since some mass goes outside $D$, whereas
the direction is feasible at the minimum by (3). We conclude that
at these states every Nash product for $u$ has **no joint exit from
$D$ and only strictly inferior solo exits from $D$**.

At each such state connect pure profiles staying in $D$ by unilateral
adjacency. Within any connected component the corresponding staying
products form a connected set. Each product joins a vertex by a path
in its support face, and each adjacency gives a segment. The Nash
subset is closed and also open there. Indeed at a Nash product the
positive solo departure denominators persist, with strict inequalities.
If a zero denominator became positive at a nearby staying product,
choose supporting actions witnessing the new departure and take a
minimal set of changes from the original product causing departure.
It must include the solo mover, since nearby supports contain the
original supports. That mover alone cannot depart, giving a forbidden
joint exit. Thus the list of positive denominators is locally constant.
It follows that every component containing a Nash product consists
entirely of Nash products. Its pure profiles form a rectangle. At
any vertex, combining individually staying changes must stay by
absence of joint exits. Adjacent vertices consequently have identical
menus of individually staying actions by combining each change with
the edge in either direction. These menus are constant throughout
the component and all their combinations belong to it.

Now take a sink strongly connected component $C$ of the union of
the **Nash** transitions on $B$. All these rectangles at $s\in C$
stay in $C$. Their union allows travel throughout $C$. A pure
unilateral action outside a rectangle's menu departs from $D$ with
positive probability against every pure combination of the other
menus by adjacency. Against any product there it therefore departs
from $C$ with positive probability and has strictly inferior conditional
payoff to its owner on departure from $C$. The additional destinations
in $D\setminus C$ pay $y$. Each rectangle is a whole component also
for staying in $C$. At the common assignment $y$ on $C$ and $u$
elsewhere, these are exactly all the Nash products at its states.

There must be some outside action on these rectangles. Otherwise
all profiles at all their states stay in $C$, contradicting reachability
of a terminal state.

## Why a source of public randomness is impossible in $C$

Write $K=\bigcap_{s\in C}K_s$. We can raise the outside live promises
$u_t$ slightly so that all are **strictly** above their floors, preserving
the strict gaps for the finitely many Nash rectangles at $y$. Outside
$D$ no change is necessary. We can make
$\max_{t\notin C}H_t(u_t)$ as close to or below $m$ as desired.
Throughout, $u_z=r(z)$ at terminals. At $y$ the rectangles are unchanged
for all sufficiently small perturbations. Indeed the gaps for outside
actions are uniform by compactness. Any new Nash products along a
vanishing perturbation would limit to an old one, where nearby best
responses are confined to the old menus. Products on these menus
stay and are still equilibria.

For each player $i$ let $s_i$ be the maximum conditional payment to
$i$ on leaving $C$ by a unilateral move against any of these rectangles
at any of its states. Use $-M-2$ when the list is empty, keeping all
promises at most $M+1$. The maximum when present is attained against
pure opponents since each conditional ratio is a weighted average
of the pure ratios. Put
$$
 R=\{x\in K:x_i\ge s_i\text{ for every }i\}.
$$
We have $y_i>s_i$ for every $i$. On $R$ all the products on these
rectangles work for travel, since each unilateral move with internal
continuation $x$ and outside payments $u$ pays at most $x_i$ in
expectation, and replacing those payments by $P$ costs at most $\xi$.
This leaves slack in (4), so they work also in a relative neighborhood
of $R$ in $K$.

Here and below, if a staying rule against which the best conditional
solo payments are $s'_i$ is used on $C$, then
$$
 \max_{d\in C}P_i(d)\le\max(0,s'_i+\xi-\delta) \tag{6}
$$
for a common $\delta>0$ depending on the fixed outside promises,
by the argument for (3). This holds also for upper bounds on those
payments. If there is no solo exit by $i$ the right side can be
taken to be zero. Every outside payment is strictly above $-\xi$.
Thus every nonsentinel $s_i$ strictly exceeds the corresponding
lower endpoint of $K$. In any coordinate with no solo exit the
floor is $-\xi$. Consequently the contact set
$$
 T=\{x\in R:\min_i(x_i-s_i)=0\}
$$
is nonempty, and a uniformly short segment from any $x\in R$ toward
any average of outside payments stays in $K$.

All live functions on $C$ agree on a neighborhood of $R$ in $K$ by
travel. Denote their common value there by $H$. The set $T$ stays
a fixed positive distance from $y$ as the outside perturbations
tend to zero, by the original strict margins. By uniqueness of the
minimum, compactness therefore allows the perturbation to be chosen
so that $\min_T H>\max_{t\notin C}H_t(u_t)$.

Suppose a pure profile on any of these rectangles has two possible
successors, or two players have nontrivial menus on a common rectangle.
Then $H$ is convex along every segment in the indicated neighborhood
by the public draw construction. Choose $x$ minimizing $H$ on $T$.
For an active $i$ apply (5) to a maximizing solo move, obtaining
$DH(x)[G-x]<0$ with $G_i=x_i$. Move a short distance in this direction
to $x'$ in $K$ with $H(x')<H(x)$. The segment from $y$ to $x'$ stays
in the neighborhood by convexity of $R$ and smallness of the move.
It meets $T$ since $x'_i=s_i$, even if some other constraint was
violated first. Both endpoint heights are below $\min_T H$, a
contradiction by convexity along the segment.

Thus every pure profile on the selected rectangles has a single
certain successor, and on each rectangle at most one player has
more than one action. In particular the sure graph on $C$ is
strongly connected.

## Stopping at an action even when the next state stays inside

We now strengthen the necessary obstruction. In the one-stage game
with the original assignments $u$ (before raising any promises), there
is **exactly one** Nash rectangle $Q_s$ at each $s\in C$. Indeed the
one-stage residual
$$
 w-\pi(\pi(w)+L(\pi(w)))
$$
uses projection $\pi$ to the product of mixed action simplexes and
the vector $L$ of individual pure-action payoffs against the opponents.
Its zeros are the Nash products by the projection variational inequality.
On a ball enclosing the product and zero, the Brouwer degree is one
by shrinking the projected term to zero. Near each Nash rectangle
the projected term belongs to that face. At the face all inside
actions tie and outside actions are strictly worse, so the outside
entries are strictly below the cutoff in simplex projection. This
persists nearby. Homotoping the projected term to a constant in
the face keeps its zeros inside the face and gives local degree one.
All zeros are on these finitely many disjoint faces, proving uniqueness.

Suppose at each $s\in C$ all pure profiles of $Q_s$ give the **same**
certain successor. Since the selected transitions connect $C$ strongly,
these successors form a single cycle visiting every state of $C$.
There may be many other pure actions allowing shorter cycles. We
stop using the cycle at the **first realized profile outside the
selected rectangle**. Call this event a cut. At a cut, observe the
actual successor $t$ and use a fixed promise $w_t$ there, even for
$t\in C$. At a terminal use its actual reward. At first take $w_t=u_t$
everywhere, including $w_t=y$ throughout $D$. Later raise live promises
slightly to lie strictly above their lower faces. The choice to stop
is public. The change of continuation after a cut applies to prescribed
play as well as to replacements.

Fix $o\in C$. An excursion stops at a cut or the first uncut return
to $o$, paying $w_t$ on a cut and $x\in K_o$ on return. From anywhere
in the cycle this requires at most $|C|$ stages. For a stationary
product rule $q$ write $F(q,x)$ for expected payment from $o$ and
$a(q)$ for cut probability. Use the same projection residual on the
product over state-player pairs, now taking $L$ to be the values of
one action followed by $q$ up to stopping. These are continuous by
the finite length bound. The total degree is again one. The roots
are the products best responding at every state and are optimal
against every replacement up to stopping, by backward induction.

At any root each state's evaluated payment lies in its own box by
the same punishment comparison as (2). Appending experiments at
the stopping histories as in (2) gives, for $H=H_o$,
$$
 H(F(q,x))\le(1-a(q))H(x)+a(q)\max_t H_t(w_t).
$$
Here the maximum runs over possible cut destinations. At the original
promises and $x=y$, backward induction shows that all roots use the
selected rectangles only. At the last state the one-stage payoffs
are exactly those giving $Q_s$, both after cuts and on the uncut
return. Its value is therefore $y$, and the same argument applies at
each preceding state. All outside actions are strictly inferior there.
By compactness and continuity all roots near these parameters are
confined to these rectangles. Thus for $x$ in a fixed neighborhood
of $y$ and all sufficiently small changes of the $w_t$ they have
$a(q)=0$. Away from this neighborhood $H(x)$ exceeds $m$ by a fixed
positive amount by uniqueness of the minimum. Raise the live $w_t$
where needed to be strictly above their floors and sufficiently
little that, for some $\gamma>0$, at every root
$$
 H(F(q,x))+\gamma a(q)\le H(x). \tag{7}
$$

Zero-cut rules are exactly the product face $Q=\prod_s Q_s$ since
the uncut cycle visits every state. For such a rule let $s_i(q)$
be the maximum expected cut payment to $i$ over outside actions of
$i$ at all states, with sentinel $-M-2$. These functions are continuous
on $Q$. The root condition is $x_i\ge s_i(q)$ for every $i$. Write
$S_i=\max_Q s_i(q)$. At least one coordinate is nonsentinel because
some action can leave $C$. The argument of (6) applies with cuts
in place of departures. Opponents play the rule until a cut, then
punish at its successor. Thus for a common $\delta>0$,
$$
 \max_{d\in C}P_i(d)\le\max(0,s_i(q)+\xi-\delta).
$$
Every nonsentinel $s_i(q)$ exceeds $-\xi$, so it strictly exceeds
the corresponding lower endpoint of $K$ and hence of $K_o$. Every
zero-cut root input belongs to $K$. A uniformly short motion from
that input toward any average of cut promises stays in $K$, since
a sentinel coordinate has floor $-\xi$ and nonsentinel coordinates
have uniform room by compactness.

For any zero-cut root and tied outside move with expected vector
$G$, we have, decreasing $\gamma$ if necessary,
$$
 DH(x)[G-x]\le-\gamma. \tag{8}
$$
Indeed, there is no tie in a fixed neighborhood of $y$, by the
original strict gaps and the smallness of the perturbation. Elsewhere
apply (5) with cuts as the exit event and $w_t$ as the successor
promises. To see explicitly why this version applies, the rule $q$
gives travel on the cycle. Each inside move stays on the cycle, and
an outside move gives expected $P_i$ at most $s_i(q)+\xi$ for its
owner. Thus (4) holds with slack. In the monitored trials the sole
member's attempt causes a cut with probability one. All other
authorized trials continue along the cycle. The nonmember statistic
sums over **all** successors of the attempted action since it always
cuts. The simultaneous opponents still act independently, the bounds
on unauthorized moves use (4), and experiments at $w_t+h$ can be
appended even at states of the cycle. These are precisely the solo
case estimates proving (5). The live functions agree near $x$ in
$K$ by travel, so the derivative along the feasible segment is the
one for $H_o$. The gap between $H(x)$ and the cut heights gives (8).

We detail the application of the component degree argument of the
earlier proof. Use the input box $K_o$ and potential $H/\gamma$.
Equations (7) and (8) give (3) and (5) of that proof. Here the only
staying component is $Q$. Let $Z$ be the compact set of inputs
admitting a zero-cut root with a tied outside action. On $Z$ there
is strict feasible descent by (8). Off $Z$ the root subset of $Q$
is open and closed in $Q$ by continuity of the thresholds and
absence of equality. Thus it is either empty or all of $Q$, the
latter exactly when $\min_i(x_i-S_i)>0$. In this latter case its
degree is one and nearby roots remain in $Q$ by the same simplex
projection argument as before. Away from a neighborhood of $Z$ all
positive cut probabilities at roots are bounded below by compactness.

The margin $\min_i(x_i-S_i)$ takes negative values on $K_o$.
At zero margin (8) applies to each maximizing outside move, and
on the nonnegative side the uniform short segments toward those
same vectors follow from the floor estimates above. Thus the two
descent constructions of the earlier proof under “Two consequences
of descent” apply. They give passage from a small positive margin to
contact with a fixed drop after the mark, and a small deformation
lowering the height near $Z$. The argument under “Several returning
roots and their degrees” then applies with the one face $Q$. Its
component degree at a minimum is either zero or one. Along the
deformed arcs the positive-cut degrees transport in the lower
sublevel by (7), and the excluded face contributes one exactly
where the margin is positive. The resulting persistence of a strict
face from a component minimum to the whole component, applied above
the maximum height, forces $Q$ strict on $K_o$. This contradicts
the negative margin.

Consequently **some selected rectangle has two pure profiles with
different certain successors**. They differ only in the action of
one player, by the public draw argument. In the strongly connected
selected graph this also gives a proper end component. Indeed choose
a simple directed cycle through that branching state. If it already
omits a state we are done. Otherwise follow the other outgoing edge
and the original cycle back to the branching state. This gives a
shorter cycle, possibly a self-loop. Its states form an end component.
This completes both the theorem and the stronger obstruction.

## Tests and boundary

* Take any number $n\ge2$ of live states. At each state a pure profile
  stays put surely, another goes uniformly to all live states, and
  the other profiles may lead to terminals or remain live, provided
  none moves surely to a different live state. Require at least one
  possible departure. The full set is an end component, each singleton
  is another, and waiting at a different state defeats any proposed
  uniform bound on the time to visit a fixed state or depart. There
  is no sure edge between distinct states. The theorem applies with
  arbitrary nonnegative terminal vectors and nonpositive live rewards.
  Using transitions uniform on a chosen pair instead, with enough
  profiles to link every pair, even gives every nonempty subset as
  an end component.
* A sure cycle with only one staying choice at each state has no
  smaller end component if all other actions leave with positive
  probability. It passes the test. Adding a sure self-loop at one
  state of a cycle of length at least two can defeat the test. In
  that case the graph condition alone makes no equilibrium prediction.
* At each of two states with two binary players let $(0,0)$ wait
  and $(1,1)$ switch states, both surely. Let mismatches lead to
  terminals. The full set contains both singleton end components,
  and its sure graph is strongly connected. The stronger test
  applies since the two certain destinations require two action
  changes. It still applies with more players and arbitrary additional
  moves having no sure live destination.
* The argument requires that the public successor genuinely supply
  randomness under the chosen pure profile. If two different opponents'
  responses can alter the law of a lottery, it is not enough just to
  pretend the intended lottery was drawn. The two-player parity
  construction uses independent simultaneous actions and is valid
  only when all four outcomes permit travel back.

The fixed-menu target is the assertion in
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The single-live-state construction in
`GameTheory.RecursiveAbsorption.game`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/RecursiveAbsorption/Game.lean`)
is for two players. There is no reduction of a general stochastic
game to that model here. The proof uses the earlier ordinary
finite-tree argument based on Alon et al.,
[Identifying the Deviator](https://arxiv.org/abs/2203.03744),
Theorem 2.6 and Remark 2.10. It supplies no Lean theorem.

**Next question.** In the remaining set $C$ each selected rectangle
has at most one player with a choice and each supported pure move
has a certain successor. Can one transport the degree across changes
of these deterministic successors without assuming a common return
time? General signed rewards also remain open.

## Reduction of the entire nonnegative recursive problem

The obstruction gives a reduction of **games**, beyond a necessary
condition on their graphs. Here live rewards must be zero. In a game
of the following form all transitions are deterministic.

* At each live state specify a nonempty rectangle of continuing actions.
  At most one player has more than one action in the rectangle.
  Its profiles lead to live states. Every other profile terminates
  play with a strictly positive reward vector.
* The continuing edges form a strongly connected graph. At some state
  the player with a choice can select two different destinations.
* There is a common strictly positive vector $Y$ such that in the
  one-stage games with every live continuation replaced by $Y$, the
  Nash products at each state are exactly the products on its rectangle.
  Every unilateral action outside the rectangle against such a product
  is strictly inferior.

**Reduction.** Universal uniform equilibrium payoff existence for
nonnegative recursive games is equivalent to existence for just the
games in this list. A counterexample with $n$ live states would give
one in this list with at most $n$ live states and the same players.
The common vector in the third condition is an auxiliary datum. There
is no requirement that the equilibrium payoff sought be $Y$.

One implication is immediate. For the other, take a counterexample
with a minimum number of live states, keeping the players fixed.
No live state can individually have a uniform equilibrium payoff.
Otherwise make it terminal at that payoff, which is nonnegative,
solve the smaller game, then start the original profile for the
removed state on first reaching it. Conditional on each such history
with $k$ dates left, accuracy $\lambda$ and threshold $N$ cost at most
$\lambda k+2MN$ in prescribed total and $2\lambda k+2MN$ in the
deviation upper bound relative to the terminal replacement. This
proves the assertion by choosing $\lambda$ small and then the horizon
large. In particular every live state has a path to a terminal.

Use (1) through the construction of $C$ and its unique rectangles
$Q_s$. Use the **original** $u_t$, so $u_t=y$ on $D$ and all
outside heights are strictly below $m$. For $\xi<k<2\xi$ define
a game on $C$ with exactly the original menus. The profiles in $Q_s$
advance as before. All other profiles $a$ at $s$ terminate with
deterministic payment
$$
 R^k(s,a)=k\mathbf1+\sum_t p(t\mid s,a)u_t .
$$
Its coordinates are at least $k-\xi>0$. At $Y=y+k\mathbf1$ its
stage games are precisely the original assigned one-stage games on
$C$ shifted by the same constant at every profile. Thus all three
conditions hold. We show that these games cannot have uniform
equilibrium payoffs for $k$ arbitrarily close to $\xi$ from above.

### Survival in the reduced game

For a fixed $k$, evaluate the reduced game by the reward at the first
cut, zero on infinite survival. For each profile and replacement this
is the limit of expected averages by bounded convergence. Therefore a
uniform equilibrium payoff supplies profiles with arbitrarily small
regret for this terminal evaluation, by taking limits for each
replacement in the uniform inequalities. Only this implication is
needed.

Fix an initial state in $C$. Along any such sequence of vanishing
regrets the probability of infinite survival must tend to zero.
Otherwise pass to a subsequence with this probability at least $c>0$.
In each profile take a large deterministic date with probability of
a later finite cut tending to zero. Average over still live histories
there. The total prescribed mass of these histories is at least $c$.
The probability-weighted sum of their conditional expected cut
payments tends to zero. For any one player the weighted sum of their
conditional best reply values is at most the corresponding prescribed
sum plus the initial regret. Indeed the player can follow the prescription
up to the date and switch separately at each of the finitely many
histories. Thus some live history has the sum of all the conditional
best reply values tending to zero. Pass to a fixed current state.

Follow the continuation there in the original game until the first
cut, then play arbitrarily. Prior to a cut the two games have the
same public histories and deterministic transitions. For every
replacement by $i$ the probability of ever cutting is bounded by the
conditional best reply value divided by $k-\xi$, which is fixed
positive for this argument. All original expected averages from
that state, prescribed or deviating, are between zero and $M$ times
the corresponding cut probability, since live rewards vanish. This
gives a uniform equilibrium payoff of zero, which minimality excluded.

### Pulling the caps back

Suppose a sequence $k\downarrow\xi$ of the reduced games has uniform
equilibrium payoffs. At a fixed starting state $s\in C$ choose a
profile for each with terminal regret at most $\eta\downarrow0$
and infinite survival probability at most $\eta$. This uses the
preceding argument separately at each fixed $k$. Choose a deadline
$N$ so that the prescribed probability of no cut by $N$ is at
most $2\eta$. Write $B_i$ for the initial supremum terminal reply
value and $x^k=B-k\mathbf1$.

For the same reduced opponents at **any** live history with current
state $d$, let $B_i^{\rm rem}$ be the remaining supremum reply value.
Then
$$
 P_i(d)\le B_i^{\rm rem}. \tag{9}
$$
In the original game these opponents can follow the reduced strategies
until a cut, then punish $i$ from the realized successor. Every
unilateral continuation has the same law up to the cutting action
in the two games. Since $P_i(t)\le u_{t,i}+\xi$, its expected subsequent
payment on a cut is at most the reduced reward up to arbitrarily small
punishment error. Infinite survival gives zero. This proves (9).
In particular $x^k\ge P(s)-k\mathbf1$ and any limit of $x^k$ lies
in $K_s$, the upper bound following from bounded assigned payments.

For each translation $h$ construct a finite experiment. Follow
the reduced profile until a cut or $N$. On a cut take the original
transition and append an experiment of cap $u_t+h$ at the actual
live successor, within $\eta$ of its infimum. On a terminal successor
take the real payment. On no cut by $N$ fail at the current state.
This is feasible for (1) at $x^k+h$. Indeed on a cut the conditional
upper payment given the cutting action is at most
$R_i^k(s',a)+h_i-k$ at the cutting state $s'$. At an unfinished
history it is at most $B_i^{\rm rem}$ by (9). Since $h_i>k$,
averaging under any replacement gives the claimed bound by following
that replacement to the deadline and optimizing thereafter in the
reduced game.

Write $\pi^k_t$ for the prescribed probability of a cut by $N$ with
original successor $t$. Use $A_t^h$ as in (5), including the artificial
translation cost at terminals. Then
$$
 A_s(x^k+h)\le \sum_t\pi^k_t A_t^h+O(\eta).
$$
Indeed $B$ differs from the prescribed full terminal expectation by
at most $\eta$ per coordinate. The total mass missing from the cut
sum is at most $2\eta$ with bounded payments, so
$x^k=\sum_t\pi^k_t u_t+O(\eta)$. Substituting the branch promises
in (1) proves the estimate. The constants are uniform in $k,h$.
Integrate and pass to a subsequence with $x^k\to x$ and
$\pi^k\to\pi$. Smoothing is valid at $x^k$ even just outside $K_s$
because $x^k+h\ge P(s)$ and the limiting box has translation slack.
Thus
$$
 m\le H_s(x)\le\sum_t\pi_t H_t(u_t)\le m .
$$
It follows that the probability of ever cutting with a successor
outside $D$ tends to zero, adding back at most $2\eta$ after $N$.
This probability uses the original successor kernel on the cutting
action, even though the reduced game pays its expectation.

### Why almost all cuts cannot lead back to $D$

For a product $q$ at a state $d\in C$ let $p(q)$ be its cut
probability and $\ell(q)$ the probability of a successor outside $D$
under the original kernel. If exactly one player acts outside $Q_d$,
the probability of leaving $D$ is bounded below by a fixed positive
constant by adjacency and finiteness. If $p(q)$ is small, the
probability of exactly one outside action is at least
$(1-p(q))p(q)$ by independence. Indeed each player's outside
probability is multiplied by at least $1-p(q)$ when requiring the
others to stay inside, and the sum of outside probabilities is at
least $p(q)$.

At a product with $p(q)>0$ and $\ell(q)=0$, at least two players
must be outside their menus with probability one. Otherwise an
exactly-one event would have positive probability. Thus every
unilateral change still causes a cut surely. The product pays $y$
in the unshifted assigned game, yet it is outside the Nash rectangle.
Some player has a pure change yielding strictly more than $y_i$.
That change also guarantees strictly more than $Y_i$ in the reduced
game even if future survival is valued at zero.

It follows by compactness that for constants $c_0,\delta>0$, at
every state and product with
$$
 p(q)>0,\qquad \ell(q)<c_0 p(q),
$$
some player has a pure move whose expected **immediate cut reward**,
counting zero on no cut, is at least $Y_i+\delta$. Otherwise take
a sequence with $\ell/p\to0$, maximal such gain tending to at most
zero, and convergent products and shifts $k\in[\xi,2\xi]$. The
exactly-one estimate forces $p\to1$, contradicting the preceding
strict gain at the limit. The statement may be vacuous if there
are no such products.

The prescribed probability of a cut at other products is bounded
by $1/c_0$ times the probability of a cut leaving $D$, hence tends
to zero by summation over live histories. Since cuts occur with
probability tending to one, a live history of the displayed kind
is reached with probability tending to one. At the first such history
assign one witnessing player, using a fixed order. Along a subsequence
one fixed player receives the assignment with probability bounded
away from zero. That player follows the prescription and changes
action there if assigned. Nonnegative subsequent rewards give the
full immediate lower bound. The prescribed total payment on the
assigned histories, weighted by their probabilities, is at most
$Y_i$ times their mass plus $o(1)$. Indeed the unshifted payment
equals $y_i$ on destinations in $D$, and the unconditional probability
of other destinations tends to zero. This gives a positive regret
bounded away from zero, a contradiction. The reduction follows.

The reduction concerns the zero-live, nonnegative class only. It
preserves the player set and needs no observation of private mixing.
The smaller games can depend on the original game and the proof
does not prescribe a computable choice of the common promise.
The remaining question even in this class is whether the deterministic
games in the list always have a uniform equilibrium payoff.
