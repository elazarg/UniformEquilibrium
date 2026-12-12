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
allowed. The one-live-state case and the earlier no-nesting result
are included. The proof gives a more specific necessary obstruction
in terms of the actions at the states in $C$.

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
is Borel since after subtracting $\sum_i v_i$ it is nonincreasing
in each variable and, more directly, an infimum of countably many
lower semicontinuous functions, one for each duration bound. For a
fixed bound the decisions and behavioral coordinates form a compact
space and the feasible inequalities are closed. We use the latter
compactness argument for measurability.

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

## Why $C$ must contain a smaller end component

Suppose the contrary. Fix $o\in C$. The first return to $o$ or
departure from $C$ has uniformly geometric tails under arbitrary
play, since a nonempty subset of $C\setminus\{o\}$ with a sure
internal choice everywhere would contain an end component. The
usual proof deletes states with no such remaining choice until the
set is empty, then uses the uniformly positive chance of successive
rank decreases. Likewise every stationary staying rule is irreducible.

Use the stationary excursion residual in the earlier proof. For
input $x\in K_o$ pay $x$ on return and the fixed $u_t$ on departure.
For a stationary product rule $q$ on $C$, let $F(q,x)$ be the
expected payment from $o$, and $a(q)$ the departure probability.
The evaluation is continuous by the uniform tails. In the product
of mixed action simplexes let $L$ be the vector of one-action values
followed by the evaluated rule, and $\pi$ Euclidean projection onto
that product. The zeros of
$$
 w-\pi(\pi(w)+L(\pi(w),x))
$$
are exactly the rules satisfying all one-stage best response conditions.
Such roots are optimal against every replacement from every state by
iteration up to stopping. Their total degree on a sufficiently large
ball is one, by shrinking the projected term to zero.

At every root the evaluated payment starting from each $d\in C$
lies in $K_d$ by the same punishment comparison as (2). In particular
the output $F(q,x)$ lies in $K_o$. For $H=H_o$, (2) applied to the
stopping game gives
$$
 H(F(q,x))\le(1-a(q))H(x)+a(q)\max_{t\notin C} H_t(u_t).
$$
We can ensure for some $\gamma>0$ that
$$
 H(F(q,x))+\gamma a(q)\le H(x) \tag{7}
$$
at all roots. To check the only delicate point first undo the small
outside perturbation. At $x=y$, from **every** starting state of $C$
the evaluation has potential at most $m$ by the stopping comparison,
hence equals $y$ by uniqueness of that state's minimizer. Therefore
all its actions are on the original Nash rectangles. Strictness of
the outside action gaps at these products and compactness of the
root graph imply that for $x$ near $y$ and all sufficiently small
perturbations, all roots are confined to these rectangles, hence
have zero departure. Outside this fixed neighborhood $H(x)$ exceeds
$m$ by a fixed positive amount. Choose the perturbation small
enough for (7), retaining the strict lower room used in (6).

A zero-departure root is a staying rule on all of $C$. Indeed every
reachable state uses only staying profiles. Selecting such profiles
there and staying profiles elsewhere gives irreducibility, so all
states are reachable. A staying rule $q$ is a root precisely when
$x_i\ge s_i(q)$ for all $i$, where $s_i(q)$ is the best conditional
solo payment against $q$ on leaving $C$ over all states, with the
same sentinel convention. By (6) any such $x$ belongs to $K$ and
has room for a uniformly short segment toward any average of outside
payments. The rule gives travel on all of $C$ since it satisfies
(4) and is irreducible. Thus $H_o=H_d$ near $x$ in $K$ for each
$d\in C$. The travel inequalities have slack, so derivatives agree
along feasible segments. For any joint exit or tied solo exit from
such a rule, (5) implies
$$
 DH(x)[G-x]\le-\gamma, \tag{8}
$$
decreasing $\gamma$ if needed. Indeed near $y$ every staying root
is on an original rectangle, which has no joint exit from $C$ and
no solo tie. Outside that neighborhood use the same gap as in (7).

For clarity we specify how to apply the earlier component degree
argument. Use $K_o$ as the degree input box and $H/\gamma$ as the
potential. Equations (7) and (8) give exactly (3) and (5) of that
argument. The set of staying products is independent of the inputs.
Outside the closed set of inputs admitting, or limiting on, a joint
exit or a solo tie at a staying root, each contributing component
is a full rectangular face by the same adjacency argument used on
$D$ above. Its local degree is one since the projection maps a
neighborhood into that face by strict outside gaps and can be
homotoped there to a constant. At the exceptional set strict feasible
descent follows by compactness from (8) and the uniform room from
(6). For each rectangular face use as thresholds the coordinatewise
maxima of $s_i(q)$ on the face. At least one is nonsentinel since
some action can depart. Each nonsentinel threshold strictly exceeds
the corresponding lower endpoint of $K_o$ by (6). The minimum margin
of each face therefore takes negative values. At zero margin (8)
applies to each maximizing solo exit. For inputs with all margins
nonnegative, (6) gives the uniform short segments toward those same
vectors, including when some other coordinate has the sentinel.
These are exactly the room and gap hypotheses in the earlier proof
under “Two consequences of descent”.

The argument there through “Several returning roots and their degrees”
now applies without changing its sublevels, deformation or degree
transport. It forces a face strict on the entire box, contradicting
the negative margin just established. This proves that $C$ contains
a proper end component and completes the theorem.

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
