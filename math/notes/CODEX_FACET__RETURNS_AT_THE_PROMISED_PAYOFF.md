# Returns at the promised payoff

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can one use a state repeatedly when some live outcomes
are too expensive to return from at the punishment
levels? We prove two sufficient tests for uniform
equilibrium. The required routes may depend on the
price at which the trial is made. We need only certain
successors of one-stage Nash products, with extra
successors for the trials near products that stay live.
This allows cycles of harmful solo quits.

A second change is local selection of the state in
the discounted comparison. Other states with exactly
the same levels can be inaccessible. Even very rare
visits to those states require an estimate because
the discounted differences need not be of order the
discount weight.

## Game and target

There are finite nonempty sets of players, states and
actions. Realized states and actions are public. At
each stage actions are simultaneous and independently
randomized given this history, without another signal.
A profile at $s$ gives current payments $g(s,a)$ and
a law of the successor $t$. Designated terminals $z$
are self-loops with fixed perpetual payments $r(z)$.
Let $S$ be the other, live states and $M\ge1$ an
absolute payment bound. Use the original levels with
independent opponents and the one-step bound
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\alpha_i}
    \mathbb E_{\alpha_i,q_{-i}}
       [d g_i(s,a)+(1-d)P_i^d(t)],&
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s),\\
 Q_i(s,q)&=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}} P_i(t).
 \end{aligned}
$$
We use [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
for the levels, uniform punishments and identification.

We say a vector $v$ solves a set of starts if for each
$\epsilon>0$ there are a behavioral profile $\sigma$
and a threshold $N$ such that
$$
 \|g_n(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})
                 \le g_{n,i}(s,\sigma)+\epsilon
$$
for all indicated starts, $n\ge N$, players $i$ and
unilateral behavioral replacements $\tau_i$. Here
$g_n$ denotes the expected average over the first $n$
stages. Initial prescriptions can be combined by the
observed start.

## A return test in finite arrays

Say $t$ can reach $s$ at price $x$ if for every
$\eta>0$ there is a set of live states containing
$t,s$ and, at each state $u$ in the set other than
$s$, a product $q_u$ with

* successors in the set surely and $Q(u,q_u)\le
  x+\eta\mathbf1$,
* a path to $s$ from every such $u$ using edges of
  positive probability of these products.

The case $t=s$ is automatic. For fixed choices the
hitting time has a geometric tail under prescription,
by the positive chance of a simple path in a bounded
block. There is no tail assumption for replacements.
At non-target states on the route $P(u)\le Q(u,q_u)$.
Reaching is transitive at a common price. One can
take the union of two route sets and at each non-target
use a product from the routes giving an edge of
decreasing distance in the union graph, using the
second route from the first target when necessary.
All its successors stay in the union.

Fix a nonempty set $T\subseteq S$ of trial states
and $p\in[-M,M]^I$. At any $s\in T$ consider the
one-stage game paying $x$ on every live successor
and the real terminal vector otherwise. Write $h(q)$
for the terminal probability and
$$
 D^i_u(q)=\mathbb E_q[\mathbf1_{\{t\notin S\}}(r_i(t)-u)],
 \qquad W_i(q,x)=x_i+D^i_{x_i}(q).
$$
A product stays if $h(q)=0$. Call a profile a
best-reply profile at $q,x$ if each of its actions
is a pure best reply to the other marginals of $q$
in this game. The profile itself need not be Nash.

Use the following **return condition** at each $s\in T$,
for all $x\in\prod_i[p_i,M+1]$ and all Nash products
$q$ in this game.

1. Every live successor of every supported profile
   can reach $s$ at $x$.
2. If $q$ stays, require this also of every live
   successor of every best-reply profile at $q,x$.

Only successors of positive transition probability
are meant. These tests have finitely many real variables
and quantifiers, including the slack in reaching. The
routes used for distinct prices need not be related.

## Two existence theorems

In both theorems assume the return condition and
$$
      P(t)\le p \quad\text{on every live successor of
                       any profile at a trial state}.         \tag{1}
$$

**Theorem A.** Suppose $P(s)=p$ for $s\in T$, and
states of $T$ can reach one another at $p$. Require
that if $s\in T$, $P(t)=p$ and $s,t$ can reach each
other at $p$, then $t\in T$. Then some $v\ge p$
solves $T$ and
every live state that can reach $T$ at $p$.

**Theorem B.** Take $T=\{s\}$ and $P(s)\le p$. At
this state suppose that
$$
       \max_{\alpha_i} D^i_{p_i}(\alpha_i,u_{-i})\ge0
                 \quad\text{for every }i,u_{-i},             \tag{2}
$$
with products of the opposing players. For each
staying product $q$ let $S_i(q)$ be the maximum
conditional terminal payment to $i$ upon a pure
unilateral change by $i$ having positive terminal
probability, or $-M-2$ if none. Suppose also that
$$
        \text{at every staying product }q,\qquad
                  S_i(q)\ge p_i\quad\text{for some }i.         \tag{3}
$$
Then some $v\ge p$ solves $s$ and every live state
that can reach $s$ at $p$. The trial at $s$ can be
used in bounded experiments with probability of real
termination tending to one, as specified below.

In A, (2) follows by the limiting Bellman equation and
(1). There is no assumption (3) in A. In B there is
no requirement of any state with all coordinates
of $p$ simultaneously. The levels away from the trial
states and their immediate successors need not be
bounded by $p$ in either theorem.

## Proof setup

We apply the one-state degree argument in
[the common maximizer proof](CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md)
(**W**). We verify the changes, including where W
uses its global travel and maximization assumptions.

A bounded experiment has a finite deterministic duration
bound and the given action and transition rules. It stops
on real termination, paying $r$, or in failure while live,
paying $P$ there. There are no stage payments in the
experiment. Write $A_s(v)$ for the infimum over experiments
capping **all** unilateral expected payments by $v$ of
$$
       \Pr(\text{failure})+\sum_i(v_i-\mathbb E R_i),
$$
where $R$ is the prescribed stopped payment. This is
finite for $v\ge P(s)$ by immediate failure.

If the costs on $v\ge p$ can be arbitrarily small
at any trial state, take a sequence, passing first
to a converging subsequence of the necessarily bounded
caps. The limit is at least $p$. As in W, on failure
identify and punish at the successor level. Under
every replacement the unconditional probability of
a wrong assignment is at most $2(|I|-1)$ times the
square root of the prescribed failure probability.
For each experiment the bounded prefix and the
punishment thresholds cost vanishing fractions of all
sufficiently long horizons. This proves the desired
conclusion. Indeed to start elsewhere first travel to
the selected state at $p$ with slack tending to zero.
Stop on an unsupported action at the actual successor
level and on a sufficiently late timeout at the
current level. On the former, condition on the history
and the unilateral choice before seeing the other
actions to use $Q$. Both caps are at most $p$ plus
the slack. The prescribed probability of these extra
stops tends to zero. The same travel argument applies
if one already has a solution at least $p$ at a trial
state, by resetting on arrival as in L.

Suppose these small costs are impossible, and in A
suppose also that there is no solution at least $p$
at any trial state. In B we will contradict the cost
bound alone. By finiteness the costs on $v\ge p$ have
a common positive lower bound at the trial states.

### Smoothing before choosing the box

Take a smooth translation density compactly supported
in $(2a,3a)^I$ for small $a>0$. Use
$$
       K=\prod_i[p_i-\xi,M+1],\qquad
       H_s(x)=\mathbb E_b A_s(x+b)+\lambda\cdot x,
$$
with $0<\xi<a$ to be fixed. Use
$\mathbb E_b\sum_i b_i+\lambda\cdot r(z)$ as the
terminal height at $z$. The functions are smooth near
$K$ as in W. Choose $a$ small and the positive tilt
$\lambda$ small enough that all terminal heights are
below all trial heights on $K$ by at least $\gamma_0>0$,
using $x+b\ge p$. If there are no terminals take any
$\gamma_0>0$.

A successor is called available at a particular input
$x$ if it has a route back to the trial state with
slack $a/4$ above $x$. For each $\beta>0$, at all
sufficiently small $\xi$ the following hold throughout
$K$ at the trial states.

* At a staying Nash product every live successor of
  every best-reply profile is available.
* At any Nash product $q$, the prescribed probability
  of an unavailable live successor is at most $\beta h(q)$.

Indeed suppose otherwise along $\xi\downarrow0$.
Pass to a fixed state and convergent prices and Nash
products, with limit $x,q$. A best-reply profile along
the sequence remains one at the limit. If $q$ stays,
all live successors of all these profiles have routes
at $x$ with slack $a/8$, by finiteness and the second
return requirement. They are available along the
sequence eventually, since prices converge. This also
covers supported actions losing support. If $q$ does
not stay, the first return requirement covers every
profile of positive limiting probability by the same
argument. The unavailable mass then tends to zero
while the terminal probability is bounded below.

Fix $\xi$ sufficiently small, with $\beta$ chosen below.
Impose the generic tilt conditions of W on $K$ after
this choice. Distinct relative local minima of $H_s$
have distinct heights, and the partials at endpoints
at critical points have strict signs. A critical point
has no feasible direction with negative derivative.
The tilt may be chosen in a fixed sufficiently small
open box preserving the height gap. The functions
$H_s$ on trial states agree on $K$, by prepending the
routes between them with slack $a/4$ above $p$ to
experiments of cap $x+b$. The cap is preserved and
the prescribed cost of travel tends to zero. Write $H$
for the common function. The comparisons also work
on a neighborhood since the cap inequalities have
strict slack.

## The local return estimates

At any Nash product with input $x\in K$ we have
$$
    W(q,x)\in K,\qquad
    H(W(q,x))\le H(x)-(\gamma_0/2) h(q).                      \tag{4}
$$
For the lower box bound, (2) gives a reply with
nonnegative terminal excess at $p_i$. Priced at $x_i$
on live branches, it pays at least
$\min(p_i,x_i)$. The upper bound is immediate.

For the height comparison, on any available live
successor travel back to $s$ and append an experiment
of cap $x+b$ there. Condition also on the action profile,
using failure at the original successor level after
an unsupported action, and on any unavailable live
successor. On the first stage every unilateral change
therefore pays at most $W_i(q,x)+b_i$, by Nash and (1).
Later unsupported actions on the route are handled
at the first occurrence with the conditional $Q$ bound,
and timeouts also respect the cap by the level bound
on the route. Under prescription, timeouts cost
arbitrarily little at each fixed input. Thus as in
[the averaging proof](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
(**R**) the expected branch costs before smoothing
are $A_s(x+b)$ on successful live continuations and
$\sum_i b_i$ on real terminals, up to arbitrarily
small errors. On unavailable live branches the cost
is at most
$$
                  C=1+|I|(2M+1+3a)
$$
by the failure payment and the cap $x+b$. After
smoothing add the tilt by the original mean identity
for $W$, counting $x$ on all live branches. This gives
$H(W)\le H(x)-\gamma_0 h(q)+C\beta h(q)$.
Use $\beta\le\gamma_0/(2C)$. The costs here are
integrated inequalities between functions of the caps,
requiring no random choice of $b$ during play.

At a staying Nash product, let a minimal exit mean
a group changing to specified pure actions with
positive terminal probability while no proper subset
of changes has positive terminal probability. For
a solo change require its conditional terminal payment
to its owner to equal $x_i$. Let $G$ be the conditional
mean terminal vector. Then
$$
                   DH(x)[G-x]\le-\gamma_0.                    \tag{5}
$$
In fact every changed action is individually a best
reply. For a joint change this follows from zero hazard
for each singleton, and for a solo change from the tie.
Every surviving profile obtained by any subset of
changes and any other supported actions therefore
has an available live successor on every live branch.

Apply R's monitored trial inequality (5) at this
state, with real termination as departure. For clarity
about the travel hypothesis in that proof, all trials
are at $s$. After every surviving authorized trial take
one of the available routes back to $s$, including
after the last trial. There are finitely many routes
at this fixed input. Truncate so the sum of prescribed
timeout probabilities over $N$ trials is at most $1/N$.
Each unauthorized action at the trial has expected
successor level at most $x_i+\xi+o(1)$ by Nash, (1)
and the vanishing attempt probabilities. On a route
the bound is $x_i+a/4$, and a live failure at the
trial or on a surviving branch costs at most $x_i+\xi$
by (1) and $P(s)\le p$. Hence all the required
failure and unsupported-action bounds have strict
slack under $x+b$. On a route, authorized actions
can alter its duration and the chance of timeout,
but successful arrival always resumes at the same
state. This is all that R uses in the trial counts
and deviation estimates. Its inequality gives (5)
before checking feasibility in $K$.

We also have the two local convexity comparisons of
W at staying Nash products. A player with two staying
actions against the other marginals gives local convexity
on slices fixing that player's coordinate. Two players
with choices on a rectangular staying component give
local convexity in all directions. To check the routes
for these comparisons, the additional actions in the
draw are best replies at the original staying product.
All their combinations used in the draw stay and
have available successors. Perturb the product a
little to use the actions, keeping strict slack in the
level bounds for departures from the support. Use a
centered action indicator in the first case and the
product of two independent centered indicators in
the second, calling the result $Z$. On return append
experiments at $w+b+\tau Z v$ for $w$ close to $x$
and small $\tau$, with $v_i=0$ for the first case's
player $i$. The routes retain strict slack. Conditional
on any player's supported action the variation in that
player's cap has mean zero. Thus the cap before the
draw is $w+b$ and $H(w)\le\mathbb E H(w+\tau Z v)$.
The second derivative test gives the claimed convexity.

## Local selection in A

This step is used only for Theorem A. At states of
$T$ consider products staying surely in $T$ and
satisfying $Q(s,q)\le p$. There are $\ell_i>0$,
a function $z$ on the live states and $\gamma>0$ with
$$
    \ell\cdot(\mathbb E_q g(s,a)-p)
                 +\mathbb E_q z(t)-z(s)\le-\gamma             \tag{6}
$$
at all these products. Indeed, otherwise separate
as in W (1). A balanced mixture with nonnegative
reward excess would give a mixture of stationary
class means at least $p$. They are implementable
by L's block play with the travel allowed here.
In detail, the products and flow constraints are
on $T$ only. For the resulting finite time sharing
between classes, use routes at $p$ with arbitrarily
small slack to reach their initial states and return
to a fixed reference in $T$. These trips may leave
$T$. They have finite second moments and can be made
a negligible fraction of the mean round length by
long class blocks. Every unsupported move on a trip
has the required conditional level bound and every
visited non-target route state has level bounded
by $p$ plus the slack. The empirical payoff alarms
and summable trip timeouts of L therefore work
unchanged. A converging subsequence gives a solution
at least $p$, contrary to the assumption. Extend
$z$ arbitrarily off $T$.

Let $y$ minimize $H$ on $K$, and write $a_i^*=\partial_i
H(y)$. These are nonnegative and vanish except at
lower endpoints. Indeed above $M$ a cap coordinate
is redundant, and lowering it lowers the cost and
tilt. Choose $b'_i=a_i^*+\nu$ with $\nu>0$ small
and put $c_i=p_i-\rho$, $0<\rho<\xi/2$. As in W (3),
for every joint minimal exit at a staying Nash product
at $y$ at any trial state, and every $x\in K$,
$$
         \sum_i b'_i(G_i-\min(x_i,c_i))\le-\gamma_0/2.         \tag{7}
$$
This follows from (5), boundedness and
$\min(x_i,c_i)\ge y_i$ whenever $a_i^*>0$.

Use $d_i=\delta\ell_i/b'_i$ and
$$
 E=\max_i(d_i+\max_{t\in S}|P_i^{d_i}(t)-P_i(t)|),
 \qquad U_i(t)=\max(P_i^{d_i}(t),p_i-\sqrt E)
                          \quad(t\in S).
$$
Only trial states and their immediate live successors
are used in $U$ below. There $U\to p$ by (1).
For small $\delta$, $U_i=P_i^{d_i}$ at level $p_i$
and $U_i=p_i-\sqrt E$ at strictly lower levels.
Maximize
$$
        B(t)=\sum_i b'_i U_i(t)-\delta z(t)
$$
over **$T$ only**. Take a sequence $\delta\downarrow0$
with a fixed maximizing $s$. Set $v_i=P_i^{d_i}(s)$
and use W's pure-profile corrections
$$
 F_i(a)=\frac{d_i}{1-d_i}(g_i(s,a)-v_i)
           +\mathbb E_a[\mathbf1_{\{t\in S\}}(U_i(t)-U_i(s))].
$$
These tend uniformly to zero. Against any opponents
some pure reply gives $D^i_{v_i}+F_i\ge0$ by the
discounted Bellman equation and raising successor
values, so also $D^i_{c_i}+F_i\ge0$ for small $\delta$.

The needed substitute for W (5) is that whenever
$q^\delta\to q$ with $q$ a staying Nash product at
**$p$**, for small $\delta$ along that sequence
$$
       \sum_i b'_i F_i(q^\delta)
            \le -\delta\gamma/2+o(1)h(q^\delta).              \tag{8}
$$
Indeed the left side is, up to $o(\delta)$,
$$
 \delta\left[\ell\cdot(\mathbb E_{q^\delta}g-p)+
   \mathbb E_{q^\delta}\mathbf1_{\{t\in S\}}(z(t)-z(s))\right]
 -\mathbb E_{q^\delta}\mathbf1_{\{t\in S\}}(B(s)-B(t)).
$$
If $q$ stays in $T$, (6) applies since (1) and Nash
at $p$ imply $Q\le p$. If it has a live successor
with some level strictly below $p_i$, the $B$ gap
there divided by $\delta$ tends to positive infinity,
since $\sqrt E$ dominates $E$ and $\delta$. On $T$
the gap is nonnegative.

The only possible negative gaps are $O(E)$ at
successors outside $T$ with $P(t)=p$. They need not
be $O(\delta)$. Consider any pure profile $u$ at
$s$ leading with positive probability to such a $t$.
At least one profile formed by choosing in each
coordinate either $u_i$ or any supported action
of $q_i$ must have positive terminal probability.
Indeed, otherwise every $u_i$ would be a best reply
at $q,p$ by zero unilateral hazard. All the combinations
would be best-reply profiles, so every successor
could reach $s$ at $p$ by the return condition.
Mix a small positive probability of each $u_i$ into
$q_i$ independently. The resulting product stays and
has $Q\le p+\eta\mathbf1$ by continuity for arbitrarily
small $\eta>0$. It reaches $t$ with positive probability.
With routes from its other successors back to $s$
this shows $s$ can reach $t$ at $p$. Formally, use
the union of those route sets, stopping at $t$, and
choose at each state one allowed product giving an
edge of decreasing distance to $t$. Since $t$ can
also reach $s$, this contradicts closure of $T$.

In the positive-hazard combination, replacing factors
of the probability of $u$ under $q^\delta$ by factors
for supported actions of $q$ costs at most a fixed
multiplicative factor, since the latter are eventually
bounded below. Thus the probability of $u$ is
$O(h(q^\delta))$. Sum over the finite list to obtain
(8) and see that the two cases above exhaust $q$.
No uniform positive hazard as $q$ varies is needed.

## Closing the two proofs by degree

Here we detail the interface to W to specify where
the weaker return conditions and the extra term
in (8) enter. In A use the selected $s$ and scores
above. In B work at the single state and set $F_i=0$,
$v_i=p_i$, $c_i=p_i-\rho$ with $0<\rho<\xi/2$.
Use any sequence $\delta\downarrow0$ as an index in
B. In either case each player has a reply scoring
$D^i_{v_i}+F_i\ge0$ against any opponents and
$\max D^i_{p_i}\ge0$. In either case use exactly
the one-stage game with live price $x$, independently
of which routes produced (4) and (5).

* The comparison of W (6) supplies the centers for
  the perturbation on variable components. It uses
  just these reply inequalities, $F_i\to0$ and
  $v_i\to p_i$. Namely the centers have nonnegative
  $D^i_{c_i}+F_i$, and when $\max D^i_{c_i}$ tends
  to zero, every single opposing switch gives
  limiting $D^i_{p_i}\ge0$ against the center.
  The separation, independent opposing trembles
  and compact convex graph argument of W apply.
* At fixed order $n$, a staying limit on a variable
  component under W (7)–(8) is Nash and protects
  every player with $S_i(q)<c_i$. Here protection
  means that another player's unilateral change with
  positive hazard gives the protected player at
  least $p_i$ conditional on termination. We need
  W (9), some $S_i(q)\ge p_i-\xi$. In B this holds
  outright by (3). In A suppose all thresholds are
  strictly below those floors. In particular $q$
  is a staying Nash product at $p$, as required in
  (8). W's projection onto the zero-hazard actions
  gives W (10) along the prelimit products, hence
  $$
    \sum_i b'_i D^i_{\min(x_i^\delta,c_i)}(q^\delta)
             \ge \delta\gamma/2-o(1)h(q^\delta).
  $$
  This forces positive hazard. Upon division by
  that hazard, the limiting conditional exits are
  mixtures of joint minimal exits at $q$, by W's
  support decomposition. No action of positive
  limiting unilateral hazard is used because its
  limiting marginal is strictly inferior. Since
  $q$ is Nash also at $y$, (7) contradicts the
  last display. This is why the small error in
  (8) suffices.
* On fixed faces choose W's fixed products. Protection
  of a player with a choice and $S_i<c_i$ uses
  the comparison center, and protection of the
  unique staying reply uses $\max D^i_{p_i}\ge0$
  against small independent opposing trembles.
  W's fixed-face threshold proof again needs (8)
  only if all thresholds are below the floors, so
  the limiting product is Nash at $p$. The approximating
  projected products stay exactly and the extra term
  vanishes. In B (3) already gives the threshold.

Thus the exceptional set and continuous residual
argument of W apply. Specifically W's three exceptional
sets are fixed contacts, limits of protected variable
staying products with a threshold at or above a floor,
and limits of positive vanishing hazards. Their strict
feasible descent uses (5), the local convexity comparisons,
protection and the reply inequalities above. The
immobile-player comparison there needs only
$\max D^i_{p_i}\ge0$, also for simultaneous changes
by opponents. All these computations take place at
the same state. No selection of routes continuous
in $x$ or the products is used in the residual.

For clarity, W's last degree calculation uses components
of $\{H<l\}$ in $K$. For input and output in the same
component the degree equals the number of chosen fixed
products with strict thresholds at the component minimum.
Indeed (4) gives invariance along input paths and
excludes all positive hazards returning to the component
at its minimum. The residual approximations of W leave
only the strict fixed products of local degree one there.
Across a first loss of strictness the deformation away
from the exceptional inputs and the uniform hazard gap
transport the nonstaying degrees in the lower sublevel,
as in W following (11). Use $\gamma_0/2$ for the
drop constant in (4) when choosing the level increment.
Consequently each counted product stays strict throughout
its component. Above the maximum of $H$, total degree
one gives a fixed product strict throughout $K$,
contradicting the threshold just proved. This proves
both theorems.

## One reachable maximizer suffices

Let $p_i=\max_{s\in S}P_i(s)$. Suppose $P(o)=p$ at
some $o$ and every live state can reach $o$ at $p$.
Take $T$ to be the states with vector $p$ mutually
reachable with $o$ at $p$. By transitivity $T$
satisfies the closure in A. Every live state can
reach every member of $T$ at $p$, hence also at each
higher price. Thus A gives one common solution at
least $p$ for all live starts. There is no need to
travel to the other maximizers, as required in W.
In the global reachability assumption one can simply
use paths to $o$ in the union graph of all staying
products with $Q\le p+\eta\mathbf1$ for each $\eta>0$.
All live states are then available for the routes.

For example one can add to a game meeting this condition
a new live state leading deterministically to $o$
regardless of actions. It is another maximizer and is
inaccessible from the original game. More generally
the proof also treats inaccessible maximizers that
can be reached by combinations of actions at $T$
with probability controlled only relative to the
terminal hazard.

## A cycle where returning costs more than the levels

Take live states $s,t$. Player 1 has actions Wait,
Switch and Burn. Players 2 and 3 can each Stay or
Quit. At $s$, Burn always terminates at $(-1,0,0)$.
Otherwise when both opponents stay, Wait stays at
$s$ with current payment $(1,0,0)$ and Switch moves
to $t$. If any opponent quits, the game terminates.
Each quitter gets one and a staying opponent gets
zero. Player 1 gets one for Wait and two for Switch.

At $t$, Burn always terminates at zero. Otherwise
both actions of player 1 lead to $s$ against two
stays. If any opponent quits, terminate with one
for each quitter and zero for everyone else. All
unspecified current payments are zero.

The levels are $(1,0,0)$ at $s$ and zero at $t$.
For the first coordinate at $s$, Wait and the cap
by both opponents always staying give one. At $t$,
Burn and an immediate opposing quit give zero.
For either opponent Burn supplies the upper bound
and all payments are nonnegative. To return from
$t$ to $s$ while staying live, each opponent has a
unilateral quit giving one. Thus $t$ cannot reach
$s$ at the common maximum of the levels. In the
solo quit graph of
[the price argument](CODEX_FACET__SOLO_QUITS_WITHOUT_RETURN_BOUNDS.md)
with Switch marked at $s$, each opponent's quit harms
the other, giving a cycle.

Apply B at $s$ with $p=(3/2,0,0)$. For player 1
Switch gives nonnegative terminal excess over $3/2$
against every product, and for the others (2) is
immediate. A staying product has both opponents
staying and no Burn, so (3) holds by either quit.
At every price $x$ in the test, Burn is strictly
inferior. If a Nash product has any live mass, both
opponents use Stay with positive probability. For
each such player $j$, with $k$ the other opponent,
$$
                    x_j\Pr(k\text{ stays})\ge1
$$
by comparing with Quit. Hence $x_2,x_3\ge1$ and
the return from $t$ is available at $x$. When
termination is certain there is no supported live
branch to check. This verifies both return requirements.
The conclusion at $s$ gives player 1 at least $3/2$,
above that player's highest live level. In this example
one can check directly that Switch and both quits at
$s$ give $(2,1,1)$ in the limit and no unilateral
gain on terminal rewards. The theorem did not assume
an equilibrium terminating on the first move.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proof is ordinary mathematics only.

**Next question.** If a live branch cannot return at
the promised price, can an equilibrium of the game
stopped on return supply an alternative continuation
with sufficiently small cost at that branch?
