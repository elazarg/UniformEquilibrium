# Profitable excursions and the degree of waiting

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can the same trip be profitable at some equilibria of
the game up to return and unprofitable at others? We
prove existence for a class allowing this, including
games in which the decision to terminate during a trip
can require simultaneous action by several players.
Only the players who can influence transitions on the
trip need a common conditional terminal payment in
the simplest payoff test. This payment can differ from
player to player and from trip to trip.

The [excursion proof](CODEX_FACET__EXCURSIONS_WITH_UNVISITED_STATES.md)
(**X**) counted all equilibria away from a reference
state. Here the degree contributed by waiting can be
an unknown integer depending on the return price.
We show how to transport a **nonzero** contribution
through sublevel sets. The new boundary occurs where
an excursion has positive but arbitrarily small gain
for its initiator. The probability of actual termination
on such excursions can tend to zero.

## Model and result

The sets of players, states and actions are finite and
nonempty. Players act simultaneously with independent
behavioral choices conditional on the public history
of realized states and actions. There is no further
signal. At $s$ a pure profile $a$ gives a signed current
payment $g(s,a)$ and a successor law on $t$. Terminals
$z$ pay $r(z)$ forever with self-loops. Write $S$ for
the remaining live states, $o\in S$ and $M\ge1$ for
an absolute payment bound. Use the independent-opponent
levels of [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
$$
 P_i^\delta(s)=\min_{u_{-i}}\max_{\alpha_i}
   \mathbb E_{\alpha_i,u_{-i}}
    [\delta g_i(s,a)+(1-\delta)P_i^\delta(t)],
 \qquad P_i(s)=\lim_{\delta\downarrow0}P_i^\delta(s),
 \qquad p_i=P_i(o),
$$
where the opponents use products. At terminals $P=r$.

Assume every live end component contains $o$. Equivalently
no nonempty subset of $S\setminus\{o\}$ has a pure profile
at each of its states keeping play there surely.
An excursion stops on the first transition to $o$
or a terminal. Its duration has a common geometric
tail in blocks even under arbitrary play, by successive
state deletion as in X.

At $o$ each player has one Wait action. All waiting
returns immediately. The other actions are moves and
quits.

* A solo move against the others waiting stays live.
  Write $J_\alpha=\mathbb E_\alpha P_i(t)$ for the
  owner's expected successor level on such a move
  $\alpha$ by $i$.
* A solo quit gives positive probability of termination.
  Any remaining probability returns immediately to
  $o$. Let $S_i^*$ be the largest own conditional
  terminal payment on a solo quit by $i$, with
  $-M-2$ for no quit.
* Every profile with two or more non-Wait actions
  has positive termination probability. The remaining
  transitions and the payments are arbitrary.

For each $i$ impose at least one of
$$
 \begin{array}{ll}
 \text{(a)} & S_i^*\ge p_i\ \text{or some move of }i
                                     \text{ has } J_\alpha>p_i,\\
 \text{(b)} & S_i^*<p_i\ \text{and every move of }i
                                     \text{ has } J_\alpha<p_i .
 \end{array}                                                     \tag{1}
$$
In particular an upward move is allowed, as are ties
on moves when there is another action as in (a).

For a move $\alpha$, its trip comprises the states
away from $o$ reachable with positive probability
after this solo move, before stopping, allowing every
profile. Call a player influential on the trip if
at one of these live states a unilateral change of
pure action can change the law of the successor for
some pure opponents. This includes changes in the law
of the terminal identity.

**Payoff test.** For each move $\alpha$ and each player
$j$ influential on its trip, the conditional expected
payment to $j$ upon immediate termination is the same
at all live state and pure profile pairs on that trip
having positive termination probability.

**Theorem.** Under these assumptions there are fixed
vectors $v(s)$ such that for each $\epsilon>0$ some
profile $\sigma$ and threshold $N$ satisfy
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})
      \le g_{n,i}(s,\sigma)+\epsilon
$$
for all starts $s$, horizons $n\ge N$, players $i$
and unilateral behavioral replacements $\tau_i$.
Here $g_n$ denotes expected average payments over the
first $n$ stages.

### A more general finite test

In the game up to stopping pay $x$ on return, $r$ on
termination and ignore current rewards. Use stationary
product rules $u$ away from $o$. An outside root at
$x$ is such a rule at which every supported action
maximizes the corresponding expected payment if the
rule is resumed thereafter, at every outside state.
The values $V_t(u,x)$ there are given by linear equations
with unique solution by uniform tails. Use $U_t=V_t$
there, $U_o=x$ and $U_z=r(z)$. Let $d_\alpha(u)$ be
the probability of termination on the excursion beginning
with a solo move $\alpha$ by $i$. When it is positive
let $G_\alpha(u)$ be the conditional terminal vector.
The gain to $i$ over Wait is
$$
 E_\alpha(u,x)=\mathbb E_\alpha U_{t,i}-x_i
         =d_\alpha(u)(G_{\alpha,i}(u)-x_i),                   \tag{2}
$$
using zero on the right when the probability is zero.
This gain is continuous.

In place of the payoff test it suffices that for some
$0<\eta<1$, at every
$x\in\prod_i[p_i-\eta,M+1]$ with $x>S^*$, every outside
root $u$ and every move $\alpha$ with $E_\alpha(u,x)>0$,
the following holds.

> On the trip of $\alpha$ the same rule $u$ is an
> outside root with return price $G_\alpha(u)$.

The trip is closed up to stopping. At fixed $u$ the
one-action comparisons are affine in the return
price. Consequently the property preserves optimality
there throughout the segment from $x$ to $G_\alpha(u)$.
The test uses only finite real arrays and quantifiers.
It is vacuous on moves satisfying X (1).

To verify it under the payoff test, on a trip with
positive termination probability the conditional vector
has the common coordinate for each influential player
by conditioning on the terminating state and profile.
At this return price those players are indifferent among
all actions at every state on the trip, since every
stopping outcome has that same expected coordinate
conditional on the final state and profile before the
transition and the kind of stop. Other players cannot
change the transition law. Thus the more general test
holds. No restriction on the current rewards away from
$o$ was used.

## Proof setup

It suffices to solve $o$. From other live starts use
an outside root at the resulting target and reset on
first return, as in X. Such a root exists by Brouwer
using the projection map below. Optimality against
arbitrary behavioral replies up to stopping follows
by iterating the one-step inequalities and using
the uniform tail. Take the outside values as targets
at those starts. The expected prefix length is uniformly
bounded, so the prefix error in totals is bounded by
a constant. Using accuracy $\delta$ at $o$ costs at
most $2\delta n+2MN_\delta$ additionally in prescribed
totals or the upper bound on deviating totals, by
conditioning on the return history. This proves the
reduction, combining prescriptions by the public start.

Suppose $o$ has no solution. A player of type (b)
has Wait as the unique best action against all others
waiting when branches pay original successor levels.
Consequently
$$
 g_i(o,\text{all Wait})\ge p_i,\qquad
     \mathbb E P_i(t)\ge p_i
        \quad\text{on every other player's solo action}.     \tag{3}
$$
For the first assertion use uniqueness also for small
discount weights against these opponents. The discounted
equation then gives $P_i^\delta(o)\le\delta g_i+
(1-\delta)P_i^\delta(o)$. For the second, a violation
would make every action strictly worse than $p_i$ in
expected successor level after a small tremble by the
other player. This contradicts the limiting Bellman
equation. On a solo quit the second assertion holds
conditionally on termination too. If everyone is of
type (b), play all Wait and punish at original levels
on the first switch. By (3) no deviator benefits in
the long-horizon limit, uniformly over deviation times,
as in X (7). Therefore someone is of type (a).

Use the smooth functions of X on
$K_s=\prod_i[P_i(s)-\xi,M+1]$, with $0<\xi<\eta$
also smaller than each positive $p_i-S_i^*$. Write
$K=K_o$, $H=H_o$. Recall that a bounded experiment
stops on a terminal paying $r$ or in live failure
paying $P$. The cost $A_s(v)$ is the infimum of failure
probability plus the sum of prescribed shortfalls
from $v$ over experiments capping every unilateral
expected payment by $v$. Then
$$
      H_s(w)=\mathbb E_h A_s(w+h)+b\cdot w
$$
with a common smooth translation density compactly
supported in $(2\xi,3\xi)^I$ and a small generic
linear tilt $b$. At $o$ the infimum of costs is
positive by identification on rare failures and
uniform punishment as in X. A sequence with vanishing
cost would solve $o$ at a subsequential limit of its
caps. Take $\xi,b$ small enough that each terminal
height $\mathbb E_h\sum_i h_i+b\cdot r(z)$ is below
$\min_K H$ by at least $\gamma>0$. With no terminals
take any $\gamma>0$. Distinct relative local minima
of $H$ have distinct heights by the generic choice.

Use a full rule $q$ consisting of a product at $o$
and an outside rule $u$. Write $W(q,x)$ for its
excursion payment from $o$ and $d(q)$ for its probability
of termination there. An ordinary root is an outside
root together with a Nash product at $o$ paying
$\mathbb E_a U_t$. We use X (2)–(4), which only need
the return-time hypothesis in the present setup.

* At an outside root with $x\in K$, for every
  successor $t$ we have
  $$
       U_{t,i}\ge P_i(t)-(p_i-x_i)_+,\qquad
       H_t(U_t)\le H(x)-\gamma D_t,                           \tag{4}
  $$
  where $D_t$ is the remaining termination probability,
  zero on immediate return and one on a terminal.
  In particular $U_t\in K_t$ on live branches.
* At an ordinary root $W\in K$ and
  $$
               H(W)\le H(x)-\gamma d(q).                     \tag{5}
  $$
* Suppose $x^n\to x$, $q^n\to q$, with $q$ an ordinary
  root at $x$ and every action supported infinitely
  often a best reply at the limit. If $d(q^n)>0$
  tends to zero and $G$ is a limiting conditional
  terminal vector, then
  $$
                       DH(x)[G-x]\le-\gamma.                 \tag{6}
  $$

We will use one detail of (6) in a second application.
When the limiting product at $o$ is all Wait, its root
condition there can be replaced by both of the following.

1. Every unilateral action at $o$ gives expected original
   successor level at most $x_i+\xi$ for its owner.
2. Any action of $i$ used infinitely often at $o$ gives
   expected $U_{t,i}$ equal to $x_i$ against the other
   Wait actions at the limit.

In fact in “States returning surely” of X, only the first
bound and $P(o)\le x+\xi\mathbf1$ are used at $o$ to
supply travel with slack. At other states returning
surely the outside inequalities give the same bounds.
In “Cutting at the first departure from $B$”, the second
assertion gives exactly the conditional tie for each
contributing singleton at $o$. The departure estimates
use (4) on successors, including height $H(x)$ on return,
and never require the other actions to be best replies.
The remaining probability comparison in X uses only
the product structure, fixed transitions and the stopped
laws. This verifies the variant also when unused actions
at $o$ would strictly improve at the outside prices.

## Where waiting can lose a contribution

Write $f(x)=\min_i(x_i-S_i^*)$. For each move $\alpha$
let $B_\alpha$ consist of limits in $K$ of prices
$x^k\in K$ with $f(x^k)>0$ admitting outside roots
$u^k$ such that
$$
                 E_\alpha(u^k,x^k)>0,\qquad
                 E_\alpha(u^k,x^k)\longrightarrow0.           \tag{7}
$$
Each $B_\alpha$ is compact by diagonal selection.
Let $L_0$ be the compact set of $x\in K$ with $f(x)\ge0$
and **some** outside root at which all move gains
are nonpositive. Then
$$
    \max_{\alpha_i}\mathbb E_{\alpha_i,\text{others Wait}}
          P_i(t)\le x_i+\xi \qquad (x\in L_0)                \tag{8}
$$
by (4). At a lower endpoint $x_j=p_j-\xi$ with
$x\in L_0$, player $j$ is necessarily of type (b).
Indeed all quit thresholds are at most $x_j$ and
(8) excludes any move with $J_\alpha>p_j$.

Define the relatively open set
$$
       O=\{x\in K:f(x)>0\}\setminus\bigcup_\alpha B_\alpha,
             \qquad T=L_0\setminus O.
$$
At each $x\in T$ we claim there is a point $v\in K$
such that along $[x,v]$ the height decreases with
strictly negative derivative and $v\notin O$.

First let $f(x)=0$. Use a quit attaining the binding
threshold and its conditional vector $G$. By (8)
we may use the monitored solo trials of
[R, inequality (5)](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
at the all-Wait product on $\{o\}$, as in X (10).
We get $DH(x)[G-x]\le-\gamma$. The direction is
feasible by the owner tie and (3) at all other lower
endpoints. The binding coordinate stays fixed, so
a short positive step gives the claim.

Suppose instead $f(x)>0$ and $x\in B_\alpha$, with
owner $i$. Take a witnessing sequence in (7) along
which the outside rules, the probabilities $d_k=
d_\alpha(u^k)$ and the conditional vectors
$G^k=G_\alpha(u^k)$ converge to $u,d_*,G$.
We prove
$$
                         DH(x)[G-x]\le-\gamma.                \tag{9}
$$

* If $d_*>0$, the solo move at $u,x$ is tied for
  $i$ by (2). Give its successors prices $U_t$ at
  this outside root. At $o$ use R (5) on the same
  singleton with all Wait as base and the level slack
  of (8). On departure the tie persists conditionally
  since immediate returns pay $x$. The departure
  probability is positive since $d_*>0$. Multiply
  the monitored inequality by that probability and
  insert zero excess on immediate return. By (4)
  we obtain
  $$
     DH(x)[\mathbb E_\alpha U_t-x]\le-\gamma d_* .
  $$
  The direction is $d_*(G-x)$ by the stopping identity.
* If $d_*=0$, use the rules $u^k$ and at $o$ give
  the move a positive probability tending to zero,
  otherwise playing all Wait. These excursions have
  positive termination probability tending to zero
  and conditional vector $G^k$. At the limit outside
  optimality holds and all actions used at $o$ give
  their owners exactly the return price. Use (8)
  and the variant of (6) to get (9). The orders of
  vanishing of the move probability and $d_k$ need
  no comparison.

In either case the direction is feasible. For the owner
$G^k_i>x^k_i$. For any other $j$ at a lower endpoint
we have $x_j^k<p_j$ eventually. By (3) and (4),
$$
  x_j^k+d_k(G_j^k-x_j^k)
       =\mathbb E_\alpha U_{t,j}(u^k,x^k)\ge x_j^k ,
$$
so $G_j^k\ge x_j^k$. The comparison holds even for
arbitrarily small $d_k$. Upper endpoints are automatic.

Now for each sufficiently small fixed $\theta>0$ put
$$
     x'=(1-\theta)x+\theta G,\qquad
     x^{k\prime}=(1-\theta)x^k+\theta G^k.
$$
For all large $k$ the latter prices are in $K$ with
positive margin by the same lower-face bounds and
strict room on the other lower coordinates. By the
more general finite test, $u^k$ on the trip remains
optimal at $x^{k\prime}$. Extend this rule to an
outside root there, holding the trip fixed. Indeed
from elsewhere take the values on first entering the
trip as boundary data. Brouwer's projected response
map on the remaining states has a root by the uniform
tail, and it cannot affect the trip. Its gain on the
move is
$$
                         (1-\theta) E_\alpha(u^k,x^k),
$$
since the probabilities and conditional payments on
the trip are unchanged. This witnesses $x'\in B_\alpha$.
Taking $v=x'$ with $\theta$ small proves the claim
by (9). The direction can change from one witness
to another. It is enough to have a single such segment
from each point of $T$.

## Counting only the acceptable outside roots

Use X (8), the residual in ambient coordinates
$$
       y-\pi(q+L(q,x)-m/n),\qquad q=\pi(y),                  \tag{10}
$$
where $\pi$ is Euclidean projection onto the product
of all mixed action simplexes, $L$ lists the pure-action
payments $\mathbb E U_t$ against the other marginals,
and $m$ is the indicator of move actions at $o$,
zero elsewhere. Ordinary degree omits $m/n$. Zeros
are products supported on maximizers of the adjusted
scores. Both residuals have total degree one on a
large ball by shrinking the projected term to zero.
The outside residual does not involve the rule at $o$
or the penalty.

For $x\in O$ let $k(x)$ be the degree of the outside
roots with all $E_\alpha\le0$. This integer is well
defined and locally constant on $O$. In a neighborhood
of each such $x$ there is a positive gap from zero
for every strictly positive gain at an outside root.
Otherwise the finite move list gives (7). The selected
roots are thus open and closed on the compact zero
graph over each sufficiently short closed path segment,
giving degree invariance by excision and homotopy.
With no moves the degree is one. We use the usual
degree-one convention for an empty system. Write
$$
                     D=\{x\in O:k(x)\ne0\}.
$$
It is relatively open, contained in $L_0$, and
$\partial_K D\subseteq T$ by local constancy and
closedness of $L_0$. It is proper in $K$ because a
type (a) player's lower endpoint excludes membership
in $L_0$.

At a root of (10) with $d=0$ the product at $o$ must
be all Wait. A quit would terminate with positive
probability, as would two players using moves. A
supported move of the one possible player then pays
exactly the return price before adjustment, while Wait
does so without adjustment. Conversely, all Wait with
an outside root gives a zero-termination root of (10)
precisely if $f(x)\ge0$ and all gains are at most
$1/n$. On any compact subset of $O$ these are exactly
the outside roots counted by $k(x)$ for all large $n$,
by the uniform gap there. Wait is then strictly best
for each player at $o$ after adjustment. The combined
degree of these roots is $k(x)$, since near their
compact set the projected response at $o$ equals the
pure all-Wait product, and the remaining coordinates
give the independent outside residual. Use the product
rule for degree on a small ball about all Wait times
an isolating neighborhood of the selected outside
roots, as in X. Every such output is $x$.

### Vanishing positive probabilities

At all sufficiently large orders, uniformly at roots
of (10) on $K$, we have
$$
         x_i\le p_i-\xi/2\quad\Longrightarrow\quad
                                   W_i(q,x)\ge x_i.            \tag{11}
$$
For a pure action with expected original successor
level at least $p_i$ and immediate termination probability
$h$, (4) bounds the unadjusted payment below by
$x_i+h(p_i-x_i)$. Such an action exists by the limiting
Bellman equation. If the opponents have probability
bounded below by a fixed positive constant of a non-Wait
action, every move has $h$ bounded below by a positive
constant, by the joint hazard assumption and finiteness.
Thus the bound absorbs the penalty for large $n$.

Near all opponents waiting there are three possibilities.

* For type (b) only Wait can have expected original
  successor level at least $p_i$ by the strict gaps.
  There is no penalty on Wait.
* If $S_i^*\ge p_i$, a maximizing solo quit pays
  strictly more than $x_i$ against waiting opponents
  by at least its termination probability times $\xi/2$.
  By boundedness the strict inequality persists uniformly
  near those opponents, and the quit has no penalty.
* A move with $J_\alpha>p_i$ retains a fixed positive
  level surplus nearby, absorbing the penalty by (4).

Choose the neighborhoods first and then $n$ by finiteness.
The unadjusted value at a root is at least the maximal
adjusted score, proving (11).

Let $Z$ be the compact set of limiting prices at roots
of (10) with orders tending to infinity and positive
$d$ tending to zero. Compactness follows by diagonal
selection. Each point admits feasible strict descent.
Indeed take convergent subsequences of the rules and
conditional terminal vectors. The limiting rule is
ordinary Nash and every action used infinitely often
is optimal there by convergence of the scores. Apply
(6), using $W=x^n+d(G^n-x^n)$ and (11) for feasibility
at lower endpoints. On each compact part of $K$ at
positive distance from $Z$, positive termination
probabilities at roots are bounded below by a common
$\lambda>0$ for all sufficiently large orders.

## Persistence of a nonzero degree

Let $U,V$ be components of the relative open sublevel
$K_l=\{x\in K:H(x)<l\}$. Write $D_l(U,V)$ for the
degree of ordinary roots at inputs in $U$ with output
in $V$. By (5) every ordinary output is in $K_l$.
The selected roots form an open and closed part of
the compact zero graph over each path. Thus the
degree is independent of the input, by excision,
homotopy invariance and path connectedness of the
components. As in X, at finitely many fixed inputs
these same degrees are obtained for all sufficiently
large $n$ using (10) with outputs clipped to $K$.
Along the homotopy removing the penalty every limiting
root is ordinary, so by compactness the clipped outputs
remain in the open sublevel for large $n$.

Let $z_U$ minimize $H$ on $\overline U$. It lies in
$U$, is unique and belongs to neither $T$ nor $Z$ by
strict descent there. At $z_U$ no ordinary output with
$d>0$ lies in $\overline U$ by (5). The same holds for
the clipped positive-termination outputs of (10) for
large orders, by the uniform gap off $Z$. If $z_U$
is outside $L_0$, there are no zero-termination roots
at large orders either, by compactness and the gain
test with $1/n$. If $z_U\in L_0$, it belongs to $O$
and the remaining roots have combined degree $k(z_U)$.
We have proved
$$
 D_l(U,U)\ne0\quad\Longleftrightarrow\quad z_U\in D,
 \qquad D_l(U,U)=k(z_U)\quad\text{when }z_U\in D.             \tag{12}
$$

**Claim.** Whenever $z_U\in D$, the whole component
$U$ is in $D$.

Suppose otherwise. The boundary of $D$ is nonempty.
Write $b_0(x)$ for distance in sup norm to $K\setminus D$.
There are constants $\alpha,c>0$ with the following
properties.

* No relative local minimum in $D$ has $b_0\le\alpha$.
* From a point of $b_0=\alpha$ one can reach first exit
  from $D$ with a mark along the way. Through the mark
  $b_0\ge\alpha/2$ and height is nonincreasing. From
  the mark through exit the height is at least $c$
  below the initial height.

Indeed the segments constructed on $T$ have endpoints
outside $O$, hence outside $D$. For starts sufficiently
close to each boundary point the segment to its same
fixed endpoint has derivative strictly negative on the
entire unit parameter interval. Use a finite cover
of the compact boundary and take a common negative
upper bound on these derivatives. For small $\alpha$
the cover contains all points in $D$ with $b_0\le\alpha$
by compactness. Travel to first exit, marking at a
fixed positive time so short that the displacement
is below $\alpha/2$. The distance function is
$1$-Lipschitz, proving both assertions. This argument
does not need the boundary to be a union of flat faces.

Use the short deformation $J:K\to K$ of X for $Z$.
It moves less than $\alpha/4$, fixes relative local
minima, is nonincreasing in height along the segment
to the image, and for some $\nu,\kappa>0$ satisfies
$$
 \operatorname{dist}(Jx,Z)\le\nu
      \quad\Longrightarrow\quad H(Jx)\le H(x)-\kappa .
$$
Indeed average directions toward fixed feasible
descent endpoints near $Z$ with a partition of unity,
using the zero direction away from $Z$. With nonzero
terms of total weight $a$, the derivative is bounded
above by $-c'a$ for some $c'>0$ and the norm by
$a$ times the diameter. A uniform short step suffices
by continuity of the derivative, with $a\ge1/2$ when
the image is near $Z$. Use the identity for empty $Z$.

Take the infimum $t$ of failing levels for the claim.
The claim holds at $t$ because a compact path witnessing
failure fits at a lower level with the same minimizer.
With the positive probability bound $\lambda$ at distance
at least $\nu$ from $Z$, choose a bad level
$$
         t<l<t+\min(c,\kappa,\gamma\lambda/2).
$$
In a violating component $U$ take a path from $z_U$
to first $b_0=\alpha$ and append the marked segment
to first exit. The mark and the entire remainder are
in $K_t$. Thus $z_U\in K_t$ as well. Write $W_0,W_1$
for the components there at $z_U$ and the mark.
The first lies in $D$ by goodness at $t$, while the
second contains the exit, so they are distinct.

Deform the path through the mark by $J$. It remains
in $U\cap D$, with endpoints still in $W_0,W_1$,
and each point is in $K_t$ or at distance greater
than $\nu$ from $Z$. The number $k_0=k(z_U)$ is
constant on this path by local constancy and is
nonzero. Subdivide into finitely many pieces subordinate
to these two open conditions, merging consecutive
pieces of the same kind and using the first kind at
the endpoints.

On pieces in $K_t$, with $W'$ the component there,
the integer
$$
                D_t(W',W_1)-k_0\mathbf1_{\{W'=W_1\}}          \tag{13}
$$
is constant. Its values agree across each piece of
the second kind as well. On such a compact piece
positive-termination roots of (10) at large orders
have clipped outputs in $K_t$, by the gap, (5) and
passage to ordinary limits. They are separated from
the remaining roots by the same probability gap.
Thus their degree into $W_1$ transports. The remaining
roots have combined degree $k_0$ and output equal to
the input by compactness of the piece in $O$ and the
gain gap. Subtracting their contribution at the two
endpoints gives (13).

At $z_U$ no ordinary output belongs to $W_1\subset U$
by (5). Hence (13) starts and ends at zero. This gives
$D_t(W_1,W_1)=k_0\ne0$. By (12) and goodness at $t$
the whole of $W_1$ lies in $D$, contrary to the exit.
This proves the claim.

At a level above every height the sole component is
$K$ and its degree is one. By (12) and the claim
$D=K$, contrary to properness. This proves the theorem.

## A move earning either zero or three

Take live states $o,t$, player 1 with Wait and Move,
and players 2 and 3 with Wait and Quit. At $o$ without
quits, all Wait loops with stage payments $(1,0,0)$
and Move goes to $t$. With any quit at $o$ terminate.
Player 1 gets one for Wait and two for Move. A sole
quitter gets one, the other opponent zero. Two quitters
get minus one each.

At $t$ both actions of player 1 have identical effects.
With no quits return to $o$. Otherwise terminate with
two to each of players 2 and 3, and three to player 1
for two quits or zero for one. Take all unspecified
current payments zero.

At $o$ the levels are $(1,0,0)$. Wait by player 1
secures one and opponents waiting at $o$ with a single
quit at $t$ cap this player at one. Each opponent
can secure zero by waiting and can be capped at zero
by the other's immediate quit. At $t$ the levels are
$(0,2,2)$ by a single quit to cap player 1 and each
other player's ability to force two. Thus Move has
a strict level loss. Players 2 and 3 are the influential
players on its trip and their terminal payments are
constant there.

At $x=(3/2,3/2,3/2)$ both one sure quit with the
other player waiting and two sure quits are outside
roots. The first gives the mover zero, the second
three, violating X (1). With player 2 quitting surely
and player 3 mixing, the whole interval of payments
to the mover occurs. In particular $x\in B_\alpha$
for Move, by approaching probability $1/2$ from
above for player 3. This contact can occur strictly
above all solo quit thresholds. There is also a direct
solution. Use Move and no quits at $o$, then both
quits at $t$. The terminal vector $(3,2,2)$ bounds
all stage payments coordinatewise and is reached
in at most two transitions.

## Why the segment can fail for other terminal payments

Here is an exact obstruction to inferring that the
direction in (9) stays outside $D$ from (1) and the
return-time assumption alone. The sets $D,L_0,B_\alpha$
and the limiting direction are defined independently
of the hypothesis of no solution.

Use two players, two actions each and live states
$o,t,u$. At $o$ all Wait loops with current payment
$(1,0)$. Player 1 moving alone goes to $t$. Player 2
quitting ends play at $(1,0)$ against Wait and $(2,0)$
against Move. Away from $o$ only player 2 affects play.
At $t$ action A terminates at $(3,2)$ and B goes to
$o$ or $u$ with equal probabilities. At $u$ one action
returns to $o$ and the other terminates at $(0,3)$.
All unspecified current payments are zero. Every pure
profile either stays live surely or terminates surely.

Here $p=(1,0)$. Wait secures one for player 1 and the
other player can cap this at one by waiting at $o$,
using B at $t$ and terminating at $u$. Player 1 can
hold player 2 to zero by waiting and all payments to
player 2 are nonnegative. Thus $P_1(u)=0$ and
$P_1(t)=1/2$ by the limiting equations. Player 1 is
of type (b), player 2 of type (a). In fact all Wait
at $o$ with these same responses to Move solves $o$.

Consider prices near $x=(3/2,1)$. In the outside game
player 2 strictly prefers to terminate at $u$. At $t$
the comparison is between $2$ and $(3+x_2)/2$. Below
$x_2=1$ only A is optimal and Move is profitable.
Above $x_2=1$ only B is optimal and Move is strictly
inferior. There the outside degree counted by $k$
is the total degree one, so those nearby points are
in $D$. On the plane $x_2=1$ player 2 can mix.
At the indicated $x$, probability $1/3$ of A makes
Move exactly tied, since
$$
             \tfrac13(3-3/2)+\tfrac23\cdot\tfrac12(0-3/2)=0.
$$
Slightly higher probabilities witness (7). Thus
$x\in L_0\cap B_\alpha$ for $\alpha$ equal to Move.
Every witnessing sequence has this same limiting mix,
with termination probability $2/3$ and conditional
terminal vector $G=(3/2,5/2)$. The entire short open
segment from $x$ toward $G$ lies **inside** $D$.
The outside rule at the tie ceases to be optimal
immediately. This is an obstruction to the direction
argument, with no claim of failure of equilibrium.

The inspected fixed-menu proposition is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proof is ordinary mathematics only.

**Next question.** With arbitrary rewards on a trip,
(9) still provides a feasible descent at the limiting
gain boundary. Can one continue to a point outside
$D$ at lower height when the trip rule ceases to be
optimal on the segment toward its own conditional
terminal vector? The proof uses the payoff test only
to keep this endpoint outside.
