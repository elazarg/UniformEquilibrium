# Moves from high level regions

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We allow the punishment levels of several players to vary
within the same live end component. We prove that failure
requires a particular choice of actions at the boundary
of a smaller region, by the player whose level falls.
If the staying profiles in the larger region have rectangular
components, the player must have a unilateral move from
the smaller region to a profile reaching a lower level.

The argument extends [local travel](CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md)
(**L0**) and [constant levels](CODEX_FACET__CONSTANT_LEVELS_ON_END_COMPONENTS.md)
(**C0**). Two changes are needed. A correction in the
action scores keeps the limiting products Nash even when
a unilateral move can improve the successor level without
leaving the region. Also, at a low exit threshold we apply
the protection argument first only where the player has
the highest level.

## Setting and theorem

Take finite nonempty player and state sets with finite
nonempty action menus. At a state $s$ players choose
simultaneously and independently conditional on the
public history of realized actions and states, with
no extra signal. The pure profile $a$ gives a signed
reward vector $g(s,a)$ and a law for the next state $t$.
Designate any fixed-payment self-loops as terminals,
calling the other states live. Write
$$
 P_i(s)=\lim_{d\downarrow0} P_i^d(s),\qquad
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,u_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)] ,
$$
with products for the opponents. We use the original
levels throughout. A profile stays in a set of states
if all successors of positive probability belong to it.
A live end component is a nonempty set of live states
having some pure staying profile at every state, the
union of the edges of these profiles being strongly
connected.

A solution at $s$ means a vector $v(s)$ such that for
every $\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ give
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. The payoffs are expected averages
of the first $n$ rewards. Solutions combine over starts
by conditioning on the initial state.

**Theorem.** If any state is unsolved, there are live
end components $C\subsetneq B$ of unsolved states and a
player $i$ with $P_i=p_*$ constant on $C$ and strictly
lower somewhere in $B$. At some $s\in C$ at least one
of the following occurs.

1. At a pure profile staying in $C$, player $i$ can
   switch alone to a profile staying in $B$ and giving
   positive probability to $P_i(t)<p_*$.
2. There is a square of pure profiles obtained by varying
   only $i$ (rows) and another player (columns). Its first
   column stays in $C$, the upper right stays in $B$, and
   the lower right has positive probability of leaving $B$.
   Moreover $p_*=\max_B P_i$, and at this same state there
   is a move by a nonempty group of players other than $i$
   from a pure profile staying in $C$ to a profile staying
   in $B$ and giving positive probability to $P_i(t)<p_*$.
   All proper subchanges stay in $C$.

The pure profiles for the last assertion need not be
the top row of the square. The theorem gives a sufficient
condition for existence by excluding these two patterns
in the game data, without identifying unsolved states.
For example, at each state of each live end component
join the pure profiles staying there by unilateral adjacency.
If every component of these profiles is a product of menus,
the second pattern is impossible. The three staying vertices
of its square are connected and force the fourth one in
a product. Only the first test is then needed.

## Proof setup

Suppose there are unsolved states and neither pattern
occurs among them. Bound absolute rewards by $M\ge1$.
Use L0 through the choice of the first sink $T$, without
stopping when levels vary. We recall explicitly what
we need from that construction.

* At an unsolved state $s$ use
  $K_s=\prod_i[P_i(s)-\xi,M+1]$ for small $\xi>0$. The
  smooth potential $H_s$ is the cost of bounded public
  experiments, smoothed by a common translation supported
  in $(2\xi,3\xi)^I$ and tilted by a small common linear
  form. The raw cost at caps $v$ is the infimum of failure
  probability plus the sum of prescribed shortfalls from
  the caps under those caps on all unilateral replacements.
  Failure pays original successor levels and successful
  arrival at a solved state pays its fixed solution.
* The highest box minimum is $m$ on a set $D$ of states,
  with common minimizer $y$. Pay $u_t=y$ there. The
  other assigned prices have heights strictly below $m$
  and satisfy $u_{t,i}>P_i(t)-\xi$, with weak inequality
  on $D$. Use the genericity of L0 and C0 also for
  restrictions to intersections of the boxes. These are
  finitely many extra boxes fixed before the tilt. Thus
  relative local minima of equal height give the same
  vector, and partial derivatives have strict endpoint
  signs at critical points. Critical means no strictly
  negative derivative in a feasible direction.
* At all $s\in D$ the ordinary Nash products paying $u_t$
  stay in $D$. Take $T$ as in L0, a sink on $D$ for the
  products staying there with
  $Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)
       <y_i+3\xi/2$ for every player.
  In particular at $s\in T$ the ordinary Nash products stay
  in $T$, since they satisfy $Q\le y+\xi\mathbf1$.
  Travel at these caps makes all $H_s$ on $T$ agree near
  $y$ within the intersection of the boxes. The geometric
  tails concern prescribed play only.

Write $a$ for the common gradient at $y$, using the
full-dimensional intersection for equality of derivatives.
Then $a_i\ge0$. Whenever $a_i>0$, **all** states of $T$
satisfy $P_i(s)=y_i+\xi$. Indeed the derivative vanishes
at any state where the coordinate is interior and no
upper endpoint is used at $y$.

A minimal exit from $T$ at an ordinary Nash product changes
a nonempty set of players to specified pure actions with
positive chance to leave $T$, all proper subsets having
zero chance. As in (2) and (4) of L0, for each such joint
exit and for each such solo exit tied for its owner,
$$
        a\cdot\mathbb E[u_t-y\mid t\notin T]<0.                \tag{1}
$$
Here a tie for $i$ means conditional mean $y_i$ on exit.
In fact every minimal exit has some mass outside $D$,
by mixing the changes with small independent probabilities
and using the sink property. The monitored trial inequality
of [R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
then gives (1). It only needs the travel slack and the
price bounds above. The uniform ratio in L0 is unnecessary
below, since we will let the added positive weights tend
to zero.

## Selection when successor levels vary

Partition each class of equal **vector** $P$ in $T$ into
maximal sets $A$ with the travel property of L0. At level
$p=P|_A$, for every $\eta>0$ the transitions of products
staying in $A$ with $Q\le p+\eta\mathbf1$ must connect $A$
strongly. Singletons qualify and intersecting qualifying
sets have qualifying union. By L0's separation (6) there
are $\ell_i^A>0$, $\gamma_A>0$ and $z_A$ on $A$ with
$$
       \ell^A\cdot(\mathbb E_q g(s,\cdot)-p)
               +\mathbb E_q z_A(t)-z_A(s)\le-\gamma_A        \tag{2}
$$
at all products at $s\in A$ staying in $A$ with $Q\le p$.
Otherwise the balanced mixture of live rewards would
solve states in $A$ by block play and travel within $A$.

Use a common parameter $\delta\downarrow0$, putting
$b_i=a_i+\sqrt\delta$ and $d_i=\delta\ell_i^A/b_i$ at
$s\in A$. When working at $s$, use those discounts to
evaluate every successor. For each player at this state
define scores extended by expectation from pure profiles,
$$
 \begin{aligned}
 J_i&=\mathbb E[P_i(t)-P_i(s)],\qquad
 L_i=\mathbb E[u_{t,i}-y_i],\\
 T_i^\delta&=\mathbb E\left[P_i^{d_i}(t)-P_i^{d_i}(s)
          +\frac{d_i}{1-d_i}(g_i(s,\cdot)-P_i^{d_i}(s))\right].
 \end{aligned}                                               \tag{3}
$$
The discounted scores converge uniformly to $J_i$,
and their maximum over own replies is nonnegative
against each product of opponents. Use the comparison
centers of (8) in L0. Against opponents $v$, these are
mixed replies $w_i$ satisfying
$$
 T_i^\delta(w_i,v)\ge0,\qquad
 J_i(w_i,\alpha_j,v_{-j})
    \ge-\omega(\max_{\alpha_i}J_i(\alpha_i,v)+\delta)          \tag{4}
$$
for every single opposing change $j,\alpha_j$. They form
a nonempty compact convex set with closed graph, with
$\omega$ continuous and vanishing at zero. L0's separation
and independent trembles use just the two score properties
stated after (3).

### An offset for actions of positive limiting hazard

Fix $n\ge1$. For an input product $q$ write $h$ for its
probability of leaving $T$, and $h_\alpha$ for that
probability under player $i$'s pure action $\alpha$
against $q_{-i}$. Pure scores below use those same opponents.
Put
$$
 \begin{aligned}
 c_\alpha&=\min\{1/n,(J_i(\alpha)-L_i(\alpha))_+\},\\
 \sigma_i&=\sum_\alpha q_i(\alpha)c_\alpha,\qquad
 \beta_i=\min\{1/n,\sigma_i+\sqrt{\sigma_i/n}\},\\
 F_i^\delta(\alpha)&=
 L_i(\alpha)+T_i^\delta(\alpha)-J_i(\alpha)+c_\alpha
       +\beta_i\min\left\{1,\frac{h_\alpha}{(h+\delta)^{1/4}}\right\}.
 \end{aligned}                                               \tag{5}
$$
Extend the last score linearly in the reply **after**
these operations. All parameters of the score are held
fixed during maximization. As in L0 take simultaneous
fixed points at each state with centers (4), requiring
$q_i$ to maximize
$$
             v_i\cdot F_i^\delta
                     -\frac1{2n}\|v_i-w_i\|_2^2.              \tag{6}
$$
Kakutani applies on profiles and centers, since at fixed
positive $\delta$ the scores are continuous and (6) has
a continuous unique maximizer.

At each order $n$ take common subsequential limits of
these products and centers as $\delta\to0$. For all
sufficiently large $n$ each limiting product stays in $T$.
Indeed a violating sequence as $n\to\infty$ at a fixed
state converges along a subsequence to an ordinary Nash
product, by the uniform bounds on the corrections. Hence
the positive hazards tend to zero. The support decomposition
of L0 after (10) gives a limiting conditional vector in
the convex hull of the means in (1). Specifically separate
the actions in the limiting supports and each individual
outside action. Zero limiting hazard at a fixed pattern
of changes is eventually exactly zero, and a nonminimal
positive pattern contributes negligibly relative to a
minimal positive subpattern by independence. A contributing
singleton must be tied since it occurs in support along
a subsequence. Yet when $a_i>0$, (3) has $L_i\ge J_i$
on every action by the price bounds. Both $c_\alpha$ and
the offset in (5) then vanish. After taking the discount
limit at fixed order, comparison with the center gives
$L_i(q)\ge0$ by (4) and (6). Dividing by the positive
hazards contradicts (1).

Fix such an order and use $q_s,w_s$ for the fixed-order
limits. **Each $q_s$ is ordinary Nash at the prices $u$.**
Here a reply staying in $T$ may have positive $J_i$, so
the projection argument of L0 alone would not suffice.

Suppress the state subscript and take a further subsequence
on which all offsets converge. For a supported action of
the limit the offset tends to zero, since along the sequence
$h_\alpha\le h/q_i(\alpha)$ and $h\to0$. The common supported
marginal at the limit is therefore
$$
              \lambda=c_\alpha+(w_i(\alpha)-q_i(\alpha))/n.
$$
We have $\lambda\le\beta_i$ at the limit. Indeed at some
supported action $q_i(\alpha)\ge w_i(\alpha)$, giving
$\lambda\le1/n$. For $\lambda>0$, the sum of the positive
parts of $q_i-w_i$ is at most $\sigma_i/\lambda$, since
on each such action $c_\alpha\ge\lambda$. This also bounds
the sum of the positive parts of $w_i-q_i$. Averaging the
display with weights $q_i$ yields
$\lambda\le\sigma_i+\sigma_i/(n\lambda)$, which implies
the other bound in (5). On an action with positive limiting
hazard the entire offset $\beta_i$ applies. Its marginal
is at least $L_i(\alpha)+\beta_i$ and at most $\lambda$.
All these actions therefore have $L_i\le0$, while actions
staying in $T$ have $L_i=0$. This proves the assertion.

## The second sink and the highest levels

As in L0, allow every enlargement of the individual
supports of $q_s$ to a product face staying in $T$.
Let $B$ be a sink of the union of all their edges.
It is a live end component of unsolved states. All the
allowed faces at states of $B$ stay in $B$. Every minimal
exit from $B$ at $q_s$ puts positive mass outside $D$,
since otherwise either the second sink or the first sink
would be violated as in L0.

Write $p_i=\max_B P_i$, $l_i=p_i-\xi$ and
$K=\bigcap_{s\in B}K_s=\prod_i[l_i,M+1]$.
Let $S_i$ be the largest conditional payment of $u_{t,i}$
on leaving $B$ by a solo move of $i$ against the products
$q_s$, using $-M-2$ for an empty list. Thus $S_i\le y_i$.
At any $s\in B$ with $P_i(s)=p_i$, suppose the conditional
payments for this player at this state are all at most $l_i$.

* Each action leaving $B$ has $J_i<0$ by the strict
  price bound off $D$ and $P_i(t)\le p_i$ inside $B$.
  All other actions have $J_i\le0$ as well.
* Hence $\max J_i=0$, the limiting center uses only
  zero-score $J_i$ actions, and those actions stay in
  $B$ at level $p_i$ for this player. On the simplex of
  actions staying in $B$ the limiting scores (5) vanish.
  Indeed $L_i=0$, $c_\alpha=0$ there, and $\sigma_i=0$
  since $q_s$ stays there. Thus $q_{s,i}=w_{s,i}$ by
  (6) restricted to this simplex.
* In particular $q_s$ preserves the high level $p_i$
  surely. Every single opposing change has expected
  original successor level for $i$ at least $p_i$ by
  (4). In particular any such change staying in $B$
  preserves that level surely.

### A forced choice at the high level

We claim
$$
                S_i\le l_i\quad\Longrightarrow\quad
                P_i\text{ is constant on }B.                 \tag{7}
$$
If not, let $E=\{s\in B:P_i(s)=p_i\}$, nonempty and
proper. At each state of $E$ take the entire unilateral
adjacency component of pure profiles staying in $E$
which contains the support of $q_s$. This makes sense
by the preceding observations. Let $C$ be a sink strongly
connected component of their union of transitions.
Every profile in these components at its states stays
in $C$, and $C$ is an end component.

Some allowed enlargement at a state $s\in C$ in the
definition of $B$ has a transition out of $C$, since
those edges connect $B$ strongly. Its face must have
a profile going below $p_i$, since otherwise it is
connected within the profiles staying in $E$. Choose
a baseline vertex in the support of $q_s$ and a minimal
set of changes within the face giving positive probability
of going below $p_i$. All proper subchanges stay in $C$
by connectivity to the baseline through profiles staying
in $E$. If the set contains $i$, undoing just that change
gives pattern 1. Otherwise the move needed in the last
part of pattern 2 has been obtained.

There must also be a square as in pattern 2 if pattern 1
is absent. To see this, let $J$ be a minimal set of
changes within the same enlarged face giving a positive
probability of a lower level **against the remaining
marginals of $q_s$**. Each switched action is outside
its original support, by minimality. For every combination
of remaining support actions all proper subchanges stay
in $C$ by the same connectivity argument. Again $i\notin J$
in the absence of pattern 1. Fix support actions for all
remaining players witnessing the lower outcome on the full
change. Denote the fixed action of $i$ by $\alpha$.

Consider any action $\beta$ of $i$ staying in $B$ against
the original opponents. It must stay in $C$ against their
supports by absence of pattern 1 and adjacency. Compare
the two rows $\alpha,\beta$ as we make subsets of $J$
in the fixed witness, starting with the empty subset.
If no indicated square exists, the $\beta$ row stays
in $B$ at each successive subset. Indeed at an edge to
the next subset the earlier column stays in $C$, and the
new $\alpha$ entry stays in $B$. An escape from $B$ in
the new $\beta$ entry gives the square. At a proper subset
the $\beta$ entry must then stay in $E$ by absence of
pattern 1, and hence in $C$ by adjacency. At the full
subset the $\beta$ entry must give positive probability
of a lower level, since otherwise it stays in $E$ and
hence in $C$ by the preceding column, giving pattern 1
on switching back to $\alpha$. The identical-row case
has the same lower outcome directly.

Apply the argument also to any other remaining support
entries. At the full switch the $\beta$ row always stays
in $B$, and at the witness it has a strictly lower
expected level. Have the members of $J$ independently
tremble to the specified actions with small positive
probability. Every formerly staying reply of $i$ now has
$J_i<0$. Every other reply already had $J_i<0$, which
persists. This contradicts the limiting Bellman equation
and proves (7).

## A threshold and the geometry on the common box

We have
$$
                         S_i\ge l_i\quad\text{for some }i.    \tag{8}
$$
Otherwise by (7) $P=p$ throughout $B$. By the preceding
high-level comparison, $Q(s,q_s)\le p$ there. Slight
perturbations on the allowed faces give the travel property
in the partition leading to (2), so $B$ lies in one $A$.
Take $s$ maximizing
$$
               \sum_i b_i P_i^{d_i}(s)-\delta z_A(s)
$$
over $B$, fixed along a subsequence. Use the prelimit
products $q^\delta,w^\delta$ at this state. At the limit
each action leaving $B$ against the limiting opponents has
both $J_i<0$ and $L_i<0$. Also $q_{s,i}=w_{s,i}$ and
$\sigma_i=0$ at the limit. Thus each such action has
strictly inferior limiting marginal in (6). For small
$\delta$ all $q_i^\delta$ are supported on actions staying
in $B$ against the limiting opponents.

Project $w_i^\delta$ onto this last simplex. This can only
increase $T_i^\delta$ for small $\delta$ since it spreads
the removed mass equally on actions with limiting score
zero. The projection minimizes the penalty there. Clipping
of $c_\alpha$ is inactive there for small $\delta$, since
$J_i,L_i\to0$ there at fixed $n$. Thus $F_i^\delta$ is
at least $T_i^\delta$ on this simplex. By (4) and (6)
its expectation under $q^\delta$ is nonnegative. Put
$$
 R_i(t)=\max\{u_{t,i}-y_i,P_i(t)-p_i\},\qquad
 h_B=\Pr_{q^\delta}(t\notin B).
$$
Bounding the maximum of two expectations by the expectation
of the maximum yields
$$
 0\le\sum_i b_i(T_i^\delta-J_i)(q^\delta)
               + b\cdot\mathbb E_{q^\delta}R(t)+o(1)h_B.     \tag{9}
$$
Indeed $\sigma_i=O(h_B)$ since $J_i,L_i$ both use zero
increments on $B$. Thus $\beta_i=O(\sqrt{h_B})$, and the
mean of the factor multiplying $\beta_i$ in (5) is at most
$h/(h+\delta)^{1/4}\le h_B^{3/4}$. The offset cost vanishes
even relative to the departure probability.

The first term on the right is at most
$-\delta\gamma_A/2+o(1)h_B$ as in (13) of L0. Inside $B$
the weighted continuation differences are bounded above
by $\delta(z_A(t)-z_A(s))$ by maximality. Outside $B$
the differences of $P^{d_i}_i-P_i$ contribute $o(1)h_B$.
The current terms give
$\delta\ell^A\cdot(\mathbb E_{q^\delta} g-p)+o(\delta)$
since $b_i d_i=\delta\ell_i^A$. Apply (2) at $q_s$.

If $h_B>0$ along a subsequence the conditional exit laws
have limits in the convex hull of minimal **joint** exits
from $B$ by the support argument following (6). These are
also minimal exits from $T$ with positive mass outside $T$.
On coordinates with $a_i>0$ we have $R_i(t)=u_{t,i}-y_i$
everywhere, zero on $T$. Thus (1) gives a strictly negative
conditional mean of $a\cdot R$ on each such exit from $B$.
There are finitely many at this fixed product, and $b\to a$.
Consequently the second term in (9) is at most $-\kappa h_B$
for some $\kappa>0$ for small $\delta$ (trivially if $h_B$
is eventually zero). This contradicts (9) and proves (8).

### Reduction to deterministic choices

On $R_*=\{x\in K:x\ge S\}$ pay $x$ inside $B$ and keep
$u$ elsewhere. Every $q_s$ is Nash, giving $Q\le x+\xi\mathbf1$.
Perturbations inside the allowed faces supply travel near
$R_*$, so the $H_s$ agree there on $K$. Write $H$ for any
one such potential. Whenever $x_i=l_i$ in $R_*$, (7) gives
$P_i=p_i$ on $B$ and the high-level comparison gives protection
against each other player's switch at the designated products.
In particular the conditional price on departure for $i$
is at least $l_i$ by subtracting the inside contribution
to the expected original level.

We can now apply the entire contact argument of L0 on $K$.
Here are the details of its dependence on the levels.
At contact $x_i=S_i$ a solo exit attaining it has
conditional vector $G$ with $G_i=x_i$ and
$$
              DH(x)[G-x]\le
              \mathbb E[H_t(u_t)\mid t\notin B]-H(x)<0
$$
by travel and some mass outside $D$. Its direction is
feasible by protection. Thus $y$ is strict in every
threshold. By (8) there is contact. The path argument
of [F](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
as applied after (14) in L0 gives a critical $x\in R_*$
for $K$ which is not a strict relative local minimum.
It has $H(x)>m$.

At this $x$, consider **any** staying Nash product at
a state of $B$. Each player on a lower face has just one
staying reply by L0's slice convexity argument. The monitored
derivative is strictly negative for every joint minimal
exit and every tied solo exit, since all outside heights
are at most $m$. A tied exit only to $D\setminus B$ would
give $G=y$, a feasible descent. Thus each lower-face
player's actions leaving $B$ have strictly negative $J_i$,
using constancy of this player's level and strict room
off $D$ in the tie case. For an exit by others a conditional
price below $l_i$ would make the unique staying reply
strictly negative in $J_i$ as well under small independent
trembles to the specified actions. This is impossible.
Lower-face players cannot participate in minimal joint
exits by uniqueness of their staying reply. So all the
indicated descents are feasible and no such exits exist.

The open and closed argument of L0 now gives at each
$s\in B$ a rectangle $Q_s$ of pure profiles, the whole
unilateral adjacency component staying in $B$ containing
the support of $q_s$. As in C0 use the same notation
for its product face. Two varying players or a random
successor at a pure profile would give local convexity
in all directions, by centered independent indicators
or a centered successor indicator as in L0. Hence at
most one player, called the controller, has a choice
there (designate one if nobody does), and every profile
in the rectangle has a deterministic successor. These
edges connect $B$ strongly since they include all the
allowed enlargements. No constancy of levels was needed
in this step except on the lower faces identified by (7).

## Degree induction with different boxes

We apply the degree induction of C0 to these rectangles.
We give the modifications, including where the common box
is needed. Write $E$ for any nonempty subset of $B$ with
some retained choice at every state and strongly connected
retained edges. Retain precisely the choices in $Q_s$ with
successor in $E$, giving $Q_s^E$. Such an $E$ is a live
end component. Set
$$
 p_i(E)=\max_E P_i,\quad l_i(E)=p_i(E)-\xi,\qquad
 K_E=\bigcap_{s\in E}K_s .
$$
Use C0's outside assignments on every profile outside $Q_s$,
paying $u_t$ except for $y+\tau\mathbf1$ on $D$, even when
the successor is in $B$. Use **the successor's own box**
$K_t$ for any price on a removed choice in $Q_s$ leading
to $t\notin E$, with strict room above its lower faces.
Keep these prices fixed on further restriction. All outside
branches pay strictly more than $P(t)-\xi\mathbf1$.
Let $e$ bound their heights.

As in C0 project $q_s$ onto $Q_s^E$ to obtain $q_s^E$.
Use $S_i^E$ for the maximum expected payment on a unilateral
outside action against these designated opponents over $E$,
with the same empty convention as before. This prices the
whole action. At $B$ we have for small positive $\tau$
$$
          y_i>S_i^B\ \ (\text{all }i),\qquad
          S_i^B\ge l_i(B)\ \ (\text{some }i).                \tag{10}
$$
Indeed each outside action against the designated opponents
leaves $B$ with positive probability by adjacency. At
$\tau=0$ use strictness at $y$ and (8), with $y_i\ge l_i(B)$
on branches staying in $B$. The strict margins stay uniformly
positive. Here the outside bound can be taken as $e_\tau\ge m$
tending to $m$.

### Protection after removing choices

We need the following three observations.

1. Suppose $P_i(s)=p_i(E)$ and at some product of $Q_s^E$
   every outside action of $i$ pays at most $l_i(E)$.
   All these actions have strictly negative $J_i$ by the
   price bounds, and inside actions have nonpositive $J_i$.
   At least one inside reply preserves the highest level
   surely, by the limiting Bellman inequality. For a
   noncontroller the unique inside reply then has expected
   original level at least $p_i(E)$ against every single
   opposing switch. Otherwise a small tremble makes every
   reply strictly negative. In particular every retained
   controller edge leads to the highest level in that case.
2. We have
   $$
              S_i^E\le l_i(E)\quad\Longrightarrow\quad
              P_i\text{ is constant on }E.                   \tag{11}
   $$
   Indeed by observation 1 the subgraph at the highest
   level has an outgoing edge there at each vertex. Take a
   sink $C$ of this subgraph, a live end component. If
   the highest level is proper, strong connectivity in $E$
   gives a retained edge from $C$ to a lower level. By
   observation 1 it must be controlled by $i$. Switching
   from a choice in $C$ to that edge gives pattern 1 with
   larger set $E$.
3. Suppose $P_i$ is constant on $E$ and at $s$ all outside
   actions of controller $i$ pay at most $l_i(E)$. No choice
   in $Q_s$ could have been removed at $s$. Indeed a removed
   choice to $t\in B\setminus E$ must have $P_i(t)<p_i(E)$
   by strict room, giving pattern 1 with smaller set $E$
   and larger set $B$. Thus the controller uses the original
   marginal at $q_s^E$. This marginal is protected against
   each other player's switch in expected original level.
   To verify this directly, every action outside $Q_s$ by
   $i$ has $J_i<0$ by the **whole** assigned payment, and
   every action in the menu has $J_i=L_i=0$. The controller
   faces unique opposing actions on this rectangle. Thus
   the limiting center in (4) stays inside, $\sigma_i=0$,
   and (5)–(6) restricted to the menu give $q_{s,i}=w_{s,i}$.
   Apply (4) with $\max J_i=0$.

Write $f_E(x)=\min_i(x_i-S_i^E)$ and
$R_E=\{x\in K_E:f_E(x)\ge0\}$. By (11), at **any** point
of an individual box $K_s$, $s\in E$, where $f_E\ge0$,
the point belongs to $K_E$. Indeed each varying coordinate
has $S_i^E>l_i(E)$ and each constant one has the same floor
at every state. Thus paths starting at a common point with
positive margin stay in the common box through first contact.

### Local estimates and degree

At inputs in $R_E$ the designated products are Nash.
Travel and equality of heights near these inputs in $K_E$
follow exactly as in C0 by small perturbations of the
controller. Use common height $H$ there. For an ordinary
Nash product with arbitrary internal inputs $v_t\in K_t$,
the output $w$ at $s$ satisfies
$$
                w\in K_s,\qquad H_s(w)\le
                         \mathbb E[\text{branch height}].    \tag{12}
$$
This is C0 (2), using the limiting Bellman bound at $s$
and the common translation on the successor boxes.
Thus C0's degree $D_s(U,V)$ uses components of the open
sublevel in **each individual** $K_t$ for inputs and
in $K_s$ for the output. Use (4) of C0 with clipping of
outputs to $K_s$ for the perturbed degrees. Homotopy
invariance, total degree and local degree one at a strict
designated product are unchanged.

At contact for a designated product, the trial inequality
of C0 (3) gives derivative at most $e-H(x)$ toward the tied
outside vector. The direction is feasible in $K_E$.
Indeed all players on lower faces have constant level
on $E$ by (11), so observations 1 and 3 give protection
against the switch for each such nonowner. The same argument
works for a tie at a designated product at a common price
where this product is Nash and each lower-face player has
constant level on $E$.

For the small outside probability estimate C0 (5) we use
the following precise qualification. At the limiting
common input $x\in K_E$ assume that
$$
            x_i=l_i(E)\ \Longrightarrow\
                     P_i\text{ is constant on }E.             \tag{13}
$$
Assume travel near $x$ as there. The center in the perturbed
residual may still be $q_s^F$ for a parent $F\supseteq E$.
For roots approaching a staying product in $Q_s^E$ with
positive outside probability $d_n\to0$, any limiting
conditional outside vector $G$ satisfies
$$
               DH(x)[G-x]\le e-H(x),\qquad
               G_i\ge x_i\quad(x_i=l_i(E)).                  \tag{14}
$$
Indeed the limit is Nash and only tied solo actions
contribute, as the multiple outside probability is
$O(d_n^2)$ by independence. This gives the derivative
bound by the trial inequality. For a lower-face player
every outside action against the limiting opponents pays
at most the floor. If this is the controller, observation 3
gives that no choice was removed there, so the parent
center is the original protected marginal. If a noncontroller,
observation 1 protects the unique action at the limit.
In either case the center stays in the smaller face and
gives expected excess over the current common input at
least $-o(d_n)$, by conditioning on single opposing outside
actions. The actual reply does at least as well by the
quadratic penalty centered there. Division by $d_n$ proves
(14).

### The two steps for lower tuples

Consider a tuple $W$ of components in the individual boxes
of a parent $F$ at level $h$, with nonzero diagonal degrees
and all minima above the parent's outside bound as in C0 (6).
Take the highest minimum $m'$ on the tuple, common vector
$z$ at the states attaining it, and inputs in the other
components strictly above their own floors with heights
below $m'$. By (12), ordinary roots with output in the
selected components at the highest states must stay on the
face leading to these states. Choose a sink $E$ there
using all retained edges as in C0. At its states the
removed choices all lead to the lower states, so the
outside bound for $E$ can be taken strictly below $m'$.
Travel near $z$ follows from the ordinary roots, by
perturbing on the face.

Here (13) holds **before** identifying the designated
products as Nash. Indeed $z$ is a local minimum in each
individual box at states of $E$. The gradients agree by
travel and full dimension of the intersection. If a
coordinate at the common floor were varying, its partial
would be strictly positive at a highest state by genericity
and zero at a lower one. Thus (14) applies. Local minimality
excludes small positive outside probabilities for perturbed
roots with output in the selected components in the limit.
A staying perturbed root must be $q_s^E$ by projection of
the parent center. As in C0, taking the limit gives Nash,
and any outside tie would give feasible strict descent
by (13) and protection. Consequently $f_E(z)>0$.

For the second step suppose the components of $W$ on $E$
coincide as sets with $V$, $f_E>0$ on $V$, and $x$ belongs
to every component on $F$. If $E$ is proper, let a choice
of controller $i$ at $s\in E$ lead to $t\in F\setminus E$.
Write $u'_t\in W_t$ for its fixed price. We have
$$
  u'_{t,i}\le S_i^E\le\alpha:=\inf_{w\in V}w_i<x_i,\qquad
                          S_i^E>l_i(E).                       \tag{15}
$$
The last inequality follows from (11) and observation 3
since a choice was removed. The strict inequality at $x$
now follows by relative openness. On a path from $u'_t$
to $x$ in $W_t$ take $v$ with $v_i=\alpha$, and take
$w\in\overline V$ with $w_i=\alpha$.

The mixtures $(1-\beta)w+\beta v$ lie in $K_E$ for
sufficiently small $\beta>0$. Indeed any $j$ with
$S_j^E>l_j(E)$ has room at $w$. For the others (11)
gives constancy and $j\ne i$. Observation 1 applied to
the noncontroller $j$ at $s$ gives $P_j(t)\ge p_j(E)$
on the deterministic switch. Hence $v_j\ge l_j(E)$.
The same bounds apply uniformly to the approximants
$w^k\in V$, $v^k\in W_t$ with matching $i$ coordinates
tending to $w,v$. Such $v^k$ exist by relative openness
since $w_i^k\ge\alpha=v_i$ and the upper endpoint is common.

Now C0 (7) applies. Mix the controller's designated
distribution with the route to $t$ of probability $\beta$.
Equality of the controller caps and strict translated room
for unsupported replies give
$$
 H_s((1-\beta)w+\beta v)
      \le(1-\beta)\mathbb E_{q_s^E}H_d(w)+\beta H_t(v)<h,
$$
where $d$ is the internal successor. For the approximants
the segments stay in the sublevel from $w^k$, hence in
$W_s=V$. Relative closedness in the sublevel puts the
displayed mixture in $V$, contradicting (15) and openness
at coordinate $\alpha$. This forces $E=F$.

### Applying persistence

These checks allow the persistence lemma of C0 with tuples
in the individual boxes and common inputs in $K_E$.
For precision, the remaining uses of a common box in
that argument are as follows.

* At a positive margin or through first contact a common
  path lies in $K_E$ by (11), so all the heights agree
  along it. Conversely a path in any single component
  starting at the common minimum has this property until
  first contact. Thus failure of coincidence or strictness
  still gives a path to contact.
* In the uniform descents of C0 take the deformation on
  $K_E$. The segment toward a maximizing move has uniform
  room for small nonnegative margins by observations 1
  and 3 for every $j$ with $S_j^E\le l_j(E)$, using (11).
  The other nonowner coordinates have fixed room, and the
  owner moves toward its threshold. The exceptional set of
  small positive outside probabilities in C0 is at strictly
  positive margin, so (13) follows from (11). Thus (14)
  gives feasible strict descent there. All deformed segments
  through the mark have positive margin, preserving membership
  in the individual sublevels as in C0.
* Transport of the integer C0 (9) on this path uses (12)
  and the degree in each state's own box. Hence it gives
  diagonal degrees one at the tuple containing the mark.
  The two steps above apply to that tuple. The induction
  on the number of states, followed at each size by the
  first failing level argument, therefore gives coincidence
  and strictness in the persistence lemma just as in C0.
* For the initial tuple at $B$ take the two balls of C0
  about $y$ intersected separately with each $K_s$. Uniform
  strict margin on the larger ball by (10) makes these
  intersections identical by (11). Uniqueness of each
  minimum gives the required height gaps by compactness.
  In particular for sufficiently small $\tau$ every output
  at $y$ belongs to the initial component at the transport
  level by (12) and the smaller ball. The same transport
  and persistence argument of C0 gives strict margin on
  the tuple containing $y$ at every level above $m$.

At a level above all heights, this last tuple contains
all of $K_B$ in every component, contradicting (10).
This completes the proof.

## Checks and scope

* Take two live states $s,t$. Player 1 chooses Wait or
  Switch and player 2 chooses Stay or Quit. Stay implements
  the first player's decision, with zero live rewards.
  Quit ends play at $(0,1)$ at $s$ and $(0,0)$ at $t$.
  Player 1's level is zero. Player 2's level is one at
  $s$ by quitting and zero at $t$ since player 1 can wait.
  The full end component contains both singletons and has
  varying levels, yet neither pattern occurs. Player 2 has
  no alternative staying action. Waiting and immediately
  quitting also give a direct solution.
* Instead let player 1 choose Wait, Switch or Cash, with
  player 2 choosing Stay or Stop. Against Stay, Cash ends
  at $(1,0)$ and the other actions implement the indicated
  transitions at zero live rewards. Stop ends regardless of
  player 1 at $(1,0)$ at $s$ and $(0,0)$ at $t$. Player 1's
  levels are one and zero by Cash and Stop. Switching alone
  at $s$ realizes pattern 1. The game has a direct solution
  by Cash and Stop. The patterns are necessary for failure,
  not sufficient.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical argument only.

**Next question.** Can one assign a lower continuation
on the choices in pattern 1 while retaining the degree
calculation at a common price on the remaining choices?
The lower level of the moving player gives room in that
coordinate at the successor. One must also control the
height there.
