# Local travel and deterministic regions

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can we obtain uniform equilibrium payoffs without assuming
that the states communicate at their punishment levels?
We give a result using only travel extracted in the proof.
In particular it applies when the levels are constant on
each live end component and **every pure action profile
that stays live has two or more possible successors**.
The actual obstruction we obtain is more restrictive. It
requires a region of deterministic transitions with at
most one player able to vary a staying action at each state.

The proof combines the discounted comparison in
[the common maximizer proof](CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md)
(**W**) with a choice of two successively smaller sets of
states. The first choice gives a strict drop in smoothed
cost on certain exits. The second identifies the
states between which we can travel while varying the
continuation payoff. In particular the second set need
not be a sink for all the actions of the first.

## Model and result

Take finite nonempty player and state sets and finite
nonempty action menus. At state $s$ a joint action $a$
pays a signed vector $g(s,a)$ and gives the law of the
next state $t$. The players act simultaneously, independently
given the public history of realized states and actions.
There is no extra signal. Bound absolute stage rewards
by $M\ge1$. Designate any fixed-payment self-loops as
terminals and write $S$ for the other, live states.

Use the original independent-opponent discounted levels
and their limits as in
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md).
$$
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
   \mathbb E_{\alpha_i,u_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],
 \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
Here $u_{-i}$ is a product. Write
$Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)$.
A product stays in a set if it gives probability one to a
successor there. A live end component is a nonempty $T\subseteq S$
with a pure profile staying in $T$ at every state of $T$ and
strongly connected union of the transitions of such profiles.

A solution at $s$ means a vector $v(s)$ such that for every
$\epsilon>0$ there are a behavioral profile $\sigma$ and
a threshold $N$ satisfying
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for all horizons $n\ge N$, players and unilateral behavioral
replacements. These are expected averages of the first $n$
rewards. Solutions from all states combine by conditioning
on the observed start.

**Theorem.** If some state has no solution, there is a live
end component $T$ consisting of unsolved states with at least
one of the following properties.

1. The vector $P$ varies on $T$.
2. There is a nonempty $B\subseteq T$ with the following
   structure. At each $s\in B$ join pure profiles staying
   in $B$ by unilateral adjacency. One component of these
   profiles is a product of menus with at most one player
   having more than one action. Every profile of this
   component gives a single certain successor. The selected
   components, one at each state of $B$, have strongly
   connected union of their transitions.

In particular one may exclude the second possibility by
requiring that every nonempty set of live states has a state
at which **every** component of its staying profiles either
is nonrectangular, allows at least two players to vary on
the rectangle, or has a profile with a random successor.
A state with no staying profile passes this test. No travel
assumption or restriction on the depths of nested end
components is imposed. The theorem concerns the given game
and does not require minimality among counterexamples.

## Highest minima, with solved states available as continuations

Assume some states have no solution and let $U$ be exactly
those states. They are live. At every other state fix a
solution $u_t$. We have $u_t\ge P(t)$ by the initial level
test in [LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
Throughout the proof we keep the **original** levels. We
never recompute them after substituting solutions.

Use the finite experiments and smooth costs of
[R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
with signed payments as in
[C](CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md).
In detail an experiment from $s\in U$ has a deterministic
length bound, ends in failure paying $P(t)$ at the current
state, or stops on reaching $t\notin U$ for payment $u_t$.
On that arrival one may also choose failure. The public
decision can depend on the entire observed history. This
allows punishment at an original level after an unsupported
action, even if the successor already has a solution.

Write $A_s(v)$ for the infimum of failure probability plus
the sum of prescribed shortfalls from $v$ in these payments,
with every unilateral replacement capped by $v$ coordinatewise.
These costs are bounded below by a common positive constant.
Otherwise use L's identification on the rare failures and
uniform punishments at the original state levels. After
a successful arrival reset to the fixed solution at vanishing
accuracy. For $k$ stages remaining, accuracy $\epsilon$
and common threshold $N$ the additive upper error over the
assigned total is at most $2\epsilon k+2MN$, with the same
bound on absolute prescribed error on success. The probability
of a wrong assignment under any replacement is at most
$2(|I|-1)$ times the square root of prescribed failure
probability. The bounded prefix is negligible for sufficiently
long horizons for each experiment. Taking a fixed initial
state and a converging subsequence of the caps would solve it.

For $s\in U$ take $K_s=\prod_i[P_i(s)-\xi,M+1]$ and
$H_s(x)=\mathbb E_h A_s(x+h)+b\cdot x$, with smooth translation
density compactly supported in $(2\xi,3\xi)^I$. The height
at a solved state is $\mathbb E_h\sum_i h_i+b\cdot u_t$.
Choose small $\xi>0$ and then a small positive generic tilt
$b$ as in C and
[F](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md).
All solved heights are below every unsolved minimum. Each
$H_s$ is smooth near its box and has a unique minimizer.
Distinct relative local minima of one function have different
heights. Equal global minimum heights across states give
identical minimizing vectors. At critical points, meaning
no strict negative derivative in a feasible direction, the
partials at lower endpoints are strictly positive and at
upper endpoints strictly negative. These are the same
genericity arguments as in W. There is no upper endpoint
at a minimum, since above $M$ the translated cap is redundant.

Let $m$ be the highest minimum in $U$ and $D$ its attaining
states. Write $y$ for their common minimizer. For $t\in U\setminus D$
fix $u_t$ strictly above every lower face of $K_t$ at height
strictly below $m$, possible by a small perturbation of
its minimizer. Put $u_t=y$ on $D$. Write $H_t(u_t)$ also
for the assigned heights at solved states. We have
$$
 u_t\ge P(t)-\xi\mathbf1\ \text{everywhere},\qquad
 u_t>P(t)-\xi\mathbf1,\quad H_t(u_t)<m\quad(t\notin D).       \tag{1}
$$

At $s\in D$ every Nash product of the stage game paying
$u_t$ stays in $D$. Indeed its output $w$ belongs to $K_s$
by the limiting Bellman bound and (1). Appending experiments
at $u_t+h$ on unsolved branches and taking the assigned
payments otherwise gives $H_s(w)\le\mathbb E H_t(u_t)$
by C's averaging. Minimality at $s$ proves the assertion.

## First choice of states

At states in $D$ use all products staying in $D$ with
$Q_i(s,q)<y_i+3\xi/2$ for every $i$. This includes the
preceding Nash products by (1). Take a sink strongly
connected component $T$ of the union of these transitions.
It is an end component, since every supported profile stays
in $T$ at states in $T$. If $P$ varies there the theorem
holds. Suppose therefore that $P(t)=p$ throughout $T$.
Write $K=\prod_i[p_i-\xi,M+1]$ for their common box.

By R, travel to any state of $T$ is possible within $T$
near $y$ at the translated caps. In detail choose products
with positive probability of decreasing graph distance,
fail at a long timeout or on the first unsupported move
and pay the realized successor level on failure. The
prescribed timeout probability tends to zero and unilateral
bounds have strict room. This gives identical potentials on
a relative neighborhood in $K$ and hence identical derivatives
at $y$. Write $a=DH_s(y)$ there, as a vector. It is nonnegative
and supported on coordinates with $y_i=p_i-\xi$.

At $s\in T$ let $q$ be any Nash product for the assignments
$u$. It stays in $T$. A minimal exit from $T$ means a
nonempty set of players changing to specified pure actions
against the remaining marginals of $q$ with positive
probability of leaving $T$ and zero probability for any
proper subset. **Every such exit has positive probability
of leaving $D$.** Otherwise independent small trembles
to the indicated actions stay in $D$, obey the strict
travel bounds by continuity and contradict the sink.

Let $G$ be the conditional mean of $u_t$ on departure from
$T$ under a minimal exit. R's monitored inequality (5) gives
$$
            a\cdot(G-y)\le
              \mathbb E[H_t(u_t)\mid t\notin T]-m<0           \tag{2}
$$
for any joint minimal exit, and also for a solo exit with
$G_i=y_i$ for its owner. The argument applies with the
original levels on an unsupported transition by (1). It
uses only prescribed return travel and absolute bounds
on payments. The strict inequality follows from the sink
observation. In particular for the conditional mean $G^P$
of $P(t)$ on this departure we have
$$
                      a\cdot(G^P-p)<0.                       \tag{3}
$$
Indeed $u_{t,i}-y_i\ge P_i(t)-p_i$ on the support of $a$.

The negative bound in (3) is uniform over the indicated
exits, even if their probabilities approach zero. Here is
the needed ratio estimate. For every product $v$ at a
state of $T$ with $Q(s,v)\le y+(5\xi/4)\mathbf1$,
$$
                 \Pr_v(t\notin T)\le L_0\Pr_v(t\notin D)      \tag{4}
$$
for some finite constant. Otherwise take a fixed state,
converging products and a fixed pure profile contributing
a positive fraction of the left side. Every hybrid of this
profile with the limiting supports stays in $D$. Indeed by
independence each hybrid has probability at least a fixed
positive multiple of that of the chosen profile, as in
C's estimate (10). Mixing the profile into the limiting
product by small independent changes would then stay in
$D$, still satisfy the strict travel bounds and lead out
of $T$. This proves (4). Apply it after each of the specified
changers independently trembles with the same sufficiently
small positive probability. The Nash product has $Q\le y+\xi$
coordinatewise. By minimality both departure probabilities
scale by the very same power of the tremble probability.
Thus (1)–(2) give uniform strictness. Choose $\nu>0$ so small
that, writing $b'_i=a_i+\nu$, for some $\gamma_0>0$ we have
$$
       b'\cdot\mathbb E[R(t)\mid t\notin T]\le-\gamma_0,
 \qquad R_i(t)=\max(u_{t,i}-y_i,P_i(t)-p_i).                 \tag{5}
$$
at every joint minimal exit of these products. Indeed on
the support of $a$ the first entry of this maximum always
wins, and the remaining terms are uniformly bounded. An
empty collection poses no restriction.

## Choosing the discounts before choosing the smaller region

Partition $T$ into maximal sets $A$ satisfying the following
property. For every $\eta>0$ the transitions of products
staying in **$A$** with $Q\le p+\eta\mathbf1$ connect $A$
strongly. Singletons qualify by paths of length zero, and
intersecting qualifying sets have qualifying union. Requiring
stay in $A$ is important when some transitions are random.

For each $A$ there exist $\ell_i^A>0$, $z_A$ on $A$ and
$\gamma_A>0$ such that at every product at $s\in A$ staying
in $A$ with $Q\le p$,
$$
     \ell^A\cdot(\mathbb E g(s,\cdot)-p)
                 +\mathbb E z_A(t)-z_A(s)\le-\gamma_A .       \tag{6}
$$
Indeed separate the compact convex hull of reward excesses
and flow imbalances from the nonnegative orthant times zero
as in W. Otherwise a finite balanced mixture would decompose
into stationary class means. L implements their mixture
by repeated blocks with travel in $A$, empirical checks,
identification and punishment. This would solve states
in $A$. Perturb the separating weights to be strictly
positive using boundedness. If the product set is empty
the inequality is vacuous.

Use a common parameter $\delta\downarrow0$ with separate
discounts $d_i=\delta\ell_i^A/b'_i$ at the states of each
$A$. Each time we work at $s\in A$ use **those** discounts
also for evaluating successors anywhere in the original
game. Define the following scores, extended by expectation.
$$
 \begin{split}
 J_i(q)&=\mathbb E_q[P_i(t)-p_i],\\
 T_i^\delta(q)&=\mathbb E_q[P_i^{d_i}(t)-P_i^{d_i}(s)
             +\tfrac{d_i}{1-d_i}(g_i(s,\cdot)-P_i^{d_i}(s))],\\
 L_i(q)&=\mathbb E_q[u_{t,i}-y_i].
 \end{split}                                                  \tag{7}
$$
Against every product of opponents some pure reply gives
$T_i^\delta\ge0$ by the discounted minmax equation.
The discounted scores $T_i^\delta$ tend uniformly to $J_i$,
and $\max J_i\ge0$
against every product of opponents. The last score $L_i$
is the original one-stage game at the indicated assignments,
after subtracting $y_i$.

## Selecting a product at every state of $T$

We give the selection details because an error in scores
vanishing with the discount could exceed the entire
probability of a joint exit.

For player $i$ and opponents $v$ take a comparison reply
$w$ satisfying
$$
 T_i^\delta(w,v)\ge0,\qquad
 J_i(w,\alpha_j,v_{-j})\ge
       -\omega(\max_{\alpha_i}J_i(\alpha_i,v)+\delta)         \tag{8}
$$
for each opponent $j$ and each pure replacement $\alpha_j$
of that opponent, with $v_{-j}$ omitting $j$. One continuous
nonnegative $\omega$ with $\omega(0)=0$ suffices.

Here is the separation argument of W in the present notation.
If no vanishing tolerance suffices when $\max J_i+\delta\to0$,
there are a fixed $\epsilon>0$ and a sequence on which strict
separation gives
$\theta T_i^\delta(w,v)+\bar J(w)<-\epsilon$ for every $w$,
where $\theta\ge0$ and $\bar J$ is a convex combination of
the single-opponent-change scores from (8). Their coefficients
can be normalized since the first inequality alone is feasible.
Increase $\theta$ to tend to infinity while retaining the
bound $-\epsilon/2$, possible since $\max T_i^\delta\to0$.
Put $\tau=1/\theta$. Independently for each opponent make
the indicated changes with probabilities $\tau$ times their
weights, as disjoint alternatives for that opponent. At a
reply with nonnegative discounted score against this new
product the expansion gives
$$
        0\le (1-\tau)T_i^\delta(w,v)+\tau\bar J(w)+o(\tau).
$$
Use uniform convergence on single changes and boundedness
on the $O(\tau^2)$ mass of multiple changes. This contradicts
separation. A continuous majorant of the least required
tolerance now follows by interpolation on dyadic intervals
as in W. At fixed $\delta$ the sets in (8) are compact
convex and have closed graph.

Fix an integer $n\ge1$. Against the current opponents, for
each pure reply $\alpha$ use the score
$$
  L_i^\delta(\alpha)=L_i(\alpha)+T_i^\delta(\alpha)-J_i(\alpha)
       +\min\{1/n,(J_i(\alpha)-L_i(\alpha))_+\}.              \tag{9}
$$
Here and below the opponents are suppressed in pure scores.
Extend by linearity **after** clipping. Take products $q^\delta$
and centers $w^\delta$ at every state, with each center satisfying
(8) against the respective opponents and with $q_i^\delta$
maximizing
$$
             v_i\cdot L_i^\delta-
                     \frac1{2n}\|v_i-w_i^\delta\|_2^2.       \tag{10}
$$
These exist by Kakutani on the product of profile and center
spaces. Update centers using the closed convex correspondences
and update profiles by the continuous unique maximizers using
the old centers. Opponents in both updates come from the old
profile.

At fixed $n$ pass to common subsequential limits
$q_s,w_s$ as $\delta\to0$. We claim that for sufficiently
large $n$ every such limit at every $s\in T$ stays in $T$.
Otherwise let $n\to\infty$ on a violating sequence at one
state. The limit of these fixed-order products is an ordinary
Nash product at $u$ by (9)–(10), hence stays in $T$.
Every conditional departure mean along a converging
subsequence of the positive hazards is in the convex hull
of the means of minimal exits from this ordinary product,
using only tied singletons. To see this separate actions
in the limiting supports from each individual outside action.
Hazard for each pattern of outside changes converges to
that against the remaining limiting marginals. A zero
limiting hazard is eventually exactly zero since the inside
supports are unchanged. Each nonminimal positive pattern
has probability negligible relative to a minimal positive
subpattern by independence and the extra vanishing factors.
A contributing singleton is tied since it remains supported
along a subsequence and the score corrections vanish.

But for $i$ with $a_i>0$ we have $L_i\ge J_i$ on every
action by (1). At each fixed order after the discount
limit the score (9) is therefore just $L_i$. By (8) the
limiting center has $J_i\ge0$. Maximization in (10)
gives $L_i(q_s)\ge0$ at this order. Dividing by the
positive hazard gives a limiting conditional departure
mean with $G_i\ge y_i$ for these players. This contradicts
(2) on the convex hull just obtained. The claim follows.

Fix such an $n$ and the common subsequence giving the limits.
At each state, the actions staying in $T$ against the
limiting opponents have $J_i=L_i=0$. On their simplex
$q_{s,i}$ is therefore the projection of the limiting center.
Its supported marginal score in (10) is nonpositive since
projection distributes any missing mass equally among the
inside actions. A positive-hazard action is unsupported and
has marginal at least $L_i$. Thus each $q_s$ is itself
an ordinary Nash product at $u$.

## Second choice of states and the thresholds

At each $s\in T$ use the supports of $q_s$. Allow any
enlargement of the individual supports to a product face
all of whose profiles stay in $T$. Draw all transitions
of all profiles in all these faces. Let $B$ be a sink
strongly connected component of this graph. At its states
all the indicated faces stay in $B$. In particular $q_s$
stays in $B$.

Every minimal exit from $B$ at these products has positive
probability of leaving $D$. If the full change still stayed
in $T$, all combinations with the original supports would
stay in $T$, by minimality. This gives an allowed enlargement
and contradicts the sink. Thus the change leaves $T$ with
positive probability and is minimal for that departure too.
The first sink observation applies.

For $s\in B$ and a unilateral pure change with positive
probability of leaving $B$ take the conditional expectation of
$u_t$ on leaving. Write $S_i$ for the largest such conditional
payment to mover $i$ across $B$, using $-M-2$ if none exists.
Then $S_i\le y_i$ by the Nash inequalities. Give internal
successors in $B$ common price $x$, leaving $u$ unchanged
outside $B$. Put
$$
                 R_*=\{x\in K:x_i\ge S_i\ \forall i\}.
$$
Every $q_s$ in $B$ is Nash at these assignments for every
$x\in R_*$. In particular $Q_i(s,q_s)\le x_i+\xi$.
The faces giving the edges of $B$ can be used by arbitrarily
small perturbations of these products, so the $Q$ bounds
retain strict slack below $x_i+3\xi/2$. This permits travel
in $B$ throughout a relative neighborhood of $R_*$ in $K$.
Write $H$ for the common height there, using any one state
of $B$ on the rest of $K$.

**Protection.** If $S_i\le p_i-\xi$, then at every $s\in B$
each action of $i$ leaving $B$ with positive probability
has strictly negative $J_i$. Indeed, on departure the
average of $u_{t,i}$ is at most $p_i-\xi$ and some mass
leaves $D$, where (1) is strict. On survival $P_i(t)=p_i$.
All other actions have $J_i=0$. Since (8) gives nonnegative
$J_i$ to the limiting center, that center stays in $B$.
Projection thus leaves it unchanged and $q_{s,i}=w_{s,i}$.
Also $\max J_i=0$ at the limiting opponents. The remaining
inequalities of (8) imply that every solo exit by **another**
player from $B$ has conditional mean of $P_i(t)$ at least
$p_i$, hence of $u_{t,i}$ at least $p_i-\xi$.

## There must be a threshold in the box

We prove
$$
                   S_i\ge p_i-\xi\quad\text{for some }i.      \tag{11}
$$
Otherwise all the inequalities are strictly reversed.
Then every $q_s$ in $B$ has $Q\le p$. Slightly perturbing
within the allowed enlargements shows that $B$ satisfies
the travel property used in the partition, so $B$ lies
in one part $A$. Use the common discounts chosen there.

At each discount index choose $s\in B$ maximizing on $B$
$$
                 B^\delta(t)=
                \sum_i b'_i P_i^{d_i}(t)-\delta z_A(t).
$$
Take a fixed maximizing $s$ along a subsequence. Use the
prelimit products $q^\delta$ and centers $w^\delta$ at
this state from (8)–(10). Let $C_i$ consist of the actions
of $i$ staying in $B$ against $q_{s,-i}$. These are also
exactly the actions staying in $T$, by the second sink.
Every other action has strictly negative $J_i$ by protection,
and strictly negative $L_i$ since $S_i<p_i-\xi\le y_i$.
Thus its limiting score in (9) is strictly negative. Since
$q_{s,i}=w_{s,i}$, its limiting marginal in (10) is strictly
inferior. For sufficiently small $\delta$ each $q_i^\delta$
is supported on $C_i$.

Project $w_i^\delta$ onto the simplex on $C_i$. This only
increases $T_i^\delta$ for sufficiently small $\delta$,
since the scores on $C_i$ tend to zero and all the others
have strictly negative limits. The projection redistributes
the removed mass equally on $C_i$. On this simplex the
penalty in (10) is minimized by the projection. Also the
clipping at $1/n$ in (9) is inactive on every action in
$C_i$ since both $J_i$ and $L_i$ there tend to zero at
fixed $n$. On such pure actions the score is exactly
$$
       T_i^\delta-J_i+\max(J_i,L_i)
                  \ \ge T_i^\delta .
$$
Consequently $q_i^\delta$ has nonnegative score by (8) and
(10). Bounding the maximum of expectations above by the
expectation of the maximum gives
$$
            0\le \sum_i b'_i(T_i^\delta-J_i)(q^\delta)
                           + b'\cdot\mathbb E_{q^\delta}R(t).
                                                               \tag{12}
$$
There is no error proportional to the departure probability
of the projected reply. Such an error could dominate the
entire departure probability of the prescribed product.

Write $h_\delta=\Pr_{q^\delta}(t\notin B)$. The second
term of (12) is at most $-\kappa h_\delta$ for some
$\kappa>0$ and small $\delta$. Indeed $R(t)=0$ on $T$, and the support
decomposition used after (10) now applies to exits from
$B$ against $q_s$. Only joint minimal exits contribute
in the limit, since $q_i^\delta$ is supported on $C_i$.
They are minimal exits from $T$ too. At each such change
the fraction of the $B$ departure mass leaving $T$ is
strictly positive by the second sink observation. For
this **fixed** product there are only finitely many such
changes. Thus (5) gives a strict negative bound even after
conditioning on departure from $B$. If there is no such
change, $h_\delta$ is eventually zero.

The first term of (12) is at most
$$
                -\delta\gamma_A/2+o(1)h_\delta               \tag{13}
$$
for small $\delta$. Indeed in $T_i^\delta-J_i$ the
continuation differences are those of $P_i^{d_i}-P_i$
between $s$ and the successor. Off $B$ these cost
$o(1)h_\delta$ in expectation. Inside $B$ the weighted
differences sum pointwise to
$$
       B^\delta(t)-B^\delta(s)+\delta(z_A(t)-z_A(s))
                              \le\delta(z_A(t)-z_A(s)).
$$
The weighted current terms give
$\delta\ell^A\cdot(\mathbb E_{q^\delta} g-p)+o(\delta)$.
Now use (6) at $q_s$ to obtain (13). The two estimates
contradict (12) even if $h_\delta=0$, proving (11).

## Contact forces a deterministic region

At a contact $x\in R_*$, meaning that some $x_i=S_i$,
use the solo exit attaining that threshold at one of the
chosen products. Its conditional vector $G$ on departure
from $B$ uses the assignments $u_t$ outside $B$. R's
inequality, now with travel on $B$, gives
$$
         DH(x)[G-x]\le
          \mathbb E[H_t(u_t)\mid t\notin B]-H(x)<0.           \tag{14}
$$
Indeed $H(x)\ge m$, every outside height is at most $m$
and some mass leaves $D$ by the second sink observation.
The owner's coordinate stays fixed. The direction is
feasible in $K$, since every other lower-face player
has $S_j\le p_j-\xi$ and is protected. Upper endpoints
allow every assigned payment. In particular $y$ is not
a contact.

We use the elementary fact of F on paths to contact.
The set $R_*$ is a closed subbox of $K$ with nonempty
contact by (11), containing the global minimum $y$.
If all critical points in $R_*$ for the original box
were strict relative local minima, their heights would
be distinct by genericity. By (14), F's fact would then
exclude every critical point in $R_*$, including $y$.
The argument uses only descent and criticality for the
original box, so we may use any one $H_s$, $s\in B$,
on all of $K$. For clarity the fact considers the infimum
of maximum heights on paths from $y$ to contact inside
the subbox. Descent fixing an active coordinate supplies
near-optimal paths with endpoint heights uniformly below
that infimum. A possible strict local minimum at that level
is avoided by such paths. Short feasible descents in the
original box then deform the paths below the infimum,
stopping at first contact. Hence there is a critical
$x\in R_*$ which is **not** a strict relative local minimum.
It has $H(x)>m$, by uniqueness at $y$.

At this $x$ take the stage games at states of $B$ paying
$x$ inside and $u_t$ outside. The chosen products are
staying Nash products. We show that every component of
profiles staying in $B$ containing a staying Nash product
has the deterministic form in the theorem. Travel throughout
a neighborhood of $x$ is already supplied by the chosen
products, independently of which product we test.

First, if at some staying Nash product a lower-face player
has two actions staying against the opponents, F's slice
convexity gives a relative local minimum, a contradiction.
Indeed perturb this player's marginal slightly within the
staying actions to give a nonconstant centered action
indicator. On the slice with that player's coordinate fixed
the indicator can vary continuation caps in either direction
without changing the conditional mean for any unilateral
supported action. For the player making the draw the own
cap is fixed. For the others use independence. On branch
successors travel back under the respective caps. Unsupported
actions use $P(t)$, with slack as the original Nash product
has $Q\le x+\xi\mathbf1$ by (1). This gives local convexity
on the slice as in F. The corresponding partial derivative
is strictly positive at the lower endpoint, so a minimum
on the slice is a local minimum in $K$, necessarily strict.

Thus at **every** staying Nash product each lower-face
player has a unique staying action. Every minimal exit
from such a product which is joint or tied solo satisfies
the strict derivative inequality (14), since now **all**
outside heights are below $H(x)$. The statement precedes
feasibility of the direction. In particular no tied solo
exit can go only to $D\setminus B$, since then $G=y$
would give a feasible direction.

Fix a lower-face player $i$. Every action already leaving $B$
with positive probability at this Nash product has $J_i<0$.
Its conditional mean of $u_{t,i}$ on departure is at most
$x_i=p_i-\xi$. If equality holds, the tied exit just considered
must put positive mass outside $D$, where (1) is strict.
In either case its conditional mean of $P_i(t)$ is strictly
below $p_i$. This justifies strictness even for products
other than the ones used in the second sink construction.

A minimal exit by other players cannot have $G_i<x_i$.
Otherwise have each of them independently make the specified
change with sufficiently small positive probability. By
minimality the unique staying action of $i$ now also has
$J_i<0$, since (1) gives conditional mean of $P_i(t)$
below $p_i$ on this exit. Strictness persists for every
other reply by continuity. This contradicts $\max J_i\ge0$.
A lower-face player cannot be among the movers in a minimal
joint exit, since the new action would stay alone and
would be outside the support. A tied sole mover has zero
displacement. Thus all the directions considered in (14)
are feasible, contradicting criticality if any such exit
exists.

The Nash subset of the staying products in each component
is closed and relatively open. Indeed strict solo losses
persist. A formerly staying reply acquiring a positive
hazard at a nearby staying product would give a minimal
joint exit using new opposing support actions, since
nearby supports contain the old ones. The component is
connected through support faces and unilateral edges.
Consequently the components containing the chosen products
consist entirely of Nash products. At each vertex all
combinations of individually staying changes must stay,
by absence of minimal joint exits. Adjacent vertices
therefore have identical menus of staying changes, by
combining with the edge in either direction. These menus
give exactly the component, a rectangle.

If any such rectangle allows two players to vary, the
product of two nonconstant centered action indicators
gives local convexity in **all** directions by the same
conditional mean argument. If a pure profile of a rectangle
has two possible successors, use a centered indicator of
a successor event at this pure Nash product instead. Either
case gives a relative local minimum, impossible. Thus every
selected rectangle has at most one player with a choice,
and every profile in it gives a single certain successor.
All the enlargements used for the graph on $B$ lie in the
respective selected components, since they stay in $B$
and contain the original supports. Their transitions
already connect $B$ strongly. This proves the theorem.

## Checks and limitations

* Take four live states in pairs. At every state both
  players have actions Stay, Move, Quit and the first
  player also has Cash. Two Stays send play uniformly to
  the current pair and two Moves uniformly to the other
  pair. Every other profile terminates at $(-1,-1)$
  except Cash against Move, which terminates at $(1,-1)$.
  Give both players current live reward zero. The levels
  are $(-1,-1)$ since either opponent can quit. The full
  end component properly contains both pairs. All staying
  profiles have random successors. The only staying product
  that crosses pairs is pure Move against Move, where
  $Q_1=1$. Thus W's travel hypothesis fails, even with
  arbitrarily small positive slack. The present theorem
  applies. Perpetual Stay is also a direct solution.
* A variant where **only** the second player's Move
  switches pairs when both use Stay or Move, with Cash
  and Quit as above, gives the same levels
  and the same direct solution. Even though pure Move is expensive,
  mixing a sufficiently small positive probability of it
  into Stay gives a route at arbitrarily small slack. This
  checks why travel cannot be tested just on pure profiles.
* If a singleton permits a deterministic self-loop with
  no other adjacent staying profile, it can already meet
  the second obstruction. The theorem gives no negative
  conclusion about existence in that case. It does not
  assume that levels stay unchanged on solving states,
  or that every end component is closed under all actions.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The result uses actual menus and does not add actions to
implement public randomization.

**Next question.** Can the component degree argument exclude
a remaining deterministic region even when an outside
continuation has exactly the same height at $y$?
