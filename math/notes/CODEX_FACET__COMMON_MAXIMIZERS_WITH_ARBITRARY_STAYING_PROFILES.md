# Common maximizers with arbitrary staying profiles

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We remove the condition on discounted differences and the shape
of the staying sets in the [common maximizer theorem](CODEX_FACET__TRAVEL_TO_COMMON_MAXIMIZERS.md)
(**H0**) when using the whole set of common maximizers.

In particular **common punishment levels and travel suffice**,
with any nesting, any finite menus and arbitrary signed payoffs.
The price of travel in this assertion is important. In a smallest
counterexample we know how to travel at a potentially higher price.

The new argument uses the actual discounted differences inside
a perturbation of the one-stage best replies. There is no need
to realize those differences as the live rewards of an absorbing
game with a specified limiting minmax. The key estimate compares
a rare termination to its own probability, even when a unilateral
change has much higher termination probability than the prescribed
play.

## Statement

Take finitely many players, states and nonempty action menus,
with at least one player. Conditional on the public history of
realized states and actions the players choose simultaneously
and independently. There is no extra signal. A pure profile $a$
at $s$ pays $g(s,a)$ and gives a law for the next state $t$.
Designate terminals $z\in Z$ with fixed perpetual payment $r(z)$
and self-loop. Let $S$ be the remaining live states, assumed
nonempty. Bound absolute stage rewards by $M\ge1$.

Use the following levels from [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P(z)=P^d(z)=r(z)$ at terminals.
$$
 \begin{aligned}
 P_i^d(s)&=\min_{u_{-i}}\max_{\alpha_i}
      \mathbb E_{\alpha_i,u_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s),\qquad
 p_i=\max_{s\in S}P_i(s),\qquad D=\{s\in S:P(s)=p\}.
 \end{aligned}
$$
Opponents use products. A product $q$ at a live state stays
if it gives probability one to a live successor. Write
$Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)$.

**Theorem.** Suppose $D$ is nonempty and for each $\eta>0$
the graph of all transitions of staying products with
$Q(s,q)\le p+\eta\mathbf1$ has paths from each live state
to **each** state in $D$. Paths of length zero are allowed.
Then there is a common vector $v$ such that for every
$\epsilon>0$ some behavioral profile $\sigma$ and threshold
$N$ satisfy
$$
 \|g_n(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
simultaneously at all live starts $s$, horizons $n\ge N$,
players and unilateral behavioral replacements $\tau_i$.
Here $g_n$ is the expected average of the first $n$ rewards.
Terminals have their own targets.

We use the following proofs and specify the parts needed below.

* [R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
  gives the travel and monitored exit inequalities. We use
  signed payments and L's levels as in
  [C](CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md).
* [A](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
  gives the sublevel degree argument in its section “Transport
  and persistence”.
* [J](CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md)
  and [F](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
  give the treatment of nonrectangular components, in particular
  F's elementary fact about paths to contact.

## Consequences of failure

Assume failure. Call a product at $s\in D$ eligible if it keeps
the successor in $D$ surely and $Q(s,q)\le p$. By H0, (4)–(5),
there are $\ell_i>0$, a function $z$ on $S$ and $\gamma>0$ with
$$
   \ell\cdot(\mathbb E_q g(s,a)-p)+\mathbb E_q z(t)-z(s)
                                      \le-\gamma              \tag{1}
$$
at all eligible products. Indeed one separates reward excesses
and flow imbalances from the positive orthant times zero.
A balanced combination with nonnegative excess would give
a mixture of live class means implementable by L, using
travel to the selected classes. This part needs no condition
on the staying components.

Put $K=\prod_i[p_i-\xi,M+1]$ for small $\xi>0$.
Use R's potentials on this box. Explicitly, from $s$ use
bounded public experiments stopping on terminal arrival or
in failure, with stopped payment $R'$ equal to $r$ or $P$
respectively. Let $A_s(v)$ be the infimum of
$$
             \Pr(\text{failure})+\sum_i(v_i-\mathbb E R'_i)
$$
with every unilateral replacement earning at most $v_i$.
For $s\in D$ these costs have a common strictly positive
lower bound. Otherwise use a fixed such $s$ along a subsequence.
The feasible caps dominate $p$ by the submartingale argument
of C. Prepend travel to $s$ with vanishing tolerance and
vanishing prescribed timeout probability, failing also on
the first unsupported action at its successor (paying $r$
at a terminal). The expected cap on such a move is at most
$p_i$ plus the tolerance. Thus we get bounded experiments
from all live states with a common cap up to vanishing errors,
vanishing shortfalls and vanishing failure probability.
Use L's identification and uniform punishments on failure,
absorb the bounded prefixes in each horizon threshold and
pass to a converging subsequence of the caps. This contradicts
failure, as in R.

For $s\in D$ use $H_s(x)=\mathbb E_h A_s(x+h)+b\cdot x$
with a common smooth translation density compactly supported
in $(2\xi,3\xi)^I$ and a small positive tilt $b$. These
functions are smooth near $K$ and agree on $K$ by travel
to each other. Denote the common function by $H$.
Choose $\xi$ sufficiently small and then $b$ sufficiently
small as in C, so each real terminal height
$\mathbb E_h\sum_i h_i+b\cdot r(z)$ is below the minimum of
$H$ by at least $\gamma_0>0$. With no terminals choose any
$\gamma_0>0$. Impose F's generic tilt conditions. Distinct
relative local minima have distinct heights and at any critical
point the endpoint partial derivatives have strict signs.
Here critical means no negative derivative in a feasible
direction. Every relative local minimum is strict. At the
global minimum $y$ no coordinate exceeds $M$, since above
$M$ its translated cap is redundant.

At any one $s\in D$ consider the one-stage game paying $x\in K$
on live transitions and the actual terminal payment otherwise.
At a product $q$ let $h(q)$ denote terminal probability,
using the argument to distinguish this scalar from the
translation above. Write
$$
 D^i_u(q)=\mathbb E_q[\mathbf1_{\{t\in Z\}}(r_i(t)-u)],
 \qquad W_i(q,x)=x_i+D^i_{x_i}(q).
$$
Two consequences are
$$
 \begin{array}{ll}
 W(q,x)\in K,\quad H(W(q,x))\le H(x)-\gamma_0 h(q)
                                    &\text{at a Nash product},\\[2mm]
 DH(x)[G-x]\le-\gamma_0             &\text{at a minimal exit}.
 \end{array}                                                   \tag{2}
$$
For the second line start from a staying Nash product. Change
a nonempty set of players to specified pure actions with
positive chance to terminate and zero chance under each
proper subset of changes. Let $G$ be the conditional terminal
mean. For a singleton change by $i$ require $G_i=x_i$.

For the first line use the limiting Bellman equation at
$s\in D$ and $P_i(t)\le p_i$ on live successors. On continuation
travel back to $s$ and append experiments at the translated
cap there. This proves the inequality by C's averaging
calculation. For the second line R's monitored trials use
only travel back to $s$ after each surviving trial. Against
the staying Nash product every unilateral action has expected
successor level at most $x_i+\xi$, and during the trips the
bound is $p_i+\eta$ for arbitrarily small $\eta$. Hence both
have the strict slack required in R. This proves (2) without
any assertion of a uniform return time under arbitrary play.

## Selecting a state and the discounts

Write $a_i=\partial_i H(y)\ge0$. These numbers vanish off
the lower faces at $y$. Choose strictly positive $b'_i=a_i+\nu$
with a common $\nu>0$ so small that for every **joint**
minimal exit at any staying Nash product at $y$ and any $x\in K$,
$$
       \sum_i b'_i(G_i-\min(x_i,c_i))\le-\gamma_0/2,\qquad
       c_i=p_i-\rho,\qquad 0<\rho<\xi/2.                      \tag{3}
$$
Indeed $\min(x_i,c_i)\ge y_i$ wherever $a_i>0$, and the cost
of the extra weights is uniformly bounded times $\nu$.
Fix $\rho$ in this range.

Take $d_i=\delta\ell_i/b'_i$ as $\delta\downarrow0$.
As in H0 put
$$
 E=\max_i\big(d_i+\max_{t\in S}|P_i^{d_i}(t)-P_i(t)|\big),
 \qquad U_i(t)=\max(P_i^{d_i}(t),p_i-\sqrt E)\quad(t\in S).
$$
Thus $U_i(t)=P_i^{d_i}(t)$ at states maximizing $P_i$ for
small $\delta$, and $U_i(t)=p_i-\sqrt E$ elsewhere on $S$.
Maximize on $S$ the function
$$
           B(s)=\sum_i b'_i U_i(s)-\delta z(s).
$$
The maximizer belongs to $D$ for small $\delta$, since outside
it some coordinate loses $\sqrt E$ up to $O(E)$, and all
possible gains are $O(E)$. In fact on $D$ the gap from any
outside state divided by $\delta$ tends uniformly to infinity.
Take a sequence with a fixed maximizing state $s$.

All remaining stage games are at this one state. Put
$v_i=P_i^{d_i}(s)$, $k_i=d_i/(1-d_i)$ and define affine
expectations of the following pure rewards, with the difference
used only on live branches.
$$
 \begin{split}
 F_i(a)&= k_i(g_i(s,a)-v_i)+
           \mathbb E_a[\mathbf1_{\{t\in S\}}(U_i(t)-U_i(s))],\\
 T_i(a)&=D^i_{c_i}(a)+F_i(a).
 \end{split}                                                  \tag{4}
$$
The $F_i$ tend uniformly to zero, possibly much more slowly than
$\delta$. Against **every** product of opponents some pure reply
has $D^i_{v_i}+F_i\ge0$, by the discounted equation and raising
low successor values. In particular $\max T_i\ge0$ there
for sufficiently small $\delta$.

We will use the following consequence of (1). Suppose along
our sequence $q^\delta\to q$ where $q$ stays and $Q(s,q)\le p$.
For sufficiently small $\delta$ along this sequence,
$$
       \sum_i b'_i F_i(q^\delta)
                      \le -\delta\gamma/2. \tag{5}
$$
Indeed, up to $o(\delta)$ the left side is
$$
 \delta\left[\ell\cdot(\mathbb E g-p)+
     \mathbb E[\mathbf1_{\{t\in S\}}(z(t)-z(s))]\right]
 -\mathbb E[\mathbf1_{\{t\in S\}}(B(s)-B(t))].
$$
The subtracted term is nonnegative. If $q$ stays in $D$ use
(1), and otherwise this term divided by $\delta$ tends to
positive infinity.

## Comparing replies and protecting against other players' exits

At each discount index, for each player $i$ and product $u$
of the opponents, let
$$
       B_i(u)=\max_{\alpha_i} D^i_{c_i}(\alpha_i,u)\ge0.
$$
For the sign use the limiting Bellman equation at $s$ and
replace live successor levels by $p_i$. For an opposing
player $j$ and pure action $a_j$ write
$$
       E_{j,a_j}(w,u)=D^i_{p_i}(w,a_j,u_{-j}),
$$
where $w$ is a mixed reply of $i$ and $u_{-j}$ omits $j$.

**Comparison.** There is a continuous nonnegative function
$\omega$ with $\omega(0)=0$ such that for every sufficiently
small index value $\delta$ and every $u$ the following compact
convex set of replies is nonempty.
$$
 \mathcal F_i^\delta(u)=
 \{w:T_i(w,u)\ge0,\quad E_{j,a_j}(w,u)
             \ge-\omega(B_i(u)+\delta)\text{ for all }j,a_j\}. \tag{6}
$$
It has closed graph for fixed $\delta$.

Here is a proof. The first inequality is feasible. If a tolerance
tending to zero did not suffice as $B_i(u)+\delta\to0$, there
would be a sequence and a fixed $\epsilon>0$ with no reply
satisfying $T_i\ge0$ and all $E_{j,a_j}\ge-\epsilon$.
Strict separation gives a coefficient $\theta\ge0$ and
probability weights on the $E$'s, with weighted average
$\bar E$, such that
$$
                  \theta T_i(w,u)+\bar E(w,u)<-\epsilon
                               \quad\text{for every }w .
$$
The weights can be normalized since $T_i\ge0$ is feasible.
Also $\max T_i\to0$ along this sequence because $F_i\to0$.
We may increase $\theta$ to tend to infinity, retaining
the bound $-\epsilon/2$, by adding a diverging number times
$\max T_i$ tending to zero. Put $\tau=1/\theta$ after this change.

Independently for each opponent replace the action under $u$
by the indicated pure actions with probabilities $\tau$ times
their weights, using disjoint alternatives for that opponent.
At this new product some reply has $D^i_{v_i}+F_i\ge0$.
Expand at this reply, writing the right side below against
the original opponents. Uniformly in the reply the result is
$$
 0\le (1-\tau)T_i+\tau\bar E+o(\tau).
$$
Indeed on no replacement use $v_i>c_i$, on single replacements
use $v_i\to p_i$ and $F_i\to0$, and multiple replacements cost
$O(\tau^2)$. But $T_i+\tau\bar E<-\tau\epsilon/2$ for every
reply. Multiplying this last inequality by $1-\tau$ gives a
contradiction since $\bar E$ is bounded. Interpolating upper
bounds on the least feasible tolerance on dyadic intervals as
in J gives the continuous majorant in (6).

## A perturbation at a fixed order

At this state connect the pure staying profiles by unilateral
adjacency. Call a component a fixed face if it is a product
of menus in which at most one player has a choice. Its name
also denotes the corresponding mixed face. All other components
are called variable here. Products staying in a given component
form a compact set. These sets are disjoint, since each product
support is connected.

For a staying product $q$ put $S_i(q)$ equal to the maximum
conditional terminal payment to $i$ from a pure solo move by
$i$ against $q_{-i}$ with positive hazard, using $-M-2$ when
none exists. A staying product is Nash at price $x$ exactly
when $S(q)\le x$. Say that it protects player $i$ when
every pure solo move by **another** player with positive
hazard gives $i$ conditional payment at least $p_i$.

Fix an integer $n\ge1$. First consider the following exact
relations, used near the variable components. At input $x\in K$
and product $q$ take $u_i\in\mathcal F_i^\delta(q_{-i})$.
For each pure action $\alpha$ of $i$, evaluate the following
score against $q_{-i}$.
$$
  L_i(\alpha)=D^i_{x_i}(\alpha,q_{-i})+F_i(\alpha,q_{-i})
       +(x_i-c_i)_+\min\{h(\alpha,q_{-i}),1/n\}.             \tag{7}
$$
Require $q_i$ to maximize
$$
             w\cdot L_i-\frac1{2n}\|w-u_i\|_2^2              \tag{8}
$$
over the simplex. The score is extended linearly from pure
actions **after** taking the minimum. Both corrections in (7)
vanish uniformly as $n\to\infty$ and $\delta\to0$.
At fixed $n$, for small hazards the score is exactly
$D^i_{\min(x_i,c_i)}+F_i$. This change of price is essential
in comparing with a reply that itself might terminate much
more often than the prescribed action.

Take limits at **fixed** $n$ along the selected discounts
$\delta\to0$ with $x^\delta\to x$, $q^\delta\to q$,
$u^\delta\to u$. The limiting relations have $F_i=0$ in
(7), and $D^i_{c_i}(u_i,q_{-i})\ge0$ by (6).

Suppose first that $q$ stays. On the simplex of actions
with zero hazard against $q_{-i}$ the limiting score vanishes.
Hence $q_i$ is the projection of $u_i$ onto that simplex,
distributing the missing mass equally among its actions.
The common supported marginal of (8) is nonpositive.
Each unsupported positive-hazard action has marginal at
least its ordinary $D^i_{x_i}$, so $q$ is Nash at $x$.
If $S_i(q)<c_i$, then $B_i(q_{-i})=0$ and the limiting center
puts no mass on positive-hazard actions. Thus $q_i=u_i$,
and (6) proves that $q$ protects $i$.

**Key exclusion.** At such a staying limit,
$$
                         S_i(q)\ge p_i-\xi
                         \quad\text{for some }i.              \tag{9}
$$

Suppose all inequalities go the other way strictly. Let $A_i$
be the actions with zero hazard against $q_{-i}$. Each action
outside $A_i$ has strictly negative limiting score, since
even $\min(x_i,c_i)$ exceeds its conditional payment.
As $q_i=u_i$, every such action has strictly inferior limiting
marginal in (8). Hence for sufficiently small $\delta$ the
support of $q_i^\delta$ lies in $A_i$.

Project $u_i^\delta$ onto the simplex on $A_i$, obtaining
$\widetilde u_i^\delta$. This projection can only increase
$T_i$ against $q_{-i}^\delta$ for small $\delta$. Indeed
$T_i$ tends to zero on $A_i$ and to strictly negative values
off it. On that simplex the penalty in (8) is minimized at
$\widetilde u_i^\delta$. All hazards there tend to zero and
are eventually below $1/n$. Thus, writing $m_i^\delta=
\min(x_i^\delta,c_i)$, we have
$$
 \begin{aligned}
  D^i_{m_i^\delta}(q^\delta)+F_i(q^\delta)
    &\ge D^i_{m_i^\delta}(\widetilde u_i^\delta,q_{-i}^\delta)
                      +F_i(\widetilde u_i^\delta,q_{-i}^\delta)\\
    &\ge T_i(\widetilde u_i^\delta,q_{-i}^\delta)\ge0 .
 \end{aligned}                                                \tag{10}
$$
In particular no error proportional to the hazard of the
comparison reply has been incurred.

We have $Q(s,q)\le p$, since conditional solo payments at
$q$ are below the floors and all live levels are at most $p$.
The product $q$ is Nash at **every** price in $K$. By (5)
and (10), $\sum_i b'_iD^i_{m_i^\delta}(q^\delta)\ge
\delta\gamma/2$. In particular $h(q^\delta)>0$. But the
conditional terminal mean under $q^\delta$ approaches the
convex hull of **joint** minimal exits from $q$. Indeed split
each marginal into the part in the limiting support and the
individual actions outside it. For each pattern of outside
changes the hazard converges to that against the limiting
remaining marginals, and zero limiting hazard means exactly
zero eventually because the inside supports are unchanged.
Every positive-hazard nonminimal pattern has probability
negligible relative to a minimal positive-hazard subpattern,
by independence and the vanishing probabilities of the extra
changes. This comparison also holds as an inequality if some
factors vanish. Singletons cannot contribute since the actions
used are in $A_i$. This proves the convex hull assertion.
Divide by $h(q^\delta)$ and apply (3) to contradict positivity.
This proves (9).

## Choosing the fixed products

At a fixed face, choose its only player $j$ with a choice,
or any player if the face is a singleton. Against the fixed
actions of the others, $S_j$ is independent of the choice.
Any outside action by any player against pure opposing menus
has positive hazard by adjacency.

If $S_j\ge c_j$, choose an arbitrary product on the face.
Otherwise take $u_j^\delta$ from (6) against the fixed others.
Project it onto the inside simplex as in (10). The projection
preserves $T_j\ge0$, since $T_j$ tends to zero inside and is
strictly negative in the limit outside. Take a subsequential
limit of these projected choices. Outside mass before projection
tends to zero by $D^j_{c_j}\ge0$ at the limit. Thus (6)
gives protection of $j$ at the chosen product.

Every other player $i$ with $S_i<c_i$ is protected automatically.
Such a player has just one staying action against this product.
If another player's solo change with positive hazard paid $i$
strictly below $p_i$ conditionally, mix it in with small positive
probability. The unique staying action now gives $D^i_{p_i}<0$,
and the same strict inequality persists for all other actions.
This contradicts $\max D^i_{p_i}\ge0$.

The chosen product on each fixed face satisfies (9) too.
Otherwise $S_j<c_j$ and the projected choices before passage to
the limit have $T_j\ge0$. For every other player the unique
inside action gives $T_i\ge0$ at these products for small
$\delta$, since all outside actions have strictly negative
limiting $T_i$ and $\max T_i\ge0$. The products stay, so
all $F_i\ge0$, contradicting (5) at this sequence. We have
therefore chosen a single product per fixed face, independent
of the input and the perturbation order. As in A, near fixed
faces we use precisely this product as center in (8) and
the ordinary scores $D^i_{x_i}$ in place of (7).

## The exceptional inputs

We describe a compact subset $Z_*$ of $K$ where $H$ has strict
feasible first-order descent. It suffices to use the following
three parts.

**Fixed contacts.** For each chosen fixed product include all
$x\ge S(q)$ at which some threshold is met. At an active
threshold apply (2) to a maximizing solo move. Its direction
is feasible, since the owner's coordinate is unchanged and
every other player on a lower face has $S_i(q)<c_i$ and is
protected. Upper endpoints allow every terminal payment.

**Variable staying products.** Include the closure of the
inputs admitting a staying Nash product $q$ on a variable
component satisfying (9) and protecting each $i$ with
$S_i(q)<c_i$. This includes the fixed-order staying limits
in (8) on those components.

Here are details of F's critical-point argument in this
setting. At any price admitting a staying Nash product on
a variable component, every critical point of this kind
is a strict relative local minimum. First, a product on a
rectangular component with at least two players having a
choice gives local convexity of $H$ by the centered product
of two action indicators as in A. Perturb the marginals
slightly inside the rectangle to make the indicators nonconstant.
The resulting variable has positive variance and zero conditional
mean given any one supported action. Append nearby continuation
caps in any direction, varying by this variable, and travel
back to $s$ under those branch caps. Unsupported moves use
the successor levels and the same strict slack as in (2).
This proves the second derivative test of A. If a player
on a lower face has two actions staying against the opponents
of the product, the same construction with that player's
single centered indicator works on the slice fixing that
coordinate. At a critical point strict positivity of its
partial derivative gives a local minimum as in F.

Otherwise every lower-face player has a unique staying action.
The preceding immobility argument applies also to minimal
joint changes by others, giving each changer an independent
small probability of switching. Only the full change can
terminate against the unique staying action. No immobile
player can itself make a joint change, since its new action
would stay alone and be outside its support. Hence at a
critical point which is not a local minimum every direction
in (2) at every staying Nash product is feasible. This
excludes all tied solo and minimal joint exits. In a component
containing such a Nash product the Nash subset is closed
and relatively open. A newly positive solo hazard would
require a minimal joint change from the original product,
as nearby supports contain its supports. Positive solo
hazards have strict inequalities. Thus the connected set
of products on the component consists of Nash products.
Combining individually staying changes at vertices makes
the component rectangular by the edge argument of F.
This excludes the nonrectangular case as well.

Now pass to a converging sequence $x^k,q^k$ as in the
definition of this second part. Keep the component fixed
and take limits $x,q,S_i^*=\lim S_i(q^k)$. Keep the set
$J=\{i:S_i(q^k)\ge p_i-\xi\}$ fixed, nonempty by (9).
On the box $R_*=\{w\in K:w_i\ge S_i^*\ (i\in J)\}$ the
product $q$ is Nash. In fact take $w^k\to w$ in $K$ above
the thresholds of $q^k$, with equality in a chosen active
coordinate if at contact. There apply (2) to a maximizing
exit against $q^k$ and pass to a subsequential limit of the
conditional means. The direction still gives strict descent,
fixes that coordinate and is feasible. Every other lower-face
coordinate eventually has threshold below $c_i$, giving
protection. There is no need for the hazards to stay positive
in the limit. All critical points of the original box in
$R_*$ are strict local minima, as just proved. F's elementary
fact on paths to contact excludes a critical point in $R_*$,
in particular at $x$. This includes equality of a threshold
with the lower endpoint, when every point of that lower
face in $R_*$ is a contact.

**Positive but vanishing hazards.** For fixed $n$ take all
limits of the exact relations (7)–(8) along $\delta\to0$
near variable components, and use A's fixed-product relations
near fixed faces. Use fixed disjoint closed neighborhoods
containing the respective compact sets in their interiors.
Include all limiting inputs as $n\to\infty$ for which these
fixed-order limits have positive hazard tending to zero.
This part is closed by taking a diagonal sequence.

Indeed take such a sequence $x^n,q^n$ with limits $x,q$.
The product $q$ stays and is Nash at $x$ since all score
and marginal corrections tend uniformly to zero. Take a
subsequential limit $G$ of the conditional terminal means.
The same support decomposition as in (10) applies, now
allowing singletons. Each contributing singleton must be
tied since its action is supported along a subsequence,
hence a best reply at the limit. Thus (2) gives
$DH(x)[G-x]\le-\gamma_0$.

For a lower-face coordinate $i$ at $x$, we have
$x_i^n<c_i$ eventually. Near a variable component the
limiting score at this fixed order is just $D^i_{x_i^n}$.
Maximization in (8) gives at least the ordinary score of
the center, which is nonnegative since the limiting center
at this order has $D^i_{c_i}\ge0$. Hence $G_i\ge x_i$.

Near a fixed face the comparison is with the chosen center
on that face. The probability that any player uses an outside
action is $O(h(q^n))$, since a single outside action has
uniformly positive hazard against inside opponents. The
probability of two or more is $o(h(q^n))$ by independence.
Against the limiting opponents, with any one opposing action
changed, the center action of $i$ gives $D^i_{p_i}\ge0$.
For the player with a choice these opponents are the fixed
ones and $S_i(q)\le x_i<c_i$ gives protection at the fixed
product. For any other player the center action is its
unique staying action at $q$, so use immobility at $q$.
Conditioning on each single opposing outside action, the
other inside marginals converge to the limiting ones.
Thus the center gives $D^i_{x_i^n}\ge-o(h(q^n))$. By (8)
so does $q^n$, whence $G_i\ge x_i$ also here. This proves
feasible strict descent for the last part of $Z_*$.

## Continuous residuals and the degree count

We verify the order of approximations needed for A's transport.
On the product of simplexes use the scores (7) and centers
in (6) near variable components. At a **fixed** $n,\delta$,
approximate the centers continuously with a further index $k$
as in J. Cover the opponent space by balls of radius $1/k$,
choose a reply from (6) at each of the finitely many centers
and interpolate with a continuous partition of unity. By
compactness, closed graph and convex values, any limiting
center along converging opponents and $k\to\infty$ belongs
to (6) at the limit. Near fixed faces keep the chosen centers
and ordinary scores exactly. Use continuous cutoffs to the
ordinary scores and an arbitrary center outside slightly larger
disjoint neighborhoods. On the ambient space, with $\pi$
Euclidean projection to the product and $q=\pi(w)$, take
the residual
$$
                 w-\pi(q+L+(u-q)/n).
$$
Its zeros are products satisfying the maximizations (8) for
these scores and centers. Total degree on a large ball is one
by shrinking the projected term to zero. The corrections to
the ordinary residual tend uniformly to zero as $n\to\infty$
and $\delta\to0$, independently of $k$.

For every $\epsilon_0>0$ on the compact set of inputs at
distance at least $\epsilon_0$ from $Z_*$, the following
hold for all sufficiently large $n$, then all sufficiently
small $\delta$ on the selected sequence, then all sufficiently
large $k$.

* The staying roots are precisely the chosen fixed products
  with all thresholds strict. Each has local degree one.
* All positive hazards at roots are at least some common
  $\lambda>0$ independent of these orders.

To verify this, take limits in reverse order. Roots tending
to the staying set must eventually lie in the indicated inner
neighborhoods. The complement of their interiors is compact
and has a uniform positive lower bound on hazard. At fixed
$n,\delta$ the limit as $k\to\infty$ satisfies the exact
relations there. At fixed $n$ the further limit as
$\delta\to0$ cannot stay on a variable component by (9),
protection and the second part of $Z_*$. A staying limit
on a fixed face must equal the chosen product by the
quadratic penalty on the inside simplex, and be strict
by the first part of $Z_*$. Positive hazards cannot tend
to zero there at fixed order. Near the strict product the
projected response is in the face by the strict cutoff
for outside actions. On the face locally it equals
$(1-1/n)q+u/n$, giving the unique root and local degree
one by homotopy to the constant $u$. This formula is exact
on these neighborhoods at every $\delta,k$. Finally if
the positive lower bound for the fixed-order limits were
to vanish as $n\to\infty$, the third part of $Z_*$ would
apply. These compactness arguments give the assertions,
including the uniform bound after reducing it by a factor
of two for the inner approximations.

For clarity we spell out how A's last argument now yields
a contradiction. For components $U,V$ of
$K_l=\{x\in K:H(x)<l\}$ let $D_l(U,V)$ be the degree of
ordinary Nash roots with output in $V$ at any input in $U$.
By (2) all outputs belong to $K_l$ and the selections are
open and closed in the compact root graph over any path
in $U$. Thus degree transports along paths. At any fixed
input the same degrees are obtained for sufficiently large
orders as above, using outputs $W$ clipped to $K$, by the
straight homotopy of the corrections and compactness. At
the minimum $z_U$ on the closure of $U$, positive hazards
drop the height strictly below that minimum by (2) in the
ordinary limit. This minimum belongs to $U$ and lies outside
$Z_*$. Using the uniform hazard gap,
$$
                    D_l(U,U)=|\mathcal S(z_U)|,               \tag{11}
$$
where $\mathcal S(x)$ is the set of fixed products with
all thresholds strict at $x$.

Every member of $\mathcal S(z_U)$ stays strict throughout
$U$, by A's persistence argument. We give the details of its
application because (9) allows equality with a floor.

For a fixed product use margin $\min_i(x_i-S_i)$ at $x$.
At contact a move toward a maximizing exit for an active
coordinate has derivative at most $-\gamma_0$ by (2).
The short segments from nearby points of nonnegative
margin toward this same exit have uniform room in $K$.
For the active coordinate the target equals its threshold.
For any other coordinate with threshold at most the floor
use protection. For a threshold above its floor use that
fixed positive gap. Upper faces are automatic. There are
only finitely many fixed products and pure solo exits.
Hence A's construction gives small common $\eta,\kappa_0>0$
such that no local minimum has margin in $[0,\eta]$, and
from margin $\eta$ there is a passage to first contact,
nonincreasing through a mark with margin at least $\eta/2$
up to that mark, and at height at least $\kappa_0$ below
the initial height from the mark onward. Indeed use the
exit of an index attaining the margin, follow the strict
descent for a uniform short time or to contact and, if
necessary, lower that coordinate by at most $\eta$ to
contact. Choose $\eta$ small compared with the full drop
divided by a Lipschitz bound, and mark after a uniform
positive time short enough to move less than $\eta/2$.
Only indices able to reach contact matter by finiteness.

Use A's continuous short deformation at $Z_*$, moving less
than $\eta/4$, fixing local minima, nonincreasing along
each segment and dropping height by some $\kappa_1>0$ if
the endpoint is within a fixed distance $\epsilon_0>0$
of $Z_*$. Its construction uses only the strict feasible
directions and compactness, averaging local directions by
a partition of unity. Use the identity for empty $Z_*$.

If persistence fails, the infimum $t$ of failing levels
is good, since a compact witnessing path fits at a lower
level with the same minimizer in its component. Take a
failing level
$$
          t<l<t+\min(\kappa_0,\kappa_1,\gamma_0\lambda/2).
$$
Use a path from a minimum to first margin $\eta$ for a
lost product, then the passage. The mark and subsequent
contact lie in $K_t$, as does the minimum. Deform the path
through the mark. The product stays strict, and the endpoints
remain in their original components of $K_t$. These components
are distinct by goodness at $t$. Every point is now in $K_t$
or at distance greater than $\epsilon_0$ from $Z_*$. Subdivide
and erase loops as in A to get distinct components
$W_0,\ldots,W_f$ of $K_t$ linked by arcs of the second kind.

On such an arc the strict set is constant and contains the
lost product. Let its size be $r$. For the indicated orders
all positive-hazard roots on the arc have clipped outputs
in $K_t$ by compactness, (2) and the uniform gap. Their
degrees into any component $V$ transport, giving
$$
 D_t(W_j,V)-r\mathbf1_{W_j=V}
       =D_t(W_{j+1},V)-r\mathbf1_{W_{j+1}=V}.
$$
At the initial minimum no ordinary positive-hazard output
is in the original component of $K_l$, so
$D_t(W_0,W_i)=0$ for $i>0$. Transport to the start of
each arc with $V=W_{j+1}$, using distinctness. It follows
that $D_t(W_{j+1},W_{j+1})=r$. By (11) and goodness at $t$
the strict set at the minimum there is the entire strict
set at the arc endpoint. Thus the lost product stays strict
throughout the final component, contradicting contact.

Above the maximum of $H$ there is a single component and
its degree is one. So (11) and persistence give a fixed
product strict throughout $K$, contradicting (9). This
proves the theorem.

## Checks and scope

* The opposed two-state example in
  [P](CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
  has common levels $(1/3,1/3)$ and travel, but a missing
  corner and discounted differences of order $\sqrt d$ in
  opposite directions. It meets the present hypotheses.
  Formula (10) does not divide a discounted error by an
  auxiliary discount sent independently to zero.
* At a product with two rare attempts of probabilities
  $\beta,\beta$ and only their combination terminating,
  the hazard is $\beta^2$. Switching to an attempt surely
  gives hazard $\beta$. In (10) the price of that switch is
  already $\min(x_i^\delta,c_i)$ once $\beta<1/n$. Retaining
  the larger $x_i^\delta$ in the comparison when $x_i^\delta>c_i$
  could lose a term of order $\beta$ before the division.
* The proof requires a common maximizer and the stated
  travel prices. It does not provide them in an arbitrary
  smallest counterexample. It uses neither added actions
  nor a public lottery.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The auxiliary one-stage games use the actual menus at the
selected state.

**Next question.** Can the stopping argument for minimal
counterexamples force travel to a common maximizing region
at prices arbitrarily close to its own levels?
