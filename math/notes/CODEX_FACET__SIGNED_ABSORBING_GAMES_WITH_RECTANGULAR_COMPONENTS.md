# Signed absorbing games with rectangular components

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can a player who chooses among several ways of staying be protected
against exits by others even when some of the exit payments are
below that player's punishment level? We answer this for rectangular
components of the staying profiles. The proof selects continuing
actions using the discounted minmax equation and uses a small
perturbation only in the topological argument.

## Statement

The game has one live state, finitely many players and finite
nonempty menus. Given the public history players choose actions
simultaneously with independent randomization. Realized actions
and states are public. There are no other signals. A profile $a$
at the live state pays a real stage vector $g(a)$ and terminates
with probability $d(a)$, otherwise returning to the live state.
On termination one of finitely many terminal states is drawn, each
paying its own fixed real vector forever starting next stage.
Write $r(a)$ for the conditional mean of that vector, arbitrary
when $d(a)=0$. Use $M\ge1$ bounding the rewards in absolute value.

Join the pure profiles with $d(a)=0$ by unilateral adjacency.
Assume each connected component is a rectangle, that is, a product
of action subsets. Allow arbitrarily many components including none.

**Theorem.** There is a vector $v$ such that for every
$\epsilon>0$ there are a behavioral profile $\sigma$ and a
threshold $N$ such that for all $T\ge N$, players $i$ and
behavioral replacements $\tau_i$,
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon.
$$
Here $g_T$ denotes expected average reward over the first $T$
stages from the live state. In particular arbitrary action-dependent
live rewards, arbitrary signed simultaneous exits and multiple
continuing actions per player are allowed.

The proof uses [the live payoff note](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
(**L**) for punishments and implementation of a stationary live
mean, [the nested component note](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
(**R**) for the experiment potential and monitored derivative, and
[the earlier nonnegative proof](CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
(**D**) for the component degree argument. We give the changes
to that argument because the perturbed roots need not be Nash
products of the original game.

## Selecting continuing actions

Assume a nonempty player set. Let $P_i^\lambda$ be the normalized
discounted minmax value at the live state, using current stage
weight $0<\lambda<1$ and independent opponents. Put
$P_i=\lim_{\lambda\downarrow0}P_i^\lambda$ as in L. This limit
exists and the opponents can uniformly punish at $P_i$ to any
positive accuracy. In particular for any opponents $u$ there is
a pure response with
$$
                 \mathbb E_{a_i,u}d(a)(r_i(a)-P_i)\ge0.       \tag{1}
$$

Fix a rectangular component with menus $A_i$. Use $Q$ for the
product of the corresponding simplexes. Every staying product
lies on one such face, by connectedness of its support rectangle.
For every action outside $A_i$ against any pure opponents in
$A_{-i}$ the termination probability is positive, by adjacency.
Call this a solo exit action. Its conditional payment vector
against $u\in Q_{-i}$ is
$$
 G(a_i,u)=\frac{\mathbb E_{a_i,u}d(a)r(a)}
                    {\mathbb E_{a_i,u}d(a)}.
$$
The denominator has a positive uniform lower bound. Write
$s_i(u)$ for the maximum of $G_i(a_i,u)$ on those actions, using
$-M-2$ for an empty list. The thresholds are continuous.

**Selection lemma.** At $u\in Q_{-i}$ with $s_i(u)<P_i$
there is a mixed $p_i$ on $A_i$ such that
$$
 \mathbb E_{p_i,u}g_i\ge P_i,\qquad
 \mathbb E_{p_i,a_j,u_{-j}} d(a)(r_i(a)-P_i)\ge0
       \quad(j\ne i,\ a_j\notin A_j).                       \tag{2}
$$
Here $u_{-j}$ omits $j$ from the opponents of $i$.

Indeed if the finite vector of these excesses (subtracting $P_i$
also in the first coordinate) cannot be made nonnegative, strict
separation gives nonnegative weights with strictly negative
weighted sum for every pure inside action. Make the live weight
positive by a small perturbation and normalize it to one. Write
$c_{j,a_j}$ for the other weights. For each opponent $j$
independently use each outside action with probability
$\lambda c_{j,a_j}$ and otherwise use $u_j$. In the discounted
Bellman equation, for every action of $i$ the excess over
$P_i^\lambda$ is
$$
 \mathbb E[\lambda(g_i-P_i^\lambda)
             +(1-\lambda)d(a)(r_i(a)-P_i^\lambda)].
$$
For outside actions the limit is strictly negative. For inside
actions the excess divided by $\lambda$ tends to the strictly
negative weighted sum. Indeed ordinary play stays and multiple
outside changes have probability $O(\lambda^2)$. This contradicts
the Bellman equation and proves (2).

Let $F_i(u)$ consist of the choices in (2) when $s_i(u)<P_i$,
and of the whole inside simplex otherwise. These correspondences
have nonempty compact convex values and closed graphs, by the
strict triggering condition. Call $p\in Q$ protected if
$p_i\in F_i(p_{-i})$ for all $i$. At any such $p$, writing
$S_i=s_i(p_{-i})$, a solo exit by $j$ has
$$
                   G_i\ge P_i\quad
                    (i\ne j,\ S_i<P_i).                      \tag{3}
$$
If $S_i<P_i$ for all players, the stationary product stays and
has mean at least $P$ by (2). Its mean is a uniform equilibrium
payoff by the staying implementation in L on the singleton.
The prescribed actions can be monitored by checking realized
averages and punishing on discrepancies or unsupported actions.
Hence under failure of the theorem **every protected product has
some $S_i\ge P_i$**.

On a face where at most one player has a choice fix a protected
product once and for all. Players with singleton menus have no
choice to make even in (2). The remaining player faces fixed
opponents and uses the lemma if required. In particular these
choices are independent of all subsequent parameters.

## The cost of a promise

Suppose the theorem fails. Use R's finite public experiments,
with actual terminal payments and with $P$ on failure at a live
deadline. The cost $A(v)$ at $v\ge P$ is the infimum of failure
probability plus the sum of prescribed shortfalls from $v$, with
every player's expected payment under every unilateral replacement
at most the corresponding $v_i$. Immediate failure is allowed.
The costs are bounded away from zero by some $a>0$. Indeed small
costs give a uniform equilibrium payoff using L's uniform punishments
and public identification on failure. For cost at most $\alpha$,
duration bound $D_0$ and punishment accuracy $\alpha$ with threshold
$D_1$, for $T>D_0$ prescribed means are within
$\alpha+2M\alpha+2MD_0/T$ of the cap. The reply bound above the
cap is $\alpha+4M(|I|-1)\sqrt\alpha+2M(D_0+D_1)/T$ by the
unconditional wrong-assignment estimate of R. Take a converging
subsequence of caps before fixing the accuracy.

Use $K=\prod_i[P_i-\xi,M+1]$ and
$H(x)=\mathbb E_h A(x+h)+b\cdot x$ with the common smooth density
compactly supported in $(2\xi,3\xi)^I$ as in R. Take $0<\xi<1$
small, also smaller than every positive $P_i-S_i$ for the finitely
many fixed protected products above. Choose the small positive
tilt $b$ so the minimum height exceeds every terminal height
$\mathbb E_h\sum_i h_i+b\cdot r(t)$ by a common $c>0$.
The smoothness and compactness arguments of R use absolute bounds.
Ensure also that distinct relative local minima have different
heights. As in [the arbitrary nesting proof](CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
apply almost everywhere differentiability to minima over closed
rational subboxes intersected with $K$ and to their pairwise
minima as functions of the tilt. Each attaining vector is the
gradient at a differentiability point.

For a product $q$ let $d(q)=\mathbb E_q d(a)$ and let
$$
            W(q,x)= x+\mathbb E_q d(a)(r(a)-x).
$$
Call the one-stage game paying $W(q,x)$ in expectation the
game at $x$. For every Nash product of this game,
$$
                W(q,x)\in K,\qquad
                H(W(q,x))\le H(x)-c d(q).                   \tag{4}
$$
Indeed (1) gives the lower box bound, and appending experiments
with caps $x+h$ on survival gives the inequality as in (2) of R.
For any $q\in Q$ with $s_i(q_{-i})\le x_i$ for all $i$, on a
solo exit by $j$ with $G_j=x_j$ we have
$$
                         DH(x)[G-x]\le-c.                   \tag{5}
$$
This is the monitored trial inequality (5) of R with the singleton
as travel set. The proof uses only bounded payments and slack
under translated caps. It applies also at the box boundary
even for outward directions. In detail, $H$ is smooth on a
neighborhood of $K$ since the shifts exceed $2\xi$. For a small
trial parameter $t>0$ the input
$x+t(G-x)+h+o(t)\mathbf1$ to the unsmoothed cost is above $P$
regardless of the direction. Unauthorized moves at surviving
stages are capped by $x_i+\xi+o(1)$ in the trial construction
by replacing the survival promise with $P$, just as in R.
Thus its proof of the derivative bound goes through before any
feasibility question for motions in $K$.

At a protected $p$ and any $x\in K$ with $x\ge S$ the direction
in (5) is feasible. In coordinate $j$ it vanishes. In every
other coordinate either $S_i\ge P_i$, giving room $\xi$, or
(3) applies. For the fixed products of faces with at most one
player having a choice, the same uniform room holds when moving
toward an exit attaining $S_j$ from $x\ge S$ with $x_j-S_j$
small, since such $S_j$ must be at least $P_j$ for sufficiently
small margin.

## Two or more players with choices

Suppose $Q$ has at least two players with nonsingleton menus.
For any product $p\in Q$, set $S_i=s_i(p_{-i})$. At every
$x\in K$ with $x\ge S$, $H$ is locally convex, also in a
relative neighborhood of the region $x\ge S$ in $K$.

To see this choose a product $u\in Q$ sufficiently close to $p$
with two players using nonconstant actions. At $u$ the expected
payment with $P$ on survival for any unilateral action of $i$ is
at most $x_i+3\xi/2$ by continuity. This can be made strict and
kept for nearby promises. Take a bounded nonconstant random
variable $Z$ given by the product of centered indicators of
nontrivial action events for those two players. Conditional on
any one supported action of any player its mean is zero by
independence. For any direction $v$ append experiments at
$x+h+tZv$ after the supported action profiles. Unsupported
moves stop with actual terminal payment or $P$ on survival.
For small $|t|$ the branch caps are in the domain. Every reply
is capped by $x+h$, since supported moves preserve the conditional
mean and unsupported moves use the slack. Thus
$$
                     H(x)\le\mathbb E H(x+tZv).
$$
The sum of branch shortfalls averages exactly as needed since
$\mathbb E Z=0$. Taylor expansion gives a nonnegative second
derivative in every direction, also at nearby points. This proof
allows the two players' probabilities to be arbitrarily biased.

**Consequence.** At any $x\in K$ supporting a protected $p$ on
such a face with $x\ge S$, there is a feasible direction of
strict first-order descent for $H$.

Otherwise local convexity gives a relative local minimum at $x$.
Equality with any nonsentinel threshold is impossible by (5)
and feasibility. Hence $x>S$. On the convex region
$R_p=\{w\in K:w\ge S\}$, $H$ is convex and $x$ is its unique
minimum. Indeed any other minimizer would give an entire segment
of minima, including nearby relative local minima with all thresholds
strict, contrary to the generic tilt. The contact set in $R_p$
where some threshold is met is nonempty since some $S_i\ge P_i$.
At its lowest point use (5) for a maximizing solo exit at an
active threshold. Move a short distance along that feasible
direction, decreasing the height and keeping the active coordinate
fixed. The segment from $x$ to the new point lies in the indicated
convexity neighborhood of $R_p$ for a short enough move and meets
contact. Its endpoint heights are both below the minimum at contact,
a contradiction.

## Perturbing the degree calculation

We need to distinguish zero termination probability from arbitrarily
small positive probability. We use continuous functions $p^n(q)$ on
the full product of simplexes, one for each integer $n\ge1$,
with the following properties near the pairwise disjoint compact
staying faces.

* Near a face with at most one player having a choice the function
  is its fixed protected product.
* Near every other face $Q$ the values are in $Q$. If
  $q^n\to q\in Q$, every subsequential limit $p$ of $p^n(q^n)$
  satisfies $p_i\in F_i(q_{-i})$ for each $i$. The same property
  is automatic on the fixed faces.

For construction, in disjoint neighborhoods first normalize each
player's restriction to that face's menu. On the face cover by
balls of radius $1/n$, select at each center any product satisfying
the correspondences there, and interpolate each player's mixed action
by a finite continuous partition of unity. The limit property follows
from compactness and the closed graphs with convex values. For
example all chosen values with centers approaching $q$ approach
the compact convex value set there in distance, hence so do their
averages. Use fixed continuous cutoffs equal to one on smaller
neighborhoods and interpolate elsewhere with any fixed product.

Let $L(q,x)$ denote the vector of pure-action payoffs against the
opponents in the game at $x$. On the ambient Euclidean space of
action probabilities use projection $\pi$ to the product of
simplexes and the residual
$$
 z-\pi\left(q+L(q,x)+n^{-1}(p^n(q)-q)\right),\qquad q=\pi(z).
                                                               \tag{6}
$$
Total degree on a sufficiently large ball is one by shrinking the
projected term. Zeros lie on the product, and we call them roots
at $x$ of order $n$. The residual converges uniformly to the
ordinary Nash residual with the perturbation omitted. At a root
the projection inequality says that $q_i$ maximizes over mixed
actions $u_i$ the function
$$
        u_i\cdot L_i(q,x)-\frac1{2n}\|u_i-p_i^n(q)\|_2^2.
                                                               \tag{7}
$$
In this maximization the center is held fixed. In particular
$q_i$'s unperturbed expected payoff is at least that of
$p_i^n(q)$.

At a staying root on $Q$ the inside actions tie before perturbation.
Thus $q=p^n(q)$ by (7) and the root is also an ordinary Nash
product. On a fixed face it is exactly the fixed product $p$ and
occurs just when $x\ge S$. For strict inequalities its local
degree is one. Indeed near that root the projected term maps
into the face by the strict outside cutoff in simplex projection.
On the face near $p$ the projection equals
$(1-1/n)q+p/n$, since inside payoffs tie. Homotoping the projected
term to the constant $p$ therefore leaves only the zero at $p$
locally. The relative interior of the face need not contain $p$.

### Limits of small positive exits

Take $n\to\infty$, $x^n\to x$ in $K$ and roots $q^n\to q$ at
$x^n$ with $d_n=d(q^n)>0$ tending to zero. Then $q$ is a staying
Nash product at $x$ on some $Q$. Write $h_i^n$ for the probability
of an outside action by $i$ relative to this face. With
$h^n=\sum_i h_i^n$, exactly one outside action has probability
at least $(1-h^n)h^n$ for large $n$. Hence $d_n$ is bounded
below by a fixed positive multiple of $h^n$, and multiple outside
actions have probability $o(d_n)$. After a subsequence the
conditional termination vectors converge to a convex combination
$G$ of solo exit vectors against $q$. Every contributing exit
action is tied for its owner at $x$. Indeed a strictly inferior
action at the limit cannot occur in support at the perturbed
roots by the projection inequality and convergence. Thus (5)
implies
$$
                         DH(x)[G-x]\le-c.                    \tag{8}
$$

This direction is feasible even though $q$ itself may fail (2).
Fix $i$ with $x_i=P_i-\xi$. Then $s_i(q_{-i})<P_i$, and along a
further subsequence $p_i^n(q^n)$ converges to a choice satisfying
(2) at $q_{-i}$. Against $q^n_{-i}$ this comparison action stays
when opponents use their inside menus. With one opponent outside,
the expected excess $d(a)(r_i(a)-x_i^n)$ conditional on the identity
and action of that opponent has limit at least zero by (2).
Here the remaining opponents' normalized inside laws converge to
their coordinates of $q$, by independence. There are finitely many
such choices, of total probability $O(d_n)$, and multiple outside
actions cost $o(d_n)$. By (7) we get
$$
     W_i(q^n,x^n)-x_i^n\ge -o(d_n).
$$
Dividing by $d_n$ proves $G_i\ge x_i$. At upper faces feasibility
is automatic. This proves strict feasible descent in (8).

Let $Z$ consist of the following inputs in $K$.

1. All limits just considered with positive termination tending
   to zero and order tending to infinity.
2. All inputs supporting a protected staying Nash product on a
   face with at least two players having choices.
3. All inputs supporting a fixed protected staying Nash product
   with at least one threshold equality.

This is compact by a diagonal subsequence for the first part
and compact projection for the others. Every point of $Z$ admits
feasible strict first-order descent by (8), the convexity consequence,
or (5) with (3). In particular no relative local minimum belongs
to $Z$.

For every $\nu>0$ on the compact part of $K$ with distance at
least $\nu$ from $Z$, for all sufficiently large orders, the
only staying roots are the fixed products with all inequalities
strict. All positive termination probabilities at roots there
are uniformly bounded below by some $\delta>0$. Both statements
follow by taking limits. In the first one use $q=p^n(q)$ and
the closed-graph limit property. Count a fixed face $b$ as
strict at $x$ when
$$
           m_b(x)=\min_i(x_i-S_i^b)>0,
           \qquad \mathcal S(x)=\{b:m_b(x)>0\},
$$
where $S^b$ uses its fixed protected product. This set of faces
is constant on any path avoiding $Z$, since a change crosses a
threshold equality with all inequalities weakly satisfied.

## Transport and persistence

Here are the details of the sublevel argument, including where
orders may depend on paths. For a real level $l$ take the components
of $K_l=\{x\in K:H(x)<l\}$. They are relatively open and path
connected and are closed in $K_l$. For components $U,V$ denote by
$D_l(U,V)$ the degree of **ordinary** Nash roots at any input in
$U$ whose outputs are in $V$. This is well defined by (4).
Over a path of inputs the selected part of the compact zero graph
is open and closed. Disjoint isolating neighborhoods of its fiber
and the remaining roots at each parameter work also nearby by
compactness. Homotopy invariance and excision give constant degree.

At a fixed input in $K_l$ these same degrees are obtained using
(6) at all sufficiently large orders, evaluating outputs by
$\pi_K W(q,x)$, where $\pi_K$ clips to $K$. Indeed along the
straight homotopy multiplying the perturbation by a number in
$[0,1]$, every limiting root as the order tends to infinity is an
ordinary Nash root. Its output is in $K_l$ by (4), and clipping
does nothing at the limit. Thus all outputs along these homotopies
belong to $K_l$ for all large orders, and the component selections
transport. This claim is only needed at finitely many fixed
endpoints at a time.

Let $z$ minimize $H$ on $\overline U$. It belongs to $U$ and
is a relative local minimum. At $z$ every ordinary root with
positive termination has output strictly below the minimum on
$\overline U$. Since $z\notin Z$, the large-order positive
termination roots have a uniform positive probability bound and
their clipped outputs are also strictly below that minimum by
compactness and (4). The remaining roots are strict fixed products
of degree one. Thus
$$
                         D_l(U,U)=|\mathcal S(z)|.             \tag{9}
$$

**Claim.** Every face strict at $z$ stays strict throughout $U$.

We recall the two descent constructions in D. There exist
$\eta,\gamma>0$ such that no relative local minimum has
$0\le m_b\le\eta$ for any fixed face. Starting at margin $\eta$
one can reach margin zero with a marked point along the way,
keeping margin at least $\eta/2$ and height at most the initial
height through the mark, and keeping height at least $\gamma$
**below** the initial height from the mark to contact.
Indeed for each nonsentinel threshold that can be active use
the exit attaining it at the fixed product. At contact (5)
applies, and the short segments toward this exit have uniform
room for small nonnegative margin as proved after (5).
By compactness the derivative along the segment stays at most
$-c/2$ for a uniform short time. Mark after a positive time
small enough that displacement is at most $\eta/2$. Continue
to first contact or the uniform time. In the latter case lower
just the chosen coordinate to its threshold, costing at most
$\eta$ times a Lipschitz constant for $H$. Choose $\eta$ first
small enough that this is less than half the full drop over
the uniform time. Finiteness gives common constants.

There is also a continuous $J:K\to K$ moving points less than
$\eta/4$, fixing relative local minima and nonincreasing in height
along the segment to $Jx$, with
$$
 \operatorname{dist}(Jx,Z)\le\nu\quad\Longrightarrow\quad
 H(Jx)\le H(x)-\kappa
$$
for some $\nu,\kappa>0$. Use short feasible descent endpoints
at the compact set $Z$. The directions from nearby points to
each fixed endpoint retain strict negative derivative. Average a
finite cover's directions by a partition of unity including the
zero direction off $Z$. If $\alpha$ is the total nonzero weight,
the derivative is at most $-c'\alpha$ and the norm at most
$\operatorname{diam}(K)\alpha$. A uniformly short step suffices by
uniform continuity of the derivative, with $\alpha\ge1/2$ near
$Z$. For empty $Z$ take the identity and distance infinity.

Suppose the claim fails and let $t$ be the infimum of levels
with a failure. Level $t$ is good since a witnessing compact
path fits in a strictly lower sublevel. Use the uniform positive
termination bound $\delta$ for large orders at distance at least
$\nu$ from $Z$. Choose a bad level
$$
                t<l<t+\min(\gamma,\kappa,c\delta/2).
$$
Take a violating component $U$ and a path from its minimizer $z$
until the first margin $\eta$ for a lost face $b$. Append the
passage to contact. The mark and the remainder lie in $K_t$.
So does $z$ by minimality. Their components $W_0$ at $z$ and
$W_f$ at the mark are distinct by goodness at $t$.

Apply $J$ to the path through the mark. The endpoints stay in
$W_0,W_f$, the margin stays positive, and the new path is in
$K_l$. Each point is either in $K_t$ or at distance greater
than $\nu$ from $Z$. By finite subdivision subordinate to these
open sets and erasing loops, obtain distinct components
$W_0,\ldots,W_f$ of $K_t$ inside $U$ linked by arcs of the
second kind, with endpoints in consecutive components. Indeed
merge consecutive pieces of the same kind, with common endpoints
in the overlap, allowing the low endpoints of the full path.

On any such arc the strict set is constant and contains $b$.
Write $k$ for its size. For all sufficiently large orders all
positive termination roots along the arc have clipped outputs
in $K_t$. Otherwise take limits on the compact arc and use
(4) with termination at least $\delta$. These roots are separated
from staying roots by the uniform probability gap. Thus their
degree with output in any component $V$ of $K_t$ transports
along the arc. The excluded roots are exactly $k$ strict fixed
products, with local degrees one and outputs equal to the input.
At the two endpoints the comparison to ordinary degree now yields
$$
 D_t(W_j,V)-k\mathbf1_{W_j=V}
       =D_t(W_{j+1},V)-k\mathbf1_{W_{j+1}=V}.                 \tag{10}
$$

At $z$ no positive termination root returns to $U$ by (4), so
$D_t(W_0,W_i)=0$ for all $i>0$. For each arc, applying (10)
with $V=W_{j+1}$ along all previous arcs keeps that entry zero,
by distinctness. The current arc gives $D_t(W_{j+1},W_{j+1})=k$.
By (9) exactly $k$ faces are strict at its minimum. By goodness
at $t$ all remain strict there throughout the component and
therefore make up the entire strict set at the arc endpoint.
They include $b$. On the last arc this contradicts contact.
This proves the claim.

At a level above the maximum of $H$, the only component is $K$
and its degree is one. By (9) and the claim a fixed face must
be strict throughout $K$. Yet its protected product has some
$S_i\ge P_i$ and the lower endpoint is $P_i-\xi$.
This contradiction proves the theorem, also if there were no
fixed faces at all.

## Checks and boundary

* Let Row have actions A and B and Column have Wait and Exit.
  Waiting pays both zero and stays. Exit terminates surely for
  $(-1,1)$ against A and $(1,1)$ against B. The levels are
  $(0,1)$. Row has no solo exit, but can protect against Column's
  exit by B. The signed test (9) in D fails at zero for A and B.
  The [terminal iteration test](CODEX_FACET__TERMINAL_EXPERIMENTS_AND_SIGNED_REWARDS.md)
  at these levels also fails for Row. Its conditional floor is
  $-1$ and Column can always wait. The pure B and Exit solution
  checks the theorem directly.
* With two players and two actions each, if just $(1,1)$ terminates,
  the other three profiles are connected but do not form a
  rectangle. Near $(0,0)$ the termination probability is the
  product of the attempt probabilities. It can be negligible
  compared with either probability. The small positive exit
  calculation cannot discard such terms.
* The game at $x$ omits the current live reward even on the
  action that terminates. This is justified for the bounded
  experiments by their duration errors. Live rewards enter the
  independent selection calculation and the implementation of
  a permanent staying mean.

The inspected fixed-menu proposition is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
using `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
No identification of mixed actions or common randomization
is assumed. There is no Lean claim.

**Next question.** Can one select comparison responses near a
nonrectangular component that protect the lower-face coordinates
against the leading simultaneous exits at their actual probability
scale? An action that prevents one exit can create another of
larger probability.
