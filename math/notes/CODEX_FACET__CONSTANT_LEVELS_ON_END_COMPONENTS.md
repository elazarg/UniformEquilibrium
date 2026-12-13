# Constant levels on end components

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We exclude the deterministic alternative in
[the local travel proof](CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md)
(**L0**) when that proof reaches an end component with common
levels. The key is to assign a continuation to **each transition
outside the chosen rectangle**, even if the actual successor
is inside the region. This leaves just one face of internal
actions in the degree calculation. The assigned height may
slightly exceed the minimum. We start the transport at levels
strictly above this excess.

## Statement

In a finite stochastic game take finite nonempty action menus,
simultaneous independent behavioral randomization conditional
on the public history of states and realized actions, and no
further signal. At $s$ the pure profile $a$ pays a signed
vector $g(s,a)$ and gives a probability law for the next
state $t$. There are finitely many players. The case of no
players is immediate. Designate any fixed-payment self-loops
as terminals and call the other states live. Use the original
limiting levels with independent opponents,
$$
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),\qquad
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)] .
$$
A live end component is a nonempty set of live states with
some pure profiles at each state keeping play in the set
surely, the union of the transitions of such profiles
connecting the set strongly.

**Theorem.** If $P$ is constant on each live end component,
there are vectors $v(s)$ such that for every $\epsilon>0$
there exist a profile $\sigma$ and threshold $N$ giving
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for every start $s$, horizon $n\ge N$, player and unilateral
behavioral replacement. Here $g_n$ is the expected average
of the first $n$ rewards. In fact if some start has no such
solution, there is a live end component of unsolved states
on which $P$ varies.

It suffices to check the hypothesis on maximal live end
components. Levels may differ between them. No travel
condition is imposed, and a smaller end component can
occur anywhere inside a larger one.

We use L0 and its references, in particular the finite
experiments of [R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md).
For degree transport we adapt
[the deterministic induction](CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md)
(**N**) and the regularization of
[the signed absorbing proof](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
(**A**). We give the details for signed payoffs and the
new assignments.

## Data furnished by local travel

Suppose a state is unsolved. Run L0. If the set $T$ chosen
there has varying levels, we are done. Otherwise let $p$
be its common level. Use the notation of L0, in particular
the highest minimum $m$, the common minimizing vector $y$
on $D$, the assignment $u$ with $u_t=y$ on $D$, and
$B\subseteq T\subseteq D$. Recall the following data.

* On $B$ the compact box is $K=\prod_i[l_i,M+1]$ where
  $l_i=p_i-\xi$, $M\ge1$ bounds absolute payments and
  $\xi>0$ is small. Smooth functions $H_s$ have unique
  minimum $m$ at $y$, with $y_i\le M$. Equal heights
  of relative local minima in any two of these boxes
  imply equal vectors by the same generic tilt argument
  as in N. Impose this additional genericity at the outset
  of L0, by taking the common differentiability set for
  minima on all rational closed subboxes and on pairs
  of these subboxes. All solved states and other states
  outside $D$ have assigned heights strictly below $m$.
* At each $s\in B$ a chosen component of the pure profiles
  staying in $B$ is a rectangle $Q_s$ in which at most one
  player has a choice. Use the same symbol for its mixed
  product face. Each of its pure profiles has a deterministic
  successor in $B$. These edges connect $B$ strongly.
  The selected product $q_s$ of L0 belongs to $Q_s$.
  A player with a choice on $Q_s$ is the controller there.
  When all menus on the face are singleton designate any one
  player as controller.
* Every pure unilateral action against $q_s$ leaving $B$
  with positive probability gives its owner conditional
  mean of $u_{t,i}$ strictly below $y_i$ on departure,
  by the absence of contact at $y$ in L0. Somewhere such
  a conditional mean is at least $l_i$ by L0's (11).
  Every action outside the corresponding menu against
  any pure combination of the other menus leaves $B$ with
  positive probability by adjacency.

We need one local consequence of the protection argument of
L0. If **at $s$** all the controller's solo departures
against $q_s$ give this player conditional mean at most
$l_i$, then against any other player's solo action the
expected original successor level of the controller is
at least $p_i$. Indeed each controller action leaving $B$
with positive probability has strictly negative $J_i$ in
L0's (7), since some mass leaves $D$. The other actions
have $J_i=0$. Thus the limiting center stays, the projection
leaves it unchanged and L0's (8) gives the assertion.
This uses only the comparisons at this state.

## Assignments on action profiles

At $s\in B$ call a transition internal if the full action
profile belongs to $Q_s$. On any other profile assign to
each realized successor $t$ the outside price $u_t$, including
$y$ when $t\in B$. Then raise all prices $y$ for $t\in D$
on these outside branches to $y+\tau\mathbf1$ for a small
$\tau>0$. On the unchanged outside branches use L0's prices
and heights. An outside branch with unsolved successor is
evaluated at the height of the assigned vector for that
state. All outside prices are strictly above the respective
levels minus $\xi$, and all outside heights are at most
$e_\tau$ where we may take $e_\tau\ge m$, $e_\tau\to m$.
The same state can receive an internal promise on one
action profile and an outside price on another. The action
and state determining this choice are observed.

For these assignments let $S_i$ be the largest expected
payment to player $i$ from a unilateral outside action
against the designated products $q_s$ across $B$, using
$-M-2$ if none exists. The whole action is now priced
outside. At $\tau=0$ each such expected payment is strictly
below $y_i$ by the conditional inequality and positive
departure probability. Some $S_i\ge l_i$ since $y_i\ge l_i$
on every branch still inside $B$. Therefore for every
sufficiently small positive $\tau$,
$$
           \min_i(y_i-S_i)>0,\qquad S_i\ge l_i
                               \quad\text{for some }i.        \tag{1}
$$
The strict margin has a uniform positive lower bound.

## Smaller internal sets

Take any nonempty $C\subseteq B$ with some internal choices
at each state leading to $C$ and with their edges strongly
connecting $C$. The profiles retained in $C$ form one face
$Q_s^C$ at each $s\in C$, by restricting the controller's
menu. Assign fixed prices in $K$ strictly above the lower
faces to reachable states of $B\setminus C$ on the removed
internal choices. They may be assigned successively on
restricting to smaller sets. The original outside branches
keep their assigned prices. Let $e$ bound all reachable
outside heights, including the new ones.

At $s\in C$ let $q_s^C$ be the Euclidean projection of
$q_s$ onto $Q_s^C$. Projecting further onto a smaller such
face gives the same answer as projecting directly, because
the removed mass is shared equally among surviving actions.
Use $S_i^C$ for the thresholds computed against $q_s^C$
using all actions outside $Q_s^C$, with the same convention
as in (1). Put
$$
             f_C(x)=\min_i(x_i-S_i^C),\qquad
             R_C=\{x\in K:f_C(x)\ge0\}.
$$
A price $x\in R_C$ on internal transitions makes $q_s^C$
Nash at every state of $C$. Thus each unilateral action
there gives expected original successor level at most
$x_i+\xi$ by the price bounds. Perturbing the controller's
distribution slightly inside the face supplies every
internal edge with strict slack below $x_i+3\xi/2$. Hence
travel in $C$ works on a relative neighborhood of $R_C$
in $K$ and all $H_s$ for $s\in C$ agree there. Denote this
common restriction by $H$.

**Protection on restricted faces.** At a state $s\in C$
suppose the outside actions by the controller $i$ against
the fixed opposing menus all pay at most $l_i$. No original
internal choice can have been removed there, since it would
carry a price strictly above $l_i$. The controller therefore
uses the original $q_{s,i}$. The original conditional solo
payments on departure from $B$ at this state are at most
$l_i$, since branches staying in $B$ on these actions
were priced at least $l_i$ and no assignment decreased.
Thus the preceding local consequence of L0 protects the
controller against every other player's unilateral action.

For any noncontroller $i$ the same protection holds at
**any** product of $Q_s^C$ against which that player's
outside actions all pay at most $l_i$. Each outside action
then has expected original successor level strictly below
$p_i$ by strict room on all its branches. The unique inside
action has expectation $p_i$. If another player's pure
switch gave expected level below $p_i$, tremble to that
switch with small positive probability. Every reply by $i$
would give expected level below $p_i$, contradicting the
limiting Bellman equation at $s$. In either protection
assertion, an outside move by another player therefore
gives $i$ expected assigned payment at least $l_i$.

## Two estimates for the potentials

Assign arbitrary prices $v_t\in K$ on internal transitions
to $t\in C$. At any ordinary Nash product of the one-stage
game paying the assigned prices, its expected output $w$
and its expected branch height satisfy
$$
                       w\in K,\qquad H_s(w)\le
                       \mathbb E[\text{branch height}].       \tag{2}
$$
Indeed the limiting Bellman equation gives the box bound.
Append the experiment for the assigned price plus the common
translation on each unsolved branch, using the fixed payment
on solved branches. This is exactly the averaging in L0.

At common internal price $x\in R_C$ let a staying Nash
product at $s$ mean a product in $Q_s^C$ which is Nash for
these assignments. An outside move by player $i$ giving
expected vector $G$ with $G_i=x_i$ satisfies
$$
                       DH(x)[G-x]\le e-H(x).                 \tag{3}
$$
Use R's monitored solo trials and travel in $C$. On the
authorized outside move append the experiment at its price
on each unsolved branch. Unsupported moves instead end in
failure at the original successor level, with the required
slack by the Nash inequalities. This also verifies the
formula when the outside action physically remains in $C$.
The trial's stopping label is a public function of the action
and successor. As in R the inequality precedes feasibility
of the unshifted direction.

At contact $f_C(x)=0$ use a maximizing move of an active
player against a designated $q_s^C$. The direction in (3)
is feasible in $K$ by protection on the other lower faces
and zero displacement for its owner. In particular if
$H(x)>e$ it is a strict descent.

## Degree and small exit probabilities

For a level $h>e$ take connected components of
$\{x\in K:H_s(x)<h\}$ separately at each state. Each is
relatively open, path connected and closed in that open
sublevel. The minimum on its compact closure is attained
in it at a unique point, which is a relative local minimum. For a tuple
$U$ of components, one per state of $C$, and a component
$V$ at $s$, let $D_s(U,V)$ count by degree the Nash products
at $s$ with output in $V$, using inputs $v_t\in U_t$.
By (2) all outputs are in the respective sublevel and
the degree is independent of the inputs.

Explicitly, on the ambient Euclidean space of mixed action
coordinates use the residual
$$
        w-\pi(q+L(q)+(q_s^C-q)/n),\qquad q=\pi(w),           \tag{4}
$$
where $\pi$ is projection onto the product of simplexes
and $L$ lists each player's pure-action payments against
the opponents, with the given branch prices. Ordinary
degree omits the term divided by $n$. The roots are products
and each player maximizes the linear payoff minus
$\|v_i-q_{s,i}^C\|^2/(2n)$ for its marginal $v_i$.
At ordinary roots this is just best response. Total degree
on a large ball is one by contraction of the projected
term to zero. A selection open and closed in the compact
zero graph over a path has constant degree by excision
and homotopy invariance, as in N. Membership of an output
in $V$ is such a selection. At finitely many fixed inputs
the same degrees are obtained for all large $n$ with the
perturbation, clipping outputs to $K$. Indeed every limiting
root along the straight homotopy removing the perturbation
is ordinary and its output belongs to the open sublevel.
Clipping is immaterial at the limit.

At a common internal input $x$, a root of (4) in $Q_s^C$ must be
$q_s^C$ since all inside actions tie. If $f_C(x)>0$ it
is a root with local degree one. Near that point the
projection in (4) maps into the face by strict outside
cutoffs. On the face nearby the response equals
$(1-1/n)q+q_s^C/n$. Homotoping it to the center keeps
that single zero locally.

Here is the needed small-exit observation, also for use
on further restrictions. Consider a smaller nonempty set
$E\subseteq C$ with a common price $x$ on internal choices
leading to $E$. Other branches from a state $s\in E$ have
fixed prices strictly above the original levels minus
$\xi$, of heights at most $e'$. Assume $Q_s^E$ is nonempty.
The center in (4) is still $q_s^C$. Take roots at orders
tending to infinity, with common price $x^n\to x$ on $E$,
positive probability $d_n\to0$ of going outside that face,
and products converging to $q$. Then $q$ is a staying
ordinary Nash product for $E$. Assume travel in $E$ is
available near $x$ with the same strict slack as before.
Write $H$ for the local common potential. For any limiting
conditional outside vector $G$ we have
$$
                 DH(x)[G-x]\le e'-H(x),\qquad
                 G_i\ge x_i\quad(x_i=l_i).                   \tag{5}
$$

Indeed an outside action by any one player always leaves
the face and the probability of two or more such actions
is $O(d_n^2)$ by independence. Thus the limiting vector
is a convex combination of solo vectors against $q$.
Each contributing move is tied by convergence of the
maximizations in (4) and positive support along a subsequence.
This gives the first assertion as in (3), using the assumed
travel. For the second fix $x_i=l_i$. If $i$ is the
controller, no internal choice at this state could have
been removed on the way from $B$ to $E$, since that choice
would give a strictly better payment than $x_i$. Thus the
center in (4) is the original controller marginal, protected
against single outside changes by the argument above, which
uses only the assignments at this state. If $i$ is a
noncontroller its center is its unique inside action,
protected at the limiting opponents by the same argument.
The center is therefore supported inside and against the
current opponents gives excess over $x_i^n$ at least
$-o(d_n)$. Indeed on no opposing outside move it gives
zero excess, on any particular single outside move the
conditional limiting excess is nonnegative by protection
and the other inside marginals converge to the limiting
ones. Multiple moves cost $O(d_n^2)$. The actual reply
has ordinary payoff at least that of its center by (4).
Divide its excess by $d_n$ to prove (5). This reasoning
only requires that the removed choices have fixed prices
strictly above the floors. Their prices need not agree
with the original assignments for other actions leading
to the same states.

## A lower sublevel tuple with nonzero diagonal degrees

We prove two steps of the induction before stating its
persistence claim. Suppose $W$ is a tuple of components
of $C$ at level $h>e$ with
$$
      D_s(W,W_s)\ne0,\qquad \min_{W_s}H_s>e
                                    \quad(s\in C).            \tag{6}
$$
Write $m'$ for the highest of these minima and $D'$ for
its attaining states, with common minimizing vector $z$.
Use $z$ there and fix inputs in the other $W_t$ of heights
strictly below $m'$ and strictly above the floors. At
each $s\in D'$ there is an ordinary root with output in
$W_s$. All such roots stay in the face leading to $D'$
by (2), since any other branch has strictly smaller height.

Take a sink strongly connected component $E$ in $D'$ using
**all** edges of the faces staying in $D'$. At its states
these faces are exactly the faces staying in $E$. There
are no internal choices from $E$ to $D'\setminus E$.
Travel in $E$ works near $z$. Indeed an ordinary root
just obtained has unilateral bounds at most $z+\xi\mathbf1$,
and small perturbations of the controller staying in the
face supply every edge. The outside heights for $E$ have
an upper bound $e'<m'$ and all those prices have strict
room above the floors.

At each $s\in E$ take roots of (4) for arbitrarily large
orders with clipped output in $W_s$, possible by (6).
Along a convergent subsequence the ordinary limiting root
stays in the indicated face. Positive outside probabilities
tending to zero are impossible by (5) and local minimality
at $z$. Hence there is a root staying in the face.
It must equal $q_s^E$, by the projection rule for the
center restricted to the inside actions. In the limit this
product is Nash. Every outside action is strictly worse
there. Otherwise (3) at a tied move gives a feasible strict
descent by protection and $e'<m'$. Consequently $f_E(z)>0$.
This proves the first step.

For the second step suppose the $W_s$ for $s\in E$ coincide
with a set $V$, and $f_E>0$ throughout $V$. Suppose also
that the $W_s$ for $s\in C$ have a common point $x$. Then
$E=C$. If not, a controller $i$ at some $s\in E$ has an
internal choice of $C$ leading to $t\in C\setminus E$.
This $t$ is outside $D'$. Its fixed price $u'_t\in W_t$
therefore satisfies
$$
          l_i<u'_{t,i}\le S_i^E\le
          \alpha:=\inf_{w\in V}w_i<x_i.
$$
The last strict inequality uses relative openness at $x$.
On a path in $W_t$ from $u'_t$ to $x$ choose $v$ with
$v_i=\alpha$. Choose $w\in\overline V$ with $w_i=\alpha$.
Then $H_d(w)\le h$ for every $d\in E$, and $H_t(v)<h$.

Let $i$ mix between the designated distribution at $s$ in
$E$ and the route to $t$, giving the latter small probability
$\beta>0$. Write $\mu$ for the internal successor law under
$q_s^E$. As in N's mixing argument,
$$
 H_s((1-\beta)w+\beta v)
       \le(1-\beta)\sum_{d\in E}\mu_dH_d(w)+\beta H_t(v)<h. \tag{7}
$$
Indeed the controller receives the same own cap $w_i+h_i'$
on every authorized action, where $h'$ is the common
translation. The other players each have one authorized
action. Before adding the route, every unsupported action
gives expected successor level at most $w_j+\xi$ by
$f_E(w)\ge0$. Adding the route changes these bounds by
$O(\beta)$, leaving strict room under the translated
mixture cap. Fail at original levels on every unsupported
move and append experiments under the assigned caps after
authorized ones. Averaging gives (7).

The mixture lies in $V$. To verify membership, take
$w^k\in V$ tending to $w$ and $v^k\in W_t$ tending to
$v$ with $v_i^k=w_i^k$, by relative openness. Apply (7)
to the matched pairs for every sufficiently small $\beta$
with a uniform bound on its size. The segments from $w^k$
stay in the sublevel, so their endpoints belong to $V$.
The limit at fixed positive $\beta$ still has strict
sublevel height and hence belongs to $V$ by relative
closedness. Its $i$ coordinate is $\alpha>l_i$,
contradicting relative openness and the infimum. This
proves the second step.

## Persistence above the outside heights

**Lemma.** For any such $C$ and assignments, take a tuple
$U$ at level $h>e$ whose minima have the same height
$m'>e$, hence the same minimizing vector $z$. If
$f_C(z)>0$, the components in the tuple coincide and
$f_C>0$ throughout them.

Use induction on the number of states in $C$ allowing all
the outside assignments specified above. For a fixed $C$
and assignments we give the transport argument, which
we will use once more at the original minimum.

Fix $m_0>e$. Call a level good if the lemma holds there
for tuples with minimum height at least $m_0$. At a good
level a tuple $W$ with all minima at least $m_0$, nonzero
diagonal degrees and a common point has coinciding
components and $f_C>0$ throughout. Indeed apply the
two steps just proved. If $E$ is proper, the induction
hypothesis applies to the restricted tuple with its new
outside prices, since $m'>e'$, and the second step gives
a contradiction. If $E=C$ use goodness at this level and
the first step. For a singleton only the latter case arises.

### Uniform descents

Take $e<r<m_0$. On $R_C$ at heights at least $r$, contact
gives a feasible descent in (3) of derivative at most
$e-r<0$ using a maximizing move at a designated product.
As in A there are constants $\eta,\gamma>0$ with these
properties at heights at least $m_0$.

* No relative local minimum has $0\le f_C\le\eta$.
* From margin $f_C=\eta$ one can reach contact in $R_C$,
  marking a point along the way. Up to the mark the margin
  stays at least $\eta/2$ and the height is nonincreasing.
  From the mark through contact the height is at least
  $\gamma$ below the initial height.

Indeed for small enough nonnegative margin use the exit
attaining the threshold of an index giving this margin.
Indices whose threshold is below their floor can be
ignored for sufficiently small margin. The derivative
toward the exit vector remains bounded strictly negatively
for a common short time by compactness. There is uniform
room in $K$ since the owner's target is its threshold,
other thresholds above their floors have fixed gaps, and
protection applies to the remaining coordinates. Follow
the segment to first contact or the uniform time. If
necessary lower just the owner's coordinate afterward by
at most $\eta$ to contact, choosing $\eta$ small enough
that the Lipschitz cost is less than half the full drop.
Mark after a uniform positive time small enough to move
less than $\eta/2$ in sup norm. This gives the assertions
also when some threshold equals its floor.

On the compact set
$$
             f_C\ge\eta/4,\qquad H\ge r
$$
let $Z_*$ consist of all limiting inputs of roots of (4)
at some state of $C$ with orders tending to infinity and
positive outside probabilities tending to zero. Here take
a common internal input and restrict the sequences to
the displayed compact set. This exceptional set is compact
by a diagonal subsequence. By (5) with $E=C$ it has
strict feasible descent everywhere. Away from any fixed
neighborhood of it the positive outside probabilities
of roots on this compact set are bounded below uniformly
for large orders.

There is a continuous deformation $J:K\to K$ moving less
than $\eta/4$, nonincreasing in height along each segment
to the image, fixing relative local minima, and with
$$
        \operatorname{dist}(Jx,Z_*)\le\nu
                   \ \Longrightarrow\ H(Jx)\le H(x)-\kappa
                                                               \tag{8}
$$
for some $\nu,\kappa>0$. Here use any one of the $H_s$
as $H$ outside the common neighborhood. To see this,
near each exceptional point use a fixed feasible endpoint
with strict derivative toward it. Average these directions
over a finite cover, including the zero direction off
the exceptional set, using a continuous partition of unity.
If the nonzero weight is $\alpha$, the derivative is at
most $-c\alpha$ and the norm at most $\alpha$ times the
box diameter. Uniform continuity of the derivative gives
a sufficiently short common step with descent proportional
to $\alpha$. Choose it short enough that whenever the
image is near $Z_*$ the initial weight is at least $1/2$.
If $Z_*$ is empty use the identity and distance infinity.
Let $\lambda>0$ be the uniform probability bound just
obtained at distance at least $\nu$ from $Z_*$.

### Transport at the first failing level

A violation in a tuple gives a path in some component
from $z$ to first contact. Indeed while $f_C>0$ all the
heights agree, so the path is in every component through
first contact. If no path reaches contact, this same
argument proves inclusion of every component in every
other one and strictness throughout.

If bad levels exist their infimum $t\ge m_0$ is good.
A witnessing path at $t$ would fit in a lower open
sublevel with the same minima. Take a bad level
$$
      t<h<t+\min(\gamma,\kappa,\lambda(r-e)/2).
$$
For a violating tuple at this level stop a path from $z$
at first margin $\eta$ and append the passage to contact.
The part from the mark to contact has height below $t$,
and thus $H(z)<t$ too. Write $W^0$ for the tuple of
components at level $t$ containing $z$, and $W^1$ for
the tuple containing the mark. By goodness the former
components coincide with strict margin throughout. The
latter ones contain contact. In particular
$W_s^0\ne W_s^1$ for every state.

Deform the path through the mark by $J$. Its endpoints
stay in the same respective components at level $t$,
the margin stays greater than $\eta/4$, and the path lies
in all the original components at level $h$. This last
membership follows by using the deformation segments in
the common height region. Each point now has either
$H<t$ or both $H>r$ and distance greater than $\nu$ from
$Z_*$. Subdivide into finitely many pieces subordinate
to these open conditions, merging consecutive pieces
of the same kind and using the first kind at the two
endpoints. At overlaps the path therefore lies in tuples
of components at level $t$.

Fix $s\in C$ and $V=W_s^1$. For common-price points on
the path with $H<t$ let $W$ denote their tuple at $t$.
The integer
$$
                 D_s(W,V)-\mathbf1_{\{W_s=V\}}                \tag{9}
$$
is constant on each piece of the first kind. Its two
endpoint values also agree across every piece of the
second kind. Indeed for large orders the only staying
root is the strict designated product of degree one.
All other roots have outside probability at least
$\lambda$ and their clipped outputs lie in the sublevel
at $t$. Otherwise pass to an ordinary limit on the
compact piece. By (2) its output height is at most
$H(x)-\lambda(r-e)<t$. The positive-probability roots
are uniformly separated from the designated root, so
their degree into $V$ transports across the piece. At
the endpoints subtract the designated contribution from
the full degree as in (4), giving (9). Finitely many
endpoint comparisons suffice.

At $z$ the ordinary outputs with any outside probability
are strictly below the minimum in the original component,
by (2) and $H(z)>e$. The others equal $z$. Thus
$D_s(W^0,W_s^1)=0$. By (9),
$$
                          D_s(W^1,W_s^1)=1
                               \quad\text{for all }s.          \tag{10}
$$
The minima on $W^1$ are at least $m_0$ by containment
in the original tuple. Apply the good-level consequence
of (6) at $t$, with the mark as common point. This forces
strict margin throughout $W^1$, contradicting contact.
This proves the lemma since $m_0>e$ can be the height
of any proposed violating tuple and finishes the induction.

## The initial tuple, whose minimum can be below the outside bound

Return to $C=B$ and the assignments with parameter $\tau$.
Use $f=f_B$ and $e=e_\tau$. We give details of the
small-height issue. Choose a small closed ball about
$y$, intersected with $K$, on which $f$ is uniformly
positive for all sufficiently small $\tau$ by (1).
Shrink it if necessary so it misses a point of contact.
Such a point exists for every small $\tau$ by (1).
By uniqueness of the global minima there is $b>0$
such that for every $s\in B$ all points of height at
most $m+3b$ are in the relative interior of this ball.

Choose a smaller concentric relative ball in which all
heights are strictly below $m+b$. Fix $\tau>0$ so small
that $e_\tau<m+b$ and each sublevel of height at most
$e_\tau$ is contained in the smaller ball. This is
possible by compactness and uniqueness again. For every
level $t\ge m+2b$ the component containing $y$ at each
state therefore contains all points there of height at
most $e_\tau$, by paths in the smaller ball.

Call a level $h>m$ good now if the tuple containing $y$
coincides as sets and has $f>0$ throughout. Levels through
$m+3b$ are good by the ball and equality of the heights
on the positive-margin region. If there is a bad level,
its infimum $t\ge m+3b$ is good as before.

Use the uniform descents and transport above with
$m_0=m+2b$, $e=e_\tau$. We may take $\eta$ so small
that $f>\eta$ on the first ball. Thus the first point
of margin $\eta$ on the violating path has height above
$m_0$, exactly where the passage is available. Its origin
is $z=y$, of height $m$. The path through the mark can
be deformed and (9) holds as before. The only initial
degree assertion needed is $D_s(W^0,W_s^1)=0$. At $y$
**every** ordinary output has height at most $e_\tau$
by (2), hence belongs to $W_s^0$ by the smaller ball.
This proves (10) without a drop below the original minimum.

Every minimum in $W^1$ is now strictly above $e_\tau$,
since each $W_s^1$ differs from the component containing
$y$. Apply the two steps of (6) and the proved persistence
lemma to this tuple, with the mark as common point.
The first step gives the subset $E$ at the highest minimum,
strict thresholds there and all outside heights strictly
lower. The lemma gives coincidence and persistence there,
and the mixing step forces $E=B$. Hence $f>0$ throughout
$W^1$, again contradicting contact.

It follows that the tuple containing $y$ has strict
margin at every level above $m$. At a level above every
height these components are the whole box. This contradicts
(1) by taking a coordinate at its lower endpoint. Thus
the common-level case of $T$ in L0 is impossible under
failure, proving the theorem.

## Checks and remaining case

* A two-state region can have at each state a controller
  choosing between a self-loop and a switch to the other
  state, with a second player choosing Stay or Quit.
  Let Quit give both players zero forever, and all live
  rewards be zero for the first player and one for the
  second. The levels are $(0,1)$ at both states. The
  second player secures one by always staying, which
  also gives a direct solution with either controller
  choice. The full end component contains both singletons.
* For an example with no cheap travel, take two live
  states. Both players can Stay, Move or Quit, and the
  first can also Cash. Two Stays give a self-loop and
  two Moves switch states. The live rewards are zero.
  All other profiles terminate at $(-1,-1)$ except Cash
  against Move, which gives $(1,-1)$. Both levels are
  $-1$ since each opponent can quit. The only staying
  product allowing a switch is pure Move against Move,
  exposing the second player's Move to Cash. The travel
  condition of the common maximizer theorem fails, and
  the singleton loops meet the deterministic obstruction
  of L0. Here two Stays forever solve the game directly.
* An action leading to an already visited state can still
  be an outside action for the proof. In particular a
  second disconnected rectangle staying in $B$ does not
  introduce another internal face in (4). Its profiles
  are evaluated at the original successor with the new
  price. No artificial random signal is used in realizing
  the cost inequalities.
* The equality of levels on $T$ is used for the common
  box, the protection inequalities and the discounted
  comparison in L0. This proof does not infer such equality
  on a general end component. A player may have different
  guarantees at two states even when prescribed transitions
  connect them in both directions.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All proofs here concern ordinary mathematics.

**Next question.** Can a varying level be treated by
cutting the transitions on which it drops, while keeping
the geometric contact argument on the remaining states?
