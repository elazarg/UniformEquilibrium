# Simultaneous exits and return payments

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
A product can leave a set with probability much smaller than
any individual attempt probability. A payoff estimate with an
additive error of the order of those attempts can then give no
information about the conditional exit payment. We construct
a comparison policy with a nonnegative expected excess on the
**whole excursion** at a slightly reduced return payment. At a
staying rule it also controls individual exit payments and the
live mean when the player has only low solo exits. This allows
nonrectangular components of staying profiles in the signed case.

## Result

We use the conventions of
[the signed multistate proof](CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md)
(**M**). There are finitely many players, states and nonempty
action menus. The states and realized simultaneous actions are
public. Behavioral choices are independent given public history,
without observing private mixes or using other signals. All stage
rewards may be signed. Designate any set of states with fixed
perpetual payments as terminals, calling the others live.

A live end component $C$ is a nonempty set with some pure profiles
at every state keeping the successor there surely, the union of
their edges connecting $C$ strongly. At each $s\in C$ let $Y_s$
be the pure profiles staying in $C$ surely. Its components are for
unilateral adjacency. A rectangle in $Y_s$ is any nonempty product
of action subsets contained in $Y_s$. Maximality of a rectangle
is for inclusion, so a component can contain several intersecting
maximal rectangles.

**Theorem.** Assume no end component properly contains another.
In each end component impose the following test.

> Choose one maximal rectangle at every state. If at least one
> of the chosen rectangles is a proper subset of its component,
> then among the chosen rectangles there is a pure profile with
> two possible successor states, or a rectangle in which two
> distinct players each have more than one action.

Then there is a vector $v(s)$ at each state such that for every
$\epsilon>0$ some profile $\sigma$ and some threshold $N$ satisfy
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
simultaneously for all initial states $s$, players $i$, unilateral
behavioral replacements $\tau_i$ and horizons $T\ge N$. Here
$g_T$ is the expected average over the first $T$ stages.

In particular in the absence of nesting, one state per region
at which **every** staying profile has at least two possible
successors suffices, with completely unrestricted staying sets.
For a single live state it suffices that in every nonrectangular
component every maximal rectangle allow at least two players to
vary their actions. Components that are themselves rectangles
are left unrestricted.

In addition to M we use the [signed one-state proof](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
(**A**), the [nested component proof](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
(**R**) and [the live payoff proof](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
(**L**). We first prove a comparison lemma without any restriction
on rectangles.

## Excursion notation

By M's region reduction we can work on a single end component
$C$ with a specified reference state $o$. On leaving it we
receive a fixed payment vector $r(t)$ at successor $t$ forever
from the next stage. Write $g(s,a)$ for the stage reward, including
at the departing stage. Take a common absolute bound $M_0\ge1$.
From any state stop on first departure or first positive hit of
$o$. The duration has uniform geometric tails under any play
by absence of nesting. Under any stationary staying rule all
states have strictly positive expected visits from $o$ before
stopping, counting the initial and stopping stages.

For player $i$ let $P_i^\lambda$ denote the normalized discounted
minmax from $o$ with current weight $\lambda$ and independent
opponents. Write $P_i$ for its limit as $\lambda\downarrow0$.
L supplies uniform punishments at the corresponding state-specific
limits. We also use M's consequence of discounted optimality.
Against any stationary opponents $u$ a pure stationary best reply
for the game stopped with return payment $P_i^\lambda$ earns
at least $P_i^\lambda$ under discount $\lambda$. Indeed the
discounted minmax inequalities against these opponents can be
iterated to the stopping time, with the discounted minmax at the
return and terminal payments on departure. A pure stationary
maximizer exists by contraction.

Fix $i$ and write $P=P_i$. For a stationary product $u$ of its
opponents, write $\mathcal O(u)$ for the set of arrays $m(s,a_i)$
of expected visits with the indicated action under stationary
mixed replies, up to and including the stopping stage. They have
nonnegative entries, row sums equal to the initial mass at $o$
plus inflows through nonstopping transitions, and total bounded
by the uniform expected duration bound. Conversely any nonnegative
array solving these equations is such an array. Normalize positive
rows to obtain a policy and choose arbitrarily on zero rows.
The flow solution is unique for that policy by the uniform tail,
so its array is the given one. Thus $\mathcal O(u)$ is compact
convex, and varies continuously in the sense of compact sets.
Indeed it is the image of a fixed compact policy space under
the jointly continuous expected visits map. The latter is also
uniformly Lipschitz in $u$ for fixed policies, with a common
constant. The visit matrix is the inverse of $I-Q$, where $Q$
is the substochastic matrix of nonstopping transitions.
These inverses are uniformly bounded by the duration bound.
Use the difference-of-inverses identity and the polynomial
dependence of $Q$ on $u$.

## A comparison for arbitrary opponents

Fix $0<\rho<1$ and set $c=P-\rho$. For $m\in\mathcal O(u)$ write
$$
 D(m,u)=\sum_{s,a_i}m(s,a_i)\,
     \mathbb E_{a_i,u(s)}
       [\mathbf1_{t\notin C}(r_i(t)-c)],\qquad
 B(u)=\max_{m\in\mathcal O(u)}D(m,u).
$$
Thus $D$ is the expected excursion excess over $c$ with return
payment $c$. We have $B(u)\ge0$. Against the same opponents
use the above discounted inequality and let $\lambda$ tend
to zero. Uniform tails give an excursion payment at least $P$
with return payment $P$ for some reply. Lowering the comparison
level and return payment together cannot decrease the excess.
Also $B$ is continuous by the visit representation.

Consider the following finite list $E_l(m,u)$ of linear functions
of $m$.
$$
 \begin{split}
 E_0(m,u)&=\sum_{s,a_i}m(s,a_i)\,
               \mathbb E_{a_i,u(s)}[g_i(s,a)-P],\\
 E_{s,j,a_j}(m,u)&=\sum_{a_i}m(s,a_i)\,
     \mathbb E_{a_i,a_j,u_{-j}(s)}
          [\mathbf1_{t\notin C}(r_i(t)-P)] .
 \end{split}                                                \tag{1}
$$
Here $j\ne i$, $a_j$ is **any** pure action at that state and
$u_{-j}$ omits $j$ from the opponents.

**Comparison lemma.** There is a continuous nonnegative function
$\omega$ with $\omega(0)=0$ such that at every $u$ the compact
convex set
$$
 \mathcal F(u)=\{m\in\mathcal O(u): D(m,u)\ge0,\quad
                    E_l(m,u)\ge-\omega(B(u))\text{ for all }l\}
                                                               \tag{2}
$$
is nonempty. Its graph is closed.

**Proof.** It suffices to show that when $B(u)\to0$ the least
nonnegative tolerance needed for the $E_l$ subject to $D\ge0$
tends to zero, including for constant sequences at zero.
Otherwise there exist $u_n$ with $B(u_n)\to0$ and a fixed $a>0$
for which one cannot have $D\ge0$ and all $E_l\ge-a$.
By strict separation of the compact convex vector image from
the translated upper orthant there are $\theta_n\ge0$ and
probability weights $\beta_{n,l}$ such that
$$
 \max_{m\in\mathcal O(u_n)}
      \left(\theta_n D(m,u_n)+\sum_l\beta_{n,l}E_l(m,u_n)\right)
                  <-a.                                      \tag{3}
$$
The weights on $E_l$ cannot all vanish before normalization
since $B\ge0$.

First suppose along a subsequence $\theta_n\to\infty$. Write
$\tau=1/\theta_n$, suppress the index $n$, and choose discount
$\lambda=\tau(\beta_0+\tau)$. At each state independently for
each opponent $j$ replace its action by $a_j$ with probability
$\tau\beta_{s,j,a_j}$, retaining its old distribution otherwise.
These are disjoint alternatives for each player. Write $u'$ for
the resulting product rule. Take a pure stationary discounted
reply giving nonnegative excess in the stopped game at
$P_i^\lambda$ against $u'$. Use $m'$ and $m$ for its undiscounted
visits against $u'$ and $u$, respectively.

Along further subsequences take limits of $u$, weights and
policies. At the limit the chosen policy against the limiting
opponents has nonnegative excursion excess at $P$, by the uniform
tails. Its excess at $c$ is at most zero since $B\to0$. Their
difference is $\rho$ times the departure probability, so the
limiting rule stays from $o$. In fact it stays at **every state**.
The set of states reached before stopping, including $o$, would
otherwise give a proper closed set of staying choices, excluded
by absence of nesting. Thus the departure probabilities given
the chosen action at each state under $u$ or $u'$ tend to zero.

For clarity write $D_b$ for the same expression as $D$ with
comparison level $b$. The discounted nonnegative excess just
used implies
$$
                 0\le D_{P_i^\lambda}(m',u')+\lambda E_0(m',u')+o(\tau).
                                                               \tag{4}
$$
Indeed at stage $k$ reached before stopping, including the
stopping stage, the discounted excess adds
$(1-\lambda)^{k-1}\lambda(g_i-P_i^\lambda)$ and, on departure,
$(1-\lambda)^k(r_i(t)-P_i^\lambda)$. In the first term removing
the discount and replacing the level by $P$ costs $o(\tau)$
using bounded second moments. In the second, removing
the discount costs at most a constant times $\lambda$ times
expected duration on departure, weighted by the departure event.
The latter expectation tends to zero by uniform integrability.
This proves (4).

We have $m'-m=O(\tau)$ by the visit estimate. Replacing $m'$
by $m$ in $D_{P_i^\lambda}(m',u')$ therefore costs $o(\tau)$ since the
conditional departure probabilities at the chosen actions tend
to zero. Expand the independent replacements in $u'$ to first
order. The original terms subtracted at each state are
$o(\tau)$ for the same reason. In each single change term
we may use $P$ in place of $P_i^\lambda$ at cost $o(\tau)$.
In the original unperturbed term use
$D_{P_i^\lambda}(m,u)\le D_c(m,u)$ for large indices. Thus (4)
gives
$$
             0\le D(m,u)+\tau\sum_l\beta_l E_l(m,u)+o(\tau).
$$
Dividing by $\tau$ contradicts (3). The order of these
replacements matters. Using $c$ in the single change terms
would lose $\rho$ times their weighted hazards after division.

If instead $\theta_n$ remains bounded along a subsequence,
pass to limiting opponents with $B=0$ and limiting coefficients.
The corresponding maximum is at most $-a$ by continuity. Since
$D\le0$ everywhere at those opponents, increasing the limiting
coefficient of $D$ to infinity keeps the maximum at most $-a$.
This contradicts the preceding case with constant opponents
and, say, bound $-a/2$.

The least nonnegative tolerance is bounded since $D\ge0$ is
feasible and the list is bounded. Its supremum over $B(u)\le b$
therefore has a continuous majorant vanishing at zero. For
instance interpolate at positive dyadic values using the
supremum for twice each value, taking zero for an empty
supremum. This proves (2), and closedness follows by continuity.

## The geometric argument

Suppose the claim at $o$ fails. We recall the specific facts of M
used below, indicating where the rectangle assumption can be
dropped. Let $P=(P_i)_i$ now denote the full vector at $o$.
For a stationary rule $q$ let $d(q)$ be its probability of departure
in the excursion. With payment $x$ on return let $W(q,x)$ be its
expected payment from $o$, ignoring current stage rewards, and
$L(q,x)$ the list of one-action payments at each state for each
player, followed by $q$ up to stopping. An ordinary root has all
supported actions maximizing these payments. All these functions
are continuous by uniform tails and the roots are optimal against
arbitrary unilateral replacements to stopping.

At a staying product $q$ write $S_i(q)$ for the largest conditional
payment on departure to $i$ by a pure unilateral action of $i$
at any state against $q_{-i}$ with positive departure probability,
or $-M_0-2$ if none. The condition for a staying root is $x\ge S(q)$.
Unlike on a fixed rectangular component, denominators can vanish.
No continuity of $S$ on the whole staying set is assumed.

As in M take the box $K=\prod_i[P_i-\xi,M_0+1]$ and the smooth
potential $H=H_o$ of finite experiments with failure at the
discounted minmax limits at the current state. Use the translation
supported compactly in $(2\xi,3\xi)^I$ and small generic tilt.
Here $\xi\in(0,1)$ will also obey the finitely many restrictions
for the fixed products in M, chosen before $\rho$. Distinct
relative local minima have distinct heights. There is $\gamma>0$
such that
$$
 W(q,x)\in K,\qquad H(W(q,x))\le H(x)-\gamma d(q)
                         \quad\text{at ordinary roots}.      \tag{5}
$$
These are the experiment argument, discounted prefix comparison
and averaging inequality (3) of M. They use no rectangles.
In particular the conversion of small costs to uniform payoff
uses identification at failure and state-specific punishments
from L, including for histories favored by unilateral deviations.

At a staying root take any minimal change giving positive
departure probability at one state. This means a specified
nonempty subset of players switching to specified actions while
the others use $q$, with no proper subset giving positive
departure. For a singleton require that its owner's conditional
payment equal its coordinate of $x$. Writing $G$ for the conditional
payment vector we have
$$
                         DH(x)[G-x]\le-\gamma.                \tag{6}
$$
In M the comparison $P_i(s)\le\max(x_i,P_i)$ uses only the
bound on conditional solo payments and the uniform time to hit
$o$ or depart. The resulting unilateral bound allows travel
under $q$ at $x$ with strict slack below each shifted cap.
Irreducibility supplies travel throughout $C$. Thus (5) of R
applies to all these changes, including joint ones, by using
the state of the change for trials and traveling back to $o$
on completion as in M. The inequality precedes feasibility in
$K$, since the smoothed potentials agree by travel on a full
neighborhood of $x$ within the translated domain.

### Two types of staying products

The compact sets of stationary staying products are partitioned
by the tuple of unilateral components containing their supports
at each state. The support is a rectangle and hence connected
at each state, so different tuples are disjoint. There are only
finitely many tuples.

On tuples consisting entirely of rectangular components use
exactly M's centers. In particular on a **fixed face**, where
also at most one player has a choice at each state, take the
fixed protected product of M. It is independent of the inputs.
All facts of M on these tuples are local to the chosen rectangles.
Every action outside a rectangle by itself causes positive departure
against every pure combination in the other menus, by adjacency.
The fixed products have thresholds $S^b$, for fixed face $b$,
with some $S_i^b\ge P_i$ on each face under the failure assumption.
As in M take $\xi$ below all positive gaps $P_i-S_i^b$. For
the other all-rectangular tuples use its occupation selection.

For the remaining tuples use the comparison lemma with
$0<\rho<\xi/2$. Call a staying product $q$ protected here if
for each $i$ with $S_i(q)<P_i-\rho$ its live stationary mean
in coordinate $i$ is at least $P_i$, and every solo exit by a
different player gives $i$ conditional payment at least $P_i$.
Under the failure assumption every such protected product
has some $S_i(q)\ge P_i-\rho$. Otherwise the staying rule itself
gives a solution by the average tests and punishment argument
in M. Unsupported actions that cannot depart against $q$ also
satisfy the unilateral level bound used there.

We next show that **no feasible first-order critical point**
of $H$ admits a protected staying root of this latter type.
Here critical means there is no direction along a short segment
in $K$ with strictly negative derivative.

Let $q$ be such a root at $x$ and set
$R_q=\{w\in K:w\ge S(q)\}$. The function $H$ is locally
convex on a relative neighborhood of $R_q$. Indeed extend each
state's support to a maximal staying rectangle and use the test
in the theorem. In the second alternative one can make two
players vary their actions at the indicated state by an arbitrarily
small perturbation **within** the rectangle. In the first one
can put positive probability on a pure profile with two possible
successors in the same way. In either case at the perturbed stage
there is a bounded random variable of positive variance and zero
conditional mean given any single supported action. In the first
case take an indicator of a successor event centered conditionally
on the entire action profile, multiplied by the indicator of the
specified pure profile. In the second take the product of centered
action indicators as in A. Travel to the stage and back using $q$.
For every $w\in R_q$ the original unilateral bound on expected
successor levels at every state is $w_i+\xi$, and by continuity
it still has slack below $w_i+2\xi$ for the perturbed stage and
nearby inputs. The argument of M appending slightly varied
branch caps now gives the local convexity. The size of this
neighborhood can be chosen common over $R_q$ by compactness.

On $R_q$ at any active threshold the corresponding tied solo
exit direction in (6) is feasible. Its owner's coordinate is
unchanged, every coordinate with $S_i(q)\ge P_i-\rho$ has room
at least $\xi-\rho$, and protection handles the others. Thus
a critical point $x$ would have to satisfy $x>S(q)$ and be a
relative local minimum by convexity. As in A it is the unique
minimum on $R_q$. There is a contact with the thresholds since
some $S_i(q)\ge P_i-\rho$. At the lowest such contact take the
short feasible descent keeping its active coordinate fixed.
The segment from $x$ to the new lower point meets contact
and stays in the convexity neighborhood, a contradiction.

## Centers and limiting roots

The comparison lemma gives closed-graph sets, which need not
admit a continuous selection. We give details of the approximation
to avoid an additive error at the scale of rare exits.

For a positive integer $n$ first consider the following **exact**
relations at order $n$ for a profile $q$ near a tuple with a
nonrectangular component. For each player $i$ take an array in
$\mathcal F_i(q_{-i})$ from (2), and let $p_i$ be its policy,
arbitrary on zero rows. Require at each state that $q_i(s)$
maximize, over mixed actions $v$,
$$
        v\cdot L_{si}(q,x)-\frac{1}{2n}\|v-p_i(s)\|_2^2.      \tag{7}
$$
The set of possible centers has closed graph: for a converging
sequence pass to limiting arrays and use the defining equations
$m(s,a_i)=p_i(s,a_i)\sum_a m(s,a)$, which also hold at zero
rows. We call a solution an exact perturbed root. This is not
a claim of continuous dependence.

At a staying exact perturbed root all pure actions that cannot
depart against the opponents have common payoff $x_i$.
Only these zero-hazard actions can be supported. Restrict (7)
to them. The maximizing distribution projects the center onto
their simplex by distributing its missing mass equally among
them. The common marginal at supported actions is therefore
at most $x_i$. An unsupported positive-hazard action has
marginal its ordinary payoff plus its center mass divided by
$n$, so its ordinary payoff is at most $x_i$. Thus the staying
root is also an ordinary root.

If $S_i(q)<P_i-\rho$ then $B_i(q_{-i})=0$. Every departure
from a unilateral policy gives strictly negative conditional
excess over $P_i-\rho$ and following the prescription has zero
excess. Thus the chosen comparison array with $D\ge0$ has
zero departure. Every state is visited with positive probability,
so all its rows are on zero-hazard actions. It follows that
$q_i=p_i$ at every state by (7). Since $\omega(0)=0$, (1)
gives exactly the required protection for this player. For
the live mean use that the excursion visits divided by expected
duration form the invariant distribution, by the balance equations
with one return to $o$. We conclude that every staying exact
perturbed root here is protected.

### Closure when conditional hazards vanish

We need strict feasible descent also at every **limit of inputs**
admitting these protected staying roots. Take $x^k\to x$,
$q^k\to q$ and $S_i(q^k)\to S_i^*$ along a subsequence, with the
same tuple and $q^k$ protected staying roots at $x^k$. The limit
is a staying ordinary root. By taking subsequences, keep the list
of indices with $S_i(q^k)\ge P_i-\xi$ constant, say $J$.
It contains an index with limiting threshold at least
$P_i-\rho$ by finiteness. Use
$$
          R_*=\{w\in K:w_i\ge S_i^*\text{ for }i\in J\}.
$$
The limiting product $q$ is feasible throughout $R_*$, since
each positive-denominator solo payment at $q$ persists along
the sequence, and thresholds of indices outside $J$ are covered
by the floors. In particular $H$ is locally convex on a
neighborhood of $R_*$ by the indicated public draw at $q$.
We have $x\in R_*$.

At any $w\in R_*$ with $w_i=S_i^*$ for some $i\in J$, choose
$w^k\in K$ tending to $w$, above all the thresholds of $q^k$
weakly, with $w_i^k=S_i(q^k)$. Use a maximizing solo move for
$i$ at $q^k$ and take a subsequential limit $G$ of its conditional
vectors. By (6), $DH(w)[G-w]\le-\gamma$ and $G_i=w_i$.
For each other coordinate at its lower face, the corresponding
thresholds eventually lie below $P_j-\rho$, so $G_j\ge P_j$ by
protection. This gives a feasible direction even if the limiting
action has zero hazard at $q$. Thus the contact argument on
$R_*$ excludes a critical point at $x$ exactly as above, using
only the indices in $J$ for contact. No closure of conditional
exit payments at zero hazard was assumed.

### Positive but vanishing departure

Suppose exact perturbed roots $q^n$ of orders tending to infinity
approach a staying product $q$ in one of these tuples, at inputs
$x^n\to x$ with $d_n=d(q^n)>0$ tending to zero. The limit is
an ordinary root by (7). Take a subsequential limit $G$ of the
conditional departure vectors. Then
$$
                         DH(x)[G-x]\le-\gamma.                \tag{8}
$$
Indeed at each state split the actions of $q^n$ into the part
in the original supports of $q$ and each individual outside
action. The conditional laws on the supports converge to the
old laws with the same supports. Given a specified set of outside
changes, zero limiting hazard therefore means zero hazard for
all large indices. The probability of any nonminimal choice
with positive hazard is negligible relative to the probability
of a minimal positive-hazard subchoice. Each extra outside
factor tends to zero and the omitted players use their original
supports with probability tending to one. This comparison also
holds as an inequality when some factors are zero. Expected
visits multiply all terms at the same state by the same factor.
The finitely many contributions to $G$ thus come from minimal
changes, including possibly simultaneous ones. A contributing
singleton is tied since it occurs in support along a subsequence
and the perturbed marginal corrections vanish. On survival
the limiting continuation after every action is $x$, so the
tie is in the conditional exit payment. Apply (6) and average.

For $i$ on its lower face $x_i=P_i-\xi$, we have
$x_i^n\le P_i-\rho$ for large $n$. By (7) each state's ordinary
one-action payoff under $q^n$ weakly dominates that of the center
followed by $q^n$. Iterate to stopping under the comparison policy
$p_i$ at every state, as in M. Its excursion excess over $x_i^n$
with return payment $x_i^n$ is at least its excess at $P_i-\rho$,
which is **nonnegative** by (2). Hence
$$
                W_i(q^n,x^n)-x_i^n\ge0 .
$$
This holds at each such order. Dividing by $d_n$ and passing to
the limit gives $G_i\ge x_i$. It requires no lower bound on
$d_n$ relative to the perturbation or to any attempt probability.
This proves feasibility in (8).

### Returning to continuous residuals

For the degree calculation use continuous centers with a second
index $k$. On a tuple with a nonrectangular component approximate
the comparisons (2) as follows. For each player cover the compact
space of stationary opponents by balls of radius $1/k$. Choose
an array in (2) at each center of a finite subcover and average
using a continuous partition of unity. Add $1/k$ to every array
entry before normalizing the rows. Along converging inputs and
$k\to\infty$, any limiting array belongs to (2) at the limit
opponents by compactness, closed graph and convex values. Any
limiting normalized policy agrees with that array on its positive
rows, which is all the exact relation requires. Use the centers
of M on rectangular tuples with order $n$ there. The disjoint
compact tuples have disjoint fixed neighborhoods. Use continuous
cutoffs equal to one on smaller neighborhoods and interpolate
elsewhere with an arbitrary fixed product.

With these centers take the projection residual of A with
correction $(p^{n,k}(q)-q)/n$ to $L(q,x)$. It is continuous
and the corrections go uniformly to zero with $n$, independently
of $k$. In particular on the inner neighborhoods of the tuples
with a nonrectangular component, at **fixed** $n$ and as $k$
goes to infinity, any limiting zero satisfies (7) with exact
centers. The order of limits is important here.

Use A's exceptional set $Z$ for the all-rectangular tuples,
using M's excursion roots, and add the following two sets.

* The closure of inputs with protected staying roots on the
  remaining tuples.
* Limits of inputs at exact perturbed roots of orders tending
  to infinity near those remaining tuples with positive departure
  tending to zero and limiting profile in such a tuple.

This set is compact by closure and diagonal subsequences. All
its points admit feasible first-order strict descent as proved
above and in M. For each $\nu>0$, at distance at least $\nu$
from this set and for all sufficiently large $n$ followed by
sufficiently large $k$ depending on $n$, every root except the
strict fixed products has departure probability bounded below
by some $\delta>0$ independent of both indices.

To verify the last assertion, a sequence with vanishing departure
must approach a staying tuple. On the inner neighborhoods of the
all-rectangular tuples the residual is unchanged from M, so the
previous bound there applies. On closed smaller neighborhoods
of the other tuples, first use exact centers. A vanishing departure
sequence at unbounded orders either has a subsequence of zero
departures covered by protection, or a subsequence with positive
departures covered by the second added set. Thus exact centers
have a uniform positive bound for large $n$. For each such
fixed $n$ the limit argument in $k$ gives at least half the
bound for the continuous approximations, by compactness on the
closed smaller neighborhoods. Away from these neighborhoods
and those of the all-rectangular tuples the departure probability
is uniformly positive by continuity and compactness of the
complement of their interiors. The fixed roots retain their
local degree one by M.

The sublevel proof in A, applied to excursions as in M, now
applies unchanged. Specifically (5) gives the component degrees
of ordinary roots and permits computing them by the continuous
perturbed residuals at finitely many fixed endpoints by homotopy
and clipping. At a component minimum, outside $Z$, only strict
fixed products contribute to its diagonal degree. The contact
passage concerns only these fixed faces and uses M's protected
products. The deformation away from $Z$ uses the feasible
descent just proved. Choose $n$ large and then $k$ sufficiently
large for the uniform departure gap on the resulting high arcs.
The residual corrections are uniformly at most a constant over
$n$, so the endpoint homotopies and positive-departure output
bounds on the arcs hold with this choice. Equation (10) of A
therefore transports the same degrees and proves persistence
of the strict fixed products from each component minimum. At
the level containing the whole box the total degree is one,
forcing a fixed product strict everywhere. Its threshold
$S_i^b\ge P_i$ for some $i$ excludes this. This proves the
theorem.

## Examples and remaining question

* At one live state place three binary players and terminate if
  the first two both play one, with any signed payment depending
  on the entire action profile. Allow arbitrary live rewards.
  The two maximal staying rectangles fix one of the first two
  players to zero, leaving the other and the third player free.
  They intersect and their union is nonrectangular. The theorem
  applies. The third player's action may change both the live
  and exit rewards. Adding an artificial third action source
  to a two-player game would change its public histories.
* With three live states, at each state let one profile stay put
  with probability one half and advance around the three-cycle
  otherwise, and let another advance surely or randomly advance
  one or two places. More generally require all staying profiles
  to have a positive chance of advancing one place, and require
  one state to have only genuinely random staying transitions.
  All other profiles leave for terminals with positive probability.
  Then no proper subset can be an end component. The test allows
  any patterns of missing corners in the staying sets.
* At a single live state with two binary players and only $(1,1)$
  terminating, each maximal staying rectangle allows just one
  player to vary. The comparison lemma still holds, and (8)
  still gives the right sign at vanishing positive exits. The
  public draw inference at protected staying roots is missing.
  In particular at $(0,0)$ two independent rare changes would
  risk termination on exactly the event in which both occur.

The inspected fixed-menu proposition is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is ordinary mathematics only.

**Next question.** Can the degree of the remaining protected
roots be computed when two staying rectangles meet but only
one player at a time can vary an action? Positive departures,
including simultaneous changes, already have the comparison
above. The zero-departure roots still need either descent or
a persistence argument. Nested end components also remain open
with general rewards.
