# Uniform equilibrium in nonnegative recursive games

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We address the arbitrary nesting case left by
[the reduction to deterministic games](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
called **R** below. We use its finite experiments, smoothing and
monitored exit inequality. The new part is a degree argument with a
different sublevel component at each state. The induction has to
exclude smaller sets of states that could sustain play indefinitely.
A player who controls a transition can mix between two continuations
when they give that player the same payment. Applying this at the
infimum of that player's coordinate on a component excludes the
smaller set.

## Statement

Take any finite stochastic game with finitely many players, states
and nonempty action menus. At a live state the stage reward is zero
and the next state has any specified distribution given the state
and joint action. Each terminal pays a fixed nonnegative vector
forever. The states and realized simultaneous actions are public.
Players randomize independently given the history. No further
signals or observation of mixed actions are assumed.

**Theorem.** There are vectors $v(s)$ such that for each
$\epsilon>0$ there are a behavioral profile $\sigma$ and a threshold
$N$ satisfying
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for every starting state $s$, player $i$, unilateral behavioral
replacement $\tau_i$ and $T\ge N$. Here $g_T$ denotes the expected
average reward in the first $T$ stages. The assertion includes
arbitrary nesting of end components.

The cases of no players or no live states are immediate. A
counterexample would, by the last section of R, yield a game with
the following properties.

* All live rewards are zero. At each live state a nonempty rectangle
  of pure profiles leads to live states deterministically. At most one
  player has a choice on this rectangle. All other profiles lead to
  terminals with strictly positive payments.
* **No live state individually admits a uniform equilibrium payoff.**

Here we use the single-state conclusion of the argument in R. To be
explicit, start with an original counterexample with a minimum number
of live states. None of its live states is individually solvable,
by the terminal replacement argument in R. In the reduced games
there, suppose for $k$ arbitrarily close to $\xi$ from above there
were even one solvable live state. Take a sequence with the same such
state by finiteness. The arguments under “Survival in the reduced
game”, “Pulling the caps back” and “Why almost all cuts cannot lead
back to $D$” use just the profiles starting at that state. Survival
bounded away from zero at fixed $k$ would give a zero solution at
some original live state. Vanishing survival along the chosen
approximations would give the final positive regret contradiction.
Thus we can fix one reduced game as stated. From now on all
quantities, including the smoothing parameter, are chosen afresh in
this deterministic game.

## Potentials and components

Let $M\ge1$ bound all payments. Let $P_i(s)$ be the infimum over
opponents of the supremum over player $i$'s replies of the expected
terminal reward, with zero for infinite survival. At a terminal $z$
use $P(z)=r(z)$, its payment. As in R, a finite public experiment
either arrives at a terminal or stops in failure at a live state,
paying $P$ there. Write $A_s(v)$ for the infimum of
$$
 \Pr(\mathrm{failure})+\sum_i(v_i-\mathbb E R_i)
$$
over such experiments with every unilateral reply payment at most
the corresponding $v_i$. Here $R_i$ denotes the terminal or failure
payment and the cost uses prescribed play. Each experiment has a
deterministic finite bound. Immediate failure is allowed. By R,
arbitrarily small costs at even one state give the desired payoff
there, using identification on failure and passage to a convergent
subsequence. Thus the costs at **all** live states are bounded below
by one positive constant.

Use the boxes $K_s=\prod_i[P_i(s)-\xi,M+1]$ at live states, for
$0<\xi<1$, and the smooth potentials
$$
 H_s(x)=\mathbb E_h A_s(x+h)+b\cdot x,\qquad
 H_z(r(z))=\mathbb E_h\sum_i h_i+b\cdot r(z)
$$
with a common smooth translation density compactly supported in
$(2\xi,3\xi)^I$. As in R take $\xi$ then the strictly positive
coefficients $b_i$ small enough that every live minimum strictly
exceeds all terminal heights. We impose this genericity condition.

> Any two relative local minima of equal height, at the same or
> different live states, have identical coordinates.

Indeed take the minima over intersections of the boxes with closed
rational boxes, omitting empty intersections. As functions of $b$
these minima and their pairwise minima are Lipschitz. At common
differentiability points all attaining vectors for each such minimum
equal its gradient, by the supporting affine functions. Rademacher's
theorem handles the countable list. Every relative local minimum
occurs as one of these minima. No local minimum has a coordinate
above $M$, since lowering such a coordinate a little keeps the cap
redundant and strictly decreases cost and tilt.

For a real number $l$ a component at $s$ means a connected component
of $\{x\in K_s:H_s(x)<l\}$, with its level specified when needed.
Components are relatively open and path connected by local path
connectedness, and relatively closed in the open sublevel. The
minimum on a component's compact closure belongs to the component,
is a relative local minimum and is unique by genericity.

Here are the properties of R that we use. Give every successor $t$
a promise $u_t\in K_t$ at live states and $u_t=r(t)$ at terminals.
For any Nash product of the one-stage game paying $u_t$ on transition
to $t$, the output $w$ at $s$ satisfies
$$
 w\in K_s,\qquad H_s(w)\le\mathbb E H_t(u_t).                  \tag{1}
$$
This is (2) of R. The lower box bound uses the option to punish a
replacing player from the successor. The inequality appends
experiments at $u_t+h$ on the live branches, pricing terminal
branches with the same shift for the cost calculation.

For a set $B$ of live states and a common $x\in\bigcap_{s\in B} K_s$,
call a product usable if it stays in $B$ and each pure unilateral
change by $i$ gives
$$
                  \mathbb E P_i(t)\le x_i+3\xi/2.             \tag{2}
$$
If the union of usable transitions connects $B$ strongly, all
$H_s(x)$ there agree by travel. At such a product at $s$, a pure
solo move by $i$ leaving $B$ with positive probability and giving
conditional mean $G$ of the outside promises on departure with
$G_i=x_i$ satisfies
$$
 DH_s(x)[G-x]\le
   \mathbb E[H_t(u_t)\mid\mathrm{departure}]-H_s(x).           \tag{3}
$$
We use this on feasible short segments. These are the travel
argument and (5) of R. Travel truncates attempts to reach a chosen
state, failing on timeout or an unsupported action. The right side
of (2) leaves room under every translated cap. The derivative uses
many trials with one rare solo action and a check on the other
players' empirical actions, allowing arbitrary adaptive replies.

## Restricting the live graph

Fix a nonempty set $C$ of live states. Its **internal** profiles
at $s\in C$ are all those leading to states in $C$. Assume these
are nonempty at each state and their edges connect $C$ strongly.
They form a rectangle $Q_s$, since only one player can have a
choice among live profiles. We also write $Q_s$ for its product
face of mixed actions. A controller is that player when a choice
among live profiles exists. Any other profile at $s$ exits $C$.
Give every reachable outside live state $t$ a fixed promise $u_t$
strictly above its lower faces, and terminals their actual payments.
Write $e$ for the maximum outside height over reachable destinations.
There is some exit, since otherwise zero is a solution throughout
$C$. There is even a unilateral exit from some internal pure
profile, by the rectangle description.

Let $S_i$ be the largest payment to $i$ on a unilateral exit
from an internal pure profile anywhere in $C$, using $-M-2$ when
none exists. Put
$$
 K=\bigcap_{s\in C}K_s,\quad
 f(x)=\min_i(x_i-S_i),\qquad R_C=\{x\in K:f(x)\ge0\}.
$$
With common internal promise $x$, every product of every $Q_s$ is
a Nash product on $R_C$. At $f(x)>0$ outside actions are strictly
inferior against all these products. The internal products are
usable there and on $R_C$, since replacement of successor promises
by $P$ costs at most $\xi$. In particular write $H(x)$ for the
common height there.

Every nonsentinel $S_i$ strictly exceeds the lower endpoint of
$K$ in its coordinate. Indeed play a fixed internal rule until
departure and then punish $i$. All conditional exit levels for a
unilateral replacement are at most $S_i+\xi-\delta$ for some
$\delta>0$ by strict room at live destinations and the terminal
convention. Infinite survival gives zero. Thus $P_i(s)$ is at most
$\max(0,S_i+\xi-\delta)$ on $C$, and $S_i>-\xi$.
With no solo exit $P_i$ vanishes throughout $C$. Consequently any
point of any $K_s$ with $s\in C$ and $f\ge0$ belongs to $K$.
A uniformly short segment from $R_C$ toward any outside promise
stays in $K$. The strict slack in (2) also gives equality of the
heights just beyond $R_C$ within $K$.

For a tuple $U=(U_s)_{s\in C}$ of components at one level $l>e$,
assign arbitrary inputs $x_t\in U_t$ to the internal successors.
For any component $V$ at $s$ at this level, let $D_s(U,V)$ be
the degree of the one-stage Nash products at $s$ with output in $V$.
These integers have the following properties.

* All outputs lie in the sublevel by (1). The degree is independent
  of the chosen inputs since they can be joined by paths in the
  respective components.
* At common input $x$ with $f(x)>0$ the internal face at $s$ has
  degree one, output $x$, and is isolated from all other roots.
  On compact sets of such inputs the exit probabilities of the
  other roots have a uniform positive lower bound.

For precision use the residual $w-\pi(\pi(w)+L(\pi(w)))$ at each
state, with $\pi$ Euclidean projection onto the product of action
simplexes and $L$ the vector of pure-action payoffs against the
opponents. The zeros are exactly the Nash products by projection
optimality. Total degree on a large ball is one by shrinking the
projected term to zero. On an internal face with strict outside
gaps, the projected term maps a neighborhood into that face, by
the strict cutoff for outside actions in simplex projection.
Homotoping it there to a constant of the face keeps all zeros in
the face. This proves the local degree and the uniform isolation
by compactness. A relatively open and closed selection of the
compact zero graph over a path has constant degree along that path.
At each parameter enclose the selected and remaining zeros in
disjoint open sets with disjoint closures inside the ball. By
compactness the same separation works nearby, so excision and
homotopy invariance apply. Membership of the output in $V$ is such
a selection, since $V$ is open and closed in the sublevel.

## Two facts about smaller sets of states

### Finding a set at the highest minimum

Suppose a tuple $W$ at level $l$ satisfies
$$
   D_s(W,W_s)\ne0,\qquad \min_{W_s}H_s>e
                      \quad(s\in C).                         \tag{4}
$$
Let $m$ be the largest of these minima and $D$ the states attaining
it. All their minimizers are the same $z$. Give the states of
$D$ promise $z$. At all states $t\in C\setminus D$ choose promises
$u_t\in W_t$ with heights strictly below $m$ and strictly above
their lower faces. This is possible by relative openness and
continuity. Keep the original assignments outside $C$.

At each $s\in D$ take **all** one-stage Nash products with output
in $W_s$. There is at least one by (4). By (1) they stay in $D$
surely and pay $z$. At any such product each unilateral action
leaving $D$ with positive probability gives its mover a conditional
mean at most $z_i$ on leaving. By fixing one such product at each
state of $D$ and punishing after departure, we obtain
$$
          P_i(s)\le \max(0,z_i+\xi-\delta)\quad(s\in D)
$$
for some $\delta>0$, by the same argument as for $S_i$. Hence if
$z_i=P_i(s)-\xi$ anywhere in $D$ then $z_i=-\xi$. In particular
all directions toward averages of assigned outside promises are
feasible for short times at $z$ throughout $D$.

Take a sink strongly connected component $B$ of the union of these
Nash transitions on $D$. The selected products there are usable
on $B$ at $z$, and permit travel. At any of them no unilateral
exit from $D$ can tie. Otherwise it would be a tied solo exit
from $B$, possibly with additional destinations in $D\setminus B$
paying $z$. Its conditional outside height would be strictly below
$m$, so (3) would contradict local minimality.

At $s\in B$ the selected products fill the whole face of products
leading surely to $D$. Indeed that face is obtained by retaining
the controller's choices leading to $D$ and fixing the other
actions, or is a single point. On the face the output is $z$,
so the selected subset is closed. It is also open. An action
outside the indicated menus leads outside $D$ surely against any
product in the face, and the strict inequalities for those actions
persist. The remaining actions all tie. Connectedness proves the
assertion. Thus no live edge from $B$ leads to $D\setminus B$,
by the sink property. In particular these faces are precisely
the internal faces for $B$.

We have proved that $B$ has the required strongly connected
internal graph, that all its reachable outside heights are strictly
less than its common minimum $m$, and that $z$ satisfies **strictly**
all the thresholds for $B$ with these outside assignments. Its
components are the original $W_s$ for $s\in B$.

### Mixing two routes

Here is the issue with a proper $B$. Suppose that for this $B$
all the $W_s$ in $B$ coincide as sets of vectors, say with $V$,
and that throughout $V$ all thresholds for $B$ hold strictly.
Suppose further that some $x$ belongs to **all** the $W_t$ for
$t\in C$. Then $B=C$.

Indeed if $B$ is proper there is an internal edge of $C$ from
some $s\in B$ to $t\in C\setminus B$. It is a unilateral change
by the controller $i$ from a profile leading to some $d\in B$.
As just shown, $t\notin D$. The fixed $u_t\in W_t$ counts in
the threshold $S_i^B$ for $B$. Set
$$
                   a=\inf_{w\in V} w_i .
$$
We have $u_{t,i}\le S_i^B\le a<x_i$. The last inequality follows
from relative openness at $x$ and strict room over the lower
endpoint since $S_i^B$ is nonsentinel. Along a path in $W_t$
from $u_t$ to $x$, choose $v$ with $v_i=a$, allowing the first
endpoint. Choose $w\in\overline V$ with $w_i=a$. Then
$H_d(w)\le l$ and $H_t(v)<l$.

At $s$ let $i$ choose the route to $t$ with probability $p$ and
the specified route to $d$ otherwise. Use the fixed actions for
the other players. For all sufficiently small $p>0$,
$$
 H_s((1-p)w+p v)\le (1-p)H_d(w)+pH_t(v).                    \tag{5}
$$
To see this, append experiments at $w+h$ and $v+h$ respectively
on the two prescribed actions. Any unsupported move ends the
experiment with $P$ at the actual successor. The two supported
actions give $i$ the same cap. Against the pure internal profile
every unsupported move of any player $j$ has expected payment at
most $w_j+\xi$, since all thresholds for $B$ hold weakly at $w$.
This includes other internal choices of $i$. Changing to the
mixture costs $O(p)$ in these bounds, uniformly over actions.
Thus all such payments are bounded by
$(1-p)w_j+p v_j+h_j$ for small $p$, using $h_j>2\xi$.
The unshifted mixture belongs to $K_s$ for small $p$. Indeed all
coordinates with nonsentinel thresholds for $B$ have strict room
above the lower endpoint, and in sentinel coordinates the lower
endpoint is $-\xi$ and $v_j\ge-\xi$. Taking infima, integrating
and adding the tilt proves (5).

The short open segment in (5) has height below $l$. To see
that it lies in **the same component** $V$, approximate $w$
by $w^n\in V$. For a fixed sufficiently small $p>0$ the points
$(1-p)w^n+p v$ need not enjoy indifference. Instead choose
$v^n\in W_t$ near $v$ with $v_i^n=w_i^n$. This is possible by
relative openness, since $w_i^n\ge a$ and $a<M+1$.
The bounds above are uniform along these sequences. The whole
segment from $w^n$ to $(1-p)w^n+p v^n$ has height below $l$
for large $n$, by (5) applied with the matched pair. Its endpoint
belongs to $V$. Relative closedness within the sublevel puts
$(1-p)w+p v$ in $V$ too. Its $i$ coordinate is $a$, strictly
above the lower endpoint of $K_s$. This contradicts relative
openness and the definition of $a$. The proof of the assertion
uses only the controller's own independent mixing.

## Persistence of the strict inequalities

**Lemma.** With $C$, outside assignments and $e$ as above, let
$U$ be a tuple of components at a common level $l>e$. Suppose
their minima have the same height $m>e$, hence a common minimizer
$z$, and $f(z)>0$. Then all $U_s$ coincide as sets of vectors
and $f>0$ throughout them.

We prove the lemma by induction on $|C|$, allowing all outside
assignments satisfying the stated strict room condition. Assume
it for smaller sets. For this fixed $C$ and these assignments,
the preceding two facts give the following implication at any
level where the lemma already holds for this $C$.

> If (4) holds and the components $W_s$ have a point in common,
> they coincide and $f>0$ throughout.

In fact apply the first fact to obtain $B$. If proper, the
induction hypothesis applies there with the indicated fixed
outside assignments, which contradicts the second fact.
If $B=C$, the first fact gives the hypotheses of the lemma
at this level for the original assignments. This reasoning
also covers $|C|=1$, when a proper $B$ cannot occur.

### Moving from small positive margin to contact

Fix a lower bound $m_0>e$ on the minima in the lemma for this
$C$. We give uniform constants for all tuples with this bound.
At points $x\in R_C$ of height at least $m_0$ and with
$x_i=S_i$, take an exit attaining $S_i$, with vector $G^i$.
Inequality (3) gives
$$
                 DH(x)[G^i-x]\le e-m_0<0.                    \tag{6}
$$
Here one can take the derivative of the potential at the state
of the move. All potentials agree locally within $K$ by travel,
and the direction is feasible. The list of witnesses is finite.

There exist $\eta,\gamma>0$ with the following properties.

1. No common local minimum as in the lemma with $m\ge m_0$
   has $0\le f\le\eta$.
2. From a common point $x$ of such a tuple with $f(x)=\eta$
   one can go to $f=0$ in $R_C$, marking a point along the way.
   Through the mark $f\ge\eta/2$ and $H\le H(x)$. From the
   mark to contact $H\le H(x)-\gamma$.

Indeed by compactness, continuity and (6) there are $c,u_0>0$
such that at height at least $m_0$ and sufficiently small
nonnegative $f(x)$ a minimizing index $i$ is nonsentinel and
along $x+u(G^i-x)$ the potential at its witnessing state
has derivative at most $-c$ for $0\le u\le u_0<1$.
The segment stays in $K$. Interpret the assertions vacuously
if the region is empty. Take $D_0,L\ge1$ bounding the direction
norms and Lipschitz constants in sup norm. Choose $\eta$ in this
range with $L\eta<cu_0/2$. Mark at
$u_1=\min(u_0/2,\eta/(2D_0))$, and continue until first contact
or $u_0$. If still strictly inside at $u_0$, lower coordinate $i$
alone to $S_i$, costing at most $L\eta$ since $G_i^i=S_i$.
This gives the assertions with $\gamma=cu_1$. Along this path
all the heights agree, and the initial derivative alone excludes
the local minima in the first assertion.

### Transport between tuples

Call a level bad if it violates the lemma for this $C$ with
$m\ge m_0$. A violation always gives a path in some $U_s$
from $z$ to $f=0$. Indeed, until first contact $f>0$ implies
membership in $K$ and equality of all heights by travel.
Thus the path lies in every $U_t$ up to and including contact.
If no such path exists, this argument puts every $U_s$ inside
every other component and proves strictness.

Suppose there are bad levels and let $l_*$ be their infimum.
The level $l_*$ is good. Otherwise the compact path just found
would fit in a strictly lower sublevel, where the components
containing $z$ retain their minima and violate the lemma.
On the compact part of $K$ with $f\ge\eta/2$, all roots other
than the internal face have exit probabilities at least some
$\delta>0$ by isolation. The assertion is vacuous at states
without such roots. Choose a bad level
$$
       l_*< l < l_*+\min(\gamma,\delta(m_0-e)).
$$
Take a violating tuple $U$, with common minimum $z$. On its
path to contact stop first at $f=\eta$ and append the passage
just proved. The resulting path still lies in all $U_s$. The
part from the mark to contact has height below $l_*$. It also
follows that $H(z)<l_*$ since $z$ minimizes in these components.
Let $W^0$ be the tuple of components at level $l_*$ containing
$z$. By goodness they coincide and have $f>0$ throughout.

Consider just the path from $z$ through the mark, so
$f\ge\eta/2$. Every noninternal root at every state along it
has output of height below $l_*$ by (1), since its height is
at most $H(x)-\delta(m_0-e)$ at input $x$. This is the point
where the single internal face simplifies the argument. We may
transport the degree of the other roots along **the entire path**,
even where the input has high potential. No subdivision at
intermediate components is needed.

Let $W^1$ be the tuple at level $l_*$ containing the mark.
Each $W_s^1\subseteq U_s$ contains the rest of the passage,
including the contact. Thus $W_s^1\ne W_s^0$ for **every** $s$.
For each $s$ transport the degree of noninternal roots with
output in $W_s^1$. This is an open and closed selection by the
uniform isolation and the strict bound on output heights. At
$z$ its degree is zero since no such root exists. Positive exit
mass there forces height strictly below the minimum in $U_s$.
At the mark the excluded internal face has degree one and output
in $W_s^1$. Hence
$$
                        D_s(W^1,W_s^1)=1
                             \quad(s\in C).
$$
The minima in $W^1$ are at least $m_0$. Apply the implication
at the start of the induction at the good level $l_*$, with
the mark as common point. In the case $B=C$ the lower bound
$m_0$ permits exactly this use of goodness. We conclude $f>0$
throughout the components of $W^1$, contradicting contact.

This excludes all bad levels. Since the lower bound $m_0>e$
could be chosen to be the common minimum in any proposed
violation, it proves the lemma for $C$ and finishes the induction.

## Conclusion

Apply the highest-minimum argument first with all live states
as the ambient set, all terminals as outside assignments and
a level above all box heights. The argument in that subsection
does not require a strongly connected ambient graph or even an
internal profile at every state. Indeed the only use of (4)
is to obtain a Nash product with output in the specified
component at each maximizing state. Here every one-stage game
has total degree one and its outputs lie in the box. The strict
height separation follows from the choice of smoothing parameters.
If there are no reachable terminals all payoffs vanish and the
result is immediate.

The resulting nonempty set $B$ has strongly connected internal
rectangles, each component is its entire box, and the common
minimizer satisfies all its strict inequalities. By the lemma
they must hold on every box in $B$. Some unilateral exit exists
as observed above. Its owner's nonsentinel threshold exceeds
even the largest lower endpoint in that coordinate on $B$,
contradicting strictness on the boxes. This proves the theorem.

## Checks and scope

* At a state with a choice between staying put and going to another
  state, a first-return argument from the other state could wait
  forever. The proof uses no upper bound on that return time. The
  two choices give exactly the two branches in (5) if the self-loop
  remains in a smaller set and the other edge leaves it.
* The controlled mixture need not give other players equal branch
  payoffs. What matters is that they have a single internal action
  at the mixing state. A unilateral change by any of them is publicly
  outside the support. Arbitrary subsequent replacements are covered
  by the appended caps. A player with two supported actions and
  unequal branch caps would invalidate this particular argument.
* If no unilateral exit is available to a given player, the proof
  uses zero as an upper bound on that player's punishment level
  throughout the internal set. This relies on the zero live rewards.
  With signed terminal payments, a solo threshold can fall below
  that bound, and the short feasible directions used in (6) can
  also fail.

The fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proof uses actual menus at each state without padding. It
uses the identification estimate through R and
[the earlier proof](CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md).
There is no Lean claim here.

**Next question.** For arbitrary signed rewards can the
[live and exit dichotomy](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
replace the lower-endpoint arguments at a minimum or a contact
where some player can do better by never leaving?
