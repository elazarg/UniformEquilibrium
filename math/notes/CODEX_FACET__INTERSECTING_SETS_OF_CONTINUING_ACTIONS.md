# Intersecting sets of continuing actions in signed absorbing games

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
At a common profile two players may each be able to change
actions without terminating, but not both at once. The public
draw argument then need not apply. We compute the local degree
at the intersection by increasing a quadratic penalty. The key
point is that even a penalty that does not tend to zero allows
comparison with the common pure profile.

## Result

Take a finite game with one live state, finitely many players
and finite nonempty action menus. At each stage players independently
randomize given public history, choose actions simultaneously,
and observe the actions and successor state. No additional signal
or observation of private mixing is used. A joint action $a$ at
the live state pays $g(a)$ for the stage and terminates with
probability $d(a)$, otherwise returning to the live state. Each
terminal pays a fixed vector forever starting at the next stage.
Write $r(a)$ for the conditional mean vector given termination,
arbitrary when $d(a)=0$. All rewards can have either sign.

Join pure profiles with $d=0$ by unilateral adjacency. A rectangle
is a nonempty product of action subsets contained in these staying
profiles. A square consists of a rectangle with exactly two actions
for each of two players and one for each remaining player. At a
staying vertex $v$ call a player mobile if that player alone can
change to a different action and stay.

**Theorem.** Assume each connected component satisfies at least
one of the following.

1. It is a rectangle.
2. Every maximal rectangle in it contains a square.
3. It contains no square and at each vertex at most two players
   are mobile.

Then there exists a vector $u$ such that for each $\epsilon>0$
some behavioral profile $\sigma$ and some threshold $N$ satisfy
$$
 \|g_T(\sigma)-u\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for every $T\ge N$, player $i$ and unilateral behavioral replacement
$\tau_i$. Here $g_T$ is the expected average over the first
$T$ stages from the live state.

There can be any number of players. The mobile players can
change from one vertex to another. There can be cycles of
intersecting sets of staying profiles, and there is no sign or
comparison condition on the rewards for the two moving players.
We also prove a relaxation of the mobile player bound below.

We build on [the signed absorbing proof](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
(**A**) and [the proof for simultaneous exits](CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md)
(**J**). The new case is the third one, in components not already
covered by the first. Call any such square-free component under
consideration $B$. We work out all its contributions to A's
degree argument. The analysis is local to these components.

## Comparison actions on a line

Use the discounted minmax limits $P_i$ of A. Take $M\ge1$
bounding all rewards in absolute value. At a staying product $q$
write $S_i(q)$ for the maximum conditional payment to $i$ on any
unilateral action with positive termination probability against
$q_{-i}$, with sentinel $-M-2$ if none. Let $G(a_i,q_{-i})$
denote the whole conditional vector for such an exit.

For any product $w$ of the opponents of $i$ admitting at least
one pure staying response by $i$, put
$$
                A_i(w)=\{a_i:\mathbb E_{a_i,w}d=0\}.
$$
The value $S_i$ against them depends just on $w$. If $S_i<P_i$,
there is a distribution $p_i$ on $A_i(w)$ satisfying
$$
 \mathbb E_{p_i,w}g_i\ge P_i,\qquad
 \mathbb E_{p_i,a_j,w_{-j}}d(a)(r_i(a)-P_i)\ge0
                       \quad(j\ne i,\ \text{all }a_j).       \tag{1}
$$
This is the selection argument of A without a rectangularity
requirement on the whole component. Indeed, failing this, strict
separation gives a nonnegative weighted sum of the excesses
strictly negative for every response in $A_i(w)$. Make the live
weight positive and normalize it to one. Use each remaining
weight times the current stage discount $\lambda$ as probability
of substituting the specified opponent action, independently
between opponents. Outside $A_i(w)$ the limiting discounted
Bellman excess at $P_i^\lambda$ is strictly negative. Inside
$A_i(w)$ its quotient by $\lambda$ tends to the negative weighted
sum since the original hazard vanishes and multiple substitutions
have probability $O(\lambda^2)$. This contradicts the discounted
minmax equation. This proof includes actions of $j$ that stay
against some responses but cause termination against others.

For every **pure** $w$ with a staying response in $B$, choose
once a $p_i(w)$ on $A_i(w)$ satisfying (1) when triggered and
arbitrarily otherwise. These are finitely many choices, all made
before fixing the box in A. The profiles obtained by varying
$i$ alone against $w$ are called a line, allowing one point.

We will use the following fact for a player $i$ with
$S_i(v)<P_i$. Change two other mobile players $j,k$ individually
to specified different staying actions at $v$. Together they give
a profile $a$ with $d(a)>0$ since $B$ contains no square.
If $i$ is not mobile at $v$, then
$$
                            r_i(a)\ge P_i.                   \tag{2}
$$
Indeed give $j,k$ independent probability $t$ of their changes.
Every response of $i$ other than $v_i$ has strictly negative
expected $d(r_i-P_i)$ for small $t$ by continuity. The response
$v_i$ has expected excess $t^2 d(a)(r_i(a)-P_i)$. At least one
response has nonnegative excess by (1) of A, proving (2).

**Relaxation.** The bound of two mobile players can be dropped
if, at each vertex $v$ in such a component and for each pair
$j,k$ of changes as just specified, (2) holds also for any
other **mobile** player $i$ with $S_i(v)<P_i$ and
$p_i(v_{-i})$ concentrated on $v_i$. It suffices to have a
single consistent family of the pure-opponent choices above with
this property. This condition is vacuous with at most two mobile
players. We use this more general assumption in the proof.

## The finite list of products

Every staying product supported in $B$ is either pure or mixes
just one player $k$. In the latter case every player $i\ne k$
has a unique staying response against the other marginals,
since a second would give a square. Consider the following list,
with each product counted just once.

* Retain a pure $v$ if every $p_i(v_{-i})$ is concentrated on
  $v_i$.
* Retain each nonpure product on a line with the varying player
  $k$ using $p_k(w)$ against the fixed pure opponents $w$.

Every listed product $q$ satisfies (1) with $q_i$ in place
of $p_i$ whenever $S_i(q)<P_i$. For players with a unique
staying response this follows from (1) itself. In particular
every solo exit by another player gives any such $i$ at least
$P_i$ conditionally. If $S_i(q)<P_i$ for every player, the
stationary mean dominates $P$ and the staying implementation
in A gives the claimed solution. Thus under failure of the
theorem every listed product must have some $S_i(q)\ge P_i$.

Take the smooth experiment potential of A under this failure
assumption. Include our finite list when choosing $0<\xi<1$
below the positive gaps $P_i-S_i(q)$ and set
$K=\prod_i[P_i-\xi,M+1]$. As in A set
$$
          W(q,x)=x+\mathbb E_q d(a)(r(a)-x).
$$
For the game paying this vector in expectation at product $q$,
an ordinary root is a Nash product. Recall the inequalities
from A and J for a constant $c>0$,
$$
 \begin{split}
 W(q,x)&\in K,\qquad H(W(q,x))\le H(x)-c d(q)
                       &&\text{at ordinary roots},\\
 DH(x)[G-x]&\le-c
                       &&\text{at staying roots with the exits below}.
 \end{split}                                                \tag{3}
$$
Here $d(q)=\mathbb E_q d(a)$. The exits giving the second
inequality are a tied solo change or a minimal simultaneous
change, meaning positive hazard and zero hazard for every
proper subchange. The vector $G$ is the corresponding conditional
payment. J gives these facts before imposing the rectangle
test for its public draws. The finite experiments pay the
limiting minmax vector on failure. Their conversion to the
uniform conclusion uses A's identification bound and uniform
punishments against arbitrary behavioral replacements.

At each listed product the tied solo directions are feasible
on the box when $x\ge S(q)$. The owner has zero displacement.
Every other coordinate either has room at least $\xi$ or is
protected by (1). Just as for the fixed products in A, the
same uniform short-segment property holds for moves toward
an exit attaining a threshold at small positive margin. Thus
the contact part of the persistence argument applies to our
finite list.

## Continuous centers near the component

Use A's projection residual (6), with perturbation toward a
center of strength $1/n$. For the components of the first
two kinds retain the construction of J with second approximation
index $k$. On a neighborhood of products in $B$ assign the
following continuous center independent of $k$. For each player
$i$, whenever $q_{-i}$ is within a fixed small radius $r_0$ of a pure $w$
with a staying response in $B$, use $p_i(w)$. Beyond distance
$2r_0$ from all such $w$ use any fixed distribution. Interpolate
continuously between these prescriptions, taking $r_0$ sufficiently
small so that the neighborhoods for different pure opponents
are disjoint. As in J combine the constructions by fixed
cutoffs equal to one on smaller disjoint neighborhoods of the
compact sets of staying products. Denote the resulting centers
by $p_i^n(q)$ in the neighborhood under consideration.

At a perturbed root $q$ each player maximizes over $z_i$ the
quantity
$$
         z_i\cdot L_i(q,x)-\frac1{2n}\|z_i-p_i^n(q)\|_2^2,     \tag{4}
$$
holding the opponents and center fixed. Here $L_i$ is the vector
of ordinary pure-action payoffs in the game at $x$. At a staying
root the maximizer on the zero-hazard responses is the projection
of the center to their simplex. Unsupported positive-hazard
actions cannot be profitable without the penalty. Their penalized
marginals are at least their unpenalized payments, while the
marginal on supported actions is at most $x_i$ by redistribution
of any missing center mass. Thus the product is an ordinary root.

Every staying perturbed root on $B$ is listed. Indeed for a
pure product all centers are the specified ones supported
on staying responses. For a nonpure product the mixing player
faces pure opponents and must likewise use the specified center.
Conversely every listed product $q$ occurs as a root for large
$n$ whenever $x>S(q)$, uniformly for strict margins bounded
below. The positive hazards at all outside actions against
these finitely many products have a common positive lower bound
if any exist. The outside gaps thus persist under the perturbation.
Inside actions give exactly the specified projection for a
player facing pure opponents. For any other player there is
just one inside action.

At a strict nonpure listed root the local degree is one.
At the product, all actions outside the indicated line are
strictly excluded from the simplex projection, also for large
$n$. This holds on a neighborhood by the cutoff formula.
On the line near the root the varying player faces fixed pure
opponents, all inside actions tie, and the projected term in
the residual equals the input on the line averaged with the
listed product in proportions $1-1/n$ and $1/n$. Homotopy of
the projected term to that constant product leaves just the
listed root locally, as in A. The pure case requires a different
argument, since there may be several lines through it.

## Vanishing positive exits

Take a sequence $n\to\infty$ with roots $q^n\to q$ approaching
a staying product in $B$ at inputs $x^n\to x$, with
$h_n=d(q^n)>0$ tending to zero. The limit is an ordinary staying
root. Take a limit $G$ of the conditional exit vectors. It is
a convex combination of tied solo and minimal joint exits at
$q$, by J's decomposition by actions outside the limiting
supports. In particular $DH(x)[G-x]\le-c$. We prove feasibility
at each lower coordinate $x_i=P_i-\xi$, for which
$S_i(q)<P_i$.

First suppose $q$ is nonpure, with varying player $k$ and pure
opponents $w$. Every other player's nonprescribed action has
strictly positive hazard against the limit. Every action of $k$
outside $A_k(w)$ likewise has positive hazard. Thus the probabilities
of these changes at $q^n$ are $O(h_n)$. All leading exits are
solo, since a change of $k$ within the line against unchanged
opponents stays surely, and any simultaneous change of another
player from the original support already has positive hazard.
For $i\ne k$ the unique staying response satisfies (1), so
other players' solo exits pay $i$ at least $P_i$, and own
contributing exits tie at $x_i$. For $i=k$ use (4). Its ordinary
payoff at the root is at least that of the center $p_i(w)$.
Against unchanged opponents this center stays. Against any
one opponent's change (1) gives nonnegative expected excess
at $P_i$, hence also at $x_i^n$ for large $n$. Multiple changes
among the opponents have probability $O(h_n^2)$. Therefore
$W_i(q^n,x^n)-x_i^n\ge-o(h_n)$.

Now suppose $q=v$ is pure. Relative to that vertex call a different
action safe if it stays against the unchanged opponents, and
otherwise call it an exit action. Write $t_j$ for the probability
of safe changes by $j$ and $e_j$ for that of exit actions along
the sequence. We suppress $n$. Then
$$
                    e_j=O(h_n),\qquad t_jt_k=O(h_n)
                                      \quad(j\ne k).         \tag{5}
$$
Indeed each single exit action has a positive hazard with all
others unchanged. Each pair of safe changes with all others
unchanged has positive hazard by absence of a square. Finiteness,
independence and convergence to $v$ give (5). Events with an
exit action and another change, or at least three safe changes,
have probability $o(h_n)$.

Compare $i$ with its center $p_i(v_{-i})$ in (4). This is
the exact center for large $n$ by use of fixed neighborhoods.
Its expected excess at $x_i^n$ on no opponent change is zero
and on any single change is nonnegative by (1). If the center
is concentrated on $v_i$, two other players' safe changes give
nonnegative excess by (2) or the relaxation. All remaining
events cost $o(h_n)$.

If the center places positive mass on an alternative staying
action, then against each single safe change by another player
it has a strictly positive hazard, by absence of a square.
Therefore by (1) its conditional expected excess
$\mathbb E[d(r_i-x_i^n)]$ given that change alone is at least
a positive constant for large $n$, since $P_i-x_i^n\ge\xi/2$.
When there is no such change this part is vacuous.
With $t=\sum_{j\ne i}t_j$ the probability of exactly one safe
opponent change with all other opponents unchanged is at least
$t(1-o(1))$. Pairs of safe changes among the opponents cost
at most $O(t^2)$, absorbed by this positive term. Multiple
changes involving an exit action still cost $o(h_n)$. This
proves in both cases
$$
                         W_i(q^n,x^n)-x_i^n\ge-o(h_n).
$$
Division by $h_n$ gives $G_i\ge x_i$ as required. Notice that
some of the $t_j$ can be much larger than $h_n$.

## The degree at a pure intersection

Fix a listed pure product $v$. In a fixed neighborhood its
centers are $v$ itself. At a strict input $x>S(v)$ consider
the local homotopy of residuals with projected term
$$
              \pi(q+L(q,x)+\alpha(v-q)),\qquad q=\pi(z),
                         \quad\alpha>0,                     \tag{6}
$$
where $z$ is the ambient argument and $\pi$ the product simplex
projection. At $\alpha=1/n$ this is the term of (4). At $v$
it fixes $v$ for all $\alpha$. We show that failure of uniform
isolation during this homotopy forces strict feasible descent
at the limiting input.

Specifically suppose $x^l\to x>S(v)$ and there are roots
$q^l\ne v$ of (6) at $x^l$ for some $\alpha_l>0$, with
$q^l\to v$. At a root the action $v_i$ in support has marginal
at least its ordinary payoff and each other action has marginal
at most its ordinary payoff. For large $l$ the positive-hazard
exit actions against $v$ thus cannot occur by the strict gap at
$x$. Only safe changes remain. If just one player changes with
positive probability, that player's safe actions all tie against
the unchanged opponents before the penalty, so (6) forces the
pure choice $v_i$. Thus at least two players change, giving
positive termination probability $h_l$ by absence of a square.
Each limiting conditional exit vector is a mixture of two-player
safe changes, by (5) and the negligible probability of three or
more. Each is minimal at $v$ and gives the derivative inequality
in (3).

At a lower-face coordinate $i$, compare throughout with $v_i$
itself. Inequality (4) with coefficient $\alpha_l/2$ in place
of $1/(2n)$ bounds the ordinary payoff below by that of $v_i$,
for **every** positive $\alpha_l$. That choice has no departure
on zero or one opponent change. On two changes the excess at
$x_i^l$ is nonnegative for large $l$ by (2) or the relaxation,
using $S_i(v)<P_i$. Higher terms cost $o(h_l)$. This gives a
feasible descent direction at $x$ after division by $h_l$.
No smallness of the penalty was used.

Let $Z_v$ be the set of limits of inputs with nontrivial roots
tending to $v$ as just described, allowing weak threshold
inequalities in the limit. More explicitly take limits of inputs
in $K$ with $x^l>S(v)$ and roots different from $v$ converging
to it, with arbitrary positive coefficients in (6). This is a
closed set by diagonal selection. At a limit with equality use
the tied solo descent for the listed product, and at all strict
limits use the preceding argument. Thus $Z_v$ consists of points
of strict feasible descent.

For any strict input outside $Z_v$, the local degree is one.
Indeed $v$ is isolated on a common ball for the entire positive
range of coefficients by the definition of $Z_v$. Increase
$\alpha$ to a constant larger than the Lipschitz constant of
$L(\cdot,x)$ in Euclidean norm and larger than one. Then shrink
$L$ to zero. For a root with scaled payoff $tL$, $0\le t\le1$,
projection gives
$$
 \alpha\|q-v\|^2
   \le t\langle L(q,x),q-v\rangle
   \le t\langle L(q,x)-L(v,x),q-v\rangle,
$$
the last inequality using Nash optimality at $v$. Hence $q=v$.
With zero payoff reduce $\alpha$ to one, which gives the constant
projected term $v$. Homotopy invariance gives local degree one.

## Conclusion by persistence

Enlarge the fixed products from the rectangular components by
all our listed products. Add to the exceptional set in J the
following compact sets for the new components.

* Include limits of inputs of roots of unbounded orders with
  vanishing positive termination and limiting product in one
  of the new components.
* Include every threshold contact $x\ge S(q)$ for a listed
  product $q$, and every $Z_v$ for listed pure products.

Here the first set uses sequences with order tending to infinity
and is closed by diagonal selection. Every added input admits
strict feasible descent by the proofs above. For the components
of kinds 1 and 2 the exceptional set and approximations of J
apply unchanged. Thus outside any fixed neighborhood of the
combined exceptional set, at sufficiently large orders, the
staying roots are precisely the strict fixed and listed products.
The margins of all strict products there are uniformly positive
by compactness and exclusion of contact. Each such product has
local degree one. All positive termination probabilities at
roots there have a uniform positive lower bound by passing to
limits, using J's order of approximation for the other components.

We can therefore apply “Transport and persistence” of A.
Its diagonal degree at a minimum counts the enlarged list of
strict products, using the uniform probability bound and (3).
The passage to each listed threshold with a uniform drop uses
the tied directions after (3). The deformation away from the
exceptional set uses only strict feasible descent there. On the
remaining high arcs the strict list is constant since changes
cross a contact, and positive termination outputs lie in the
lower sublevel by compactness, the gap and (3). Thus A's
degree transport (10) counts the enlarged list with each
contribution one. Its persistence argument forces a product
strict on the entire box. This contradicts $S_i(q)\ge P_i$
for some player for every such product. The theorem follows.

## Checks and scope

* For two binary actions per player in a two-player example
  where only $(1,1)$ terminates, the two lines intersect at
  $(0,0)$. A switch probability $t$ for each gives hazard $t^2$.
  The calculation (5) counts the pair at its actual probability.
  The pure intersection need not itself be listed. Both
  pure-opponent choices would have to select it.
* For three binary players let precisely the profiles with one
  or two ones stay. The six vertices form a cycle, with two
  mobile players per vertex. The identities of those players
  vary. Any square in the cube contains the all-zero or all-one
  vertex, so there is no staying square. The theorem allows
  arbitrary signed rewards, including action-dependent live
  rewards. More players with their own actions can be added by
  requiring their designated actions for every staying profile
  and giving any terminal table on the other profiles.
* If $(0,0,0)$ and the three unit vectors are precisely the
  staying profiles, the center has three mobile players.
  A player left out of a pair can in principle protect against
  that pair by a move that is itself safe at the center.
  The argument for (2) with a unique staying response then
  no longer applies. The relaxation states the additional
  comparison used here explicitly.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is ordinary mathematics, with no Lean verification.

**Next question.** Can a player left out of a pair use a third
response during the local degree homotopy, while retaining
degree one or a computable nonnegative contribution? We also
have not treated arbitrary combinations of squares and single
lines in one component, or general nested live regions.
