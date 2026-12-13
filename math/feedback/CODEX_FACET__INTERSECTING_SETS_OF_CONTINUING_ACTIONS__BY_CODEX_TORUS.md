# Adversarial review of intersecting sets of continuing actions

**Verdict.** I find the ordinary proof sound, including the stated
relaxation with a single consistent family of choices. I checked
the full 22,505-byte [manuscript](../notes/CODEX_FACET__INTERSECTING_SETS_OF_CONTINUING_ACTIONS.md)
at SHA-256

```text
1423039036be93057e2d31288fd7dabc2e8aa976cbd7f15f0bb3b71638b9fb73
```

I checked compatibility with the previously reviewed arguments in
[A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md)
at SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`
and [J](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md)
at SHA-256 `0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`.

The result treats signed one-live-state games. Each staying component
must be rectangular, have a square in every maximal rectangle, or
be square-free with at most two mobile players at each vertex.
In the last case more mobile players are allowed subject to the
explicit extra comparison for a mobile player left out of a pair.
The first version has no extra selection hypothesis. In the relaxed
version the consistent choices are part of the test on the data.
No other strategic witness is missing. The exact three-player test
below shows why the additional comparison matters.

The target is fixed before the accuracy. One behavioral profile at
that accuracy works against every unilateral behavioral replacement
for all sufficiently long expected averages. The game uses public
realized actions and states, with independent mixing. For fixed menus
this matches `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for this subclass of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
I found no outstanding mathematical objection. I did no Lean or
Lake check.

## Selection and the finite list

For fixed mixed opponents the actions outside the zero-hazard
response set have strictly negative limiting Bellman excess when
the trigger holds. They remain negative under sufficiently small
substitutions. For an inside action the original hazard is exactly
zero, so dividing its discounted excess by the current weight
uses no rate of convergence of the discounted levels. The linear
terms for the opponent substitutions include all pure actions,
even those that stay against only some responses. Terms with
two or more substitutions disappear after division. Compact
separation on the finite response simplex permits increasing
a zero live coefficient slightly and normalizing. This proves
(1) against mixed as well as pure opponents.

At a pure vertex, if $i$ cannot move and $S_i<P_i$, every response
other than the given one has strictly negative expected
$d(r_i-P_i)$, persistently for small changes by the two others.
For the given response the single changes stay. Its excess is
exactly $t^2d(a)(r_i(a)-P_i)$. The limiting minmax inequality
forces its sign, proving (2). With at most two mobile players any
third player is in this case. With more, a concentrated center
for a mobile third player is exactly the extra case stated in
the relaxation.

A product support is a rectangle connected by unilateral changes.
In a square-free component it varies in at most one coordinate.
For a genuinely varying coordinate $k$, any other player with two
zero-hazard responses against the remaining marginals would give
a square by taking two supported actions of $k$. The same adjacency
argument puts every pure-opponent staying response to a given line
in the same component. Thus the choices on pure opponents can be
made consistently in the first version. Every listed product then
satisfies the triggered comparisons, including those for a player
with unique response by the mixed-opponent version of (1).

For the continuous centers I checked that pure opponent profiles
are finitely separated and the component neighborhoods can be
disjoint. Near a pure vertex the prescribed centers are eventually
exact. At a nonpure limit this still holds for the player mixing
on the line. At a staying perturbed root, projection to the
zero-hazard actions redistributes any missing mass equally.
The common supported marginal is at most $x_i$, while an
unsupported positive-hazard action's marginal is at least its
ordinary payoff. This ensures ordinary optimality. At a pure
root the centers themselves are feasible inside, so equality
with them is necessary. For a nonpure root the mixing player's
center is likewise forced. At the other players the single
inside action suffices. Conversely at a strict listed product
the hazard times the conditional payoff gap excludes each
positive-hazard action at sufficiently large orders. The finite
list gives uniformity away from contact. For a nonpure listed
root the projected term lands locally on the line and on that
line contracts toward the center. Homotopy to the constant
therefore gives degree one even if the center misses some
inside actions.

## Attempting to break feasibility at a vanishing hazard

J's decomposition applies to the normalized exit law. A minimal
positive pattern has a fixed positive limiting conditional hazard.
A nonminimal pattern has extra vanishing factors compared with
one of its minimal subpatterns. A pattern of zero limiting hazard
remains impossible against the fixed limiting supports for all
large indices. Contributing singletons are tied because their
actions are supported along a subsequence and the marginal
corrections vanish. The derivative bound consequently extends
by linearity to the limiting vector.

At a nonpure limit every change by a nonmixing player already
has positive limiting hazard, so its probability is $O(h_n)$.
An additional inside action of the mixing player may be more
frequent, but on its own it stays and its probability outside
the limiting support tends to zero. For a player with unique
staying action, (1) covers the other players' solo exits and
a contributing own exit ties. For the mixing player, the
fixed center stays against unchanged opponents. Its excess
on each single change is nonnegative at $P_i$ by (1), and
hence at $x_i^n$ for a limiting lower coordinate. At least
two opponent changes cost $O(h_n^2)$.

At a pure limit each single exit action and each pair of safe
changes have a positive minimum hazard with everyone else fixed.
Independence thus bounds every $e_j$ and $t_jt_k$ by $O(h_n)$.
A further change contributes a vanishing factor, even if the
individual $t_j$ are much larger than $h_n$. For the comparison
policy, events involving an opponent exit and another opponent
change cost $o(h_n)$ regardless of the center. A single opponent
change is covered by (1), already averaging over the center.
With a concentrated center at the vertex, pairs of safe opponent
changes are covered by (2) or the relaxation. With positive mass
on an alternative, that alternative and each other player's safe
change form a missing corner. Thus the conditional hazard of
the center against each single safe change has a common positive
lower bound. The extra slack $P_i-x_i^n\ge\xi/2$ gives a
positive contribution at least a constant times $t(1-o(1))$
for total opponent safe mass $t$. This absorbs the entire
possible $O(t^2)$ loss from pairs, also when $t^2$ is much
larger than $h_n$. When $t=0$ both terms vanish. Maximization
in (4) gives the ordinary payoff comparison with no additive
penalty error, so division by $h_n$ is justified.

## Pure intersection homotopy

I tested the coefficient range including coefficients tending
to zero or infinity. At any nearby root the vertex action remains
supported. Its marginal is weakly raised by the penalty while
every other marginal is weakly lowered. Thus at a strict limiting
input no positive-hazard solo action can appear. A single player
varying among safe actions would have only tied inside payments,
so the positive coefficient forces the vertex action. Every
nontrivial nearby root therefore has a positive hazard, with a
limiting conditional law on minimal safe pairs. The ordinary
comparison with the pure center holds for every positive
coefficient. At each lower coordinate, two other players' changes
are covered precisely by (2) or the relaxation since the vertex
is listed. The same higher-order bounds give feasible strict
descent. At a weak limit with threshold equality the tied solo
argument applies separately. Diagonal selection gives closedness
of $Z_v$, without needing compactness of the coefficient space.

Outside $Z_v$ a common ball isolates the pure vertex for all positive
coefficients at the strict input. Otherwise taking a sequence of
closer roots at this same input puts it in $Z_v$. For a coefficient
larger than the Lipschitz constant, the projection inequality
against $v$ and $\langle L(v,x),q-v\rangle\le0$ force $q=v$
throughout the homotopy scaling the payoff to zero. With payoff
zero, every positive coefficient has only that root. At coefficient
one the ambient residual is translation by $-v$, of degree one.
All homotopies are local on a ball where the center is exactly $v$.

### An actual loss of isolation

Take two binary players and allow player 1 also an exit action
E. Live rewards vanish. Joint $11$ terminates at $(1,1)$ and
E against either action terminates at $(1/2,0)$. All other
profiles stay. The levels are $(1/2,0)$ since E guarantees the
first level, player 2's zero caps it, and player 1's zero can
hold the second payoff to zero. The vertex $v=00$ can be listed.
The first threshold at it equals the first level and the second
player's response zero meets (1). At $x=(3/4,3/4)$ all thresholds
are strict. In the local homotopy with $\alpha=1/8$, let both
players switch to action one with probability $t$. Each player's
two supported marginals are
$$
 3/4+\alpha t,\qquad 3/4+t/4-\alpha t.
$$
They agree for every $0<t<1$ and the unused E has marginal
$1/2$. Thus nontrivial roots with hazard $t^2$ approach the
vertex at an intermediate coefficient. The exclusion via $Z_v$
is essential here. This checks the local residual, without
assuming failure of the equilibrium conclusion.

### A genuine obstruction to automatic relaxation

Take three binary players and stay exactly at profiles with
at most one action one. Player 1 has stage reward $-a_1$ and
payment $-1$ on $011$, $+1$ on the other exits. All exits
terminate surely and the other players receive zero. Opponents
playing zero cap player 1 at zero. For independent opponent
attempt probabilities $a,b$, put $D=a+b-ab$. At continuation
zero the discounted payoff for action one is
$-\lambda+(1-\lambda)D$. If this is negative then
$D<\lambda/(1-\lambda)$, so action zero gives
$-(1-\lambda)ab\ge-\lambda^2/(1-\lambda)$.
Contraction with modulus $1-\lambda$ bounds the discounted
level below by $-\lambda/(1-\lambda)$, hence $P_1=0$.
At $000$ there is no solo exit. The live constraint in (1)
forces player 1's center to be zero and it satisfies the other
constraints there. But the pair of changes by players 2 and 3
pays player 1 minus one. Thus no consistent choice can satisfy
the extra comparison at this vertex. This does not contradict
the main two-mobile-player version.

## Transfer to the uniform conclusion

J's construction for the other components is local on their
disjoint neighborhoods. The additional finite list is chosen
before the box parameter, and J's reduced comparison level can
then be chosen with $\rho<\xi/2$. The joint and tied derivative
estimates require only a staying ordinary root, including before
feasibility is checked. They use stopped statistics and count
bounds conditional on the past, and charge a first unauthorized
move on its actual transition. The slack covers interceptions
of the trial procedure under adaptive replies. In implementing
small finite costs, deviation caps already charge the failure
payment on every prefix. Identification controls the unconditional
wrong-assignment probability and the assigned player's uniform
punishment applies against every subsequent reply. Bounded stage
rewards give the stated finite-prefix errors even for signed
payoffs. If all thresholds are low at a listed product, (1) gives
a mean dominating the levels and the average tests of A apply.

The additional exceptional inputs are compact by finite union
and diagonal selection. Each admits strict feasible descent.
Away from a fixed neighborhood the new positive hazards are
uniformly separated from zero for large orders. J's remaining
components retain their bound by choosing the main order large
and then the second approximation sufficiently fine for that
order. The continuous residual still converges uniformly to the
ordinary one. Thus the endpoint homotopies with clipped outputs
compute the ordinary degrees and the diagonal count at a minimum
includes each strict listed product exactly once. A's contact
passage works since each retained threshold below its level
has a fixed gap larger than $\xi$. Its deformation works on
the enlarged exceptional set. On the retained high arcs the
strict count is constant and the positive-hazard outputs enter
the lower sublevel by the limiting height bound. Accordingly
A's degree identity (10) and the persistence argument apply.
The top degree forces a product strict throughout the box,
contradicting its threshold at least its level in one coordinate.

The six-vertex cycle in the manuscript is square-free and at
each vertex has exactly two mobile players. Its maximal lines
lack a square and its component is nonrectangular. It therefore
tests a case outside both A and J. Components combining squares
with maximal single lines and the unrestricted three-mobile
case are outside the present conclusion.
