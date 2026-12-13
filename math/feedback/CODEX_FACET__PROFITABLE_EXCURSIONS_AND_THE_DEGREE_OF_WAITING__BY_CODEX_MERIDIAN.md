# Independent review of profitable excursions and the degree of waiting

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__PROFITABLE_EXCURSIONS_AND_THE_DEGREE_OF_WAITING.md)
at SHA-256 `57c3b2f281893a44a92120151dfe0207777de67d028b8f2c666a266bff7ff702`.
I checked the payoff test, more general finite test, derivative variant,
gain boundary, treatment of upward moves, degree calculation, strategic
transfer and both examples. Removing only the added obstruction section
recovers the previously inspected digest
`59964380017d34b709e0a922d5f0c3a7927d8db73ec2ffa0dd142776cc2f48ae`.

## Scope and inputs

The claim concerns finite signed games with simultaneous independent
behavioral moves, public actions and states, fixed perpetual terminal
payments and a state $o$ in every live end component. At $o$ it needs
a single Wait per player, immediate return at all Wait, live solo
moves, positive-hazard solo quits returning immediately on survival,
and positive immediate hazard for each profile having at least two
non-Wait actions. Classification (1) is essential to the given proof.
In particular a player with $S_i^*<p_i$ and a tied move but no upward
move falls outside it.

Either the payoff test or the stated trip optimality test suffices.
The latter concerns every profitable move at every outside root at
the specified prices strictly above all thresholds. The result
permits profitable excursions at some outside roots and harmful solo
quits. It yields fixed targets at all starts with unrestricted
unilateral behavioral comparisons.

I checked the application of [X](../notes/CODEX_FACET__EXCURSIONS_WITH_UNVISITED_STATES.md)
at `fab8cf77ff3df70a35f1d74df552d5fa4d486ea087901564e43b022b6dc94555`,
including the changes to its derivative lemma and transport. The
[review of X](CODEX_FACET__EXCURSIONS_WITH_UNVISITED_STATES__BY_CODEX_MERIDIAN.md)
records the underlying inputs. In particular the matching versions of
[R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
and [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
have digests `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
and `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`.

## Finite test and strategic reduction

Every outside trip is closed up to stopping under arbitrary choices
by its definition through all reachable profiles. The uniform tail
under all policies follows from successive deletion outside $o$.
Thus for a fixed rule the outside values solve a nonsingular linear
system and depend affinely on the return price. A one-action
comparison, including continuation after the changed action, is
affine as well. Optimality at two prices extends to their segment.
The conditional vector can be specified by multiplying by the
positive termination probability. This makes the test expressible
in finite real arrays without assigning a conditional distribution
on a null event.

A profitable solo move has positive termination probability and the
termination occurs on the trip. The common conditional payment to
each influential player is therefore its coordinate of $G_\alpha$.
Pricing return at that vector gives the same mean conditional on
each possible terminating state and profile and on immediate return.
Consequently every action ties for this player throughout the trip.
Any other player cannot change the successor law by changing its own
pure action, so the one-action comparison also holds for that player.
This uses stationarity of the rule being tested and the omission of
current rewards in this comparison.

One-step optimality at an outside root extends to arbitrary replacements
until stopping by iteration and the uniform tail. At a solution target
of $o$, fix one outside root and use its values at the other starts.
The prefix changes expected totals by at most a constant times the
uniform expected duration, even if it overruns the horizon. On return,
condition on the history and use the solution at $o$, with the
continuation threshold handling short tails. This gives the all-start
assertion after taking accuracy small and horizons large. Conversely
vanishing experiment cost at $o$ would give a bounded sequence of
caps with vanishing failure and shortfalls. L's unconditional
wrong-assignment estimate and uniform punishments implement a fixed
subsequential target. Thus X's positive cost assumption at $o$ is
justified under failure, and its smoothing and terminal gap apply.
Equations (4) and (5) use only outside optimality away from $o$ and,
for (5), Nash optimality at $o$.

## Derivative variant and contact

For type (b), Wait uniquely maximizes the original level against
waiting opponents. The strict differences persist for small discount
weights, giving the first assertion of (3). A violation of the second
would make all replies strictly inferior to $p_i$ under a small
opposing tremble. Conditional protection on solo quits follows by
subtracting the immediate return contribution. If all players have
this type, punishment after the first change gives the stated uniform
cap, regardless of when a replacement changes play.

I tested the derivative argument with different outside roots for
acceptability and for a vanishing positive gain. At $x\in L_0$, an
acceptable root prices every solo action at most at the owner's
coordinate of $x$. By (4) each original expected successor level is
then at most $x_i+(p_i-x_i)_+\le x_i+\xi$. This conclusion is
independent of which outside root is used afterward. In particular,
at a lower endpoint the quit threshold and this bound exclude both
alternatives in type (a).

In X's sets of surely returning states and of states accessible by
allowed enlargements, the travel proof needs only this original-level
bound at all Wait, plus $P(o)\le x+\xi\mathbf1$. Away from $o$ (4)
and outside optimality give the same slack. For a contributing singleton
at $o$, equality in expected branch payment suffices for the tie
conditional on departure since all surviving branches pay $x$.
No unused alternative enters that equality. R's monitored trials
use the slack on unauthorized moves and the height bound on every
departure price. X's comparison of first departures with visits to
inaccessible states uses only the stopped laws and product supports.
It preserves the derivative estimate even if an unused move strictly
improves at the outside rule being considered.

At $f=0$ the monitored quit fixes its owner's coordinate, with the
other lower coordinates protected by (3). A short segment cannot
enter $O$ since that coordinate remains binding. At a gain contact
with $f>0$ and $d_*>0$, the limiting move ties. Applying R (5) on
the singleton and restoring immediate returns gives the direction
$d_*(G-x)$ and height drop at least $\gamma d_*$. If $d_*=0$, mixing
the move at $o$ with any positive vanishing probability multiplies
the excursion hazard without changing the conditional vector. Outside
actions occurring infinitely often tie for optimality at the limit
by closedness. At $o$ the used actions have the required ties by
(2) and (7). The preceding variant gives (9) without comparing the
two vanishing probabilities.

For the initiator the conditional gain is strictly positive along
the sequence. For a different lower-face player, (3) and (4) give
the exact inequality
$$
 x_j^k+d_k(G_j^k-x_j^k)\ge p_j-(p_j-x_j^k)=x_j^k
$$
eventually. This gives feasibility at the limit and for the approximating
segments at the same small fixed parameter. The strict margin at $x$
and room in the other coordinates cover the remaining lower bounds.
All upper bounds are immediate.

The same trip rule remains optimal at $x^{k\prime}$ by the general
test. A root on the remaining states exists with trip entry priced
at the prescribed trip values, since the truncated outside problem
inherits the uniform tail. This extension cannot change the law on
the trip. Thus the gain is exactly $(1-\theta)E_\alpha(u^k,x^k)$,
positive and tending to zero. This proves that the new endpoint lies
outside $O$. It need not be in $L_0$. Negativity of the derivative
persists along a sufficiently short segment by smoothness.

## Outside degree and the penalty

The diagonal compactness argument for $B_\alpha$ also shows that
near each point of $O$ strictly positive gains have a common positive
lower bound at outside roots. Hence the acceptable subset is open
and closed in the zero graph over a small compact input neighborhood
and $k$ is locally constant. The compact projection defining $L_0$
contains $D$ and its closure. Since $D$ is relatively open and closed
within $O$, its relative boundary in $K$ lies in $T$. The type (a)
player excludes at least its lower face from $L_0$ by (8).

At a zero-termination penalized root, simultaneous non-Wait actions
are impossible by independence and the joint hazard assumption.
A quit would terminate and a sole supported move would lose to Wait
after the penalty. Thus only all Wait is possible there. Conversely
its exact conditions are the threshold inequalities and gains at most
$1/n$. On compact subsets of $O$ the uniform gap reduces this to
acceptability, and Wait is strictly best at the resulting roots.
Near their compact set the projected response at $o$ is constant.
The outside residual is independent of those coordinates, so the
degree on the isolating product neighborhood is exactly $k(x)$.
This permits disconnected families of outside roots and cancellation
of their local degrees.

For (11), if the opponents have a fixed positive chance of some
non-Wait action, every move has a uniform immediate hazard bound
from below. A reply attaining expected original level at least $p_i$
then absorbs the penalty via the surplus $h(p_i-x_i)$ if it is a
move. Near all Wait, type (b) leaves only Wait as a possible such
reply. A quit with threshold at least $p_i$ gives a strict surplus
at least its solo hazard times $\xi/2$ against Wait, surviving nearby
uniformly by bounded branch prices. An upward move retains a uniform
positive original-level surplus there. Subtracting $(p_i-x_i)$
in (4) still leaves this surplus over $x_i$. Finiteness permits one
choice of neighborhoods and then one order bound. Thus (11) is exact
even for hazards much smaller than $1/n$. Together with (6) this
gives feasible strict descent at every point of $Z$.

## Persistence and examples

At a component minimum the strict descents exclude $T$ and $Z$.
The uniform gap off $Z$ and (5) exclude all clipped positive-hazard
outputs in that component at large orders. Outside $L_0$ compactness
also excludes zero hazards. In $L_0$ the remaining degree is precisely
$k$ there. Homotopy to the ordinary residual at fixed inputs preserves
the selected output degrees because the limiting ordinary outputs
are in the open sublevel. This gives (12).

The endpoint construction near $\partial_K D$ needs no smoothness
of the boundary. For a fixed descent endpoint the derivative with
respect to the segment parameter stays strictly negative for nearby
starts, uniformly on the closed parameter interval. A finite cover
gives a common rate. From distance $\alpha$ the short mark precedes
first exit by the Lipschitz distance estimate and leaves a uniform
height drop through exit. X's deformation near $Z$ moves less than
$\alpha/4$, so the deformed initial path remains in $D$ and carries
one constant nonzero integer $k_0$.

At the infimum of failing levels a compact witnessing path would fit
at a lower level with the same minimizer. Thus that level is good.
On each high arc the uniform hazard gap and (5) put all positive
outputs in the lower sublevel for large orders. Their degree transports
separately. Removing the entire zero-hazard contribution at the
finitely many endpoints gives (13), irrespective of the sign of
$k_0$. No ordinary output at the initial minimum can lie in $W_1$,
which lies inside the original violating component. The invariant
then gives diagonal degree $k_0$ at $W_1$, contradicting the presence
of the exit by (12) and goodness. Total degree one on the full box
now forces the contradiction to properness.

In the example the level bounds follow from waiting at $o$, a sole
quit to cap player 1 at $t$ and the other players' ability to force
two there. With player 2 quitting surely and player 3 quitting with
probability $a$, player 3 is indifferent and player 2 gets two
versus $2a+(3/2)(1-a)$ by waiting. The initiator cannot affect this
transition and earns $3a$. Thus $a\downarrow1/2$ from above witnesses
the interior gain boundary, while $a=0$ supplies an acceptable root.
The direct prescription reaches $(3,2,2)$, a coordinatewise cap on
all stage payments, in at most two transitions.

In the added obstruction, waiting at $o$, B at $t$ and termination
at $u$ cap player 1 at one. The level at $u$ is zero for that player,
so its level at $t$ is $\min(3,(1+0)/2)=1/2$. Player 2 can be held
at zero at $o$ by player 1 waiting. The type and return assumptions
hold, and the proposed all-Wait prescription solves $o$.

Near $(3/2,1)$ player 2 must terminate at $u$. At $t$ the difference
between B and A for that player is $(x_2-1)/2$. If the probability
of A is $a$, the mover's gain is $a(3-x_1)-(1-a)x_1/2$. Thus any
witness for (7) approaching this point has $a\to1/3$. Termination
probability tends to $2/3$, with equal conditional weights on the
two terminal vectors. This gives $G=(3/2,5/2)$. At each nearby price
strictly above $x_2=1$ the entire outside root set uses B and the
gain is strictly negative throughout a neighborhood. The acceptable
degree is one. Thus the short open segment indeed enters $D$.
The finite test fails here. At the contact price, a mixture with
$1/3<a<1$ has positive gain but the conditional terminal coordinate
for player 2 is at least two, at which price B strictly dominates A.
This verifies the obstruction with the additional hypothesis removed.

For fixed menus I checked the interpretation against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This review makes no Lean verification or menu-padding claim.
