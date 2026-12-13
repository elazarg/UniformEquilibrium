# Independent review of common maximizers with arbitrary staying profiles

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md)
at SHA-256 `8643c41c53d0a23528186ad51e29bfd7f09990bc5633b4e743dd46c48718835d`.
I checked the whole argument, including travel outside $D$, the
discounted comparison, the order of the three approximations, the
exceptional set, the degree transport and both examples. I used these
previously reviewed proofs and checked the indicated applications.

* [H0](../notes/CODEX_FACET__TRAVEL_TO_COMMON_MAXIMIZERS.md),
  `0d8afcfda2ce53ebb3966fa33beed934078be4f453cfc65fc73799cc346c741b`,
  for balanced occupations, separation and the common truncation.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for scalar levels, identification, punishments and staying play.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  and [C](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`,
  for finite experiment costs, smoothing, travel and monitored trials.
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for genericity, slice convexity, the component and contact arguments.
* [J](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md),
  `0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`,
  for the comparison method, support splitting and continuous centers.
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
  for the degree and persistence proof.

## Scope

This theorem concerns finite signed games with simultaneous independent
behavioral choices and public realized states and actions. Each live
state must be able to reach each common maximizing state via surely
live products meeting the unilateral successor-level bounds at each
positive slack. The common maximizing set must be nonempty. The
argument permits arbitrary nesting and imposes no further restriction
on staying profiles or rates of discounted convergence.

One fixed live target precedes accuracy. One profile and threshold
per accuracy cover all live starts, all longer expected finite averages
and all unilateral behavioral replacements. Terminal starts have their
fixed payments. The fixed-menu declarations inspected were
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. I did not run Lean. General
games may lack a common maximizer or the required travel at these prices.

## Failure and the two cost inequalities

The eligible products form a compact family. A balanced finite
occupation dominating $p$ splits into stationary class means supported
on $D$ exactly as in H0. L's implementation travels to those classes
and back to a fixed reference in $D$, using monitored blocks, summable
trip timeouts and identification. At a supported alarm all live levels
are at most $p$. At an unsupported move use the conditional bound before
observing the other actions and successor. The usual strict separation
and small perturbation to positive reward weights therefore give (1)
under failure, with the empty family imposing no inequality.

For each target in $D$, at every other live state one can choose a
permitted product having positive chance of decreasing graph distance.
This gives geometric hitting tails under prescription for each fixed
slack. A deviator need never arrive. At a first unsupported move stop
on the transition and use actual successor levels, including terminal
payments. A timeout pays at most $p$. A bounded experiment at the
target already has cap at least $p$ by maximizing conditional successor
levels until its stop. Prepending travel therefore costs at most one
travel tolerance in the cap, and prescribed timeout effects can be
made negligible. In a sequence of vanishing costs the caps stay bounded
since every prescribed shortfall is nonnegative and vanishes. L's
wrong-assignment probability is at most $2(|I|-1)\sqrt\alpha$ for
failure mass $\alpha$. Uniform punishment at the actual successor and
a horizon threshold absorbing the bounded prefix and short punishment
tails produce the required common conclusion along a subsequence.
This proves the common positive cost bound on $D$.

With translated caps $x+h$, slack is strict since $x_i\ge p_i-\xi$
and $h_i>2\xi$. Travel both ways between members of $D$ gives equality
of costs there at these caps. Convolution and the small tilt give the
common smooth function and terminal gap. F's genericity arguments
apply to this one box. The lower bound on $W_i$ at a Nash product
follows by replacing each live successor level in the limiting
Bellman bound by $x_i$, losing at most $\xi$. For the first part of
(2), on every live branch travel back and append the experiment at
$x+h$. The unilateral cap is at most $W_i+h_i$ and real branches cost
the translation shortfall as in C. For the second part, R only needs
returns to the trial state after survival, including after the last
trial. Here there is no intermediate live exit from $S$. The trial
product has unilateral successor bound $x_i+\xi$ and the return trips
can have bound $p_i+\eta$ with $\eta<\xi/2$. Attempts perturb the first
bound by a vanishing amount. The singleton equality and the minimality
of joint changes are exactly R's monitoring hypotheses. The derivative
estimate holds before testing feasibility of the direction in $K$.

## Discount selection and the comparison set

At the minimum $y$ a positive partial occurs only at a lower endpoint.
There $\min(x_i,c_i)\ge y_i$. Thus (2) at $y$ gives (3) for the
original gradient, and adding $\nu$ to all its entries costs at most
a constant times $\nu$ uniformly in the conditional means. With these
strictly positive weights fixed, $E\to0$ and $E$ dominates a positive
multiple of $\delta$. The loss of order $\sqrt E$ in any one low
coordinate dominates all possible gains of order $E$ and the potential
term of order $\delta$. The selected state belongs to $D$ and its gap
over every outside state divided by $\delta$ diverges.

At that state the floor leaves $v_i$ unchanged. Raising live successors
in the discounted equation gives $D^i_{v_i}+F_i\ge0$ for some reply
against each product. Also $v_i>c_i$ eventually. Expanding (4) with
$b'_ik_i=\delta\ell_i+O(\delta^2)$ gives exactly the sign of the
subtracted $B$ gap in (5). On a limit in $D$ use eligibility. With
positive limiting probability outside $D$ the gap divided by $\delta$
dominates the bounded bracket. The uniform error here is $o(\delta)$
although individual live adjustments can be much larger than $\delta$.

In (6) the reply simplex maps affinely to the vector of inequalities.
If it misses the indicated orthant with tolerance $\epsilon$, strict
separation gives nonnegative coefficients. The weights on the $E$'s
have positive sum because $\max T_i\ge0$. With no opponents the
extra inequalities are vacuous. After normalization one may add
$(\max T_i+1/j)^{-1/2}$ to the $T_i$ coefficient at sequence index
$j$, losing at most $o(1)$. The independent replacement calculation
then has no-change mass $1-\tau+O(\tau^2)$, singles of mass $\tau$
times their weights up to $O(\tau^2)$, and multiple changes of
mass $O(\tau^2)$. On no change $D^i_{v_i}\le D^i_{c_i}$ and on
singles $F_i=o(1)$ and $v_i\to p_i$. This gives the claimed upper
bound contradicting separation, uniformly over the chosen reply.
The resulting tolerance tends to zero at zero and has a continuous
majorant by dyadic interpolation with neighboring upper bounds.
The feasible values are compact convex with closed graph at each
fixed discount.

## Staying limits and the hazard comparison

At fixed order the limiting score on zero-hazard actions is zero.
Projection of the center onto their simplex distributes missing mass
equally, so supported marginals are nonpositive while positive-hazard
actions have marginal at least their ordinary excess. The limit is
Nash. When $S_i<c_i$ the center itself lies on the zero-hazard simplex
and equals the prescription. Then $B_i=0$ and the other inequalities
in (6) give protection.

If all thresholds are strictly below the floors, each action off
$A_i$ has strictly negative limiting marginal and eventually drops
out of support. Projecting the center onto $A_i$ transfers mass only
from strictly worse to strictly better $T_i$ entries. This projection
minimizes the penalty there, so optimality gives the first inequality
of (10). Each individual action in $A_i$ eventually has hazard below
$1/n$, which is why (7) gives the exact price $\min(x_i^\delta,c_i)$
throughout this simplex. The second inequality then has the correct
sign, with no error depending on the comparison action's hazard.

In this case $Q\le p$ and the product is Nash throughout $K$. Thus
(5) and (10) force positive hazard and a strictly positive weighted
terminal excess. For each pattern of changes outside the limiting
supports the remaining conditional marginals converge with unchanged
supports. A pattern having zero limiting hazard has zero hazard
eventually. Any nonminimal positive pattern has mass negligible
compared with a minimal subpattern, since its extra factors vanish
and each omitted player uses the limiting support with probability
approaching one. This is an inequality even if some factors vanish
exactly. Single changes cannot contribute by the support restriction
to $A_i$. Consequently every limiting conditional mean is a convex
combination of joint minimal exits from this Nash product at $y$.
Equation (3) excludes the positive excess after division by hazard.
This proves (9), including the possibility of equality.

On a fixed face the possible chooser has fixed opponents. Below
$c_j$ its projected comparisons retain $T_j\ge0$ and outside mass
tends to zero, giving protection in the limit. Every other player
has a unique staying action. A harmful solo change by an opponent
would make this action's $D^i_{p_i}$ negative upon a small independent
perturbation, leaving all other actions strictly negative too if
$S_i<c_i$. This contradicts the limiting Bellman bound at the selected
state. If (9) failed, all nonchoosers would have only the inside action
available to attain $T_i\ge0$ eventually against the projected choices.
The products stay, so all $F_i\ge0$, contradicting (5). These choices
can be fixed on the finitely many faces before the order is chosen.

## Exceptional inputs

Fixed contacts have feasible descent by a maximizing tied solo move,
since every other lower-endpoint player has threshold strictly below
$c_i$ and is protected. On a variable rectangular component two
centered indicators give the conditional zero-mean draw of A. With
a mobile lower-endpoint player one uses that player's indicator
on the slice fixing that coordinate as in F. In each construction the
small perturbation retains the slack in the successor bounds, and the
return trip can use the branch cap from every actual live successor.
A critical point is then a local minimum by convexity, using the strict
endpoint partial in the slice case.

If all lower-endpoint players are immobile, independently perturbing
all movers of a minimal joint change gives the unique staying action
of a nonmover exactly the conditional terminal mean of the full change.
The same $D^i_{p_i}$ contradiction as above rules out harm below $p_i$.
A joint mover is necessarily mobile. Hence at a critical point which
is not a local minimum all minimal joint and tied solo exits are
excluded. A new solo hazard at a nearby staying product would require
a minimal joint change from the original supports. This gives openness
of the Nash subset. Connectedness, closedness and the vertex argument
of F imply rectangularity. Thus all critical points with variable
staying products are strict local minima.

At a limit of the protected products in the second part of $Z_*$,
the nonempty active list follows from (9). The limiting product is
Nash throughout the smaller box by taking approximating prices above
the approximating thresholds. At contact one can impose equality in
the chosen coordinate, even for a limiting threshold equal to its
floor. The tied solo directions have a uniform negative derivative,
fix that coordinate and obey all other lower bounds in the limit by
protection. This remains valid if the hazards disappear. F's path
lemma requires descent in the original box fixing one active coordinate.
It permits crossing another threshold by stopping the deformed path
at first contact. Its hypotheses therefore hold throughout this box.

For positive hazards tending to zero after the fixed-order limits,
the support calculation now permits solo changes. Every contributing
solo action is tied by convergence of the marginal conditions. Thus
(2) gives the derivative bound after averaging. On a lower face the
fixed-order limiting score on variable components is the ordinary
excess and the center has nonnegative excess there. On fixed faces
the mass of outside actions is $O(h)$ by the least positive pure
hazard, with multiple changes of mass $o(h)$. Against single opposing
changes the center is protected for the chooser since its opponents
are fixed. For a nonchooser use immobility at the limiting Nash
product. This gives the required lower bound $-o(h)$ for the center
and then the prescription. Dividing by $h$ proves feasibility.
Diagonal extraction gives closedness of this third exceptional set.

## Approximation order and persistence

Take $k\to\infty$ first at fixed $n,\delta$. Compactness, convexity
and closed graph give the exact relations on the inner neighborhoods.
The complement of their interiors has hazard bounded away from zero
when nonempty. Next take $\delta\to0$ at fixed $n$. Away from $Z_*$
a staying limit can only be a strict fixed product. Nearby the
projection takes values in its face, and on the face it is exactly
$(1-1/n)q+u/n$. This isolates the root even if the center is on the
boundary and gives local degree one by contraction to the center.
The fixed-face formula is independent of both inner indices. Thus
no positive hazard collapses there at this step. Finally a vanishing
sequence of positive hazards among fixed-order limits as $n$ grows
would be in the third exceptional set. Compactness transfers a reduced
positive gap back to all sufficiently large $n$, then sufficiently
small $\delta$ depending on $n$, then sufficiently large $k$ depending
on both. Arbitrary simultaneous limits would not justify (10).

The ambient residual has total degree one by boundedness of the
projected term. Ordinary output selections are relatively open and
closed on the compact graph over each path, by (2). Uniformly small
residual corrections and clipping give the same transport along the
endpoint homotopies. A component minimum lies inside its open sublevel
component and outside $Z_*$. The positive gap makes every perturbed
positive-hazard output strictly lower there for sufficiently high
orders. This proves (11).

For the passage at small margin, indices with thresholds strictly
below the floor can be omitted as active indices by finiteness. At
equality with the floor the chosen exit fixes that coordinate at
contact. All other coordinates have either protection or a fixed gap
to the floor. Thus A's uniform marked passage applies. Its deformation
at $Z_*$ also applies by compact feasible descent. A witness at the
infimum of bad levels would fit in a lower open sublevel, preserving
the component minimum, so the infimum is good. The marked path and
deformation keep the lost product strict up to the mark. The contact
beyond it lies in the mark's lower component. On each high arc the
strict set is constant and the clipped positive-hazard outputs are in
the lower sublevel by the choice of level gap. Transport subtracts
exactly the local degrees of that arc's strict products. The size
may differ between arcs. With loops erased the entry into the next
component starts at zero and remains zero on all earlier arcs. Thus
its diagonal equals the size on the incoming arc. Goodness and (11)
identify the entire strict set at that endpoint, forcing persistence
through the final component and contradicting contact. Total degree
above the maximum now contradicts (9).

As a check on the scaling, take independent attempt probabilities
$\beta,\beta^2$ with termination only at a joint attempt. The
prescribed hazard is $\beta^3$ while an unconditional attempt by
the second player has hazard $\beta$. A fixed price error on that
reply could grow like $\beta^{-2}$ after normalization. The pure
score truncation removes it before mixing, just as in the equal-rate
example. The opposed rankings in [P](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
also satisfy the present hypotheses despite the missing corners.
I found no additional strategic premise in the stated subclass.
