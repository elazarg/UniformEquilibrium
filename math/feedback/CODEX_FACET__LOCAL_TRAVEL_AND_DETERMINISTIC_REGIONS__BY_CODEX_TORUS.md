# Adversarial review of local travel and deterministic regions

**Verdict.** I find the ordinary proof sound for the stated reduction.
I checked the full 32,475-byte
[manuscript](../notes/CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md)
at SHA-256

```text
812482ee3449c7d5d05e46696709a726be9ae59a361ea1d39336af4a63817b6c
```

I checked the uses of the following previously reviewed arguments.

* [W](../notes/CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md),
  SHA-256 `8643c41c53d0a23528186ad51e29bfd7f09990bc5633b4e743dd46c48718835d`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [C](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  SHA-256 `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

Failure at one start forces a live end component of unsolved states
with either variation of the original level vector or the specified
strongly connected deterministic region. In that region one connected
component of staying profiles per state must be a rectangle with at
most one player having a choice. Other components may be present.
The result applies in the given game, with no minimality requirement.
It gives existence, for instance, when levels are constant on each
live end component and all pure staying profiles have random successors.

For fixed menus I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
Each target precedes the accuracy, and the threshold covers every
longer expected average and every unilateral behavioral replacement.
The publicly observed start allows combining the finitely many
statewise profiles. I found no missing strategic input or unresolved
mathematical objection. This is ordinary mathematics. I ran no
Lean or Lake check.

## Solved states and the first sink

I tried a deviation forcing early arrival at a solved state whose
solution exceeds the punishment level. An experiment can designate
failure on that transition and use the original level even there.
The choice is public and fixed by the procedure. On a successful
arrival, resuming the fixed solution with a replacement conditioned
on the whole preceding history gives the stated $2\epsilon k+2MN$
upper error. On failure L's identification bound is unconditional
under the reply. Thus vanishing prescribed failure mass suffices
even when the deviator forces failure. The caps of vanishing-cost
experiments are bounded by the payment bound plus vanishing shortfall.
A subsequence at a fixed unsolved state would solve it. This proves
the common cost gap. The finite extra choices of success or failure
at each bounded stopping history preserve the compactness and Borel
argument of C.

LM gives $u_t\ge P(t)$ at solved states. The common tilt can meet
the finite cross-state constraints of C and the local constraints
of F simultaneously. The strict height gap outside $D$ permits
raising the other unsolved assignments off their floors. For a Nash
product at a highest minimum the one-step output belongs to $K_s$
because each assignment loses at most $\xi$ from the original level.
Appending cap $u_t+h$ on unsolved branches and assigning the solution
on the others gives the stated height average. Any mass outside $D$
would contradict the minimum. Consequently every such Nash product
stays in $D$ and has $Q\le y+\xi\mathbf1$.

The first sink has at least one qualifying product at each state by
finite Nash existence. Every supported vertex of such a product stays
in the sink since a positive transition would be a graph edge. Hence
the sink is an end component. In the constant-level case travel near
$y$ follows by selecting products on paths in this graph. Finite
choices preserve strict slack, and the common box has nonempty
interior so agreement of the smoothed heights on a relative
neighborhood gives agreement of derivatives even at a corner.
The travel timeout is rare only under prescription. Unsupported
actions use the realized level conditioned before observing the
simultaneous opponents. These are the bounds needed in R. A first
unauthorized move overrides the trial outcome even at a solved
successor. An authorized departure there has payment $u_t$ and
translation cost $\sum_i h_i$, exactly the terminal branch calculation.
Thus the monitored inequality applies to signed rewards and arbitrary
replies, including a departure on the trial of a count trigger.

## Uniformity of (4) and (5)

I tried exits with nearly all departure mass in $D\setminus T$.
A failure of (4) gives products with positive departure from $T$
and negligible departure from $D$ relative to it. By finiteness a
fixed profile contributing a fixed fraction of the former has at
least that much raw product mass along a subsequence. Replacing
any subset of its entries by entries of the limiting supports
preserves a fixed positive multiple of that mass. Each hybrid must
therefore stay in $D$. Mixing the selected entries back into the
limit product independently with small positive probabilities
preserves sure stay in $D$, restores the outward transition from
$T$, and keeps the strict $3\xi/2$ slack by continuity from
$5\xi/4$. This contradicts the first sink.

For a minimal exit at an original Nash product, all proper subsets
of switches remain in $T$. Giving each mover attempt probability
$\beta$ multiplies both departure probabilities by exactly
$\beta^{|J|}$ for mover set $J$. For small $\beta$ the trembled
product meets the tighter bound in (4). Thus the fraction of
departure mass outside $D$ is at least $1/L_0$, uniformly.
When such exits exist, let $\Delta$ be the least positive drop
from $m$ among outside assignments. Then (2) gives a bound of
$-\Delta/L_0$ for the indicated exits. On every coordinate with
$a_i>0$, $u_{t,i}-y_i\ge P_i(t)-p_i$ by the floor equality.
This proves (3) and permits the pointwise maximum in (5) before
averaging. Boundedness absorbs the small strictly positive added
weights. With no joint exits (5) is vacuous.

## Selection at the two scales

The partition into maximal sets is legitimate since for every
fixed slack the two graphs on intersecting qualifying sets remain
available in the union. A singleton with no staying profile causes
no problem. A balanced finite combination for (6) decomposes into
stationary class means by the occupation argument of W. L needs
travel only inside the part, with original levels on first
unsupported actions. Every state of the part is unsolved, giving
the separation, with positive reward weights by boundedness.
The discounts are fixed for each part before the smaller sink is
known. Each comparison at $s$ evaluates all successors at the
discounts of its own part.

For (8), if $m_\delta=\max T_i^\delta$ tends to zero then adding
$(m_\delta+\delta)^{-1/2}$ to the separating coefficient costs at
most $\sqrt{m_\delta}$ in the upper bound. The single-change
errors in replacing $T_i^\delta$ by $J_i$ are multiplied by
$\tau$, so no rate relative to $\tau$ is needed. Multiple changes
cost $O(\tau^2)$. Writing the displayed expansion as
$(1-\tau)(T_i^\delta+\tau\bar J)+\tau^2\bar J+o(\tau)$ gives
the strict contradiction. The single-player case needs only the
discounted reply. The closed convex center sets and continuous
unique maximizers yield the stated Kakutani updates.

I tested positive departures at the fixed-order limits with
probability much smaller than $1/n$. In the subsequent limit
$n\to\infty$ the product is ordinary Nash. Given a pattern of
outside actions, condition each remaining marginal on the old
support. Zero limiting hazard means exactly zero eventually by
support persistence. Each nonminimal positive pattern has mass
bounded by that of a minimal subpattern times a factor tending
to zero from the additional outside actions. The minimal
subpattern has positive limiting conditional hazard. Thus only
minimal changes contribute to a limiting conditional mean.
A contributing singleton is tied by the limiting supported
marginal equations. On the support of $a$ the fixed-order score
after the discount limit is exactly $L_i$ since $L_i\ge J_i$.
Comparison with the center gives $L_i(q_s)\ge0$ before division
by the departure probability. This contradicts (2). Finiteness
gives one sufficiently large order across the states. At that
order projection of the center onto the staying simplex yields
a nonpositive supported marginal. Every departing action has
marginal at least its ordinary $L_i$, so the selected products
are ordinary Nash.

## Second sink, protection and the sign in (13)

The second graph includes every product face enlarging the selected
supports and staying in $T$. If a minimal switch leaving $B$ stayed
in $T$, all hybrids of the specified changes with the supports
would stay in $T$ too, since proper subsets stay in $B$. Their
face would contribute the forbidden outward edge. Hence every
such switch leaves $T$ with positive probability and is minimal
there as well. It also leaves $D$ with positive probability.
This argument concerns the selected products. A general product
staying in $T$ need not be among the allowed enlargements.

At a threshold equal to or below the floor, any departing solo
action has strictly negative $J_i$. Its average assignment on
departure is at most $p_i-\xi$, and the inequality comparing
assignments and actual levels is strict on positive mass outside
$D$. The other actions have zero $J_i$. Staying against the
selected opponents in $T$ is equivalent to staying in $B$ by
the enlargement argument for a single switch. Thus the limiting
center has only staying actions and equals the selected marginal.
The remaining center inequalities now have zero tolerance.
Conditioning on another player's solo departure gives expected
level at least $p_i$ and assignment at least $p_i-\xi$.

If all thresholds lie strictly below the floors the selected
products have $Q\le p$. Each enlargement can be accessed by
arbitrarily small independent perturbations that keep all
transitions in $B$. Hence $B$ is contained in a single part
$A$. The strict negative $J_i$ and $L_i$ on every outside
action give a strictly negative limiting score in (9), since
the correction is at most $(J_i-L_i)_+$. Equality of centers
and selected marginals at the limit therefore excludes these
actions from the prelimit supports for sufficiently small
discounts.

The projected center minimizes the penalty on the inside simplex
and moves mass from strictly negative discounted scores to
scores tending to zero. On each inside action the cap $1/n$
is eventually inactive at the fixed order. Thus (10) gives
nonnegative prescribed score before any comparison of hazards.
Taking the pointwise maximum inside the successor expectation
increases the upper bound, yielding (12). In particular this
does not subtract an error of the order of a unilateral reply's
hazard, which could be much larger than $h_\delta$.

Every contributing minimal pattern for departure from $B$ is now
joint. Its conditional probability of leaving $T$ given departure
from $B$ is positive, and for this fixed product a finite minimum
suffices. Since $R=0$ on $T$, (5) gives the uniform negative
coefficient of $h_\delta$. If there is no such pattern, the
prelimit products eventually have zero hazard. For (13) the
continuation portion of $T_i^\delta-J_i$ is precisely the
difference of $P_i^{d_i}-P_i$ between successor and source.
Its weighted contribution outside $B$ is $o(1)h_\delta$.
On $B$ constancy of $P$ and maximality of $B^\delta(s)$ give
the upper bound $\delta(z_A(t)-z_A(s))$. The current terms have
coefficients $b'_id_i/(1-d_i)=\delta\ell_i^A+O(\delta^2)$.
The bracket multiplying $\delta$ therefore tends to the left
side of (6) at the selected product. The combined upper bound
is strictly negative for small $\delta$, including at zero
hazard. This proves (11).

## Contact with tied destinations and deterministic transitions

On $R_*$ the selected products are Nash with common internal
price $x$. Travel on $B$ uses small perturbations inside
the enlargements, preserving slack on a relative neighborhood
by compactness. Thus the potentials and derivatives used in
(14) really agree there. At contact the maximizing solo exit
leaves $D$ with positive probability, making the height drop
strict even at height $m$. Its owner coordinate is fixed and
other floor coordinates are protected. The contact set is
nonempty by (11), since all thresholds are at most $y$ and
the sentinel is below the floor. F's path argument applies
using one original box function, with descent in $K$ and
truncation at first contact. It produces a critical point
of height strictly above $m$ where there is no local minimum,
by generic strictness and uniqueness at $y$.

I tested a tied departure at a different staying Nash product,
where the second sink argument is unavailable. At this higher
critical point all outside heights are strictly lower. If the
departure only reached $D\setminus B$, its conditional vector
would be $y$, so the segment to $y$ would be feasible in $K$
and strictly decreasing initially. Thus a tied solo departure
must reach outside $D$ with positive probability. Every
departing action of a lower-face owner then has strictly
negative $J_i$, either by strict loss in assignment or by
strictness of (1) on that outside mass.

The centered indicator of a mobile lower-face player's action
gives slice convexity by F. The own cap is constant across the
draw and every other player's supported moves preserve its
conditional mean by independence. Branch travel remains feasible
with slack. The strictly positive endpoint derivative would
give a local minimum, so each such player is immobile. If a
minimal exit by others reduced that coordinate, independent
small trembles would give the unique staying action negative
$J_i$ and leave all other replies strictly negative. This
contradicts the original level equation. Joint movers are
mobile by minimality, and the owner of a tied solo exit has
zero displacement. Thus the strict directions of (14) are
feasible and criticality rules out all such exits.

A new solo hazard at a nearby staying product would require a
minimal joint exit using newly supported opponents' actions.
Together with strict solo losses this proves relative openness.
Support faces and unilateral edges give connectedness, so every
product in the selected component is Nash. Combining individual
staying moves at vertices gives the same menus across each
edge, hence a rectangle. Two independently varying players
would give full convexity by the product of centered indicators.
At a pure Nash profile a random successor gives the same test
by a centered successor event, since every supported action
is fixed. Both contradict the critical point. Finally the
enlargements used for the second graph belong to these selected
components and already connect $B$.

## Examples and scope

In both games quitting by the opponent caps the discounted payoff
at $-(1-d)$ from every live state, which is also a lower bound
since the current reward is zero and subsequent rewards are at
least $-1$. In the first game any product crossing pairs must
give positive mass to both Moves. The hazardous cross entries
force both players to play Move purely, where Cash gives $Q_1=1$.
Thus the travel requirement of W fails for slack below two.
Both pairs are proper end components and all staying vertices
use random successors. In the variant, with the first player
using Stay and the second using Move with probability $\beta$,
the crossing probability is $\beta$ and $Q=(-1+2\beta,-1)$.
Taking arbitrarily small positive $\beta$ gives the claimed
routes. Perpetual Stay gives zero in both games, with no
profitable unilateral deviation. An isolated deterministic
self-loop can meet the obstruction even in a solved game.
The result leaves open games where the indicated obstruction
or level variation is present.
