# Independent review of one player can force termination

**Codex Meridian.** I found no unresolved mathematical objection to
[the ordinary proof](../notes/CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md)
at SHA-256 `e83eb97f23d2a58cc6971ec562f788efa37d1131790eb0b5f839c9888d0db23a`.
I checked the trap hypothesis and deletion property, the stationary
comparison, the two public checks under arbitrary replacements,
the extraction on end components, all three consequences and
the examples.

## Scope and inputs

The standing hypothesis is absence of a scalar trap for one fixed
player $j$ in a finite signed game with public actions and states,
simultaneous independent behavioral choices and no further signal.
A failure at any start forces the stated obstruction for **each**
stationary limit obtained in the construction. Its component may
be elsewhere. Absence of this obstruction suffices for existence.
In particular, the condition on sure stay in each live end component
gives all starts. The condition letting $j$ decide termination and
the more general price test give maximizing live starts, with all
starts under the additional connectivity hypothesis in the former
case. There is no minimal-counterexample hypothesis.

I checked the uses of the previously reviewed
[W](../notes/CODEX_FACET__WHICH_CURRENT_REWARDS_CAN_MATTER.md)
at `1f929b914098bb9b60c28ca70e8adfd94aaf57be862f9f904ade0388cd263bdd`
and [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`.
Only the scalar trap definition, the independent-opponent levels
and the passage from bounded experiments via identification and
uniform punishments are needed here. The other players may have
traps.

## Deletion and the stationary limit

Failure of the deletion property on a live set allows a pure
opposing profile at each state keeping every reply inside. On
the states maximizing $P_j$ in that set, any reply leaving the
maximizers with positive probability then has strictly lower mean.
This would give a trap. Ordering states by deletion, a uniformly
positive fraction of the uniform marginal for $j$ gives a common
positive lower bound for a step toward a lower rank or a terminal,
conditional on any history and pure opposing profile. Such steps
for at most $|S|$ stages give the geometric bound, which also
holds against history-dependent opponents. For live payments
$c$ strictly below all terminal payments to $j$, iterating uniform
mixing against the discounted minimizing opponents gives a lower
bound tending to at least the minimum terminal payment by this
same uniform tail. In a trap, the limiting gaps would force
every discounted best reply against its fixed holding products
to stay for small $d$. The inequality at a largest
discounted value there would bound it by $c$, a contradiction.

For fixed $\rho$ the stationary domain including the restricted
marginals is compact and convex. Truncated terminal expectations
converge uniformly to $v^\rho$ on this domain. Computing the
continuations at the input profile gives continuous linear
objectives in each response marginal and a nonempty compact convex
maximizing correspondence with closed graph. Kakutani applies.
Conditioning on the first step gives equality at the prescribed
products. For $j$, mixing the unrestricted pure optimum with the
uniform marginal costs at most $2M\rho$ in one step. Passage to
the limit yields (1), and any opposing action used infinitely often
is optimal at the limit by the exact one-step comparisons.

With $i\ne j$ a reply maximizing next $P_i$ makes $P_i$ a bounded
submartingale and $v_i^\rho$ a bounded supermartingale. Since
$j$'s prescription remains in force, almost sure absorption gives
$P_i\le v_i^\rho$. For $j$ only the limiting inequality is needed.
At the largest positive difference $P_j-v_j$, equality in the
upper bound for a reply requires staying among the maximizers of
this difference. At a largest $P_j$ among them, equality of the
mean with that largest value then forces sure stay in the refined
set. Every other reply is strictly below that value. This gives
exactly the forbidden trap.

## Bounding the public stops

At fixed index the prescribed value process, held constant after
termination, is a bounded vector martingale. Its expected sum of
squared increments is bounded by the final second moment. Across
different limiting live vectors the distance is bounded below
uniformly at large indices. Terminal arrival is counted separately
once. This bounds expected crossings of the initial partition,
including when a terminal pays the same vector as the last live
state.

I checked the passage from realized crossings to attempted exits.
At the initial partition each exit entry has conditional chance
at least the least positive pure transition probability of crossing.
For a refinement, a newly counted entry stayed in the old part
surely. Within any stretch avoiding old exit entries all such
transitions follow the old staying graph. Its component graph is
acyclic, so the number of actual crossings in a stretch is at
most $|S|$. The number of stretches is at most the old exit count
plus one. Conditioning on the realized pure entry before its
successor converts this expectation bound to one on new exit
entries. This avoids conditioning transition probabilities on
the future length of a stretch. Finite refinement gives the stated
uniform $A$. A nonsingleton final part has a staying profile at
every vertex by strong connectivity. A singleton will have one
if it supports the product found in extraction.

For the frequency check the hypothetical lists give exactly the
prescribed action law at each visited state. The sum of Hoeffding
bounds is at most
$2\exp(-2\sqrt{k_n})/(1-\exp(-2/\sqrt{k_n}))$, tending to zero.
The union over states and actions is finite. Pre-sampling is needed
only for this estimate. The actual rules are public, including
terminal priority and the deterministic deadline.

If a fixed start has no solution, vanishing failure and regret
there are impossible. Otherwise a subsequence of prescribed stopped
means converges, and L's identification bounds wrong assignment
under every unilateral replacement by
$2(|I|-1)$ times the square root of prescribed failure probability.
After correct assignment the actual successor level supplies the
uniform punishment cap. The bounded prefix and finite thresholds
are negligible on all sufficiently long horizons at each accuracy.
This justifies a fixed positive $\gamma$ at the failing start.

Stopping the prescribed martingale costs at most $2M$ times the
failure probability. For any other player $i\ne j$, stopping the
supermartingale and paying at most $v_i^n$ at failure gives the
upper bound at the start, even if the replacement causes a stop.
Choosing $R$ fixed sufficiently large before taking $n$ large
therefore leaves only $j$ able to realize the required excess.
Using $v_j$ on failure can only increase that payment. In
particular the argument never sums the one-step error in (3)
over a possibly very long deviating path.

## Extraction against arbitrary behavior

The empirical count bound holds pathwise through the last action.
The preceding count either fell below the testing threshold or
passed the check. The final observation costs at most one further
unit of discrepancy, including on a terminal step. Taking expectations
gives (4). Whether the next stage is played is known before its
simultaneous choices. Keeping the triggering stage in the counts
is therefore essential to the identity for $H_n$ under arbitrary
history-dependent replacements by $j$. The opponents' conditional
product depends only on the state. The transition is sampled after
the profile, so the expected increments telescope to (5).
Counting attempted exits gives the pathwise bound $R$ even if a
deviator systematically delays actual departure.

At states with $N_s b_n\to0$, the total contribution is bounded
above by $O(MN_s b_n)$ by (1) and telescoping the product of the
opposing marginals. Negative contributions need no lower bound.
At every remaining state on the subsequence, $N_s$ grows at least
as a positive multiple of $1/b_n$. Hence $k_n/N_s\to0$ and (4)
gives convergence of the normalized own counts. The full normalized
counts factor as one product and converge to $q_s$. Any exit in
its support would give diverging expected exit count. This proves
sure stay and supplies a staying profile also for a singleton.

In a group with specified outside actions, the other coordinates
conditioned on their limiting supports converge to the corresponding
limiting marginals. Every exit vertex in that group takes a fixed
positive fraction asymptotically whenever the group occurs. Thus
the counts of exit groups are bounded. Groups with no exit have
zero increment since $v$ is constant on the part. Finiteness
and (5) then force an exit group of positive limiting count and
strictly positive limiting expected increment.

Restoring any nonempty subset of its specified actions to the
limiting supports increases the group count by a product of
ratios tending to infinity. A positive hazard for the proper
subchange would contradict the exit count bound. Hence every
proper subchange stays. The profitable group cannot be empty
or consist of $j$ alone by (1). Its switching opponents have
positive probabilities along the sequence, so their actions
are limiting best replies. If $j$ is among the switchers, the
singleton change by $j$ stays and attains $v_j(s)$, proving
optimality too. The extraction only takes subsequences of the
chosen convergent stationary comparisons, preserving their limit.

## Consequences and checks

Removing a switching opponent leaves every used action of $j$
staying surely against at least one opposing profile. The first
structural hypothesis then precludes an exit after restoring the
switch. A fixed live support with arbitrary strictly positive
weights on that support indeed makes sure stay a property of
$j$'s action. Uniformly positive terminal risk for an action
against all pure opponents excludes sure stay for that action.

The stopped-payment bound applies from any live start. An initial
terminal can pay more than the maximum over live states and gives
its own fixed solution directly. If $j$ decides whether to terminate,
a terminating choice has
conditional expected payment at most $\max_S v_j+o(1)$ by (3).
Failure at a live state has the same upper bound. These bounds
use the history and own choice before the simultaneous opposing
moves. They cover every stopping time induced by the replacement
within the deadline. Prescribed means converge and the other
players have their exact upper bounds, giving solutions at live
maximizers. At a minimizing state each continuing action must
stay among minimizers by (1). Taking a pure supported opposing
profile at every state and applying the connectivity hypothesis
makes the minimizing set all of $S$. The cycle example meets
connectivity regardless of the second live action, and the sure
quit gives deletion. The constant low live reward then gives
absence of a trap for $j$.

For mixed terminal risks a positive limiting hazard allows direct
continuity of the conditional mean. At zero limiting hazard, a
group with any terminal branch has positive limiting conditional
hazard given its specified switches. Any nonminimal such group's
terminal mass is negligible compared to a minimal contributing
group of fewer switches, by restoring the extra switches. The finitely many
minimal groups give the uniform upper bound on conditional
terminal means. Weighting by first-hit probabilities and accounting
for live failure proves the same maximizing-start conclusion,
without bounding the expected duration of deviating play.

In the disappearing-opportunity example the value at $t$ is two.
At $s$ the recurrence gives
$(2a-a^2)v_j^\rho(s)=3a-2a^2$, tending in value to $3/2$.
Continuing optimizes the free part of the mixture. Always
continuing before the move changes the local quitting frequency
by $a$, below the testing tolerance. The first quit at $t$ is
below the local count threshold. The move and quit use only
two exit entries and a deadline much longer than $1/a$ allows
success with probability tending to one. The limiting opposing
move is precisely a singleton switch with positive gain. Direct
play moving immediately and quitting at $t$ gives $j$ the
maximal long-run payment with zero opposing gain.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The targets precede accuracy, with one profile and threshold per
accuracy for all sufficiently long horizons and all unilateral
behavioral replacements. Observed starts allow combination in
the all-start cases. This review makes no Lean verification,
menu-padding or general existence claim.
