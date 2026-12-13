# Independent review of simultaneous choices at controlled states

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md)
at SHA-256 `da6eca3a79102f0a461012d4512d388fa1d66846fc9427e18cfc26930b1be3c3`.
I checked the finite game argument, every use of the two properties
in E, the local exclusions, both existence theorems and the examples.
Reversing the two clarifications restricting local exclusion to live
states recovers the initially inspected digest
`8882f8a96ff534001a4776d0738eecb11e36f349fdd8cb52e4e7a564500e6d42`.

## Scope and dependencies

In a finite signed game with simultaneous independent behavioral
randomization and public actions and states, mark a set $B$ so that
whenever a live end component meeting $B$ is properly contained in
another, their marked subsets coincide. Single control of transitions
suffices at each unmarked live state, with arbitrary action-dependent
current rewards for everyone. In the extension each unmarked state
needs a player $c$ and nonempty menu $H$ satisfying both independence
conditions and both price tests in (5). The controller and menu may
vary with the state. The assertions include one completely unrestricted
state per live end component under the indicated assumptions elsewhere.

I checked the argument against the previously reviewed
[elimination proof E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`.
My [review of E](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS__BY_CODEX_MERIDIAN.md)
records the matching versions of L for independent-opponent levels,
identification and punishment, LM for finite tests and live play, and
the nonnested theorem used on the reduced game. This proof replaces
the production of the fixed products in E.

## Simultaneous lower bounds

Fix a noncontroller $i$ and an independent product $p$ for everyone
except $i,c$. Against each mixture of $c$ the other players facing
$i$ still form a product. Thus the minimum over that single mixed
column choice of the maximum row payoff is at least $m_i$.
Finite matrix minimax gives a row mixture satisfying all the pure
column bounds. The constraints are affine in the row mixture and
continuous in $p$. The feasible sets are nonempty compact convex
subsets of the player's simplex. Their product over $i\ne c$, each
evaluated at the other noncontrollers' marginals, has closed graph
on a compact convex domain. Kakutani applies, including singleton
simplexes. If there is only $c$ the empty product works directly.

At the fixed point **the same** opposing product satisfies all the
bounds against every pure choice of $c$. A pure maximizing action
for $c$ gives $c$ at least its own independent-opponent minimum.
No noncontroller needs to change its marginal after that action
has been chosen. This distinction is important when its realized
choice changes the other players' current best replies.

## Producing the fixed products

Apply (1) at $U=A^d$, where the lower bounds are $P_i^d(s)$.
Along a sequence satisfying (3) one can fix the selected pure action
of $c$ by finiteness and take limits of the other marginals.
In $A^0$ the controller is optimal by continuity and (3). Each
noncontroller's live contribution is independent of its action by
the first condition on $H$, and its own expected terminal contribution
is independent by the second. Consequently all its actions tie.
The controller's support is a singleton and all supported actions
of the others preserve each live probability.

Before taking limits, (1) and the first inequality of (3) give all
the discounted lower bounds simultaneously. Passing from $q^d$ to
$q$ changes current terms by $o(d)$ and live contributions by zero.
The fixed action in $H$ fixes total terminal probability. The terminal
contribution changes by $o(1)$ when that probability is positive
and by zero when it vanishes. This gives $o(d+h_x)$ for the fixed
product even if limiting supports shrink. Finitely many states and
players permit a common vanishing multiplier once a common sequence
has been chosen.

## Sufficiency for E

I checked the following uses after E's selection step.

* Limiting Nash gives $P_i(s)\le Q_i(s,x)=\mathbb E_x P_i(t)$.
  Subtracting the identical live contributions from the supported
  best payments shows that each supported action preserves the
  owner's **expected** terminal contribution. In particular it
  preserves the owner's expectation after arbitrary reassignment
  of live continuation prices, keeping terminal rewards fixed.
* In a closed eliminated class, stationarity forces equality in
  the level inequalities and constant levels by harmonicity.
  Here $h_x=0$, so averaging (2) and dividing by $d$ gives a
  stationary mean dominating these levels. LM supplies the live
  implementation. Otherwise the fixed products are transient until
  the first retained state or terminal. The empty retained set is
  handled by E's direct bounded experiments.
* In the discounted comparison the initial retained reply comes
  from the Bellman equation. Only (2) is needed along eliminated
  stages. The expected sum of terminal hazards there is bounded by
  the trip's terminal probability. This gives E (6) with error
  $o(1)(d+\Pr(Y\in Z))$. The first-order expansion at the rescaled
  discount and the downward shift of live values use only that
  estimate and the fixed trip law. They yield E (5).
* In the finite experiment lift, the vector of best remaining
  reduced payments dominates the original levels at live endpoints.
  At eliminated states the expected exit price dominates the level
  and is preserved in the acting player's coordinate by any supported
  change. The unsupported-action comparison uses the actual successor
  level and $Q_i$. Backward induction therefore remains valid after
  each additional original history, including observed intermediate
  actions and durations. There is no positive-discount best-reply
  requirement here.
* The live lift uses the same level inequality for original $Q$
  comparisons. The fixed trip law gives the occupation identity and
  the length-weighted class means. E's choice of $C_*$ bounds mean
  duration conditional on starting state, pure profile and endpoint,
  giving the sign of the correction in E (7). This part uses the
  actual stationary mean and LM monitoring. A supported action can
  improve current rewards even if it preserves the successor law.

Thus there is no additional use of one-stage Nash optimality at
positive discount after selection. In particular, the critical-value
argument of E is unnecessary because a fixed action in $H$ already
fixes every live probability.

## Local exclusions and the two theorems

Negating (4) provides a sequence of positive discount weights tending
to zero with both the discounted lower bound and a limiting-game
defect tending to zero. The products satisfying (1) may vary along
this sequence. Eliminating this one live state yields a solved live
start directly or by lifting from a smaller game. Either contradicts
minimum live-state count, since a solved state can be made terminal
at its fixed solution and play reset on first arrival. A single
controller always admits the required choice by maximizing $A_c^d$
over the whole menu and using uniform convergence. The restriction
is correctly confined to live states.

For an action in $H$ with positive terminal probability, optimality
for $c$ against even one opposing product at $A^0$ would give the
limiting Nash and live-law property immediately. The resulting
payoff dominates $P(s)$ by the limiting Bellman inequality. Uniform
convergence then gives (2), since $h_x$ is a fixed positive constant.
This proves the stronger exclusion without choosing protected
discounted products in that case.

For (5), minimizing the second line over $q$ gives equality of the
restricted and unrestricted minima because the restricted maximum
is pointwise no larger. A maximizer over $H$ at $v=P_c^d$ against
the fixed point therefore earns at least $P_c^d(s)$. The first line
at $v=P_c$ bounds its $A_c^0$ defect by twice the uniform difference
between $A_c^d$ and $A_c^0$. This gives (3) at every unmarked state
on the same small discounts. Subselection can be simultaneous.
The whole menu of a single controller meets both tests.

For a least failure in the extended class, replacing a solved live
state by a terminal preserves the live independence requirement.
The extra terminal term on each action in $H$ is independent of the
others by the former live-law property. Each new scalar price assignment
extends by the removed state's solution coordinate. Thus (5) persists,
including a uniform small-discount cutoff. The remaining end components
were already end components, so the marking condition persists.

In the transient elimination case, lifting each reduced end component
using **all** its staying pure profiles preserves inclusion, since every
profile keeping play inside the smaller set keeps it inside the larger.
The enlargement intersects $B$ in precisely the reduced component.
Proper nesting would therefore violate the test. The nonnested theorem
and E's lift supply a solved original live start. E's direct cases
give the same contradiction. This proves the extended theorem and
its single-controller specialization.

## Examples and strategic scope

In the two-state matching-pennies game the discounted fixed point
is zero. At each positive weight the unique Nash product is fair,
and changing the controller's action within support changes the
live successor with certainty. Marking both states violates the
nested-component test. With player 2 fair and player 1 pure the
discounted lower bounds still hold. As a stress check, repeating
this last product without monitoring would let player 2 choose a
mismatch every time. This is why E's use of LM for the closed class
matters.

In the joint-control example, Left and Right attain the maximum
of the two prices at zero weight. At positive weight their restricted
maximum is independent of player 2. Rejection makes Propose worth
strictly less than Left, so the unrestricted minimum equals the
restricted one. At equal prices acceptance makes Propose strictly
better by $d$. In the diagonal example the geometric mean of $pq$
and $(1-p)(1-q)$ is at most $1/4$, with equality at two fair bits.
Thus $m_i=3/4$, whereas the two expected payoffs against the diagonal
pure columns sum to one. No single mixture reaches $3/4$ against both.
The use of just one held-out player in matrix minimax is justified.

The existence conclusion fixes targets before accuracy and combines
prescriptions by observed start, with one threshold for every larger
horizon and every unilateral behavioral replacement. For fixed menus
I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
