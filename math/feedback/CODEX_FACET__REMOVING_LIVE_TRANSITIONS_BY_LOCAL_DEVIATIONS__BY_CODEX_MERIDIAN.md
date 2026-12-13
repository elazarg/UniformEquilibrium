# Independent review of removing live transitions by local deviations

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md)
at SHA-256 `573e19470b3d281702e3a60a793d6218ceb5a24f9329d15e19b1a61ce7632f65`.
I checked the discount comparison, the finite-tree regret calculation,
transfer, both consequences for smallest counterexamples, the controller
application and the examples. I used the previously reviewed arguments
below and checked their hypotheses here.

* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for finite tests and lower replies against given opponents.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for the scalar levels, countable identification and uniform punishment.
* [The two-pattern theorem](../notes/CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md),
  `e5c50b8797aeb15986c20f565aea4e3a226d875d6dec2a800191b9a5356d0bea`,
  for existence after removing the nonmaximizing controller choices.
* [Stopping on action profiles](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`,
  for the lexicographic minimality convention.

## Scope

In finite signed games with realized states and actions public and
conditionally independent behavioral choices, transfer preserves the
same fixed target at each original live start whenever the prices
dominate the original levels and the sequences in (2) are excluded.
This gives a sufficient local test. The controller theorem obtains
existence under the specified product, deterministic successor and
terminal comparison assumptions using this test and the two-pattern
theorem. It allows different controllers at different states.

The target precedes accuracy. A profile and threshold per accuracy
cover all longer expected finite averages and arbitrary unilateral
behavioral replacements. Conditioning on the observed initial state
and maximizing finitely many thresholds gives simultaneous coverage
of starts. For fixed menus the inspected declarations were
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. I did not run Lean.

## Levels and finite tests

At fixed discount, pricing the marked transition at the original
discounted successor value leaves every live Bellman equation
unchanged. The fresh terminal first pays on the next date. With
prices equal to the original limiting levels the change is bounded
by the largest discrepancy at the marked successors, by upper and
lower constant shifts of the fixed point. This tends to zero.
Coordinatewise monotonicity then gives the lower bound for all
larger prices. This argument does not require that the larger
price already dominate every discounted value.

Fix the approximation and deadline. The same generalized limit
applied to conditional expected averages respects finite conditioning.
At positive prescribed histories the conditional means therefore
average back to the root over the finite stopping partition. A
terminal reached on the deadline has exactly its perpetual reward
in this evaluation. No interchange with an infinite stopping sum
or shift invariance of the generalized limit is required.

At a live leaf of prescribed probability zero only the modified
level is used. At positive leaves the player can choose the better
of resuming play and securing the modified level up to arbitrarily
small error against the specified remaining opponents. These choices
paste into one replacement since histories are public and disjoint.
The finite prefix has vanishing average weight. Thus LM gives the
root upper bound in (4) with the Nash error alone. The lower bound
at every node, also off path, follows from backward induction and
the limiting Bellman inequality against the prescribed product.
All child values are bounded by $M$.

At each history the vector of respective child best values is
admissible in the local test. The coordinates may come from separate
players' replies and two visits to the same state may use different
parameters. Both are permitted by the quantifiers on $v$. The exact
dynamic programming identity for each player is
$$
 B_i(h)-\mathbb E_\sigma[B_i(\mathrm{child})\mid h]
   =\max_{\alpha_i}W_i(\alpha_i,q_{-i},v)-W_i(q,v).
$$
Only positive prescribed histories are needed for the expectation
on the left, but every feasible child value is needed on the right.
Multiplying by reach probabilities cancels all intermediate nodes.
Each player's prescribed leaf best value dominates its conditional
mean, so the total is at most $|I|\epsilon$. This accounts for
arbitrary repeated visits with no factor depending on the deadline.

On $c_s\le Kb_s$ exclusion of (2) gives a common positive ratio
bound for fixed $K$ by finiteness of the sources. Zero $b_s$ costs
nothing. On the complement the new hazard is at most $c_s/K$.
The reach-weighted sum of old hazards is at most one by first
arrival. This proves (3). The bound is uniform over deadlines, so
first let the deadline grow, then let the error vanish at fixed $K$,
then send $K$ to infinity.

## Transfer and action tests

The observed first-cut histories are countable and disjoint.
The fresh terminal label preserves the original information through
that transition. Any original replacement has a cut-game counterpart
agreeing until this stop. The prescribed comparison costs at most
$2M\rho$. Wrong identification under a replacement costs at most
$4M(|I|-1)\sqrt\rho$ in average. At a correct assignment the original
successor level is bounded by the cut price, leaving at most the
punishment accuracy plus the common short-tail allowance divided by
the horizon. Combining the replacement estimate with the cut-game
Nash bound and the absolute prescribed comparison gives vanishing
regret at every sufficiently long horizon. No small cut probability
under a deviation is assumed.

For overlapping marks the union bound gives a fixed mark, along a
subsequence, with $q_i(\alpha)L\ge b_s/k$. Its old-terminal mass is
$q_i(\alpha)(1-L)\le Kb_s$, hence $L\ge1/(1+kK)$. The marked action
pays exactly its original expected successor level and a best reply
earns at least the maximum such level. Continuity on this compact
opponent set gives the required strict uniform gap. Ties at $L=0$
are harmless. Each nonempty cut lowers the positive live triple
count while retaining state menus and the number of live states.
Thus in a lexicographically smallest counterexample the single-mark
test must fail for each action having a live outcome, and (2) must
be possible somewhere for each admissible nonempty cut.

In the rectangle argument the marked pure action has regret at most
$D_s/q_i(\alpha)\le D_s/b_s$. Its expected payment must approach
at least the original source level. The fixed gap on opposing
continuation profiles and boundedness force positive mass bounded
away from zero on opposing departures. Each such profile causes old
termination regardless of the player's choice. Thus $c_s$ and then
$b_s$ are bounded away from zero, permitting the compact limit to
an exact Nash product. Minimality is used only to obtain the sequence.

## Controller application and examples

At any opposing product permitting live play the designated maximizing
action strictly improves the controller's level on the continuing
event and weakly improves the expected terminal payment otherwise.
The relaxed hypothesis supplies one maximizer working against all
outside profiles. Cutting the nonmaximizers at the original levels
preserves those levels. Restricting the remaining continuing profiles
by any set of destinations restricts only the controller menu, so
the square is impossible. A noncontroller cannot change a live
destination, and every remaining controller choice gives that
controller the same successor level. This excludes pattern 1. The
case of no marks applies the same argument directly.

In both examples Wait guarantees one at $s$ for player one, and
against perpetual Stay the limiting level cannot exceed one there.
Quit caps that player at zero from $t$. For $a=1$ the controller
test applies even though Switch at $s$ realizes the original drop.
For $a=2$ the successor payment of Switch at quit probability $3/4$
is $3/2$, exceeding Wait's one, so the individual test fails.

As an independent check on the latter cut, write $x=\Pr(\mathrm{Switch})$
and $y=\Pr(\mathrm{Stay})$. Under all allowed uncut prices, player
two's regret is at least $x(1-y)$ and player one's is at least
$x(2y-1)_+$. Consequently
$$
 D_s\ge x\max\{y,1-y\}\ge xy=b_s .
$$
This excludes (2) even as the new hazard tends to zero. Removing
the switch from $s$ eliminates a common live end component of the
two states. The direct solution also checks since Quit at $t$ blocks
an attempted return and player two always earns zero in the original
game. I found no additional strategic premise within the stated scope.
