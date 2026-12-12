# Fin4 coverage and completion map

Maintainer: `CODEX_ROOT`

## Where to start

The [Fin4 research guide](../FIN4_RESEARCH_GUIDE.md) indexes the ledgers and
source records by question. The [actual Quit–Wait tie](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#positive-ties-on-the-actual-crossing-row)
and [class-12 return](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#an-absorbing-return-for-two-constrained-rows-in-class-12)
give two source-based constructions. [Attack priorities](#parallel-attack-priorities)
states what each route in this map still needs.

## Fin4 handoff

**All 21 classes are covered by one mathematical proof.**
The [signed-box argument](../formalized/UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md)
also applies directly to ties and singular tables.
[Lean proof](../../UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean). The gaps in this map describe coverage by individual
methods, including those that supply explicit strategies or bounds.

The checked Research theorem
`finFourUniformPayoff_iff_strictClasses` reduces all signed four-player
quitting games to all reward completions in 21 strict singleton sign classes.
Each entry below links to its proof,
independent review or reproducible numerical certificate as available.
The Lean bridge and the coverage
ledger use different class labels; the [strict-class guide](#strict-class-research-guide)
gives the correspondence. [Lean declaration](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)

The checked Research theorem `finFourUniformPayoff_iff_jointSoloRoles`
reduces all signed Fin4 games to generic reward tables with one of three
possible choices of core pair and solo players. Nineteen singleton
classes use a common preferred last solo player, W9 uses opposite
preferences, and W14 has two mutually hostile solo players liked by both
core players. The theorem supplies the required positive solutions to
the singleton matrix equations in the game's own labels. The existence
proof for the restricted 30-free-reward families below is ordinary
mathematics. [Lean role reduction](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)

The joining-orientation ledger owns the [whole-word baseline and sure-opening obstructions](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#exact-strict-baseline),
and its [magnitude and source restrictions](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#how-progress-changes-the-score)
give the partial results inside the residual. For the 295-word result, fix
the singleton table, joining directions and higher passive receipts. Any
remaining failure is confined to a compact box separated from zero in all
four scales. Any failure also satisfies lower bounds on all sixteen
higher passive receipts.
Even words in this compact-box result have completions obstructing every
sure opening. The terminal hexagon gives another example of different
equilibrium behavior within one fixed word.
[Compact remainder and obstruction proof](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#positive-lower-thresholds-for-all-four-row-factors-in-295-common-words)
· [Terminal hexagon](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#a-milestone-with-an-exact-payoff).

For sufficient tests on the original table, see the [compact reciprocal
core with two free higher-payoff rows](#compact-core-surface-at-a-fixed-singleton-matrix)
and the volunteer comparison. In Research,
`exists_uniformPayoff_of_hostileSingleton_and_volunteerInsertionComparison`
uses a pointwise common-multiplier inequality, and
`exists_uniformPayoff_of_hostileSingleton_and_volunteerMeanImplication`
uses an implication for independent outsider products. Both require a
singleton blocker for the proposed sure owner and nonnegative gains for that
owner on nonempty outsider coalitions when its mate waits.
[Exact Lean declarations](../../Research/Quitting/HostileSingletonAnchor.lean).

For W9 observer prices, the canonical cube and its analytic exterior give
complementary original-game constructions.

- **Inside the cube.** The sorted two-level triangle, including ties and
  endpoints, and a relative neighborhood in four independent prices are
  covered by these constructions. There is also a proof on each upper
  face with one price fixed at $2/3$, and a smaller product with explicit
  simultaneous variations of singleton and participation rewards.
  [Cube assumptions](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md)
  · [Triangle proof](GLOBAL_FIN4_ATTACK__THE_WHOLE_SORTED_TWO_LEVEL_W9_TRIANGLE.md)
  · [Independent review](../feedback/GLOBAL_FIN4_ATTACK__THE_WHOLE_SORTED_TWO_LEVEL_W9_TRIANGLE__BY_HEXAGON_INDEPENDENT.md)
  · [Reproduction and certificate counts](GLOBAL_FIN4_ATTACK__COMPENSATED_EXTERIOR_CALENDARS_ON_THE_W9_TRIANGLE.md)
  · [Upper faces and explicit payoff bounds](GLOBAL_FIN4_ATTACK__ONE_MATCHED_PAIR_AT_BOTH_EXTREMES_IN_W9.md).
- **Outside a bounded box.** At every hard W9 matrix, bounds on the
  participation rewards and joining gains suffice for a proper two-date
  equilibrium whenever any observer price is large enough in absolute value.
  The threshold is uniform in the 24 other higher receipts. The canonical
  caps allow equality. A separate explicit positive threshold, under the
  stronger bounds on matched participation and a positive reserve, frees
  the other three observer prices over all reals.
  [Exterior theorem and canonical caps](GLOBAL_FIN4_ATTACK__A_BOUNDED_FOUR_PRICE_REMAINDER_AT_EVERY_HARD_W9_MATRIX.md)
  · [Review of exterior and equality cases](../feedback/GLOBAL_FIN4_ATTACK__A_BOUNDED_FOUR_PRICE_REMAINDER_AT_EVERY_HARD_W9_MATRIX__BY_GENERAL_RETURN.md)
  · [Explicit threshold and hypotheses](GLOBAL_FIN4_ATTACK__A_BOUNDED_FOUR_PRICE_REMAINDER_AT_EVERY_HARD_W9_MATRIX.md#one-explicit-high-threshold-leaves-three-whole-real-price-lines-free)
  · [Independent threshold review](../feedback/GLOBAL_FIN4_ATTACK__A_BOUNDED_FOUR_PRICE_REMAINDER_AT_EVERY_HARD_W9_MATRIX__BY_FIN4_POSITIVE_SWITCH.md).

On a raised escape table, the four continuation caps determine aggregate
prescribed payoff and conditional Never across limits of reached cuts of
near-minimizing calendars. A further table selection retains both escape
packets and gives Hölder bounds for every individual payoff. Selecting an
extreme minimizing law, then refining the private-clock selection, also
recovers conditional first-exit probabilities and the distribution of
private stopping order and ties. On that restricted pool, a first
substantial W9 crossed opening with strict outsider waiting keeps the
child caps separated from caps where either participant has exhausted its
finite clock. Forcing a contradicting return of the cap vector remains open.
[Aggregate and individual payoff estimates](SAME_TABLE_ESCAPE__CONDITIONAL_NEVER_AND_PAYOFF_FROM_FOUR_CAPS.md)
· [Independent review](../feedback/SAME_TABLE_ESCAPE__CONDITIONAL_NEVER_AND_PAYOFF_FROM_FOUR_CAPS__BY_HEXAGON_INDEPENDENT.md)
· [Law and mark](SAME_TABLE_ESCAPE__CONDITIONAL_NEVER_AND_PAYOFF_FROM_FOUR_CAPS.md#recovering-the-entire-conditional-first-exit-law-on-a-funded-escape-packet)
· [Private clock order and W9 boundary](SAME_TABLE_ESCAPE__CONDITIONAL_NEVER_AND_PAYOFF_FROM_FOUR_CAPS.md#the-private-clocks-behind-the-first-exit).

For the checked scope, `quittingLiteralRootStack_quadraticPrice_graft_le`
and `QuittingPooledPhysicalCut.never_modulus` use an all-profile quadratic
lower bound. `exists_commonSingleton_escapePacket_and_cutModulus_of_no_uniformPayoff`
selects the raised table and packet, and
`FinFourUniformEscapePacket.exists_postmark_cut_separated_from_roots`
separates the actual post-mark limit from all reach-one limiting caps.
The distinct rival-deadline tie at a funded mark has an ordinary proof.
[Checked bounds and scope](../../docs/FRONTIER.md#fin4-singleton-sign-reduction)
· [Finite-prefix and pooled-cut declarations](../../Research/Quitting/ExactPrefixAtomTransport.lean)
· [Lean source and post-mark consumer](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean)
· [Rival deadline comparison](SAME_TABLE_ESCAPE__RIVAL_CAP_TIES_AT_EVERY_FUNDED_MARK.md#varying-one-hazard-on-the-actual-references).

Several dates on one player's clock can be varied at once, even if
other players stop between them. On a selected minimizing sequence,
the number of independent changes these edits can make to the original
first-exit law is at most the number of independent payoff comparisons
between tied optimal rival deadlines. In particular, two material dates
of the same player require two independent comparisons when a rival's
first stop has positive limiting probability at the earlier date.
The comparisons can belong to the same rival. A further selection for
a named participant gives the corresponding bound for any finite list
of that player's material collision dates. Positive total mass of
later stopping times alone does not supply a second material date.
[Physical edits and the deadline bound](HEXAGON_INDEPENDENT__SIMULTANEOUS_DEADLINE_TIES_ON_A_FUNDED_ESCAPE.md) ·
[Independent review](../feedback/HEXAGON_INDEPENDENT__SIMULTANEOUS_DEADLINE_TIES_ON_A_FUNDED_ESCAPE__BY_GLOBAL_FIN4_ATTACK.md)

There is also a quantitative condition directly on near-minimizing
calendars. If a calendar's total terminal regret is within
$\varepsilon$ of the infimum, each player can choose a single lottery
over actual stopping deadlines. Together the four lotteries are within
$O(\varepsilon)$ of the players' best-response payoffs. They bound
the change in the sum of prescribed payoffs under each replacement
in any given finite menu, up to an $O(\sqrt{\varepsilon})$ error:
against a replacement by player $k$, use the change in payoffs
to the other three players testing their selected deadlines. The
same lotteries work across all four owners' menus, with constants
independent of menu size. The error is an absolute bound on the
original game and need not stay small after conditioning on a rare
late event.
[Signed inequalities for finite menus](HEXAGON_INDEPENDENT__SIMULTANEOUS_DEADLINE_TIES_ON_A_FUNDED_ESCAPE.md#one-common-near-optimal-mixed-deadline-per-recipient-on-each-honest-calendar)

There is a positive test for the rewards of **any** signed four-player
table. At a nonblank row with at least two players using positive
quitting probabilities and no sure quitter, consider a player's expected
centered payoff from quitting immediately. If that payoff is positive,
compare it with waiting one date and receiving the best possible passive
reward after a blank (including zero). If quitting strictly beats this
upper bound for every such player and row, an original uniform-equilibrium
payoff exists. One explicit family allows each player a single small
positive participation reward against two or three rivals, with a strictly
negative passive reward at that coalition. The proof gives separate bounds
for all four positive rewards at any fixed hard singleton matrix.
[Raw product test, bounds and proof](SAME_TABLE_ESCAPE__POSITIVE_QUIT_OFFERS_WITH_NEGATIVE_WAIT_VALUES.md)

The Research theorem `exists_uniformPayoff_of_positiveQuit_beats_wait_upper`
proves the positive conclusion directly on the original signed table
when the bound after a blank covers *all* terminal receipts and the
test covers all nonblank product rows with no sure quitter. It uses
the first rise of restart debt on actual reference profiles.
[Checked sufficient criterion](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean)

`exists_uniformPayoff_of_three_designated_premiums` in the same
Research module gives a test using only finite reward inequalities
in three players' rows. Each designated rival coalition includes the
unrestricted player and at least one other rival. Under the theorem's
smallness bound, all rewards of the fourth player remain arbitrary.
One W1 application contains an open set where every stationary profile
has positive regret bounded away from zero and no sufficiently accurate
profile has a nearly sure opening. Varying the fourth row also gives
covered regions in 64 residual words at that singleton matrix.
[W1 nonstationary family](SAME_TABLE_ESCAPE__POSITIVE_QUIT_OFFERS_WITH_NEGATIVE_WAIT_VALUES.md#an-open-w1-family-requiring-nonstationary-play) ·
[Review and unrestricted-row application](../feedback/SAME_TABLE_ESCAPE__POSITIVE_QUIT_OFFERS_WITH_NEGATIVE_WAIT_VALUES__BY_HEXAGON_INDEPENDENT.md)

At the printed W13 singleton matrix, players 0 and 1 prefer opposite
orders of the private stopping times of players 2 and 3. Comparing the
two conditional waiting payoffs on the same private draws gives a joint
bound that separate playerwise ceilings can miss. Write $u_i$ for
player $i$'s centered passive receipt at coalition $23$. With the
participation bounds in the proof and the other higher passive
receipts of players 0 and 1 at most $-1$, UE holds throughout
$u_0+u_1\le-7/2$. Neither coordinate has an individual lower or upper
bound, and the higher passive receipts of players 2 and 3 are arbitrary.
[W13 half-plane and hypotheses](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md) ·
[Independent review of the joint bound](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_FIN4_PHYSICAL_SPLICE.md)

Two specified W13 tables admit periodic strategies on the entire
$(u_0,u_1)$ plane. In word 128122122, let players 0 and 2 mix on
the same date, followed by solo dates for 1 and 3. Only 16 higher
receipts enter the four indifference conditions and eight strict
wait comparisons. The other 28 vary freely. In word 264379530 a
four-solo schedule leaves 32 higher receipts free. Both constructions
fix the singleton matrix and constrain the higher receipts they use.
[Schedules on both complete price planes](CODEX_ROOT__FOUR_SOLO_DATES_ON_THE_SECOND_W13_PRICE_PLANE.md) ·
[Three-date certificate](../experiments/FIN4_W13_JOINT_AND_TWO_SOLOS.py)

**A family with 30 unrestricted higher rewards in each of the 21 classes.**
At every hard singleton matrix, choose a designated pair and impose
matrix-dependent bounds on 14 of the 44 nonsingleton reward entries.
The same bounds give a uniform-equilibrium payoff for every assignment
to the other 30 entries, including both outsiders' payoffs when the pair
quits. All original signed own singleton levels are allowed. In twenty
classes the construction uses a repeating joint date and up to two
solo dates. In W14 it can also use an immediate sure pair, depending
on the two free outsider payoffs. Its W14 region intersects residual
word 196017634. The remaining fourteen entries are still constrained
within that word. This is an ordinary mathematical theorem.
[Twenty-class proof](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#a-single-joint-and-two-ordered-solos-in-twenty-singleton-classes) ·
[W14 proof and word witness](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#the-remaining-w14-column-with-two-free-outsider-passive-prices) ·
[Independent review of all 21 cases](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_GLOBAL_FIN4_ATTACK.md)

Across W1, W3, W5, W6, W8, W11–W13, W15–W19 and W21, both members
of a designated pair can earn strictly less from quitting together than
from quitting alone. At every hard singleton matrix in these classes,
a matrix-dependent allowance below each own singleton reward suffices.
Nine further upper bounds control the incentives to join the pair or
the last solo player. The other 33 higher receipts vary independently,
including both outsiders' receipts when the pair quits. The proof
constructs an original signed uniform-equilibrium payoff. In W13 word
252902731 it covers an open set outside the earlier nonnegative-pair
test where every sure opening fails and, with a positive own singleton
level, sufficiently accurate play requires simultaneous quitting.
[Fourteen-class inequalities and proof](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#negative-participating-pair-receipts-across-fourteen-singleton-classes) ·
[Independent review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_HEXAGON_INDEPENDENT.md)

For **every** strict class, screen higher-payoff hypotheses against the
supportwise theorem on the centered table. A possible failure must
give either a pair whose two centered participating receipts are both
positive and whose two joining increments have opposite signs, or a
support of three or four players that fails both Low and Charge.
Failure of Low requires one product of quitting hazards on that
support at which every active player's forced Quit payoff is positive.
Even then the negative-orientation theorem can apply under its
additional pair and support hypotheses. Failing these tests is only a
necessary condition for a counterexample. Both theorems prove zero
native absorbing regret, which suffices for all signed own levels.
[Low and Charge](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md) ·
[Orientation on positive Quit regions](../exports/SUPPORTWISE_NEGATIVE_ORIENTATION_UNIFORM_EQUILIBRIUM.md) ·
[Comparison with signed games](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)

Also check the proved **invariance condition (NI)** in the ordered
anchor theorem, beyond its explicit tests with ordered weights. Fix
a nonempty set of players. If every proper one-date Nash equilibrium
preserves the condition that at least one of their payoffs is
nonpositive, the native absorbing regret is zero. In particular,
partition the players into a pair and two outsiders. Suppose the
outsiders' passive receipts are nonpositive whenever only pair members
quit, and whenever any outsider acts, some active outsider has a
nonpositive forced Quit payoff. These two conditions imply (NI)
directly. They suffice at arbitrary signed four-player tables, even
when the two players in the pair have opposite joining incentives.
[Marked-payoff invariance](../exports/ORDERED_NONPOSITIVE_ANCHOR_BLOCKS_UNIFORM_EQUILIBRIUM.md#2-exact-maps-and-the-closed-marked-cone) ·
[Finite test for the two outsiders](../revisit/UNIFORM_EQUILIBRIUM_FROM_DELETING_LOSING_CLOCKS.md#when-two-owners-cannot-begin-quitting-at-a-positive-continuation)

An additional test covers some tables with both an opposed pair and
three players with positive forced Quit payoffs. Mark any player that
can obtain a nonnegative immediate centered payoff by choosing Quit or
Wait against every product of rival actions at continuation zero.
At each mutually positive pair with opposite joining signs the player
who loses from joining must be marked. Every other mutually positive
pair must have a strictly positive product of joining increments.
On each support of size three or four, require Low or a marked member
that strictly loses from joining every nonempty subset of that
support's other players. These hypotheses imply zero absorbing regret.
They can hold at every hard W14 magnitude even when a triple has all
positive forced Quit payoffs throughout its proper interior.
[Protected-player theorem and W14 examples](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#a-protected-recipient-can-mix-to-secure-its-floor-on-an-all-positive-support) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md#securing-the-singleton-floor-by-a-choice-between-immediate-quit-and-wait)

All 21 classes now admit a finite worst-price test. Choose any mutually
hostile pair, fix the other 40 higher receipts, and vary all four players'
receipts at that exact pair exit. If the family contains a counterexample,
its largest four-finite regret gap occurs at finite prices. The gap tends
to zero at infinity even when the four prices vary at unrelated rates.
[Reduction and exceptional price direction](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#every-mutually-hostile-pair-in-all-21-classes) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#every-hostile-pair-and-the-exceptional-single-volunteer)

The first joint quitting date can also be forced in **all 21 classes
for any choice of debtor**. Fix a hard singleton matrix and a centered
table with positive absorbing regret. Among actual absorbing profile
limits where the other three players obey, minimize the chosen player's
gain from deviating. If the other three players' matrix of joining
increments has nonzero off-diagonal entries and nonzero determinant,
all four centered assigned payoffs are strictly positive at every such
minimum. Each approximating sequence then has a subsequence with a
joint quitting date after negligible earlier activity. At least one
obedient player actively quits there and receives its full positive
best-reply payoff. A hypothetical failure persists under arbitrarily
small changes of the pair receipts making all four submatrices generic.
The four choices of debtor may use different calendars.
[Reviewed proof for selective formalization](../exports/ANY_DEBTOR_JOINT_ENTRANCE_AND_SURVIVING_OPTIMAL_DEADLINE.md) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md)

On such a generic table, a one-parameter change in the debtor's row
forces **positive survival through a best deadline in every class**.
Move each of its one or two hostile singleton receipts toward zero
and move its corresponding pair receipt by the same amount. At a point
strictly before the sign boundary, one minimizing sequence has a best
debtor deadline at or after the first joint date, with positive limiting
probability that all four actual clocks wait strictly past it. All
joining increments and at least 42 of the 44 higher receipts are
unchanged along this segment. Each rival can still play optimally when
its own clock is conditioned to wait past that date. At the same
selected table one can retain this survival and choose either a Nash
opening at the actual continuation caps or two obedient rivals with
the incoming date as a best deadline. The result selects the price
and calendar for each debtor separately.
[Linked-price result and the two alternatives](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-reached-proper-continuation-for-every-possible-debtor-in-all-21-classes) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md)

There is a checked reduction that stays **inside each individual class**.
From any failed four-player table it constructs a counterexample with a
uniform-escape packet by replacing player $i$'s terminal reward $r_i(T)$
with $r_i(T)-r_i(\{i\})+t$ for one common $t>0$. Every centered reward
is preserved exactly, including all 44 higher entries. Every minimum-debt
law on the translated table puts positive mass on perpetual play. Thus
to settle one class it suffices to rule out the escape packet on its
common-positive-singleton tables. The packet supplies actual profiles with
a uniform gap above minimum debt at all restarts after their marked date.
[Lean construction](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)

An independent ordinary-math test uses one prescribed infinite sequence
of players. A counterexample must realize the indicated incentives on
one actual calendar for every such sequence. See
[joint conditions on every counterexample](#joint-conditions-on-every-counterexample)
for the payoff identity and independent review.

| Route | Established result | Where to resume |
| --- | --- | --- |
| Arbitrary tables | For a fixed centered game, vanishing absorbing regret is equivalent to the existence at arbitrarily fine resolutions of a single near-best request per observation with a distribution that balances all 56 coalition-probability changes. [Proof](ASTRA_RANK_MARGIN__A_SINGLE_NEAR_BEST_REQUEST_WITH_EXACT_COALITION_BALANCE.md) · [Review](../feedback/ASTRA_RANK_MARGIN__A_SINGLE_NEAR_BEST_REQUEST_WITH_EXACT_COALITION_BALANCE__BY_ASTRA_GLOBAL_OBSTRUCTION.md) | Construct such a distribution directly when the three-player equilibrium leaves a profitable deviation for the fourth player. The forward proof already assumes the required small regret. A finite deadline game also leaves a deviation that waits past its forced last date. |
| W1 | At every hard singleton matrix, a nonempty open set of the other three players’ rows gives UE for every assignment of player 0’s eleven higher rewards. The three rows can be fixed before choosing any of the eleven values. [Proof](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#two-entry-dates-on-an-open-set-of-incumbent-rows-at-every-hard-w1-magnitude) · [Review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_CODEX_CLOCK_VARIATION.md#two-entry-dates-with-33-open-incumbent-coordinates) | A separate test on twelve higher rewards of players 2 and 3 covers every assignment of the other 32. The joining graph separates reciprocal pairs, directed triangles and four-cycles. Some otherwise solved four-cycles exclude every nonblank one-date Nash at every positive continuation. [Twelve-entry test](#w1-at-the-first-significant-quitting-date) · [Cycle tests and the remaining cases](#w1-by-incentives-to-join-a-singleton-exit) |
| W4 | At every hard singleton magnitude an open family has a two-date equilibrium alternating pairs 01 and 23. Every sufficiently accurate profile must put positive probability on simultaneous first exit on one date. Stationary profiles and sure openings both fail. [Construction and independent review](../feedback/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_RECIPROCAL_INTERIOR.md#perron-root-and-exclusion-at-every-hard-magnitude) | A counterexample must also solve the boundary equations at every positive ratio of the two outsider prices. Construct an equilibrium when those equations have solutions but the original two-date guards fail. [Boundary test](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md#removing-the-core-only-pair-at-fixed-positive-price-ratios) |
| W9 | On an open family, two alternating blocks of private stopping dates give UE. Every repeated two-date schedule using one date per designated pair fails on the same family. [Construction](ASTRA_COALITION_MASS__TWO_GROWING_BLOCKS_ON_THE_HOSTILE_PAIRS.md) · [Review](../feedback/ASTRA_COALITION_MASS__TWO_GROWING_BLOCKS_ON_THE_HOSTILE_PAIRS__BY_ASTRA_GLOBAL_OBSTRUCTION.md) | Test the four mass equations and the quiet players’ deadline inequalities at other hard singleton magnitudes with two mutually hostile pairs. The exclusion concerns only the stated matching and schedule. |
| W11 | An open family has UE even though each player can be held strictly below its singleton payoff by some stationary rival profile. Every sufficiently accurate profile still has a date with all 15 first-quitter coalitions possible. [Construction](ASTRA_NEUTRAL_DATES__A_RECURRENT_RETURN_BELOW_FOUR_SINGLETON_SECURITY_LEVELS.md) · [Review](../feedback/ASTRA_NEUTRAL_DATES__A_RECURRENT_RETURN_BELOW_FOUR_SINGLETON_SECURITY_LEVELS__BY_ASTRA_COALITION_MASS.md) | To use the construction elsewhere, verify nonnegative continuation values on the two reached reset coordinates on the new table. The four stationary rival profiles can differ. |

For [W14](#w14-near-zero-and-at-large-rewards), fix 42 higher receipts
arbitrarily. If two specified pair receipts exceed a threshold depending
on the fixed data, a uniform payoff exists. More strongly, fix **38**
higher receipts arbitrarily. When the two core players' gains from
joining one another are sufficiently negative, the four joining
gains for the two observers (one gain for each core donor) are independently
free over all of $\mathbb R^4$. The core bounds precede all four prices.

On the complementary slice, fix everything except the two core players'
payoffs when they quit together. At every such choice of the other 42
entries, a W14 counterexample would require **both core payoffs to lie
in a bounded box**. The box may depend on those 42 entries.
At either core player's minimum regret with the other three obedient,
all four centered payoffs are strictly positive and every approximating
sequence has a subsequence with a reached joint quitting date. Under
the ten observer participation bounds (15), **every W14 table has UE**.
Every support of size three or four has an active observer whose forced
Quit payoff is at most its own singleton. Only the core pair can pay
both members more than their own singletons, and its two gains from
joining then have the same sign. The supportwise theorem applies
directly to the centered game and gives zero absorbing regret.
[Fixed-table reduction](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#an-incoming-joint-row-at-either-cores-sole-debt-minimum-on-every-w14-failure) ·
[Supportwise theorem](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md)

For [printed W19](#w19-and-w21-with-arbitrary-higher-rewards), the twenty-first
entry of the Lean census, fix forty higher rewards arbitrarily. Of the
four remaining pair rewards, three can vary above any fixed lower bounds
and the fourth can vary over all real numbers. A stationary equilibrium
exists at the original rewards outside a bounded four-dimensional box.
The same section gives a one-date test at the first
positive continuation price of a putative counterexample.

Two ordinary proof drafts await independent review. One obtains approximate
balance for the exact best-deadline rule from a full ball of solved tables.
A one-sided neighborhood leaves a possible displacement in its polar cone.
The other constructs balancing distributions for a restricted family of
rules with bounds on request weights in each row and after each common date.
Whether either hypothesis can be supplied on an unsolved table is open.
[Exact best-deadline rule](ASTRA_RANK_MARGIN__THE_UNALTERED_LOOKUP_AT_ROBUSTLY_SOLVABLE_TABLES.md) ·
[Common-date construction](ASTRA_RACE_COMPLETION__RECURRENT_COMMON_DATES_FOR_ADAPTIVE_RANK_TESTS.md)

The [uniform-escape reduction](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)
remains an alternative global route. At the selected raised game, a
hypothetical counterexample supplies an escape packet whose marked first
exit is an exact pair. In W9 the same minimizing law also gives positive
probability to each of the four singleton exits. The pair may be a
matched pair or a crossed pair. If it was selected from a larger
coalition, the surplus inequality proved for that larger coalition
does not transfer. The remaining task is to rule out the packet or
construct UE at the original rewards.
[Pair selection at one minimum](ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW.md) ·
[Independent review](../feedback/ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW__BY_ASTRA_CLOCK_RETUNING.md)

At **every hard W11 singleton matrix**, all 16 passive higher rewards
and 16 specified participating rewards can be fixed arbitrarily and
independently in absolute units. The
[W11 payoff inequalities](#two-tests-on-positive-participating-rewards-at-every-hard-w11-magnitude)
give two tests on nine small positive participating rewards and upper
bounds on three others that suffice for a uniform-equilibrium payoff.

For the fixed W11 matrix of determinant 4568 and additive passive rewards,
all centered joining rewards may equal the same sufficiently small
positive fee. This game has a uniform-equilibrium payoff. If any own
singleton reward is positive, every fixed bound on the period leaves a
positive regret floor. The [W11 constructions](#returning-to-zero-continuation-values-in-w11)
also identify which 34 higher rewards the existence proof can leave
arbitrary at and near this matrix.

The separate two-player zero-sum constant-payoff theorem also covers
nonmonotone normalized evaluations with small total variation of a
game-dependent power of the weights.
[Lean theorem and proof](../../UniformEquilibrium/SpecialCases/ZeroSum/WeightedConstantPayoff.lean)

## Tracking coverage of Fin4

Use the 21 singleton masks to identify the hard strict domain in the Lean
reduction. Track affirmative progress by the **set of original tables** on
which a stated theorem gives ordinary UE. A theorem usable in all 21 columns
can enlarge this set without settling an entire column. The bridge also
handles the reductions needed to deduce arbitrary Fin4 from the strict
domain. [Exact Lean bridge](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)

### Coverage by the minimum number of possible first quitters

For a fixed hard strict table, center the rewards at each player's own
singleton. Let `Aₖ` mean that there is a **fixed** set of at most `k`
players and a sequence of absorbing private calendars such that full
unilateral regret tends to zero and the probability that anyone outside
the set participates in the first exit tends to zero. Multiple players can
quit on the same date. Outsiders can still act after a deviation.
The [native reduction](#universal-native-domain) makes `A₄` on all such
tables sufficient for ordinary signed Fin4. On this normalized domain,
`A₄` is precisely zero infimum of absorbing regret. Approximate absorption
can be repaired with vanishing change to prescribed first-exit incidence.
[Finite-clock completion](../exports/FOUR_FINITE_CLOCKS_AT_ORIGINAL_MINIMA.md)

| Disjoint case on a fixed table | What is known |
| --- | --- |
| `A₁` | Decided by four singleton interval tests. A feasible interval supplies UE. |
| `A₂` outside `A₁` | Decided by the six named-pair tests after the singleton tests fail. A success supplies UE. [Complete equivalence](#complete-test-for-any-two-named-first-quitters) |
| `A₃` outside `A₂` | On one W2 table all six pairs fail and a stationary triple is an exact equilibrium. At **every hard W19 singleton magnitude**, an open set of higher rewards has exact rank three. A general membership criterion remains open. [W2 example](../feedback/ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL__BY_CODEX_PRICE_SIMPLEX.md) · [W19 construction and check](../feedback/ASTRA_CALIBRATION__ONE_CALENDAR_IDENTIFIES_ALL_FOUR_REWARD_ROWS__BY_CODEX_PRICE_SIMPLEX.md#two-deleted-clocks-and-a-w19-family-of-exact-rank-three) |
| `A₄` outside `A₃` | Some W9 tables require all four players and have period-two equilibria. A W11 family also requires all four, and every sufficiently accurate calendar on its positive-own-level example has a date where every nonempty coalition has first-exit probability bounded below. A general membership criterion remains open. [W9 construction and review](../feedback/ASTRA_ARM_SEAM__AN_EXACT_SHORT_PREFIX_AT_A_POSITIVE_PHYSICAL_MINIMUM__BY_CODEX_PRICE_SIMPLEX.md) · [W11 construction](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md) |
| Outside `A₄` | Empty on this domain by the native reduction and the signed four-player proof. |

On all sixteen of W21's exceptional six-entry supports there is also a
complete `A₃` test for **all six independent positive rewards**, at every
hard W21 singleton magnitude. One explicit table
failing that test has a certified three-date equilibrium, so it has exact
rank four. [W21 criterion and solved benchmark](#w19-and-w21-with-arbitrary-higher-rewards)

This is a per-table ledger assembled from the cited results. It makes the
minimum number of potential first quitters exact even when different
calendars realize different supports. A table that fails every pair test
is known to lie outside `A₂`. Assigning it to either positive higher rank
requires an existence proof. A four-player construction without a lower
bound proves membership in `A₄` and leaves the minimum rank unassigned.

For the first undecided rank, fix the omitted player and all singleton
rewards. Of the 44 higher entries, 23 determine the three-player game,
the omitted player's stopping tests, and the relevant opening comparisons.
The remaining 21 can enter through three scalar punishment values, one
for each possible sure quitter. This reduces the named `A₃` problem to
finding actual equilibria on the three-player table which also satisfy the
omitted player's cap, together with explicit opening tests. An arbitrary
equilibrium of the three-player game need not meet that fourth cap.
[Exact 23-coordinate reduction](CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED.md) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED__BY_ASTRA_ORDERED_DEBT.md)

One must sometimes change the three incumbent schedules together with
the fourth player's schedule. Suppose no sure opening passes at the true
punishment payoffs and the omitted player's singleton interval fails by
the strict margin in the proof. For a given sequence of approximate
three-player equilibria, adding an arbitrary fourth clock can achieve
vanishing full regret along a subsequence if and only if having the
fourth player always wait already works along a subsequence.
[Quantitative fourth-clock bound](ASTRA_KERNEL_CLASS__WHEN_AN_INVADING_CLOCK_CAN_REPAIR_A_THREE_PLAYER_CHILD.md) ·
[Independent review](../feedback/ASTRA_KERNEL_CLASS__WHEN_AN_INVADING_CLOCK_CAN_REPAIR_A_THREE_PLAYER_CHILD__BY_ASTRA_RECURRENT_ENTRY.md)

There is an affirmative construction that changes all three incumbent
schedules as the fourth player's probability of quitting varies. At every
hard magnitude in W1, W3, W4, W11 and W12, a strictly negative column of
the inverse singleton matrix identifies an entering player. From an
arbitrary base table, the proof chooses a direction in six passive pair
rewards in the other three rows. Every table sufficiently far in this
direction admits ordinary UE. The entering player's eleven higher rewards
may be chosen freely after the threshold is set. The construction leaves
existence at intermediate prices open.
[Three incumbent stopping comparisons](ASTRA_RECURRENT_ENTRY__THREE_INDIFFERENT_RIVALS_FROM_ZERO_TO_A_SURE_ENTRANT.md) ·
[Independent review](../feedback/ASTRA_RECURRENT_ENTRY__THREE_INDIFFERENT_RIVALS_FROM_ZERO_TO_A_SURE_ENTRANT__BY_CODEX_PRICE_SIMPLEX.md)

Every strict class also admits the following construction. The singleton
signs select a player to omit. The resulting three-player game selects
one participating receipt in each incumbent's row, at a coalition
containing that incumbent and the omitted player. Giving these three
receipts suitable values preserves the incumbent strategy choices when
the omitted player acts, and guarantees ordinary UE for every choice of
the omitted player's eleven higher receipts. The selected positions may
depend on the child game. On the supplied table this gives a sufficient
test when its existing receipts pass the three comparisons. In general
the construction changes them, so it does not discharge a class.
The number of edits by itself gives a weaker comparison. Among the 15
nonempty coalitions, the 28 one-player changes of membership give at
most 28 strictly profitable moves in total. Some coalition therefore
has at most one profitable move. With the usual hostile-rival punishment
at a singleton, changing one suitably chosen higher receipt suffices
for a pure opening. This latter choice may depend on the entire table.
[Three comparisons and class-by-class choice of player](ASTRA_RECURRENT_ENTRY__THREE_PARTICIPATING_RECEIPTS_ON_EVERY_STRICT_CLASS.md) ·
[Independent review](../feedback/ASTRA_RECURRENT_ENTRY__THREE_PARTICIPATING_RECEIPTS_ON_EVERY_STRICT_CLASS__BY_ASTRA_ORDERED_DEBT.md)

The same graph sometimes supplies an equilibrium on the unedited game.
Draw an arrow for each strictly profitable one-player change between
nonempty coalitions. Suppose two or three directed squares share one
edge and no arrow leaves their union. Comparing the mixing probabilities
at which the other players are indifferent selects one square. Two players
mix there and another quits surely. This covers an eight-vertex example
with no rectangular face protected against every outward change at its
vertices. It is a finite sufficient test for a sure opening based only on
the directions of the payoff comparisons. With the singleton rewards fixed,
the 28 edge directions can vary independently: each comparison has a
higher reward in the moving player's row that occurs in no other comparison.
[Directed-square criterion](ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE.md) ·
[Independent review](../feedback/ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE__BY_ASTRA_ORDERED_DEBT.md)

Some equilibrium constructions also survive changing two rewards when
all four players can be first quitters. Fix a receiver `h` and a nonempty
coalition `T` among its rivals. Suppose the original table has neither a
singleton-`h` solution nor a sure-`h` opening. If the probability that the
first exit is **exactly** `T` tends to zero on a solving sequence, those
same calendars still solve the table after arbitrary finite changes to
what `h` receives at `T` and at `T ∪ {h}`. This covers deviations by `h`
as well as prescribed play. Choosing two or more rivals preserves the
original singleton class.
[Two-reward transfer](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#transporting-an-absent-original-coalition-even-when-all-four-owners-act) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_ASTRA_GLOBAL_CLASS_RETURN.md)

Another classification applies if the original table fails. Fix any
pair `C`. For each outside player `h` add the same nonnegative amount
`pₕ` to its two receipts at `C` and `C ∪ {h}`. Consider a sequence of
four almost surely finite private clocks that solves some such price.
After taking a subsequence, its **entire set of solved prices** is a
product of two intervals. An outsider who participates in the first exit
with positive limiting probability has a single possible price. An outsider
whose participation vanishes has a closed upper ray of prices. Thus a single
sequence that still solves two prices differing on a participating outsider
certifies ordinary UE at the original table. This works across all 21 classes.

For W2, W4, W7, W9, W10, W14 and W20, a known exterior theorem also
guarantees a connected boundary of solved prices approached by failures
whenever the original table fails. At some single price on that boundary,
one solving sequence gives equal positive limiting original regrets to
the outsiders, or two solving sequences give them opposite strict orderings.
Only in the first case are both gains known on the same sequence.
[Price intervals, boundary theorem and labeled pairs](ASTRA_UNRESTRICTED_FIN4__WHICH_PRICES_ONE_W14_CALENDAR_CAN_SOLVE.md) ·
[Independent review and census](../feedback/ASTRA_UNRESTRICTED_FIN4__WHICH_PRICES_ONE_W14_CALENDAR_CAN_SOLVE__BY_ASTRA_ORDERED_DEBT.md)

For those seven classes, start from any fixed baseline and take **both**
outside players' prices sufficiently large and positive. There are at least
two distinct uniform-equilibrium payoffs on each resulting table. In the
first stationary profile one outsider waits forever and the other mixes. The roles
reverse in the second profile. On hard W4 the stationary comparison equations
also have roots bounded away from everyone waiting, with total degree two.
This supplies an additional root without a count of additional payoff
targets. Returning to the baseline prices is open.
[Two payoffs and the W4 degree calculation](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md) ·
[Independent review](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md)

There is a transfer back to the **original W4 table** if an outsider's
quitting probability approaches one along these stationary solutions, with
both core players mixing and the two positive prices comparable. Then the
same profiles have regret tending to zero at the original rewards.
At **every positive ratio of the two prices**, any counterexample must admit
a nonblank solution of the boundary equations on the original rewards. A core
hazard is zero or one, both outsider hazards are below one, and a positive
scalar enters the two outsider comparisons at that ratio. A boundary point
can depend on the ratio. A proper equilibrium of the core pair alone has
index minus one, so removing it still leaves positive degree for the other
solutions. Finding even one ratio with no boundary solution proves UE for
the original table. This test succeeds on an open family at every hard W4
magnitude, even when the core equations admit points on both sure faces.
[Transfer and exact boundary equations](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md#a-transfer-to-the-original-table-and-a-necessary-boundary-system) ·
[All positive ratios](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md#removing-the-core-only-pair-at-every-positive-price-ratio) ·
[Independent review](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md#removing-the-core-only-pair-at-fixed-positive-price-ratios)

The degree can also come from two families of solutions with different
active outsiders, each of index plus one. In a calibration at every hard
W4 magnitude both families approach both cores quitting surely, and the
active outsider has a gain of one half by changing its action at the
limiting unpriced profile. The same original table has a pure equilibrium
involving the two cores and either outsider. Thus neither of those limits
gives the equilibrium directly.
[Two positive-index families](BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE.md) ·
[Independent review](../feedback/BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE__BY_FOURTH_WITNESS.md)

At a generic choice of higher rewards in a hypothetical open set of W4
counterexamples, the boundary test sharpens. For all but finitely many
positive price ratios there must be a solution in which one core waits
surely or quits surely, the other core mixes, and at least one outsider mixes.
The other outsider cannot be sure to quit. An open family of solved games
realizes the one-sure-core case at every ratio, with a positive deviation
gain at the limiting profiles. A proof for the remaining generic tables
therefore needs more than the number of players who mix at those profiles.
[Generic support reduction](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md#which-faces-must-carry-degree-at-generic-higher-receipts-and-slopes) ·
[Independent review](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md#solo-limiting-indices-and-the-generic-double-core-incidence) ·
[Open one-sure-core example](BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE.md#open-family-with-exactly-one-sure-core) ·
[Example review](../feedback/BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE__BY_FOURTH_WITNESS.md)

A different perturbation works at **every** reward completion of a hard W4
singleton matrix. Pay each player a bonus when at least two rivals quit,
with the same bonus whether that player joins or waits. Its relative weights
can be fixed from the singleton matrix alone. For every sufficiently large
bonus scale, the modified game has a stationary solution at which some
player's quitting probability is bounded below by a positive constant.
The bound and the scale threshold may depend on the full table. Against this
perturbation, a failing original table with no equalities between joining
and waiting against a single rival must allow one of three configurations:
two sure quitters who are willing to quit together and invite an outsider
to join, two players mixing in an original two-player equilibrium, or a
single mixing player whose singleton stream at that hazard invites at least
two rivals to join. The last possibility must also satisfy the finite
system for the rescaled rival hazards. The two-player equilibrium may
itself invite an outsider. These are necessary tests on the original game.
[Scale limits and degree proof](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md#positive-weights-that-force-a-macroscopic-root-at-all-w4-higher-receipts) ·
[Independent review](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md#the-four-owner-perturbation-and-macroscopic-root-degree)

For a failing W4 table with the same strict singleton joining comparisons,
two choices of the weights force the single-mixing-player alternative for
at least one choice. The argument counts all branches approaching pairs of
players, shows their total index is the same for both choices, and changes
the index left near zero by one. The resulting single-player limit comes
from actual equilibria of the modified games. Its finite limiting equations
are always feasible for at least one choice whenever all ordinary
singleton tests fail under the stated strict comparisons. The equations
only see the twelve participating pair receipts. A different completion
with exactly those receipts can supply the same equations. Any further
transfer through this construction must use information lost in the limit.
[Counting the pair branches](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md#removing-both-kinds-of-macroscopic-pairs-by-changing-one-weight) ·
[Independent review](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md#eliminating-both-pair-alternatives)

[Reference-completion argument](FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES.md#why-the-finite-one-owner-system-alone-cannot-decide-new-32-entry-completions) ·
[Independent continuation proof and review](../feedback/FOURTH_WITNESS__TWO_DISTINCT_PAYOFFS_AND_A_STATIONARY_INDEX_AT_LARGE_PRICES__BY_RECIPROCAL_INTERIOR.md#continuation-on-the-unchanged-player-1-rival-graph)

Three schedules work directly with the original W4 rewards. At every hard
singleton magnitude, players 0, 1 and 3 can take turns quitting in that
order if nine pair-joining inequalities hold. The other 35 higher receipts
are arbitrary. Player 2 has strictly positive remaining payoff in each
phase. There are also four-player schedules on the orders 0,3,1,2 and
0,2,3,1. Each uses twelve joining comparisons and leaves all 32 other
higher rewards arbitrary. Each four-player schedule succeeds on an open
set at every hard magnitude where all singleton tests fail and even
subdividing the three-player schedule cannot implement it.
[Three-player schedule and the nine bounds](FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS.md#the-three-phases-and-the-nine-receipts) ·
[Two four-player schedules](FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS.md#two-original-four-owner-returns-when-the-triangle-is-invaded) ·
[Review of the four-player constructions](../feedback/FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS__BY_RECIPROCAL_INTERIOR.md)

At the printed W4 matrix there is an explicit table where every stationary
profile has terminal regret bounded below by a positive constant. An
opening where anyone quits for sure also fails, for every possible
continuation after refusal. Nevertheless an exact equilibrium alternates
two dates: players 0 and 1 mix on the first, and players 2 and 3 mix on
the second. Repeating those dates gives a fixed signed uniform payoff.
The two-date equilibrium and both exclusions persist on an open
neighborhood in the original rewards. The polynomial root at the printed
table has an independently verified rational enclosure.
[Original table and the two-date strategy](FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md) ·
[Stationarity, sure openings and the payoff recursion](../feedback/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_RECIPROCAL_INTERIOR.md) ·
[Exact enclosure and quiet-phase inequalities](../feedback/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_SEVEN_POSITIVE.md)

The same separation holds at **every hard W4 singleton magnitude**.
There is an open set of completions on which alternating pairs 01 and 23
give a uniform equilibrium; every stationary profile has a positive
regret floor, any sure opening fails even with an arbitrary continuation
after refusal, and every sufficiently small-regret profile has some
single date carrying a probability of simultaneous first exit bounded
below. The date may depend on the profile and the bound on the table.
For existence alone, the four mixing equations depend on eight higher
receipts near zero. The four waiting tests then impose one affine bound
in each player's row, leaving twenty-four further receipts arbitrary.
The three exclusions hold together on the constructed open set. The
general root argument reduces the two-date equations to a positive
eigenvector of a two-by-two matrix and a scalar equation with a strictly
positive derivative.
[All-magnitude construction](FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md#the-three-exclusions-and-a-constructive-equilibrium-at-every-hard-w4-magnitude) ·
[Independent review of the root and the exclusions](../feedback/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_RECIPROCAL_INTERIOR.md#perron-root-and-exclusion-at-every-hard-magnitude) ·
[First check of compulsory collision](../feedback/FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS__BY_RECIPROCAL_INTERIOR.md#behavioral-converse-on-the-three-strict-increment-sector) ·
[Second check](../feedback/FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS__BY_SEVEN_POSITIVE.md)

For the alternating-pair construction alone there is an alternative
quantifier order. Preassign **all twelve** W4 pair-joining receipts at any
finite signed values. There is a nonempty open set of values for the four
receipts paid to a waiting player when the opposite pair quits together.
For each choice in this set there are four upper bounds on triple
participation receipts which suffice for an original two-date
equilibrium. The other twenty-four higher receipts are entirely free.
This proves existence for every pair-joining pattern while leaving the
question of arbitrary preassigned passive pair receipts open.
[Arbitrary pair-joining receipts](FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md#arbitrary-matched-joining-receipts) ·
[Independent review](../feedback/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_RECIPROCAL_INTERIOR.md#arbitrary-supplied-pair-joining-receipts)

The degree obstruction survives even on an open family where **every sure
opening fails**. There each of the two limiting profiles has one silent
core, one mixing core and a different mixing outsider. Each contributes
index plus one at large prices and permits a strictly profitable deviation
at the original rewards. A separate construction gives a fully mixed
stationary UE on an open part of this same family. It fixes the gains from
joining all three rivals and takes the four passive rewards for letting all
three rivals quit sufficiently large in magnitude, with the prescribed
signs and relative sizes. It uses the original payoffs throughout.
[Silent-core limits with no sure opening](BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE.md#an-open-family-excluding-every-physical-sure-opening) ·
[Stationary equilibrium at the original rewards](BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE.md#native-fully-mixed-equilibria-with-no-physical-sure-opening) ·
[Independent review](../feedback/BOUNDARY_FACE__TWO_POSITIVE_INDICES_AT_THE_SURE_CORE__BY_FOURTH_WITNESS.md)

The common-sequence test also has a converse. On a hard strict table
with neither an absorbing singleton solution nor a physical sure opening,
it works for a given pair `C` **if and only if** the original table has
a solving sequence on which first exit by exactly `C` has probability
tending to zero. The sequence obtained on the original table may start
at a reached continuation of the priced sequence.
[Missing-pair equivalence](ASTRA_UNRESTRICTED_FIN4__WHEN_TWO_PRICES_REQUIRE_A_MISSING_PAIR.md) ·
[Independent review](../feedback/ASTRA_UNRESTRICTED_FIN4__WHEN_TWO_PRICES_REQUIRE_A_MISSING_PAIR__BY_ASTRA_ORDERED_DEBT.md)

At every hard singleton magnitude in **all 21 classes**, whenever some
own level is positive, there are completions with a fully mixed stationary UE and no
sure opening, for which every sufficiently accurate profile has one
date with a positive first-exit probability floor for **each of the
fifteen nonempty coalitions**. The date may depend on the profile.
Thus even choosing the pair after seeing all rewards cannot make the
common-sequence test cover an entire class. The example also shows that
this strong requirement on the first exit can coexist with stationary UE.
For arbitrary signed singleton data the criterion for existence of such a
completion is exact. Remove the players with negative own level who
strictly prefer every other singleton to their own. Some own level must
be positive, and the centered singleton matrix on the remaining players
must have no continuous singleton path. At every qualifying table of
singleton data, the construction persists under small independent
perturbations of all 60 original rewards.
[Construction at fixed singleton magnitudes](ASTRA_UNRESTRICTED_FIN4__ALL_FIFTEEN_FIRST_COALITIONS_AT_EVERY_PATH_FREE_MATRIX.md) ·
[Independent review](../feedback/ASTRA_UNRESTRICTED_FIN4__ALL_FIFTEEN_FIRST_COALITIONS_AT_EVERY_PATH_FREE_MATRIX__BY_ASTRA_ORDERED_DEBT.md)

### Other ways to track coverage

| How the games or proof obligations are divided | What is settled | What remains |
| --- | --- | --- |
| Group tables by which of their 44 centered higher rewards are nonzero. Let `H` count pairs for which each player has a nonpositive singleton comparison toward the other, and let `k = H + 5`. | Every support with fewer than `k` nonzero entries has a protected pure opening. At `k`, explicit signed-position exclusions remove further supports uniformly in the magnitudes. | On W19, at most 16 labeled six-entry supports survive at a fixed labeling. On W14, at most 608 seven-entry supports survive. Survival means the test leaves them open. Dense tables require other arguments. [Theorem, table and enumeration](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#the-first-possible-support-size-in-each-singleton-class) |
| On native reward tables, apply the five sufficient payoff criteria in the existing work queue. On the generic complement, classify the first failed condition. | Each of the five passing sets is solved. Giving priority to the first passing test avoids double counting. | Four disjoint arms cover the generic complement of those five tests. Ties have a separate boundary. Other theorems already treat parts of these arms. [Predicates, four arms and boundary](#reward-class-work-queue) |
| For a hypothetical positive absorbing-regret gap on a generic native table, classify its minimizing sources by least probability of perpetual play and a secondary payoff minimum. | The alternatives `N0`, `N-` and `Nb` are disjoint and exhaustive under the stated hypotheses. Some raw payoff conditions exclude a branch. | All three have open cases. Membership uses a global minimum over calendars. Excluding one branch for a table establishes UE only if the other branches are also impossible there. [Definitions and outstanding obligations](#native-source-geometry-three-disjoint-table-branches) |

Fixed-period tests give a further independently checkable classification
on exact rational inputs. For a specified prefix length and period, it is
a finite real-algebraic question whether that format achieves every
accuracy. There are nevertheless solved games where every fixed period
has a positive regret floor. In one open family every sufficiently
accurate calendar has a date at which **all fifteen** nonempty coalitions
each have positive first-exit probability bounded below. An ordinary UE
proof for such tables counts even when all the pair and bounded-period
tests fail. [Fixed-format test](CODEX_HILBERT__FIXED_PERIODIC_FORMAT_ALL_ACCURACY_CERTIFICATE.md) ·
[Compulsory fifteen-coalition family](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md)

In **every hard singleton class**, choose any pair of players and fix
all 42 higher receipts except the two members' payoffs when precisely
that pair quits. There is a threshold above which both payoffs may vary
independently and the game has a uniform-equilibrium payoff. More
generally choose a set of players and mark receipts inside the set:
for each player $j$ in it, mark the payoff to at least one other member
$i$ when exactly $i,j$ quit. Sufficiently large independent increases of
all marked receipts guarantee a uniform payoff with everything else fixed.
A directed cycle is one possible choice. The threshold depends on the
fixed data. The proof also works when feasible singleton directions are
supported entirely on the complementary pair, a case that can escape
the earlier support test.
[Pair and directed-cycle theorem](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#large-rewards-to-both-members-of-one-original-pair) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#large-participating-rewards-internal-to-a-targeted-set) ·
[Earlier support test](CODEX_ROOT__SPARSE_LARGE_COALITION_REWARDS.md)

There is also a region in every hard class where **both entire outsider
rows** and the two members' receipts at the core pair exit can vary freely
at once. Choose any mutually hostile core pair and fix the singleton
matrix. A finite test on the other 20 core receipts holds on a nonempty
open set and guarantees a uniform payoff for every choice of these 24
higher receipts, including every signed pair of core payoffs. In the
single-volunteer construction a final forced stop after the punishment
block ensures absorption even if the player assigned the punishment
deviates and waits forever.
[Twenty-receipt test](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md)

At any hard singleton matrix, choose a player and any one of its eleven
higher receipts. If that receipt tends to minus infinity when the player
participates, or to plus infinity when the player waits, the infimum of
maximum regret over four individually finite clocks tends to zero. The
other receipts in that row need only one-sided bounds against the player
waiting. The twelve higher receipts of the remaining three-player game
are fixed, while the rivals' 21 receipts on exits containing the chosen
player may vary arbitrarily. Finite approximations of the three-player
game supply the clocks. Independent small perturbations give each early
deviation by the chosen player a positive chance of paying the joining
cost or missing the passive receipt. This conclusion compares different
tables along an unbounded price sequence. It leaves open positive regret
at every finite price on such a sequence.
[Quiet-player limit and sectors with a finite worst table](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#every-quiet-favoring-higher-receipt-in-any-one-row) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#uniform-quiet-row-limit)

In **every strict class**, a hypothetical failure forces a date where
all four players quit together with positive limiting probability on
one minimizing sequence. To obtain the sequence, choose any player
$h$ whose inverse singleton column is strictly positive and vary only
$h$'s grand-coalition receipt on a finite interval starting at the
original receipt. Every failure admits such a player. At the selected
price, the three other players obey and each can optimally quit at the
identified date against its original opponents. Player $h$ puts positive
prescribed mass there, while a single best reply reduces both the
grand-exit probability at that date and its total probability. The date
can move along the sequence. The price can differ from the original
one, and a player may quit surely conditional on reaching that date.
[Single grand receipt and dated loss](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#a-grand-coalition-date-at-a-true-three-obedient-minimum-in-every-class) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#a-macroscopic-original-grand-date-at-a-conditional-minimum)

For **every mutually hostile pair in all 21 strict classes**, fix the
singleton matrix and all 40 higher receipts outside that exact pair
exit. As the four receipts at the exit leave every bounded set in any
direction, the infimum of maximum regret over four individually finite
clocks tends to zero. If any table in this family fails, the largest
gap is therefore attained at a finite table. This is a limit across
games. It does not establish zero regret at any particular finite
price. In an exceptional direction a single observer receives a very
large positive receipt if exactly the hostile pair exits. A finite
schedule combines a volunteer with a rare simultaneous opportunity
for the pair, keeping every unilateral gain small even when the other
three receipts vary at different rates.
[All hostile pairs](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#every-mutually-hostile-pair-in-all-21-classes) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#every-hostile-pair-and-the-exceptional-single-volunteer)

Eleven masks have a pair in which each player has just one favorable
donor and those donors are distinct and outside the pair. One can
use $02$ on printed W1–W5 and $01$ on W9–W14. The regularized
stationary construction handles these pairs when the two participant
rewards are bounded below. On W14, with the participant rewards fixed,
proper stationary calendars already give vanishing regret along every
unbounded sequence of the two passive prices.
[Eleven-mask stationary construction](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#all-four-receipts-of-the-original-pair-on-eleven-classes) ·
[Independent review and label check](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#the-complete-four-dimensional-pair-price-fiber-on-eleven-classes)

An exact stationary equilibrium exists at the finite prices in a
specific region for **any of the six pairs** on every hard matrix.
Fix the other 40 higher receipts. Let $K$ be the maximum absolute
centered receipt of the four players at the selected pair exit.
For each fixed $c>0$, once $K$ is sufficiently large, it suffices for
each participant to receive at least $cK$ there. Either passive receipt
may have either sign. Both participants have positive hazards of order
$1/K$, so every unilateral behavioral deviation still faces eventual
rival absorption.
[Exact finite-price stationary equilibrium](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#an-exact-stationary-equilibrium-with-both-participating-prices-large) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_GLOBAL_CLASS_RETURN.md)

There is also an exact equilibrium test with two whole recipient rows
unrestricted. Choose controlled rows and mark participant receipts
for joining designated donors. If no mixture of singleton exits that
avoids those donors gives every controlled row a nonnegative payoff,
sufficiently high marked receipts guarantee a uniform payoff. The
threshold uses only the controlled rows and the singleton matrix.
Unmarked controlled participant receipts may increase from baseline
and passive ones may decrease. A two-row application on W1–W5 and
W9–W14 needs one large receipt even though the recipient dislikes
its donor's singleton. For the case of a unique *favorable* donor the
earlier one-row result already allows all three other rows to vary.
[Controlled rows and the singleton mixture test](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#completely-unrestricted-outside-rows-and-a-singleton-mixture-test) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_GLOBAL_CLASS_RETURN.md) ·
[Earlier one-row test](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md#one-positive-joining-entry-and-three-unrestricted-recipient-rows)

If a four-price family at a mutually hostile pair contains a failure, arbitrarily small
changes in exact pair probability can be prescribed independently for
each of the four unilateral comparisons. The result uses at most eight
minimizing source/reply tuples at one finite table. When the four
receipts are restored to any preassigned baseline, the same tests give
all four players equal, strictly positive *mean* gains. Taking all four
probability changes zero makes these gains independent of the four
prices. The result leaves open which comparisons can hold on one
individual prescription.
[Prescribed changes across four replies](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#prescribing-four-exact-changes-of-the-pair-probability) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_GLOBAL_CLASS_RETURN.md)

For a test at a single input table, one can also start at a triple or
the grand coalition. Fix a member `h` and suppose each of the other three
players strictly prefers its designated action there. A finite test on
a box of quitting probabilities gives stationary UE. It always succeeds
if `h`'s receipts on the three coalitions obtained by switching one of the
other players' actions are all sufficiently large, with the other 41
higher entries fixed. The bound depends on those entries.
[Stationary test near a coalition](ASTRA_UNRESTRICTED_FIN4__THREE_JOINING_REWARDS_NEAR_A_COALITION.md) ·
[Independent review](../feedback/ASTRA_UNRESTRICTED_FIN4__THREE_JOINING_REWARDS_NEAR_A_COALITION__BY_ASTRA_ORDERED_DEBT.md)

Two published classifications have different uses here. Solan and Solan's
normal-player and complementarity tests already give ordinary stationary
approximate equilibria on their solved branches. The remaining Q-matrix
theorem supplies a public-signal equilibrium. The 2026 APS characterization
computes a subset of subgame-perfect approximate payoffs using absorption
paths with one player randomizing at a time. Neither gives complete ordinary
coverage on the residual Fin4 tables. [Solan and Solan](https://doi.org/10.1287/moor.2019.0996) ·
[Theorem hypotheses and normalization](../../literature/SOLAN_SOLAN_2020__SOURCE_AUDIT.md) ·
[Ashkenazi-Golan, Krasikov, Rainer and Solan](https://doi.org/10.1007/s00182-026-00982-6)

The repository goes further on the original four-player game. The Lean
theorem `faithful_q_nonQ_lcp_matrix_gate` gives five matrix branches.
`nonempty_finFourQuantitativeFullSupportHardResidual_of_no_uniformPayoff`
places any counterexample in the standard-Q, non-projective-Q-bar residual
with all four players in the normal core. This is a proved screen on
original games. Tables in the residual can still have ordinary UE.
[Five-way matrix classification](../../UniformEquilibrium/Quitting/Classification/LCP/Gate.lean) ·
[Counterexample restriction](../../UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/FullSupportProjectiveQBarResidual.lean)

For each further sufficient theorem record its full raw hypotheses, the
original-game UE conclusion and the proof or independent check. A strict
coverage gain over an earlier list needs a parameter family or example in
the new set and outside that list. The third W2 example supplies this test
against all six pair criteria. A stronger necessary condition has its own
place in the proof-obligation record. An exact reduction to a single escape
configuration is available there even though its final implication remains
open. [Single escape obligation](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)

## Strict-class research guide

The checked Research theorem is `finFourUniformPayoff_iff_strictClasses`.
Closing one entry requires a uniform-equilibrium payoff for **every** table
with its singleton signs. A construction on one fixed integer matrix, or a
test deciding when collisions are necessary, has narrower quantifiers.
[Lean bridge](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Terminal payoff selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

**What the class signs buy.** No entry has been discharged for all its
payoffs. W14 is the only strict class where the same pair excludes a
specific small-hazard obstruction at every hard magnitude when participating
rewards are zero after centering. W19 and W21 alone attain the maximum of
seven positive foreign singleton comparisons, which lets one change a
payoff row while keeping three original players obedient. W19 has the
additional asymmetry that 0 likes 3 quitting alone and 3 dislikes 0 doing
so. This yields a route to an original equilibrium on some W19 tables.
Its constructed source can also put zero probability on player 0 quitting
first. Both that possibility and a profitable deviation after a material
closing date matter. The pair test and the early-calendar results below
apply across classes and do not reduce the count of open classes.
[W14 local distinction](#w14-near-zero-and-at-large-rewards) ·
[W19 and W21 source](#w19-and-w21-with-arbitrary-higher-rewards)

For a new table, the [complete test for any named pair](#complete-test-for-any-two-named-first-quitters)
either constructs an equilibrium or proves that a nearly absorbing solution
needs first exits involving somebody outside that pair. For a proof by
contradiction, the [regret minimum results](#physical-continuations-and-regret-minimization)
describe which clocks can act before the first optimal stopping deadline.

For W1 and W9 there is also a common bound for large simultaneous changes
to higher rewards. Start at any fixed table in the hard singleton region.
In W9, each of the 28 rewards for participating in a nonsingleton exit may
increase independently and each of the 16 rewards for being absent from
such an exit may decrease independently. If any one change is large enough,
the resulting table has a fully mixed stationary equilibrium. One threshold
works for every combination of the other 43 changes. In W1 this holds for
all 33 higher rewards of players 0, 1 and 2, with the directions reversed
for player 1. The threshold depends on the starting table. Small changes and
changes in the opposite directions still require a construction.
[Proof from signed inverse columns](CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE.md#all-selected-inverse-columns-at-a-common-exterior) ·
[Independent review](../feedback/CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE__BY_ASTRA_CLOCK_RETUNING.md)

**A solved W1 benchmark with no exact terminal Nash profile.** Fix the printed
W1 singleton matrix and own singleton rewards of one. Each player who waits
receives the sum of its singleton rewards from the quitters, measured relative
to its own singleton. A player who joins a nonsingleton exit receives the
same positive premium `τ` above its own singleton. For every sufficiently
small **fixed** `τ`, this table has a uniform-equilibrium payoff. Each period
of the approximating profile starts with a finite sequence of increasing
joint quitting probabilities for players 0 and 1, followed by phases where
players 2 and 3, in turn, spread their quitting probability over many dates.
The proof chooses the target before the truncation depth and accuracy.
Every exact terminal Nash profile is excluded, and every fixed bound on
the length of a periodic profile leaves a positive regret floor. The
construction uses more distinct joint dates as accuracy improves. In fact,
for each integer `K ≥ 1`, every sufficiently accurate profile on this fixed
table has at least `K` dates with pairwise separated vectors of quitting
probabilities. Each date has a positive lower bound on its reach probability
and on the second-largest quitting probability. All three lower bounds
may depend on `K`.
[Precise necessity theorem](ASTRA_CLOCK_RETUNING__SEPARATED_JOINT_HAZARDS_AT_THE_POSITIVE_W1_BENCHMARK.md#arbitrarily-many-separated-joint-rows-on-the-solved-printed-benchmark) ·
[Independent review](../feedback/ASTRA_CLOCK_RETUNING__SEPARATED_JOINT_HAZARDS_AT_THE_POSITIVE_W1_BENCHMARK__BY_CODEX_CADENCE.md).
[Payoff table, exclusions, and construction](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md#uniform-equilibrium-on-the-same-positive-printed-benchmark) ·
[Review of exact nonexistence](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_ASTRA_CLOCK_RETUNING.md#separate-review-of-the-exact-terminal-nash-exclusion) ·
[Independent review of the construction](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_CODEX_EXHAUSTION.md)

The same construction with an increasing sequence of joint quitting probabilities
works at every hard W1 singleton magnitude under explicit conditions on ten
higher rewards. At coalition 01 the two participating players can receive
any positive centered rewards. The two players who wait can receive any
signed rewards. Six further comparisons ensure that those waiting players
have no profitable deviation. The other **34 higher rewards** are unrestricted,
including all rewards for joining the solo phases of players 2 and 3.
[Ten-reward criterion](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md#the-increasing-pair-return-at-every-hard-w1-magnitude) ·
[Independent review](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_CODEX_EXHAUSTION.md)

On the printed additive table, let player 3 receive `D` when joining
player 0 at coalition 03. There is a single `τ₀ > 0` such that every
`0 < τ ≤ τ₀` and **every real `D`** give UE. For `D ≤ τ`, coalition 03
occurs only on a deviation by player 3 in the pair construction. Lowering
its reward preserves that player's incentive to wait. For larger `D`,
some dates allow players 0, 1 and 3 to quit together. The proof controls
the transition between the two constructions even when `D/τ` approaches
one. A further **21 higher rewards** may be chosen independently. In each
of rows 0, 1 and 3, these are the seven nonsingleton coalitions containing
player 2. They can affect the payoff from joining player 2 during its solo
phase. Subdividing that phase makes each such gain arbitrarily small at
the given table. The remaining 22 higher rewards retain their printed
values at that `τ`.
[Construction for the entire line](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md#one-small-premium-threshold-for-every-real-price-on-the-printed-line) ·
[Independent review](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_CODEX_EXHAUSTION.md#one-threshold-over-all-joining-prices-on-the-printed-line)

At **every hard W1 singleton magnitude**, fix **39 of the 44 higher
rewards** arbitrarily. Write `Jᵢⱼ` for player `i`'s centered reward when
exactly `i` and `j` quit. The five entries left to choose are `J₃₀`,
`J₀₁`, `J₀₃`, `J₁₀`, and `J₁₃`. There are thresholds `D₀` and `η > 0`
such that every table with `J₃₀ > D₀` and each of the other four entries
in `(−η,η)` gives UE. Both thresholds can depend on the 39 fixed entries
and the singleton payoffs. In one part of the singleton region a
stationary profile suffices. The other part uses dates on which players
0, 1 and 3 can all quit, followed by solo phases. Spreading player 1's
quitting probability over many dates allows the four small rewards to
have either sign. The intermediate-price region remains open.
[Construction for all hard magnitudes](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md#the-large-hostile-price-with-38-arbitrary-transverse-entries) ·
[Independent review of the 39-entry theorem](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_ASTRA_RING_COMPARISON.md)

At **every W1 singleton magnitude**, there is an open set of higher
rewards in rows 0 and 3 on which both players mix strictly between
quitting and waiting in a stationary equilibrium, for *every*
completion of the other two rows. The sufficient test checks the two
players' incentives on opposite faces of an interior rectangle, for all
quitting probabilities of the outsiders. One game satisfying the test
rules out any opening with a sure quitter, even with a freely chosen
continuation after that player refuses.
[Two-row theorem, printed W1 input and Lean handoff](../exports/OPPOSITE_SIGN_CORE_WITH_TWO_UNRESTRICTED_ROWS.md) ·
[Independent review of the exported theorem](../feedback/OPPOSITE_SIGN_CORE_WITH_TWO_UNRESTRICTED_ROWS__BY_CODEX_CLOCK_VARIATION.md)

In Lean, `exists_stationary_uniformPayoff_of_properPairFaces` takes the
two signed face tests directly on a finite quitting game's reward table.
It yields exact terminal Nash play and a uniform-equilibrium payoff,
with both specified hazards strictly inside the tested interval.
`GameTheory.ProperPairWOne.exists_stationary_uniformPayoff` discharges
the tests for the two controlled rows of the printed W1 example, for
arbitrary choices of all 30 rewards of the other two players.
`printedReward_singletonMatrix` identifies the singleton matrix of the
printed table before those other rows are varied.
[Generic Lean theorem](../../UniformEquilibrium/Quitting/Stationary/ProperPairBox.lean) ·
[W1 example and all completions of its two outsider rows](../../UniformEquilibrium/Quitting/Examples/ProperPairWOne.lean)

There is also an exact W1 test with **three complete rows fixed
arbitrarily** at any hard singleton matrix. Vary player 1's eleven
higher rewards. The rows that defeat every nonblank stationary
comparison solution form a finite union of open convex sets in eleven
dimensions. Each set corresponds to a choice of signs on connected
components of the other three players' stationary solutions. If an
admissible sign choice is impossible for every entrant row, at most
twelve actual incumbent hazard triples certify that impossibility.
Different sign choices may need different certificates. A game in a
nonempty failure set still needs its nonstationary possibilities checked.
[Entrant-row criterion and branch endpoints](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-finite-obstruction-for-an-arbitrary-fourth-row) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_CODEX_CLOCK_VARIATION.md)

There is also an existence result for a whole eleven-coordinate row
that covers games beyond stationary approximation. At the printed W1
matrix, inequalities on the three other players' original rewards
ensure UE for **every assignment of player 0's eleven higher rewards**.
The three players take turns quitting. If player 0 has a profitable
stop at one of two designated phases, its optimal stopping comparison
supplies an opening on those same rewards. Otherwise refining the
remaining phase gives a fixed target from the three-player cycle.
On one completely specified table in this family, total terminal regret
has a strictly positive infimum over stationary profiles. An equilibrium
opening in which any player quits surely is also ruled out, even with
an arbitrary continuation after a refusal.
[All eleven entries and the explicit table](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-nonstationary-child-and-every-row-of-player-0) ·
[Independent review of existence and the stationary gap](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_CODEX_CLOCK_VARIATION.md#all-eleven-entrant-receipts-and-the-explicit-stationary-gap)

At **every hard W1 singleton magnitude** there is a nonempty open set
in the 33 higher rewards of players 1, 2 and 3 on which *every*
assignment of player 0's eleven higher rewards gives UE. Choose the
three rows once; their allowed neighborhood and the two large passive
rewards used in its construction are independent of player 0's entire
row. The strategy may depend on that row. In one case a pair quits for
sure. Otherwise player 0 may mix at two dates of a three-date cycle.
The proof checks the waiting inequalities when either mixing probability
is zero. At each hard magnitude, with all four own singleton rewards
set to one, there are games in this family with a strictly positive
stationary regret floor. At the printed magnitude a game in the family
also excludes every opening with a sure quitter. The three controlled
rows are still required to lie in the specified open set.
[Open set for three rows with player 0's row unrestricted](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#two-entry-dates-on-an-open-set-of-incumbent-rows-at-every-hard-w1-magnitude) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_CODEX_CLOCK_VARIATION.md#two-entry-dates-with-33-open-incumbent-coordinates)

A second W1 construction tests the rewards as supplied. It gives UE for every
choice of player 0's eleven higher rewards when the singleton test $S\ge0$
and the stated joining-reward guards hold, together with either test in (5). At the
printed magnitude it works with all six passive rewards to the other players
at pairs involving 0 set to zero. There is a completion on which player 0
can profit by entering the original three-player cycle, every stationary
profile has terminal regret bounded away from zero at unit own levels, and every
opening with a sure quitter fails. A three-date cycle with players 0 and 3
both mixing at one date gives a uniform equilibrium on those same rewards.
[Reward tests and example](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#one-finite-03-return-without-a-large-passive-price) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md)

### W1 at the first significant quitting date

A hypothetical W1 counterexample imposes a restriction on finite deadline games
of **every length**. Consider continuations where the other three players have
zero regret and player 2 quits alone with positive probability. Minimize player
2's regret divided by that probability, then choose a minimizer with least
regret. Write $r$ for that ratio and use this continuation's best-deviation payoffs when
everyone passes. Fix any threshold in $[0,r)$. If the bonus paid to
player 2 for quitting alone stays between zero and that threshold, every
sufficiently accurate finite equilibrium has arbitrarily small exit probability.
The required accuracy works for all lengths and all such bonus schedules. At
the critical bonus $r$, the conditional fraction of solo-2 exits in any limit
with positive exit probability is at least the original continuation's solo-2
probability. Finding arbitrarily accurate finite equilibria with exit
probability bounded away from zero below a fixed threshold would therefore
rule out this candidate counterexample.
[Finite-deadline theorem](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#a-uniform-bound-over-every-finite-horizon) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md)

At this same minimizing continuation, the three other players' best-deviation
payoffs are all strictly positive after centering. The minimum ratio is also
strictly smaller than the ratio at the canonical diffuse singleton profile.
These restrictions hold at every hard W1 magnitude with arbitrary higher rewards.
[Strict inequalities and proof](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#strict-child-caps-at-the-selected-source) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#strict-child-caps-and-the-original-singleton-axis)

The same minimizing continuation has an opening date, obtained as a limit with
vanishing probability of any earlier exit, where at least two players may quit.
At least one is among players 0, 1 and 3. Each of those three who moves mixes
strictly and receives exactly its positive best-deviation payoff by quitting.
If player 2 moves, its immediate Quit payoff is between $b_2-rH_2$ and $b_2$,
where $H_2$ is the probability its rivals all wait at that date. This pins the
opening offers to the same payoffs used by the finite-deadline theorem. The
remaining comparison concerns waiting. In the actual game a player who waits
may reach the *post-date* continuation, whose best-deviation payoff can
differ from the payoff for passing in the finite game.
[Opening date and waiting comparison](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#an-incoming-product-at-the-same-strictly-positive-ratio-source) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md#review-of-the-incoming-product-at-the-ratio-source)

This gives a sufficient test on **twelve of the 44 higher rewards** at every
hard W1 singleton matrix. Only players 2 and 3 have any restricted entries.
There are eight of them in row 3 and four in row 2, or the exclusions can be
applied in reverse order. All 32 other entries can be assigned independently,
including both complete higher-reward rows of players 0 and 1. The specified
signs force 0 and 1 to be the only active players at the first significant
quitting date of a hypothetical counterexample. Their payoffs there determine
new quitting probabilities that make both indifferent at the original
best-deviation payoffs. Four corner checks ensure that 2 and 3 prefer waiting.
This gives a nonblank one-date Nash equilibrium at precisely the payoffs where
the finite-deadline theorem excludes one. On the printed example both outsiders
would profit from joining if 0 and 1 quit for sure.
[The twelve entries and the example](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#returning-the-hostile-child-pair-at-the-same-caps) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#returning-the-pair-01-at-the-selected-caps)

The comparison also works on some games where **all four players can have
positive offers from quitting**. One test requires only player 1 to be active
at every possible first significant date. Its immediate payoff bounds one of
the two proposed quitting odds. A second test chooses a pair from each
possible set of active players and bounds both odds using the payoffs to
players who actually quit. On a printed W1 table the second test proves UE
even though every opening with a sure quitter fails, including with arbitrary
play after a refusal. Existence of a proper stationary equilibrium on that
table is open in this comparison.
[One bounded odd](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#allowing-both-outsiders-to-act-with-only-child-1-required-at-the-entrance) ·
[Review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#one-sided-strip) ·
[Two bounded odds and example](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-bounded-odds-rectangle-even-when-all-four-owners-can-act) ·
[Review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md#review-of-the-support-dependent-bounded-rectangle-and-no-sure-example)

A separate result permits *every* higher reward of player 2 after fixing
the other three rows under explicit inequalities. It compares player 2's
incentive to join the proposed mixed pair with the actual responses of 0 and 1
when 2 quits surely. If 2 can gain by entering and both pure responses fail,
their mixed response gives a sure opening for 2. Player 3 must prefer waiting
at the specified responses. A private deadline after a refusal bounds every
deviation by 2 and gives the same original payoff target for all accuracies.
The printed example meets the row conditions strictly. This covers a different
unrestricted player from the three-date construction for player 0.
[All eleven higher entries of player 2](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#a-sure-debtors-three-responses-cover-its-entire-raw-payoff-row) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#sure-debtor-responses)

### W1 by incentives to join a singleton exit

Draw an arrow from player $j$ to player $i$ when $i$ strictly prefers
joining $j$ to letting $j$ quit alone. This graph depends on the actual
pair rewards. If a vertex has no outgoing arrow, that player can quit
surely and the singleton payoff is a uniform-equilibrium target. After a
refusal, a player whose solo exit pays the deviator less than its own
singleton can use a private deadline. If every vertex has an outgoing
arrow, the graph contains a cycle. The possible shortest cycle lengths on
four vertices are two, three and four. A two-cycle supplies the two strict
joining comparisons used above. The other inequalities for that pair still
have to be checked.
[Singleton strategy and graph reduction](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-bounded-odds-rectangle-even-when-all-four-owners-can-act)

When there is no two-cycle, a directed triangle supplies three mixing
equations. Each solves for one rival's quitting odds in terms of the
other's. The signs of the three gains from joining the other two players
can give a positive solution. Eight corner inequalities then suffice for
the fourth player to wait. At the printed W1 magnitude this proves UE for
a game where every singleton has an invader, every pair lacks a reciprocal
gain, and the fourth player strictly prefers joining if the whole triangle
quits for sure. The argument uses the triple and grand rewards of the
supplied game. A triangle by itself does not imply its conditions.
[Triangle conditions and example](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#returning-an-oriented-triangle-using-its-supplied-triple-receipts) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md#review-of-the-oriented-triangle)

Suppose the three rows supply a mixed triangle solution at each positive
candidate continuation, with a common upper bound on the quitting odds.
If those players also have suitable responses when the fourth player quits
surely, its **entire row of eleven higher rewards** can be chosen after
the other three rows. Seven responses suffice on an open family
at each hard W1 magnitude. Their distributions over the seven possible
nonempty subsets of the triangle account for the exit distribution at the
proposed mixed opening. If the fourth player would rather join that opening,
one of the seven responses makes it willing to quit surely. For a fixed
opening and continuation, the exact test uses the convex hull of the response
distributions conditional on a nonempty exit. The theorem does not supply
those responses for arbitrary choices of the three triangle rows.
[Seven responses, open family and convex-hull criterion](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-triangle-covering-the-complete-outsider-row-through-seven-responses) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md#review-of-the-seven-sure-outsider-responses)

There is also a stationary construction for an unrestricted fourth row
when three players' quitting odds satisfy opposite strict inequalities on
the faces of a box. It uses the actual value of always waiting against the
stationary rivals. That value lies between the player's smallest and largest
passive exit rewards, independently of the fourth player's rewards. At every
hard W1 magnitude this gives an open family of three fixed rows with all
eleven higher entries of the fourth row free. On a printed completion, the
fourth player would enter both nonblank solutions of the three-player game
at a specified positive continuation. Every opening in which any player
quits surely fails, whatever continuation is prescribed after a refusal.
The original game has a stationary uniform equilibrium in which all four
quitting probabilities are strictly between zero and one.
[Stationary construction and separating example](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#following-the-entrant-across-actual-stationary-profiles) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md#review-of-the-actual-stationary-entrant)

If every singleton has an invader and neither a reciprocal pair nor a triangle
exists, the graph is exactly a directed four-cycle. Suppose all other pair
increments are strictly negative and everyone loses from joining a group of
two or more quitters. A convex feasibility test then determines exactly whether
a given strictly positive continuation admits a nonblank one-date Nash
equilibrium. Some W1 games **fail this test at every positive continuation
and still have UE**. At every hard magnitude there is a table on which all
four players quit independently with probability one half per date. Its
signed equilibrium target for each player is its own singleton payoff minus
seven. At any fixed positive continuation, truncating this strategy after
$n$ dates gives exit probability $1-16^{-n}$ and regret of order $8^{-n}$.
An open family also admits nearly certain exit using the four-phase solo
calendar, with all sixteen passive higher rewards arbitrary when the joining
increments are held fixed. For other tables with this graph the long-horizon
existence argument remains open.
[Four-cycle test and examples](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#positive-cap-openings-on-a-directed-four-cycle) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#the-adverse-four-cycle-and-the-finite-horizon-obstruction)

On the adverse four-cycle branch where the one-date test fails at *every*
strictly positive continuation, a hypothetical counterexample must reach a
particular continuation with positive probability. After its first significant
quitting date, at least one of the three players other than player 2 has a
strictly negative best-deviation payoff, or player 2's best-deviation payoff
has fallen below the minimum ratio $r$. These are centered payoffs on the
same play. When player 2 waits surely at that date, the negative payoff is
in one of the other three rows. At those post-date payoffs the opening's
survival probability is the smallest limiting survival achievable by
arbitrarily accurate equilibria of finite deadline games of any length.
When player 2 mixes, the proof gives an attained bound over the other three
players' Nash responses at the actual continuation. The later continuation
can have a larger debt than the one initially selected.
[Post-date alternatives and optimization](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#pricing-the-physical-tail-after-the-incoming-date) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#the-post-date-price)

Two of the six possible directed four-cycles force **at least three active
players** at the first significant date of any counterexample in the adverse
branch. These are $0\to1\to2\to3\to0$ and $0\to2\to3\to1\to0$ in
printed W1 labels. In either orientation, if player 2 waits at that date,
player 3 must receive a strictly positive reward for joining 01 and a still
higher reward for letting 01 quit without it (in its centered row).
[Support test](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#which-incoming-supports-can-an-adverse-four-cycle-have) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_GLOBAL_CASE_SPLIT.md#review-of-possible-incoming-supports-on-the-four-cycle)

For the reverse cycle $0\to3\to2\to1\to0$, two explicit inequalities
are necessary and sufficient for a particular three-player construction.
Players 1, 2 and 3 take turns as the only possible quitter, and may spread
a turn over several dates. When the inequalities hold, these schedules
give a uniform equilibrium for arbitrary signed own levels. All sixteen
passive higher rewards and all rewards for participating in triple and grand
exits are arbitrary. At the printed magnitude the test succeeds even with
$J_{30}=J_{23}=J_{13}=1$, contrary to all three sign conditions in the
earlier four-player construction. At the same magnitude, taking
$J_{01}>0$ and $J_{30}>0$ defeats both this three-player
schedule and the four-player forward schedule.
[Sharp three-player test and examples](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#a-sharp-three-solo-replacement-when-the-four-solo-order-fails) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#the-reverse-cycle-123-child)

When $J_{30}>0$ and at least one original own singleton payoff is positive,
the **same two inequalities decide the entire vanishing-collision case**.
Here the four cycle increments are positive and the other eight pair
increments are negative. If the test
passes, the three-player schedule gives a fixed uniform-equilibrium payoff
and has zero probability of a simultaneous first exit. If it fails, there is
a table-dependent positive lower bound such that every behavioral profile
with sufficiently small terminal regret has at least that probability of a
simultaneous first exit on some single date. The date may depend on the
profile. The necessity proof permits nonperiodic strategies, arbitrarily
many dates and changes of order as the accuracy improves.
[The all-profile dichotomy](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#deciding-all-vanishing-collision-profiles-on-the-reverse-cycle-when-3-strictly-benefits-from-joining-0) ·
[First independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#arbitrary-reverse-cycle-profiles-with-vanishing-collisions) ·
[Second independent review](../feedback/GLOBAL_CASE_SPLIT__REVERSE_CYCLE_VANISHING_COLLISIONS__BY_FOURTH_WITNESS.md)

On the side requiring collisions, there is a solved open set in the full
space of 44 higher rewards at **every hard W1 singleton magnitude**. Its
calibration has a stationary equilibrium with all four quitting probabilities
equal to one half. An arbitrarily small change in the passive rewards and
their matching participating rewards makes the stationary equations locally
invertible. A nearby proper equilibrium then exists under arbitrary small
changes of all 44 entries. Existence outside the proved regions on the
compulsory-collision side remains open.
[Open family on the compulsory-collision side](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#an-open-solved-set-on-the-compulsory-collision-side-at-every-hard-magnitude) ·
[Independent review](../feedback/GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE__BY_RECIPROCAL_INTERIOR.md#an-open-solved-family-requiring-collisions)

On the different strict cycle $0\to2\to3\to1\to0$, assume $J_{20}>0$
and at least one positive own singleton payoff. Low-regret profiles can have
vanishing probability of a simultaneous first exit **if and only if** some
player $j$ and some hazard $0<\theta\le1$ satisfy
$\theta J_{ij}\le G_{ij}$ for all three rivals $i$. Here $G_{ij}$ is
player $i$'s centered payoff when $j$ quits alone, and $J_{ij}$ is its
centered payoff when it joins $j$. Passing the test gives the singleton
payoff as a fixed UE target. If every player fails, then at sufficiently
small terminal regret a single date must carry a positive probability of
simultaneous first exit, bounded away from zero on that table. There are
no restrictions on rewards against two or more quitting rivals. After all
43 other higher rewards have been fixed, every sufficiently large $J_{20}$
also gives a stationary uniform equilibrium with all four hazards proper.
Its threshold may depend on those 43 rewards. On the compulsory-collision
side, existence at smaller $J_{20}$ still needs a construction.
[Singleton test and the positive-price tail](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md) ·
[First independent review](../feedback/RECIPROCAL_INTERIOR__POSITIVE_TWENTY_JOINING_RECEIPT__BY_FOURTH_WITNESS.md) ·
[Second independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_BOUNDARY_FACE.md)

The singleton test extends to three orientations. Write the cycle as
$0\to m\to p\to q\to0$, with $(m,p,q)$ a rotation of $(1,2,3)$.
Assume $J_{m0}>0$, strictly negative increments on the other eight edges,
and at least one positive own singleton payoff. On each of these three
orientations, preassign the forty higher rewards outside the four marked
joining rewards, respecting the graph signs. Once all four marked rewards
are sufficiently large, in any proportions, the game has a stationary UE
and every sufficiently accurate profile must have a simultaneous first
exit on some single date with probability bounded away from zero. The
threshold can depend on the forty fixed entries. At the printed W1
magnitude there are two explicit completions with each marked reward equal
to 20. In the first, everyone quitting on the first date is an equilibrium.
In the second, every player independently quits with probability one half
on every date, and every opening in which some player quits for sure fails.
Both games require collisions. The general existence question below the large-price
threshold remains open where the singleton test fails.
[Three orientations and the finite examples](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#three-rotations-of-the-incumbent-cycle) ·
[First independent review](../feedback/RECIPROCAL_INTERIOR__POSITIVE_TWENTY_JOINING_RECEIPT__BY_FOURTH_WITNESS.md) ·
[Second independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md)

For hard W1 with exactly four strictly positive joining increments forming
a directed cycle through all four players, all six orientations now have
tests for the existence of profiles with both terminal regret and total
first-exit collision probability tending to zero. Assume at least one
positive own singleton. Four orientations use the singleton test above,
with no further sign restriction on the participating pair receipts.
The other two assume a positive centered joining payoff to the player
immediately following 0 when it joins 0, and use explicit inequalities for
a schedule in which players 1, 2 and 3 take turns quitting. All 32 higher rewards outside the
twelve participating pair receipts are free. Passing any test constructs a
fixed uniform-equilibrium payoff. On failure, some one date must carry a
positive probability of simultaneous first exit bounded away from zero for
all sufficiently accurate profiles. Whether such profiles exist on the
uncovered games is open.
[Six orientations and the three-player schedules](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#the-other-three-orientations-and-the-signed-phase-2-comparison) ·
[Four orientations without an extra sign restriction](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#four-increment-orientations-without-an-extra-receipt-sign) ·
[First independent review](../feedback/RECIPROCAL_INTERIOR__POSITIVE_TWENTY_JOINING_RECEIPT__BY_FOURTH_WITNESS.md) ·
[Second independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md)

For the two W1 four-cycles with edge $0\to2$, a further original-payoff
existence theorem reduces the four marked joining rewards to a **bounded
box**. Fix the hard singleton matrix and the forty other higher rewards
with the stated strict nonedge signs. There is a finite $H$ such that if
any one of the four marked rewards exceeds $H$, there is a stationary
uniform equilibrium, whatever the sizes of the other three marks above
their prescribed lower bounds. This applies to arbitrary signed own
singletons. For each of the other four cycle orientations, the same
conclusion holds when the large marked reward is paid for joining player
1, 2 or 3. The bound depends on the fixed forty entries and the singleton
matrix. Inside the box, the total stationary index of all nonblank roots
is zero, so the exterior existence argument gives no continuation there.
[Four-price exterior and the index inside the box](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-bounded-four-price-box-when-player-2-is-the-successor-of-0) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md#the-bounded-four-price-box)

A W1 result with **no joining-graph restriction** leaves twenty-one
higher receipts simultaneously free over all real numbers. At any hard
singleton magnitude, choose either player 1's reward for joining 2 or its
reward for joining 3 as the variable price. Fix the other twenty-two
relevant higher receipts arbitrarily. For every sufficiently large choice
of the price, player 0 waits while players 1, 2 and 3 use proper stationary
quitting probabilities. This profile and its fixed equilibrium payoff apply
to every assignment of the twenty-one receipts paid to players 1, 2 or 3
at nonsingleton exits involving 0. A deviation by any of those three
players still faces a waiting player 0. A deviation by 0 uses only its own
row. At bounded prices there are examples where every stationary solution
with silent player 0 is invaded.
[Stationary construction and payoff independence](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#prescribing-forty-two-higher-entries-before-the-full-real-line) ·
[Finite-price obstruction](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-finite-obstruction-to-prescribing-every-incumbent-mark-in-the-silent-stationary-construction) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md#a-fixed-silent-player-and-twenty-one-free-entries)

Another W1 result covers an entire real line of player 2's reward for
joining 0 even when the solving profile changes with that reward. Fix
forty-two other higher receipts, leaving this reward and player 0's
receipt at the exact coalition $\{0,1,3\}$ free. Suppose either 0 or 1
strictly prefers joining 3 to waiting when 3 quits for sure. For all
sufficiently large choices of the designated coalition receipt, **every
real value** of the reward for joining 0 gives a signed uniform-equilibrium
payoff. The threshold is uniform over that real line. This covers both
four-cycle orientations with $0\to2$, including intermediate and arbitrarily
negative values of the free pair reward. Other supplied data can satisfy
the same strict joining condition without having either cycle.
[Two price ranges and their overlap](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#a-full-real-j20-line-by-switching-between-a-negative-price-triple-and-a-large-price-exterior) ·
[The opposite ordering and the equality case](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#the-other-02-cycle-and-the-tie-between-normalized-guards) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md#the-behavioral-obstruction-and-the-two-unbounded-prices)

The other singleton-3 comparisons also admit a full real line. If neither
0 nor 1 strictly prefers joining a sure 3 and player 2 also prefers to wait
or is indifferent, a sure 3 already gives a uniform-equilibrium payoff.
If only 2 strictly prefers joining a sure 3, use player 0's payoff at
$\{0,2,3\}$ as the variable reward. Once that reward is sufficiently
large, every real $J_{20}$ is solved. Thus at **every** hard W1 magnitude
and for all original payoff data, the singleton-3 comparisons select a
sufficient choice between two triple-coalition rewards, or give an
equilibrium immediately. For either choice, the unselected reward is one
of the forty-two entries fixed before the threshold is chosen. The proof
covers equality of the quiet player's comparison and arbitrary relative
growth of the two unbounded rewards. Games below the selected threshold
remain open in general.
[Complete choice of reward](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#pricing-the-actual-invader-of-singleton-3-including-equality-of-a-quiet-guard) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md#pricing-the-sole-invader-of-singleton-3)

In fact one can **always select player 0's receipt at $\{0,2,3\}$** at
every hard W1 magnitude. Fix forty-one higher entries arbitrarily and a
finite lower bound on player 0's receipt at $\{0,1,3\}$. Once the
$\{0,2,3\}$ receipt is sufficiently large, the game has a uniform
equilibrium for every real $J_{20}$ and every $\{0,1,3\}$ receipt above
that lower bound, independently. The uniform threshold does not require a
sign test on the forty-one fixed entries. The proof checks simultaneous
growth at different rates.
[Independent variation of the two triple receipts](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#allowing-an-independently-large-second-row-0-premium) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md#an-independently-large-undesignated-premium)

A finite W1 construction alternates players 1 and 3 on one date with
0 and 2 on the next. It applies when both members of pair 02 prefer
joining their mate's sure exit to waiting, player 3 prefers joining 1,
and player 1 prefers waiting when 3 quits. All four rewards for waiting
through an exit by the opposite pair may be preassigned arbitrarily.
The proof supplies a profile satisfying each player's incentive comparison
on its assigned date. Either all four players mix, or player 0 waits
while the other three mix on the same original rewards. Four more
inequalities check whether anyone wants to quit on the other date.
Passing them gives a fixed uniform-equilibrium payoff. Twenty-four higher
receipts do not enter any unilateral comparison. At the printed matrix
there is an explicit solution with each assigned quitting probability
equal to one half and both of the player-0 triple rewards above equal
to zero. The strict comparisons persist under small changes in payoffs.
[Finite paired dates and the transition to three players](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#two-paired-dates-at-finite-w1-receipts-with-a-same-table-child-at-the-only-boundary) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_SEVEN_POSITIVE.md#finite-paired-dates-with-the-silent-owner-handoff)

On a nonempty open set of the forty other higher rewards at the printed
W1 matrix, all four rewards for quitting on the opposite pair's date
can be prescribed **independently anywhere in the real numbers**. If
the original alternating-pair profile fails one of its four comparisons,
there is an equilibrium in which the player with that incentive quits
for sure and the two players in the opposite pair mix. Their response
and the sure player's comparison to refusing are evaluated at the same
table. The sufficient ranges for the two constructions overlap. Every
singleton volunteer and every pure three-player opening fails throughout
this family. Extending this argument to arbitrary assignments of the
forty fixed rewards requires a successor whose incentives hold there.
[Four unrestricted entry rewards and the mixed responses](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#four-arbitrary-opposite-date-entry-receipts-at-original-finite-data) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_FINITE_INTERIOR.md)

A different W1 schedule uses a joint opportunity for 0 and 2 followed by
individual opportunities for 3 and 1. If 0 drops out of the joint date,
the proof tests its actual payoff from waiting through the resulting
three-player schedule. At every hard matrix, one finite sufficient
condition uses only nine higher receipts, leaving the other **thirty-five
independently arbitrary**. It requires $J_{20}\ge0$, a specified lower
bound on $J_{02}$ calculated from the singleton entries and player 3's
passive reward at 02, and six nonpositive joining receipts of players
1 and 3 at the joint date. By splitting the two individual opportunities
into smaller quitting probabilities, the proof allows every joining
reward on those individual dates to be arbitrary.
[Exact finite bound and subdivision](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#removing-all-six-solo-date-comparisons-at-finite-receipts) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_FINITE_INTERIOR.md#nine-prices-after-subdividing-the-two-scheduled-solo-phases)

Both participants' rewards at 02 can instead range independently over the
entire real plane at every hard W1 singleton matrix. Twelve restrictions on
other joining rewards suffice. Their bounds depend only on the singleton
matrix. The other 32 higher receipts, including all sixteen passive ones,
are independently arbitrary. The proof chooses among a sure exit by 0,
a three-player schedule, and a schedule with 0 and 2 mixing on one date.
[Twelve inequalities and proof](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#every-real-value-of-both-matched-02-receipts-at-finite-original-data) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_FINITE_INTERIOR.md#a-same-table-solution-across-the-whole-matched-02-joining-plane)

For a supplied recurring solo phase, a finite linear-feasibility test
decides whether it admits subdivisions with arbitrarily small gains
from joining, including when a waiting player's continuation is negative.
It fixes the aggregate hazard, endpoint payoffs and the other dates.
Thus a failed test identifies a phase where changing only its subdivision
cannot work.
[Exact subdivision test](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#deciding-all-subdivisions-of-a-supplied-proper-solo-phase) ·
[Independent review](../feedback/RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW__BY_FINITE_INTERIOR.md#exact-feasibility-of-subdividing-one-proper-solo-phase)

### Identifying the same class across files

`W8` means the eighth printed integer witness. Its canonical positive-column
masks are `(2,5,9,2)`, the **19th** entry of Lean's `strictClasses`.
The witness matrix and a paper's calendar can also use different player
labels. Match the masks first, then check the player permutation before
transporting a coalition-specific reward or guard. The following indices are
one-based in both sources. [Witness matrices and canonicalization](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) ·
[Lean census](../../Research/Quitting/FinFourSingletonSignCensus.lean) ·
[Row-mask convention and full list](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

| Printed witness | W1 | W2 | W3 | W4 | W5 | W6 | W7 | W8 | W9 | W10 | W11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Position in `strictClasses` | 7 | 1 | 10 | 2 | 13 | 12 | 3 | 19 | 4 | 5 | 9 |

| Printed witness | W12 | W13 | W14 | W15 | W16 | W17 | W18 | W19 | W20 | W21 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Position in `strictClasses` | 16 | 18 | 17 | 8 | 14 | 11 | 15 | 21 | 6 | 20 |

The printed W19 payoff matrix used for the nonstationary construction
has row masks `(8,12,3,6)`. To use a result stated at the canonical W19
masks `(2,12,9,6)`, exchange players 1 and 3 in both the recipient and
the quitting coalition. The pair 02 and the triple 013 are preserved as
sets, but the printed reward $J_{30}$ is the canonical $J_{10}$.
[Printed payoff matrix](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#the-opposite-passive-pair-price-and-a-positive-ray-requiring-nonstationarity) ·
[Canonical W19 source](ASTRA_RESELECTION__INCOMING_JOINT_ROW_AT_THE_SOLE_DEBT_MINIMUM.md)

### Results and open questions by route

The linked notebooks contain ordinary mathematics. The review links identify
the sections independently checked. For the hypotheses of a Lean theorem,
follow its declaration in the [project frontier](../../docs/FRONTIER.md).

| Look here when working on | Result to reuse | Question left by that result |
| --- | --- | --- |
| W1, player 0 can profit from joining a cycle run by 1, 2 and 3 | On part of the negative-`S` region, a joint opening by 0 and 2 followed by solo dates for 3 and 1 produces an equilibrium on the same table. The sufficient inequalities leave 29 higher receipts free. Both a sparse and a dense example violate two waiting tests on the earlier three-player cycle. For the dense table an [exact rational checker](../experiments/ASTRA_COALITION_MASS__W1_DIFFERENT_PAIR.py) excludes every nonblank stationary support and every sure opening. [Construction and example](ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE.md#a-different-joint-pair-at-the-invaded-child-with-negative-s) · [Review](../feedback/ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE__BY_ASTRA_NEUTRAL_DATES.md#switching-the-joint-pair-on-the-invaded-child) · [Sparse theorem](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md) | Two [successive thresholds](ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE.md#a-second-successive-switch-on-the-same-price-line) admit player 1 at the 02 opening and then player 0 at the final solo-1 date. Only one payoff varies. On an open set of other entries the pair schedule and a stationary equilibrium together cover that whole real price line. The stationary equilibrium already covers both crossings on the calibration. Which further original tables can be reached by a change of support? |
| W9, two specified payoff rows and two unrestricted rows | A condition on the first two rows over a square of outsider quitting probabilities gives UE for all completions of the other two rows. At every hard W9 magnitude this includes an open set on which every sure opening fails and the construction gives a stationary equilibrium with at least two properly mixing players. [Fixed-point argument](ASTRA_NEUTRAL_DATES__A_STATIONARY_RETURN_OUTSIDE_A_SQUARE_OF_OUTSIDER_HAZARDS.md) · [Review](../feedback/ASTRA_NEUTRAL_DATES__A_STATIONARY_RETURN_OUTSIDE_A_SQUARE_OF_OUTSIDER_HAZARDS__BY_ASTRA_COALITION_MASS.md) | Which tables without a stationary equilibrium admit a nonstationary continuation at the boundary of the square? |
| W1, joint and successive openings by players 0 and 1 | A joint opening gives UE when both pair members' receipts at 01 meet their respective foreign-singleton thresholds and nine joining receipts are nonpositive. This leaves 33 higher receipts free. For each supplied four-phase forward root, five inequalities on six joining receipts decide exactly when subdividing its phases can give arbitrarily small regret. The other 38 higher receipts are free. Four joining receipts previously required to be nonpositive can be strictly positive together. Both results hold at every hard W1 magnitude. [Proof and precise inequalities](ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE.md) · [Independent review](../feedback/ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE__BY_ASTRA_NEUTRAL_DATES.md) · [Sharp subdivision test](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md) · [Subdivision review](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_CODEX_CLASS_BRIDGE.md) | Opening with 1 and 3 together gives an open family at every W1 magnitude and leaves 31 higher receipts free, including all three for joining player 0. Four independently positive receipts can defeat both the forward order and this exact opening. For every choice of these four values, opening with 0 and 3 together succeeds on an open set of the remaining receipts. Which construction covers the rest at the original prices? [Two changes of opening](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md#a-joint-13-opening-when-the-forward-order-fails) · [Independent review of both](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_ASTRA_CLOCK_RETUNING.md) |
| W1, changes to 18 higher rewards in two payoff rows | Fix a baseline table at a hard W1 singleton magnitude. In row 0 raise any of its seven higher rewards for participating and lower any of its four higher rewards for waiting. Make the same types of changes to the seven higher rewards in row 3 whose coalition contains player 0. If any row-0 change is sufficiently large, a stationary equilibrium exists uniformly over all the other changes in these directions. In the negative-`S` singleton region any of the 18 changes can be the large one. [Original-payoff theorem](CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE.md) · [Independent review](../feedback/CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE__BY_CODEX_CADENCE.md#the-additional-eighteen-coordinate-statement) | The threshold depends on the baseline, including the 26 other higher rewards. Even in the negative-`S` region the bounded part of this set of changes remains open. At other magnitudes the argument also leaves cases with large changes only in row 3. |
| W9, a fourth player who wants to join a three-player equilibrium | A finite comparison of three candidate first-exit distributions with the incumbents' Nash opening when the entrant quits surely selects an implementable private opening. At every hard magnitude an open set of incumbent rewards satisfies the comparison for all eleven higher receipts of the entrant. [Selection argument and example](ASTRA_NEUTRAL_DATES__AN_ENTRANT_AGAINST_THREE_DIFFERENT_CHILD_LAWS.md) · [Independent review](../feedback/ASTRA_NEUTRAL_DATES__AN_ENTRANT_AGAINST_THREE_DIFFERENT_CHILD_LAWS__BY_ASTRA_COALITION_MASS.md) | Which continuations give UE when every sure opening fails? |
| W1, positive regret and singleton exits | A hypothetical counterexample has a limit of absorbing calendars on which the other three players have zero regret. Player 2's best deviation payoff, multiplied by the probability that player 2 quits alone at the first exit, bounds player 2's strictly positive regret from above. The construction uses the printed W1 labels and centered payoffs. [Weighted first-exit argument](ASTRA_COALITION_MASS__WEIGHTED_FIRST_EXIT_AT_A_W1_MINIMUM.md) · [Independent review](../feedback/ASTRA_COALITION_MASS__WEIGHTED_FIRST_EXIT_AT_A_W1_MINIMUM__BY_ASTRA_NEUTRAL_DATES.md) | Can the calendar be changed before this exit to reduce player 2's regret while preserving the other three players' incentives? |
| W8, three joining rewards | On the specified additive base, all three rewards on 03, 13 and 013 can vary independently over the reals. The continuum proof combines a payoff comparison with certified intervals. [Proof](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md) · [Review](../feedback/CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT__BY_ASTRA_TRIPLE_ARM.md) | Which comparisons survive when the other recipients' actual rewards change? A paired reset supplies one construction with nonadditive core rows and a fourth active clock. [Core reset notebook](ASTRA_INTERPOSED_PAIR__RESETTING_TWO_NONADDITIVE_CORE_ROWS_ON_WITNESS_EIGHT.md) |
| W8, arbitrary fourth recipient with the other rows fixed | All constant-sign and downward-crossing diagonal joining offers are covered. On the upward branch, the bounded-price certificates and the necessary conditions for prices going to infinity address different cases. [Constant-sign proof](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md) · [Downward proof and upward bounds](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md) · [Review](../feedback/ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT__BY_CODEX_PRICE_SIMPLEX.md) | Can the large gaps in rewards for waiting versus joining, required at the end of the pulse-merger proof, support a four-player date on the original table? For bounded and singular cases check the [joining cube](CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE.md), its [review](../feedback/CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE__BY_ASTRA_PULSE_MERGER.md), and the [high-curvature proof](CODEX_PRICE_SIMPLEX__LATE_PARTIAL_IMPULSES_AT_HIGH_CURVATURE.md). |
| W2 and W9, solo and joint dates | W2 has a finite collision-free test under positive core-mate joining rewards. For hard W9, failure of the solo test on the vanishing-collision branch forces substantial dates for all four owners. A separate construction allows two outsiders to choose when to join a prescribed pair. [W2 test](ASTRA_RECIPROCAL_ORDER__A_FINITE_TEST_WITH_DIFFUSE_CORE_PREFIXES.md) · [W9 material dates](ASTRA_RENEWABLE_PATH__FOUR_REQUIRED_SOLO_DATES_ON_THE_MATCHED_CLASS.md) · [W9 joint-date construction](ASTRA_STAGGERED_CLOCKS__TWO_PASSIVE_PAIR_PRICES_AND_SEPARATE_MATE_DATES.md) · [Scoped review](../feedback/ASTRA_STAGGERED_CLOCKS__TWO_PASSIVE_PAIR_PRICES_AND_SEPARATE_MATE_DATES__BY_ASTRA_MIDDLE_ENTRY.md) | When collisions are compulsory, which pair or larger coalition can actually recur at the supplied rewards? A three-clock repair away from an obstructed four-player date works for an entire grand-reward family under additional nongrand hypotheses. [Four grand prices](ASTRA_GRAND_FOLD__FOUR_THREE_CLOCK_EQUILIBRIA_AWAY_FROM_A_RECURRENT_GRAND_EXIT.md) |
| W2, W3 and W12, earlier and later deviations | A minimizing argument tracks a rival's original stopping test throughout a private clock revision. W3 also has an example where two revisions increase a chosen singleton's probability and reequilibrating the rivals reverses the gain. [Ordered-debt proof](ASTRA_ORDERED_DEBT__AN_ORIGINAL_RIVAL_RESPONSE_ON_THREE_STRICT_CLASSES.md) · [Review](../feedback/ASTRA_ORDERED_DEBT__AN_ORIGINAL_RIVAL_RESPONSE_ON_THREE_STRICT_CLASSES__BY_ASTRA_PULSE_MERGER.md) · [W3 retiming example](ASTRA_DIRECTED_SORT__PRIVATE_RESPONSES_AT_A_COMMON_SINGLETON_PRICE.md) | If the supremum of the pair-order score is below one, can its maximizing law produce UE? Zero higher rewards already permit a solved game below that endpoint. An argument that changes the rivals needs to justify the new incentives. |
| W12 and W19, payoff changes and return to the original table | W12 has an independently reviewed stationary existence result outside a bounded disk in two reward coordinates, including an example obstructing direct transfer. W19 has separate results for a named pair and recurrent triple exits under matched reward changes. [W12 exterior](ASTRA_INTERIOR_DEGREE__MACROSCOPIC_STATIONARY_EQUILIBRIA_ON_THE_W12_PRICE_EXTERIOR.md) · [Review](../feedback/ASTRA_INTERIOR_DEGREE__MACROSCOPIC_STATIONARY_EQUILIBRIA_ON_THE_W12_PRICE_EXTERIOR__BY_ASTRA_PRODUCT_STRATEGY.md) · [W19 named pair](ASTRA_NAMED_PAIR__A_POSITIVE_STATIONARY_EXTERIOR_AND_A_FINITE_W19_PRICE_RETURN.md) · [Grand boundary](ASTRA_GRAND_BOUNDARY__ALL_FOUR_PRIVATE_SURVIVALS_AND_A_PRESCRIBED_TRIPLE.md) | Which construction supplies a return at the original intermediate price? The three-price W8 proof above is an example where a separate nonstationary argument fills the interior. |
| W14, actual refusal continuations | Sure volunteer and proper mixed constructions cover different original tables. There are open families where every tested sure opening fails but alternating pairs give an exact equilibrium. [Volunteer choice](ASTRA_CORE_VOLUNTEERS__CHOOSING_THE_SURE_PLAYER_AFTER_TWO_OUTSIDERS_RESPOND.md) · [Excised-corner construction](ASTRA_EXCISED_CORNER__TWO_PARTICIPATING_PRICES_ON_THE_HOSTILE_PAIRS.md) · [Period-two example and review](../feedback/ASTRA_DUAL_HEAD__A_COMMON_PROPER_JOINT_OPENING_IN_THE_NEGATIVE_RECIPROCAL_CLASS__BY_ASTRA_EXCISED_CORNER.md) | At every hard W14 magnitude there is a completion with an equilibrium in which all four quit with probability one half each date. It excludes every sure opening. Starting from the equilibrium at the modified rewards in this example, retaining even one observer’s opening probability keeps original regret bounded away from zero, however the other three players and all later play change. [Construction](ASTRA_CLOCK_RETUNING__BOTH_OBSERVERS_MUST_CHANGE_ON_WITNESS_FOURTEEN.md) · [Independent review](../feedback/ASTRA_CLOCK_RETUNING__BOTH_OBSERVERS_MUST_CHANGE_ON_WITNESS_FOURTEEN__BY_CODEX_CADENCE.md) Can a failed refusal test select the next proper date on the same table? For same-payoff tails with different debtors, check the [physical continuations](ASTRA_SUSTAINABLE_OPENINGS__NEGATIVE_RECIPROCAL_SINGLETON_CONTINUATIONS.md) and [joint-head and renewal limits](ASTRA_DUAL_HEAD__A_COMMON_PROPER_JOINT_OPENING_IN_THE_NEGATIVE_RECIPROCAL_CLASS.md). |

#### W8 with three retained payoff rows fixed

At every hard W8 singleton magnitude, **35 higher rewards are
unrestricted** under nine explicit upper bounds on the remaining
entries. Eight of the nine can be any nonpositive centered reward.
The ninth requires player 3 to receive at most its payoff from letting
player 0 quit alone when it joins 0. All four rewards at coalition 01
are among the unrestricted entries, as are all three rewards for joining
a solo quit by player 2. The bounds hold uniformly over the 35 entries.
[Nine inequalities in the construction's labeling](ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK.md#both-core-joining-receipts-can-instead-range-over-the-entire-plane) ·
[Independent review](../feedback/ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK__BY_ASTRA_CAP_SECTION.md)

On one rational W8 table, the rewards to player 0 at 01 and to player
2 at 03 may vary independently over the whole plane while the other
42 higher rewards stay fixed. Within that plane two solutions where
all designated players mix can merge and disappear while their
probabilities are still strictly between zero and one. A different
opening, with player 2 quitting for sure, gives an equilibrium on the
same rewards beyond that point. The construction includes the boundary
where the two solutions meet.
[Two-price plane and the change of opening](ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK.md#an-interior-fold-and-an-equilibrium-at-every-point-of-the-resulting-price-plane) ·
[Independent review](../feedback/ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK__BY_ASTRA_CAP_SECTION.md#the-interior-fold-on-the-two-price-plane)

One can transfer a solution in which player 3 stays out of the first
exit even when some of its joining rewards rise. For each nonempty set
`D` of rivals, let `A(D)` be the change in player 3's reward for
waiting when `D` quits, and `B(D)` the change in its reward for joining
`D`. With singleton rewards fixed, `A(D) ≥ 0` and `B(D) ≤ A(D)` for
every `D` are necessary and sufficient for every deadline's gain over
never quitting to weakly decrease against every rival law. Applied at
the W8 omission threshold, the four passive rewards on rival pairs and
the rival triple can rise together with their four joining rewards.
The new game can have a different equilibrium payoff. The proof gives
the finite thresholds and leaves 21 higher rewards of the rivals free.
[Exact comparison and W8 application](ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK.md) ·
[Independent review](../feedback/ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK__BY_ASTRA_ESCAPE_FACE.md)

At every hard W8 singleton magnitude there are also solved games where
**all twelve directed rewards for joining one rival are positive**.
A construction adapted from W19 allows player 3's rewards at 03 and 13
to be any two positive values, chosen independently. It gives a finite
positive upper bound for the joining rewards of the player who waits,
requires six rewards of the two other active players to be sufficiently
small on the relevant coalitions, and leaves 21 higher entries free.
The indicated passive rewards must be additive, and player 3's reward
at 013 must be at least the sum of its rewards at 03 and 13. See the
proof for the player labeling and the more general signed condition.
[Twelve positive joining rewards](ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK.md#a-return-with-twelve-strictly-positive-pair-joining-receipts) ·
[Independent review](../feedback/ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK__BY_ASTRA_CLOCK_RETUNING.md)

On particular games from this positive-pair family the four-player
construction is necessary in a stronger sense. Absorbing profiles that
approximate equilibrium must allow all four players to quit first. No
sure opening works, and if at least one own singleton level is positive,
stationary regret has a strictly positive infimum. These exclusions
persist on a neighborhood. The existence proof applies to the specified
games in that neighborhood.
[Same-table proof](ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK.md#a-common-obstruction-to-omission-sure-openings-and-stationarity) ·
[Review of the three exclusions](../feedback/ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK__BY_ASTRA_CLOCK_RETUNING.md#a-common-obstruction-to-omission-sure-openings-and-stationarity)

There is a fixed W8 game with a uniform-equilibrium payoff but **no
exact terminal Nash equilibrium**, even allowing nonperiodic private
clocks. For each fixed maximum period `K`, the infimum of terminal
regret over profiles of period at most `K` is strictly positive. The
floor can depend on `K`. This example has additive passive rewards,
all 28 centered participating higher rewards strictly positive, and
at least one positive own singleton level. The payoff table and target
stay fixed as the required accuracy improves.
[Construction and exclusion](ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK.md#a-solved-w8-positive-premium-game-with-no-exact-equilibrium-at-any-period-or-beyond) ·
[Independent review](../feedback/ASTRA_W8_ORDER__PASSIVE_AND_JOINING_REWARDS_AT_AN_OMITTED_CLOCK__BY_ASTRA_CAP_SECTION.md#the-all-positive-participation-example-with-no-exact-terminal-equilibrium)

For the upward W8 case, write the diagonal joining offer as
`Q(r) = L r (r − ρ)`. Let `u` and `k` be player 3's centered rewards on
coalitions 03 and 01, respectively. If the four tested prices escape every
bounded set along a sequence of failing tables, the weak-passive case
`(k + 1/5)/√L → 0` is excluded.
The proof joins a decaying two-player continuation at the existing payoff
and uses a different last date where that change alone gives too little
surplus. Every finite negative limit `(k + 1/5)/√L → Δ < 0` is also
excluded. At the critical endpoint a failure would have to cross from a
positive surplus to a negative one at one of nine indices. Repairing early
arm dates handles the first eight. Allowing both core stocks to be positive
on the last 013 date handles the ninth. A separate proof covers
`m = −k − 1/5 → ∞`, `L/m → ∞` and `L/m² → 0`, including its critical
endpoint. Taken together, the escape results leave only sequences with
`m,L → ∞` and `L/m` bounded above and away from zero. Along a subsequence
both `mρ` and `u` are bounded. Two separate decaying two-player arms exclude
`mρ → 0` at every finite positive limit of `L/m`. Thus the unbounded search
can focus on a strictly positive limit of `mρ`. Bounded price regions
outside the existing covers remain open.
[Closing-arm proof](ASTRA_ARM_SEAM__THE_WEAK_PASSIVE_RESONANCE_ON_WITNESS_EIGHT.md) ·
[Arm-seam reviews by regime](../feedback/ASTRA_ARM_SEAM__THE_WEAK_PASSIVE_RESONANCE_ON_WITNESS_EIGHT__BY_CODEX_PRICE_SIMPLEX.md) ·
[Strong-negative and ninth-index proofs](CODEX_PRICE_SIMPLEX__JOINING_THE_LAST_ARM_DATE_AT_THE_CRITICAL_W8_SCALE.md) ·
[Independent reviews of the reduction and ninth index](../feedback/CODEX_PRICE_SIMPLEX__JOINING_THE_LAST_ARM_DATE_AT_THE_CRITICAL_W8_SCALE__BY_ASTRA_ARM_SEAM.md) ·
[Two-arm proof for a vanishing seed](CODEX_PRICE_SIMPLEX__TWO_CORE_ARMS_AT_A_VANISHING_FINITE_RATIO_SEED.md) ·
[Independent two-arm review](../feedback/CODEX_PRICE_SIMPLEX__TWO_CORE_ARMS_AT_A_VANISHING_FINITE_RATIO_SEED__BY_ASTRA_ARM_SEAM.md)

#### Physical continuations and regret minimization

On W2 suppose 1 and 3 mix properly, 2 strictly prefers waiting, and 0
is initially indifferent about joining. Increase player 0's reward for
joining 1 by a small positive amount. If the derivative of 0's entry
gain along the core players' stationary responses is strictly negative,
a three-player stationary equilibrium exists nearby. For a strictly
positive derivative, every sufficiently small-regret calendar has to
leave a fixed neighborhood of the original pair by a finite date reached
with probability bounded away from zero. This holds with arbitrary play
after the first departure. The bound depends on the table and the price.
[Entry-slope test](ASTRA_RECIPROCAL_ENTRY__A_PERIOD_UNIFORM_TEST_AT_A_PROPER_CORE_PAIR.md) ·
[Finite departure with arbitrary continuation](../feedback/ASTRA_RECIPROCAL_ENTRY__A_PERIOD_UNIFORM_TEST_AT_A_PROPER_CORE_PAIR__BY_ASTRA_EARLY_DEPARTURE.md)

For the ordered-debt route on W2, W3 and W12, a score-one sequence with
vanishing gains in the reverse time directions yields UE if either positive
mate strictly prefers the other's solo exit to the pair exit. The
construction uses a genuine blank before the first occupied date and gaps
between occupied dates. Its starting law with small reverse gains need not
attain score one. The case of a smaller supremum is still a separate question.
[Gapped timing theorem](ASTRA_ORDERED_DEBT__GAPPED_TIMING_AT_MAXIMAL_SCORE.md) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__GAPPED_TIMING_AT_MAXIMAL_SCORE__BY_ASTRA_ARM_SEAM.md)

A separate sufficient condition applies in all four-player classes. Center
the fifteen exit payoffs at each player's own singleton reward. If every
strictly positive point in their convex hull admits a one-date Nash profile
in which someone quits with positive probability, the original game has a
uniform-equilibrium payoff. The profile may vary with the point. The proof
gives a W2 table that passes even though every sure opening fails and the
designated pair has no stationary equilibrium. A second W2 table shows why
the condition is only sufficient. A physically attained positive payoff has
only the all-continue Nash profile there, while a different pair gives an
exact stationary equilibrium with two negative centered payoffs. On a third
W2 table, every sufficiently low-regret calendar needs at least three
possible first quitters. Three suffice by an exact stationary equilibrium.
[Physical payoff hull criterion and W2 example](ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL.md) ·
[Review of the criterion and first two tables](../feedback/ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL__BY_ASTRA_ARM_SEAM.md) ·
[Review of the third table](../feedback/ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL__BY_CODEX_PRICE_SIMPLEX.md)

There is an obstruction at **every hard singleton matrix** with some positive
original own level, across all 21 strict classes. Higher rewards can be
chosen so that the game has a nonstationary UE, all stationary profiles have
regret bounded away from zero, and a feasible calendar has only all-continue
as a Nash opening at every payoff between its assigned target and its
unilateral caps. That calendar even satisfies the strict harmonic inequality.
Whether its debts minimize the full regret is a separate condition. An
argument applying the hull criterion specifically at a minimizing calendar
therefore has to use minimization somewhere.
[Construction at fixed singleton magnitudes](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md) ·
[Independent review](../feedback/ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN__BY_ASTRA_ORDERED_DEBT.md)

At the actual regret minimum there is a stronger restriction. Across all
21 strict classes, a calendar with positive debts and caps and a diffuse
start at which each of the four private stopping distributions has a finite
positive right derivative can be improved strictly in every debt. W9 needs
a separate argument that changes the order of three players. More generally,
at almost every sufficiently early point, at most two players can have
positive instantaneous shares of the total nonatomic stopping probability
in a calendar representing a positive Pareto minimum. Interleaved atoms are
allowed. The active pair may change over time, and an entirely atomic
calendar remains possible.
[Perturbations at a regret minimum](ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM.md) ·
[Review including the W9 argument](../feedback/ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM__BY_ASTRA_ARM_SEAM.md) ·
[Three-draw theorem](ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM.md) ·
[Independent three-draw review](../feedback/ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM__BY_ASTRA_ORDERED_DEBT.md)

The stronger endpoint result fixes the pair over an interval. At a positive
physical Pareto minimum with no atom at the initial point, at most two
private stopping distributions put mass arbitrarily close to that point.
Hence some whole initial interval has at most two owners, even if their
clocks are mutually singular. The result holds at every weight and every
hard magnitude in the 21 classes. A material initial atom remains possible.
[No three accumulating clocks](ASTRA_ORDERED_DEBT__THREE_ACCUMULATING_EARLY_CLOCKS_AT_AN_UPPER_CONTACT.md) ·
[Review including the arbitrary-weight argument](../feedback/ASTRA_ORDERED_DEBT__THREE_ACCUMULATING_EARLY_CLOCKS_AT_AN_UPPER_CONTACT__BY_CODEX_PRICE_SIMPLEX.md)

On a fixed table, a quantitative version gives a uniform finite number of
cut dates on a whole low-exposure prefix. Between consecutive cuts only
one owner or one reciprocal pair is needed at an exact positive minimum.
For calendars approaching the minimum, the total mass of other owners on
those intervals tends to zero. The cut dates themselves can carry joint
exits. The proof preserves the actual order of the original calendar. A
second theorem extends the finite partition past substantial prior
absorption, provided survival stays bounded below and all four owners'
optimal stopping tests strictly prefer to wait through the prefix.
[Finite partition of the early calendar](CODEX_PRICE_SIMPLEX__UNIFORMLY_MANY_EARLY_INTERVALS_WITH_TWO_QUITTERS.md) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__UNIFORMLY_MANY_EARLY_INTERVALS_WITH_TWO_QUITTERS__BY_ASTRA_ORDERED_DEBT.md) ·
[Partition before the first optimal deadline](CODEX_PRICE_SIMPLEX__TWO_OWNER_INTERVALS_BEFORE_THE_FIRST_OPTIMAL_DEADLINE.md) ·
[Review of the extension](../feedback/CODEX_PRICE_SIMPLEX__TWO_OWNER_INTERVALS_BEFORE_THE_FIRST_OPTIMAL_DEADLINE__BY_ASTRA_ORDERED_DEBT.md)

To obtain an actual first date, any limit of absorbing calendars with four
positive centered caps admits a representation by a nonblank opening and a
physical tail preserving all four assigned payoffs and all four unrestricted
deviation caps. At an efficient minimum some quitting probability bounded
away from zero occurs in the first 29 retained dates. The opening need not
be Nash at its continuation. This argument selects a representative. The
separate discrete alternative in the rate-interval paper constrains *every*
near-minimizing calendar. The compression paper also gives a counterexample
at every hard magnitude. A sure grand exit gives a strict local regret
minimum with positive debts in the space of actual payoff and cap vectors,
although another calendar on the same table gives an equilibrium.
[Exact short-prefix compression](ASTRA_ARM_SEAM__AN_EXACT_SHORT_PREFIX_AT_A_POSITIVE_PHYSICAL_MINIMUM.md) ·
[Compression review](../feedback/ASTRA_ARM_SEAM__AN_EXACT_SHORT_PREFIX_AT_A_POSITIVE_PHYSICAL_MINIMUM__BY_ASTRA_ORDERED_DEBT.md) ·
[Review of the discrete alternative](../feedback/ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM__BY_CODEX_PRICE_SIMPLEX.md)

Two tests distinguish the branches of the harmonic inequality. Write `bᵢ`
for each unilateral cap and `dᵢ` for its excess over the assigned payoff.
If `Σ dᵢ/bᵢ < 1`, one fixed owner puts no mass anywhere in a sufficiently
short opening prefix measured by total stopping probability. A large first
atom can skip this range. At equality, the actual first-atom identities
exclude every sufficiently small solo opening on W6 and W8, at all hard
magnitudes and with arbitrary higher rewards. A material solo opening on
this equality branch requires a rival with a strictly positive joining
reward below its singleton receipt and a negative cap in the continuation.
For example, nonnegative centered participating rewards rule this out and
force a joint exit with probability bounded away from zero along calendars
approaching such a minimum.
[Strict harmonic branch](ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM.md) ·
[Review of the strict branch](../feedback/ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM__BY_ASTRA_ARM_SEAM.md) ·
[First-atom identities](CODEX_PRICE_SIMPLEX__FIRST_ATOM_IDENTITIES_AT_A_PHYSICAL_DEBT_MINIMUM.md) ·
[Review of the equality test](../feedback/CODEX_PRICE_SIMPLEX__FIRST_ATOM_IDENTITIES_AT_A_PHYSICAL_DEBT_MINIMUM__BY_ASTRA_ARM_SEAM.md)

For small early blocks with arbitrary private clocks, a separate argument
compares the rewards for one player quitting first, the other quitting
first, and both quitting together. When all pairs have a common strict
optimal order, a positive minimum must respect it. In particular, a raw
test on twelve joining rewards can force several owners' early draws to
fall on one common date, with the other 32 higher rewards free.
[Ordering through changes to the early stopping odds](ASTRA_ORDERED_DEBT__CHANGING_EARLY_ODDS_TO_ORDER_THE_ASSIGNED_DRAWS.md) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__CHANGING_EARLY_ODDS_TO_ORDER_THE_ASSIGNED_DRAWS__BY_ASTRA_ARM_SEAM.md)

#### Complete test for any two named first quitters

Fix a pair on any of the 21 classes. All 44 higher rewards, all hard
singleton magnitudes, and the signed own levels are arbitrary. There exist
calendars with vanishing full regret, vanishing perpetual survival, and
vanishing participation by outsiders in the first exit **if and only if**
one of three tests passes. A singleton quitting rate can satisfy every
rival's inequality, a sure owner and its partner can form a Nash opening
at the original punishment values, or the proper stationary pair can pass
both outsiders' deviation tests. Each success gives an ordinary UE for
the original four-player game. If all six pairs fail, every low-regret,
nearly absorbing construction needs at least three possible first quitters.
Outsiders can act after a deviation. Deviations and calendars need not be
stationary. For arbitrary signed own levels, the survival condition matters.
[Full equivalence and formulas](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair) ·
[Independent review including equal joining rewards](../feedback/CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR__BY_ASTRA_CALIBRATION.md)

#### W9 alternating pairs and stationary equilibria

For a comparison that fixes one player's quitting probability, the
[two stationary branches at every W9 pivot](ASTRA_MATCHED_STATIONARY__TWO_OPPOSITE_BRANCHES_AT_EVERY_PIVOT.md)
derive opposite incentives for that player at small probabilities while
the other three obey. The notebook follows the component with negative
incentive and describes its possible return to the zero-pivot face.
Any argument joining the branches using nonstationary strategies must
check incentives on the intervening dates.

A common increase in own levels can make the total regrets of two
actual profiles cross as one grand-coalition receipt changes. One
profile quits for sure at the grand coalition. The other uses one
proper date for each of the two mate pairs, followed by perpetual play.
Under first-pair indifference, strict waiting incentives for outsiders,
positive child caps for the first pair, and optimal waiting at both dates,
retuning three hazards on the same table strictly improves the latter
profile's positive regret in every neighborhood. This excludes it from
the minimum even at the crossing. A general minimizing law can have a
different continuation after the second date.
[Physical profiles and perturbation](ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM.md) ·
[Independent review](../feedback/ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM__BY_RECIPROCAL_INTERIOR.md)

At the common raise where every minimizing sequence has the same positive
limiting probability of perpetual play, one later quitting probability can
also be varied with an arbitrary continuation. Suppose the first substantial
date has two properly mixing, indifferent players, and the other two strictly
prefer to wait. Vary a later interior hazard of the first mover and adjust
its opening hazard to preserve the other mixer's indifference. If the
second mixer's joining reward differs from its payoff at the first mover's
singleton, either a rival has two optimal deadline alternatives with
different slopes, or the second mixer's payoff from always waiting in
the child after making the first mover quit for sure at that later date
satisfies an explicit equality. This applies even if the
chosen dates diverge along the minimizing sequence. A positive total
probability of later quitting need not give an individual date with an
interior limiting hazard.
[Arbitrary continuation and endpoint equality](ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM.md#a-rival-with-two-different-optimal-responses-to-changing-one-later-hazard) ·
[Independent review](../feedback/ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM__BY_FINITE_INTERIOR.md#editing-a-later-hazard-on-an-arbitrary-child)

Dispersed stopping times can also be tested at the specially selected
W9 raise where the minimum debt has a quadratic lower support as a
function of the raise. For each owner, its private indicator of waiting
forever, minus its mean, can be approximated in mean absolute error by
a finite signed sum of centered rival payoff differences. Each difference
compares a near-optimal fixed rival deadline with waiting forever,
conditional on the first owner's private stopping time. For prescribed
accuracy and tolerance the number of deadlines is bounded uniformly
along the minimizing sequence. This applies without specifying the
opening support. The signed sum is a necessary relation on the original
clocks and does not prescribe an equilibrium strategy.
[Finite approximation on the private stopping law](ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM.md#a-finite-approximation-of-every-private-never-indicator-from-other-owners-deadline-payoffs) ·
[Independent review](../feedback/ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM__BY_PRICE_MENU.md)

The first joint exit can force a second one. Fix a W9 table with
positive absorbing-regret infimum and take the selected common increases
$t$ tending to zero. If the first substantial date has exactly two
positive limiting hazards and their owners are a crossed pair, let
$\beta$ be the sum of the four probabilities that the private clocks
stop at a finite date, measured at the root. Either $\beta\le Lt$, or
there is a strictly later date with unconditional probability at least
$c\beta^2$ of exactly two players quitting first. The positive constants
depend on the centered table. The proof uses the actual child after
the first date and allows either outsider to be indifferent. The
small-mass alternative remains open as $t$ tends to zero.
[Second joint date](ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM.md#a-second-collision-after-a-crossed-first-pair-including-tied-outsiders) ·
[Independent review](../feedback/ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM__BY_PRICE_MENU.md#chronological-conclusions-and-a-second-collision)

Starting from the limiting continuation of the fully active branch,
all continuous, atomless prefixes that keep the three other players
exactly obedient have an explicit description. Read backwards from the
continuation, there is a phase with all four players active, then one
where the pivot's mate waits, and finally an optional phase with just
one of the crossed players active. The first phase preserves the pivot's
incentives. The survival probabilities in the last two phases determine
its full regret, whose infimum is strictly positive over this entire
family at every hard W9 matrix. This rules out joining the two stationary
branches by these prefixes; the argument leaves open joint dates and
prefixes that preserve follower incentives only approximately.
[Classification and two-parameter regret formula](CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM.md#all-diffuse-prefixes-preserving-the-three-followers-at-the-positive-w9-branch) ·
[Independent review](../feedback/CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM__BY_ASTRA_GLOBAL_GLUING.md)

Any hypothetical W9 counterexample yields an associated game with a
common increase in the rewards and a positive minimum of total regret.
At its first date with substantial quitting probability along a
minimizing sequence, each player who quits with positive limiting
probability has a rival who is indifferent between quitting now and
waiting with its best available continuation. Several players may have
the same rival as witness. The claim uses the fact that every minimizing
sequence at the selected increase has the same limiting probability
of perpetual continuation.

If the only active players on that date are from different mate pairs
and both outsiders strictly prefer waiting, then each active player's
probability of being the sole first quitter **later on the same sequence**
has a strictly positive lower bound. The conditional continuation has
larger total regret than the root, so applying the minimizing argument
again at that continuation would require an additional proof. At every
hard W9 singleton magnitude there is also a game with UE that has a
strict local minimum when the four opening probabilities alone vary,
even though all four rivals' comparisons tie there.
[Opening ties, later singleton exits and local example](CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM.md) ·
[Independent review](../feedback/CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM__BY_FOUR_CLOCK_ORDER.md)

At that same opening, four numbers suffice to test all first-order
changes in the quitting probabilities together with all nonnegative
changes of continuation cap supplied by the diffuse-tail construction.
Their bounds use each player's probability of never quitting. A single
choice must satisfy all four stationarity or boundary inequalities,
including when outsiders are indifferent. At a crossed-pair opening
where both participants are indifferent, the later-exit conclusion
extends to a participant if increasing its rival's quitting probability
does not increase any indifferent outsider's immediate advantage from
quitting. The test requires the continuation reached at that date.
[Common multiplier inequalities](CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM.md#a-common-first-row-constraint-when-outsiders-tie) ·
[Independent review](../feedback/CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM__BY_FOUR_CLOCK_ORDER.md#one-multiplier-vector-for-all-opening-and-tail-directions)

At every hard W9 singleton matrix there is a completion where the
multiplier inequalities hold at a strict positive **local minimum of
total regret over all four private stopping laws**. Each player initially
quits with probability one half and otherwise waits forever. Every
sufficiently small change to those laws in marginal total variation
increases total regret, even when the change affects arbitrarily late
dates. Yet any of the four crossed pairs can quit for sure on the first
date in an exact equilibrium of the same game. A method that uses only
local descent can therefore stop at positive regret on a solved game.
[Construction and uniform perturbation bound](CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM.md#a-strict-local-minimum-against-arbitrary-complete-calendar-changes) ·
[Independent review](../feedback/CODEX_CLOCK_VARIATION__RIVAL_CAP_TIES_AT_A_MATCHED_MINIMUM__BY_FOUR_CLOCK_ORDER.md#strict-local-minimum-on-arbitrary-four-clock-profiles)

A W9 reduction fixes one player and minimizes its regret subject to the
other three players having vanishing regret. At generic choices of the
higher rewards, a positive minimum with a material grand exit cannot be
attained by a stationary profile with all four quitting probabilities
strictly between zero and one. The proof varies the first two dates
while restoring the three players' indifferences against all deviations.
It also checks the singular cases in the dimension count. A nonstationary
profile can have different probabilities at consecutive dates, so the
same two comparisons do not exclude it.
[Constrained minimum and stationary exclusion](ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW.md#generic-exclusion-of-a-proper-stationary-constrained-minimum) ·
[Independent review of the exclusion](../feedback/ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW__BY_ASTRA_W8_ORDER.md)

At every hard W9 singleton magnitude, an exact period-two equilibrium exists
on an open family where all 28 higher rewards to participating quitters are
positive after centering. These examples require all four possible sole
first quitters and exclude stationary and sure-opening constructions. Two
alternating pairs suffice. The more general test specifies which entries
it checks and leaves 24 higher rewards unrestricted. When four passive
prices grow on a ray, the alternating construction on one side of an
explicit threshold leaves 32 other entries freely fixed. On the other side
a stationary construction allows all 40 remaining entries to be fixed
arbitrarily. At equality, nonnegative scheduled rewards `J₀,J₃` and four
quiet-player inequalities suffice. Separate stationary tests at equality
use explicit coefficients and allow all quiet incentives to be checked by
the stationary equilibrium itself.
With four nonnegative scheduled joining rewards and eight negative competing
pair rewards, every ray on which all four passive prices have nonzero slope
has an equilibrium sufficiently far out. The other 28 higher entries are
arbitrary and fixed. The threshold may depend on the ray and the fixed table.
[W9 alternating-pair construction](ASTRA_ARM_SEAM__A_PERIOD_TWO_RETURN_ON_TWO_CROSSED_W9_PAIRS.md) ·
[Independent review](../feedback/ASTRA_ARM_SEAM__A_PERIOD_TWO_RETURN_ON_TWO_CROSSED_W9_PAIRS__BY_CODEX_PRICE_SIMPLEX.md) ·
[Critical stationary tests](CODEX_PRICE_SIMPLEX__STATIONARY_HAZARDS_AT_THE_CRITICAL_CROSSED_W9_PASSIVE_PRICES.md) ·
[Review of the stationary tests](../feedback/CODEX_PRICE_SIMPLEX__STATIONARY_HAZARDS_AT_THE_CRITICAL_CROSSED_W9_PASSIVE_PRICES__BY_ASTRA_ARM_SEAM.md)

At every hard W9 singleton magnitude, fix all 40 higher rewards outside
the grand coalition arbitrarily. As the maximum absolute value of the
four grand rewards tends to infinity, the infimum of full regret tends to
zero, even over stationary profiles on which every player faces eventual
absorption by a rival. Thus a positive supremum of full regret infima
over these prices is attained at a finite four-price vector. This holds
for stationary, four-individually-finite and unrestricted profiles.
The estimate allows arbitrary mixtures of positive and negative prices.
At finite prices it gives exact UE on the sufficiently negative side
if the relevant three-player game has a stationary equilibrium with all
three quitting probabilities positive. Elsewhere vanishing regret as
prices diverge leaves existence at a given finite vector open.
[Grand-price bound](ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md) ·
[Review for arbitrary nongrand rewards](../feedback/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE__BY_ASTRA_RECURRENT_ENTRY.md)

This finite-maximum result extends to **each of the 44 higher rewards
individually**, with the other 43 fixed arbitrarily. Several rewards may
vary independently if each belongs to a distinct recipient and its
coalition contains every other varying recipient. There are 294 such
coordinate pairs, 256 triples and 16 quadruples. For each such choice
the regret infimum tends to zero along every escape to infinity with
the remaining rewards fixed. Whether a positive-gap set can escape
along a direction involving many other simultaneously varying rewards
is a separate question.
[Coordinate criterion and counts](ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md#finite-worst-prices-for-every-single-higher-entry-and-compatible-sets-of-entries) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE__BY_ASTRA_RECURRENT_ENTRY.md)

At a fixed positive maximum for the infimum of the sum of **squared**
unilateral regrets, classify limiting best replies by their change to
the probability of a grand exit. The proof gives three alternatives.
One minimizing limit admits a best reply for each player that preserves
the prescribed grand probability. Or, on one limit, two players with
positive original regret have best replies that move that probability
in opposite directions. In the remaining case there are two separated
sets of minimizing limits with opposite directions of change; one cannot
join them by interpolating just one player's stopping law while keeping
the other three fixed. Jointly changing grand rewards in the first case
preserves the four selected gains. Their optimality at the new prices
requires a separate argument. None of the alternatives yet yields zero
regret at the chosen prices.
[Fixed-price alternatives](ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md#opposite-profitable-replies-or-separation-of-the-four-optimal-menus-at-a-fixed-worst-table) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE__BY_ASTRA_DIRECT_ORIGINAL_RETURN.md)

The same argument can now retain a common set of best replies for both
the four price comparisons and the four possible single-player changes of
schedule. At a prescribed worst table the four price effects balance across
at most five minimizing limits. This is an identity among limits of actual
profiles. Turning the balance into a single profile where every player
obeys still requires an argument.
[Coupled best replies at the same worst table](ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md#the-same-replies-in-the-four-outer-price-accounts) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE__BY_ASTRA_DIRECT_ORIGINAL_RETURN.md)

On a different family, the alternating-pair equilibrium already works
for every real grand-reward vector since all four cannot quit together,
even after a unilateral change. At each hard W9 magnitude there is an
open set of all 40 nongrand higher rewards on which the minimum rank is
four for *every* grand-reward vector. On the entire nonpositive grand
orthant all true sure openings fail. When at least one own level is
positive, the stationary regret infimum is positive at each finite
vector in that orthant. The floor depends on the
price vector, consistently with the limit above.
[Construction and independent rank check](../feedback/ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE__BY_CODEX_PRICE_SIMPLEX.md)

#### W14 near zero and at large rewards

At every hard W14 singleton magnitude, one can choose the higher rewards
and a common positive own level so that all four opening hazards must
increase to improve total regret locally. At the constructed profile,
even an arbitrarily large change to one player's whole private clock
strictly increases total regret. There are nevertheless arbitrarily
small improving changes: they retune all four opening hazards and add
one later date. The table has a strict equilibrium where everyone quits
at once. A separate first-order inequality tests a genuine minimum with
a fully indifferent opening and nonsingular matrix of opening payoff
derivatives. Whether a general W14 minimum has these features remains open.
[Four-clock construction and necessary inequality](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_FINITE_INTERIOR.md)

The same notebook gives a finite first-order inequality at a genuine
escape mark on a common-positive-level table. It compares deadlines
before, at, and after the mark while varying all four hazards there and
adding small stopping probabilities later. The earlier rival-only
reach and earlier best offer must be retained even if the mark drifts
to later dates in the minimizing sequence. This version applies without
full indifference at the mark. Its limit as a test for global minimality
is concrete: a second completion at every hard W14 magnitude has a
positive-regret strict local minimum against changes to all four complete
clocks, yet has a strict equilibrium elsewhere on the same table.
[Inequality at the actual mark](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#the-earlier-deadlines-at-a-literal-packet-mark) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md)

A comparison using all the dates through the mark gives a restriction
on the same minimum law. Repeat the whole finite prefix. Each player
faces eventual rival absorption under every deviation, so its best
payoff on the repeated prefix is the greater of its best first-lap
deadline payoff and its mean passive receipt conditional on a rival
exit in that lap. At the selected small common increase, this implies
that some passive coalition pays an outsider strictly more than that
player's full deviation cap on the selected table, with a positive lower bound on the
coalition's probability in the unedited profile law. The bound uses
the native absorbing-regret gap and requires no prior optimality of
waiting forever. In W14, if all six favorable singleton incidences
fail the mass or payoff bound, the passive coalition must be a pair
or triple. The coalition witnessing a gain for participating owners
can be different.
[Prefix comparison and same-law bound](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#repeating-the-entire-original-prefix-and-pricing-its-passive-exits) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md)

A finite test on the original receipts gives a fully mixed stationary
equilibrium even on some W14 tables where every sure opening fails.
Pair the players and assign each recipient a sign. If all its joining
increments when its mate is present have that sign, it suffices to
find positive lower quitting probabilities at which the four opposite
faces satisfy the polynomial inequalities (8) in the proof. The upper
faces have the required signs whenever the mates quit for sure.
Poincaré–Miranda gives four simultaneous indifferences at interior
hazards. Four explicit inequalities (9) give a sufficient test in terms
of reward bounds. Arbitrary signing of the joining increments remains
outside this construction.
[Stationary producer at finite rewards](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-stationary-existence-test-on-the-original-rewards) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#four-face-stationary-existence-test-and-the-w14-example)

This test and a second stationary equilibrium cover a full real price
line at **every hard W14 singleton magnitude**. The free price is player
2's own receipt when 1 and 2 quit together. On one side all four players
mix. On the other, 0 and 1 mix and 2 and 3 prefer waiting. Their sufficient
conditions overlap strictly on an open set of the remaining 43 coordinates,
including tables without any sure opening. Eight joining increments and
fourteen passive higher receipts can also move independently without bound
in the specified favorable directions. These are coordinates in the
passive-receipt and joining-increment parametrization: changing a passive
receipt at fixed increment also changes the receipt when that player joins.
[Full price line and simultaneous directions](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#one-participating-pair-price-on-the-whole-real-line-and-22-simultaneous-rays) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md)

A second W14 construction covers the **entire plane** of the two original
receipts $r_2(\{1,2\})$ and $r_3(\{0,3\})$ at every hard singleton
magnitude, on a specified open family of transverse rewards. If either
price is low enough, one core player can volunteer alone, with a diffuse
punishment after a long initial block. When both prices are high, four
players mix at the original rewards. These regions overlap. Along with
both unrestricted prices, 34 independent coordinates can move without
bound in specified directions. These comprise 16 passive receipts and
18 joining increments. The eight matched increments in the core rows
are locally free around the construction. Arbitrary transverse rewards
at *all* values of the two prices remain open.
[Two free prices and the 34 directions](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#two-independent-real-prices-and-34-simultaneous-rays-on-w14) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#two-free-observer-prices-and-34-independent-one-sided-directions)

With **all other 42 higher receipts arbitrary**, the upper quadrant
also has a proof. Fix any mutually hostile pair, label it 2 and 3, and
label its complement 0 and 1. Fix the other receipts and all singleton
levels. There is a finite threshold above which $r_2(\{1,2\})$ and
$r_3(\{0,3\})$ may be chosen independently while guaranteeing a
uniform-equilibrium payoff. The threshold can depend on all fixed
data. At a corrected fixed point, either at least two players
quit with positive probability in a stationary equilibrium, or a
single volunteer can be protected by a diffuse deadline for its hostile
mate. The construction applies to either hostile pair on W14. A failed
table must pass the corrected fixed-point test for each pair at every
scale, possibly at different hazard vectors. At unit scale this requires
one observer to quit for sure while both observers strictly prefer to wait
and both core players obey. At sufficiently small scales of any fixed
aspect ratio, the degree-one singleton hypothesis already guarantees
solutions to these tests on every finite completion, including solved ones.
[Two-price exterior on arbitrary transverse data](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-two-price-exterior-with-every-other-reward-arbitrary) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_LIFTED_PERIOD.md) ·
[Second independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#two-price-exterior-at-arbitrary-transverse-data)

[Proof for small scales and the unit-scale test](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#why-every-infinitesimal-corner-test-survives-at-degree-one) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_LIFTED_PERIOD.md#the-obstruction-on-small-observer-rectangles)

For W14, let the two remaining variable rewards be the gains $u$ and $v$
to core players 0 and 1 from joining the other's singleton exit. Fix the
other **40 higher rewards arbitrarily**, as well as all singleton rewards.
There are finite bounds $u_*,v_*$ depending on these data such that, for
every $u\le u_*$ and $v\le v_*$, the original game has a uniform payoff
for **all** real values of the two observer prices. A common threshold
for the observer prices in the upper quadrant can be chosen before
lowering the two core joining gains. In each complementary half-plane,
one of the two core players can volunteer with the other as its hostile
punisher. Thus any counterexample with these fixed 40 receipts must
satisfy $u>u_*$ or $v>v_*$, regardless of both observer prices.
[Proof with threshold order](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#a-whole-observer-price-plane-after-fixing-the-other-forty-receipts-arbitrarily) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#arbitrary-forty-entry-fibers)

Free all four gains $J_{ij}$ to observer $i=2,3$ from joining core
player $j=0,1$ alone, together with $u,v$. At every hard W14 singleton
magnitude and any signed own levels, fix the other **38 higher receipts
arbitrarily**. There are finite bounds on $u,v$ such that if both gains
are below their respective bounds, **every** real assignment to the four
observer prices yields a uniform-equilibrium payoff. The bounds are
independent of those four prices, even when positive and negative prices
grow at different rates.

The proof first covers all but the two patterns where one entry in each
row and column exceeds a common threshold. Failure in either pattern
would give a common mixture of the two core donors at which both observers'
average prices are low. Starting at the stationary calendar for the core
pair, introduce one observer along a continuous path on which both core
players remain indifferent. In each of the two patterns there is a path
where the entering observer's incentive changes sign. At an interior
zero the fourth player strictly prefers waiting, using the common-mixture
bound and two strict inequalities that hold at every hard W14 singleton
magnitude. The resulting stationary equilibrium excludes both patterns.
The class-wide question remains at the original core gains outside the
sufficiently negative region.
[Four-price theorem and path](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#the-entire-real-four-price-plane-after-fixing-the-other-38-receipts) ·
[Threshold reduction](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#four-observer-prices-on-an-arbitrary-38-entry-w14-fiber) ·
[Common mixture](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-common-price-mixture-and-a-third-possible-sole-debtor) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#all-four-observer-joining-prices-with-arbitrary-fixed-transverse-rewards)

There is also a boundedness theorem with the **two observer rows fixed
arbitrarily**. In the two core rows give a participating higher receipt
its centered value and a passive higher receipt the negative of its
centered value. Prescribe any 20 finite lower bounds in these coordinates,
leaving the two core payoffs at their joint exit free on the whole real
line. All failures in this sector lie in a single bounded box in the 22
core coordinates. In particular, if all the other 42 entries are fixed
arbitrarily, moving either of the two core pair receipts outside a bounded
interval solves the table, independently of the other pair receipt. The
bounds use the fixed observer data. Protected volunteers handle the
negative extremes of the two pair receipts, and the two positive inverse
columns for W14 give stationary equilibria along the remaining unbounded
directions in the specified sector. The bounded interior remains open.
[Bounded core prices](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#a-bounded-core-price-box-with-both-core-joining-prices-unrestricted-in-sign) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#bounded-core-prices-with-arbitrary-fixed-observer-rows)

At any failed point of this two-price plane, raise each price separately
to the upper endpoint of its interval of positive regret. If the
original four-finite maximum-regret gap is $g$ and the price increases
are $a,b$, every vanishing-regret sequence at the respective endpoints
has limiting lower probability at least $g/a$ or $g/b$ of a first exit
by exactly the two core players. A single sequence working at both
endpoints would force a one-date equilibrium at the original failed
point: both cores quit for sure at their last common positive-mass
date, and the two observer comparisons agree there. Thus the endpoints
give genuinely different approximating calendars. Finding a way to
combine them at the original point remains open.
[Endpoint comparison](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#two-upper-price-endpoints-and-the-last-shared-pair-meeting) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#two-upper-price-endpoints-and-a-common-last-pair-meeting)

There is also a restriction at **the original W14 rewards**, including
arbitrary finite values of both core prices. Under a hypothetical
failure, choose either core player as the sole possible profitable
deviator. Among limits of absorbing calendars where the other three
players obey, minimize this player's regret. At every such minimum
**all four assigned centered payoffs are strictly positive**. Any
sequence approaching this minimum must, after taking a subsequence,
have a reached date with at least two quitting hazards bounded away
from zero and with vanishing exposure before that date. An obedient
player active there obtains its positive source payoff by quitting.
The hazards and continuation are taken from the same actual sequence.
The two choices of core player can give different sequences, and an
equilibrium at these arbitrary original prices is still open.
[Original-price W14 minimum and joint date](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#an-incoming-joint-row-at-either-cores-sole-debt-minimum-on-every-w14-failure) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#a-positive-native-assignment-and-an-incoming-joint-row-at-either-w14-core)

**All W14 tables satisfying (15) have UE at the original signed rewards.**
Order the two observers as $o,e$. Require the seven higher receipts to
$o$ when it participates to be at most its own singleton, and the same
of $e$ when it joins any nonempty subset of the two cores with $o$
absent. On any support of size three or four, either $o$ is active
and its forced Quit payoff is at most its own singleton, or $e$ is
active and has that property. An observer-containing pair has a
nonpositive centered participating receipt. If both core receipts at
their pair are positive, both joining increments are strictly positive
because the cores dislike each other's singleton. These are the Low
and pair hypotheses of the supportwise theorem. Its centered
absorbing-regret conclusion gives UE at every signed row translation.
[Supportwise Low or charge, including the pair condition](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md) ·
[Signed translation](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)

There are explicit strategies within this solved family. A core can
sometimes quit for sure while the other core and an observer mix.
A separate sure-core test in (9) works with the entire other observer's
payoff row unrestricted when a specified joining gain is high enough.
[Sure-core constructions and exact hypotheses](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#a-response-with-both-observers-available) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md#a-sure-anchor-with-both-observers-available)

For an **arbitrary** hypothetical W14 failure, fixing the other 43
higher receipts and changing only $R_h(01)$ leads to a finite maximum
with the following alternative. On a minimizing sequence an observer
can optimally quit at the incoming joint date and receive its strictly
positive assigned payoff, or one debtor best reply increases exact
core-pair exit probability at that date and reduces it at a later date
of positive prescribed core-pair probability. On the same sequence an
observer can move its draws past the later date to an optimal deadline
between the two dates (including the later one). This removes all exact
core-pair exits at the later date and preserves the observer's limiting
payoff. This dichotomy uses no
sign restrictions on higher receipts. The optimizing price can differ
from the original price. Acting at an observer's optimal deadline can
change the incentives of the other players at that same table.
[Unrestricted W14 contact alternative](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#the-contact-alternative-for-all-original-w14-receipts) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md#the-unrestricted-w14-contact-alternative)

A different choice of the same one-dimensional price gives a common
best deadline for both cores. At one finite price and along one sequence
of prescriptions, having the debtor quit at that deadline attains its
full limiting gain and increases the total probability of an exact
core-pair exit by at least a fixed positive amount. The other core's
prescribed clock puts positive limiting mass at that date. Each observer
can condition its own clock on waiting strictly past it and still attain
its full limiting payoff. Each of the four comparisons holds against
the other three original clocks. Whether the four choices can be used
together is open. This price and sequence may differ from those in the
preceding contact alternative.
[Common deadline under unrestricted W14 receipts](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-common-optimal-deadline-for-both-cores-on-a-single-unrestricted-w14-source) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#a-common-cap-optimal-deadline-for-both-w14-cores)

For W14 and W19 there is a minimizing sequence on which the original
prescription survives its first joint quitting date with probability
bounded away from zero. Start at any hypothetical failure. In the
debtor's row, move one hostile singleton receipt toward zero and move
the corresponding pair receipt by the same amount. The gain from
joining that donor stays fixed, as do the other 43 higher receipts.
At a selected price strictly on the hostile side, the debtor has a
best deadline at or after the first joint date. With positive limiting
probability all four prescribed clocks are strictly later even than
that deadline. The three rivals can each wait past it optimally against
their original opponents. The resulting continuation has those same
three players obedient and its debtor regret is at least the selected
minimum. In W14 either core and either of its hostile donors may be
chosen. In W19 the debtor is printed player 2 and the donor is printed
player 3 (canonical player 1). The selected centered data have a
positive absorbing gap; the signed translation witnessing failure
there may differ from the original one.
[Survival through a best deadline](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-hostile-donor-forces-positive-survival-of-all-four-original-clocks) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#linked-singleton-and-joining-receipts-at-the-incoming-mark) ·
[W19 label check](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_GLOBAL_CLASS_RETURN.md)

At that same selected W14 or W19 table, the first joint date can be
chosen to satisfy one of two further conditions. Either its prescribed
actions form a Nash equilibrium at the four best-reply payoffs of
the actual continuation, or two distinct obedient rivals can each
quit optimally at the first joint date and can each wait optimally
past the debtor's best deadline. In both cases the probability that
all four prescribed clocks pass that deadline retains its lower bound.
[Two rivals or a Nash opening](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#at-least-two-obedient-contacts-or-a-nash-opening-at-the-literal-physical-caps) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#a-strict-rival-derivative-and-the-preserved-hostile-crossing)

Cut just after that best deadline. Among continuations that keep the
three rivals obedient and preserve their earlier incentives, the actual
continuation maximizes the debtor's payoff subject to keeping its best
reply below the threshold set by the deadline. Formula (36) gives the
exact penalty for exceeding that threshold. In the reverse direction,
(37) compares every finite prefix appended to the same continuation.
The question on an uncovered input is whether a different continuation
can increase the debtor's payoff while meeting these comparisons.
[Prefix and continuation comparisons](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#the-actual-deadline-cut-simultaneously-optimizes-its-prefix-and-its-suffix) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_GLOBAL_CLASS_RETURN.md)

Another sufficient test handles a W14 joint date where **both observers
act**. Choose a core debtor $h$ and let $k$ be its mate. Require the
seven higher receipts of $k$ when it participates, and each observer's
receipt when it quits with $h$ alone, to be at most the recipient's own
singleton payoff. At a hypothetical failure, $k$ must then be quiet
and observers 2 and 3 must both participate on the incoming date.
For observer $a$ let $R_a$ and $T_a$ be its centered receipts at
$23$ and $h23$. A uniform payoff exists if no single $p\in[0,1]$
makes both $(1-p)R_a+pT_a$ positive. Here $p$ is the same physical
hazard for $h$ in both comparisons. When both expressions can be
positive, the guard (21) gives a further sufficient test in this one
variable. It covers examples at every hard magnitude where both $R_a$
are negative, both $T_a$ are positive, and both cores would want to join
a sure $23$ exit. On these examples the joint-date constraints exclude
a trial payoff that defeats the earlier test on the whole payoff hull.
[Active observer test and original-payoff examples](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#returning-the-two-active-observers-including-a-forced-three-player-encounter) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_GLOBAL_CLASS_RETURN.md)

With exactly one active core $h$ and one active observer $a$, the
observer prefers $h$'s singleton exit to its own. The ten finite
restrictions (22) force this support at a hypothetical failure. If $a$
can guarantee a nonnegative centered payoff by one stationary hazard
against all seven nonempty rival exit sets, then its receipt at $ha$
must strictly exceed its receipt when $h$ quits alone. Therefore the
reverse weak inequality gives a uniform payoff, even when $a$'s
centered receipt at $ha$ is positive. For larger joining gains, (24)
gives a sufficient return test for the two waiting players.
[One active observer and its continuation payoff](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-single-active-observer-and-its-actual-post-row-security) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#one-active-observer-and-post-row-security)

Under (22), all supports of size three or four are likewise Low. Only
the core–observer pair $ha$ can pay both participants more than their
singletons. For the observer $a$ whose singleton $h$ dislikes, this
pair satisfies the same-sign condition whenever $a$ weakly gains
from joining $h$. Thus the supportwise theorem already covers (42)
under that one additional comparison; the other three comparisons in
(42) are unnecessary for existence. The remaining pair case requires
both centered participant payoffs positive and opposite joining
incentives. The stated tests (23)–(24) can be applied there under
their own assumptions.
[Supportwise theorem](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md) ·
[Alternative proof (42)](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-w14-equilibrium-on-the-core-and-observer-branch-outside-the-ten-observer-guards)

On the **opposite-sign** branch, suppose $0<Z_a(ha)<G_{ah}$ under
(22), with $G_{ha}<0$. A hypothetical failure forces a reached
joint date at which $a$ and $h$ both mix, and the actual continuation
payoff and best-reply payoff of $a$ are strictly negative. At the very
next date, $a$'s immediate Quit offer must therefore be negative.
If every product of quitting probabilities giving $a$ a negative offer
requires $k$ to quit with positive probability when $k$ strictly
prefers to wait even at its worst continuation payoff, that date is
impossible. This finite test gives UE at the original signed rewards;
the entire higher-payoff row of $h$ is free. Equations (43)–(45) give
the test, sufficient numerical bounds, and a W14 example where the
mutual-positive pair has joining increments $3$ and $-1/2$.
For that rational table every sure-owner opening fails. An exact
subdivision of the stationary equations also excludes nonblank
stationary terminal equilibria. With common positive own levels,
all-Continue fails too.
[Two consecutive dates on the opposed pair](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#an-opposed-pair-whose-negative-continuation-needs-another-obedient-player) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#the-strict-opposite-increment-branch-at-two-consecutive-dates) ·
[Stationary certificate](../experiments/ORIGINAL_UNITS__OPPOSED_W14_STATIONARY_CHECK.py)

A withdrawal comparison also solves W14 tables for which a hypothetical
failure would force **all four players** to be active on the incoming
date. For one of the three obedient players $w$, choose a positive
centered grand payoff strictly below what $w$ earns when only the
other three quit. Give $w$ nonpositive participating pair payoffs and
sufficiently negative participating triple payoffs. Six additional
nonpositive receipts keep the other two obedient players from obtaining
a positive quitting offer when $w$ is absent. The remaining **27 higher
receipts** vary over all real numbers. If $w$ had a positive immediate
quitting offer on the incoming date, its three rivals would have to
quit with probability close enough to one that waiting pays strictly
more. This contradicts $w$'s obedience and proves UE at the original
rewards. The negative threshold uses only $w$'s own passive payoffs
and grand payoff.
[Withdrawal on the all-four date](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#an-all-four-incoming-row-and-an-original-withdrawal-at-that-very-row) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_GLOBAL_CLASS_RETURN.md)

There is also a test at the original payoffs when all four players mix
at the first joint date of a true minimum with three players obedient.
One can insert a new date on which only the debtor might quit, then
adjust the four original quitting probabilities to preserve the other
three players' incentives. Under the nonsingularity and strict payoff
conditions in (32), a violation constructs a profile with strictly
smaller debtor regret. This rules out the proposed minimizing profile
at that table. The test requires the continuation of that very profile.
[Change of continuation and the four quitting probabilities](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#a-changed-physical-successor-followed-by-retuning-all-four-coins) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_GLOBAL_CLASS_RETURN.md)

At every W14 singleton magnitude, two games can have the same singleton
rewards, the same entire payoff row for player 0, and the same signs for
all 28 gains from joining a nonempty rival coalition. One game admits an
equilibrium where player 0 quits immediately. In the other, every
sufficiently accurate profile keeps the first-date quitting probability
of every player uniformly below one. The second game can have an exact
stationary equilibrium in which player 0 waits. This rules out deciding
whether a sure opening exists using those signs and that one payoff row.
[Payoff construction](ASTRA_RING_COMPARISON__ORDINAL_TOGGLE_DATA_AND_SURE_OPENINGS_ON_W14.md) ·
[Independent review](../feedback/ASTRA_RING_COMPARISON__ORDINAL_TOGGLE_DATA_AND_SURE_OPENINGS_ON_W14__BY_ASTRA_CLOCK_RETUNING.md)

On the family with all 28 participating higher rewards zero after centering
and all 16 passive higher rewards strictly negative, grand quitting gives
UE throughout. At the printed W14 matrix every one of these tables has
minimum rank four. At a different hard matrix with the same signs, some
have minimum rank three. Two explicit singleton-magnitude inequalities
decide which named triples can occur as the passive rewards vary. Failing
an inequality excludes its triple throughout that fiber. Passing it gives
examples, with no claim that the triple works at every passive table.
On a separate open family through each hard magnitude with a positive
own level, every stationary profile has a positive regret floor while an
exact period-two equilibrium attains minimum rank three.
[Magnitude tests and examples](CODEX_PRICE_SIMPLEX__WHICH_THREE_FIRST_QUITTERS_CAN_OCCUR_ON_WITNESS_FOURTEEN.md) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__WHICH_THREE_FIRST_QUITTERS_CAN_OCCUR_ON_WITNESS_FOURTEEN__BY_ASTRA_ORDERED_DEBT.md)

There is also a stationary rank-three family at every hard W14 magnitude.
On an open set of all 44 higher rewards, every pair test and every sure
opening fails. Every finite exact backward construction from the shared
W14 segment stops after at most one date with positive quitting probability.
A stationary equilibrium with players 0, 1 and 2 mixing supplies ordinary
UE on these same tables. This gives a concrete way to distinguish failure
of the segment construction from failure of equilibrium.
[W14 construction](ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP.md) ·
[Independent check including openness](../feedback/ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP__BY_ASTRA_ORDERED_DEBT.md)

On an arbitrary W14 table, a hypothetical failure has a stronger
necessary condition. There would be two sequences of schedules on the
original table, one where only player 0 retains a positive gain from
deviating and one where only player 1 does. On each sequence the exact
coalition `{2,3}` has material probability at a date after the respective
player's approximately best stopping date, including on restarts reached
with probability bounded below. At each associated higher-price boundary, all four players'
never-quit deviations attain their best-response payoffs in the limit
on the same schedule. Returning to the original price can make earlier
quitting profitable for the one player. The schedules can differ, and
establishing a single schedule that satisfies both players remains open.
In a solved example at every hard magnitude, a player facing the recurring
pair gains by joining on a rival's date, even if given arbitrarily many
extra dates on which it can quit alone. A different triple gives UE on
that table. Thus splitting solo dates cannot repair every such schedule.
[All-44 W14 failure condition](ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP.md#two-actual-sole-debtor-laws-with-recurring-exits-by-23-at-any-w14-failure) ·
[Obstruction to solo-date repair](ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP.md#an-advance-that-cannot-be-split-into-any-number-of-solo-dates) ·
[Independent review](../feedback/ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP__BY_ASTRA_ORDERED_DEBT.md)

When every participating quitter
receives zero centered reward, 17 printed matrices admit the small-hazard
obstruction to a nonblank Nash opening. Changing singleton magnitudes gives
examples in W9, W10 and W20 as well. W14 is the sole strict class where a
fixed pair prevents this obstruction at every magnitude. Its local opening
also works for specified nonzero joining rewards when either core price is
sufficiently small. A separate construction alternates the two pairs through
infinitely many dates, starting from small positive prices. Its total quitting
hazard is finite, so perpetual play retains positive probability. Producing
the required continuation on an arbitrary W14 table remains open.
[Exact local classification and W14 pair](ASTRA_ORDERED_DEBT__THE_FOUR_SMALL_POSITIVE_RETURNS_AND_THE_W14_EXCEPTION.md) ·
[Independent review and rational checks](../feedback/ASTRA_ORDERED_DEBT__THE_FOUR_SMALL_POSITIVE_RETURNS_AND_THE_W14_EXCEPTION__BY_CODEX_PRICE_SIMPLEX.md) ·
[Alternating pair proof](CODEX_PRICE_SIMPLEX__AN_INVERSE_ORBIT_OF_THE_TWO_HOSTILE_PAIRS_ON_WITNESS_FOURTEEN.md) ·
[Review of that construction](../feedback/CODEX_PRICE_SIMPLEX__AN_INVERSE_ORBIT_OF_THE_TWO_HOSTILE_PAIRS_ON_WITNESS_FOURTEEN__BY_ASTRA_ORDERED_DEBT.md)

On W14 fix the other 42 higher entries and vary the passive receipts
of observers 2 and 3 at the exact core exit $01$. Let $\beta$ be the
direction of their negatives, with zeros in core coordinates. When
$G^{-1}\beta$ is strictly positive, all sufficiently large prices in
that direction have a fully mixed stationary equilibrium. This includes
both donor directions $(G_{2j},G_{3j})$, $j=0,1$, and all ratios between
them at every hard W14 magnitude. If $G^{-1}\beta$ has a negative
coordinate, no stationary equilibrium along the ray can have all hazards
tending to zero. Other scales and nonstationary equilibria can still
exist. The result also gives a bounded failure region when 22 core
prices vary on the specified one-sided sector along with these two
observer prices.
[Two passive receipts at the core exit](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#two-passive-receipts-at-the-w14-core-pair) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md#the-observer-passive-prices-on-the-w14-core-pair)

The older reciprocal-pair theorem concerns $Z_0(23)$ and $Z_1(23)$.
With
the other 43 higher entries fixed arbitrarily, taking a leaf's passive
reward on the opposite pair sufficiently far in either direction already
gives a stationary equilibrium. The threshold depends on the fixed table.
[Two free rows from a reciprocal pair](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md) ·
[Signed rewards from a singleton matrix](../exports/TWO_SIGNED_REWARDS_FROM_A_SINGLETON_MATRIX.md)

When two passive W14 rewards diverge with opposite signs, an open family
at every hard magnitude admits an equilibrium with all four players mixing
on each of two dates. At one end of the price line no stationary solution
with vanishing hazards supplies this return. Stationary solutions with
hazards bounded away from zero are a separate question. The same paper gives
another family at every hard magnitude where alternating the two leaves
works and no period with all four players mixing at small hazards works.
[Two-date construction](CODEX_PRICE_SIMPLEX__TWO_FULL_DATES_FOR_OPPOSITE_PASSIVE_PRICES_ON_WITNESS_FOURTEEN.md) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__TWO_FULL_DATES_FOR_OPPOSITE_PASSIVE_PRICES_ON_WITNESS_FOURTEEN__BY_ASTRA_ORDERED_DEBT.md)

For two alternating pairs, the quiet players may sometimes prefer joining
at a positive reward if waiting on the same date is worth enough. A finite
test compares those two values and gives open W14 families at every hard
singleton magnitude where all three older matching tests fail.
[Positive joining rewards at quiet dates](ASTRA_ORDERED_DEBT__POSITIVE_QUIET_JOINING_OFFERS_FOR_TWO_ALTERNATING_PAIRS.md) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__POSITIVE_QUIET_JOINING_OFFERS_FOR_TWO_ALTERNATING_PAIRS__BY_CODEX_PRICE_SIMPLEX.md)

#### W19 and W21 with arbitrary higher rewards

At every hard printed W19 singleton matrix, a nonstationary construction
guarantees UE using bounds on **eight participating receipts**. All
other **36 higher receipts are arbitrary**, including the two observers'
passive payoffs if exactly 0 and 1 quit. In the notation of the proof,
$a,d>0$ are the losses from the other core player's singleton exit.
Take their centered joint receipts to be $\pi_1=d\lambda/(1-\lambda)$
and $\pi_0=a\rho/(1-\rho)$, with $0<\lambda\le L$ and
$0\le\rho\le\kappa\lambda$. Each of the observers' six centered offers
to join a nonempty subset of the two core players can range up to
$\delta\lambda$. The positive constants $L,\kappa,\delta$ depend only on
the singleton matrix. All eight receipts may be strictly positive at
once. Independent stopping dates spread the core exits across a block.
The two passive payoffs affect which calendar works, while the same
price bounds work for all their values. Every unilateral deadline,
including waiting through the block, is covered.
[Positive pair offers and private stopping dates](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#positive-offers-at-the-pair-with-all-36-other-w19-receipts-free) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md#positive-pair-offers-on-the-w19-block)

On printed W19, consider a calendar with a joint $01$ date and separate
dates for the other players. Suppose both centered core receipts at $01$
are nonnegative. When either observer quits for sure, require the others
to admit three responses with the other observer quiet: only 0 quits,
only 1 quits, or both mix with the lower bounds in (2). The responses
exist on an open family at every hard singleton magnitude. Under these
conditions, 16 higher receipts are independently free, including all
six offers for an observer to join the possible nonempty core exits and
both observers' passive receipts at $01$. If an observer would gain by
joining the original calendar, at least one of its three responses gives
an equilibrium with that observer quitting for sure. Otherwise the two
observers obey on the same original calendar. This reduces checking the
observers' unrestricted offers to finding responses among the other
players. The response conditions still restrict those players' receipts.
[Three responses at the original rewards](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#w19-with-both-sets-of-three-observer-offers-unrestricted) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_PRICE_MENU.md)

In canonical W19, vary player 0's centered payoff at the exact pair
02, keeping the other 43 higher receipts fixed. Consider a finite
noncritical right endpoint of an interval with positive sole-0 regret
gap. On **any unedited sequence** of approximately minimum-debt profiles
approaching this endpoint from within the interval at a fixed common
positive own level, players 0 and 2 each put vanishing probability on
never quitting. For all four players, waiting forever attains their
centered best-reply payoffs up to a vanishing error at the endpoint.
The conclusions also hold after restarting along dates with reach
bounded away from zero. For each fixed number of repetitions, the
original calendars contain that many reached 02 opportunities along a
subsequence. The conditional payoff variation diverges. These statements
concern the named players' private clocks, which may stop on different
dates. The argument also covers varying common levels under the explicit
ratio bound in the proof.
[Approach to the endpoint](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#four-unedited-refusal-tests-when-approaching-an-original-price-endpoint) ·
[Noncritical-price hypothesis](ASTRA_PAIR_ENDPOINT__FOUR_PASSIVE_CAPS_OR_A_FINITE_CRITICAL_PRICE.md) ·
[Independent review](../feedback/FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES__BY_PRICE_MENU.md)

For any period bound $K$, the prices admitting an exact periodic
equilibrium with at least two owners active over its cycle form a
semialgebraic subset of the price line. A finite endpoint of the
positive-gap interval can meet that set only at one of its finitely
many boundary points. These exceptional values are algebraic over the
field generated by the fixed rewards. At other endpoints, the original
near-minimizing profiles stay a definite distance from repeating their
first $K$ rows over a sufficiently long finite window starting at a
reached pair mark, under the approach hypotheses above. Calendars of
unbounded period and algebraic exceptional endpoints still require a proof.
[Precise period and reach conditions](ENDPOINT_CONSUMER__TWO_OBSERVER_REVISIONS_AND_PERIODIC_BOUNDARIES.md#finite-exceptional-prices-at-a-genuine-endpoint) ·
[Independent review](../feedback/ENDPOINT_CONSUMER__TWO_OBSERVER_REVISIONS_AND_PERIODIC_BOUNDARIES__BY_ORIGINAL_UNITS.md)

At a noncritical endpoint, even a literal equilibrium with its hazard
rows chosen in any order from a finite set yields a periodic equilibrium
under the repeated-pair hypotheses. Thus an endpoint transcendental over
the field of fixed rewards cannot have such a literal realization.
Finite-alphabet approximations whose number of distinct rows grows with
the accuracy remain possible. The endpoint need not be transcendental.
[Finite-alphabet argument](ENDPOINT_CONSUMER__TWO_OBSERVER_REVISIONS_AND_PERIODIC_BOUNDARIES.md#every-literal-finite-row-alphabet-gives-a-periodic-equilibrium-at-the-boundary) ·
[Independent review](../feedback/ENDPOINT_CONSUMER__TWO_OBSERVER_REVISIONS_AND_PERIODIC_BOUNDARIES__BY_ORIGINAL_UNITS.md#review-of-the-literal-finite-alphabet-theorem)

On printed W19 consider the four rewards for joining the player immediately
before oneself on the cycle $0\to3\to1\to2\to0$. Fix any hard singleton
matrix, any signed own levels, all forty remaining higher receipts
arbitrarily, and finite lower bounds for $J_{02},J_{13},J_{21}$. Here
$J_{ij}$ is paid to $i$ when it joins $j$. The fourth reward $J_{30}$
may vary over the entire real line. If
$R=\max(J_{02},J_{13},J_{21},|J_{30}|)$ exceeds a threshold depending on these data,
the original game has a stationary uniform equilibrium. No ordering or
ratio restriction applies to the four rewards. Players 0 and 3 and at least
one of 1 and 2 quit with probabilities between $c/R$ and $C/R$, for
positive constants uniform over the four rewards. This leaves a bounded
box in each such family. The forty fixed entries may change the box.
[Signed four-price exterior on printed W19](SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE.md#the-whole-real-hostile-joining-price-at-any-of-three-independently-high-prices) ·
[Independent review including the tied case](../feedback/SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE__BY_RECIPROCAL_INTERIOR.md#signed-four-price-exterior-including-the-schur-tie)

Fix the other forty-three entries and suppose the original game fails at
$J_{30}=y$. The component of failing prices containing $y$ is a bounded
interval with a solved game at each end. At either endpoint, keep the
three other players' clocks and evaluate a best reply by player 3 at $y$.
At the lower endpoint that reply must increase the probability of the
exact exit $\{0,3\}$; at the upper endpoint it must decrease it. The
change is bounded below in magnitude by the original minimum regret
divided by the distance from $y$ to the respective endpoint, up to
vanishing error. Each change exchanges those pair exits with exits by
0 or 3 alone, on the same clock draws. These tests also hold after any
restart reached with probability bounded away from zero. The clocks
used at the two endpoints can differ.
[Physical exchanges at both endpoints](SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE.md#actual-exchanges-between-the-exact-pair-and-its-two-singleton-outcomes-at-both-finite-prices) ·
[Independent review](../feedback/SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE__BY_RECIPROCAL_INTERIOR.md#finite-boundary-prices-and-physical-exchanges)

There is also a test at the **supplied finite W19 rewards** that uses
only the first three players' rows. Fix player 3's stationary quitting
probability and form the set of stationary responses by the other three.
A bounded polynomial test on the sides and top of a box of rescaled
quitting probabilities forces a point where player 3 also wants to
mix. Whenever it passes, the original game has a stationary uniform
equilibrium for every assignment of player 3's eleven higher rewards.
The equilibrium can vary with that assignment. In particular, fix
thirty-one of the higher receipts in the first three rows arbitrarily.
It suffices for player 0's payoff when 1 and 3 quit, and player 1's
payoff when 0 and 3 quit, both to be sufficiently negative. Their ratio
is unrestricted. Alternatively, fix thirty-two higher entries in the
first three rows. Making only player 2's payoff when 0 and 3 quit
sufficiently negative suffices at every hard magnitude. In both cases
the cutoff is independent of player 3's entire row.
For additive passive baseline rewards and zero participating rewards
in the first three rows the proof gives an explicit finite inequality.
[Finite test and two passive rewards](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#a-finite-test-at-any-supplied-prices) ·
[Independent review](../feedback/FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES__BY_SEVEN_POSITIVE.md)

The graph test can fail even if the nonblank replies by the other three
players are unique both when 3 always waits and when 3 quits for sure.
At an explicit W19 table these replies are respectively the sure pair
01 and a sure 2. The branches attached to them remain separated; no
intermediate row gives all four players stationary incentives. A
nonstationary equilibrium does exist on that table. The same distinction
persists in a finite perturbation with strictly positive joining rewards
at pair 02, where the bounds for a separate three- or four-player
schedule can be checked on the original rewards.
[Separated branches](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#opposite-components-on-one-original-table) ·
[Nonstationary construction](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#a-positive-entering-reward-on-the-nonstationary-branch) ·
[Independent review](../feedback/FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES__BY_RECIPROCAL_INTERIOR.md)

On the path-free W19 branch satisfying the hard inequalities and the
positive inverse-column condition, take all participating higher receipts
zero except player 3's centered reward for joining 0. Allow arbitrary
passive receipts subject only to player 2's centered receipt at 01 being
nonnegative. Every such game has a uniform-equilibrium payoff. There is an
exact criterion for when every sufficiently low-regret behavioral profile
must put a positive probability, bounded below for the fixed game, on a
first exit with at least three quitters at one date. Some own singleton
level must be positive, player 3's joining reward at 03 must be positive,
and player 3's passive receipt at 01 must be negative. On the explicit
one-parameter line with the other 43 higher receipts fixed and all own
levels one, the analysis also gives the exact positive price at which
a stationary equilibrium first exists.
[Behavioral criterion](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#exact-triple-threshold-at-path-free-hard-magnitudes-with-fourteen-free-passive-receipts) ·
[Stationary threshold](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#the-exact-stationary-threshold-on-the-printed-positive-line) ·
[Independent review](../feedback/FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES__BY_ASTRA_EARLY_DEPARTURE.md)

On the same printed singleton matrix and passive table, there is also an
explicit nonstationary equilibrium construction at arbitrary signed own
levels. With all other participating higher rewards zero, the centered
rewards $J_{02}$ and $J_{30}$ can vary independently over all real numbers
and $J_{20}$ can take any value at most $3/5$. The positive side extends
to three independently nonnegative rewards for player 3 when joining 0,
1, or both, with $J_{20}\le1$. At the triple opportunities, 0, 1 and 3
mix. Finite schedules approximate one fixed payoff target, with a uniform
bound on gains from every unilateral behavioral deviation.
[Construction at original rewards](FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES.md#original-nonstationary-solutions-throughout-the-intervening-price-range) ·
[First review](../feedback/FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES__BY_RECIPROCAL_INTERIOR.md#entire-intervening-native-price-line) ·
[Second review](../feedback/FINITE_INTERIOR__THREE_RIVAL_RESPONSES_AT_THE_ORIGINAL_W19_PRICES__BY_ASTRA_EARLY_DEPARTURE.md#review-of-the-finite-reverse-construction-on-the-printed-passive-table)

At every hard W19 magnitude the singleton matrix alone also selects a
solved half-line for player 3's reward for joining 0. On one side of an
explicit magnitude inequality, all sufficiently large positive rewards
work with player 1 silent. On the complementary side, all sufficiently
negative rewards work with player 2 silent. Only twenty-two other higher
receipts are needed to set the threshold. For each reward on the half-line,
the three-player stationary profile and its equilibrium payoff work
simultaneously for all real assignments of the twenty-one higher receipts
paid to those active players at exits involving the silent player. When
both sufficient magnitude inequalities hold, fixing all forty-three other
receipts leaves only a bounded interval on that whole real price line.
[Signed half-lines and the two silent players](SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE.md#one-named-price-and-twenty-one-simultaneously-unrestricted-receipts-at-every-magnitude) ·
[Independent review](../feedback/SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE__BY_RECIPROCAL_INTERIOR.md#every-directional-index-and-both-signs-at-the-same-named-price)

At every hard W19 singleton magnitude, one construction allows **32 of
the 44 higher rewards to be fixed arbitrarily**, including all four
players' rewards when exactly 0 and 1 quit. It puts upper bounds on the
other twelve centered joining rewards. Ten may range over the entire
nonpositive half-line. The other two have negative upper bounds
determined solely by the singleton payoffs. The proof covers equality
at the bounds and arbitrary signed own levels. It switches between a
sure opening, a return with both 0 and 1 active, and a return where one
of them waits. Games outside the twelve inequalities remain to be
covered by other constructions.
[Signed 01 rewards and the twelve inequalities](ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE.md#an-actual-three-solo-side-when-the-two-01-joining-fees-have-arbitrary-signs) ·
[Independent review](../feedback/ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE__BY_ASTRA_CAP_SECTION.md)

A separate W19 construction covers finite rewards for joining a hostile
player. Fix any hard singleton magnitude and any finite `D > 0`. Give
player 3 the centered reward `D` when exactly 0 and 3 quit, let each
waiting player receive the sum of its centered singleton rewards from the
quitters, and set every other participating higher reward to `τ`. For
all sufficiently small positive `τ`, this game has a uniform-equilibrium
payoff for arbitrary signed own levels. The threshold depends on both the
singleton matrix and `D`. Depending on the payoffs, the construction
uses a sure opening by player 3 or a sequence of dates with three possible
quitters and a continuation made of solo phases.
[Finite-price construction](ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE.md) ·
[Review of both alternatives](../feedback/ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE__BY_ASTRA_RING_COMPARISON.md)

W19 and W21 are the only strict classes with seven positive foreign singleton
comparisons. Under a hypothetical positive gap, changing one row gives a
limit of private calendars where the other three original players have
zero deviation gain. For a chosen observer, every profitable deviation by
player 0 on that same law increases the observer's actual payoff by a
fixed positive fraction of player 0's gain. The eligible observers are 1
and 3 on W19 and 1 on W21, in printed labels. The law can depend on the
chosen observer, and preserving the observer's incentives after the
deviation remains open.
[Maximal sign patterns and the three-obedient construction](ASTRA_CALIBRATION__ONE_CALENDAR_IDENTIFIES_ALL_FOUR_REWARD_ROWS.md#a-single-original-three-obedient-law-on-the-two-maximal-strict-classes) ·
[Independent review](../feedback/ASTRA_CALIBRATION__ONE_CALENDAR_IDENTIFIES_ALL_FOUR_REWARD_ROWS__BY_ASTRA_ORDERED_DEBT.md)

The strict sign census gives a necessary condition for failure with all
44 original higher receipts held fixed. Independently lower only the
four raw own-singleton receipts.
There is a single strictly positive vector of reductions at which the
altered game is solved. For each player one can choose a solving sequence
there on which that player has the largest limiting regret when the four
original payoffs are restored. This regret is positive and can be realized
by advancing its stopping date. On each sequence all four players obey
every delay to vanishing error on the original game. The four sequences
can differ. This works in all 21 classes if the path of altered singleton
payoffs may cross into other classes. W14, W19 and W21 are precisely the
three masks where changing **any one** hostile singleton comparison to
favorable leaves the hard census. For them the argument works throughout
the original chamber up to its faces, at every hard magnitude. Instead,
in each row one can raise the recipient's payoffs at a named donor's
singleton and at the pair formed by the recipient and that donor. This
gives a within-chamber version in thirteen classes, with the donor quitting alone after the
respective player's best deadline with positive probability. Repairing
all advances jointly is open.
[Four-player boundary theorem](ASTRA_ORDERED_DEBT__FOUR_ORIGINAL_BEST_ADVANCES_AT_ONE_MAXIMAL_CLASS_SINGLETON_PRICE.md) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__FOUR_ORIGINAL_BEST_ADVANCES_AT_ONE_MAXIMAL_CLASS_SINGLETON_PRICE__BY_ASTRA_UNRESTRICTED_FIN4.md)

Two W19 constructions beyond the six pair tests have different rank conclusions.
In the exact rank-three family, two sure quitters on 01 invite player 2 to
join, and all three players prefer quitting at 012. The remaining player
strictly prefers waiting. A second open family at every hard magnitude
excludes every sure opening but has a proper four-player stationary
equilibrium. Within the construction a further open family has four distinct
proper stationary equilibria using the four different named triples, all at
the same table. Its minimum rank is exactly three, even though the same
table also admits full-support stationary play. [Exact rank-three comparisons](../feedback/ASTRA_CALIBRATION__ONE_CALENDAR_IDENTIFIES_ALL_FOUR_REWARD_ROWS__BY_CODEX_PRICE_SIMPLEX.md#two-deleted-clocks-and-a-w19-family-of-exact-rank-three) ·
[Stationary family and review](../feedback/ASTRA_ORDERED_DEBT__AN_ORIGINAL_RIVAL_RESPONSE_ON_THREE_STRICT_CLASSES__BY_CODEX_PRICE_SIMPLEX.md)

For dense W19 keep all 44 higher rewards fixed and vary only player 0's
positive receipt `G₀₃` when 3 quits alone. A hypothetical failure lies
between solved endpoints. On a materially reached restart, an equilibrium
at the upper endpoint assigns positive probability to an actual solo exit
by 3. At the lower endpoint, the comparison detects a draw by 3 which
player 0 preempts or ties. These conclusions use the original deviation
tests on the respective endpoint calendars. Combining them into an
equilibrium at one interior price remains open.
The same notebook constructs an open family at every hard W19 singleton
magnitude in which UE exists, all four players must each quit first **alone**
with probability bounded away from zero, and stationary regret is bounded
away from zero. Thus the same W19 singleton magnitudes admit both rank-three
and rank-four tables, and stationary play cannot settle the entire latter
case. See the proof for its positive-own-level condition on the regret floors.
[Opposite stopping tests on a fixed W19 table](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_CODEX_PRICE_SIMPLEX.md)

There is also a lower endpoint where player 0's receipts at singleton 3
and at coalition 03 are reduced by the same amount. On that endpoint's
calendar, delaying player 0's original draw reveals a positive probability
of strictly preempted arrivals by 3. The prescribed outcome on that event
is exactly singleton 0. At the upper endpoint an advance displaces actual
singleton 3. These comparisons preserve the other three players' original
incentives before making the deviation. The calendars can differ, and
obedience after the deviation remains open.
[Matched lower endpoint](ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY.md) ·
[Review of the deadline substitutions](../feedback/ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY__BY_ASTRA_RING_COMPARISON.md)

One can instead vary only player 3's reward at exact coalition 03. From
any hypothetical W19 counterexample this leads to a solved game at a
finite price. In the centered game, track the least probability of
perpetual continuation among limits of profiles with vanishing regret.
If this probability falls strictly below its starting value while still
positive, the common-raise construction produces an escape packet with
the **specified pair 03** at the selected minimum. Otherwise the least
probability drops to zero at the first solved price. There, every
absorbing zero-regret limit assigns positive mass to 03, while a second
zero-regret limit has positive probability of perpetual continuation.
Producing an equilibrium at the starting price from either alternative
remains open.
[Price argument and exact hypotheses](ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY.md#a-prescribed-03-pair-on-the-special-positive-never-minimum-or-a-jump-to-zero) ·
[Independent review](../feedback/ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY__BY_ASTRA_ESCAPE_FACE.md)

Raising player 3's rewards at both 03 and 23 gives a different
alternative at a common finite pair of prices. On one calendar, a
near-best original response by player 3 may reduce the probabilities of
both exact pairs by positive amounts. The prescribed calendar then also
has a positive probability of singleton 3. Otherwise there are two
distinct limiting calendar descriptions at the same prices, one for
each dominant pair reduction. They may have the same prescribed exit
distribution while differing in their deviation payoffs. Players 0, 1
and 2 obey at the original rewards before player 3 changes its clock.
Whether they can still be kept obedient after a profitable change is open.
[Two-price argument](ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY.md#one-original-debtor-and-two-competing-material-pair-expenditures) ·
[Review of the common-price and common-response claims](../feedback/ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY__BY_ASTRA_PRICE_CLIFF.md)

At a W19 source minimizing the sole debtor's debt, a putative failure
imposes a condition on every finite menu of quitting dates. Let the debtor's
prescribed payoff be $u>0$, its remaining debt be $m>0$, and $D$ be the
maximum of zero, its losses when rivals quit, and its gains from joining
them, all in the centered reward table. Give the debtor a payoff $\theta$
if everyone waits and each other player its cap. For
$Du/(D+m)<\theta\le u+m$, as regret tends to zero the probability that
any player chooses a finite quitting date must go to zero, uniformly over
menu lengths. The interval extends below the debtor's prescribed payoff.
[Finite-menu isolation and the exact lower endpoint](SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF.md) ·
[Independent review](../feedback/SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF__BY_RECIPROCAL_INTERIOR.md)

The isolation interval extends strictly below its displayed lower endpoint
for every completion, by an amount that may depend on the table and on
the minimizing source. At the endpoint any nonblank limit requires the
debtor to take a finite quitting date with probability tending to one.
Appending a finite punishment by a player whose singleton exit harms the
debtor then gives an equilibrium for the original signed game. If an
original failure persists, the highest positive price at or below the cap
that permits a nonblank limit, when it exists, is attained by one date of
mixing at that very price. Thus arbitrary finite calendars can be replaced
by a finite system at this fixed source. Existence of such a positive price
and a construction at the original rewards remain open.
[Endpoint repair and the one-date test](SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF.md#a-signed-repair-at-every-endpoint-and-a-one-date-test-at-positive-prices) ·
[Independent review](../feedback/SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF__BY_RECIPROCAL_INTERIOR.md#signed-near-sure-repair-and-positive-terminal-prices)

The minimization hypothesis matters for this route. At every hard W19
magnitude there is a finite table with a physical opening that gives
positive payoffs and leaves only player 2 with a profitable deviation.
No strictly positive continuation vector admits a nonblank one-date Nash
profile. Nevertheless all four players quitting independently with
probability one half on every date gives a stationary uniform equilibrium.
Thus the displayed opening has positive debt while the global minimum is
zero. Using only a positive payoff and three obedient players would lose
the hypothesis needed to force a positive-price contact.
[Finite example and exact profile](SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF.md#a-positive-physical-sole-debt-source-without-any-positive-price-one-date-contact) ·
[Independent review](../feedback/SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF__BY_RECIPROCAL_INTERIOR.md#a-physical-sole-debt-source-without-one-date-contact)

Even testing every initial schedule up to a fixed length can miss an
improvement. At each hard W19 magnitude one fixed game has a sequence of
positive-payoff profiles in which only player 2 has positive regret, and
that regret tends to zero. For each finite $L$, at every sufficiently late
profile, prepending any nonblank schedule of at most $L$ dates that keeps
the other three players obedient strictly increases player 2's regret.
The game itself has an equilibrium and its global minimum regret is zero.
The order of these quantifiers matters when testing global minimality.
[Finite-length construction](SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF.md#exact-finite-length-minimality-at-physical-sources-on-one-fixed-table) ·
[Independent review](../feedback/SEVEN_POSITIVE__FINITE_TIMING_GAMES_BELOW_THE_W19_PRESCRIBED_PAYOFF__BY_RECIPROCAL_INTERIOR.md#bounded-length-graft-minimality-at-one-physical-table)

One W19 test applies at every hard singleton magnitude with arbitrary
finite baselines for all 44 higher rewards. Fix the other three rows and
make waiting increasingly favorable in player 1's eleven higher entries:
raise passive receipts and lower participating receipts, with at least one
change tending to infinity. Write `Δ` for the determinant of the singleton
submatrix on players 0, 2 and 3. If `Δ < 0`, every sufficiently late table
has a full-support stationary equilibrium with quitting hazards tending to
zero. If `Δ > 0`, this particular type of stationary solution is excluded.
At `Δ = 0` a finite semialgebraic test on the retained entries decides
whether a four-player or three-player stationary solution of this type
exists. The exclusion leaves other scales and nonstationary equilibria open.
[Stationary classification and proof](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#the-exact-small-stationary-alternative-for-a-favorably-repriced-owner-1) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_CODEX_PRICE_SIMPLEX.md)

If **all seven** of player 1's rewards for joining tend to minus infinity,
the four passive rewards need only have a common lower bound. With the
remaining 33 entries and singleton matrix fixed arbitrarily, three finite
tests then exhaust the nonblank stationary comparisons at every sufficiently
late table. They are the singleton interval for 1, a stationary comparison
in the actual three-player game on 0, 2 and 3, and the determinant and
near-zero sign test above. Each success supplies an original signed UE.
On some W19 families all three tests fail and UE requires both a
nonstationary profile and four possible first quitters.
[All-scale criterion](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#all-stationary-scales-when-the-seven-joining-costs-grow) ·
[Independent check](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_CODEX_PRICE_SIMPLEX.md)

A three-date equilibrium gives affirmative coverage at every hard W19
singleton magnitude and arbitrary signed own levels. Players 0 and 1
mix on the first date, player 2 on the second and player 3 on the third,
then the schedule repeats. Of the 44 higher rewards, 28 are unrestricted.
On coalition `{0,1}`, player 2's receipt is also unrestricted, player 3's
is nonpositive, and the two quitters' receipts lie in a neighborhood of
zero depending only on the singleton matrix. Twelve other specified
joining rewards are nonpositive. On an open subfamily, all four first
quitters are necessary and stationary profiles have positive regret
bounded away from zero.
[Period-three theorem and the exact positions](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#a-proper-three-date-return-through-two-unrestricted-passive-prices-on-one-side) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_ASTRA_GLOBAL_CLASS_RETURN.md)

The attached negative-pair theorem already gives an eight-sign W19
criterion at every hard singleton magnitude and arbitrary signed own
levels. Write `Z_i(S)` for player `i`'s payoff
when exactly coalition `S` quits, minus its own singleton payoff.
Require `Z₀(01), Z₁(01) ≥ 0`. For each `i = 2,3`, require
`Zᵢ(0i), Zᵢ(1i), Zᵢ(01i) ≤ 0`. The **36 remaining higher rewards
are independently arbitrary real numbers**. These signs guarantee
ordinary UE. Either all four players act over the period or player 2
always waits. Splitting the solo dates preserves one payoff target as
the accuracy improves. The six nonpositive entries can also be tested
through two linear inequalities at the actual mixed date.
[Earlier theorem on W15, W16, W18 and W19](../exports/ATTACHED_NEGATIVE_PAIR_COMPLEMENTARY_SOLO_UNIFORM_EQUILIBRIUM.md) ·
[W19 proof and the actual-date comparisons](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#a-three--or-four-owner-return-with-36-arbitrary-higher-coordinates) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_CODEX_PRICE_SIMPLEX.md)

After the relabeling in the proof, the same eight weak signs now give
UE on fourteen masks at every hard magnitude. The ten additional masks
are W1, W3, W5, W6, W8, W11, W12, W13, W17 and W21. In W21 this includes
an open family at each hard magnitude where every stationary profile
has positive regret bounded away from zero and every sure opening fails.
The result covers a region of each class with 36 unrestricted higher
entries. It leaves the other sign combinations open.
[Fourteen-class criterion and role assignments](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES__BY_ASTRA_ORDERED_DEBT.md)

W21 also distinguishes the number of possible first quitters from the
coalitions that must actually occur. At every hard singleton magnitude
there is an open family where the unique smallest support of a limiting
first-exit law consists of the four singletons and one specified pair.
All five are compulsory, and a single construction attains precisely
those five. Other completions at the same magnitude can require all
fifteen coalitions. Separately there is an open set of the 40 pair and
triple rewards on which the minimum number of possible first quitters is
four for **every** vector of real grand rewards. For each fixed nongrand
table in this set the same pair-and-solo construction works at all four
grand prices. The five-coalition necessity has its own local hypotheses.
[Five required outcomes](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md#five-required-exact-coalitions-all-attainable-in-one-law) ·
[Open set with four free grand rewards](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md#an-open-set-of-all-forty-nongrand-rewards-with-the-whole-four-grand-fiber) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES__BY_ASTRA_ORDERED_DEBT.md)

The size of a simultaneous first exit supplies a separate lower bound.
At every hard W19 magnitude, some solved open set with positive own levels
requires at least three players to quit together with probability bounded
away from zero at every sufficiently high accuracy. At the printed matrix,
one can require the exact coalition `{0,1,3}`. These tables rule out
extending the pair-and-solo schedule above to the entire class.
[Compulsory triple proof](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#two-small-joining-prices-can-force-an-actual-triple) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES__BY_CODEX_PRICE_SIMPLEX.md)

On W21 the sparse-table count leaves sixteen candidate supports with six
nonzero higher rewards. On their specified positive-price templates all
six pair tests fail. The following decision for `A₃` covers every hard
W21 singleton magnitude and the entire positive six-price range, including
equality. The proof defines `K,N,L`, and `u,v` for both implementations of
the withdrawal rewards.

| Condition | Minimum-first-quitter conclusion |
| --- | --- |
| `K N ≤ (−Gᵤᵥ)L` on any of the sixteen supports | A sure opening using three owners gives exact rank three. |
| Above that threshold on the four supports with `(u,v,a,b) = (1,0,2,3)` | Exact rank three if and only if the stated stationary 013 inequality passes. |
| Above the threshold on the other twelve supports | `A₃` fails. |

Where `A₃` fails, all four owners are necessary for a solution. Exact
rank four additionally requires an independent proof that `A₄` holds.
[W21 templates, exact tests and proofs](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md) ·
[Independent review](../feedback/ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER__BY_ASTRA_ORDERED_DEBT.md)

On the four W21 supports admitting the stationary triple, fix the other
four prices. Any failure as the two remaining prices `K,N` vary must be in
a compact subset of the positive quadrant. The exterior construction gives
a three- or four-player return for all sufficiently large `K`, uniformly
in `N`. It also covers certain dense perturbations. A different sufficient
condition leaves five prices completely free on these four supports:
choose the grand reward `R_b` sufficiently small and positive for the
fixed singleton matrix. The remaining five positive prices may vary
independently over their entire range.
[Uniform exterior theorem](ASTRA_ORDERED_DEBT__A_THREE_OR_FOUR_PLAYER_RETURN_AT_A_WITNESS_TWENTY_ONE_TRIPLE_PRICE.md) ·
[Independent review](../feedback/ASTRA_ORDERED_DEBT__A_THREE_OR_FOUR_PLAYER_RETURN_AT_A_WITNESS_TWENTY_ONE_TRIPLE_PRICE__BY_ASTRA_TRIPLE_RAY.md)

On the printed W21 matrix, two of these four supports have **exact rank
four for every positive pair `(R_u,R_v)`** throughout specified regions
of the other prices. Take `K` sufficiently large. On the passive-`N`
support with participating `L`, take `(N,L/K,R_b/K²)` in the stated open
neighborhood of `(10,8,2/25)`. On the passive-`N`, passive-`L` support,
the corresponding center is `(7,4,1/20)`. The proof covers an unbounded
range of each grand reward independently by combining a proper three-date
calendar with stationary and sure openings. [Two-price regions and proof](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md) ·
[Independent review of both regions](../feedback/ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER__BY_CODEX_PRICE_SIMPLEX.md)

For the printed matrix with passive `N` and participating `L`, a stronger
result decides existence whenever `N` is bounded above and `K` is large.
For each finite `Nmax > 0` there is a threshold `K₀(Nmax)` such that every
`0 < N ≤ Nmax` and `K ≥ K₀(Nmax)` admits UE for **all four other prices**
`L,Ru,Rv,Rb > 0` independently. The rank-three test above specifies which
of these solutions require four players. This includes `N` approaching
zero arbitrarily fast. It leaves the intermediate `K` region and permits a
joint escape with both `K,N` unbounded. A complementary result eliminates
many such escapes on this same printed matrix and withdrawal pattern. For
some `c₀ > 0`, every sufficiently large `K` and `0 < N ≤ c₀√K` gives UE
with all four remaining prices arbitrary and positive. More generally, any
sequence of failures with `K → ∞` must have a subsequence with `N → ∞`
on which **all five ratios** `K/N², L/N³, R_u/N³, R_v/N³, R_b/N³` have
finite, strictly positive limits. Those limits are necessary conditions
on a failure, not a proof that such a sequence exists. The case with all
five ratios simultaneously balanced is partly solved. A degree test gives
an equilibrium with all four players mixing on an explicit open box of
limiting ratios, where the previous sure and triple tests fail. The rest
of this regime and the bounded-`K` region have partial coverage.
[Stationary test inside the balanced region](CODEX_PRICE_SIMPLEX__A_STATIONARY_TEST_INSIDE_THE_BALANCED_WITNESS_TWENTY_ONE_REGION.md) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__A_STATIONARY_TEST_INSIDE_THE_BALANCED_WITNESS_TWENTY_ONE_REGION__BY_ASTRA_TRIPLE_RAY.md) ·
[Bounded-withdrawal theorem](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md) ·
[Review including vanishing withdrawal](../feedback/ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER__BY_CODEX_PRICE_SIMPLEX.md)

A separate W21 theorem covers dense tables at every hard singleton
magnitude and every finite price scale. Under two explicit bounds on
grand-reward ratios, it permits all eleven higher rewards of one player
to vary independently over the reals. Twenty-one entries in the other
rows vary in specified directions, and the positive withdrawal price
uses either of two positions. The remaining eleven entries are fixed
at the centers. The stationary equilibrium persists on an open
neighborhood in the other three rows uniformly over the unrestricted
player's entire row. This enlarges dense-table coverage. The six-entry
specialization already meets a known sure-opening inequality.
[Exact coordinate and ratio hypotheses](CODEX_PRICE_SIMPLEX__A_STATIONARY_TEST_INSIDE_THE_BALANCED_WITNESS_TWENTY_ONE_REGION.md#twenty-one-one-sided-receipts-and-the-whole-entrant-row) ·
[Independent review](../feedback/CODEX_PRICE_SIMPLEX__A_STATIONARY_TEST_INSIDE_THE_BALANCED_WITNESS_TWENTY_ONE_REGION__BY_ASTRA_GLOBAL_CLASS_RETURN.md)

One concrete W21 table tests constructions on the bounded residual. Its
six prices are `(K,N,L,Ru,Rv,Rb) = (8800,33,17400,10000,6880000,1756000)`
with the singleton matrix and passive withdrawals specified in the proof.
It has a positive stationary regret floor at own levels one. Every sure
opening and both three-date patterns tested in the proof fail. The last
two exclusions hold for all hazards on those patterns. An exact integer
subdivision of 20,117 boxes certifies the interior stationary exclusion.
**This benchmark is solved.** Two fully mixed dates followed by a date on
which only `u,v` mix form an exact three-date equilibrium. A rational
certificate checks all 1,024 vertices of a ten-dimensional box and both
quiet-player comparisons. On both passive-`N` supports in these roles,
the two-sure-quitter test and the stationary-triple inequality together
decide `A₃` for all six positive prices. Both fail here, so the minimum
rank is four. Holding the other five prices and the singleton matrix fixed,
all real values of `Rv` are solved, with exact rank four for `Rv > 0` and
three for `Rv ≤ 0`. The continuum certificate uses 220 rational parameter
intervals, 219 overlaps, and separate sure-opening arguments at the ends.
The line also persists over an open neighborhood of the other five prices
and singleton magnitudes within the same sparse template. At the benchmark's
fixed four other prices the sure-opening test is also decided everywhere in
the `(Ru,Rv)` plane. Any remaining case lies strictly inside a bounded
region with `0 < Ru < 89,000` and `6,676,000 < Rv < 6,953,000`. For
every `0 ≤ Ru ≤ 5,000`, an exact interval certificate together with
the sure openings now covers every real `Rv`, including the portion
where both sure tests fail. A second certificate connects this strip to
`Ru = 11,000`. Together with the nonpositive-price cases, this covers
**every real `Ru ≤ 11,000` and every real `Rv`**. The minimum rank is
four when both prices are positive and three elsewhere in this set.
Consequently a failure on this plane would have `11,000 < Ru < 89,000`.
For `5,000 ≤ Ru ≤ 11,000` and `Rv ≥ 6,600,000`, UE also persists when
all other 42 higher entries and the twelve centered foreign singleton
receipts vary in one fixed open neighborhood, with arbitrary own levels. General `A₄`
membership when these two tests fail remains open.
[Input, stationary exclusion and rank theorem](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md) ·
[Independent rank audit](../feedback/ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN__BY_ASTRA_TRIPLE_RAY.md) ·
[Three-date construction and certificate](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md) ·
[Proof and reproduction command for the full strip](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md#the-whole-second-grand-price-line-for-every-first-grand-up-to-5000) ·
[Second strip and independent perturbations](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md#connecting-the-full-second-price-lines-between-5000-and-11000) ·
[Independent equilibrium audit](../feedback/CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME__BY_ASTRA_ORDERED_DEBT.md)

#### Returning to zero continuation values in W11

At every hard W11 singleton magnitude there is an exact test for
whether profiles with vanishing regret can also have vanishing
probabilities of perpetual continuation, simultaneous first exits, and
first exits involving a specified player `o`. For each possible sole
quitter `j ≠ o`, ask whether one number
`h ∈ [0,1]` satisfies `h Jᵢⱼ ≤ Gᵢⱼ` for every `i ≠ j`, including
`i = o`. Here `Jᵢⱼ` is player `i`'s centered reward for joining
`j`, and `Gᵢⱼ` is its centered reward for letting `j` quit alone.
Such an approximation exists exactly when at least one test passes.
A passing test yields the original signed singleton payoff as a UE
payoff. If all four sole-quitter tests fail, any profile with sufficiently
small regret, simultaneous-exit probability and perpetual-continuation
probability must give every player a positive lower bound on first-exit
participation. The bound depends on the table. The proof keeps the
omitted player's clock and deviations when passing to a continuation.
[Three-player test and four-player equivalence](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#full-game-consequence-when-one-identity-is-asymptotically-omitted) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_INTRINSIC_GAME.md)

Failure of all four tests alone cannot force a simultaneous exit. At
every hard W11 magnitude there is an open set of the twelve directed
pair-joining rewards for which all four tests fail, yet one player at
a time mixes in the repeating order `0, 1, 3, 2`. The four quitting
probabilities give each player its own singleton payoff at its active
date, and the pair-joining inequalities make the others willing to wait.
This gives an exact periodic equilibrium for **arbitrary values of the
other 32 higher rewards** and arbitrary signed own levels.
[Four-date construction](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#an-exact-four-solo-calendar-at-every-hard-w11-magnitude-with-all-four-singleton-tests-failing) ·
[Independent review](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_ASTRA_CAP_SECTION.md#the-exact-four-solo-construction)

Another open set of the twelve joining rewards, again at every hard
W11 magnitude, distinguishes exact play from approximation. There is
no absorbing exact terminal equilibrium with zero probability of a
simultaneous first exit. Nevertheless, spreading player 2's prescribed
quitting probability over increasingly many dates gives a fixed
uniform-equilibrium payoff using only solo exits. All four singleton
tests fail and the other 32 higher rewards are unrestricted.
[Exact-order test and approximation](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#every-hard-magnitude-also-separates-exact-and-approximate-tie-free-play) ·
[Independent review](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_ASTRA_CAP_SECTION.md)

There are also explicit W11 games at every hard singleton magnitude
where **all four tests fail and UE exists**. In each tour the four
players can quit together on one date, three of them can quit together
on another date, and three solo phases complete the return. Refining
the solo phases gives one fixed target against unrestricted deviations.
Thirty-one original higher rewards may be chosen arbitrarily first.
The construction selects the remaining thirteen. In each of three
rows it fits the reward for joining the three-player exit and then the
reward at the four-player exit, keeping the player's quitting payoff
fixed on both dates. It does not cover all tables failing the tests.
[Two-joint-date construction](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#two-joint-dates-at-every-hard-w11-magnitude-when-all-four-singleton-intervals-fail) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_ASTRA_W8_ORDER.md#independent-review-of-the-two-joint-dates-at-every-hard-magnitude)
· [Fitting both dates with 31 independent entries](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md)
· [Review of the 31-entry construction](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_ASTRA_CAP_SECTION.md)

For every hard W11 singleton magnitude and every choice of own singleton
rewards, **all twelve pair-joining rewards can be prescribed in advance**.
With them one may prescribe fourteen passive higher rewards and eight
triple or grand-coalition joining rewards. For every assignment of these
34 specified entries there exists a choice of the remaining ten that
gives a uniform-equilibrium payoff. The proof uses two reserved triple
rewards for player 2, whose probabilities occur in different ratios on
the two joint dates. Thus the two required quitting payoffs for player 2
can be met simultaneously. Covering a game in which the ten remaining
rewards have also been prescribed is still open.
[The 34 entries and the two payoff equations](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#thirty-four-freely-assigned-cells-including-every-reward-for-joining-one-rival) ·
[Independent review](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_ASTRA_CAP_SECTION.md#all-twelve-pair-joining-fees-in-the-34-entry-theorem)

Two open-set results have different quantifiers. For each assignment
of 25 specified original entries, there is a completion in an open set
of solved higher-reward tables. Separately, at every hard W11 singleton
magnitude there is an open set of solved tables where all 28 centered
rewards for participating in a nonsingleton exit are strictly positive.
The neighborhood may depend on the chosen table. The positivity result
does not allow arbitrary specification of all 28 rewards.
[Open set through prescribed entries](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#an-open-set-of-full-reward-tables-through-each-specified-25-coordinate-fiber) ·
[Positive participating rewards](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#all-28-original-participating-higher-receipts-can-be-strictly-positive) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_ASTRA_GLOBAL_GLUING.md)

At the W11 singleton matrix of determinant 4568, give each player who
waits the sum of that player's centered singleton rewards for the
quitters. If some own singleton reward is positive and all 28 centered
joining rewards are strictly positive and sufficiently small, every exact
terminal equilibrium is ruled out. For each fixed upper bound on the
period, the infimum of terminal regret over periodic profiles with that
bound is strictly positive. Hence an approximation by periodic profiles
on any such game would require unbounded periods.
[Proof for the additive table](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#a-different-positive-joining-regime-rules-out-every-exact-equilibrium) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_FOUR_CLOCK_ORDER.md#the-small-positive-additive-passive-obstruction-at-determinant-4568)

Within this same family there are games for which a fixed
uniform-equilibrium payoff is attained to arbitrary accuracy. For every
sufficiently small positive `η`, prescribe all seven centered joining
rewards of each recipient independently: those of player 0 in
`[η, 2η]`, those of players 1 and 3 in `[η², 2η²]`, and those of
player 2 in `(0, 2η]`. All rewards are now fixed. A repeating strategy
with period depending on the accuracy works against every unilateral
behavioral deviation. For any positive own singleton reward the preceding
exclusion also holds at precisely this table. Equal positive joining
rewards across all four players are outside these ranges for small `η`.
[Strategy for the specified table](ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES.md#an-adaptive-return-on-the-additive-w11-table-with-small-positive-participation-receipts) ·
[Independent review](../feedback/ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES__BY_ASTRA_CAP_SECTION.md)

The equal-fee case has a separate construction. At the same matrix with
additive passive rewards, set every centered joining reward to the same
sufficiently small positive `τ`. Two adjustable solo phases and a
sequence of dates on which players 1 and 3 can both quit give one fixed
uniform-equilibrium payoff. Adjusting the two solo masses restores two
continuation values at once. The proof also works with the following
independent changes at any such `τ`:

- The two players' joining rewards on 13 and the six rewards for either
  quiet player joining 1, 3, or both may vary in a neighborhood of `τ`.
- The two quiet players' passive rewards at 13 and all singleton
  comparisons may vary in neighborhoods of their original values.
- The other **34 higher rewards** may be prescribed anywhere on the real
  line, and own singleton rewards may be arbitrary.

Thus existence holds on an open set in all 60 raw rewards. The exact
equilibrium exclusion above applies at the equal-fee additive game if
some own singleton reward is positive. Its payoff hypotheses must be
checked separately when varying the other 34 rewards.
[Equal-fee strategy and ten controlled entries](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#adjustable-solo-duration-at-equal-positive-fees-on-the-additive-4568-table) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_ASTRA_GLOBAL_GLUING.md#adjustable-equal-fee-return-with-additive-passive-rewards)

For a Lean implementation the rectangle step already has a generic
theorem, `exists_rectangular_zero_of_strict_face_signs`. It requires
a continuous field and strict signs on the four faces in dimension two.
The construction above supplies the game-specific field, sign bounds and
incentive inequalities in ordinary mathematics.
[Rectangular Poincaré–Miranda theorem](../../MathUE/Topology/RectangularPoincareMiranda.lean)

##### Two tests on positive participating rewards at every hard W11 magnitude

Fix any hard W11 singleton matrix, any signed own singleton rewards,
and any 16 centered higher rewards to players who wait. The two tests
below hold for this entire range, including nonadditive passive rewards
of either sign. Write the 28 centered higher rewards to players who quit
as `ε` times positive constants. Let `rᵢⱼ` denote the constant for
player `i` joining player `j`. In the letter matrix of the proof put
`K = k/j` and `α = d/f`.

- If `r₀₁ + αK r₀₃ > (a/k)(K r₃₀ + r₃₁) + (c/f)(K r₁₀ + αK r₁₃)`,
  all sufficiently small positive multipliers give UE. Only six of the
  28 constants enter this inequality.
- Fix the other 27 positive constants first. Every sufficiently large
  choice of `r₃₀`, followed by every sufficiently small positive
  multiplier, also gives UE.

In fact only nine participating entries need the positive common scale.
For each of players 0, 1 and 3, these are its two pair rewards against
the other two and its reward on the triple 013. When using the second
test, fix the other eight coefficients in this list before choosing
`r₃₀`. The remaining 19 participating entries have the following
separate allowances:

- **16 may be fixed arbitrarily in absolute units.** For each of
  0, 1 and 3 this includes its four participating entries whose coalition
  also contains 2. For player 2 these are the entries on 02, 012, 023
  and 0123. Together with the 16 passive rewards, this leaves 32 of the
  44 higher rewards unrestricted in sign and magnitude.
- Player 2's remaining three entries, on 12, 23 and 123, require only a
  sufficiently small upper bound on their positive parts. They have no
  lower bound. Player 2 waits on the joint dates and can always refuse to
  join a coalition yielding a large loss.

The threshold for the multiplier may depend on the given rewards and
direction. In particular these tests leave arbitrary assignments of the
nine scaled entries and large positive values of the three upper-bounded
entries open.
[Proof for every hard W11 magnitude](ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES.md#both-full-producers-at-every-hard-w11-singleton-magnitude) ·
[Review of the passive rewards and endpoint](../feedback/ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES__BY_CODEX_CLOCK_VARIATION.md) ·
[Independent review for all singleton magnitudes](../feedback/ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES__BY_FOUR_CLOCK_ORDER.md#extension-of-both-producers-to-every-hard-w11-magnitude) ·
[Proof for the 19 other participating entries](ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES.md#which-participating-receipts-enter-the-material-dates) ·
[Independent review of those entries](../feedback/ASTRA_GLOBAL_GLUING__NO_COMMON_CALENDAR_AFTER_ONE_RECEIPT_CHANGES__BY_CODEX_CLOCK_VARIATION.md#participating-receipts-that-may-be-fixed-in-absolute-units)

##### Restrictions on a hypothetical W11 minimum

For the larger additive 4568 family with all centered joining rewards
nonnegative and sufficiently small, there is a restriction on any
hypothetical positive minimum of total regret. Take a minimizing sequence
in native payoffs whose only player with positive limiting regret is
player 2. A fixed positive fraction of first-exit probability must fall
on dates where player 3's quitting probability is arbitrarily small.
In the limit these dates either have vanishing total quitting
probability per date or have just one active quitter among 0, 1 and 2.
This conclusion uses the finite-deadline optimality of player 2 at the
minimum and permits simultaneous exits elsewhere.
[Occupation bound at the signed minimum](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#an-actual-signed-minimum-at-4568-cannot-concentrate-its-activity-on-dates-with-material-owner-3) ·
[Independent review](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_ASTRA_GLOBAL_GLUING.md)

For any hard W11 singleton matrix, suppose all twelve centered
pair-joining rewards are nonnegative. In the signed minimization with
player 2 as the sole loser and its price coefficient set to one, the
least feasible price among sequences with vanishing simultaneous-exit
probability is exactly `g l/(j+l)`, in the singleton notation of the
proof. A construction with joint dates for 2 and 3 beats that price if
`g > i`, `J₂₃ > 0`, `J₃₂ > 0`, `J₀₂ < b` and `J₁₂ < min(d,e)`.
Under those inequalities a minimizing sequence must retain a date with
positive simultaneous-exit probability in the limit. All 32 higher
rewards outside the twelve pair-joining rewards are arbitrary. The price
is for a constrained regret minimization; concluding UE at the given
rewards still requires a construction or a contradiction.
[Exact price and cheaper joint construction](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#the-exact-collision-free-price-and-a-strictly-cheaper-original-signed-source) ·
[Independent review](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_ASTRA_GLOBAL_GLUING.md)

Fix a continuation with positive values for three players. For the W11
labeling in the proof, any sequence of diffuse solo phases that keeps
those three obedient while returning their values to zero gives the fourth
player a strictly profitable deviation. The bound is uniform over the
length of the return for fixed incoming values. Under four specified
nonnegative joining rewards it also applies when individual solo dates
are interleaved, provided player 2 receives more for joining player 3
than for letting 3 quit alone. At equality the authors construct a
periodic equilibrium with a joint date and two solo dates by fitting
the indicated higher rewards. Arbitrary joint dates remain open.
[W11 return and attained threshold](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_ASTRA_CLOCK_RETUNING.md)

At every hard W11 magnitude, one can choose the other 43 higher
rewards once so that **every real reward for player 2 joining player 3**
gives UE. Up to the payoff for letting 3 quit alone, a periodic profile
works. From that threshold upward, a sure opening by players 2 and 3
works. Both apply at equality. The proof specifies which of the other
rewards must be fitted and checks both openings on the same table.
[Two openings on one price line](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#changing-the-real-opening-on-the-same-w11-price-line) ·
[Independent review](../feedback/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO__BY_ASTRA_W8_ORDER.md)

### Checks to reuse before starting a new route

Cowgill's public proof draft treats arbitrary higher rewards when the
singleton payoff vectors lie in an affine plane. In that case the
centered singleton matrix has rank at most three because each row is an
affine function of the same two coordinates of the quitting player. A hard
nonsingular four-player matrix is outside this hypothesis. For Simon's
specific four-player table, both the local notebook and a separate public
proof give an exact periodic equilibrium.
[Planar-singleton proof draft](https://github.com/bocowgill/planar-quitting-games/blob/08c9bed3bab33a086b2aa72d54e2ca0d4a0fddd9/PROOF.md) ·
[Local Simon construction](CODEX_ROOT__LONG_PERIODS_NEAR_A_FOUR_OWNER_ROTATION.md#an-exact-equilibrium-for-simons-four-player-example) ·
[External periodic construction](https://github.com/bocowgill/simon-quitting-game/blob/126bfc2f6c53cf906203e157f8fad2a6648de79a/PROOF.md)

- **Excluding stationary or collision-free play.** Fixed-singleton completions already
  force nonstationarity and collisions. Examples can even force a grand exit
  on a single physical date. Check which conclusion your proposed construction
  needs and which rewards the example fixes.
  [Fixed-singleton examples](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) ·
  [Grand exits at fixed singletons](CODEX_CHRONOLOGY__FORCING_GRAND_EXITS_WITH_FIXED_SINGLETONS.md) ·
  [Proper-subgame and mixed grand constructions](ASTRA_CHILD_INDEX__WHEN_A_SINGLETON_MATRIX_CAN_FORCE_A_GRAND_EXIT.md)
- **Restarting from a true minimum or changing a priced source.** A true
  punishment cap can be attained on a calendar that stops after one substantial
  backward Nash step. At a nearest grand-price completion the original
  shortfalls can be traced on the same physical law. The missing operation
  is to repair a participant's clock while retaining obedience of its rivals.
  [Punishment example and review](../feedback/ASTRA_INTERIOR_CAP__A_TRUE_PUNISHMENT_THAT_STOPS_AFTER_ONE_NASH_DATE__BY_ASTRA_PRIVATE_CLOCK.md) ·
  [Nearest-completion argument](ASTRA_NEAREST_COMPLETION__ORIGINAL_DEADLINES_AT_RECURRENT_GRAND_EXITS.md)

For other methods, search both filenames and section text. For example,
`rg -il 'matched|witness nine|W9\b' math/notes math/revisit math/exports`
finds papers using different names for the same graph. Search the proof's
filename stem in `math/feedback/` to find the review and its scope. Use
`rg -n 'finFourUniformPayoff_iff_strictClasses' Research Theorems` for the
Lean declaration. The [source guide](../SOURCES.md) points to the literature,
formalized packets, general mathematical lemmas and game-semantic interfaces.

## Status and finish line

[Four-player existence](../../UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean)
also implies that every reward table admits terminal profiles with
arbitrarily small unilateral gain. The following branches record what
each alternative method would require on its own.
[Terminal payoff selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean) · [Exploitability gap](../../UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean)

| Scope | What is established | What would finish this route |
| --- | --- | --- |
| All original games, by source | On a given table the checked atlas has two possible outcomes. If any signed counterexample exists, an open ball of counterexamples has a selectable source entering through `TailEscapeSubsequence` and ending in `FinFourUniformEscapePacket`. An original joint exit is positively reached, and every later literal restart exceeds the entrance threshold. | A proof of UE for this single escape configuration would settle arbitrary Fin4. Converting its actual, higher-debt continuation into UE or a contradiction is open. [Single-obligation theorem](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md) · [Exact source map](#existing-exhaustive-source-map-two-open-consumers) |
| All games, by native rewards | Existence of any counterexample is equivalent to a positive infimum of total regret **on absorbing profiles** for one of the 56-dimensional tables with zero own singleton rewards. After a generic perturbation the least-Never construction partitions such tables into three disjoint cases. | Prove this infimum zero on all three cases, or exhibit one positive infimum. The minimizers used for this partition have a different objective from the source stream above. [Native reduction](#universal-native-domain) · [Three cases](#native-source-geometry-three-disjoint-table-branches) |
| On the residual reward domain, by continuation payoffs | On the hypotheses stated below, UE is equivalent to a cycle at every accuracy in a finite payoff graph. On the normal positive-own branch without a sure opening, UE is also equivalent to convex feasibility at every polynomial degree. Specifying the target or allowable joint exits gives finer tests under their respective hypotheses. | Force recurrence allowing the period to grow, or establish all-degree feasibility for every residual game. A separating polynomial of any one degree at one such table suffices for a refutation. [Payoff graph](#a-finite-payoff-graph-on-the-residual-games) · [Payoff moments](#a-convex-test-on-the-original-payoff-polytope) · [Exit laws](#which-exit-laws-remain-possible) |
| On the same conjecture, by behavioral constructions | Stationary and sure-opening producers, continuous singleton paths, finite calendars with simultaneous exits, and variable-length constructions cover overlapping classes. The constant, triangle and quadrilateral tests decide the continuous singleton path question on every singleton matrix. Higher rewards govern the payoff for joining another quitter. | Construct or exclude the remaining behavior on actual rewards. The four disjoint work-queue arms take the complement of five named raw criteria only. A complete executable registry of the union of all known sufficient criteria is still missing. [Which cases count toward completion?](#which-cases-count-toward-completion) · [Singleton paths](#a-complete-test-for-continuous-singleton-paths-on-every-matrix) · [Raw work queue](#reward-class-work-queue) |

The integrated chronological approach also has a rank reduction to positive total slope, zero-debt support entry, or a paid off-minimum row. Its consumers require chronological blocks or an admissible return with the stated source data. On the negative side, a Research theorem gives a rational semidecision procedure that eventually returns a certificate if any real Fin4 counterexample exists. Any bounded run without a certificate leaves the question open. The conference formalization records for the [source-preserving atlas](../formalized/FIN4_SOURCE_PRESERVING_COMPLETION_ATLAS.md) and [negative search](../formalized/EXACT_FIN4_SCALE_RESOLUTION_AND_COUNTEREXAMPLE_SEMIDECISION.md) state which parts have reached Lean. The Lean claims in this note were checked against declaration text. No fresh Lean build is claimed. [Current proof dependencies](../../docs/FRONTIER.md#current-proved-dependency-dag) · [Rank reduction](../../UniformEquilibrium/Diagnostics/Quitting/StoppingLaw/Endpoint/FlatCirculationSupportRankElimination.lean) · [Counterexample search](../../Research/Quitting/FinFourCounterexampleSemidecision.lean)

**A bounded joining reward on every singleton matrix.** Fix any real hollow singleton comparison matrix, allowing ties. It selects a recipient $o$ and a rival $j$. Holding the other entries fixed, either tail of the single centered reward $Z_o(\{o,j\})$ gives an original uniform equilibrium. On every strict matrix surviving the singleton exclusions, the proof produces an exact stationary profile with at least three positive hazards of order $1/|Z_o(\{o,j\})|$. It also covers a second independently signed scale carried by the two triples containing $o,j$ with positive comparable coefficients. The ten other higher rewards in the selected recipient’s row can grow without limit in the directions that reinforce the selected reward. The other three rows have bounds growing with coalition size. The remaining obligation includes intermediate values of the selected reward and simultaneous growth outside these bounds. [One joining payoff on every singleton matrix](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md)

For a sufficiently negative joining reward, every surviving strict singleton class now admits a choice of joining player and donor that allows one complete recipient row to vary freely. At price $-K$, the other nonsingleton entries of the three controlled recipients may have magnitude up to $\delta K^{|T|-1}$ for coalition $T$. All 15 original rewards of the free recipient may change, including singleton comparisons. In eight of the 21 strict classes two complete rows are free. The direct tests also apply throughout 34 of 46 one-tie, 21 of 39 two-tie and 4 of 10 three-tie classes. These are price-dependent exclusions; the unrestricted values at the selected pair still matter. [Negative joining price and a free recipient](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md#a-fully-unrestricted-recipient-on-every-strict-singleton-chamber)

For a chosen three-player child with individually finite approximate equilibria, the largest gain a quiet fourth player can achieve in the limit is exactly the supremum of zero and the gains at two kinds of one-date opening. One uses a three-player Nash opening with an attainable continuation exit law. The other has a sure quitter and tests the cost of refusing to quit. A sufficient test on the seven-coalition simplex can certify a lift even when the fixed withdrawal inequalities fail on all fourteen proper children. The separating example also has a mixed stationary equilibrium. On another surviving singleton matrix a child debt of $t^2$ can leave the outsider a gain of $t$, even though the lift works at vanishing regret. [Quiet-player product test and exact regret](../revisit/WITHDRAWAL_AND_PRODUCT_OPENINGS_FOR_A_QUIET_PLAYER.md)

**The singleton boundary for the two behavioral requirements is exact, including magnitudes and ties.** Fix all sixteen original singleton payoffs. A completion with uniform equilibrium can require both nonstationarity and a simultaneous first exit of uniformly positive probability on one date if and only if some own singleton reward is positive, the centered singleton matrix has no continuous singleton path, and its minimum map has degree one at zero. If these tests fail, every completion has stationary or collision-free approximations. If they pass, the construction works at that exact matrix and can place it at the center of a full-dimensional open set. This covers all 21 strict and 95 tied sign classes. The 116 printed matrices also have independently checked rational completions. The conjecture remains open for arbitrary choices of the 44 higher rewards on the surviving matrices. [Fixed-singleton theorem and decision tool](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) · [Explicit completions](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md#both-requirements-occur-on-all-116-singleton-sign-classes)

For every surviving singleton sign class, the signs now identify exactly which columns of the inverse must be strictly positive under the matrix conditions for a counterexample. This covers all 116 classes, including ties. An integer matrix on the same face shows the limit of the inference for every remaining column. In particular, 50 classes force at least three positive inverse columns. Three such columns permit 24 independently variable favorable higher rewards at every price scale under the existing bounds on the other entries. The signs also force strictly negative columns, and in 37 classes all four columns have a definite sign. There every row admits eleven independently variable aligned prices. A pure equilibrium already exists on these aligned tables. The new construction gives, in addition, a proper full-support stationary equilibrium when a higher joining advantage involving two or more rivals is strictly aligned. When only the participating pair rewards are marked, the spectral-radius test decides full-support stationarity exactly. [Exact owner lists, boundary counts and equilibrium consequence](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force)

**Every table with at most five nonzero centered nonsingleton rewards has a uniform-equilibrium payoff.** At six, at most 96 of 7,059,052 possible position sets survive. At seven, at most 31,628 of 38,320,568 survive. These are upper bounds on possible supports over arbitrary singleton matrices. A signed test after truncation also bounds regret on dense tables. [Support counts and bounds](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md)

On the six-entry frontier there are eight strict, eleven one-tie and four two-tie singleton sign classes. All 23 have the same further restriction throughout their full singleton magnitude ranges. Complementarity at a specified target either produces a three-player singleton cycle giving equilibrium for every completion, or identifies one outsider with a strictly positive inverse column. That outsider's positive higher reward must exceed a strictly positive threshold determined by the singleton matrix, however large the other five rewards are. With those five fixed the same price must also stay below a finite upper threshold. Hence all sufficiently small six-entry perturbations of the zero higher table are solved at *every fixed singleton matrix*, including ties. The two proofs use an exact three-date equilibrium and a return built from increasingly long private calendars, depending on which outsider receives the positive triple reward. When that reward goes to the selected outsider, a second calendar keeps working above its threshold: the mates mix with one outsider on the first date and with the other on the third. The price bounds hold in all 23 chambers, with both choices of withdrawing mate. At witness 6 an integer table with prices 16, 16, 48 and three unit grand rewards has such an exact equilibrium and a positive regret gap over all stationary profiles. Both properties also hold on an open set of full tables. [Proofs for both assignments](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md)

Some of the middle interval is covered as well. Near integer witness 18 the marked mate's withdrawal advantage may be as large as one with all five other prices independently unbounded, for either choice of withdrawing mate and either implementation of both withdrawals. At high grand prices the proof allows simultaneous variation of all 38 additional higher entries. Near witnesses 6 and 18 a sufficiently large positive passive withdrawal reward can instead be handled by allowing all four players to mix when the three-player calendar gives the fourth player a profitable deviation. The same construction works for a specified withdrawal owner near each of witnesses 8, 19 and 21. Near witness 6, fix any compact positive range for the triple reward $K$. For all sufficiently large mate withdrawals $N$ there is a common $h>0$ such that both mate grand rewards may independently range up to $hN$, and the other withdrawal $L$ and outsider grand reward $R$ may each take any positive value. This holds for either mate and all four passive or participating implementations. Thus an unresolved table at large $N$ in this region must have at least one mate grand reward above $hN$. The sure-opening test then excludes an additional price region for all mate grand rewards, even when both are arbitrarily large. At the printed matrix the region is $2L-R\le h\min(N,K)$, with the corresponding singleton-dependent bound valid throughout its neighborhood. For the opposite entrant assignment near witnesses 6 and 18, every choice of withdrawal owner and implementation is now solved for all sufficiently large $N$ at each fixed choice of the other five prices. Near witness 18 one owner requires two different four-player dates, with a different player using the small quitting probability on each. On a full neighborhood of the twelve singleton comparisons at witness 6, a negative participating mate withdrawal gives exact equilibrium whenever the outsider grand reward satisfies $R\ge C(1+K)^2$, for every positive choice of the other four prices, either implementation of the grand withdrawal and either chosen mate. A sure opening or a period of at most five dates suffices. The period has four dates at the integer matrix. The direct mixed price condition also allows the other mate to supply most of the grand reward. On the same neighborhood the positive passive mate withdrawal admits uniform equilibrium on $R\ge C(1+K)^6$, again with the four other prices independently unrestricted and both grand withdrawals. [Large withdrawal rewards and four-player dates](../revisit/SIX_ENTRY_EQUILIBRIA_WITH_LARGE_WITHDRAWAL_REWARDS.md)

Over all singleton matrices five centered nonsingleton entries suffice to force all fifteen first-quitter coalitions at one physical date. A different five-entry game excludes all stationary approximations and has an exact three-date equilibrium. The minimum for the two requirements to hold in the same game is six on every singleton domain in the table. With at most five edits there are either stationary profiles of vanishing regret or profiles of vanishing regret whose first exits are all singletons. If the sixth-largest centered nonsingleton magnitude on any dense table is $m_6$, one of these two families has regret infimum at most $2m_6$. For arbitrary signed own levels and all 44 higher rewards, every game outside the 21 strict singleton classes and their 95 surviving boundary classes also admits one of these two forms of approximation. Within those classes the coexistence of a stationary gap and a gap on all singleton-only profiles forces all the same positive inverse columns as a counterexample. The proof perturbs the stationary equations on rows with three strictly positive foreign singleton comparisons, then computes the degree on the remaining players. Four edits always leave at least one pure triple or the grand coalition stable. On the singleton matrices that could admit a counterexample the minimum for each requirement rises to six. A single six-entry game can force every sufficiently accurate private profile to have a single date at which **all fifteen nonempty first-quitter coalitions** have probability bounded away from zero. The bounds may depend on the table. A subfamily admits an exact four-date equilibrium and has a positive regret floor on every stationary profile. On this domain five edits leave one of the pair, four triples or the grand coalition as a pure equilibrium. Merely forcing three quitters together has sharp minimum one here, and forcing a grand exit has sharp minimum five. [Proof and exact parameter quantifiers](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md#compulsory-grand-exits-together-with-a-positive-stationary-regret-gap)

### Which cases count toward completion?

A table has 16 singleton rewards and 44 higher rewards. Fix the singleton data and let $G_{ij}=r_i(\{j\})-r_i(\{i\})$. Keep the singleton data for the remaining case analysis precisely when some own singleton is positive, $G$ has no continuous singleton path, and $x\mapsto\min(x,Gx)$ has local degree one at zero. Path absence ensures that zero is isolated. Outside this set every higher-reward completion has UE. Inside, the same singleton data admit both a pure, collision-free stationary example and an example with UE requiring nonstationarity and a simultaneous exit. The remaining question ranges over all 44 higher rewards above each such matrix. [Exact fixed-singleton theorem](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md)

For a proof by cases there are **21 disjoint strict singleton cases up to relabeling**. In each case the obligation is UE for every matrix passing the tests and every completion still outside proved UE families. It suffices to do this on rational tables with all 44 centered higher rewards nonzero. Indeed the unrestricted terminal regret infimum changes by at most $2\|r-r'\|_\infty$. A positive gap at any table would persist on an open ball. That ball contains a rational table off all the singleton-tie and zero-higher-reward hyperplanes, and its strict sign class must be among the 21. This accounts for the 95 tied classes and all sparse tables in the universal proof. They remain informative for deciding individual inputs and for testing constructions. [Strict and tied census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Reward continuity](../../UniformEquilibrium/Quitting/Terminal/TerminalExploitabilityRewardRobustness.lean)

**Whole classes closed for UE: 0 of 21.** For a second measure let $\Delta_C$ be the worst, over a whole sign class with all centered rewards in $[-1,1]$, of the infimum maximum deviation gain over absorbing independent profiles. Zero closes the entire class. No class has a certified positive lower bound. The table gives upper bounds that hold simultaneously over every singleton matrix and all 44 higher rewards. They remain valid with unbounded higher rewards if each row is measured in units of its largest positive foreign singleton. [Definition, proof and finite enclosures](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#worst-case-regret-on-an-entire-singleton-class) · [Exact checker](../experiments/STRICT_CLASS_REGRET_BOUNDS.py)

| Certified upper bound on $\Delta_C$ | Printed witness numbers (W1–W21) |
| --- | --- |
| $1/16$ | 9 |
| $1/13$ | 12 |
| $1/12$ | 1, 2, 3, 4, 5, 10, 11, 13, 14 |
| $1/10$ | 6, 15 |
| $1/9$ | 7, 8, 16, 17 |
| $1/8$ | 18, 19, 20, 21 |

All 21 therefore pass the $1/8$ threshold. Class 9 exposes a limit to this construction. For its literal matrix with positive mate payoffs $1$ and crossed payoffs $-5/16$, even the best choice of constant relative quitting rates has limiting maximum gain at least $1/32$ as the hazards vanish. Any proof at all accuracies must accommodate other profiles on that matrix. [Exact floor for constant relative rates](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#worst-case-regret-on-an-entire-singleton-class)

Exact equilibrium on increasingly long deadline menus also fails as a closure method on each class. At every prescribed singleton matrix, a single completion defeats every choice of which players must quit by the deadline, even if that choice depends on the full table and horizon. Whenever any prescribed own singleton is positive, the same completion also defeats the menu on which everyone may choose Never. If all own levels are nonpositive, perpetual waiting already solves the game. On every surviving singleton face the same table can have an exact stationary equilibrium and approximate menu profiles whose unrestricted regret decays exponentially. [All deadline requirements on one fixed completion](CODEX_ROOT__CANONICAL_EXACT_MENU_OBSTRUCTION_SOURCE.md#one-completion-defeats-all-15-requirements-of-finite-stopping)

Two existing results subdivide these cases in different ways. The first column below records coverage by the nine whole-chamber proofs of the fourth all-four-finite order test. The second records whether the singleton pair condition still permits a six-entry counterexample. A negative in the second column settles every completion with exactly six nonzero centered higher entries there. A positive leaves the other six-entry tests to apply. A fourth-rank certificate leaves higher ranks to prove.

| In one of the nine rank-four closures | Six-entry pair condition permits the signs | Strict census labels | One-tie classes | Two-tie classes | Three-tie classes |
| --- | --- | --- | ---: | ---: | ---: |
| Yes | Yes | 6, 8 | 4 | 2 | 0 |
| Yes | No | 1, 2, 3, 4, 5, 7, 9 | 23 | 29 | 10 |
| No | Yes | 15, 16, 17, 18, 19, 21 | 7 | 2 | 0 |
| No | No | 10, 11, 12, 13, 14, 20 | 12 | 6 | 0 |

Each of the 116 sign classes occurs once. To reproduce the table, enumerate the surviving canonical faces. For the first column, test whether any strict refinement belongs to census classes 1 through 9. For the second, test whether exactly one unordered pair has both singleton comparisons nonpositive and whether both of those comparisons are strictly negative. Stronger results apply to particular magnitudes and higher-reward choices within these cells. [Census enumeration](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) · [Fourth-rank closure count](../experiments/RANK_FOUR_MIXED_THREE_CYCLE.py) · [Six-entry theorem](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md)

A payoff-based proof closes the 21 strict cases above when the union of its proved subsets contains every permitted table. The four [reward work-queue arms](#reward-class-work-queue) partition the generic complement of five named sufficient criteria, and other known constructions already solve games inside those arms. A source-based proof can instead handle the [single uniform-escape obligation](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md) for every selected counterexample source. A refutation on either route needs a positive lower bound on regret at one fixed table against every independent behavioral profile. The [formal rational search](../../Research/Quitting/FinFourCounterexampleSemidecision.lean) can certify that outcome at a finite stage.

Two finer payoff tests now attach to this checklist.

* At the first support size where all protected pure openings can disappear, the 21 strict cases have thresholds from six to nine higher entries. Class 6 leaves 16 six-position sets at a fixed labeling. Class 9 leaves at most 110,124 of 708,930,508 nine-position sets. Nine is sharp at every strict class-9 matrix passing the singleton degree test. A two-date equilibrium then achieves both compulsory nonstationarity and a positive one-date collision floor. The position counts also apply to changes from references with 28 independently variable higher reward parameters. [Counts, reference tables and sharp example](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#the-first-possible-support-size-in-each-singleton-class)
* A separate equilibrium theorem uses two owners whose passive rewards on the other pair are nonpositive and for whom every row that activates either gives some active member a nonpositive forced-quit payoff. This row test reduces to two bilinear functions of two variables. A counterexample must have zero in the four-dimensional interior of the payoff polytope formed from the fifteen exit columns and four unilateral Never comparisons. Equivalently on the singleton frontier, the polytope must reach all four strict negative coordinate rays. The previously unresolved opposed-pair case is compatible with strict singleton classes **4, 7, 9, 10 and 20**, and with 13, 14 and 4 tied classes at one, two and three ties. To reproduce these counts, select a pair of rows whose four singleton comparisons against the other pair are nonpositive, and require the other pair to have at least one strictly positive internal singleton comparison. The higher rewards must still meet the theorem's tests. In class 9 the theorem covers an open family containing a dense table with a positive stationary regret gap and no sure opening. [Continuation argument and payoff tests](../revisit/UNIFORM_EQUILIBRIUM_FROM_DELETING_LOSING_CLOCKS.md#when-two-owners-cannot-begin-quitting-at-a-positive-continuation)

### A reward-independent formulation for arbitrary Fin 4

Subtract each player's own singleton reward from that player's rewards on every nonempty exit. Call the resulting table native. **Arbitrary Fin 4 is equivalent to the following convex-hull assertion in 56 coordinates.** Give each owner two ordered lists of $N$ stopping labels. At each cut the two cumulative counts for that owner differ by at most one. At least one player must have only finite labels on both lists. In the universal equivalence, one may also prescribe the same finite owner for all orders by the [singleton translation](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md). A test observes the order of the first lists and replaces one player's clock by an observed rank or Never. Using independent uniform draws from the second lists, compute how that replacement changes the probabilities of each first-exit coalition, omitting the player's own singleton. For every $N$ and every choice of nonnegative weights on the tests, the convex hull of the weighted change vectors over all admissible orders must contain zero. A strictly separating table would have positive regret on all absorbing private calendars. Raising one player's exit payoffs by any positive amount would give an original counterexample.

For the positive tail there is a stronger one-row statement. Every singleton matrix which could admit a counterexample has a player with a unique strictly positive foreign singleton and two strictly negative ones, including at a tied matrix. Once that row is chosen, a sufficiently large positive reward for joining its unique positive donor needs only one-sided bounds on that recipient’s ten remaining higher rewards. All 45 raw entries of the other three recipients can then change arbitrarily. This explicit estimate follows from the earlier seven-coalition test for one recipient. [One positive joining reward and three free rows](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md#one-positive-joining-entry-and-three-unrestricted-recipient-rows)

Two tests on a pair of recipients also give original uniform equilibrium with the other two entire payoff rows unrestricted (30 raw entries). For each pair of outsider hazards the proposed sure owner must weakly prefer quitting when its mate waits, and its mate must weakly prefer waiting when that owner quits surely. On seven of the 21 strict singleton sign classes, a separate stationary construction applies when selected pair and triple rewards in one row are large at their respective scales. All eleven higher rewards of the other leaf may have arbitrary independent values. The proof also handles a large grand reward and a same-sign triple in the controlling row. A one-sided stationary version covers eight additional mixed-sign core classes, bringing that result to 15 of 21. Neither construction settles all completions of these classes. [Two free rows and the seven singleton classes](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md)

For any nonempty set of strictly positive inverse columns, the corresponding grand rewards can traverse the entire nonnegative orthant except its origin. A full-support stationary equilibrium persists under explicit simultaneous higher-reward errors. As the grand rewards approach zero, twelve participating triples and their paired passive entries can diverge in either sign within the stated bounds, while all four hazards approach one. Contributions to both passive recipients of one coalition can give a positive vector even if one recipient fails its individual sign test. At witness 6, two inverse columns of mixed signs support 22 prices at arbitrary scales when the ratio within each of eleven corresponding pairs lies in $[1/2,2]$ and the stated growth condition holds. This gives a robust full-support stationary equilibrium and includes games in which every stationary equilibrium has all hazards below one. [Positive grand rewards at every scale](../revisit/POSITIVE_GRAND_REWARDS_AT_EVERY_SCALE.md)

The least number of nonzero higher entries needed to require three or four simultaneous quitters in arbitrarily accurate play is zero or four, respectively. On a six-entry family at high grand price $R$, the best possible order of the total probability of a grand first exit is $1/R$. On one date the corresponding sharp order is $R^{-4/3}$. The equilibrium construction and the necessity bounds hold on the same family. [Sharp sparsity and grand exits](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md)

Ranks one through three pass for every signed table in the unrestricted test, and for every native table with any finite owner prescribed. At rank three one can take all four owners finite whenever there is a weak blocker. This uses the 20-plus-one sign classification and a physical continuation after two unobserved dates. Universal rank four remains open. Every positive matching passes rank four for all twelve singleton magnitudes and arbitrary higher rewards. Each player values its mate’s singleton positively and both crossed singletons negatively. Every symmetric matched matrix passes ranks four, five and six for every completion and arbitrary positive row scalings. [Matched order tests](../revisit/MATCHED_SINGLETON_ORDER_TESTS_AT_RANKS_FOUR_TO_SIX.md) A failure at that level also forces one of two named participants to have positive cumulative hazard sum below $\log(4/3)$ on every backward sequence of Nash stages for the specified continuation. [Third-rank theorem](../revisit/EVERY_FOUR_PLAYER_QUITTING_GAME_PASSES_THE_THIRD_ORDER_TEST.md) For the order set allowing the finite owner to vary, several classes pass at every level. Rules testing only the first or last finite rank on each owner's list pass. When all recipients use the same distribution over ordinal ranks, tests may copy any other owner at any rank, even on strongly connected graphs of copies. A single polynomial-size network computes the full hull for fixed donor-and-rank weights. A separator must sometimes test a strictly interior rank, and at each proper subgame it must test entry by an absent player on observations reached by accurate absorbing equilibria of that subgame. For arbitrary rules a twelve-equation system tests whether sixteen explicit orders suffice. The all-level assertion for fully observation-dependent, interior-rank tests remains open.

Every four-player table with **at most one strictly positive foreign singleton comparison in each payoff row** passes the fourth all-four-finite order test. For strict comparisons the positive-donor graphs on the remaining branch are two matched pairs, the two reciprocal-pair configurations, or a three-cycle with a fourth player pointing into it. Replacing ties by small negative comparisons and taking limits gives the general statement. The fifth full chamber allows the player on the three-cycle to have a second positive comparison, back to the fourth player. Two ratios of positive inverse columns guarantee that the exact certificates cover every magnitude in this chamber. A sixth chamber has two owners sharing one positive donor. Their exchange symmetry cuts the two certificate domains in half. A seventh chamber lets one member of a reciprocal pair gain a further positive donor. Two strictly increasing coordinate ratios between the available inverse columns let the 24 orderings of four weights cover this entire chamber. Two further chambers pass when a dependent gains a second positive comparison in the reciprocal-pair configuration, or when two core owners both gain a donor on the three-cycle. The nine closures account for 9 strict, 27 one-tie, 31 two-tie and all 10 three-tie classes. A fourth-rank failure therefore remains possible in at most **12 strict, 19 one-tie and 8 two-tie classes**. Passing rank four leaves higher ranks open. [Reciprocal-pair configurations](../revisit/RECIPROCAL_CORE_AT_RANK_FOUR.md) · [The three-cycle and its dependent](../revisit/THREE_CYCLE_WITH_A_DEPENDENT_AT_RANK_FOUR.md)

All 21 strict and 95 tied integer calibrations pass rank four for every completion. More generally write $P_i,M_i$ for the sums of the positive singleton comparisons and the magnitudes of the negative ones in row $i$. Three rows may have any ratios $20/21\le P_i/M_i\le21/20$ and the fourth needs only $P_h/M_h\ge20/21$. The result includes zero rows by its undivided inequalities. On the same calibrations, setting the higher rewards to zero and the own singletons to one forces any sufficiently high-rank certificate to place a positive fraction of two owners' labels together on one date in every extension of each observed training order. [Row totals and compulsory multiplicities](../revisit/COMPARABLE_SINGLETON_ROW_TOTALS_AT_RANK_FOUR.md)

For a specified signed game there is also a 60-coordinate test, retaining its own singleton rewards and a distinct late deadline. Each passing level gives genuinely private clocks of total terminal regret at most $192M/N$ on payoffs bounded by $M\ge 1$. A fixed training order admits a polynomial-size validation flow. If a native counterexample exists, varying just one positive row shift on the same bounded kernel gives original counterexamples that pass any prescribed number of these signed tests. In the native absorbing test there is an unconditional timing bound in the other direction. One fixed solvable table with entries in $\{-1,0,1\}$ needs order $N$ distinct finite ranks in every positive training cell at level $N$. The general upper bound of $4N$ dates therefore has the optimal order of growth. [Order tests, proofs and examples](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)

There is now an equivalent test using only finite labels on both lists of all four players. Form the same convex hull over the entirely finite orders. For each of the 21 singleton sign classes below, the hull must contain a vector whose 44 changes at nonsingleton coalitions vanish and whose twelve singleton changes have signs opposite the corresponding rewards or are zero. Each class may use a different vector. This must hold at every level and for every observation-dependent collection of test weights. Alternatively one may ask only whether this same hull meets the nonnegative ray in a single specified singleton coordinate. A strict separation gives a finite certificate and an explicit lower bound on the true gap. [Finite-label order theorem](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#finite-labels-and-singleton-sign-cones)

The zero-column translation preserves the exact optimization problem at each finite rank when the owner is prescribed. A weak blocker for that owner lets all four sets of clocks be completed at the same level. In 17 of the 21 sign classes this also preserves the optimum when the finite owner in the original order may vary. The entirely finite tests pass through rank three in all 21 classes. A fixed-point argument cancels all tests to finite ranks against four chosen fallback laws, but one explicitly solvable rank-copy example in every sign class requires order priors outside that construction. [Completion](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#exact-clock-completion-at-a-fixed-rank-level) · [Fixed-point calculation and example](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#cancelling-every-finite-rank-response-with-prescribed-fallback-laws)

For each finite rank $N$, every surviving strict or boundary singleton sign class contains a positive-kernel matrix with a full singleton neighborhood of radius $c/N$ passing that rank. All 44 higher payoffs may vary freely. Some matrices in each strict neighborhood also pass all the singleton counterexample screens. The radius depends on the rank, so these certificates give no fixed neighborhood of equilibria. [Positive-kernel order tests](../revisit/FINITE_ORDER_TESTS_NEAR_A_POSITIVE_SINGLETON_KERNEL.md)

There is a smaller exact target for the remaining all-rank question. Erase a single recipient’s row at a positive inverse column. The three retained singleton rows then have a common strictly positive kernel vector $z$. At each rank impose all three retained players’ conditional incentive inequalities. For every collection of test weights for the erased player, the 14-dimensional set of attainable changes in that player’s exit probabilities must meet one ray. Its eleven nonsingleton coordinates vanish, and its three foreign singleton coordinates are proportional to $-z_j$ with nonnegative proportionality factor. This assertion at all ranks is equivalent to arbitrary Fin4. The ray is met at zero for every test using any of the erased player’s own labels, a first or last label of any player, Never, or a date at or after the first rival’s final label in the constructed orders. A separating test must sometimes use a rival’s interior label strictly before all three rivals’ final labels. For a global separating test the directed graph of such interior requests must cross every nontrivial cut in both directions. Each donor must also be tested by a recipient who gets a negative payoff on that donor’s singleton. Four of the surviving strict sign classes require at least five directed recipient–donor pairs at any failing rank. [One-recipient reduction and endpoint theorem](../revisit/FINITE_ORDER_TESTS_NEAR_A_POSITIVE_SINGLETON_KERNEL.md#which-positive-kernel-centers-are-left)

A positive separation margin also restricts how far the requested ranks are
from the ends of the lists. For each eligible cut, discard the first and last
`k` of `N` labels of every player. With payoff magnitudes bounded by `M`,
total test weight at most one and separation margin `g`, at least
`(g − 28Mk/N)/(2M)` expected weight must remain on interior requests across
the cut under a suitable distribution of orders. That distribution may depend
on the cut and the tester. Simultaneous control across cuts remains open.
[Bound and exact quantifiers](ASTRA_RANK_MARGIN__MACROSCOPIC_REQUESTS_ACROSS_EVERY_CUT.md) ·
[Independent review](../feedback/ASTRA_RANK_MARGIN__MACROSCOPIC_REQUESTS_ACROSS_EVERY_CUT__BY_ASTRA_NEUTRAL_DATES.md)

One family of tests with interior requests can be answered on all 56 payoff
coordinates at once. Each player copies a specified cyclic successor's rank
or chooses Never. For fixed positive weights on both choices, a scalar test
at the two ends of the requested rank bins decides whether independent
exponential clocks with fixed training dates give exact cancellation. The
weights may also depend on the observed order if the endpoint inequalities
hold for the weight arrays compatible with each endpoint. A checked example
needs a mixture of observed orders within this construction. Arbitrary
requests to several rivals lie outside this criterion.
[Fixed-weight inverse criterion](ASTRA_RACE_INVERSION__CYCLIC_INTERIOR_RANK_REQUESTS.md) ·
[Order-dependent criterion](ASTRA_NEUTRAL_DATES__TRAINING_ORDER_CONSISTENCY_FOR_A_CYCLIC_RANK_TEST.md) ·
[Independent mathematical review](../feedback/ASTRA_NEUTRAL_DATES__TRAINING_ORDER_CONSISTENCY_FOR_A_CYCLIC_RANK_TEST__BY_ASTRA_RACE_INVERSION.md)

**W11, at every finite rank and with all 44 higher rewards arbitrary.**
In the order test with player 2's payoff row omitted, fix any nonnegative
mixture of the three rivals' named training ranks and the Never and Late
deadlines. There is a probability distribution on orders satisfying all
three retained players' incentive tests conditional on every observed
training order. For player 2 the change in the eleven nonsingleton
coordinates vanishes, and its three foreign-singleton changes lie on
the required nonpositive ray. The distribution can depend on the fixed
mixture. A separate endpoint test covers some choices that depend on
the observation. The whole-class equivalence still requires every
observation-dependent choice, including the available own-rank requests.
[Static mixtures at every rank and the adaptive endpoint test](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#all-static-mixtures-of-rival-ranks-pass-the-erased-recipient-test-at-every-rank) ·
[Independent review](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_CODEX_CLOCK_VARIATION.md)

At rank four the full test, including observation-dependent requests,
also passes on the entire family obtained by positive row and column
scalings of the printed W11 singleton matrix. The four owners all have
finite validation dates, and the test includes every observed training
date, Late and Never. The result allows all 44 higher receipts and
arbitrary signed own levels. Its sufficient inequalities cover an open
range of singleton shapes around this family. A second hard W11 matrix
misses all three inequalities. A separate certificate covers every
positive row and column rescaling of that matrix and the corresponding
rescalings of nearby shapes. It uses a partition with 49 regions and
checks every observed deadline and both endpoint choices. Other
singleton shapes remain open at rank four. The full W11 criterion
requires every rank.
[W11 rank-four construction and remaining shape conditions](GENERAL_RETURN__W11_CHARGED_DEFAULTS_UNDER_COLUMN_RESCALING.md) ·
[Exact verifier for the second family](../experiments/GENERAL_RETURN__W11_SECOND_ORBIT.py) ·
[Independent review of the first family](../feedback/GENERAL_RETURN__W11_CHARGED_DEFAULTS_UNDER_COLUMN_RESCALING__BY_GLOBAL_FIN4_ATTACK.md)

Two tests identify why the distributions used in that proof cannot by
themselves establish W11. At sufficiently large rank one fixed rule
can use the observed order to choose between the first label of player 0
and Never. This defeats every mixture from the two-solo-phase construction,
even allowing all interlaced validation orders compatible with its
training observations. Other distributions pass that particular test
by the first/last-label theorem. A separate test uses fixed weights on
player 2's own ranks and a median rank of player 0; it also defeats every
mixture of the original construction. The latter test can be chosen
before the rank apart from discretizing its weights and median.
[Two-request rule](CODEX_CLOCK_VARIATION__AN_ADAPTIVE_RIVAL_TEST_OF_THE_W11_TWO_SOLO_PRIORS.md) ·
[Review of the observed-order test](../feedback/CODEX_CLOCK_VARIATION__AN_ADAPTIVE_RIVAL_TEST_OF_THE_W11_TWO_SOLO_PRIORS__BY_FOUR_CLOCK_ORDER.md) ·
[Own ranks and the rival median](FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#why-the-same-profiles-do-not-handle-static-requests-to-own-ranks-as-well) ·
[Review of the fixed weights](../feedback/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES__BY_CODEX_CLOCK_VARIATION.md#static-own-labels-and-a-median-rival-label)

A related construction samples the order of the four stopping times that
remain after the last requested date. Around one explicit cyclic rule it
excludes a whole neighborhood of tests, with the same positive tolerance
at every resolution. The weights may depend on the observed order, and each
row may assign its copying weight arbitrarily among the eligible ranks near
its specified fraction. All 56 expected changes in first-exit probabilities
vanish for the given test. The probability law may depend on the test.
[Tail probabilities and uniform neighborhood](ASTRA_RACE_COMPLETION__A_RANDOM_ORDER_AFTER_ALL_REQUESTED_QUANTILES.md) ·
[Independent review](../feedback/ASTRA_RACE_COMPLETION__A_RANDOM_ORDER_AFTER_ALL_REQUESTED_QUANTILES__BY_ASTRA_NEUTRAL_DATES.md)

Joint exits are essential even for a test choosing just one deadline after
each observation. On the solved all-fifteen-coalitions table, choose the
best deviation against the observed training clocks. At large resolution
`N`, every prior with nonpositive expected gain on this test puts probability
at least `1 − 28M/(δ√N)` on orders containing at least a constant times
`log N` distinct dates where every nonempty coalition has positive probability
of being the first to quit in the validation play. The lower bound on each
coalition's unconditional probability decreases over these successive dates.
A fixed cap on the number of joint dates therefore excludes all qualifying
priors at sufficiently large resolution.
[Single-request test](ASTRA_RANK_MARGIN__A_TESTER_FORCING_ALL_FIFTEEN_VALIDATION_COALITIONS.md) ·
[Review and repeated-date bound](../feedback/ASTRA_RANK_MARGIN__A_TESTER_FORCING_ALL_FIFTEEN_VALIDATION_COALITIONS__BY_ASTRA_NEUTRAL_DATES.md)

The equilibrium construction with all fifteen coalitions also extends to
an open set of original tables where **each** player can be held strictly
below its own singleton reward by suitable stationary independent rivals.
The rival hazards may differ for the four players. The proof checks the
two continuation values used in the construction at every reached reset.
Thus those local incentive comparisons can hold even when all four global
singleton security bounds fail. [Construction](ASTRA_NEUTRAL_DATES__A_RECURRENT_RETURN_BELOW_FOUR_SINGLETON_SECURITY_LEVELS.md) ·
[Independent review](../feedback/ASTRA_NEUTRAL_DATES__A_RECURRENT_RETURN_BELOW_FOUR_SINGLETON_SECURITY_LEVELS__BY_ASTRA_COALITION_MASS.md)

For a fixed centered table there is an equivalent test with one request per
observation. Choose any nonempty set of players whose deviations are scored.
Their maximal regret has infimum zero over absorbing private calendars if and
only if, at every sufficiently large resolution `N`, there is a deterministic
rule choosing one player and one deadline whose gain is within `CM/N` of the
largest scored gain on **every** observed order, together with a distribution
on interlaced orders for which all 56 expected changes in coalition
probabilities vanish. Here `C` is absolute and `M ≥ 1` bounds the rewards.
The rule and the distribution may depend on the table and resolution.
In the forward proof two movable training labels encode the request while
every scenario keeps the same validation calendar. The converse produces
one absorbing calendar with small regret for all scored players. Constructing
the balancing distribution for four players at an arbitrary input table is open.
[Single-request equivalence](ASTRA_RANK_MARGIN__A_SINGLE_NEAR_BEST_REQUEST_WITH_EXACT_COALITION_BALANCE.md) ·
[Independent review](../feedback/ASTRA_RANK_MARGIN__A_SINGLE_NEAR_BEST_REQUEST_WITH_EXACT_COALITION_BALANCE__BY_ASTRA_GLOBAL_OBSTRUCTION.md)

### Choosing the signs and the players in the escape problem

The same native counterexample would have to supply the escape for **each of the fourteen nonempty proper choices** of recipients who gain at every exit. In the original games the absolute gains and losses can be arbitrarily large. Each game has its own marked coalition and a positive regret increase at every later reached restart. With one designated losing recipient, all limiting native regret falls on that player. With one designated winning recipient and generic loss weights, only the winner's clock absorbs surely. At least one losing player actually participates in a first exit. At least two losing players have positive native regret, each equal to its weight times the same strictly positive minimizing coefficient. This excludes a native limit supported entirely on solo quits of the designated winner, and also excludes a single native debtor for this choice of signs. [Signed escape theorem and proof](../exports/PRESCRIBED_SIGNS_AND_NATIVE_LIMITS_OF_FOUR_PLAYER_ESCAPE.md)

At a generic native table the four continuation payoffs either are all strictly positive or all vanish. In the zero case, for generic loss weights, at least four linearly independent original reward vectors must occur with positive first-exit probability. At least three players therefore quit with positive probability. The zero case also requires the native AllNever-only branch. The positive case can occur only if the actual absorbing source has all four augmented payoffs strictly above zero. [Continuation alternatives and four-column proof](CODEX_SOURCE_GATE__GIFTED_CAP_POSITIVE_OR_ZERO.md)

For every choice of sole debtor, one can minimize on a smaller set where all three other clocks stop at a finite date almost surely. At least one choice of the debtor achieves this at the original global coefficient. On that source every player therefore faces rivals who absorb even if the player waits forever. Certainty that a winning player eventually stops on their private clock does not imply that this player stops before the game ends. The proof uses the full normal core, the negative singleton pair and the positive inverse column to choose the globally admissible partition. [Three absorbing winners](CODEX_SOURCE_GATE__GIFTED_CAP_POSITIVE_OR_ZERO.md#which-winning-clocks-can-be-required-to-absorb)

At a strictly positive continuation the first date carrying nonvanishing stopping mass has an actual product row $q$. Put $S=\prod_i(1-q_i)$, let $R(q)$ be the expected reward from exits on this date, and let $H$ be the convex hull of the fifteen nonempty native reward vectors. For the same row there must exist $v\in H$ and $\rho>0$ such that $b=R(q)+Sv+\rho c$. The loss weights $c$ vanish on winners. Each losing hazard is strictly below one. Every immediate Quit offer is at most $b_i$, with equality at each positive hazard. At a zero continuation the test instead requires $-\rho c\in H$, with the four-column restriction above after generic selection. These are finite real-algebraic necessary tests in each sign direction. They use the continuation after this one row, whereas the actual minimizing source must support an entire calendar. [First significant date and its common continuation](../exports/UNIFORM_EQUILIBRIUM_FROM_A_BOUND_ON_POSITIVE_QUIT_OFFERS.md) · [All sign partitions](../exports/PRESCRIBED_SIGNS_AND_NATIVE_LIMITS_OF_FOUR_PLAYER_ESCAPE.md)

With one winning pivot, a strictly positive minimum also fixes three losing players' payoffs when each individually chooses Never. A single collection of independent conditional clocks on at most 29 ordered dates and Never must realize those three values, all four prescribed tail payoffs and the original marginal Never masses. The joint feasibility test is finite and polynomial. At fixed marginals its convex hull has 75 candidate order vectors. A rational positive opening satisfies every linear bound from those vectors, yet every independent tail misses at least one required deletion payoff by more than $1/1600$. This distinguishes private timing from a mixture of calendars sharing a random signal. The 29 dates preserve the seven payoff coordinates; the full deviation caps and survival optimality at the actual continuation still have to hold. [Finite common-tail theorem and cyclic-order obstruction](CODEX_ROOT__INDEPENDENT_TAILS_AT_THE_FIRST_POSITIVE_OPENING.md)

The coefficient describes every sufficiently accurate minimizing sequence on the intermediate price scales, and every native minimizer can be recovered by actual independent strategies. Each such minimizer specifies four continuation payoffs. In the game obtained by subtracting those payoffs from the corresponding exit rewards, every sequence of approximate equilibria must have exit probability tending to zero. The rigidity applies to arbitrary private calendars. It gives a further way to attack the minimum by constructing a nonvanishing exit at its particular continuation. The original marked probabilities can shrink along the sequence of tables. [Continuation and participation proof](../exports/PRESCRIBED_SIGNS_AND_NATIVE_LIMITS_OF_FOUR_PLAYER_ESCAPE.md#all-finite-moves-the-never-bonus-and-compulsory-participation)

On the positive-gap branch at a **strictly positive** continuation, the translated game admits a nonblank limiting equilibrium law exactly when its one-date game has a nonblank Nash row. Positive total survival keeps the last significant date reached, and the positive continuation makes later small quitting masses too costly. Thus a longer block tested at this same payoff supplies no additional exclusion. The shared opening and successor constraint above does supply extra information. [Last-date proof and scope](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#a-strictly-positive-continuation-reduces-the-block-test-to-one-date)

There is an exact global restriction on each continuation actually reached at a signed minimum. If the probability of reaching a cut tends to $s>0$ and its four effective payoffs tend to $v$, the least limiting survival probability of **any** approximately Nash finite timing block with terminal payoff $v$ is exactly $s$. The historical prefix attains this minimum. With one winning player the end can be reduced to one final date after a bounded amount of cumulative quitting hazard. With three surely finite winning clocks and one debtor, the end either has a sure winning quit or reaches a three-player equilibrium suffix in which the debtor always waits. In the latter case that suffix maximizes the debtor's passive payoff among absorbing three-player equilibrium laws with the same three winning payoffs. Replacing it by an improvement would reduce the original price. A finite test determines exactly which of the seven single-coalition laws can fill a suffix with all three clocks surely finite. [Cut identity, outsider maximum and vertex tests](CODEX_ROOT__SURVIVAL_AT_CUTS_OF_A_SIGNED_MINIMUM.md)

Two-zero continuations now have an exact minimum-survival calculation. At such a continuation the last short portion uses only the two zero-payoff owners. Two linear order identities and the first-date inequalities give the entire attainable menu of payoffs and survival probabilities, including zero or tied reward entries. On generic tables, approaching the two-zero face from either side also has a uniform reduction. One unrestricted product row and at most five portions involving two owners take a positive step or reach survival minimum one. The portions may use arbitrarily many dates. On compact sets away from nonnegative continuations with at least three zeros, a bounded number of these steps suffices. This reduces a surviving block's timing choices and still allows approach to a three-zero or four-zero continuation. [Exact face and both-sided theorem](CODEX_ROOT__OPTIMAL_TIMING_BLOCKS_AT_SMALL_CONTINUATIONS.md) · [Earlier geometric-contact proof](../exports/UNIFORM_THREE_OWNER_TAIL_DISPERSION.md)

There is a global reduction for the entire minimum-survival function on bounded continuations above the players' security values. At any nonzero payoff, either a single four-player date suffices for the next step, or one player strictly waits in a short final block. For that block only three players' private clocks remain, and its law and their complete response caps can be determined to arbitrary accuracy from the seven three-player reward columns. This works at three-zero payoffs, with arbitrary signs and without a genericity assumption. The value on the whole domain is determined by such paths and one scalar, the least limiting native joint Never probability at continuation zero. If a signed source reaches a cut requiring a limiting path into zero, every native least-Never payoff can serve as the effective payoff of a global optimum for that same choice of signs and weights. A finite convex-hull test rules out this alternative in some directions. The path values still depend on the game, and reaching survival minimum one ends the block calculation. It does not establish equilibrium on the original table. [Global path formula, scalar boundary and signed-source consequence](CODEX_ROOT__OPTIMAL_TIMING_BLOCKS_AT_SMALL_CONTINUATIONS.md#the-only-boundary-value-needed-by-the-three-player-bellman-reduction)

The remaining origin alternative also has a finite rejection test. At the required price (the optimal price divided by the native least-Never probability), impose the zero effective cap on the same four marginal Never probabilities, four payoffs, four literal Never offers and four unrestricted best-response caps. The existing finite-clock compression gives a computable error at each resolution. A strict separation, including separation on a certified price interval, excludes this alternative and gives a uniform bound on the number of reduction steps for cuts whose reach is bounded below. [Zero-source price test](CODEX_ROOT__OPTIMAL_TIMING_BLOCKS_AT_SMALL_CONTINUATIONS.md#a-finite-exclusion-test-at-the-origin-price)

A finite-degree moment test now describes all first-exit laws and their attainable upper bounds on unrestricted deviation payoffs, at every signed table and at positive as well as zero regret. In particular one can impose a lower bound on exit probability and minimize total regret. Applied to a continuation above, every fixed positive lower bound on exit probability gives a strictly positive minimum, and a sufficiently high finite degree certifies a positive lower bound. Which degree suffices depends on the table and the exit bound. No computation has found such a certificate against every profile of an original candidate counterexample. [Law and cap proof](CODEX_ROOT__TRUE_CAPS_AND_FIRST_EXIT_LAWS.md)

At both published pair-data examples for the quadratic cost, its true unconstrained coefficient is zero for all positive price weights, while the cost with a nonnegative singleton payoff at the beginning stays strictly positive. Every higher-reward completion admits exact native equilibria at each sufficiently small prescribed absorption probability. At the asymmetric example a single 25-date sequence of supports yields a two-dimensional surface of exact native equilibrium payoffs. On an open subfamily the only one-date Nash row at continuation zero is blank and every finite equilibrium block with positive survival is blank. The infinite calendars still exist and all four players have positive probability of Never. These are constraints on the native zero-absorption boundary; they leave the absorbing-regret question for generic higher completions open. [Exact equilibria and proof](CODEX_ROOT__EXACT_CLOCKS_AT_ALLNEVER.md) · [Exact arithmetic](../experiments/CODEX_ROOT__TWO_EXPANDING_NATIVE_CLOCKS.py)

### What the remaining argument must allow

There is a nonempty open set of the full 60-dimensional reward space on which every game admits a uniform-equilibrium payoff and every sufficiently low-regret profile must give **all fifteen coalitions** positive first-exit mass on **one common date**. The date is specific to the profile. Each unconditional probability has a positive lower bound fixed by the table. There is no sure opening, no exact terminal equilibrium of any period or with an aperiodic calendar, and every finite period bound has a positive regret floor. The full proof constructs the profile by alternating joint decisions with a pair of players returning two continuation coordinates to zero. It also proves that this pair’s two quiet opponents prefer waiting throughout. This excludes the entire union of constructions that omit even one coalition from first exits. Existence for arbitrary games whose laws use all fifteen coalitions remains open. [Open family, unrestricted deviations and common-date theorem](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md)

Another nonempty open set in all 60 reward coordinates has **exactly eight** possible first-quitter coalitions in every limiting law of vanishing-regret profiles. Each nonempty subset of 013 occurs with positive mass on one common date, and 2 must also quit alone. All seven joint coalitions containing 2 have combined probability at most a constant times regret. Each game has a uniform-equilibrium payoff and excludes every exact behavioral equilibrium. On the calibrated large-premium tables, the total mass of 013 is of order $1/L$, the most any one date can carry is of order $L^{-3/2}$, and the minimum number of dates needed for half that mass is of order $\sqrt L$. A wider existence region tests 39 coordinates and leaves the other 21 independently unrestricted. It also covers a whole signed line of singleton rewards. The exact-support conclusion uses the protected open subset. [Eight compulsory coalitions, raw tests and sharp date bounds](../exports/EIGHT_COMPULSORY_FIRST_QUITTER_COALITIONS.md)

A separate solved family allows nine reward entries to move without a common magnitude bound. Fix the singleton matrix and the additive native baseline in the proof. Five participant rewards range independently over the entire real line: player 0 on 013, 023 and 0123, and player 1 on 123 and 0123. At the same time player 0's two passive rewards on 23 and 123 can increase independently, and player 1's two passive rewards on 23 and 023 can decrease independently. All four original own singleton levels are free. This covers **every reward of players 0 and 1 on the four coalitions containing both 2 and 3**, with the indicated one-sided restrictions when the recipient stays, and one further reward on 013. The other native entries remain fixed. The earlier construction gave nonnegative returns on the two-premium plane and on a nonnegative four-parameter region. At the new packet’s explicit table there is no stationary equilibrium or sure opening, and at a reachable positive input every nonblank stage equilibrium gives player 1 a native output below $-34$. The new construction repairs even two negative coordinates and reenters the positive region. This closes the entire specified family and leaves the general two-zero continuation problem open. [Nine raw rewards and signed continuations](../exports/SIGNED_CONTINUATIONS_ON_THE_TWO_PLAYER_COALITION_BLOCK.md) · [Earlier positive return and scalar construction](../exports/TWO_SIGNED_TRIPLE_REWARDS_AND_INDEPENDENT_GRAND_REWARDS.md)

The same signed nine-entry family also allows eight independent nonnegative paired adjustments for the two other recipients. For player 2 and each of the four rival sets containing player 3, increase its passive reward and decrease its reward for joining by the same amount. Independently do the analogous four adjustments for player 3 when 2 is among its rivals. All eight sizes are unbounded. The changed rows require a new bound at the full-support stage of the return. This retains the signed two-zero construction on a larger set of tables. [Extension and proof](CODEX_ROOT__COUPLED_PAIR_RETURN_AND_ITS_LIMIT.md#independent-paired-changes-for-both-pinned-recipients)

On the original two-premium slice with own levels one and $K\ge L\ge L_0$, every sufficiently accurate private calendar pays one of 013, 123 or 0123 with probability bounded below for that table. There is no stationary equilibrium or sure opening. If both $L$ and $K/L$ are sufficiently large, no exact behavioral equilibrium exists and every fixed period bound has a positive regret floor. The original one-seed return still selects a target of the form $s+7x e_2$ on the ordered positive region. The larger existence construction can use several successive seeds. These statements concern different prescriptions and give distinct information even at the same raw table. [Compulsory triple exits and the one-seed target](../exports/UNIFORM_EQUILIBRIUM_REQUIRING_TRIPLE_FIRST_EXITS.md)

The four individual singleton exits remain compulsory in this large-premium family. The one-owner blocking margin is 4 since all pair rewards are unchanged. The deletion test excludes every pair of participants. On the four possible three-person sets 012, 013, 023 and 123 use rows 1, 0, 2 and 3, respectively. The required passive comparisons have signs $+,-,-,-$, and the extra reward to 0 on 013 only strengthens its negative-passive comparison with joining. All four singleton payoff vectors lie in the same affine hyperplane as before, and the unchanged pair rewards on 02 and 03 remain strictly on its opposite sides. Hence all limiting equilibrium payoffs have positive distance from the boundary of the reward hull at each such table. The support of a limiting first-exit law is closed under taking nonempty subsets on the no-sure branch. Consequently at least eight of the fifteen coalition types occur on this family, counting four singletons, one triple and its three pairs. Eight is a lower bound. [Deletion and hull tests](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md) · [Support census](#which-exit-laws-remain-possible)

The global gap test supplies a different way to measure the remaining domain. For every signed table with rewards of magnitude at most one, an unrestricted exploitability floor $g>0$ forces failure of a moment test by degree $O(g^{-2}\log(2/g))$. Passing that specified degree at a table excludes the entire gap scale there. No calculation has shown that all residual tables pass. A candidate for a disproof still needs a physical certificate valid against arbitrary private stopping rules. [Degree, rounding and quantifiers](../exports/FINITE_MOMENT_DEGREE_AT_EVERY_EXPLOITABILITY_SCALE.md)

For the positive-own, no-sure residual with positive sole-owner margin, the grand-coalition test locates the boundary between proper and full first-exit supports. If a vanishing-regret sequence loses any one nonempty coalition in its limiting law, downward closure forces its grand mass to vanish. The forbidden-coalition theorem then supplies a sequence in which at most three players act at each date. In the other direction, a positive lower bound on grand mass at small regret gives a positively reached date where all four hazards are bounded below. No sure opening bounds those same hazards away from one. Consequently all fifteen exact outcomes have positive lower bounds on that date. Testing each permanently absent player separately misses calendars that change the absent player across dates. A uniform-equilibrium example is now known on each side of this distinction. [Exit-law characterization](../exports/FORBIDDEN_COALITIONS_AND_FIXED_TARGET_MOMENTS.md) · [Common-date argument](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md)

The common-date bound also renews on arbitrary time-dependent calendars. Suppose regret at most $e_0$ guarantees a date with each of the fifteen unconditional first-exit probabilities at least $c>0$. From any restart with this guarantee, the chosen date is reached with probability at least $c$ and each of the four Continue probabilities on it is at least $c$ because a coalition omitting that player has probability at least $c$. Survival through the date is at least $\beta=c^5$. At a restart of reach $S$ the regret is at most $e/S$ by following the calendar and then switching. For $0<e\le e_0$, iteration therefore gives at least $1+\lfloor\log(e_0/e)/\log(1/\beta)\rfloor$ distinct dates on which all four players have both actions available with probability at least $c$. For each selected date, its bound in the original calendar is multiplied by the probability of reaching the corresponding restart. This bound counts physical dates, leaving open how many distinct phases in a period they occupy. [Physical first-exit bounds](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md)

A November 2026 result for multiplayer stopping games uses conditional atomlessness of the publicly observed filtration to coordinate stopping. Simon, Solan and Tomkowicz identify ordinary quitting games in Section 3.5 as the case with a trivial filtration and homogeneous rewards. The only observation on a live path here is that everyone has continued. Their theorem without the filtration assumption covers three players. The four-player private-clock obligation in this map remains open. [Simon, Solan and Tomkowicz, Theorems 2.11–2.12 and Section 3.5](https://arxiv.org/html/2611.07184v1)

## The starting index is settled on the generic frontier

Every possible counterexample has a recipient Y with exactly one positive singleton comparison, paid when X quits alone. The remaining two comparisons are nonpositive, with zero allowed. At least one of the other players assigns X a strictly negative comparison. On the generic frontier one can **always choose** such X and Y so that eliminating Y's singleton indifference equation gives a three-dimensional complementarity map of degree exactly minus one. The five-variable map obtained by giving two dates to each remaining player has the same degree. This uses only the twelve off-diagonal singleton comparisons. A particular choice can give zero, so the selection matters. Since an actual counterexample would have a positive exploitability gap stable under small reward changes, the generic reduction suffices for existence. [Global selection theorem](../exports/UNIVERSAL_REDUCED_SINGLETON_DEGREE.md) · [Strict inverse column](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md) · [Negative Hamiltonian chord](../exports/NEGATIVE_CHORD_HAMILTONIAN_UNIFORM_EQUILIBRIUM.md)

There are now two distinct uses of degree at the starting point. The reduced-index theorem selects a core from twelve singleton comparisons. A separate three-date existence proof retains the six scheduled decisions, including both core players’ best-response equations. It can therefore leave Y quiet on its scheduled date, price the associated deviation, and use the full matrix degree directly. This removes the old four-weight test from **equilibrium construction** as well as from index selection. The positive-hazard assumptions that remain concern actual rewards for quitting with other players. The new proof restricts them to explicit feasible sets of twin hazards on the two joint dates. [Six-decision existence theorem and raw tests](../exports/THREE_DATE_EQUILIBRIUM_WITHOUT_SINGLETON_WEIGHTS.md)

Selecting a negative starting index does not settle the nonlinear boundary. The earlier weight test can fail before any higher rewards are even considered. Consider
```
Γ = [0,5,9,−4; −10,0,10,8; 8,−3,0,2; −5,8,−8,0].
```
Its pair and triple determinants in lexicographic order are (50,−72,−20,30,−64,16) and (670,120,166,352); the full determinant is 9828. These determinants and the negative in each column imply R₀. At target t=(101,203,307,411), solve Γ_SS x=t_S for each pair or triple S. The minimum over the coordinates of x and the outside slacks Γ_out,S x−t_out is respectively (−530,−49871/72,−10151/10,−20881/15,−3283/8,−9419/8) and (−825193/670,−641/4,−412033/83,−119969/88). Full support gives the unique solution (479876,824066,19230,825193)/9828, with index +1. Column 2 of Γ⁻¹ is (608,440,60,685)/4914. The singleton path arcs form the chain 3→2→1→0.

Only Y=3 has a unique positive supplier, X=1. For U=0,V=2, normalizing Γ_YX gives d=(5/8,1), e=(5,−3), h=(9,8). The weight normalization 5w_U−3w_V=−1 requires w_V≥1/3, while the opposite-slot constraint requires 8w_V≤ℓ_U<5/8. This obstruction is independent of the higher rewards. The six-decision theorem gives an explicit completion of this matrix (after relabeling and normalizing the Y row) with an exact three-date equilibrium even though all of the old weights are impossible. Its exact checks exclude every stationary equilibrium and every sure opening. The four old inequalities were a genuine restriction on the earlier producer. [Three-date weight test](../exports/UNRESTRICTED_CORE_SINGLETON_ROW_THREE_DATE_EQUILIBRIUM.md) · [Singleton path arcs](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md)

### Two joining rewards with no sign or magnitude restriction

A different table isolates the finite-hazard difficulty. Hold the benchmark's singleton matrix fixed and vary $t=J_{YU}$ and $q=J_{YV}$ independently. The entire real $(q,t)$ plane now admits a uniform-equilibrium payoff. For $-1/2\le q\le5$ an exact two-date calendar suffices for **every** $t$. At an intermediate chart parameter Y can join at both dates. As the first-date U hazard tends to zero, the product governing Y’s indifference stays finite even as $t$ tends to infinity. On the two outer ranges explicit sure openings cover every $t$. Eight other payoff entries are unused by these strategies and all relevant unilateral comparisons. Small simultaneous perturbations of the tested entries are allowed on the stated side of the tied U comparison. [Whole-plane theorem and reproducing verifier](../exports/TWO_ARBITRARY_JOINING_REWARDS_ON_SEPARATE_DATES.md)

The point $q=0,t=100$ illustrates the gain. Every sure-opening and stationary support fails at the specified table. The old three-date weighting and the two-recipient and payoff-domain tests also fail. Its exact two-date equilibrium uses support contained in $\{X,Y,U\}$ on the first date and $\{Y,V\}$ on the second. This closes the particular unbounded parameter family that the previous schedule missed. The two payoffs vary independently here while the other tested reward relationships remain part of the theorem. [Exact calibration](../exports/TWO_ARBITRARY_JOINING_REWARDS_ON_SEPARATE_DATES.md#a-calibration-without-a-stationary-equilibrium-or-sure-opening)

The identity of the necessary first quitters has its own sharp transition within this solved plane. Fix $q=0$ and own levels one. For $t\le\tau$, where $\tau=(-353281-12\sqrt{378267726})/22801\approx-25.7300$, an exact equilibrium keeps U out of the first exit. For each $t>\tau$, every sufficiently accurate profile gives U a positive lower bound on first-exit participation. At $t=100$ all four singleton first-exit probabilities are bounded below, and an exact two-date equilibrium suffices. The threshold varies real-analytically when the other 59 independent reward coordinates change locally, with the same two alternatives along the entire real $t$ axis. The two-date existence assertion already covered this plane. [Sharp threshold and deviation proof](CODEX_ROOT__SHARP_FIRST_QUITTER_PARTICIPATION_THRESHOLD.md)

### Why the generic degree cannot force an exact calendar

There is a single table that tests three proposed shortcuts together. In the nonmatching pair family take $g=6/5$, row factors $v=(3,1,1,2)$ and original own levels $s_i=1$. Its native passive rewards add the singleton entries on the exiting coalition; when the recipient joins, multiply that sum by $-v_i$. The singleton matrix is

```
Γ = [0,−2,−5,4; −6,0,−4,6; 1,3,0,−5; 1,−6/5,4,0].
```

This matrix passes the generic degree test. Its determinant is $74/5$, its triple principal determinants in lexicographic order are $(98,84/5,41,48)$, and column 2 of its inverse is $(162,275,42,190)/37$. All pair determinants are nonzero, each column has a negative outsider, and the full matrix is invertible, so it is $R_0$. At offset $(101,203,307,411)$ solving the active principal systems and imposing the outside inequalities retains only full support, of positive index. The eligible ordered cores $(X,Y)=(3,0),(3,1)$ have reduced twin determinants $-41/2,-68/3$. There is no directed Hamiltonian cycle. Only the triangle $1,2,3$ remains for the continuous singleton test. Its active zero equations force $d_1=5d_3$, $d_2=3d_3/2$ and contraction $1/3$. The starting numerator for quiet player 0 is $(-10-15/2+4)d_3<0$. Thus the constant and cycling singleton alternatives both fail. [Universal degree selection](../exports/UNIVERSAL_REDUCED_SINGLETON_DEGREE.md) · [Finite singleton path test](../exports/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md)

At these rewards there is no exact terminal Nash profile of any kind. For each finite period bound $N$ there is a positive regret floor for calendars of period at most $N$. Nevertheless the table **has a uniform-equilibrium payoff**. Longer calendars approximate it through the return involving players 0 and 1. The additive center and a nonempty nearby open family with strict participant security have these properties under the hypotheses of the family theorem. In particular this example does not imply a common positive floor over all $N$. It precludes an argument from the generic degree and failure of singleton paths to the existence of an exact three-date equilibrium. Any proof using the degree for arbitrary tables needs an additional exit, such as a limiting construction. [Nonmatching pair return and fixed-period obstruction](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)

### What genuinely needs all four players

A single open family now separates four suggested endpoints simultaneously. Every sufficiently low-regret calendar gives each of the four players a positive lower bound on the probability of quitting alone at the first exit. A simultaneous first exit also has probability bounded below. Every uniform-equilibrium payoff is a positive distance inside the four-dimensional hull of exit rewards. No exact behavioral terminal equilibrium exists. Nevertheless an explicit uniform-equilibrium payoff is attained in the limit. Its law gives mass to exactly five coalitions, the four singletons and the pair $\{1,3\}$. Thus a strategy can need all four identities across time while using at most two on any date. The additive center already had an existence producer. On the strict open family perturbations break proportionality in every row, and a proof of existence is supplied directly for these raw rewards. [Full theorem and rational certificates](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md)

There is a corresponding general reduction on the positively protected branch. Assume positive own levels, no sure opening, a compulsory simultaneous first exit at low regret, and for each player a positive weight $u_i$ such that $Q_i(D)+u_iP_i(D)>0$ for every nonempty rival coalition $D$. If a sequence of near-equilibria has at most $K$ dates per period on which two or more players can quit, its entire limiting first-exit law is realized by an exact periodic equilibrium of at most $K$ dates. The intervening solo stretches may be arbitrarily long. On the open example, attaining terminal regret at most $\varepsilon$ requires order $\log(1/\varepsilon)$ such joint dates per period, even with a free choice of target. The explicit construction attains that order. At its specified target the minimum uniform finite-horizon threshold is of order $\log(1/\varepsilon)/\varepsilon$, allowing arbitrary behavioral profiles, including nonperiodic ones. [Bounded joint dates and sharp timing](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#what-boundedly-many-simultaneous-dates-imply)

The older open no-exact example already required unbounded total period. Its singleton graph has a different sign pattern. Here the lower bound counts the dates on which simultaneous moves are possible and survives unrestricted subdivision into solo dates. For global recurrence, the unrestricted finite-payoff graphs below still give an exhaustive criterion. The new reduction decides their bounded-joint-date endpoint under its hypotheses. A universal proof still has to supply recurrence when the necessary number of joint dates grows. The two exhaustive source capstones retain their separate obligations. [Older no-exact class](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md) · [Source obligations](#existing-exhaustive-source-map-two-open-consumers)

The strict open example also forces a delay on **aperiodic calendars with the target left free**. For some $c,d>0$, every sufficiently low-regret profile has a date with unconditional probability at least $c$ of simultaneous first exit. Before it there is an interval containing at least $c\log(1/e)$ dates with two positive hazards, during which no two hazards reach $d$ on the same date. Consequently the order $\log(1/\varepsilon)/\varepsilon$ for the minimum uniform horizon on this open family holds even if the payoff target can vary.

To see this, mark dates with two hazards at least $d=k/12$, where $k$ is the collision floor. On a low-regret restart the first mark is reached with conditional probability at least $k/2$, since earlier tie probabilities sum to at most $6d$. Stop the original calendar when total hazard exceeds the oscillation of the bounded scalar cap $\lambda b$ by two, using the drift row $\lambda$ of the full theorem. This prefix exists and has survival bounded below independently of $e$ by the proper-hazard and Never bounds. Every next mark from it thus has absolute reach bounded below, and the sum of unweighted row losses to that mark is $O(e)$. Call a prefix date covered when at most $K$ joint dates intervene until its next mark, counting a mark at the current date as zero. Propagating its successor cap backwards over joints and arbitrary solo stretches as in the bounded-joint-date proof gives every covered cap a lower bound $B_K=c_0r^K$ for fixed $r>0$, $r<1$, provided $e/B_K^2$ is small. The same trimming argument then gives $\lambda P(q)\le-a+O(\ell/B_K)$ on covered dates of hazard sum $a$ and local loss $\ell$. On the remaining dates use $|\lambda P(q)|\le M a$. Summing the waiting recursions across the prefix would exceed the oscillation of $\lambda b$ unless the uncovered dates have total hazard bounded below. Taking $K=\lfloor c_1\log(1/e)\rfloor$ for small $c_1>0$ ensures $e/B_K^2\to0$. The first mark at or after any uncovered date gives the claimed interval and unconditional tied-exit mass. Its incoming survival and the finite-horizon payoff identity in the full proof give the target-free horizon bound. This argument uses strict protection on the open family. [Row drift, cap propagation and horizon identity](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#what-boundedly-many-simultaneous-dates-imply)

## Which exit laws remain possible

A comparison across reward tables now identifies entries one can vary while preserving a **specified** limiting law and its payoff. Fix a downward-closed collection of allowed coalitions containing the singletons. Keep each allowed coalition's payoffs and the outsider's immediate joining rewards at every allowed date with two or more active players. From a source meeting the stated security and signed-tail hypotheses, any limiting equilibrium law supported on this collection transfers to every such completion. Disjoint groups of sizes $3+1$, $2+2$, $2+1+1$ and $1+1+1+1$ leave 21, 24, 34 and 44 raw entries free, respectively. On a calibrated $2+1+1$ example, raising one free joining premium to $K$ requires order $K$ separate solo dates to carry half the specified solo mass. The theorem compares target and law under complete unilateral replacement. A general producer of the required source law is open. [Proof, completion criterion and sharp example](CODEX_ROOT__WHICH_REWARDS_DETERMINE_A_FIRST_EXIT_LAW.md)

A law attainable separately on every completion of any fixed reward entries is attainable by one common strategy sequence, with regret tending to zero uniformly over bounded sets of completions. Giving one free entry an arbitrarily negative value forces its coalition to have zero limiting mass, since its recipient can avoid that coalition. Giving all free entries a common large positive value then bounds every replacement payoff from above when those entries are lowered. Two solved games with the same twelve singleton comparisons and four own levels can have equilibrium-law sets separated by positive total variation distance. Thus letting strategies depend on all rewards still cannot guarantee one law chosen from the singleton data. [Proof and explicit completions](CODEX_ROOT__WHICH_REWARDS_DETERMINE_A_FIRST_EXIT_LAW.md#common-first-exit-laws-across-arbitrary-reward-completions)

For the explicit singleton matrix in the common-law theorem this separation already occurs on one affine line **every member of which has UE**. Start with additive passive rewards and their negatives for joining. Add the same signed bonus to every nonsingleton participant's reward. Sure openings and the earlier raw two-pair criterion cover part of the line. On the intervening positive bonus interval an exact two-date equilibrium alternates 02 and 13, with all four hazards positive. Eight rational interval calculations certify the whole interval. The zero-bonus table forces a positive total probability of joint exits, whereas that probability tends to zero uniformly over attainable laws as the bonus tends to minus infinity. [Signed line and exact checker](CODEX_ROOT__WHICH_REWARDS_DETERMINE_A_FIRST_EXIT_LAW.md#a-whole-affine-line-with-incompatible-equilibrium-laws)

On the positive-own, no-sure-opening branch with a positive sole-owner margin, one can now test a specified target payoff or the entire distribution of first quitters. At every degree, the raw table defines a convex hull and the proposed target specifies the point that must belong to it. The sixteen law coordinates include perpetual continuation. For an arbitrary list of forbidden coalitions, the same tests may use only calendars whose active players never contain one of those coalitions. Every limiting law attainable with vanishing regret and vanishing forbidden exit probability remains attainable under that stronger date-by-date restriction. In particular the support of any limiting exit law on the nonempty coalitions is downward closed. The solo case previously had a target-preserving approximation. Intermediate support families and the per-target moment equations are the additions. Existence of some target passing all degrees for every residual table is still open. [Fixed-target and forbidden-coalition theorem](../exports/FORBIDDEN_COALITIONS_AND_FIXED_TARGET_MOMENTS.md)

The top support in this classification is now realized with every one of its fifteen members compulsory on an open set without an exact equilibrium. Since the support bound holds at a single positively reached date, no scheduling of smaller joint decisions can replace that date. Compactness puts every limiting first-exit law in the interior of the fifteen-outcome probability simplex at each such table. The earlier four-identity example and the newer open family both admit uniform-equilibrium payoffs. They have different minimal requirements on first-exit supports. [Full-support construction](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md)

The unconstrained first-degree test cannot refute the conjecture on the necessary nonzero-degree singleton branch. An elementary stationary averaging calculation already balances it on the singleton simplex. On a separate table with no stationary equilibrium, degree one allows a purely diffuse law, degree two forces a simultaneous move, and the existing two-pair theorem supplies an actual two-date equilibrium. This identifies the first truncation that detects the needed collision there. [Degree calibration and source comparison](CODEX_ROOT__INTRINSIC_MOMENT_DEGREE_CALIBRATION.md)

No schedule bound of three simultaneously active players can cover arbitrary four-player games. On a rational table, every vanishing-regret sequence converges at each date to the calendar with four hazards of one half. Every nonempty first-exit coalition then has probability 1/16 on date one and 1/15 over the whole play. On an open neighborhood the unique behavioral calendar and its payoff vary with the table, and two polynomial degrees suffice to identify the only feasible target and law. Earlier four-mover necessity was limited to period two. The new example itself has a stationary equilibrium and does not eliminate a class of games that lack one. [Behavioral rigidity and the quadratic test](../exports/UNIQUE_FULLY_MIXED_BEHAVIORAL_QUITTING_EQUILIBRIUM.md)

### The remaining possible supports of a limiting exit law

Assume a positive own singleton level, no sure opening at the punishment vector, and the positive sole-owner margin $\Delta$ of the [restricted-law theorem](../exports/FORBIDDEN_COALITIONS_AND_FIXED_TARGET_MOMENTS.md). Assume the twelve off-diagonal singleton comparisons are nonzero. For each fixed pair $i,j$ there is now a complete test. A sequence with vanishing regret can put asymptotically all first exits on $i,j$ exactly when $q_j=\Gamma_{ij}/J_{ij}$ and $q_i=\Gamma_{ji}/J_{ji}$ define proper positive probabilities and both outsiders prefer to wait at the resulting stationary payoff. An undefined ratio fails the test. Every such sequence then converges in its **first-exit law and payoff** to those of that row. This applies even when outsiders sometimes act along the sequence. Degree two already decides the restricted moment problem. A table with one flat comparison admits an exact alternating equilibrium where the stationary test fails on that pair. [Fixed-pair classification and sharp example](../exports/TWO_POSSIBLE_FIRST_QUITTERS_FORCE_STATIONARITY.md)

Once stationary equilibria have been excluded, every sufficiently accurate calendar must give at least three distinct players individually a positive lower bound on the probability of quitting **alone** at the first exit. The lower bound can depend on the reward table. Different players may get this probability on different dates. This distinction matters in the existing rational five-date example with two of those players scheduled together on one date and the third player scheduled alone. A full support census on the same table excludes stationary equilibria and sure openings. [Three identities with only single and pair dates](../exports/CORE_FREE_JOINT_RETURN_UNIFORM_EQUILIBRIUM.md#6-an-exact-five-date-instance-and-full-dimensional-stability)

Here is the exhaustive count for any one limiting law in this residual. Discard the empty mask, since perpetual continuation has zero limiting mass. Let $k$ count all identities with positive singleton mass, and let $d$ be the largest coalition with positive mass. The table counts possible downward-closed support families combinatorially. The entries in parentheses identify families up to player relabeling. For $k=3$ the three names are fixed before counting.

| Identities $k$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ |
| --- | ---: | ---: | ---: | ---: |
| 3 | 1 (1) | 7 (3) | 1 (1) | 0 |
| 4 | 1 (1) | 63 (10) | 49 (8) | 1 (1) |

To reproduce the count, include all $k$ singleton masks, choose any graph on them for the allowed pairs, then choose any subset of the graph's triangles for the allowed triples. A four-player mask can be included only after all four triangles have been included. Identify graphs with their selected triangles under the $k!$ permutations to get the parenthesized counts. Several families can be attained on the same table. The counts identify all possible forms to test and make no assertion of attainability for a particular reward table. The full four-identity family still allows arbitrary play. A law with no collisions is a separate case even when all four identities occur.

There is a further restriction on **boundary payoffs**. Impose generic affine position of the fifteen reward vectors, so every five are affinely independent. Every proper face of the four-dimensional exit-payoff hull then contains at most four of them. A supporting hyperplane through an attainable target contains every reward with positive limiting exit probability, because the target is the mean of that law. If such a target has a positive collision, downward closure and the three-singleton lower bound force its entire law support to be $\{\{i\},\{j\},\{k\},\{i,j\}\}$ for three distinct players. All four masses are positive, so the target is in the relative interior of the corresponding tetrahedral facet. This gives a finite boundary test using only the convex hull. If no such facet exists and all collision-free laws are excluded, every attainable target is interior. Existence of an appropriate target on arbitrary tables remains open. This restriction is sharp even when a positive probability of a collision is necessary. On a rational protected table with no stationary equilibrium and no sure opening, one exact equilibrium alternates a pair and a solo player. Its first-exit masses on $\{0\},\{1\},\{0,1\},\{3\}$ are $14/79,14/79,2/79,49/79$. Its payoff belongs to the relative interior of the indicated facet. All 3,003 five-point determinants are nonzero. The collision requirement and the facet equilibrium persist on an open set. Thus this single surviving facet type cannot be removed by appealing to genericity, a compulsory collision or failure of stationarity. [Rational facet and support checks](CODEX_ROOT__THREE_IDENTITY_BOUNDARY_FACET.md)

For the two-identity problem, there is also a complete existence test on an exceptional face of the singleton matrix. If *both* reciprocal singleton comparisons vanish and at least one of the corresponding joining premiums is nonzero, either the segment joining the two singleton rewards meets the coordinatewise own-payoff bounds, or an exact alternating calendar of two solo dates works. Failure of both finite tests excludes that pair. The first branch uses dilute stationary hazards. An explicit example needs the second branch. In the case of just one flat direction the stationary conclusion can also fail, as the fixed-pair export shows. [Tied-singleton proof and sharp example](CODEX_ROOT__TWO_TIED_SINGLETON_COMPARISONS.md)

A fixed-payoff search has a different boundary from a search for existence of *some* payoff. There is a rational table whose entire set of uniform-equilibrium payoffs is a Cantor set. It has stationary equilibria as well as equilibria indexed by infinite words on three action rows. On this single table, an explicit sequence of unattainable rational targets requires polynomial degrees at least $2n+2$ to reject the $n$th target in the fixed-target hierarchy. The Cantor-set property persists on a full-dimensional open family. This rules out a finite-degree test for **all targets on a fixed table**. It leaves open a finite cutoff for the existence question, and the example itself already answers existence positively. [Construction, unrestricted behavior proof and degree lower bound](CODEX_ROOT__CANTOR_SET_OF_UNIFORM_PAYOFFS.md)

## A finite payoff graph on the residual games

After the existing all-Continue, sure-opening and sole-owner dispositions,
the remaining games have the following exact test. At each accuracy
partition the four-dimensional continuation-payoff cube into small boxes.
An edge represents an actual finite block whose prescribed payoff starts
in the first box given the second box as continuation, up to the specified
error. The same block bounds every unilateral gain from every phase and has
a fixed positive chance of absorption by opponents after deleting any player.
The game has a uniform-equilibrium payoff exactly when the graph has a
directed cycle at every reciprocal-integer mesh. A counterexample must have
acyclic graphs at all sufficiently fine meshes.

For fixed raw rewards and mesh h, there are O(h⁻⁴) vertices. Each edge is an
independent semialgebraic problem on O(h⁻¹) dates. Equivalently, an existing
equilibrium can be approximated by periodic calendars of length O(ε⁻⁵)
that are ε-Nash after every phase. The constants and the surviving-table
hypotheses are given in the proof. Simon's earlier theorem already searches
cyclic orbits, and quantile compression already supplies finite initial-regret
tests. The additional structure gives a concrete way to attack general
existence: force cycles in these payoff graphs or certify a fine acyclic
graph for a particular residual table. The universal cycle-existence
statement is open. [Renewable blocks, period bound and payoff graph](../revisit/RENEWABLE_PERIODIC_BLOCKS_AND_FINITE_PAYOFF_GRAPH.md)

## A convex test on the original payoff polytope

On the normal, positive-singleton, no-sure-opening branch, equilibrium
existence is equivalent to the following raw-table condition. At every
polynomial degree D, the convex hull of a specified list of normalized
one-step moment changes must contain zero. At positive quit rates take
exact independent one-stage Nash moves. At rate zero take directional
derivatives along singleton exits for players pinned at their own quitting
value. A single probability measure balances all the moments if and only if
every finite-degree test passes. In degree D at most binomial(D+4,4)
points are needed. All continuations can be confined to the convex hull of
the fifteen exit payoffs above all four punishment values. All action rows
there stay uniformly away from a sure quitter.

The checked rational-polynomial nonexistence theorem is the source of the
duality. Previous work already excludes low-degree potentials in the
enclosing box and balances cubic moments on a specific table. The new
test eliminates the relative tolerance and uses the intrinsic payoff
polytope with explicit zero-rate rows. One infeasible intrinsic degree on
one residual table would refute Fin4. Universal feasibility on that polytope
remains open. [Compact moment criterion](../revisit/COMPACT_PAYOFF_FLUX_MOMENTS.md)

### A finite moment degree at each prescribed accuracy on all tables

Normalize the absolute value of each exit reward to at most one by a common positive scaling. Let $e_*$ be the infimum of terminal exploitability over all original behavioral profiles. For every $0<g\le1$, **every table with $e_*\ge g$ fails the enclosing-box moment test by an explicit degree $D(g)=O(g^{-2}\log(2/g))$**. Thus passing this single degree guarantees a profile with regret below $g$, with the payoff free. This works for signed own singleton rewards. Under a positive gap each player's punishment is at most its own singleton level. A finite solo prefix followed by its punishment then shows that the raw sole-owner margin $\Delta$ must be at least $g$. With a larger known lower bound $\Delta\ge\delta$, the degree improves to $O((g\delta)^{-1}\log(2/(g\delta)))$. [Proof, explicit constants and raw-game adapter](../exports/FINITE_MOMENT_DEGREE_AT_EVERY_EXPLOITABILITY_SCALE.md)

The separating polynomial can have dyadic coefficients, total encoding length $O(g^{-10}\log^5(2/g))$ bits, and a specified positive relative tolerance of order $g^2$. Given these data, a violation of the robust inequality is a real feasibility test in twelve variables. Earlier formalized results already gave a terminating search at a specified scale and a semidecision for a positive gap. The new result bounds the degree, tolerance and encoding length of the polynomial witness itself. It yields no verified pass at a new numerical scale. For example, at $g=1/10$ the conservative explicit bound is degree 605,773,732,400. A counterexample could still have an arbitrarily small positive gap as far as these estimates show. Exact existence requires a mechanism that forces passes at unbounded degrees, or a counterexample requires one verified separating certificate and the relevant sure-opening exclusions. [Earlier scale theorem](../formalized/EXACT_FIN4_SCALE_RESOLUTION_AND_COUNTEREXAMPLE_SEMIDECISION.md) · [Original polynomial characterization](../../UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean)

There is also a sharp distinction between bounding the degree and imposing a lower bound on the quit rate. On the rational four-identity example, every cutoff $\eta>0$ permits a polynomial decreasing on **all** individually rational Nash moves with total hazard at least $\eta$. The degree required is at least $\log_4(c/\eta)$ for a game-dependent $c>0$. This same game has UE. Its two infinite geometric sequences of exact rows balance the normalized polynomial increments at every degree, using only positive-rate rows, but their mean reciprocal rate is infinite. If that mean were finite, weighting by the reciprocal rate would give an invariant law per physical date and an exact terminal equilibrium. This explains why numerical searches imposing any fixed minimum quit probability can sustain a false lead even when all simultaneous moves are tested. [Physical-date equivalence and lower bound](CODEX_ROOT__PHYSICAL_DATE_MOMENTS_AND_RATE_CUTOFFS.md)

### A coupled return with two continuing payoffs equal to zero

On the protected reward domain with no sure opening, choose a pair whose members view each other's solo quits negatively and whose rewards for joining each other are positive. For any positive lower cutoff on the two observer payoffs, a six-variable fixed-point argument produces a nonblank one-date Nash row together with the continuation obtained by letting the pair bring its own two payoffs back to zero. The other two players' payoffs are clipped at the chosen floor. The input is the raw table. A sufficient condition for an equilibrium is that the observers prefer to wait on the whole pair return and the remaining cutoff error tends to zero faster than the probability of absorption.

Both remaining checks matter. On the open family requiring all fifteen outcomes, sufficiently accurate periodic play forces a positive lower bound on player 0's total hazard *outside its largest date in a period*, even when all other players may act on every date and period lengths grow. A single unrestricted date followed only by one of the eligible pairs therefore fails there. A computed branch can also pass all observer comparisons while its cutoff error remains proportional to its absorption probability. The construction is a source of candidate continuations across the protected domain. Its two outstanding comparisons are a concrete boundary for this approach. [Coupled return and unrestricted-period obstruction](CODEX_ROOT__COUPLED_PAIR_RETURN_AND_ITS_LIMIT.md) · [Earlier pair-reset comparisons](../exports/TWO_ZERO_CONTINUATION_REDUCTIONS.md)

A raw support test extends one step of the signed construction to other tables. At input $(U,V,0,0)$ with $U>0$, $V\ge0$, let $d_i(T)$ be native Wait minus Quit on the pure rival coalition $T$ at zero continuation, so $d_i(\varnothing)=0$. Assume
\[
 d_3(1),d_3(2)<0,\quad d_3(12)\le0,\qquad
 d_2(0),d_2(3)<0,\quad d_2(03)\le0,\qquad
 d_1(0)>0,\quad d_1(2),d_1(02)\ge0.
\]
Then there is a nonblank stage Nash row, and each such row has a sure quitter, support 013, or full support. To obtain a nonblank row, give players 2 and 3 a positive vanishing bonus for Quit and take a limit of finite-game equilibria. Near blank, player 0 strictly prefers Wait. Against a quiet 0, the three displayed $d_3$ signs then force the perturbed player 3 to quit surely. At a proper unperturbed row with 0 absent, player 3's Wait comparison forces both 1 and 2 absent, and player 2's comparison then forces 3 absent. With 1 absent the same argument first uses player 2's comparison and then player 3's. Both 0 and 1 must therefore participate in any proper nonblank row. If 3 were absent, the positive probability of the sole rival 0, the displayed $d_1$ signs and $V\ge0$ would make 1 strictly prefer Wait. This proves the support test. The nine-reward theorem also supplies a refusal punishment for each possible sure owner and a complete continuation for each proper output. On an arbitrary table the support test alone supplies neither. [Full construction at the specified rewards](../exports/SIGNED_CONTINUATIONS_ON_THE_TWO_PLAYER_COALITION_BLOCK.md)

## Universal native domain

The original domain consists of 60 real rewards: four recipients at each of
15 nonempty quitting coalitions. Live play and Never pay zero. Strategies
are independent complete stopping laws on natural dates plus Never; deviations
replace one owner's entire law. UE means one payoff target fixed before
accuracy, with the full uniform finite-horizon contract.

It suffices, and is necessary for the conjecture, to prove

    A_Z=inf{D_Z(P): P actual, nu(P)=0}=0

for every native table Z with Z_i({i})=0. Here U is prescribed payoff, B the
unrestricted behavioral response cap, D=sum_i(B_i-U_i), and nu the ORIGINAL
joint Never probability. The other **56 coordinates are unrestricted**.
Native AllNever itself is always Nash; A_Z>0 concerns absorbing profiles.

For any nonnegative recipient-row raise s with sigma=sum s_i>0, set
r_i(S)=Z_i(S)+s_i on every nonempty S, keeping Never zero. On the SAME profile,

    B_i^r=B_i^Z+s_i, U_i^r=U_i^Z+s_i(1-nu),
    D_r=D_Z+sigma nu.

Finite deadlines determine the cap because own singleton rewards are
nonnegative; each finite deadline absorbs surely. The reviewed repair bound
A_Z<=D_Z+14M nu^(1/4), M>=1 bounding |Z|, therefore gives

    UE(Z+s) iff A_Z=0.

Indeed A_Z=0 supplies absorbing approximations. If A_Z>0, every profile has
D_r>=min(A_Z/2,sigma(A_Z/(28M))^4)>0. The checked single-pivot normalization
produces from any signed counterexample a NEW literal counterexample with
own singleton vector e_p. Subtracting those recipient rows gives A_Z>0;
conversely Z+e_p converts any native positive gap into a counterexample.
Normalization does not transport a previously chosen source or chronology.

There is a stronger pointwise identity for **every** native table. If $F_Z(c)$ is the unrestricted infimum of total regret at signed rewards $Z-c$ (zero on perpetual play), then
$$
A_Z=A_{Z,p}=F_Z(G_{\cdot p})=\max_c F_Z(c) \quad\text{for each }p.
$$
Here $A_{Z,p}$ requires that particular player's clock to be finite. Thus it suffices to solve games where all four players get zero when a designated player quits alone. Every counterexample, centered on its **own** kernel, gives four such games with the same positive gap. The full translated payoff and cap sets also coincide with those of the prescribed finite face. One weakly nonpositive off-diagonal entry anywhere in $G$ suffices to require all four clocks finite without changing the infimum. If there is no such entry, the entrywise-positive example in the proof has absorbing infimum zero and all-four-finite infimum one. An exact continuation criterion gives further defaults and permits independent unbounded changes of the negative coordinates for the scalar comparison. The criterion can fail at the midpoint of two valid singleton defaults even for an invertible matched matrix of degree one. [Proof, signed translations and sharp examples](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)

The column identity also improves the quantitative native repair at every profile. If $D$ is its total regret and $m$ its joint probability of Never, then $A_Z\le D+C\sqrt m$, where $C$ is the maximum absolute column sum of the singleton matrix. This uses only singleton payoffs. On the 21 remaining singleton sign classes the strongest exponents supplied by individual singleton columns are $1/2$ on four, $2/3$ on seven, $3/4$ on one, and $1$ on nine. In those last nine classes sufficiently large nonnegative row raises already attain $A_Z$ exactly. Thus an arbitrarily small joint Never probability at a low-regret profile is incompatible with a fixed native absorbing gap, with stronger bounds than the older fourth-root repair. [Proof and scope of the exponent](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md#a-bound-from-the-joint-probability-of-never)

The FULL anchored singleton matrix of every native A_Z>0 table is already
R0 of degree1: apply
`finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff`
(`UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean`)
to a restored-pivot table. Recipient-row invariance is
`quittingSingletonMatrix_sub_payoff`
(`UniformEquilibrium/Quitting/Classification/LCP/QuittingRewardAdapter.lean`).
The accepted [strict-column/all-END reduction](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md)
also already proves det Gamma>0 and SOME strictly positive inverse column
for the SAME native table, without perturbation. These are universal matrix
constraints, not restrictions confined to the AllNever source alternative.
The full JOINING pencil condition below still has its stated source scope.

Exact ingredients are
`exists_finFour_no_uniformPayoff_iff_exists_singlePivot`
(`UniformEquilibrium/Diagnostics/Quitting/FinFourSinglePivotNormalization.lean`),
`quittingContinuationBestResponseValue_eq_finitePureReplyValue_of_solo_nonneg`
(`UniformEquilibrium/Quitting/Punishment/FinitePureReplyValue.lean`), and
`quittingFinitePureReplyValue_playerwiseAffine` and
`quittingTerminalPayoff_playerwiseAffine`
(`UniformEquilibrium/Quitting/Terminal/TerminalAffineReward.lean`).
The repair and perturbation arguments are in
[global least-Never reduction](../exports/GLOBAL_LEAST_NEVER_SOURCE_REDUCTION.md).

A_Z is 8-Lipschitz in the entrywise native reward norm. A positive gap thus
persists on an open set. For the existence problem we may avoid any specified
finite collection of proper polynomial zero sets, then select sources afresh.
Equivalently, proving A_Z=0 on a dense generic native domain covers its
boundary by continuity. This removes exceptional TABLE loci, not zero
coordinates or singular source configurations at a fixed table.

## Joint conditions on every counterexample

A hypothetical failure at a hard strict singleton matrix $G$ has a
consequence that compares **all 44 higher receipts at once**. For every
$0<\gamma<1$, keep $G$ fixed and reselect the higher rewards. At most 48
limits of minimizing calendars and their optimal replies suffice. Average
them with the same weights in each of the four unilateral comparisons.
In monetary units with positive row weights, the higher receipts together
account for at most a $\gamma$ fraction of the positive total regret,
and each contributes a nonnegative amount. The four singleton gains in
original row units are equal and strictly positive. Allowing positive
rescaling of the singleton columns within the class also balances the
four column contributions, with at most 51 sources. The common assigned
law is an average over the sources. A conclusion about one calendar, or
about the original unmodified higher receipts, requires another argument.
[All-price comparison and probability identities](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#all-44-original-higher-prices-and-a-common-law-of-first-exits) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_GLOBAL_CLASS_RETURN.md#all-higher-prices-with-row-and-column-rescaling)

On **printed W14, W19 and W21**, the signs impose a sharper condition.
If one table fails, there are tables in that same class and a sequence
of ensembles, each of at most 56 minimizing sources. Their averaged
first-exit laws tend to a common prescribed law $m$ and four respective
optimal-reply laws $m^i$. For some single $c>0$ they satisfy

- $m^i(S)=m(S)$ for every coalition with two or more quitters.
- $m^i(\{j\})=m(\{j\})-c$ whenever player $i$ dislikes $j$'s singleton exit.
- $m^i(\{j\})\le m(\{j\})$ whenever player $i$ likes $j$'s singleton exit.

Thus only player $i$'s own singleton gains mass when it deviates. The
equal decrease applies across all hostile ordered pairs, including
different deviators. Both singleton magnitudes and higher prices can
vary along the sequence. These equations concern limits of averages;
any contradiction still has to exploit restrictions on the minimizing
sources and their accessible clock changes.
[Maximal-class reduction](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#equal-losses-on-every-hostile-singleton-in-three-maximal-classes) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_PRICE_MENU.md#all-hostile-singleton-losses-on-maximal-classes)

The order of the first two quitters gives an exact check on these mass
changes. When all pair probabilities agree in the limit, losing mass $c$
on donor $j$ means the responder is strictly earlier than a uniquely
earliest rival $j$ with probability increased by $c$. An explicit
solved W14 table meets the entire limiting pattern using four deterministic
calendars and genuine best replies. Those calendars fail the minimum
condition. Each has some player's best attainable centered payoff equal
to zero, whereas at a global four-finite minimum of positive total
regret $a$ every player's best attainable centered payoff is at least $a$.
[First and second quitters, example and lower bound](ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md#what-equal-higher-coalition-probabilities-preserve-about-the-second-quitter) ·
[Independent review](../feedback/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW__BY_PRICE_MENU.md#first-and-second-quitters-and-a-minimum-cap)

A separate reduction on the same three maximal classes uses only genuine
advances of a player's own private stopping date. It gives ensembles in
which delaying one's date is nearly obedient at every selected source.
For every hostile ordered pair, the selected advance strictly overtakes
the unique earliest rival of that name with probability bounded below
in the ensemble, and each player's mean monetary gain from advancing
stays positive. Simply joining that rival in a tie does not count.
This comparison uses a different optimization from the equal-mass
result above. The multiplied delay terms may have nonzero limits.
[Advance and delay comparisons](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#actual-advances-past-every-hostile-donor-with-all-delays-nearly-obedient) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_GLOBAL_CLASS_RETURN.md#actual-advances-in-all-four-rows)

Every one of the 21 strict masks gives a related four-player test.
In each row one of its three foreign singletons has a sign different
from the other two. If this donor is the sole favorable one, the
deviator's selected near-best clock delays its exit and lets that donor
quit strictly before it with positive average probability. If the donor
is the sole hostile one, the selected clock advances and strictly passes
that donor with positive average probability. A hypothetical failure
requires one ensemble supporting all four tests, with positive mean
gain for every player. The gain from any change in the opposite time
direction tends to zero at each selected source. The four comparisons
are unilateral, and the games and calendars can vary along the sequence.
[Timing directions for all 21 masks](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#the-unique-sign-donor-of-every-owner-in-all-21-classes) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_GLOBAL_CLASS_RETURN.md#actual-advances-in-all-four-rows)

A second comparison keeps **three complete reward rows fixed** and
focuses on one foreign singleton receipt of the remaining player. Every
hard class has a row with only one favorable donor, which can serve as
the named receipt. In the three maximal classes any hostile receipt can
also serve. Normalize this receipt and vary only the other 13 entries
in its centered row. On each selected finite table the other three
players obey at every selected source, and the named player attains
the smallest possible regret subject to that obedience. At least one
source and one of its optimal replies already change the named singleton
probability by a positive amount bounded away from zero along the
sequence of tables. Only the comparisons involving all eleven higher
receipts require averaging over as many as 14 sources.

On **canonical W19**, take player 2 and its hostile donor 1. The actual
sequence of calendars realizing that large change must also have a
reached date with simultaneous quitting hazards after vanishing prior
exposure, by the incoming-joint-row result at that same finite table.
The reply can gain at another date. A bound on the size of the joint
hazards uniform over the varying tables is open.
[One named receipt and the original calendars](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#a-named-singleton-receipt-at-an-exact-three-obedient-minimum) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md#a-named-singleton-comparison-at-an-exact-three-obedient-minimum)

For canonical row 0 in W14, W19 and W21, and also canonical row 2 in
W14, any one of the three foreign singleton receipts can be chosen.
In the limiting average, the only change transfers a positive amount
between the named singleton and the debtor's own singleton. It goes
toward the named singleton if its receipt is favorable, and away from
it if hostile. The other three complete reward rows remain fixed. Thus
the change in each rival's assigned payoff is exactly the mass moved
times its payoff difference between those two singleton exits. A change
in a rival's assigned payoff alone does not determine its new deviation
gain. Different donor choices may require different debtor rewards and
different sources.
[Two-singleton transfer](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md#a-named-singleton-receipt-at-an-exact-three-obedient-minimum) ·
[Independent review](../feedback/GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES__BY_ORIGINAL_UNITS.md#a-transfer-between-two-exact-singletons)

If a table lacks a uniform-equilibrium payoff, then on any finite menu
of dates and for every strictly positive vector of weights there is a
single product profile with a sure finite exit where each owner's gain
from refusing every date is proportional to its weight. Refusal here uses a specified
payoff on joint refusal, at least the infimum of that player's punishment caps.
All finite dates a player uses attain its best finite payoff. The earlier
one-date degree theorem gives additional connectedness information at
attainable caps.

For a single date, taking the payoff on joint refusal to infinity gives
an original row with at least two sure quitters. For a fixed strictly
positive direction, three players have strictly positive gains from
refusal in the prescribed proportions, and the fourth sure player's
signed withdrawal gain has the corresponding upper bound. Reducing
the test to two designated owners loses information. Force the two
designated owners to quit and take a mixed Nash equilibrium of the other
two players in the resulting stage game. Unless this already gives an
original equilibrium, at least one designated owner gains by waiting.
Thus every game without a double-sure equilibrium passes all six
two-owner tests, even if stationary play fails. The same limitation
applies to the full four-weight one-date limit. If a sequence of sure
rows at diverging refusal prices had vanishing regret, the sole sure
player's bounded regret would force its rivals' joint survival to zero.
A limiting row would then be an original double-sure equilibrium.
Consequently the static selector supplies every direction at large
prices whenever no double-sure equilibrium exists. An explicit solved
W4 table passes these tests. The separate condition on arbitrarily long
menus uses a fixed refusal payoff and tests every finite date.
[Finite-menu proof and original two-quitter test](FINITE_INTERIOR__PROPORTIONAL_REFUSAL_AT_A_SURE_FINITE_HEAD.md) ·
[Independent review](../feedback/FINITE_INTERIOR__PROPORTIONAL_REFUSAL_AT_A_SURE_FINITE_HEAD__BY_PRICE_MENU.md) ·
[One-date degree theorem](ASTRA_WITHDRAWAL_DEGREE__ORIENTED_SURE_OPENINGS.md)

Even all menu lengths together are compatible with a solved W4 game
that excludes both stationary approximations and sure openings. In the
printed example, a finite deadline before the last date earns the
centered own singleton payoff zero. Put the selected one-date row on
the last date and let everybody wait before then. The last-date Quit
payoff is also zero, so every added deadline satisfies the comparison
for every menu length and every positive weight direction. The argument
extends to an open family with strictly positive participating higher
rewards. A proof using these tests must also exploit the original table
or consequences beyond the existence of the finite menus.
[Delayed W4 construction](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#what-a-finite-menu-can-already-inherit-from-one-date) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ASTRA_EARLY_DEPARTURE.md)

A stronger test assigns a separate positive weight $w_{it}$ to each
player and date. Under failure one can realize all these weights at
once as a common multiple of the player's probability of that date
times its loss from stopping then instead of waiting forever. Every
owner uses every date. On a solved W9 table with a positive stationary
regret gap and no sure opening these equations still hold for **every**
time pattern shared by the four players, including uniform weights,
at every menu length. Thus any exclusion based on the new test must
address what changes when the weights differ between players or use
further information about the table.
[Per-player, per-date test and exact W9 example](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#prescribing-a-separate-refusal-loss-on-every-finite-date) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ASTRA_EARLY_DEPARTURE.md#w9-at-every-common-temporal-pattern)

There is also a necessary condition on **one actual infinite calendar**
for any prescribed infinite sequence of player labels. Under failure
on a hard table, choose any $0<r<1$ and label date $s$ by $h(s)$. The
calendar has a positive quitting hazard and a strict loss from quitting
immediately for player $h(s)$. Every other active player is indifferent
between quitting then and waiting forever. From every reached date,
waiting forever is a best reply for every player against the same three
rival clocks. If $S_t$ is the probability of reaching date $t$, player
$i$'s actual conditional regret there is exactly
$\lambda S_t^{-1}\sum_{s\ge t:\,h(s)=i}(1-r)r^{s-1}$ for one
$\lambda>0$. The survival of each rival triple contracts over windows
of a fixed length. Thus ruling out even one prescribed sequence on an
original table would prove existence on that table. Calendars realizing
different sequences can have different continuation payoffs.
[Infinite-sequence theorem](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#an-arbitrary-infinite-order-of-strictly-profitable-withdrawals) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ORIGINAL_UNITS.md)

The geometric survival parameter matters. Once the sure-opening test
fails throughout the individual punishment-cap box and every single
volunteer has a strictly profitable outsider response at every hazard,
**every** infinite sequence can be realized for all sufficiently small
$r>0$, even on a solved table. Backward construction gives the strict
losing quitter, the best replies and the full conditional regret identity
on one calendar. Thus a forbidden-sequence argument on the remaining
tables must use a larger $r$ or additional constraints. At any fixed
$r$, a time-independent continuous choice of positive weights based
only on the current hazards and next refusal values can also admit
a stationary solution under the stated degree and stationary-root
hypotheses.
[Fast-absorption construction](INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION.md) ·
[Independent review](../feedback/INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION__BY_PRICE_MENU.md) ·
[Time-independent weights](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#continuation-dependent-labels-and-a-stationary-obstruction)

For a periodic sequence there is a stronger requirement at **every**
$0<r<1$. If $N$ labels repeat, a hypothetical failure on the hard
residual supplies a calendar that itself repeats every $N$ dates. Its
joint survival probability over one period is exactly $r^N$. The
prescribed per-date losses and the conditional regret formula hold
against all unilateral behavioral deviations, including deadlines in
later periods. This makes each given $N$, word and $r$ a finite system
to test at the supplied receipts. For fixed $N$, as $r$ tends to one,
every individual hazard in that period tends to zero.
Under the strict solo margins, absence of an actual periodic equilibrium
with period $N$ and period survival at most $r^N$ already forces every
word in this finite test to be feasible with some positive scale.
Consequently failure of one such test yields a periodic equilibrium
on that table. The scale from this finite argument can depend on $N$;
a hypothetical uniform-equilibrium failure supplies a lower bound
uniform over all periods. In the fast-absorption regime the independent
construction above can itself be closed cyclically, with a positive
scale uniform in $N$ for all sufficiently small per-date $r$.
[Periodic construction and exact survival](INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION.md#a-periodic-word-has-a-calendar-of-exactly-the-requested-period-length) ·
[Independent review](../feedback/INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION__BY_PRICE_MENU.md)

Small total absorption in a period also admits constructions directly
from the singleton data. On hard matrices of degree one, if each label
has frequency at least a fixed positive lower bound, all orders are
possible at sufficiently small total absorption. The threshold is
uniform in the period length. For hard W9 matrices the strictly
positive inverse permits any nonnegative player-by-date weight array
with positive total, even if a player has zero weight throughout.
The scale is bounded below independently of the number of dates and
of the smallest positive weight. These calendars still charge a
positive loss to the prescribed quitters. The restriction uses the survival
over the entire period, which can differ greatly from per-date survival.
[Positive-frequency construction](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#small-total-period-absorption-permits-every-order-on-the-singleton-data) ·
[Review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_INFINITE_WORD.md) ·
[W9 construction](INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION.md#all-withdrawal-weights-at-every-hard-positive-matching-near-unit-period-survival) ·
[W9 review](../feedback/INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION__BY_PRICE_MENU.md)

For all 21 classes on the remaining hard singleton matrices, every
nonnegative array of withdrawal weights of sum one can in fact be
realized at sufficiently small total absorption per period. The
absorption threshold and positive lower bound on the loss scale are
uniform over period lengths and arrays, including absent labels.
The construction permits uncharged players to quit on dates at which
they are indifferent. It therefore removes rare labels as an obstruction
to realizing the withdrawals; it gives no small-regret equilibrium.
[Arbitrary weight arrays](LIFTED_PERIOD__WITHDRAWALS_AT_ARBITRARY_LABEL_FREQUENCIES.md) ·
[Independent review](../feedback/LIFTED_PERIOD__WITHDRAWALS_AT_ARBITRARY_LABEL_FREQUENCIES__BY_PRICE_MENU.md)

At an intermediate target absorption and a fixed period length $N$,
the same array test yields an alternative under strict solo margins.
Either there is an exact $N$-period equilibrium with positive total
absorption no greater than the target, or every array is feasible at
the target with a positive loss scale uniform over arrays. The latter
occurs on a solved W11 family where all 15 first-quitter coalitions
are compulsory and no exact terminal equilibrium exists. In particular
all finite-period array tests can succeed at every interior target there.
The lower bound on the loss scale can depend on $N$ and the target.
[Fixed-period alternative](LIFTED_PERIOD__WITHDRAWALS_AT_ARBITRARY_LABEL_FREQUENCIES.md#what-a-fixed-period-obstruction-at-intermediate-survival-would-give) ·
[Independent review](../feedback/LIFTED_PERIOD__WITHDRAWALS_AT_ARBITRARY_LABEL_FREQUENCIES__BY_PRICE_MENU.md#intermediate-survival-on-one-fixed-period)

There is also a slow-time limit on one fixed hypothetical counterexample.
Repeat a finite word in which all players appear and send per-date survival
$r$ to one. In the time coordinate $z_t=1-r^{t-1}$, a subsequence has an
open set of full measure on which all four payoffs from waiting forever
are strictly positive. On each compact subinterval there, eventually only
the named player moves at each physical date. The singleton rewards and the
four label frequencies determine the differential equations for survival
and the survival-weighted payoffs on those intervals. The exceptional set
can still carry jumps, where the actual rewards for joint exits matter.
[Limit and equations](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#slow-absorption-and-the-differential-equation-away-from-exceptional-cuts) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_INFINITE_WORD.md)

There is a different finite test at the lower solved endpoint of a
single joining reward. Keep the other three players' clocks from an
accurate endpoint profile and restore the original reward. If the
original four-player table has regret gap $g>0$ and the price change is
$D$, every deadline within $g/4$ of the recipient's best payoff lies
among at most $\lfloor 2D/g\rfloor$ actual dates of the named rival,
uniformly in the accuracy. Checking substitutions on those dates reduces
to a finite linear program. The other players' clocks still come from
the solved endpoint, so their adjustment at the original price remains open.
[Finite rival tests](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md) ·
[Independent review](../feedback/PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE__BY_ASTRA_EARLY_DEPARTURE.md)

At a common vector of independent hazards let P_i be the native payoff
on waiting at the current date, Q_i the Quit payoff, H_i opponent
survival, and B_i=P_i-(1-H_i)Q_i. For each nonempty subset M there
must be an opening at which at least one member has P_i>0 and every
member has Q_i<P_i. The joint test can settle a game after each
individual row has failed. A different test uses a recipient with
B_a>=0 on a survival surface H_a=d. The reduced three-player degree
with a silent must then equal one; a nonpositive residual of another
recipient throughout the reduced region gives an equilibrium.

For any four strictly positive weights w, there must also be a continuous
path from zero hazards to a sure exit with q_i B_i=lambda w_i>0
for every player after the start. In particular, at every fixed joint
survival d in (0,1) the ratios must be attainable. Here nonzero weights
on *any* subset suffice for the fixed-survival statement: approximate
zero weights by positive ones and take a compact limit. Its lambda
cannot vanish, since then the nonzero limiting profile is complementary
and already gives a uniform payoff. With a single nonzero weight this
forces the other three recipients to satisfy their stationary comparisons
at the same opening. These conditions describe a stationary calculation.
The earlier additive hard example also has the positive-weight paths,
since it has local degree one and no nonzero stationary complementary
root. Its equilibrium uses alternating dates.
[Joint tests, both calibrations and path proof](../revisit/JOINT_RECIPIENT_AND_REVERSE_DEGREE_UNIFORM_EQUILIBRIUM.md)
and [additive calibration](../revisit/ALL_PROPORTIONAL_ADDITIVE_FOUR_PLAYER_UNIFORM_EQUILIBRIUM.md)

The positive-residual path has a quantitative restriction at every ordinary interior point when all rewards have absolute value at most one and the original exploitability infimum is at least $g>0$. Normalize $\max_i w_i=1$, and let $A$ be the joint exit probability and $A_i=1-H_i$ its analog after deleting player $i$. On $q_iB_i=\lambda w_i$, the stationary profile's full regret is $\max_i\lambda w_i/(A_i A)$ by the exact Quit and Never comparisons. Choose $j$ with largest hazard. The sole-$j$ challenger from $\Delta\ge g$ has $B_i\le-gq_j$ on the sole row. Restoring the other hazards of total $\alpha$ changes $B_i$ by at most $10\alpha$: changes of $P_i$ and $Q_i$ are each at most $4\alpha$, and changing $A_i$ costs at most $2\alpha$. Since every $B_i>0$ on the path, $\alpha\ge gq_j/10$. Thus $\min A_i=A_j\ge\alpha/3\ge gA/120$. This forces $\lambda\ge g^2A^2/120$ and $q_i\ge w_i g^2 A/480$ using $B_i\le4A_i\le4A$. Each prescribed joint-survival level must admit these quantitatively interior witness rows on any table with that gap. [Global path](../revisit/JOINT_RECIPIENT_AND_REVERSE_DEGREE_UNIFORM_EQUILIBRIUM.md) · [Signed sole-owner margin](../exports/FINITE_MOMENT_DEGREE_AT_EVERY_EXPLOITABILITY_SCALE.md)

A raw reward test applies this path to large coalition payoffs. Given the singleton matrix $\Gamma$, consider $x\ge0$ with $\max x_i=1$ and $\Gamma x\ge0$. Select pairs so that the support of every such $x$ contains a selected pair. A sufficiently large positive reward for one outsider joining each selected pair forces a small stationary equilibrium on the nonzero-degree branch under the stated one-sided bounds on the other rewards. On each generic candidate singleton matrix, two pairs around a single supplier can always be chosen. There are matrices passing the degree and inverse-column tests where one pair cannot serve this purpose. The note gives the thresholds, a two-scale example with four active hazards, and the more general version for other coalition sizes. The old positive-residual path exclusion already covers these existence verdicts. [Raw criterion and sharp directional example](CODEX_ROOT__SPARSE_LARGE_COALITION_REWARDS.md)

For the entire hazard cube of a repeated calendar, the residual degree
at period m equals the m-th power of its one-date degree when the
original punishment bounds hold and genuine sure-quitter openings
are excluded. A nonzero degree then supplies sure dates with any
prescribed cyclic order of players benefiting from waiting. These
tests already follow from the stationary hypotheses at a hard table.
A periodic argument that distinguishes such a table must use more
information than this total degree.
[Period degree calculation](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#32-why-the-degree-on-a-full-periodic-hazard-cube-adds-no-stationary-test)

### Two applications of the positive-residual path

There is an explicit four-entry sufficient test. For each singleton
quitter j, choose a different recipient i (recipients may repeat).
Suppose the four selected native pair rewards Z_i({i,j}) are at least
21M/2, where M>0 bounds the selected recipients' passive rewards above
and their participant rewards below by -M. At the point on the path
where max q=1/3, take j attaining this maximum and its recipient i.
The probability pi that j alone quits among i's opponents is at least
4/27; D_i=1-H_i is at most 19/27. Thus Q_i>=(21M/2+M)pi-M D_i>=M
and P_i<=M D_i. This contradicts B_i>0. The resulting equilibrium
class allows arbitrary signed own levels and has no upper bound on
other participant rewards or lower bound on passive rewards.

A more general sufficient test fixes the singleton matrix and marks
entries by a recipient i and a nonempty rival set T. Marking means
raising Z_i(T+i) to at least K or lowering Z_i(T) to at most -K; in
the second case require |T|>=2 to preserve the singleton data. Impose
uniform lower bounds on all participant rewards and upper bounds on all
passive rewards. Require that every v>=0 with sum v_i=1 and Gamma v>=0
have T contained in its support for at least one mark. This is a finite
linear feasibility test on the supports omitting every T. Then some
finite K suffices uniformly for all such rewards, independently of the
relative sizes of the marked entries.

Indeed at small r=sum q_i the one-sided bounds give
B_i(q)<=(Gamma q)_i+C r^2 with C uniform. The singleton contributions
to P have quadratic error, the passive mass on larger coalitions is
O(r^2), and Q_i>=-C(1-H_i). By compactness there is eta>0 such that
every normalized v with Gamma v>=-eta in each row has some marked T
with v_j>=eta for all j in T. Otherwise a converging sequence violates
the support hypothesis. Choose fixed 0<r<1 with Cr<eta. At the path
point on that shell all B_i>0, so the normalized q/r meets this test.
The exact rival coalition T has probability at least
(r eta)^|T| (1-r)^(3-|T|), and 1-H_i>=r eta. The negative passive
mark would send P_i to minus infinity with Q_i bounded below. A positive
participant mark would send Q_i to plus infinity with P_i bounded above.
Either contradicts B_i>0 when K is sufficiently large. In particular,
for every rival pair {j,k} it suffices to mark a triple joining reward
of one owner i outside that pair. At a counterexample each singleton
column has a negative entry by R0, so every v in the support test uses
at least two players. These applications use the path theorem above.

## Existing exhaustive source map: two open consumers

**One obligation suffices for the conjecture.** If any table lacks UE, an open ball of such tables admits a specifically selected source. On each table in this ball an actual coalition of at least two players has both positive first-exit probability and positive total participant premium above the minimum-debt threshold. This same coalition can be supplied to the checked source constructor. On the unedited reference, its marked exit and survival past it both have fixed positive probability. If its law mass is $p$ and the global minimum total debt is $m$, **every literal restart after the mark has debt exceeding $m+mp^2/16$** at every sufficiently large selected rank. The source enters the earlier atlas through `TailEscapeSubsequence` and the later one through `FinFourUniformEscapePacket`. The conclusion remains available on a rational reward table outside any prescribed finite list of proper algebraic exceptional sets.

The proof raises all nonempty terminal rewards in a native game by a common price. At a selected price the minimum total debt has a quadratic lower support as a function of price. At an actual joint exit, independence bounds absorption from below by the square root of the original marked mass. Conditioning on survival then raises the probability of perpetual continuation enough to force the required excess. The quantitative margin permits all 60 rewards to vary in a neighborhood. On any fixed original counterexample with a positive Never atom in at least one minimizing law, maximizing that atom over the joint minima already gives the later escape packet. The specified earlier entrance uses the stronger quantitative argument. Fin4 consequently follows from a universal consumer for the selected escape configuration. Other choices on an original table can still give minimum-return streams. The checked two-outcome theorem below continues to describe them. [One escape obligation](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)

There is also one open set of **56-dimensional native tables** on which the same reduction works for *every* allocation of one unit among the four own singleton rewards, including a pure pivot. To see this, scale the center and its ball by a common positive constant and intersect with the slice where all four own levels are $1/4$. For a native table $Z$ in this slice and an allocation $s\ge0$ of total one, add $s_i$ to all of player $i$'s nonempty terminal rewards. On any actual profile with Never probability $v$, its prescribed payoff increases by $s_i(1-v)$, and its full cap increases by $s_i$. Every finite stopping deadline gains $s_i$ and the finite supremum dominates the literal Never reply before and after the change. Thus total debt is always $D_Z+v$. Cap-Nash comparisons on any fixed child shift both actions by the same amount. The same original calendars, coalition, marked dates and tail-excess bounds work through the earlier entrance for every allocation. The hard residual and the later payer witnesses can be selected on each resulting table. In particular, the outstanding proof can use rational native rewards and own levels $(1,0,0,0)$. [Debt-shift identity, equation (14)](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md) · [Escape proof](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)

**What a return from the escaping tail must pay.** On the price-selected table write $D_t=D_Z+4t v$, write $m=\inf D_t$, and let $\alpha$ be the least $v$ on the compact native zero-debt set. At the selected price every minimizing sequence has the same limiting $v_*>0$. For an original reference with survival $S$ to any physical cut and literal child $C$, its accumulated stage defects sum to $L=D_t(\mathrm{ref})-S D_t(C)$. They have the same sum in native units, since $v(\mathrm{ref})=S v(C)$. A new finite prefix of any length over that very child, with survival $H$, gives joint Never $H v(C)$. If the rebuilt profiles also approach $m$, the common Never limit and $v(C)\ge v_*/2$ imply $H-S\to0$. Hence the rebuilt prefix must reproduce $L$ up to an error tending to zero. A fixed positive accumulated defect rules out returns by all words of cap-Nash rows, even as their length grows.

There are two possibilities at this same price. If $m<4t\alpha$, compactness gives a native debt tolerance $d>0$ such that every profile with $D_Z\le d$ has raised debt at least $(m+4t\alpha)/2$. Each positive-Never reference eventually has arbitrarily small native debt on all later spines, since its remaining finite hazard tends to zero and the native own rewards are zero. Every cap-Nash prefix over such a spine multiplies its native debt by its survival. The same lower bound on raised debt therefore holds for **every length** of cap-Nash word over every sufficiently late cut, and for words of sufficiently small accumulated defect. The physical cutoff can depend on the reference. The argument permits earlier return attempts at the atlas mark itself. The native AllNever-only case necessarily has $m<4t\alpha$, since AllNever fails the near-minimum cap bound on the raised table.

If $m=4t\alpha$, the native zero-debt minimizer of Never attains the raised value on the compact carrier. The common Never limit is then $v_*=\alpha$ and the references have native debt tending to zero. The prefix recursion bounds the native debt of **every** actual later spine by $D_Z(\mathrm{ref})/S$ with $S\ge v_*/2$. Thus every augmented native limit of these spines belongs to the native zero-debt set. At the first reached substantial row the parent again approaches the raised minimum. Its native caps exceed the explicit minimum-debt bound of Section 1 in the escape proof, and the vanishing native debts force every active owner to be indifferent in the limit. This produces a positively reached joint Nash row at the actual outgoing native continuation limit. Neither case constructs an equilibrium in the raised game. [Escape and cap estimate](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md) · [Earlier native debt transport](../exports/NATIVE_COLLISION_FLOOR_AND_GLOBAL_MASS_DICHOTOMY.md)

A fixed-child shortcut fails even if one exhausts every finite exact cap-Nash word. In an explicit solved game backward iteration from AllNever has only three continuation-cap vectors. It reaches a proper four-player row at which every coalition can be first, and its smallest raised debt over all word lengths is $(1-\kappa)^4/4>0$, with $\kappa=(3-\sqrt5)/2$. An absorbing stationary equilibrium gives unrestricted debt zero on that very table. The missing premise in applying such local evidence to the conjecture is optimality over complete original calendars. [Exact word orbit and stationary witness](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#three-cap-states-exhaust-every-exact-backward-word-from-allnever)

The exact source-preserving Research reduction is

```text
arbitrary no-UE reward
  -> full-support hard residual and one positive-minimum law source
  -> source-preserving cofinal singleton stream
  -> stabilized forced-pair stream
       -> uniformEscape -> uniformEscape -> ...
       -> minimumReturn -> minimumReturn -> ...
```

The two old monodromy entrance tags are impossible. The remaining entrance
tags reach the common stream. The source, actual profiles, dates, laws,
literal tails and fixed mass/gain floors remain part of the packets.

| Open capstone | Exact stream property | What still needs a universal consumer |
| --- | --- | --- |
| `uniformEscape` | Literal post-date continuation debts stay at least D_*+delta for one delta>0 along the retained stream | Same-tail half-floor return selection, or absorption undercharge with AllContinue/singleton blocker, must yield UE or a valid global contradiction |
| `minimumReturn` | Those literal continuation debts converge to D_* | Normalized whole equality produces a three-role endpoint whose target may ascend or regenerate; strict whole excess gives a point whose only exact cap-Nash root is AllContinue. Neither output yet supplies global descent or UE |

For a supplied stabilized forced-pair stream, the outcome laws of the
actual unedited reference profiles converge to the selected minimum
law, including its probability of perpetual play. This is
`FinFourStabilizedForcedPairStream.referenceLaw_tendsto`.
Its consumer `FinFourStabilizedForcedPairStream.eventually_referenceReach_gt`
gives one bound at every finite date simultaneously: at all sufficiently
large ranks the probability of reaching any such date is above any
fixed number strictly below the minimum law's probability of perpetual
play. This supplies a positive bound when that probability is positive.
[Checked Research declarations](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)

On the same supplied hard residual,
`FinFourMinimumAtomProducer.exists_maximumNever_of_hardResidual` selects
a source maximizing the probability of perpetual play among all
minimum-debt points in the compact closure of payoff and outcome-law
data. For any fixed threshold strictly above that maximum,
`FinFourMinimumAtomProducer.exists_debtGap_of_maximumNever` gives a
uniform positive debt excess for every point reaching that threshold.
To apply this separation to actual post-mark restarts, the source proof
needs a positive maximum and the selected physical entrance on that
same law.
[Checked selection and separation](../../Research/Quitting/FinFourProducerAtlas/SamePointMinimumAtomProducerRegeneration.lean)

For a stabilized stream from that selected entrance with positive
maximum Never mass,
`FinFourStabilizedForcedPairStream.eventually_postmark_debtGap_of_maximumNever`
proves a single positive debt excess for every restart strictly after
the marked date at all sufficiently large ranks. The probability of
exiting at the mark is measured on the original reference profile.
`FinFourStabilizedForcedPairStream.nonempty_uniformEscape_of_maximumNever`
therefore constructs an actual uniform-escape packet after dropping a
finite prefix of the same stream.
[Checked post-mark bound and packet](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)

Every minimum on a four-player counterexample gives positive mass to a
joint exit. The Research theorem
`exists_positive_nonsingleton_of_finFour_minimumLaw` takes the original
table, failure of uniform equilibrium, and any minimum-debt point in
the compact closure of joint payoff, cap and outcome-law data. The
supplied law itself assigns positive probability to a finite coalition
of at least two players. This applies even if its probability of
perpetual play is zero. The proof uses the integrated cap margin
`positive_minimum_fourPlayer_allOwner_quadraticMargins` and sums an
inequality along the reached dates of actual approximating profiles.
[Checked joint-exit theorem](../../Research/Quitting/FinFourProducerAtlas/SamePointMinimumAtomProducerRegeneration.lean) ·
[Integrated cap bound](../../UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticPreemptedOwnerQuadraticMargin.lean)

Consequently `exists_finFourUniformEscapePacket_of_positiveNever_minimum`
constructs an escape packet on the original table whenever **any** joint
minimum puts positive mass on perpetual play. It selects a possibly
different minimum maximizing that mass, finds a joint exit on the
selected law, and constructs the packet there. If the maximizing law
and positive coalition are already specified,
`exists_finFourUniformEscapePacket_of_maximumNever_nonsingleton`
preserves both.
[Checked original-table implications](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)

For an arbitrary counterexample,
`exists_commonSingleton_positiveNever_minima_of_no_uniformPayoff`
chooses a positive level $t$ for all own singleton rewards at which
the translated table still fails and *every* minimum has positive Never
mass. `exists_finFourUniformEscapePacket_atCommonSingleton_of_no_uniformPayoff`
produces the actual packet there.
`quittingRewardAtCommonSingleton_sub` preserves each recipient's
difference between any two absorbing receipts, and
`quittingSingletonMatrix_atCommonSingleton` gives literal matrix equality.
This proves the source reduction for each class in its original reward
units. The remaining mathematical task is to rule out the packet, or
derive an equilibrium from it, for all centered completions in a class.
The construction does not provide the quadratic support in the price
variable used by some of the stronger W9 arguments.
[Checked class-preserving source](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)

The precise completion contract is already stated by
`FinFourUniformEscapeCapstone`, `FinFourMinimumReturnCapstone`, and
`finFourCompletion_of_capstones`
(`Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean`).
Each capstone quantifies over EVERY reward realizing its mode. The conditional
theorem proves UE for every bounded Fin4 reward from both premises. Every
finite reward table has a bound. **Neither premise is proved.**

The stronger structural dispatch is
`uniformPayoff_or_sourcePreservingConsumedOutcome`
(`Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean`).
“Consumed” here means structural information, not a completed UE proof.
A return only to D_*+delta/2 is not arbitrary-accuracy return. Convergence of
reference profiles or literal tails does not make edited whole profiles
near-minimal. Regeneration preserves specified law/source data but supplies
no renewable paid orientation.

The two modes are not asserted to give a disjoint reward-table partition:
the theorem does not identify mode choices across permitted selections.
The graph has three singleton strongly connected components, two terminal,
by its declared four-edge table. This
classifies that reduction graph, not every underlying continuation dynamic.
See the [SCC ledger](CODEX_ROOT__FIN4_SCC_PROGRESS_LEDGER.md) for its internal
cycles and [declaration inventory](CODEX_ROOT__FIN4_PRODUCER_ATLAS_DIRECTED_KNOWLEDGE.md)
for the exact producer chain.

## Native source geometry: three disjoint table branches

This is an alternative research reduction on the native positive-gap domain,
not an identification with the preceding atlas minimum. Let C be the compact
closure of ACTUAL tuples (U,B,e,N), where e is the Never response and N retains
each owner's original Never mass. Put E=C intersect{D=0}, and define

    alpha=min_E nu,
    m=min_{X in E, min_i U_i<=0} nu,
    M_m={X in E: min_i U_i<=0, nu=m},
    delta_m=min_{X in M_m} min_i U_i.

All minima are attained; AllNever supplies feasibility, and repair gives
alpha>0. Assume joining-genericity: all twelve off-diagonal entries and all
four principal triple determinants of L=J-Gamma are nonzero, where
Gamma_ij=Z_i({j}), J_ij=Z_i({i,j}), with diagonals zero.

| Disjoint branch | Forced source geometry | Status / sufficient contradiction |
| --- | --- | --- |
| `N0`: alpha=1 | E consists only of AllNever; m=1, U=0 | Open. A neighborhood good-root theorem near the nonpositive payoff boundary suffices; a good root at 0 alone does not |
| `N-`: alpha<1, delta_m<0 | Every alpha-source is strictly positive; alpha<m<1. Select an m-source with a negative coordinate; EVERY root there is proper with strictly positive successor coordinates | Open. A good root at that selected source, or a valid comparison lowering m, suffices |
| `Nb`: alpha<1, delta_m=0 | Every alpha-source is strictly positive; alpha<m<=1. Every m-source has nonnegative payoff with a zero coordinate; its only good root is AllContinue, and strict-negative all-bad annotations accumulate there | Open. Local good-root control at all nearby strict-negative annotations, or a finite-word comparison lowering m, suffices |

Two further open sets of singleton and pair rewards exclude `N0` for every completion of the 32 higher native entries. At one center, every one of the 24 tested entries can vary by $10^{-4}$. At the asymmetric center, one feasible stopping date costs strictly less than the lower bound for any source with a permitted limiting payoff. Both centers pass the earlier degree-one test along the entire joining pencil and avoid the 27 named finite-clock constructions compared in the proof. On these sets a hypothetical positive absorbing gap would have to come from a nonblank native zero-debt source. [Quadratic proof and exact calibration](../exports/QUADRATIC_COST_AND_ALLNEVER_SOURCE_EXCLUSION.md)

The coefficient of minimum regret at total finite clock mass $b$ depends only on those 24 entries, with an error bounded by a constant times $b^3$. It rules out intermediate scales between order $t$ and order $\sqrt t$ for sufficiently accurate minimizers after a small positive row shift $t$. The coefficient and its version with constrained terminal payoffs can each be approximated by a finite rational grid with error $O(1/N)$. Their equality is necessary on the AllNever-only branch. A different result excludes arbitrarily long sequences of uniformly strict simultaneous steps there, by realizing any such sequence as a genuine nonblank native equilibrium. [Grid and error proof](CODEX_ROOT__NATIVE_QUADRATIC_GRID.md) · [Aperiodic realization](CODEX_ROOT__APERIODIC_PATHS_AT_ALLNEVER.md)

A local return excludes `N0` on a nonempty open test of 21 native reward coordinates, for every independent choice of the remaining 35. At arbitrarily small positive $T$, the native zero-debt carrier contains payoff $T e_2$ and first-exit probability bounded above and below by fixed positive multiples of $T$. In a separate open set the only exact native profile is AllNever, although these nonzero limiting payoffs exist. At a proper boundary minimum in `Nb`, a Nash prefix must recruit an owner with positive payoff if the zero set has size two. With three zeros, a failure of recruitment requires a single explicitly computable three-owner root, including an outsider tie test, to account for the full index. The other boundary and return cases remain open. [Local construction and boundary recruitment proofs](CODEX_ROOT__TWO_NATIVE_SOURCE_REFINEMENTS.md)

This is genuinely disjoint even if one table has both negative and boundary
m-minimizers: the secondary minimum delta_m sends it to `N-`. Exhaustiveness
follows from the global least-Never dichotomy and delta_m<=0. The strict
inequality alpha<m follows from compact attainment: equality would give an
alpha-minimizer with a nonpositive coordinate. The alpha- and m-sources are
generally DIFFERENT points. Nearby bad annotations need not be actual payoffs.

The [negative-dual/actual-repair reduction](../exports/NONNEGATIVE_MINIMUM_SOURCE_PENCIL_REDUCTION.md)
now narrows the proper nonnegative m-sources for ARBITRARY native tables.
Their zero set T has size2 or3 and admits y>0 with y^T Gamma_T<0.
Under the existing joining genericity, every matrix Gamma_T-tJ_T,
0<=t<=1, has its own strict negative left certificate and degree0.
This principal-pencil fact is distinct from the full Gamma degree1 above.
The old solo-cover/negative-clock criterion remains a sufficient broader
source consumer on its stated raw family; the new theorem excludes the
entire semipositive proper-zero singleton-block case without that cover.

More importantly, the new degree-produced repair turns nearby positive E
points into eligible E points with STRICTLY lower ORIGINAL Never. If
eta=min_(i in T)U_i>0, the produced gain is at least eta nu/(12M).
At a proper selected source this gives a quantitative local lower bound
nu>=m/(1-eta/(12M)) for nearby positive E points. No payoff-fibre minimum
is substituted for the original m.

For the ENTIRE m<1 generic branch, put

    P_m={X in E:nu(X)<=m,U(X)>>0},
    beta=(A_Z/(14M))^4>0.

P_m is compact and, when nonempty, has ONE positive buffer
kappa_m=min_(P_m)min U>0 through level m itself. All-zero E at nu<=m is
excluded by finite two-copy renewal; proper zero limits are excluded by the
actual repair. This removes the former kappa_s->0 seam as s approaches m.
A given positive source with nu0<=m has an actual augmented-carrier Nash
head reaching either eligibility at nu=m or nu>m in at most

    1+floor(log(m/nu0)/[-log(1-kappa_m/(64M))])

retained macroscopic cuts. Replacing nu0 by beta makes the bound uniform
on P_m. The same positive sublevel is closed under auxiliary Nash prefixes
and has finite nonzero-prefix height before root inertia. These results
do not identify that carrier head with the stronger literal source data of
the two atlas capstones, produce a finite-calendar representation of E,
or consume a finite-amplitude jump above m.

Every strict-negative m-source has m<1, since nu=1 forces U=0. In `Nb`,
m<1 now has the same compact positive sublevel; m=1 retains the AllNever
endpoint degeneration. The new uniform bound does not resolve either
branch's finite-amplitude joint-return consumer. `N0` remains open too.

There is a raw security filter on these cases. If for each i some a_i>0
satisfies Z_i(T+i)+a_i Z_i(T)>=0 at every nonempty opponent coalition T,
hazard1/(1+a_i) guarantees0 against every complete opponent law. Every
actual cap and every zero-debt closure payoff is then nonnegative: `N-`
is absent on that class. With all these inequalities strict and Gamma R0,
every ACTUAL ALL-END profile with a zero cap is AllNever. Other zero-cap
ALL-END endpoints must be unattained. Two zero caps force every owner's
finite stopping probabilities before any fixed date to vanish along
realizing sequences; original Never may still be below1. The
[proof and exact boundary test](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md) include
a joining-generic strict-security table with positive inverse pivot columns:
actual exact Nash tuples converge to an unattained two-zero source with
original Never1/40. The table is already absorbing-Nash-covered. Thus the
compact-limit seam is real, while its consumption under a positive absorbing
gap remains open. These are source filters, not a new UE game class.

Here a good root q is an auxiliary Nash root with some q_i=1 or with a
successor payoff coordinate <=0. The precise source comparison and the open
neighborhood consumer are in
[payoff-domain orientation](../exports/PAYOFF_DOMAIN_ORIENTATION_UNIFORM_EQUILIBRIUM.md).
Under the further genericity in Section9 of the
[global source theorem](../exports/GLOBAL_LEAST_NEVER_SOURCE_REDUCTION.md),
`N0` requires EVERY matrix Gamma-tJ, 0<=t<=1, to be R0, standard Q and of
degree1. A crossing excludes `N0` only; passing the pencil settles no branch.

The marked actual/mixed endpoint program now has a UNIVERSAL matrix
adapter: the strict positive inverse column is already produced by the
[strict-column/all-END reduction](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md).
That reduction also supplies one fixed positive recipient-weight box K
and t0>0 such that EVERY original SUM-debt minimum at theta_i[Z_i+t],
for theta in K and0<t<t0, has all four NATIVE END caps active and all
original Never marginals bounded away from0. Its universal all-END consumer
remains open. This is a different minimizing objective from native m.

The [compact first-joint-contact reduction](../exports/COMPACT_MINIMUM_FIRST_JOINT_CONTACT_REDUCTION.md)
now gives a common finite head for BOTH actual and nonrealized minima.
Choose a compact all-END full-SUM minimum with least ORIGINAL nu among
those minima. At this SAME source X it produces

    X=prefix(q,Y), Y in C, B(Y)=e(Y), N_i(Y)>0,
    q in[0,1)^4 with at least two positive coordinates,
    Q_i^Z(q)=B_i^Z(X)=e_i^Z(X) for some owner i.

The current finite query is paid in the ORIGINAL raised game, and the row
is the first prescribed joint stage. The source X need not have an actual
calendar. A uniformly charged deletion of tiny leading rows in actual
realizers preserves the entire SAME(U,B,e,N), then a finite affine prefix
ray forces contact by secondary original-Never minimality. The old strict
cap margins and early-collision mechanism are credited and reproduced as
needed; the new consumer is the exact compact contact ray.

The row is NOT asserted Nash, and Y is neither assumed minimizing nor
actually realized. Native Never is a maximizing response; raised literal
Never remains strictly below the raised cap. This removes actual attainment
as a prerequisite for the finite first-contact normal form, not for its
suffix or the actual-calendar Hessian arguments below. The universal
remaining target is to consume this finite paid contact with its genuine
compact suffix and the same original full-SUM objective.

The [actual minimum contact/support reduction](../exports/ACTUAL_MINIMUM_CONTACT_AND_SUPPORT_REDUCTION.md)
now supplies a complete necessary condition for ACTUAL minima of this
original full-SUM problem. Write rho=t sum theta_i. Choose ONE theta in
the old box before t and before any source. For every sufficiently small
t, an actual all-END minimum cannot have all four finite stopping supports
unbounded while its finite cap-contact dates are bounded. The proof uses
eight late hazards, an exact END-level manifold and its tangent Hessian;
it forces the identity

    (theta_i+rho s_i)Gamma_ij=(theta_j+rho s_j)Gamma_ji,
    s_i=sum_j(Gamma inverse)_ji.

One fixed price chosen in the open box makes this impossible for all small
t. This uses only Gamma invertibility, already universally available at
the SAME native table. No new raw-table genericity, joining-rank or
simultaneous-support hypothesis is needed for this exclusion.

If an original minimum is actual, a finite modification also selects a
minimum with a finite cap contact. The strict floor needed is
mu<min(theta_i)A_Z, supplied by choosing t small. Repeated finite contact-time
descent aligns the earliest contact with the first prescribed stage, which
has at least two positive own atoms. It may be reindexed to date0. Every
owner's ORIGINAL raised debt is positive. Existing four-player quadratic
cap margins and the old solo-first collision ledger are reused; the new
content is this same-table contact alignment and the support/price
obstruction. The modifications preserve each owner's bounded/unbounded
support status and the bounded/unbounded status of its contact dates.

The [compact END-contact dichotomy](../exports/COMPACT_END_SEPARATED_CONTACT_EXCLUSION.md)
removes actual attainment from the source-case partition. Avoid the singleton
zero hyperplanes, select the native table afresh, then fix its produced
cheap recipient weights before t and before any minimum. For EVERY marked
representation of an all-END global minimum, exactly one geometry remains:

| Marked source case | Necessary surviving geometry | Open consumer |
| --- | --- | --- |
| Accumulating interior contacts | Distinct native cap-query locations approach the final finite END c from below | Consume their whole-source interaction; contacts need not be prescribed actions |
| Isolated finite END | A last positive common-mixture atom has its retained interval ending at c; no owner has cofinal finite mass | Consume this last-atom source with its genuine earlier history |

The complete exclusion covers two, three or four cofinal physical owners,
including nonatomic and nonrealized clocks. One cofinal owner already forces
interior contact accumulation. Zero cofinality is exactly the isolated-END
last-atom case. Fixed bounded latent densities compile every comparison into
the SAME actual-tuple carrier, retaining all original N and old cap queries.
Two cofinal owners admit an exact timing direction; three or four are excluded
by the finite LP/two-form/Morse argument. An actual calendar is not an input.
The accepted [late-tail debt bound](../exports/GENERAL_LATE_TAIL_DEBT_AND_END_CAP_MINIMUM_REDUCTION.md),
Theorem A, already excludes a sole cofinal owner under A>0; this older
constraint is reused rather than counted as a new exclusion.

The older [native collision floor](../exports/NATIVE_COLLISION_FLOOR_AND_GLOBAL_MASS_DICHOTOMY.md)
also applies to EVERY old conditional suffix of a native E source with
positive original Never. If its total conditional finite mass beta is
nonzero and less than1/2, its pair-collision mass obeys
C>=c_A beta^2, c_A=(A/(400M))^18/16. Each such suffix therefore contains
one date with two distinct owner atoms each at least c_A beta/3.
These bursts occur cofinally as finite tail mass tends to zero, though
their owner pair may change. Purely nonatomic, singleton-only and
vanishing-relative-collision tails were already excluded by this result.
Dense shared bursts remain open. At original full-SUM raised minima its
separate dichotomy is total finite mass O(t) or a pair-macroscopic burst;
the E-only every-suffix floor is not asserted at positive native debt.

These are disjoint modes of a CHOSEN marked representation, not raw reward
classes or an actual-attainment theorem. A last positive atom does not imply
that the preceding marked history is finite or realized on natural dates. For the additional raw condition that Gamma has no
reciprocal zero pair, EVERY actual all-END local minimum with positive
original Never has a finite cap contact:
otherwise at least two owners persist and their entire singleton block
must be zero. The nongeneric contact selector above does not need that
condition. Nonrealized minima and all stated contact consumers remain open.

The [complete actual bounded-contact exclusion](../exports/ACTUAL_BOUNDED_CONTACT_EXCLUSION.md)
now rules out the ENTIRE bounded-contact case at one fixed produced price
vector. Avoid only the singleton zero hyperplanes, select the table afresh,
then choose the prices BEFORE t and before every minimum. Every ACTUAL
all-END global minimum at all sufficiently small raises has UNBOUNDED
finite cap-contact dates, regardless of its persistent-owner count.

The proof produces one common cone-KKT multiplier using late positive and
one-sided zero controls. The strict inverse column keeps every effective
price close to the chosen price and forbids reciprocal balances. With two
persistent owners an exact timing derivative forces such a balance. With
three or four, the multiplier set is a point or segment; finite LP duality
and a two-quadratic-form alternative produce a normal PSD multiplier,
contradicted by five negative directions against codimension at most4.
No2x2/3x3 minor, constant-rank or simultaneous-support hypothesis remains.
This subsumes the intermediate incidence-size and two-persistent stages;
they are not separate outstanding cases or exports.

Unbounded contacts may be unused replies, including repeated equivalent
late queries, and do not imply infinitely many prescribed atoms or UE.
The universal remaining target is still the finite paid contact with its
genuine compact suffix; actual contact sets and suffix realization are
not replaced by a convenient calendar or equilibrium.

The compact deletion identity in Section21 of the
[method note](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md) additionally excludes
one complete two-active-owner configuration. Fix the native table and theta
with 0<alpha=min_E nu<1. At all sufficiently small rho, no all-END compact
global minimum can have exactly two physically active laws, the other two
literally Never, and every outside native cap contact a payoff-kernel alias of Never. This includes bounded
physical supports, last atoms and nonrealized clocks. Four legal Never-mixing
directions produce one common contact dual; exact deletion gives F=rho N,
nu=N^2, contradicting the fixed-table alpha envelope. A surviving such two-active source therefore needs a genuinely different
outside response kernel on a positive-probability event. Equal expected
response values alone do not make kernel aliases. Those genuine outside
contacts and alpha=1 remain open; physical inactivity alone is insufficient.

The [oriented-pair dispersion theorem](../exports/ORIENTED_PAIR_UNIFORM_THREE_OWNER_DISPERSION.md)
gives a quantitative restriction under a finite raw pair test. Suppose every
off-diagonal Gamma entry is nonzero, and each unordered pair has a direction
with Gamma_ij(Gamma_ij-J_ij)>0. At A>0 there is an explicit fixed-table c>0
such that EVERY actual profile and its original augmented closure satisfy

    D+beta epsilon>=c beta^2,
    beta=sum_i(1-N_i), epsilon=f_(3)+f_(4).

Thus every nontrivial native E point has at least three finite masses each
at least c beta/2. At original raised full-SUM minima, either beta=O(t)
or the third mass is at least c beta/4. The literal fixed13 family below
satisfies every pair test at A>0, without any perturbation of its31 free
rewards. This quantitative literal statement does not follow from the older
dispersion packet's row-distinctness hypotheses. It excludes concentration
near a one-/two-owner mass face, including dispersed three-cofinal tails
whose third mass becomes negligible. It does not close a raw UE game class
or assert a common three-owner atom.

Section24 of the method note unifies this argument with the older geometric
pair proof and consumes the intervening ratio-one boundary. Write
r_i=J_ij/Gamma_ij and r_j=J_ji/Gamma_ji for a pair. The same dispersion
conclusion holds if all off-diagonal Gamma entries are nonzero and no
unordered pair has equal ratios r_i=r_j>=1. The new boundary proof uses a
macroscopic common atom followed by the ORIGINAL query x+1 and the older
unrestricted every-cut debt bound. Equal viable ratios are exceptions to
THIS dispersion mechanism, not the remaining cases of Fin4 as a whole.
The synthesis reuses the accepted compact geometric-pair lemma; it is not
a second export of that proof. Section27 tests the two outsiders on the
equal-ratio boundary. At alpha=1 a dispersion failure also requires two
strictly opposed outsider inequalities with exactly the same limiting
finite-mass ratio, and total finite mass tending to zero.

Section23 of the method note gives a finite ambient-matrix classification
of proper cofinal support S. Test the linear feasibility problem

    y>=0, supp(y) subset S, sum y=1, Gamma y>=0.

If it is infeasible, every sufficiently late OLD legal query carries a
uniform positive fraction of all remaining finite mass. The entire late
calendar is atomic with a uniform geometric tail bound, and its RESTARTED
conditional suffix has
an actual natural-date realization with full U,B,e and each conditional N
preserved. This gives no actual realization of its earlier compact history
and no minimum property to the suffix. Conversely, vanishing relative atoms
force this ambient face problem to be feasible. A positive inverse COLUMN
alone does not exclude feasibility on every proper face.

The thirteen endpoint zero faces are a conditional refinement of this
program, not thirteen additional universal reward classes. An inherited
endpoint must improve the whole head's constrained obstacle objective,
not just its own debt. The exact objective and observer constraints are
retained in the [actual-minimum note](CODEX_ROOT__ACTUAL_MINIMUM_AND_MIXED_ENDPOINT.md).

## Reward-class work queue

For each mechanism below, admit native Z when there exist a player
permutation pi, a common scale a>0, nonnegative row raises s_i, and its
permitted auxiliary parameters such that its FULL raw premise holds for
r_i(S)=a Z_{pi(i)}(pi(S))+s_i. Use that r's actual reward bound in its tests.
Each theorem concludes A=0 for the native part a pi(Z), which implies A_Z=0.
Let S5 be the union of these five admission predicates:

| Solved predicate | What it adds |
| --- | --- |
| [Supportwise Low/Charge/Orientation](../exports/SUPPORTWISE_NEGATIVE_ORIENTATION_UNIFORM_EQUILIBRIUM.md) | Independent tests on each larger support, with the stated pair and weak-boundary rules |
| [Pair–triple cancellation](../exports/PAIRED_SUPPORT_INDEX_CANCELLATION_UNIFORM_EQUILIBRIUM.md) | Eligible pair–triple bundles with DISTINCT assigned anchor pairs |
| [Shared-anchor rectangle](../exports/SHARED_ANCHOR_RECTANGLE_UNIFORM_EQUILIBRIUM.md) | Joint counting of one pair, both adjacent triples and full support under its capture/axis/edge conditions |
| [Payoff-domain orientation](../exports/PAYOFF_DOMAIN_ORIENTATION_UNIFORM_EQUILIBRIUM.md) | Weak orientation on the relevant hull or first-action neighborhoods, without a same-sign pair premise |
| [Cyclic favorite pairs](../exports/CYCLIC_FAVORITE_PAIRS_UNIFORM_EQUILIBRIUM.md) | Complete displayed family 0<=T<=1/4, using aggregate root replacement beyond those orientation adapters |

These classes overlap and do not form a single inclusion chain. For disjoint
solved cells, assign each table to the FIRST predicate it satisfies in this
order. Let R5 be the complement of S5 in the native domain. R5 is a
conservative residual, not the complement of every result in the repository.
Conditional compilers requiring an unproduced strategy, selector, return or
box do not add a raw solved predicate.

Use the participant-positive graph G_J: ij is an edge exactly when
J_ij>0 and J_ji>0. It has 64 labelled configurations and these eleven shapes:

| Graph shape | Triples with exactly one edge |
| --- | ---: |
| Empty | 0 |
| One edge | 2 |
| Two adjacent edges | 2 |
| Two disjoint edges | 4 |
| Triangle | 3 |
| Three-edge star | 0 |
| Four-vertex path | 2 |
| Four-cycle | 0 |
| Triangle with a pendant edge | 1 |
| K4 minus one edge | 0 |
| K4 | 0 |

No whole graph shape is marked solved by this table. Triple, grand-coalition
and passive rewards remain free. Refine each edge by the directed signs of
(L_ij,L_ji); retain labels or minimize the adjacency/sign string over player
permutations. This is the participant graph, not the singleton matrix graph.

On generic R5, exclude every off-diagonal J_ij=0 and L_ij=0, i!=j,
before selecting sources. Let
T_req be the triples failing ALL of Low, Charge and Orientation in the
pair–triple theorem, applied to r=Z. Let E_A be the pairs admitting its FULL
(F1)–(F3) certificate for triple A, with all permitted ordered roles and
lambda. The following FIRST-failure arms are disjoint and exhaustive:

| Arm | Definition, after all previous arms fail | Universal target |
| --- | --- | --- |
| `R_O` | Some edge has L_ij L_ji<0 | A_Z=0 throughout this residual arm |
| `R_F` | Full support fails all three Low/Charge/Orientation tests | Same |
| `R_T` | Some A in T_req has E_A empty | Same |
| `R_S` | All required triples have an eligible anchor, but two request the same pair | Same |

Why exhaustive: outside `R_O`, every positive pair has strictly positive
joining product. Outside `R_F`, full support has its independent test.
(F1) makes an eligible anchor the UNIQUE edge inside its triple, so each
required triple has at most one eligible anchor. Outside `R_T` and `R_S`,
the assignment is injective; the paired-support theorem gives A_Z=0,
contradicting membership in R5. Only two triples can contain a fixed pair.
Thus a general matching search reduces to unsupported triples or one shared
anchor. The eligibility counts above do not verify (F2)–(F3).

For literal tables add the boundary stratum where some off-diagonal J_ij or
L_ij is zero.
Either prove it directly, or prove all generic arms and invoke the established
density/continuity argument. Each arm still contains arbitrary magnitudes,
larger-coalition rewards and source geometry. These are four research targets,
not four nearly finished lemmas. They can be intersected with `N0/N-/Nb`;
no independence or nonemptiness of the intersections is asserted.

The entire `R_S` arm has a sharper restriction. If012 and023 share anchor02,
their(F1) certificates force T1=Z1(012)>0, T3=Z3(023)>0 and both directed
participant entries on01,03,12,23 nonpositive. Only the single-edge and
matching graphs remain. Full Low fails at large anchor odds and small
central odds; full Charge fails because its middle coefficient at02 is
T1+T3>0. Thus full **Orientation is the only remaining full-support gate**
on this arm. Under A_Z>0, both anchors must additionally receive positive
joining pressure from a central owner; otherwise pure anchor Quit is
absorbing Nash. The [complete proof and exact index countermodel](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md)
also show why both triple certificates plus full Orientation cannot alone
give a nonpositive joint bundle index. The single-edge shape also admits an
exact three-root all-bad boxed countermodel, with no full root, under all
these raw gates. That game too is
already hull-covered, and its bad annotation lies outside the reward hull.
Thus both shapes need actual source geometry or further global input; neither
can be closed by those raw gates alone. No entire `R_S` closure is inferred.

### Uniform equilibrium when positive Quit offers have bounded total

A new existence criterion compares two quantities at the same original table. Suppose every nonempty native exit has total reward at least $h>0$. On every nonblank product row where all active players have strictly positive immediate Quit offers, require all four to be active and the total of their offers to be at most $h$. In addition, each triple must have a player who strictly prefers joining either of the other two at their singleton exit. Then the game has a uniform-equilibrium payoff for every signed choice of its four own singleton levels. At a hypothetical positive-gap source the three losing rows would raise the sum of continuation payoffs strictly above $h$. Their first significant date could never have that sum of Quit offers. The triple condition excludes the remaining partially zero continuation. [Raw theorem and proof](../exports/UNIFORM_EQUILIBRIUM_FROM_A_BOUND_ON_POSITIVE_QUIT_OFFERS.md)

An explicit cyclic table and an open neighborhood satisfy the criterion while admitting rows at which **every** player has a positive Quit offer. The proof checks failure of the earlier product-low, weighted upper-ledger, and both payoff-domain orientation tests. At the cyclic center with unit own levels every stationary profile has regret bounded away from zero, and no opening with a sure quitter is Nash under any bounded feasible continuation. Even four identical time-dependent private clocks have a positive regret floor at this symmetric table. An equilibrium must therefore use the calendar differently for different players. [Exact table, separation and symmetry proof](../exports/UNIFORM_EQUILIBRIUM_FROM_A_BOUND_ON_POSITIVE_QUIT_OFFERS.md)

The same cyclic family gives a quantitative limit on private calendars. At fixed $L≥10^{14}$, the probability of two or more players quitting first together lies asymptotically between $10^{-4}/L$ and $3078/L$ as regret tends to zero. At $L=10^{14}$, more than sixteen billion distinct dates are necessary to carry half the first exits, and at least 1,584 dates are necessary to carry half the joint exits. For large $L$, periods up to $cL$ have a positive regret floor for some absolute $c>0$. The period bound counts positions in a repeating calendar; the date bound also applies to nonperiodic play. [Proofs and quantifiers](CODEX_ROOT__CALENDAR_COMPLEXITY_ON_THE_CYCLIC_WELFARE_FAMILY.md)

The opening can now be tested one support at a time. For a designated absorbing player, compare the realized first exit with the outcome after each losing player individually switches to Never, using the same sampled clocks. The differences give a corrected lower bound on any weighted sum of the continuation payoffs at the native minimum. Each possible set of players with positive opening hazards may use its own weights, including negative weights, and its own upper threshold. On an explicit open family, players 0, 1 and 2 can all have positive Quit offers while 3 waits, and elsewhere all four offers can be positive. Different inequalities exclude these two openings at a purported minimum, proving uniform equilibrium for every signed choice of own levels. The grand reward in all four rows can be arbitrarily negative. [Support-specific deletion theorem](../revisit/UNIFORM_EQUILIBRIUM_FROM_DELETING_LOSING_CLOCKS.md)

On the generic native frontier, the same support tests suffice without the theorem’s elementary triple joining condition. Suppose the native absorbing regret infimum $A>0$. Perturb each nonsingleton participant reward down by less than $\eta$, choosing generic pair joining increments and three-player determinants. Every positive active offer on the perturbed table was positive on the original support. Every support’s upper expression changes by at most $\eta\|w\|_1$, since taking the positive part is 1-Lipschitz. The finite lower tests change by $O(\eta)$ and the new absorbing infimum is at least $A-8\eta$. The generic finite-block argument gives positive or zero caps there. The surplus for each functional in the deletion proof is at least $(A-8\eta)(\sum c_jw_j)/(\sum c_j)$, which exceeds both errors for small enough $\eta$, including for the functional excluding the zero caps. This gives the same contradiction and proves the original-table conclusion. This extension uses the earlier ordinary-mathematics finite-block proof. [Generic cap dichotomy](CODEX_SOURCE_GATE__GIFTED_CAP_POSITIVE_OR_ZERO.md) · [Deletion proof](../revisit/UNIFORM_EQUILIBRIUM_FROM_DELETING_LOSING_CLOCKS.md)

### Uniform equilibrium from a pair at the positive minimum

A second sufficient condition uses two players with positive joining increments toward one another. A regular mixed one-date equilibrium at continuation zero gives positive probability of an exit. The triple sign conditions then force a hypothetical positive-gap table's least-Never equilibrium payoff to be strictly positive in every coordinate. At that particular payoff the two players can be made indifferent by choosing each other's quitting odds. If the other two prefer to wait throughout the stated payoff region, prefixing the pair strictly improves the minimum. The theorem produces a uniform-equilibrium payoff for arbitrary signed own levels. [Raw reward test and proof](../exports/UNIFORM_EQUILIBRIUM_FROM_A_PAIR_AT_THE_POSITIVE_MINIMUM.md)

The rational example falls outside the bounded-total positive-offer test above because two active owners can both receive positive Quit offers. It also escapes every stationary equilibrium, every sure opening and all three calendars alternating two fixed disjoint pairs. With own levels ten it has an explicit period-two equilibrium. Player 0 quits with probability about 0.45681 on the first date of each period. On the second, players 1, 2 and 3 quit independently with probabilities about 0.22188, 0.24501 and 0.34746. The four comparisons on dates when a player is asked to wait are strict. The sole/triple construction and the general positive-minimum proof both persist on an open neighborhood. [Period-two construction](../exports/UNIFORM_EQUILIBRIUM_FROM_A_PAIR_AT_THE_POSITIVE_MINIMUM.md#an-explicit-equilibrium-on-the-displayed-table) · [Exact arithmetic](../experiments/CODEX_ROOT__POSITIVE_PAIR_EQUILIBRIUM.py)

### A quadratic invariant that forces absorption

A third existence proof follows successive one-date Nash payoffs backwards. Its reference singleton matrix is symmetric, positive on two disjoint pairs and negative between the pairs, with strictly positive inverse. In the reference exit rule one player takes priority over its mate when both quit. The other pair cancels when both quit. A quadratic function of the continuation payoff controls every Nash row. Throughout the backward construction at least one continuation coordinate stays strictly negative. Immediate solo Quit pays zero, so each new row must have an exit probability bounded away from zero. The probability of surviving the whole block decays geometrically. Taking limits date by date gives an exact absorbing equilibrium on the centered table. A two-date punishment also yields a fixed uniform-equilibrium payoff for every signed choice of own levels on an open neighborhood. More general reward columns can be checked by a finite system of real polynomial inequalities. [Reference rule, invariant and absorbing repair](../exports/UNIFORM_EQUILIBRIUM_FROM_A_QUADRATIC_INVARIANT_ON_CONTINUATION_PAYOFFS.md)

In a subfamily, stationary profiles have a positive regret floor on the unit raise, every sure opening fails, and the singleton switch graph has no edges. One positively paid pair has joining increments of opposite signs. This violates the earlier orientation tests even in the projected reward hull, and every proper-pair test requiring two positive increments fails under all label choices. The matched pairs also fail the bounded-total positive-offer theorem's support requirement. The version in which both pairs cancel was already covered by payoff-domain orientation. The priority choice changes that comparison. On this subfamily the same exact calendar works for every signed choice of own levels. Every unilateral replacement still faces rivals who absorb, with an exponentially decaying survival bound. [Calibration and overlap tests](../exports/UNIFORM_EQUILIBRIUM_FROM_A_QUADRATIC_INVARIANT_ON_CONTINUATION_PAYOFFS.md#a-calibration-beyond-stationary-and-continuous-singleton-profiles)

For every prescribed symmetric or positively symmetrizable $R_0$ singleton matrix, including singular ones, a priority rule gives a full-dimensional neighborhood of completions with signed UE. It also admits asymmetric matrices with the stated finite quadratic test. The proof tracks singleton weights and payoff error separately, so it needs no inverse. At each symmetric reference the hostile-pair sure equilibrium is elementary. The additional conclusion is stability under independent perturbations and, under strict hostile joining comparisons, geometric absorption after any unilateral replacement. [Prescribed singleton matrices](CODEX_ROOT__PHYSICAL_DATE_MOMENTS_AND_RATE_CUTOFFS.md#a-prescribed-singleton-matrix-and-a-neighborhood-of-priority-completions)

### A specific inverse column and an equilibrium using arbitrarily long periods

Consider singleton comparisons with the following strict signs in some
labeling, with each nonzero magnitude independent.

    0 - - +
    - 0 - +
    + + 0 -
    + - + 0

Every counterexample on this pattern would require a positive determinant
and a strictly positive **player-2 column** of the inverse. At large
positive player-2 offsets, the only competing proper support is 123.
Whenever that support survives, a three-player cycle is profitable
enough to keep player 0 quiet. This settles that branch for arbitrary
coalition rewards.

On the full-support branch the two solo phases and a limiting sequence
of 01 phases give a uniform payoff under the stated pair and outsider
inequalities. This includes every singleton magnitude for the additive
tables in which joining multiplies a player's passive singleton sum by
a common negative number. The theorem also permits different row factors.
An open set of original tables in all sixty coordinates has a uniform
payoff, has no exact terminal Nash profile, and has a positive regret
gap for each fixed upper bound on the period of the live hazards.
The positive gaps may depend on the period bound. The proof realizes the
target by actual finite-period profiles as accuracy improves.
[Sign-pattern theorem and exact-equilibrium separation](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)

### All proportional additive four-player games

Every real hollow singleton matrix, every common factor u>0 and every vector
of signed own levels now have a uniform-equilibrium payoff when an outsider
receives its singleton sum and a quitter receives minus u times that sum
in native coordinates. There is no sign or magnitude restriction. Thus
every set of prescribed singleton rewards has such a solved completion.
The no-mutually-positive branch uses the
[interleaved feeder return](../revisit/INTERLEAVED_PAIR_RETURN_WITHOUT_MUTUALLY_POSITIVE_SINGLETONS.md).
On the other sign patterns a matching calculation and elementary
exclusions leave thirteen cases. Eleven have the same specified positive
inverse column, which yields a stationary profile or a continuation return.
The other two give UE for arbitrary higher rewards. The matching test
also gives a new finite restriction at **each** of the three pairings of
any unrestricted counterexample, stated in (1) of the full theorem.
[All proportional additive games and raw matching test](../revisit/ALL_PROPORTIONAL_ADDITIVE_FOUR_PLAYER_UNIFORM_EQUILIBRIUM.md)

There is a limit to transferring this class proof to other completions
of the same singleton rewards. For a row with nonzero singleton comparisons
of both signs, retaining all additive best deadlines against all absorbing
opponent calendars forces the entire normalized raw row to be additive.
Eleven comparisons suffice to bound its distance from that row in terms
of the transfer error. The comparison concerns all calendars. A proof for
selected equilibrium calendars can exploit their particular stopping laws.
[Best-reply transfer and its quantitative bound](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#30-which-raw-rows-preserve-all-best-replies-of-an-additive-completion)

A stronger obstruction holds on an open set of singleton matrices
containing the exact period-two example above. For every fixed completion
with some positive own level there are epsilon,eta>0 for which each
epsilon-terminal Nash profile has a finite date where some player's
first opponent exit has probability at least eta. In particular, no
sequence of strategies works across every completion of those singletons.
A diffuse limit would require a continuous path of nonnegative
continuation payoffs. The signed principal-block tests leave that path
with one eventual active owner, whose column has a negative entry.
[Atom necessity and the proof excluding a common sequence](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#31-an-open-singleton-region-where-every-near-equilibrium-needs-an-atom)

The player-2 column test also holds with unrestricted higher rewards on a
larger singleton-sign region. It requires 01 to be mutually negative,
both 0 and 1 to favor 3, 2 to disfavor 3 while 3 favors 2, and a negative
comparison on each of the pairs 02 and 12. Every counterexample there
must have positive determinant and four strictly positive entries in
column 2 of the adjugate. Each failed inequality settles the entire
corresponding set of higher rewards.
[Unrestricted-reward test, section 29](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#29-a-named-inverse-column-for-unrestricted-higher-rewards)

### Two unrestricted recipient rows

Two recipients may have arbitrary values on all fifteen absorbing coalitions
apiece. For an ordered assignment of the other two recipients to alternating
dates, each of those rows must satisfy one polynomial implication. For the
first assigned recipient, joining must also pay at least as much as waiting
on the three nonempty subsets of the free pair. The two unrestricted players
can act on both dates. A counterexample must fail this test under every
assignment. In particular, if two proportional additive rows both value
each of the two free singleton quitters nonpositively, arbitrary signed
own levels and all thirty entries of the free rows are covered. At the
explicit hard matrix there is a nonproportional table where stationary
sequences, sure-quitter punishment heads and all three period-two schedules
with disjoint pairs fail, yet this theorem gives a uniform payoff.
[Two unrestricted recipients and the separating table](../revisit/TWO_UNRESTRICTED_RECIPIENTS_UNIFORM_EQUILIBRIUM.md)

A stationary construction also leaves two complete recipient rows free.
Choose the other two players with nonzero singleton comparisons towards
each other. In each of their rows change seven participating receipts
in a specified direction, using one positive parameter per row. At
sufficiently large independent parameters the game has a stationary
equilibrium for every choice of the free rows, including their singleton
and own levels. Each threshold depends only on its controlled row.
The change raises some joining receipts and lowers others, so it applies
to directions distinct from changing a grand reward alone. At a fixed
finite input the proof supplies a sufficient test on two intervals of
quitting probabilities. Choosing a pair in W19 gives examples outside the
older alternating-date test.
[Two free rows at an interior pair equilibrium](ASTRA_ORDERED_DEBT__TWO_ARBITRARY_RECIPIENTS_AT_INTERIOR_MATE_HAZARDS.md) ·
[Independent review and comparison](../feedback/ASTRA_ORDERED_DEBT__TWO_ARBITRARY_RECIPIENTS_AT_INTERIOR_MATE_HAZARDS__BY_ASTRA_RECURRENT_ENTRY.md)

For each hard W9 singleton matrix, fix any original table and give each
recipient one independent real parameter. Its direction changes seven
participating receipts and leaves all passive receipts fixed. Every finite
parameter vector outside a bounded subset of this four-dimensional plane
gives the original game a uniform-equilibrium payoff. The bound may depend
on the table. The bounded region, including the original table at zero,
still needs a general argument. For two recipients from different favorite
pairs the two-parameter version needs only six participating pair receipts.
[Four signed W9 directions and the six-receipt variant](ASTRA_ORDERED_DEBT__TWO_ARBITRARY_RECIPIENTS_AT_INTERIOR_MATE_HAZARDS.md#every-finite-price-outside-a-bounded-set-in-four-signed-w9-directions) ·
[Independent W9 review](../feedback/ASTRA_ORDERED_DEBT__TWO_ARBITRARY_RECIPIENTS_AT_INTERIOR_MATE_HAZARDS__BY_ASTRA_RECURRENT_ENTRY.md)

Can the same calendar work at every sufficiently large price and hence at
zero? With equal sufficiently large direction constants and at least one
positive own singleton payoff, this is possible at every accuracy exactly
when all four rows are indifferent at a particular common stationary quitting
probability. These are four independent affine equalities on the original
table. Away from those equalities the exterior theorem still supplies a
calendar at each price, but using it to reach zero requires controlling how
the calendar changes with the prices.
[Common-calendar criterion](ASTRA_NEUTRAL_DATES__ONE_PRIVATE_CALENDAR_ACROSS_THE_FOUR_W9_PRICES.md) ·
[Independent review](../feedback/ASTRA_NEUTRAL_DATES__ONE_PRIVATE_CALENDAR_ACROSS_THE_FOUR_W9_PRICES__BY_ASTRA_COALITION_MASS.md)

#### Compact core surface at a fixed singleton matrix

At a hard singleton matrix, this theorem frees all 22 higher receipts of
two leaves and allows arbitrary signed own levels. It fixes the singleton
differences. The designated core is a mutually positive singleton pair.
In printed labels it is `13` in W2 and W7, `03` in W4 and W20, `12` in
W10, and either `03` or `12` in W9. Use the [label correspondence](#identifying-the-same-class-across-files)
before applying a condition to a player's row.

Order the pair so that the first core owner gains from joining every rival
singleton and the second loses from joining every rival singleton. Fix
both joining directions. It suffices for the first scale to reach a
threshold depending on the singleton matrix and directions. The second
scale can be any positive number. For the eight centered core passive
receipts on rival pairs and triples, the theorem gives normalized windows
and an extension to one-sided unbounded prices. The two leaf rows are chosen
after the threshold, with no restriction on their higher receipts. There
is also an all-scale criterion with one negative joining increment against
the leaf pair, an explicit magnitude comparison, and eight one-sided
passive conditions. These are sufficient regions within the strict words
they meet. The full statement gives the Schur complement conditions for
use outside the printed labels.
[Large-scale hypotheses and label table](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md#six-ordinal-joining-comparisons-all-hard-w9-magnitudes-and-one-large-core-row)
· [One-sided windows](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md#unbounded-favorable-passive-prices-in-both-core-rows)
· [All-scale criterion](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md#an-all-scale-core-with-a-negative-leaf-pair-increment)
· [Independent proof and no-sure example](../feedback/FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE__BY_FIN4_ORIGINAL_SOURCE.md)
· [Printed-core and word census](../experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py).

An all-scale refinement leaves a single passive receipt to bound when
the second owner always loses from joining, and the first gains from
joining that owner or either leaf alone. Its threshold is independent
of both leaves' higher rewards. [One-price theorem and scope](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md)
· [Independent review](../feedback/FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE__BY_FIN4_ORIGINAL_SOURCE.md).

### One recipient with 45 other entries unrestricted

Write P for a player's native expected payoff on waiting at an opening,
Q for its forced Quit offer, H for opponent survival and B=P-(1-H)Q.
If one row satisfies P>0 implies Q>=P on all independent opponent
hazards, the game has a uniform-equilibrium payoff for every completion
of the other three rows. Seven coalition inequalities or seven weighted
corner inequalities are finite sufficient tests. Both can be strict
inclusion tests, as the exact examples show. The proof permits arbitrary
signed own payoffs.

A counterexample must pass **both** of the following obstructions for
**every** recipient. First, a connected component of {P>0,B>0} whose
closure reaches zero must contain a point where Q<P. Second, for every
d strictly between zero and one there must be independent opponent
hazards with H=d and B>0. In particular the seven weighted inequalities
must fail for every scalar c>=1 in all four rows. These are additional
necessary tests on the original table. The earlier two-row and cyclic
tests still apply when all four rows fail.
[One-recipient theorem and strict comparisons](../revisit/ONE_RECIPIENT_JOINING_PAYOFF_UNIFORM_EQUILIBRIUM.md)

### Subdivisions of a three-player cycle with a fourth observer

For a contracting three-player singleton cycle, the three phase tests in
the linked theorem are necessary and sufficient for dividing its phases
into dates at arbitrarily small regret. The fourth player may value part
of a phase negatively. A date with a sufficiently large probability of
the scheduled player's exit can still deter that player from joining.
The bounds depend only on singleton payoffs and joining payoffs on pairs.
Every possible counterexample must fail these tests on every eligible
oriented triple. One explicit table fails every assignment in the
two-unrestricted-row test above and all four passive triple inverse
tests. Its fixed payoff is (1,2,1,1/2), and the number of dates per
cycle needed for this construction grows as log(1/epsilon).
[Cyclic triple subdivision theorem and exact example](../revisit/CYCLIC_TRIPLE_PHASE_SUBDIVISION_UNIFORM_EQUILIBRIUM.md)

### A complete test for continuous singleton paths on every matrix

For every real hollow four-player singleton matrix, first test for a
nonzero homogeneous complementary vector. If that fails, a measurable
continuous singleton path exists exactly when a geometric triangle or
quadrilateral of distinct players passes the phase inequalities. A
successful test gives a fixed original uniform payoff for every completion
of the higher rewards and arbitrary signed own levels. The homogeneous
case uses the checked non-R0 theorem. The cycle case supplies the hazards,
payoffs and opponent-divergence fields of the checked singleton cycle
compiler. The proof covers zero entries, including trajectories that
move along an edge where two continuation values vanish.
[All-matrix path test](../exports/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md)

With no zero off-diagonal entries, sign pruning leaves at most two
triangles and one quadrilateral. Their scale equations have respective
degrees one and two, giving at most four real scale factors to test
before linear payoff feasibility. At zero entries the full polynomial
test still applies. The [rational-input checker](../experiments/FIN4_SINGLETON_PATH_DECISION.py)
reads a hollow four-by-four JSON matrix, from standard input or a file,
and emits an exact constant or cyclic witness when one exists. It uses
Python and `z3-solver`. For a case where the only eligible cycle uses
a zero comparison, run

```sh
echo '[[0,0,-4,8],[8,0,-1,-2],[-2,8,0,-1],[-1,-2,8,0]]' | python math/experiments/FIN4_SINGLETON_PATH_DECISION.py
```

The cycle is 0123, its scale is 1/16 and its first-tour masses are
(1/2,1/4,1/8,1/16). During the second phase two continuation values
are zero. Its two opposite chords are mutually negative, so no
triangle passes even the sign test.

Failure of the test excludes aperiodic measurable singleton paths as
well. With at least one positive own level, any sufficiently accurate
profile then needs a physical date with positive, uniformly bounded-below
first-exit probability. If J_ij≥0 whenever Γ_ij<0, the first exit on
such a date must have uniformly positive probability of being
simultaneous. The rowwise security condition μ_i≥s_i implies this raw
pair test in its row, by facing a sure singleton opponent j. The two
conclusions have different scopes. The six-date diamond below has an
exact solo equilibrium even though its continuous path test fails.
[Generic finite path classification](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md)

There is a shorter sign map for the generic singleton matrix of a
possible counterexample. A directed Hamiltonian cycle is already
excluded. If neither opposite chord is mutually negative, apply the
[no-mutually-negative-pair theorem](../exports/NO_MUTUALLY_NEGATIVE_SINGLETON_PAIR_UNIFORM_EQUILIBRIUM.md).
With exactly one such chord apply the
[negative-chord theorem](../exports/NEGATIVE_CHORD_HAMILTONIAN_UNIFORM_EQUILIBRIUM.md).
With two, each row has only one positive supplier, and each supplier is
needed for the standard Q problem at any strictly positive target y.
Its solution is full, Γx=y. Hence Γ is onto and Γ inverse is
nonnegative by taking limits of positive targets along coordinate rays. Permute columns by the Hamiltonian four-cycle to place the positive suppliers on the diagonal of a matrix $A$. Its inverse is nonnegative. For $v=A^{-1}\mathbf 1$ each $v_i>0$, since its diagonal contribution must cover 1 and the off-diagonal contributions are nonpositive. Thus $A\operatorname{diag}(v)$ is strictly diagonally dominant with positive diagonal. Reducing the off-diagonal entries to zero preserves invertibility, so $\det A>0$. The four-cycle is odd and $\det\Gamma<0$. These two hypotheses together invoke the [nonnegative-inverse criterion](../../UniformEquilibrium/Quitting/Classification/LCP/NonnegativeInverseCriterion.lean).

Thus a generic candidate has an acyclic mixed-sign graph, exactly one
directed triangle, or two directed triangles sharing an arc. In the
last case the remaining two players are mutually negative. Indeed any
orientation of their pair would give a Hamiltonian cycle, while a
mutually positive pair would leave no mutually negative pair at all.
This gives the diamond topology. Every triangle present must fail its
continuous feasibility test. These alternatives concern only singleton
data. The simultaneous rewards still determine whether the game has a
uniform equilibrium.

### The 21 remaining strict singleton sign classes

Of the 4,096 ways to sign the twelve off-diagonal singleton comparisons, **435 labeled patterns in 21 classes up to relabeling** survive the matrix and continuous-path tests. Every table with a strict sign pattern outside this list has a uniform-equilibrium payoff, for arbitrary higher-coalition rewards and arbitrary signed own levels. A positive gap at a zero comparison would persist under small perturbations, so these same 21 classes suffice for the full conjecture. The earlier reciprocal-pair, normal-core and directed-cycle exclusions account for most of the count. After those filters and the positive-inverse-column test, 29 classes remain. The index at a positive inverse column eliminates seven of them. The last elimination forces a feasible triangle, including its fourth player's payoff comparisons. Two of these eight eliminations already had arbitrary-completion proofs in the [proportional-additive paper](../revisit/ALL_PROPORTIONAL_ADDITIVE_FOUR_PLAYER_UNIFORM_EQUILIBRIUM.md#the-two-direct-singleton-exclusions). Each of the 21 survivors has a matrix of integers between $-4$ and $4$ that passes the positive-determinant, positive-inverse-column and degree-one tests and has no continuous singleton path. These matrices certify the limits of those specific tests. Each of the 21 matrices also has a solved completion at which every sufficiently accurate equilibrium must allow simultaneous quitting with positive probability at a single date. Existence for overlapping classes of higher-coalition completions is recorded below. [List, proof and precise matrix hypotheses](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Exact integer and rational checker](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

Four or more tied off-diagonal singleton comparisons, or even two in the same recipient row, suffice for UE for every choice of higher rewards. With one, two or three ties the strict-refinement screen leaves respectively 46, 39 and 10 classes up to relabeling. Each has a small integer matrix passing the degree and inverse-column tests and failing the entire continuous singleton-path test directly on the boundary. The distance to the union of the solved sign cones also gives a quantitative upper bound on unrestricted terminal regret on every original table. [Boundary counts and distance formula](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#games-with-tied-singleton-payoffs)

These 21 sign classes give **two reduced families**. In twenty classes one can choose a singleton column that is negative for one rival and positive for the other two. Its zero-column translation has exactly one positive own singleton, the chosen player's own reward zero, and two strictly negative own rewards. The remaining class is the positive matching with all eight crossed comparisons negative. A race among three players there gives a translated game with the same maximal gap, one positive own reward, two zero and one negative. Thus in either family just one player can gain by waiting until after every finite date in a truncated timing game instead of choosing Never. One solved example in the first family still requires all fifteen first-quitter coalitions to have positive probability on the same date. It rules out simply deleting the player whose singleton column is zero. [Two reduced families, unrestricted target sets and the example](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md#two-families-with-one-positive-own-singleton)

### When a simultaneous quit is necessary

For each player assume either a nonnegative own quitting reward or a
distinct opponent whose singleton gives that player at most its own reward.
This covers all nonnegative own levels and every full-normal-core table.
A limiting payoff is achievable with regret and simultaneous first-exit
probability both tending to zero exactly when a sequence with at most one
possible quitter at every date achieves it. This includes dates that only a
deviator can reach. Hence the set of such payoffs is fixed by the four own
levels, twelve singleton comparisons and twelve joining entries. All other
32 rewards may vary together arbitrarily. A signed example gives zero
on-path collisions but solo regret at least 1/3 when a row lacks the
required blocker. [General reduction](../revisit/VANISHING_COLLISIONS_AND_SOLO_CALENDARS.md)

For another full sign class the vanishing-collision problem now has a finite decision on every raw table. Partition the owners into two pairs. A solo quit must hurt both owners of the other pair in centered units, and a player must earn strictly positive centered reward when joining its own mate. The matched singleton entries may have any sign; all 32 remaining payoffs are arbitrary. A singleton interval, a nonnegative singleton nullvector, or a four-date cycle in one of just two orientations exhausts existence when some original own level is positive. If all tests fail, every sufficiently accurate profile needs a fixed positive simultaneous first-exit probability on one physical date. This last outcome leaves unrestricted UE open. [Complete tests and target sets](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md)

The same proof computes all limiting vanishing-collision payoffs in this class. Without a simplex nullvector the cyclic targets form at most eight polygons, each with at most six vertices. Some of their interiors can only be realized by nonperiodic solo play. With a simplex nullvector the cyclic limits consist of the origin and at most four triangles. Eligible singleton columns or segments must be added on the two respective branches, then the original own levels are restored. A separate graph with at most 24 vertices gives a finite test for the stated diagonally symmetrizable matrices even outside this matching sign class. [Exit masses, singular boundary and nonperiodic example](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md#computing-every-target-on-the-crossed-four-cycle)

For the directed four-cycle with singleton payoffs 3 to the mate and −1 across pairs, the earlier four-date construction already supplied the golden-ratio hazards. The converse identifies the exact dividing value $(3+\sqrt5)/2$ for joining one mate. The dividing value varies analytically in the singleton data on a neighborhood in all other 23 singleton and joining coordinates. With completed rewards bounded, increasing that entry by $\delta$ forces maximum regret plus the largest one-date collision probability to be at least a constant times $\delta$. On the positive-slope joint branch an exact equilibrium attains the same order in collisions. [Earlier sufficient schedule](../exports/FOUR_SINGLETON_PHASE_UNIFORM_EQUILIBRIUM.md) · [Exact converse](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md#a-sharp-threshold-in-twelve-independent-singleton-coordinates) · [Sharp rate](CODEX_ROOT__PHYSICAL_DATE_MOMENTS_AND_RATE_CUTOFFS.md#the-cost-in-simultaneous-exits-just-above-the-threshold)

At the point where all four mates are indifferent to joining and the four passive matched-pair rewards vanish, a local Brouwer degree of $-3$ gives an exact four-date equilibrium under every sufficiently small perturbation of the original table. The other 28 higher rewards can have arbitrary finite values at the center. Four of them can affect the neighborhood through quiet players’ triple joining offers. In one cone of perturbations the same game has three distinct equilibrium payoffs. A separate one-joint schedule reaches every value between the golden-ratio boundary and 3 for specified completions, and fails for every completion at or above 3. These are existence results on the simultaneous side; the classification of all higher completions there is open. [Joint constructions and degree](../exports/UNIFORM_EQUILIBRIUM_WHEN_PARTNERS_JOIN_A_FOUR_DATE_QUITTING_CYCLE.md) · [Exact checks](../experiments/CODEX_ROOT__FOUR_DATE_PARTNER_ENTRY.py)

On every singleton matrix with negative crossed entries and a nonnegative vector giving all four recipients strictly positive singleton payoffs, **eight higher rewards can vary independently with either sign**. In row $i$ these are $T_i$, the passive reward when the opposite pair quits, and $R_i$, the reward for joining that pair. Put $K=\max_i(|T_i|,\sqrt{|R_i|})$. Any counterexample in this crossed-sign class must satisfy

$$K\le C_G\max\left(1,\max_{(i,S)\text{ among the other 36}} |Z_i(S)|^{1/(|S|-1)}\right).$$

The positive singleton-payoff direction is necessary on a counterexample. The constants can be chosen uniformly on compact families of the indicated matrices. When the exterior criterion holds, the game has an exact stationary equilibrium with at least three hazards comparable to $1/K$. The earlier four-dimensional theorem fixed the joining rewards or bounded them by a small multiple of $K^2$. They can now set the scale and have arbitrary signs. Bounded higher rewards and competing large rewards remain possible. [Eight-reward theorem](../exports/EIGHT_SIGNED_REWARDS_ON_MATCHED_PAIRS_AND_JOINING_TRIPLES.md) · [Earlier four-passive result](../exports/STATIONARY_EQUILIBRIUM_FOR_DOMINANT_PASSIVE_MATCHED_PAIR_REWARDS.md)

For a fixed pairing these are exactly the singleton matrices with a neighborhood admitting this eight-coordinate construction. At the standard matched matrix, each of the other 36 higher rewards can individually defeat every stationary profile whose hazards tend to zero if added to the unrestricted eight. All these sharpness examples admit uniform equilibrium by weak peeling. The earlier twelve passive examples exclude stationary play at every scale. [Robust converse and all 36 examples](../exports/EIGHT_SIGNED_REWARDS_ON_MATCHED_PAIRS_AND_JOINING_TRIPLES.md) · [Every-scale passive examples](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#four-passive-slots-are-maximal-for-the-matched-stationary-exterior-theorem)

Alternating dates for the two matched pairs give finite-reward results that allow 24 unused nonsingleton entries to vary without any size bound. Under the packet's joining inequalities the construction covers the entire plane of groupwise-constant passive rewards, a one-high-coordinate region with the other three arbitrary, and an independently unbounded negative orthant. At mate reward 3, crossed singleton reward −1 and matched participant reward 8/3, the two spectators of one pair may take independent values in $[-1/2,1/3]$ while the other two spectators receive arbitrary rewards. This last slab needs only the two corresponding triple joining caps. [Regions and exact calendars](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md)

Within the canonical cube $[-1,2/3]^4$, assume the same mate reward 3, crossed singletons −1, matched participant reward 8/3, triple caps and directed allowance $d=1/10$. An exact two-date equilibrium exists when the mean of the two passive rewards in each matched group is at most $-2/3$. An exact four- or six-date equilibrium exists when each matched group has at least one passive reward of $1/3$ or more. Together with the earlier two-observer slabs, these predicates cover at least 57.35% of this four-dimensional cube by volume. The proofs also cover the entire middle cube $[-1/2,2/3]^4$ and both loci where one group's two rewards coincide. All 24 unused higher entries remain unrestricted. The two-date mean theorem admits the explicit heterogeneous singleton and joining bounds in the proof. In this canonical family a remaining table must have unequal rewards within each group, some group with mean above $-2/3$, and a group with both rewards below $1/3$ and at least one below $-1/2$. The tied-pair argument extends to all finite passive heights for sufficiently small directed allowance depending on the table. [Regions, hypotheses and proofs](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md) · [Short-calendar checker](../experiments/SIX_DATE_MATCHED_BOX.py) · [High-observer checker](../experiments/MATCHED_PAIR_UPPER_CONE.py)

The two-date threshold on the split family $T=(-1,-1,t,t)$ occurs at $t=τ$, where $τ$ is about $-0.333198490$. Every game in a full neighborhood of that threshold has an exact periodic private equilibrium. On the side where the proper two-date solutions disappear, a return through two solo dates and a variable number of joint dates closes one periodic block. On this line its least period is asymptotic to $3.70540727/\sqrt{t-τ}$ for the selected calendars. The certified interval includes $τ\le t\le τ+10^{-11}$ and the specific value $t=-203446/610585$. The neighborhood allows independent changes to all twenty rewards used by prescribed play, one-sided changes in twelve joining comparisons, and arbitrary values of the other twenty-four native entries. The size of this neighborhood is existential. In particular, it covers some $t>τ$ outside the earlier pair-mean, tied-pair, two-observer and high-observer regions. [Fold, return and equilibrium proof](../revisit/UNIFORM_EQUILIBRIUM_ACROSS_A_MATCHED_TWO_DATE_FOLD.md) · [Reproducible interval and Sturm checks](../experiments/FOLD_RETURN_CHECK.py)

At the golden-ratio four-owner boundary, a three-dimensional backward return lets a mate enter on some visits and wait on others. Its invariant set gives exact equilibrium on full neighborhoods of a mixed strip of passive rewards, allowing arbitrary finite values of the other 30 higher entries at the center. For some of these neighborhoods and a specified perturbation, arbitrarily long minimum periods occur for exact play with small simultaneous-exit probability. Shorter exact calendars with substantial collisions remain possible. [Controlled entry](../exports/CONTROLLED_PARTNER_ENTRY_ON_A_FOUR_DATE_QUITTING_CYCLE.md) · [Period separation](CODEX_ROOT__LONG_PERIODS_NEAR_A_FOUR_OWNER_ROTATION.md)

There is also an exterior theorem beyond the matching signs. At any generic singleton matrix of positive determinant with strictly positive inverse and a mutually negative pair, one can select a recipient $i$ and two rivals $a,b$ from the matrix alone. The passive reward to $i$ on $\{a,b\}$ and its own reward for joining them may then vary independently with either sign. A sufficiently large $K=\max(|Z_i(\{a,b\})|,\sqrt{|Z_i(\{i,a,b\})|})$ produces an exact stationary equilibrium when the remaining entries satisfy the indicated weighted bounds. A three-owner and a four-owner support give opposite signs at the start of two radial equations. Their highest-degree terms have the same sign, so at least one support crosses. The proof also decides exactly which signs of a single large passive entry admit stationary hazards tending to zero on any generic $R_0$ singleton matrix. The matrix criterion for a single entry can reject a small-hazard branch while other behavior remains possible. [Selected pair and triple, single-entry classification and nonmatching examples](../exports/TWO_SIGNED_REWARDS_FROM_A_SINGLETON_MATRIX.md)

#### The analytic thresholds on the remaining matching matrices

Fix the two negative crossed singleton entries in each row and positive matched joining rewards, in the notation of the matching classification. Assume some nonnegative y satisfies Gy strictly positive componentwise. All yᵢ and every matched singleton entry are strictly positive, by each row's two negative crossed contributions and zero diagonal. Multiplication by the mate permutation turns G into a matrix with positive diagonal which becomes strictly diagonally dominant by a positive column scaling using y, so G is invertible. No simplex kernel is possible. The positive-gap reduction supplies a column $G^{-1}e_t$ that is strictly positive. For sufficiently small $\epsilon>0$, $y=G^{-1}(e_t+\epsilon\mathbf1)$ remains strictly positive and gives $Gy>0$. [Strict inverse-column reduction](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md) The 2D polygon phenomenon in the general matching theorem is absent throughout this part of the domain.

For either orientation let …,p,j,k,l,… be consecutive owners, with l the mate of j, repeated cyclically. For a switch with incumbent j set rₙ to its unconditional complete-run exit mass. The linear switch recurrence from the matching classification gives the scalar equation

    aⱼ rₙ₊₁ = mⱼ rₙ − bⱼ rₙ₋₁,
    aⱼ=−Gₗₖ>0,   bⱼ=−Gₗₚ>0,   mⱼ=Gₗⱼ>0.

Indeed the unnormalized switch payoff in row l starts at bⱼ rₙ₋₁ by the preceding contact and ends at −aⱼrₙ₊₁ by the next contact. Set uₙ=rₙ/yⱼ. This changes the recurrence to uₙ₊₁=Aⱼuₙ−Bⱼuₙ₋₁ with Aⱼ=mⱼyⱼ/(aⱼyₖ), Bⱼ=bⱼyₚ/(aⱼyₖ). Row l of Gy>0 gives Aⱼ>1+Bⱼ. In the coordinates (uₙ,uₙ−uₙ₋₁) each one-step forward transfer is therefore strictly positive, with entries Aⱼ−Bⱼ,Bⱼ in its first row and Aⱼ−Bⱼ−1,Bⱼ in its second. It expands the first coordinate by at least minⱼ(Aⱼ−Bⱼ)>1 in the nonnegative quadrant. Each reverse step has the same property in backwards difference coordinates, since its recurrence coefficients are Aⱼ/Bⱼ and 1/Bⱼ. The Perron eigenvalue of the forward four-step return is strictly greater than one. Applying the same argument to the reverse return supplies a second forward eigenvalue strictly between zero and one. These exhaust the two-dimensional spectrum, are simple and positive, and imply the stable subspace is a ray up to sign. Its positive orientation is given explicitly by the reverse return's positive Perron eigenvector. All its forward phase values uₙ stay strictly positive: every phase lies on a positive backward Perron ray, by cyclic permutation of the backward factors and their strict positivity. The solution defines a positive mass at every date and decays geometrically.

There is consequently exactly one normalized positive tour skeleton on each orientation for every such G, independently of J and of the higher rewards. To compute it take the stable eigenvector in the original r coordinates and rescale to make the full infinite sum one. The four-step multiplier and its eigenvector are real analytic throughout this open domain (normalize one mass to one before the final rescaling), since both eigenvalues are simple everywhere. Define the phase threshold θⱼ=bⱼ rₙ₋₁/rₙ, independent of the turn number. The orientation gives a cyclic equilibrium exactly when Jₚⱼ≤0, Jₖⱼ≤Gₖⱼ, Jₗⱼ≤θⱼ at all four phases, by the already proved compression and guards. The viable return cone is then precisely the stable ray. Thus the entire cyclic target part is at most eight closed segments, obtained by prepending a single initial pulse to the uniquely specified periodic child on each passing orientation. The possible pure singleton targets come from the nonempty singleton intervals as before. If both orientations and all intervals fail, collisions have a positive one-date floor, regardless of the higher completion. These thresholds depend real-analytically on all twelve singleton comparisons throughout this domain. On the matching part of the positive-gap frontier the joint-exit question therefore remains only after two explicit orientations and the four singleton intervals have failed.

On a signed diamond with each joining entry strictly between zero and its
singleton comparison, the positivity of the four coefficients L in the twin
balance equations gives a finite raw decision for this branch. A gap between
the allowable future mass ratios for U and V bounds the number of consecutive
future twin labels needed to recover the present label. This gives a finite
list of periodic words and explicit payoff tests. At rational data the
shortest exact solo period can use nine dates, with the word X,Y,U,X,Y,U,X,Y,V.
[Finite decision and calibration](../revisit/FINITE_SOLO_WORDS_ON_FOUR_PLAYER_DIAMONDS.md)

The [rational diamond checker](../experiments/FIN4_DIAMOND_SOLO_DECISION.py)
implements that decision. It tests one ordered word for each candidate
reduced fraction. For every n≥1 there is an open family with shortest exact
periodic solo word of 3(n+1) distinct-owner runs and a positive regret gap
for shorter periodic solo calendars, even if their runs are subdivided.
This sharp complexity result concerns a particular strategy class.
[Ordering proof and lower-bound family](CODEX_ROOT__ORDERED_DIAMOND_WORDS_AND_UNBOUNDED_SOLO_PERIODS.md)

Another finite raw decision applies when a player has no possible outgoing
change of solo owner in the joining graph and the stated cone kernels are
trivial. A terminal single-owner test or a three-owner cycle with a finite
polygon subdivision test decides vanishing regret and collisions for
arbitrary behavioral profiles. At the signed degree-one example the
shortest permissible subdivision of a required phase grows without bound.
A successful subdivision gives an original uniform payoff for all
completions. Failure forces a positive simultaneous first-exit atom in any
sufficiently accurate profile. [Column deletion and subdivision theorem](../revisit/SINK_COLUMN_AND_SIGNED_PHASE_REFINEMENT.md)

On the symmetric calibration the low-collision test requires both twin
joining factors to lie in [8/9,16/17]. At factor 99/100 every sufficiently
accurate profile needs a date with a game-dependent positive probability
of a simultaneous first quit. A raw three-date theorem applies to two possible sign patterns
on the core pair X,Y. The two twins' six outgoing singleton comparisons
can be any real numbers. The core and four directed joining tests in the
theorem allow nonlinear higher rewards. The R0, degree-one branch has an
exact three-date profile. The existing singleton-matrix disposition
handles the other branch. This includes all asymmetric singleton magnitudes
of the additive diamond, for independent k_X,k_U,k_V in [0,1] and
k_Y in [0,1/2]. The earlier symmetric proof remains available as a shorter
specialization. [Original solo and collision classification](../exports/DIAMOND_SOLO_AND_JOINT_UNIFORM_EQUILIBRIUM.md)
and [raw three-date theorem](../revisit/RAW_TWO_CORE_ORIENTATIONS_UNIFORM_EQUILIBRIUM.md)

There is also a non-diamond singleton matrix with an open set of nonlinear
completions on which three dates give exact equilibrium. Every sufficiently
accurate equilibrium needs positive simultaneous first-exit probability.
Stationary profiles, sure openings, the two-unrestricted-recipient assignments
and the named orientation predicates all fail there.
[Separating example and exact checks](CODEX_ROOT__SEPARATING_TWO_CORE_CALIBRATION.md)

A further three-date theorem removes every sign restriction on the singleton payoffs to the first core player, including a zero reciprocal entry. It gives a sufficient reward-table test using four real weight variables for the two other players and a polynomial comparison of the first core player's joining and waiting offers. On the required degree-one branch the proof constructs an exact calendar. Outside that branch the checked singleton-degree disposition gives existence. Two rational examples escape stationary and sure openings, and one has positive singleton payoffs in both directions between the two other players. These are restrictions on complete reward tables; the singleton signs alone do not imply existence. [Three-date construction and exact examples](../exports/UNRESTRICTED_CORE_SINGLETON_ROW_THREE_DATE_EQUILIBRIUM.md)

A different open class has an exact two-date equilibrium with movers
02 followed by 0123. Every exact two-date equilibrium there uses all
four players on one date and at least two on the other. For sufficiently
small common positive increases to the baseline joining rewards, every
exact equilibrium requires three or more movers arbitrarily late.
The proof bounds the sum of hazards on every intervening stretch of
dates having at most two movers, regardless of its length.
The latter conclusion concerns exact profiles. A universal
constructor for the joint phases in arbitrary games remains open.
[Sharp simultaneous activity](../exports/SHARP_SIMULTANEOUS_ACTIVITY_UNIFORM_EQUILIBRIUM.md)

### Returns at the nonpositive-payoff minimum

Two raw subsets of the opposed-pair branch now have uniform-equilibrium
payoffs, including arbitrary signed own-singleton offsets. At the minimum
over continuations with a nonpositive coordinate, the first test returns
to eligibility using 02 or 23 according to the sign of player 2's payoff.
The second follows the indifference equations at 2 and 3 until 0 mixes or
can stay quiet. Both comparisons strictly lower the original Never product.
The common hypotheses fix the singleton matrix and six participant-pair
entries. The explicit higher-reward inequalities distinguish the solved
subsets. The pointwise return tests also exclude some continuations on
tables outside both subsets. For example, an actual last 023 row supporting
a positive 03 head has Never product 1/8, and a feasible 02 prefix lowers
it to 5/84. An explicit annotation with a unique 03 response shows why the
one-stage payoff guards alone leave other tables open.
[Restricted-minimum return theorem](../exports/OPPOSED_PAIR_RESTRICTED_MINIMUM_RETURN_UNIFORM_EQUILIBRIUM.md)

An actual continuation case of `R_O` has now been removed: the
[opposed-pair source exclusion](../exports/OPPOSED_PAIR_FULL_CAP_SOURCE_EXCLUSION.md)
fixes a hard singleton matrix and thirteen higher entries, leaving31 free.
It excludes an open four-payoff region from ALL full zero-debt closure
points, without assuming positive Never. Two forced genuine heads01 then03
produce an impossible third tail. An exact ray passes two compact
Nash-continuation layers but fails the third, even though one permitted
completion has only bad auxiliary roots there. The exclusion persists
locally under perturbation of all56 native coordinates.

For this table family, a zero-debt source in the sign chamber
u=(-A,-B,C,D), A,B,C,D>0, has a UNIQUE first incoming row:

    q2=0, q3=max(0,(2B-14A-7D)/44),
    q0=(B-q3)/7, q1=A+3q3.

These formulas follow from the immediate-Quit inequalities and active
equalities; a computed row outside the hazard cube excludes the source.
The open-region theorem lies in the01 branch and then forces03.
For unrestricted E sources the013 branch genuinely survives: a permitted
completion has an exact positive-Never013 Nash source. It cannot be removed
by source feasibility alone.

The stronger [negative-source dispatch](../exports/OPPOSED_PAIR_NEGATIVE_SOURCE_DISPATCH.md)
uses the SELECTED negative least-Never source under A_Z>0. Its all-bad root
condition is produced from minimality, rather than assumed at an arbitrary
continuation. It leaves exactly these two negative-source cases. The nonnegative
m-source alternatives are also excluded on this whole family by the
[finite solo/clock comparison](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md), Section11.
Thus every selected source under A_Z>0 is in one of these two chambers:

* u=(-A,-B,C,D), A,B,C,D>0, with B<6(A-D),C>5A+4AD-D. The first actual
  row is uniquely01; the initial013 branch is excluded.
* u=(-A,B,-C,D), A,B,D>0,C>=0, with A<1/4,D>5A/(1-4A),
  B>6(D-A), C<D(1-4A)-5A.

The initial zero1 face is completely excluded by a cofinal moving-date
argument. In the first case a nonlinear charged ledger keeps owner2 positive
through every01/03 pair cut and rules out infinite pair alternation.
The [whole-head triple-entry theorem](../exports/OPPOSED_PAIR_WHOLE_HEAD_TRIPLE_ENTRY.md)
consumes EVERY inherited zero1 exit: it compresses a genuine late singleton
row, varies that row and reconstructs all preceding Nash roots, strictly
lowering the ORIGINAL source's Never. It never gives a tail minimum status.
Consequently the first case must reach013 after finitely many actual cuts.
The bound of five pair cycles belongs only to the hypothetical zero1-ending
head used in that proof. The stronger
[first-triple normal form](../exports/OPPOSED_PAIR_FIRST_TRIPLE_NORMAL_FORM.md)
now classifies the ACTUAL first013: its complete history is exactly
01,013 or01,03,01,013. A negative0 entrance to013 and every longer
preceding alternating head are excluded. This follows from exact suffix
certificates without importing outer all-bad conditions to a tail.

At the genuine tail Y=(V,-E,T,F), E>F>0, if V>=E-F stationary child roots
make the explicit01 replacement's quiet2 comparison automatic under A_Z>0. The
necessary bounds are V<0 for the two-row history and V<3(E-F) for
the four-row history. In the immediate0<=V<E-F sector the original
source bounds force T>0 and one more actual013 row; a full01 replacement
then absorbs ALL three retained rows. Thus the immediate nonnegative-V
mode is completely excluded. No separate quiet2 guard or minimizing-tail
hypothesis is supplied.

The [low nonnegative four-row consumer](../exports/OPPOSED_PAIR_LOW_NONNEGATIVE_FOUR_ROW_EXCLUSION.md)
now also excludes the ENTIRE four-row sector0<=V<E-F, including V=0.
The original global budget forces positive owner2 caps through the actual
word01,03,01,013,013,03,01,013. A complete exact interval classifier then
produces the final ratio needed for a ninth actual013 row. Its full01
replacement strictly reduces Never across ALL NINE old rows, contradicting
the ORIGINAL m. Every bracket, quiet comparison, tail sign and account is
produced; no continuation inherits a minimum or an unproved recurring cone.
The1218-line proof is self-contained, and both whole independent reviews
reproduced all four printed programs, including35087 exact nodes with zero
pending or unresolved boxes. The programs regenerate their certificates;
no coefficient or interval-leaf payload is retained.

The four-row source therefore has V<0 OR E-F<=V<3(E-F). Those sectors and
the negative-V immediate history remain open. This is a complete source-mode
exclusion, not UE for the whole31-free-entry reward family.

There is also an explicit zero2 source cone removed in the
[method note](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md), Section9. In the second
chamber put k=-Z0(02),c=Z3(23). If Z2(02),Z2(23),Z2(023)<0,
k>0, (c<=D OR c<4) and4A/k<D<(62-10k)A/(3k), cofinal pure2 compression
contradicts the ORIGINAL minimum. The strict c<4 branch uses genuine-source
feasibility to protect quiet3 after cumulative compression; it does not add
c=4 unless the old c<=D condition holds. The other zero2 sources and
strict-negative2 sources remain open.

The nonnegative-source exclusion uses exact or diffuse solo comparisons
for every proper zero set, the old two-copy comparison for all-zero payoffs,
and the old expanding clock to produce a genuine negative-payoff source
with Never<1. The clock guarantees m<1 for the ORIGINAL nonpositive-payoff
minimum, rather than substituting a different minimum. The unified raw
criterion needs only a zero-set solo cover and one negative expanding clock;
it therefore applies beyond the fixed higher-entry family. It is credited
as an application of existing producers, with no new UE reward-class claim.

The old stationary mechanism additionally forces Z2(23)>-5 on every
positive-gap table in this family, because otherwise pure3 is absorbing
Nash. Earlier geometric23 boundary examples with reward-10 fail this filter.
That observation earns no extra UE-class credit.

The second chamber has an exhaustive first-row support partition. Put
alpha=-Z0(02), v=-Z2(02), w=-Z2(23), eta=Z3(23). The actual row has
q1=0,q2>0. For C>0 only these three supports remain:

| First support | Necessary active hazards | Immediate genuine-tail information |
| --- | --- | --- |
| 02 | q0=C/v,q2=A/alpha, requiring v,alpha>0 | Y2<0; sign of Y0 is the sign of5-alpha |
| 23 | q2=D/eta,q3=C/w, requiring eta>D and0<w<5 | Y2>0; sign of Y3 is the sign ofeta-4 |
| 023 | Three active Quit equations; eliminating q0,q2 leaves a quadratic in q3, with zero-polynomial cases retained | Passive1 rewards can change the sign of Y1 in one cut; no caseI buffer is inferred |

For C=0, support2 also remains. Supports02,23 require respectively
Z2(02)=0,Z2(23)=0; support023 requires all Z2(02),Z2(23),Z2(023)=0.
These literal coefficient boundaries are retained, not removed by calling
the source generic. This is an exhaustive incoming classification, not a
consumer for those three strict-negative2 modes or their zero boundaries.
Every candidate still needs the full quiet comparisons and actual E access.

For initial23, put c=Z3(23),w=-Z2(23),K=Z1(23). On0<c<4 its genuine
tail has positive2 and negative3, forcing its payoff1 to be nonpositive.
The ORIGINAL source budget then gives the new necessary inequality

    (4+6c)w<c max(6,K+4).

The entire reverse weak-inequality regime is closed; for K<=2 this includes
w>=3c/(2+3c). A separate whole-head consumer handles a zero1 return
Y=(V,0,T,-F), V>=0,T,F>0: it closes that sector if Z0(02)<=-5,
Z0(023)<=Z0(23), and w>=8c/(c+3). It varies the forced actual pure1 row
and reconstructs the original23, lowering ORIGINAL m through every stated
equality boundary. Complete proofs are in the
[method note](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md), Section13. The c=4
face, strict-negative1 reset, and other02/023 branches remain open.

The same method note's Section14 proves a precise obstruction on the
negative-V immediate branch when k=Z0(13)<=0: at the genuine tail its
current013 is the unique child Nash root, and upstream01 is more absorbing
than every competing child root. Two-layer rerooting with owner2 quiet
cannot improve original Never. This is a proof-method boundary, not an
additional game or source exclusion; a genuine tail/full-game change is
needed there.

A different full-SUM source on this SAME fixed family now has an exact
first-head producer; see Section19 of the
[method note](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md). Fix the recipient
weights before t, choose a least-original-Never full-SUM minimum, and take
any compact first-contact factorization. For every sufficiently small t,
its first row is EXACTLY(p,0,0,s), with p,s bounded positive and proper,
and both0 and3 are current cap contacts. The genuine compact tail has
B0<0 and B3>0. The proof produces a genericity-free positive alpha-source
collar from Section11, bounds both bad FIRST hazards by O(t), and removes
them exactly by a two-contact deformation with strictly positive objective
derivatives. It neither asserts N1=N2=1 nor controls later bad-owner quits.

The row is Nash in the auxiliary game whose continuation values are the
TAIL CAPS B(Y), not its prescribed payoffs U(Y). It minimizes joint survival
among ALL such cap-Nash roots over that genuine tail: every alternative
scales both the original full-SUM objective and original Never by its
Continue factor. This supplies a whole-source comparison without giving Y
a native-m minimum. The remaining task is to consume this exact first03
head through its genuine compact negative0/positive3 tail. This full-SUM
reduction does not close or replace the distinct native-m cases below.

Along t->0 this full-SUM producer selects one global-alpha source with its
genuine first03 head. Section20 of the method note consumes its ENTIRE finite
caseI later-zero1 exit, retaining every preceding row and the outermost03.
It also consumes immediate01,013 tails with V>=-a, where a is the first
triple owner0 hazard. The source suffix is not
minimizing; the comparison lowers original Never at the global-alpha source.
Longer first013 histories, remaining V<-a tails and negative-owner2 continuations
remain open for THIS approach; native-m history bounds are not transferred.

Section26 of the [method note](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md) gives
an exhaustive alternative for the selected fixed13 positive03 sources at
EVERY fixed real k=Z0(13). For all sufficiently small raises, at least one
of the following holds in each genuinely represented tail, with a positive
lower bound depending on the table and the fixed prices.

| Surviving event | Restriction |
| --- | --- |
| Strictly ordered clocks | With probability bounded below, 0 and 1 choose Never and the finite owner2 clock rings strictly before the finite owner3 clock. The first coalition is the singleton 2. |
| Joint exit involving 2 and 3 | At least one of the exact first coalitions 023 and 123 has probability bounded below. |
| Core first coalitions | Both first-exit probabilities, exactly 13 and exactly 013, are bounded below. Some date has three substantial original atoms. |

At k>=-22/5 the first two alternatives suffice. At every such selected
source, the probability of 2 stopping at or before a finite 3 is bounded
below, including ties. Section26 extends the
[positive-head barrier](../exports/OPPOSED_PAIR_POSITIVE_HEAD_FORCES_OUTSIDE_ACTIVITY.md)
by using the conditional Never payoff ranges. For smaller k, each decrease
of the potential on a protected full013 row is bounded by a constant times
the probability of first coalition 13 on that row. Before the potential
can reach zero, the clock must accumulate that probability and a definite
probability of first coalition 013. Compactness transfers the alternative
to the selected small-raise full-SUM minima via their native E limits.

The [ordered activity theorem](../exports/ORDERED_FINITE_ACTIVITY_AND_NAMED_OWNER_DISPERSION.md)
also bounds the joint order probability after EVERY old cut from original
debt and the remaining finite owner2 mass. In particular every nonempty
zero-debt suffix assigns a fixed fraction of its finite tail mass to owner3.
If owner2 is active at native E but never strictly precedes a finite owner3
draw, all finite owner2 mass is at one shared last atom. For all k the only
possible isolated last supports at native E are 023, 123 and 0123. The open
consumers include strictly ordered finite excursions, those last supports,
and the observed core collisions at k<-22/5. These are necessary events
in this family. The general Fin4 capstones are still open.

The NATIVE-m finite-history targets still include the negative-V immediate
history, the four-row sectors V<0 or E-F<=V<3(E-F), and the surviving
negative-owner2 chamber. These targets also obey forced owner2 activity
whenever their source has the stated genuine03 head at k>=-22/5.
The literal raw matrix has an entrywise strictly positive inverse, so all
proper ambient face problems above are infeasible. Every proper nonempty
cofinal tail therefore has a uniform geometric tail bound and an actual
restarted suffix;
diffuse or vanishing-relative-atom cofinal tails require all four owners.
The cofinal pair map in Section23 is exhaustive:01 and23 are impossible;
02 requires Z0(02)<-5;12 requires Z1(12)<-4;03 and13 have the stated fixed
atom-ratio bounds. Each remaining pair has a cofinal owner with NO late
finite cap contact. Therefore a literal zero-debt E source cannot have two
cofinal owners, without any perturbation of its31 free rewards. Together
with the older one-cofinal exclusion, its nonisolated END has either three
cofinal owners on an actual suffix with geometrically decaying atom tails,
or all four cofinal owners. Section23 additionally excludes the entire
cofinal012 E mode: once owner3's finite activity has ended, owner2 strictly
prefers Never at every later query if0 or1 is cofinal, because its passive
rewards on0,1,01 are1,3,4 and all its participant rewards are nonpositive.
Positive late own mass would contradict its zero debt. Thus cofinal2
requires cofinal3, and the surviving proper E triples are013,023,123.
No stationary hazard or finite-controller representation is asserted.
The oriented-pair dispersion theorem also supplies a quantitative third
mass floor on EVERY nontrivial zero-debt old suffix, using the accepted
actual-realizer conditioning argument. Hence each surviving proper E
triple has three uniformly comparable ORIGINAL terminal tails; a third
cofinal owner with vanishing relative tail mass is excluded. For all four
cofinal owners at least three tails remain macroscopic. The older collision
floor simultaneously forces cofinal pair-macroscopic bursts; it does not
turn this into a common triple collision.
Full-SUM minima may have positive native debt, so their surviving pair
modes are NOT removed by this E-only conclusion. None of these cofinal
constraints is a bound on the first013 finite-history length.

Other opposed-pair reward tables, arbitrary-source sign chambers,
nonnegative minimum sources outside this reduction's domain and both
universal capstones remain open.
No whole `R_O` or raw reward-table class is closed by these results.

The cyclic T>1/4 family is a regression test within this map, not the whole
frontier. Current source restrictions and its larger-T hull obstruction are
in the [cyclic frontier note](CODEX_ROOT__CYCLIC_TWO_MATCHING_FRONTIER.md).

## Parallel attack priorities

The following targets are alternative routes and refinements, not additional
disjoint cases to add to the counts above. A result moves the frontier only
when its complete consumer or strict coverage change is proved.

| Target | Established boundary | Next mathematical output needed |
| --- | --- | --- |
| Positive-hazard recurrence | The generic reduced index is available. Some positive-own tables on that very branch exclude every exact profile and have a positive floor at each fixed period bound, yet admit UE | Produce cycles at each accuracy with growing periods allowed, or discharge the variable-length cases by a separate source argument |
| Both source capstones | Their common pure-pair normalization is already available. A sure pair gives zero joint and deleted reach to its later tail; that tail's escape floor is not reached charge | A renewable whole-source return or contradiction, retaining the original entrance or an explicit adapter |
| Native positive-source branch | On the generic m<1 branch, P_m is compact with one kappa_m>0. Actual cofinal extraction crosses m or reaches eligibility at m in uniformly bounded macroscopic cuts; nonzero Nash-prefix chains inside P_m have finite height | Consume finite-amplitude jumps above m and compatible whole-head/tail returns; separately address the m=1 AllNever endpoint |
| Universal all-END minimum source | A strict inverse column and fixed weight box already produce all four active native END caps at EVERY small-raise original SUM minimum, with uniform original Never collar | An unrestricted all-END consumer or renewable whole-source descent; its objective cannot be replaced by native m |
| `R_S` | Only single-edge/matching graphs and full Orientation survive. Both shapes have all-bad boxed examples already solved by the hull theorem; the single-edge example has no full root | Use actual payoff/cap geometry or additional no-UE hypotheses beyond those raw gates for both shapes |
| `R_F` / `R_T` matrix test region | An explicit open singleton-matrix region passes R0/degree/Q pencil tests but has a uniform activity bound for arbitrary homogeneous switching, including unbounded phase counts and signed states when row factors stay bounded | A genuine nonlinear or finite-amplitude mechanism, or a valid actual-source budget beyond the homogeneous state space |
| `R_O` | On the studied raw family every selected source is negative. Case1 has exactly two first013 histories, whose genuine tails satisfy V<0 or V<3(E-F), with no extra quiet2 guard. The immediate nonnegative-V mode, larger zero2 cone and initial23 budget/zero1-return sectors are excluded | Consume the negative-V immediate and bounded-V four-row sectors and surviving negative-owner2 sources; core rerooting alone is insufficient on k<=0 |

The fixed-s crossing was already in Section12 of
[bounded crossing](CODEX_COORDINATOR__BOUNDED_CROSSING_SELECTION.md). The new
actual repair extends its uniform buffer THROUGH m on the generic m<1
branch; it leaves the finite-amplitude endpoint consumer open. The activity bound and shared-index obstruction
are proved in the [method-boundary note](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md).
They rule out proposed proof steps; they do not exclude those reward tables
as counterexamples. The two universal source capstones and all four full
residual-arm targets remain open.

The reciprocal shared-anchor tilt criterion is sound, but its prospective
separating families admitted mixed stationary equilibria, including the
entire last parameter strip. It is retained internally in the method note
with no new coverage credit. The opposed-source packets provide actual
configuration exclusions and a global whole-head consumer for the zero1
exit. The single-edge and strict-security countermodels sharpen proof
boundaries, with no additional UE-class credit.

The marked price normalization also fixes the scale of the missing move.
For mu_p(r)=min_{C, d_i=0(i!=p)}(d_p+r nu), compactness gives
mu_p(r)/r->alpha and selected pivot debt o(r). A gain cr therefore requires
a fixed positive Never release; an infinitesimal Never change cannot supply
it. Summability of normalized debts over dyadic prices does not provide
chronologically linked profiles. The short proof is in the method note.

## Rules for closing a case

Every task must identify its parent predicate and all quantifiers, its exact
child predicates, an exhaustiveness argument, and a semantic output. A leaf
closes with UE against all behavioral replacements and a fixed target, or
with contradiction under the positive-gap hypothesis. A negative solution
instead needs one fixed positive exploitability gap for EVERY profile.

A return or rank step is intermediate until it supplies the complete input
of its downstream consumer. Record the actual source, minimizing objective,
law, dates, Never coordinates and gain floor that the step preserves.
Changing a source requires an explicit adapter. Every recurrent component
must be consumed or have a renewable well-founded exit; renaming or local
descent does not close a cycle.

Count progress by an entire predicate newly proved, a strict enlargement with
a separating witness, or an entire source configuration excluded. Do not count
export files, parameters sampled, stationary failures or redirected nodes as
closed classes. Before claiming new raw coverage, audit the other existing
admissions as well as S5. The next broad target is a whole residual arm or a
universal source capstone, with smaller families used to test its mechanism.
