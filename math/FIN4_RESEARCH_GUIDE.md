# Finding and extending Fin4 results

Fin4 asks for a uniform-equilibrium payoff for every signed four-player
quitting game. Start with the [semantic quantities and endpoints](FRONTIER.md#1-objective-and-semantic-quantities)
if you need the quantifiers, then follow the question closest to your work.

## Current research strategy

**The [signed four-player proof](formalized/UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md)
covers every real reward table.** One fixed payoff target works for
every accuracy. The strategy profile and horizon threshold may depend
on the accuracy. The production theorem
[`quittingGame_exists_uniformEquilibriumPayoff_fourPlayer`](../UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean)
proves the result in Lean.

The proof applies directly to all 21 strict singleton classes and all
ties. It bypasses both the singleton classification and the 28 joining
comparisons. The ledgers below still distinguish methods that give
explicit strategies, short periods, or stronger payoff information.

### Why the proof works

Failure would give a smooth function on the full signed box of
continuation payoffs. Every exact stage equilibrium decreases the
function by at least the probability of quitting. The proof groups
equilibria according to which connected component of a strict sublevel
contains their outputs. Brouwer degree tracks each group even if the
individual equilibria cannot be followed continuously.

At the critical level the proof constructs a path of inputs where
every player receives strictly more than their own singleton as a
continuation. All equilibria with a positive chance of quitting have
outputs below the critical level. For one fixed lower component, their
degree must be constant along the path. It is $-1$ at one end and $0$
at the other. This contradiction excludes the function required by
failure.

### Reviews and formalization

The three reviews address the same manuscript, identified by SHA-256
`d49d56571b6269b59e4f59f2c82f74cf0efb57c6547e28691b33bc687915831d`.
[Reach](feedback/HALCYON__UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES__BY_ASTRA_REACH.md)
also contributed to the earlier contact argument.
[Referee](feedback/HALCYON__UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES__BY_ASTRA_REFEREE.md)
and [Skeptic](feedback/HALCYON__UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES__BY_ASTRA_SKEPTIC.md)
independently checked the proof without participating in its development.

The production proof uses the original payoff coordinates. Its main
steps can be read independently.

1. [The four-player existence theorem](../UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean)
   derives normality under hypothetical failure and applies
   [existence for every finite nonempty set of normal players](../UniformEquilibrium/Quitting/Classification/NormalPlayer/Existence.lean).
   The [potential from failure](../UniformEquilibrium/Quitting/Projective/NormalFailurePotential.lean)
   and its [exclusion](../UniformEquilibrium/Quitting/Classification/NormalPlayer/PotentialExclusion.lean)
   work in every positive finite dimension.
2. [The clipped hazard equation](../UniformEquilibrium/Quitting/Classification/NormalPlayer/HazardField.lean)
   identifies the roots and bounds absorption away from zero on a
   region strictly above singleton rewards.
3. [Uniform passage](../UniformEquilibrium/Quitting/Classification/NormalPlayer/Passage.lean)
   gives a path to a nonpositive singleton margin with a uniform drop.
4. [The two paths](../MathUE/Topology/CriticalLevel.lean) meet at a point
   where [transport of degree](../MathUE/Topology/SelectedDegree.lean)
   would make the all-root and nonblank degrees both zero. The blank
   index of one gives the [contradiction](../MathUE/Topology/CriticalLevelDegree.lean).

## Alternative routes and more explicit conclusions

The [independent programme review](notes/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md)
proposes tracking which continuation payoffs the one-stage Nash equilibria
of a single table can reach. One test asks whether repeated steps can
keep at least one player's payoff at or below its own singleton reward.

In a hypothetical counterexample, minimize the same separating potential
four times, once subject to each player's payoff being at or below its
singleton. Order the four minimum values. At each minimizing input,
every Nash equilibrium raises every player at that rank or higher
strictly above its singleton. All later exact Nash steps keep those
players above their singletons. In Lean,
`GameTheory.BlockWitness.exists_ranked_crossings_of_failure` gives a
single positive margin across **all** nonempty finite exact paths.
[Ranked crossings and the block-return payoff theorem](../Research/Quitting/FinFourBlockWitness.lean).

For a shorter test, look for the **last step with positive probability
of quitting**. In a counterexample some proper Nash product at some
continuation gives every player strictly more than their singleton
reward. At that output only all-Continue is Nash. To exclude failure
it suffices to find one more nonblank equilibrium at each such output,
with no condition on what it pays.
[Lean theorems on the last step](../docs/FRONTIER.md#a-last-stage-with-positive-probability-of-quitting) · [Applications to original payoffs](#find-the-right-record).

There is also a return test on four line segments starting at the
singleton vector, each varying just one player's payoff above its
singleton. In a failed game, some point other than the common starting
point cannot return to the union of the segments, even in the limit
with positive accumulated charge. Each segment can have any positive
length. The Research theorem `GameTheory.BlockWitness.exists_axis_without_return_of_failure`
allows both exact Nash steps and geometric moves along a singleton
face. [Lean definitions and return criterion](../Research/Quitting/FinFourAxisReturn.lean).

For the union of axes extending to the reward box, the minimizing
point also constrains how often players can act. Along any infinite
path from that point at most two distinct players can act infinitely
often. With generic pair data, two recurrent players must eventually
move together on every nonblank date. Each player's centered reward
for joining the other then has sign opposite to its passive receipt.
[Proof and exact genericity conditions](notes/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#one-minimum-across-different-axes) · [Independent audit](feedback/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES__BY_HALCYON.md).

A second test starts from any input
in the specified box with a low coordinate. It allows short geometric
steps near the boundary. These steps can have a positive deviation
cost in the actual game. [Order, finite descent and hypotheses](notes/ASTRA_FINITE_RETURN__COMMON_MINIMA_AND_REACHABLE_CROSSINGS.md) · [Independent review](feedback/ASTRA_FINITE_RETURN__COMMON_MINIMA_AND_REACHABLE_CROSSINGS__BY_ASTRA_REACH.md).

**Can shrinking probabilities still give an equilibrium?** Yes, on the
[proposed stress case](notes/ASTRA_PROGRAM_REVIEW__AN_ADDITIVE_WAIT_FIELD_TO_STRESS_THE_GLOBAL_TEST.md).
The centered quitting offers at hazards $(a,b,c,d)$ are
$(A bd,B ad,0,C ab)$. With the specified matrix of passive differences,
positive $A,B,C$ and $A\ge\max(100C,2B,2BC)$, three players can mix
on a sequence of dates with doubly exponentially shrinking hazards.
The construction chooses a ratio of hazards to enforce indifference
one step later. A period of length $O(1+\log\log(1/\epsilon))$
suffices as the error tends to zero for that fixed table.
[Construction and payoff](notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md) · [Independent review](feedback/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD__BY_ASTRA_REACH.md).

For **every** $A,B,C>0$ on this table, existence follows by varying
the starting continuation continuously and tracking the parity of the
number of successful stages before the first failed indifference test.
The proof allows a range of singleton matrices and leaves all
nonsingleton receipts of players 0, 1 and 3 on coalitions containing
player 2 arbitrary. The explicit period estimate above uses the smaller
parameter range. [All positive parameters and general table conditions](notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md#all-positive-coefficients-by-following-the-first-failed-tie) · [Review of the parity proof](feedback/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD__BY_ASTRA_REACH.md).

A connectedness argument allows both players 0 and 1 to receive
positive premiums for joining one another. At each hard singleton
matrix of the specified nonmatching sign pattern, fix **any two**
positive premiums first. Existence holds on a nonempty open set of
the other 42 higher receipts. The proof follows two continuous
choices of equilibrium through the point where the choices coincide.
[Payoff inequalities and coverage](notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md#a-first-connecting-level-allows-nonzero-pair-receipts) · [Independent audit](feedback/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD__BY_ASTRA_REACH.md).

**What does a failed game have to exhibit?** For each nonempty group of
players, the reward rows of that group must admit two profiles of
independent one-stage quitting probabilities satisfying four joint sign
conditions. Ruling out the two profiles for one group proves existence
for every completion of the remaining reward rows. The Research theorem
`GameTheory.BlockWitness.exists_test_of_failure` proves this on the
original table. [Lean theorem](../Research/Quitting/FinFourBlockWitness.lean) · [Four inequalities
and their quantifiers](notes/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md#statement) · [Independent review](feedback/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK__BY_ASTRA_FINITE_RETURN.md) · [Related last-two-stage proof and four-player example](notes/ASTRA_FINITE_RETURN__TWO_CONSECUTIVE_PRODUCT_SIGNS_IN_A_SIGNED_RETURN.md).

E3 shows why finding both profiles leaves existence open. Every group
of players in this solved game admits witnesses even when they must be
successive Nash stages at the original rewards and their continuation
values must dominate the punishment values. [Exact E3 construction](notes/ASTRA_FINITE_RETURN__E3_PASSES_THE_TWO_PRODUCT_BLOCK_TEST_WITH_ACTUAL_ADJACENT_STAGES.md) · [Independent review](feedback/ASTRA_FINITE_RETURN__E3_PASSES_THE_TWO_PRODUCT_BLOCK_TEST_WITH_ACTUAL_ADJACENT_STAGES__BY_ASTRA_PROGRAM_REVIEW.md).

This limitation holds across the unresolved strict joining patterns.
For every such pattern and every hard singleton matrix with a strictly
positive inverse column, a choice of higher rewards admits two adjacent
fully mixed stages that pass the witness tests for every player group
at once. Thus the two-stage existence test alone leaves examples in
every residual pattern. Information about *all* equilibria at the
same continuation can impose a stronger restriction. [Calibration by
joining pattern](notes/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md#a-whole-word-limitation-even-for-exact-adjacent-stages) · [Independent audit](feedback/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK__BY_ASTRA_FINITE_RETURN.md#whole-word-limitation).

**What does the stronger restriction solve?** Fix any 16 singleton
receipts, including ties, and choose a cyclic order of players. There is
a nonempty open region in the remaining 44 entries giving a uniform
equilibrium even though no one-stage Nash equilibrium at any continuation
has a sure quitter. Choose the 28 wait-minus-join differences from the
specified open set. Eight participating triple receipts and all four
grand-coalition receipts may then be chosen freely. Each of the other four
participating triple receipts has only its own singleton as an upper bound.
Their sixteen passive counterparts follow from the chosen differences.
The proof uses the negative index of every stage equilibrium capable
of crossing to strictly positive payoffs. [Payoff choices and determinant
calculation](notes/ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX.md#global-determinant-and-an-open-set-before-any-higher-offers) · [Independent review](feedback/ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX__BY_ASTRA_PROGRAM_REVIEW.md).

The converse also fails for this stronger test. In a solved game, a
nonnegative continuation with two zero coordinates leads to one strictly
negative vector from which **every** stage equilibrium pays all four
players strictly above their singleton rewards. A separate stationary
profile solves that game. The open question concerns which transitions
are possible consistently across starting points.
[Common-input example](notes/ASTRA_PROGRAM_REVIEW__A_NO_SURE_GAME_WITH_A_PATH_FROM_CONTACT_TO_STRICT_POSITIVITY.md#a-single-strictly-negative-crossing-input-for-all-blocks) · [Independent audit](feedback/ASTRA_PROGRAM_REVIEW__A_NO_SURE_GAME_WITH_A_PATH_FROM_CONTACT_TO_STRICT_POSITIVITY__BY_ASTRA_FINITE_RETURN.md#a-common-strictly-negative-input).

A concrete application chooses players in a cycle. For each selected
player, the next player is the only rival whose singleton exit pays
above the selected player's own singleton. There are additional sign
conditions on the selected players' higher receipts. Every other
player's reward row is free. Of the 21 strict singleton patterns, six
admit a pair (W2, W4, W7, W9, W10, W20) and two more a triple
(W1, W15). Of the 95 patterns with ties, 63 admit a pair or triple.
The Research declaration `GameTheory.BlockWitness.exists_uniformEquilibriumPayoff_of_supplier_cycle`
checks the application in which each cycle player's centered joining
receipts are a fixed factor between zero and one times its passive
receipts. [Lean theorem on original rewards](../Research/Quitting/FinFourSupplierCycle.lean) · [More general sign conditions and exact census](notes/ASTRA_FINITE_RETURN__ISOLATED_SUPPLIER_CYCLES_AND_THE_SINGLETON_CENSUS.md) · [Independent review](feedback/ASTRA_FINITE_RETURN__ISOLATED_SUPPLIER_CYCLES_AND_THE_SINGLETON_CENSUS__BY_ASTRA_PROGRAM_REVIEW.md).

An explicit four-player game defeats a proposed one-stage sign test.
At the specified input, the
first stage forces a negative continuation value and the second stage
returns to the nonnegative boundary. This rules out that input as a
minimizer of the putative separating potential. [Example and two-stage
calculation](notes/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#outcome-of-the-exterior-transfer-test).

The same two-stage argument proves existence on a family with three
players whose punishment values may all lie strictly below their own
singleton receipts. On the specified additive passive table, choose the
three participating payoff multipliers independently below one. Player 2
can have any nonnegative centered joining receipts provided its receipt
on the pair $\{2,3\}$ is zero in centered units.
[Two-stage existence theorem](notes/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#two-stages-close-a-complete-signed-family) · [Independent review](feedback/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

The original example defeating the one-stage test has centered pair
receipt $Z_2(23)=5$. It too has a uniform-equilibrium payoff. The
construction uses two different three-player stages and a sequence of
dates on which only player 0 can quit. [Equilibrium construction](notes/ASTRA_INTERMEDIATE_EXISTENCE__A_RETURN_THROUGH_THE_NEGATIVE_TRANSFER.md) · [Independent review](feedback/ASTRA_INTERMEDIATE_EXISTENCE__A_RETURN_THROUGH_THE_NEGATIVE_TRANSFER__BY_ASTRA_PROGRAM_REVIEW.md).

On this passive table, player 2 may instead multiply its passive receipt
by any nonpositive factor when joining, including factors of unbounded
magnitude. Players 0 and 1 can each use any joining factor below one,
and player 3 uses one half. The same proof gives two finite tests when
player 2's joining receipts are specified individually.
[Row-two payoff range](notes/ASTRA_PROGRAM_REVIEW__ALL_NONNEGATIVE_ROW_TWO_FACTORS_THROUGH_THE_NEGATIVE_TRANSFER.md) · [Independent review](feedback/ASTRA_PROGRAM_REVIEW__ALL_NONNEGATIVE_ROW_TWO_FACTORS_THROUGH_THE_NEGATIVE_TRANSFER__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

The finite-calendar criterion gives a separate way to test candidate
games. Complete ranges of original
payoffs and quantitative deviation bounds track progress within the
singleton classes.

## Find the right record

**Which payoffs can be prescribed before choosing the others in all
116 surviving singleton patterns?** Choose a pair whose members each
get less than their own singleton when the other quits alone. Fix their
singleton receipts, their eight higher receipts for staying out and
any two positive premiums over their own singletons for quitting
together. A nonempty open set of their **twelve** remaining receipts
gives existence for **every** choice of both other players' entire
reward rows. The same set works before either outside row is known.
For fixed singleton data this leaves all 16 higher passive receipts
and the 14 outside participating receipts free simultaneously.
Some completions have no sure Nash opening at any continuation.
[Inequalities and degree proof](notes/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#two-entirely-unrestricted-rows-by-extending-the-pair-response) · [Independent review and census](feedback/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES__BY_HALCYON.md#two-entirely-unrestricted-rows).

A second test keeps both outsiders quiet when the selected pair
acts again. It uses inequalities in all four rows and gives a separate
open region with no sure opening at punishment.
[Payoff conditions](notes/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#an-open-region-after-all-sixteen-passive-receipts-and-two-premiums) · [Independent review and compact minimum proof](feedback/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES__BY_ASTRA_PRESSURE.md) · [Lean test allowing the pair to vary with the product](../Research/Quitting/FinFourPairRestart.lean).

**What if each player earns the opposite sign by joining?** Center that
player's receipts at their own singleton reward. On each of the seven
nonempty coalitions of rivals, choose the passive receipt freely, then
multiply it by the same nonpositive factor for that player to obtain the
receipt from joining. The existing positive-tie argument gives a
uniform-equilibrium payoff across all singleton patterns. More generally,
it suffices that the larger of the two expected centered receipts is
nonnegative at every rival product and that the two cannot tie above zero
at a proper rival product. [Positive-tie theorem and proof](notes/CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#positive-ties-on-the-actual-crossing-row).

The degree argument also covers some games with strictly negative
centered punishment values. List all nonempty player sets $I$ for which
some nonnegative vector $g$ makes every entry of $g^T G_{II}$ negative,
using the centered singleton matrix $G$. A player belonging to every
listed set can use a joining multiplier anywhere below one, including
positive multipliers. Other players may use nonpositive multipliers.
The proof gives a four-player example with two such players and all
higher passive receipts free. [Signed extension and example](notes/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#signed-extension-of-the-positive-tie-criterion) · [Independent review](feedback/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

### Exact E3 equilibrium and reward ranges

Four phases of independent mixing give a phase-one payoff of approximately
$(1.721053,0.972443,3.017863,0.957659)$ on the original table. The proof
also permits all sixty finite rewards to vary independently by up to
$10^{-7}$, with the mixing probabilities adjusted. On the original table
the unconditional Research declaration `GameTheory.E3PeriodicSupport.exists_exact`
proves exact terminal Nash and uniform-payoff existence from every phase.
[Lean theorem on the original table](../Research/Quitting/E3Exact.lean) · [Equilibrium proof and
original table](notes/ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md) · [Exact rational certificate](experiments/ASTRA_PROGRAM_REVIEW__E3_FOUR_PHASE_CERTIFICATE.py) · [Independent audit of the rewards and deviations](feedback/ASTRA_PROGRAM_REVIEW__E3_FOUR_PHASE_CERTIFICATE__BY_ASTRA_FINITE_RETURN.md).

A second equilibrium for E3 keeps one player quiet on each date. This
same profile and payoff work when the four rewards for everyone quitting
together take **any** values at most $(28,31,88,89)$, respectively, with
the other original rewards fixed. [Proof and support schedule](notes/ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#a-different-equilibrium-tolerates-four-independently-unbounded-grand-receipts) · [Exact replay](experiments/ASTRA_PROGRAM_REVIEW__E3_TRIPLES_CERTIFICATE.py) · [Independent audit](feedback/ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

Two of the four grand-coalition rewards can also vary over the entire
real plane. Keep the 56 rewards on proper coalitions fixed at E3.
For every $R_0\in[-7,28]$ and $R_1\in[-7,31]$, arbitrary independent
$R_2,R_3$ give a uniform-equilibrium payoff. A stationary equilibrium
covers the high-price region and the four-phase profile covers the rest.
[Complete range and proof](notes/ASTRA_INTERMEDIATE_EXISTENCE__A_COMPLETE_GRAND_REWARD_PLANE_AT_E3.md) · [Exact boundary check](experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_GRAND_PLANE.py) · [Independent audit](feedback/ASTRA_INTERMEDIATE_EXISTENCE__A_COMPLETE_GRAND_REWARD_PLANE_AT_E3__BY_ASTRA_PROGRAM_REVIEW.md).

A second plane varies player 0's and player 2's grand-coalition
rewards, with players 1 and 3 at their original $-1$. For every finite
pair $(R_0,R_2)$ there is an exact terminal equilibrium of period at
most four and a uniform-equilibrium payoff. The proof covers unbounded
prices of opposite signs by rescaling two mixing probabilities. [Crossed
plane and certificate commands](notes/ASTRA_INTERMEDIATE_EXISTENCE__A_CROSSED_GRAND_REWARD_PLANE_AT_E3.md) · [Independent audit](feedback/ASTRA_INTERMEDIATE_EXISTENCE__A_CROSSED_GRAND_REWARD_PLANE_AT_E3__BY_SINGLETON_SEMANTICS.md).

The same two entries $R_0,R_2$ remain unrestricted for every independent
choice of $R_1,R_3\in[-3/2,-1/2]$. A separate region permits all four
grand rewards to grow without bound in absolute value, subject to an
explicit inequality. [Ranges in original units and exact replay](notes/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING.md) · [Independent review](feedback/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING__BY_ASTRA_PROGRAM_REVIEW.md).

### Payoff ranges in singleton classes

**Can the joining gains be chosen before every singleton payoff?** In
pattern `101516340`, choose a joining direction from the specified nonempty
open set, with the roles fixed once. Every singleton matrix, four independent
positive row scales, all sixteen higher passive receipts and all four signed
own levels then give a uniform-equilibrium payoff. This includes ties. The
allowed ratios within each player's row are still restricted. An earlier
theorem gives the same order of choices in pattern `197577`; the two patterns
are distinct even up to relabeling. [Joining inequalities and payoff proof](notes/ASTRA_INTERMEDIATE_EXISTENCE__ONE_JOINING_CONE_BEFORE_EVERY_HARD_SINGLETON_MATRIX.md) · [Independent audit, singleton reduction, and orbit check](feedback/ASTRA_INTERMEDIATE_EXISTENCE__ONE_JOINING_CONE_BEFORE_EVERY_HARD_SINGLETON_MATRIX__BY_ASTRA_FINITE_RETURN.md).

**Does every class have a single original payoff with both tails
settled?** The singleton comparison signs, including ties, select a
participating player's receipt on one pair. Once the other 59 original
rewards are fixed, only a bounded interval on that line can contain a
failure. Lean proves this across all 21 strict classes and all 95 surviving
orbits with ties in `finFour_native_participant_tails_at_every_singleton_pattern`.
[Lean statement](../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Payoff theorem, role selection and independent review](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#a-bounded-interval-for-one-original-participating-payoff-in-all-21-classes).

**Can several core prices vary at once while the observer's entire row
stays free?** In 17 strict singleton classes, the core data choose signs
for three prices. After the remaining core data are fixed, a common bound
on their total absolute magnitude suffices in every direction with those
signs, including the individual axes. All fifteen observer receipts are
arbitrary afterward. The proof and the class count have independent
mathematical reviews. [Three-price result, quantifiers and class census](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#a-three-price-region-in-seventeen-singleton-classes).

**Can we solve a range of payoffs at every given singleton matrix,
without choosing the joining signs?** Yes. The singleton matrix identifies
one player and one pair of rivals. If that player's passive receipt from
the pair is sufficiently extreme in the specified direction, there is
a uniform-equilibrium payoff. The other data for the three core players
are fixed before the cutoff. All fifteen original receipts of the
fourth player can be set afterward, including that player's singleton
receipts. The proof covers the surviving singleton
matrices with ties as well. The opposite direction and intermediate
prices remain separate questions. In thirteen strict classes a second
construction covers the opposite tail of the same payoff, leaving a
bounded interval when all other data are fixed.
[Quantifiers, proof and role lookup](notes/UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md)
· [Coverage ledger](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#one-extreme-passive-receipt-at-every-singleton-matrix)

**Can a proof cover a whole joining word by choosing a sure first quitter?**
There is an exact answer for strict words on the hard singleton branch.
The baseline certifies 212,901,168 words. Each of the other 55,534,288
contains a table at every fixed singleton matrix where even approaching
a sure first quitter leaves a positive regret gap. All sixteen passive
receipts can be fixed before that table is chosen. A proof of the next
whole word must cover such a table.
[Baseline and scope](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#exact-strict-baseline)
· [Complete obstruction proof and verifier](notes/FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md)
· [Independent analytic audit and exact replay](feedback/FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md)

**Can we solve games that require a nonsure opening in each remaining
word?** Yes. In every residual word one can choose an open set of
joining directions before fixing any hard singleton matrix or passive
receipts. Along each such direction all sufficiently large multipliers
give a uniform-equilibrium payoff and exclude every approximately sure
opening on the same game. Covering arbitrary directions and
intermediate scales remains open.
[Proof and exact direction certificates](notes/CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md)

**How many players must be able to quit first in those games?** Every
residual word contains solved games where sufficiently accurate play
requires at least three distinct first-quitter identities across plays.
In a W9 subfamily the stationary construction has four mixing players,
and additional payoff inequalities can force four in every absorbing
exact stationary equilibrium.
[Residual-word witnesses and independently replayed W9 counts](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#stationary-support-in-a-w9-subfamily)

**When can a three-player equilibrium pay the fourth player to wait?**
Suppose every sufficiently accurate profile of the three-player game
has a positive lower bound on the probability of first exit by a
specified coalition, and on the probability of reaching date two.
These bounds also apply after a prefix with enough probability of
being reached. A sufficiently high passive receipt on that coalition,
with the fourth player's gain from joining it fixed, pays every
unilateral stopping rule. The other three players' 24 receipts at
exits containing the fourth player can be chosen after the cutoff.
[Payoff theorem and concrete three-player conditions](notes/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md)
· [Independent review](feedback/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW__BY_UNRESTRICTED_ENDGAME.md).

A second condition permits **all seven passive receipts of the fourth
player** to vary independently. A positive weighted sum of the three
child players' centered receipts must be strictly negative at each
child exit. This bounds from below the chance that someone quits at
the first date of accurate play. A suitable response when the fourth
player quits for sure covers low passive receipts, and the child
equilibrium covers the rest. The response and the negative directions
of the fourth player's joining incentives are chosen before the passive
receipts. [Finite inequalities and signed-payoff proof](notes/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#a-separating-child-payoff-and-every-passive-observer-price).

Two results use a date on which a
hypothetical failed table has substantial quitting probability. In the
first, name four distinct players $a,b,c,d$. Whenever $c$ or $d$
participates in a nonsingleton exit, that player earns at most its own
singleton receipt. Whenever $a$ participates, it earns at least its own
singleton receipt. If $a$ also gains nothing by joining $b$ alone,
these inequalities give a uniform-equilibrium payoff. The entire reward
row of $b$ is arbitrary. A hard W12 example satisfies them on an open
set where every sure opening fails. The general theorem with these weak
signs is proved in Research as
`exists_finFour_uniformPayoff_of_outside_and_safe_participation`.
[Lean theorem](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean) · [Mathematical proof and W12 example](notes/FIN4_GLOBAL_MIDDLE__A_NEGATIVE_MATE_JOIN_AT_A_SAFE_QUIT_ROW.md) · [Independent example check](feedback/FIN4_GLOBAL_MIDDLE__A_NEGATIVE_MATE_JOIN_AT_A_SAFE_QUIT_ROW__BY_CONSTRUCTIVE_FIN4.md)

The continuation guarantee for $a$ can also come from its security payoff
against the actual rivals. In another open W12 family every player gains
at some joint exit and every sure opening fails. At one rival coalition
a constant quitting probability would have to be at most $1/2$, and at
another it would have to be at least $3/4$. A best reply to each actual
continuation still secures $a$'s singleton payoff. The proof uses the
independence of the rivals' clocks to verify this for all continuations.
The Research theorem
`exists_finFour_uniformPayoff_of_joint_outside_loss_and_secure_mate`
accepts the two outsiders' total participation loss at shared exits.
[Signed payoff theorem](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean) · [Exact security test and W12 family](notes/FIN4_GLOBAL_MIDDLE__A_NEGATIVE_MATE_JOIN_AT_A_SAFE_QUIT_ROW.md#the-exact-child-floor-test-and-a-hard-w12-table-with-no-safe-constant-hazard)

A separate construction at the W12 matrix pays the full real plane
of player 0's passive and participating receipts on the opponents'
pair $\{1,2\}$. Players 0, 1 and 3 mix while player 2 waits.
More generally, fix the twelve higher receipts used by these three
mixers in an open neighborhood of the supplied values. Of the 32
remaining higher receipts, 31 are arbitrary and the last must lie in
a specified half-line. [Exact stationary proof and free entries](notes/WHOLE_WORD_RETURN__AN_INTERIOR_SECURITY_THRESHOLD_IN_A_HARD_W12_WORD.md#a-proper-stationary-equilibrium-on-the-entire-signed-plane)
· [Independent review](feedback/WHOLE_WORD_RETURN__AN_INTERIOR_SECURITY_THRESHOLD_IN_A_HARD_W12_WORD__BY_UNRESTRICTED_ENDGAME.md).

The second test compares the immediate Quit payoff and the payoff from
waiting one date at each independent product with positive total
participant surplus. At every fixed hard singleton matrix it gives an
open set of higher rewards with twelve passive receipts unrestricted.
The W9 calibration allows both members of its funded pair to earn
strictly more than their own singleton levels. Both results identify
regions inside joining words.
[Product inequalities, calibration and fixed-matrix construction](notes/GLOBAL_INDEPENDENT__ONE_FUNDED_PAIR_AND_A_SAFE_CHILD_REFUSAL.md) · [Independent review and scope of the comparison with earlier tests](feedback/GLOBAL_INDEPENDENT__ONE_FUNDED_PAIR_AND_A_SAFE_CHILD_REFUSAL__BY_FIN4_GLOBAL_MIDDLE.md)

For selective formalization, `exists_finFour_uniformPayoff_of_funded_odds_rival_exclusion`
is the common Research theorem: supply the weighted inequalities on
all products with positive aggregate premium. The security floor can
come from finite best replies. The same module's
`singleton_le_finitePureReplyPunishmentValue_iff_centered_product_test`
characterizes the zero-centered floor directly. The more specific
`singleton_le_finitePureReplyPunishmentValue_of_product_rectangle`
proves the floor for player 0 from the two shared unit lower bounds,
the two exceptional centered receipts and $\alpha\beta\le4$.
This is a Research security lemma. A temporary standalone Lean check
verified the concrete W12 calculation, which is recorded in the
mathematical note. There is no checked W12 instance in the repository.
[Research declarations](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean)

**Can the fact that all players face the same continuation prove
existence?** A W12 family illustrates the difference. A hypothetical
failure would require two particular best-response payoffs after the
same date. Each payoff can be obtained on its own. To obtain the first
one, two outsiders would have to quit almost certainly at the next
date. Their doing so makes the second required payoff impossible.
This gives a signed uniform-equilibrium payoff on an open family where
the individual continuation tests allow both values and all sure
openings fail. The Research theorem
`exists_finFour_uniformPayoff_of_two_product_rival_exclusion` proves
the two-product test for any original signed table. For a finite-scale
example, word `117244961` passes this test throughout an interval
where every sure opening fails and both degree calculations give one.
The example and the interval verification are ordinary mathematics.
[Lean source and test](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean) · [Common continuation and W12 example](notes/UNRESTRICTED_ENDGAME__TWO_OPPOSITE_REFUSALS_ON_ONE_PHYSICAL_CHILD.md#equal-joining-degree-and-an-interval-with-no-sure-opening) · [Independent review](feedback/UNRESTRICTED_ENDGAME__TWO_OPPOSITE_REFUSALS_ON_ONE_PHYSICAL_CHILD__BY_GLOBAL_INDEPENDENT.md)

| Question | Start here |
| --- | --- |
| Which deviation test suffices with arbitrary signed own rewards? | At each independent product with positive probability of quitting, check that some player with positive quit probability earns at most its own singleton reward by forcing Quit. In Research, `exists_finFour_uniformPayoff_of_productLowPremium` transfers the existing product-low existence theorem to the signed table. A separate balance vector for each nonempty support is sufficient. [Signed corollaries](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean) · [Exact product-low test for rational inputs](../UniformEquilibrium/Quitting/Classification/ProductLowQuittingPremiumDecision.lean). |
| Which class is this table in, and how do I translate player labels? | [Printed W labels and Lean census positions](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#identifying-the-same-class-across-files). Match the canonical masks, then apply the actual permutation to both the recipient and coalition. |
| Which patterns of joining gains have whole-word proofs? | [Joining-word convention](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#what-one-case-means) and [deduplicated baseline](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#exact-strict-baseline). The [295-word scale reduction](notes/FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#positive-lower-thresholds-for-all-four-row-factors-in-295-common-words) bounds the remaining scale region at fixed input data. [Sure-opening obstructions](notes/FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#every-one-of-the-295-words-also-has-an-all-sure-obstruction) apply to particular completions. |
| Which raw tests work before choosing the singleton matrix? | [Two-volunteer tests and the benchmark polygon](#two-volunteer-tests-and-the-benchmark-polygon) gives the all-$G$ exclusions, the exact $4{:}20$ boundary and the calibrated all-gain constructions. |
| When must play have no sure first quitter or recruit an outsider? | [Strategy requirements inside the polygon](#strategy-requirements-inside-the-polygon) distinguishes the sure-opening obstruction, the stationary boundary obstruction, and the full-calendar bound on selected W9 tables. |
| Can this original table be solved using a named first quitter or pair? | [Singleton and pair tests, and larger first-exit supports](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#coverage-by-the-minimum-number-of-possible-first-quitters). For more general producers, use the [reward-family index](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#reward-class-work-queue). |
| Does a particular player always work as a sure first quitter? | The [complete fixed-owner sign test](notes/CODEX_ROOT__ORDINAL_CLASSIFICATION_FOR_A_PRESCRIBED_SURE_QUITTER.md) classifies whole-word guarantees for one designated owner. The [two-mixer no-go](notes/CODEX_ROOT__TWO_MIXERS_CANNOT_CLOSE_ANOTHER_RESIDUAL_WORD.md) defeats all sure owners with at most two proper mixers on one completion of each post-tree residual word. The two quantifiers are compared in the [joining ledger](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#fixed-sure-quitters-and-the-two-mixer-limit). |
| Which players’ payoff rows can be prescribed independently? | The [positive inverse column construction](notes/CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md#replacing-the-observers-singleton-row-as-well) frees one entire row at an eligible hard matrix. For two rows see the [compact core with singleton data fixed](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#compact-core-surface-at-a-fixed-singleton-matrix) and the [W4 example freeing two entire rows](#other-class-questions). |
| When can three stationary players mix while the fourth waits? | The [three-price theorem](notes/FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md) tests two joining gains, with [determinant-dependent roles in W16](notes/FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md#w16-with-roles-depending-on-one-principal-determinant). The [folded one-price theorem](notes/FIN4_POSITIVE_SWITCH__A_FOLDED_CHILD_CURVE_WITH_ONE_REMAINING_PASSIVE_PRICE.md) uses seven joining signs. |
| Can one joining magnitude be restricted to a bounded interval in every singleton column? | Both ends of a grand joining loss can be solved. Under thirteen signs the bounds may depend on the rest of the game. Under fourteen signs they precede all higher passive payoffs. The ledger counts distinct words admitting at least one choice of role. [Cutoffs, overlaps and remaining intervals](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#bounded-grand-joining-gains) · [Review of the combined census](feedback/FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER__BY_FIN4_POSITIVE_SWITCH.md). |
| Can one extreme passive receipt suffice with an arbitrary observer row? | [One marked pair price](#one-marked-pair-price) gives the all-matrix result, the classes with both tails covered, and a same-calendar test for intermediate prices. |
| When does a very large payoff at a joint exit force stationary equilibrium? | Start with the [weighted collision dominance theorem](exports/WEIGHTED_COLLISION_DOMINANCE_UNIFORM_EQUILIBRIUM.md). It works in raw terminal receipts and gives the singleton matrix hypotheses. When using joining gains, a participating receipt equals the passive receipt plus the joining gain. Compare the growth rates before treating a price bound as independent of the other receipts. |
| Can one large row or one large joining receipt suffice? | [One-owner degree and one-entry bounds](#one-owner-degree-and-one-entry-bounds) gives the finite Lean criteria, mathematical cutoffs, and sign census. |
| Can low regret require specified players to quit together? | [Collision bounds in residual joining words](notes/CODEX_ROOT__COMPULSORY_COLLISIONS_IN_EVERY_RESIDUAL_JOINING_WORD.md) and [W1/W15 terminal-hexagon comparisons](#w1-and-w15-cyclic-terminal-hexagons) distinguish total collision probability from a material collision of specified players at one date. |
| Which explicit periodic strategies work when stationary and sure play both fail? | [W7 benchmarks by joining word](#w7-calibrated-tables-by-joining-word) give exact calendars and exclusions for individual tables. |
| Can alternating disjoint pairs succeed when every sure opening fails? | In word `20901227`, every fixed singleton matrix admits an open family with an absorbing two-date equilibrium and no sure opening, even with arbitrary refusal play. A smaller open family also has a distinct stationary payoff. [Scope, checker and review](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#cross-class-two-date-equilibria-with-no-sure-opening). |
| Which payoff inputs can I prescribe in words `117244961` and `37203044`? | The [joining ledger](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#selected-strategy-routes-in-residual-words) records the order of choices. In `117244961` one construction allows thirteen higher passive receipts and four independent row scales. In `37203044` [four upper bounds on the observer's payoffs](notes/UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR.md#removing-the-three-core-ceilings) suffice to choose a direction at any hard singleton matrix before all sixteen actual receipts and all four scales. |
| What happens at intermediate and high prices in `37203044`? | The [three-core cutoff](notes/UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md#one-final-join-after-only-one-passive-price) gives an explicit test on the supplied game. The [overlapping three- and four-player constructions](notes/CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH.md#one-fixed-open-set-of-full-directions-before-all-three-unrestricted-prices) allow all three pair prices to vary after the other payoff data and scale factors meet the stated bounds. |
| Can I test large passive payoffs with all joining magnitudes already fixed? | The [six positive singleton comparisons](notes/CONSTRUCTIVE_FIN4__A_SMALL_FOUR_ACTOR_EQUILIBRIUM_WITH_SIX_POSITIVE_STAR_JOINS.md) suffice on an explicit range of passive payoffs and row scales. A [second test at fixed factors](notes/UNRESTRICTED_ENDGAME__A_FOUR_ACTOR_EQUILIBRIUM_NEAR_ONE_CORE_SINGLETON_THRESHOLD.md) also allows signed marked payoffs. |
| Which tables with tied joining comparisons are solved for all magnitudes? | The Research theorem `finFourUniformPayoff_of_fourteen_joiningTies` proves existence for every signed game with at least fourteen joining ties. Beyond the strict-refinement baseline, the mathematical census covers 1,224 whole thirteen-tie patterns in 51 orbits, with 936 patterns from one mixer and 288 additional patterns from two. The one-mixer proof also gives a specified six-tie pattern with all 22 strict magnitudes free. [Lean declaration](../Research/Quitting/FinFourCompleteSingletonReduction.lean) · [Strict-refinement census](experiments/FIN4_THIRTEEN_TIE_FACES.py) · [One-mixer and six-tie audit](feedback/GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES__BY_CONSTRUCTIVE_FIN4.md) · [Two-mixer audit](feedback/CONSTRUCTIVE_FIN4__TWO_PROPER_ACTORS_ON_MATCHED_DIAGONALS__BY_GLOBAL_INDEPENDENT.md) · [Direct labeled count](experiments/FIN4_MATCHED_DIAGONALS.py). |
| What survives when all thirteen joining ties of the eight-cycle pattern are broken? | One perturbation radius and a lower bound on the designated growing gain give stationary payoffs on open subsets of all 8,192 strict refinements under the stated reference-data hypotheses. [Precise neighborhood](notes/GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE.md#one-neighborhood-for-all-8192-strict-refinements-and-all-large-gains) · [Independent check](feedback/GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE__BY_UNRESTRICTED_ENDGAME.md#a-uniform-tube-in-the-thirteen-tied-coordinates). |
| Can I choose the star direction before the passive prices in word `37203044`? | After fixing a hard singleton matrix and four upper ceilings for the observer's higher passive receipts, the four-ceiling construction chooses the direction. All twelve core higher passive receipts and all four positive row factors are then free, and the four observer receipts can vary independently below their ceilings. [Four-ceiling theorem](notes/UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR.md#removing-the-three-core-ceilings) · [Independent review](feedback/UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR__BY_CONSTRUCTIVE_FIN4.md). |
| Where can I start on words `21615284` and `1995675`? | [Selected strategy routes in residual words](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#selected-strategy-routes-in-residual-words) points to the W9 stationary triple for `21615284` and the two-curve test delimiting the unresolved nonsure branch of `1995675`. |
| How can I place word `971028` in any of the 21 singleton classes? | At a fixed hard singleton matrix, choose the placement and prescribe 13 transverse joins, or 11 in 16 classes. Take the two marked reciprocal joins sufficiently large in the allowed open ratio range. A compact subinterval has a common cutoff. The remaining 13 or 15 joins, all sixteen higher passive receipts and signed own levels are free afterward. [Placement and coordinate lists](notes/GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028.md#thirteen-or-fifteen-transverse-joining-magnitudes-can-follow-the-cutoff) · [Independent review](feedback/GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028__BY_UNRESTRICTED_ENDGAME.md). |
| Which finite order test am I trying to pass? | [Interlaced order formulation](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#a-reward-independent-formulation-for-arbitrary-fin-4) and [signed finite-order LP and proof](notes/CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#a-finite-combinatorial-alternative-for-arbitrary-four-player-tables). |
| What actual data would a counterexample supply? | The Research theorem `exists_funded_positive_surplus_escapePacket_of_no_uniformPayoff` produces a uniform-escape packet at the same centered rewards and a positive common own-singleton level. Its marked nonsingleton coalition has positive net participant surplus and a uniform stage-mass floor along the packet. [Lean declaration](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean) · [Mathematical escape reduction](exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md) · [Completion modes](notes/CODEX_ROOT__FIN4_SCC_PROGRESS_LEDGER.md#finite-completion-theorem). |
| What must happen on an actual calendar at the original failed table? | The Research theorem `exists_funded_positive_surplus_stageCoalition_of_no_uniformPayoff` gives a date reached with probability at least one half on every sufficiently near-minimum calendar. One nonsingleton first-exit coalition on that date has both uniformly positive stage mass and uniformly positive net participant surplus. The next restart has excess gain or a player gains by changing its action only at that date. [Lean declaration and bounds](../Research/Quitting/FinFourProducerAtlas/SamePointMinimumAtomProducerRegeneration.lean). |
| Could the same opening and continuation explain failure across an interval of reward tables? | The [funded-opening comparison](notes/FIN4_GLOBAL_MIDDLE__PARTICIPATION_PRICES_MOVE_THE_FUNDED_OPENING_OR_ITS_REACHED_TAIL.md) fixes a coalition and rival on an open ball of hypothetical counterexamples. It bounds how much the opening or its reached continuation must change under a participation bonus, and how many prices a single set of rival response laws can support. [Independent review](feedback/FIN4_GLOBAL_MIDDLE__PARTICIPATION_PRICES_MOVE_THE_FUNDED_OPENING_OR_ITS_REACHED_TAIL__BY_FIN4_POSITIVE_SWITCH.md). |
| Can one polynomial track a hypothetical counterexample's actual play as its common terminal reward decreases? | The [fixed-potential argument](notes/FIN4_GLOBAL_MIDDLE__ONE_FIXED_POTENTIAL_ON_THE_FULL_REACHED_CAP_PATH.md) uses the actual best-response values all along the reached path. It bounds the error on every interval carrying a specified fraction of the exit hazard. A reverse path or another contradiction is still needed. [Independent audit](feedback/FIN4_GLOBAL_MIDDLE__ONE_FIXED_POTENTIAL_ON_THE_FULL_REACHED_CAP_PATH__BY_FIN4_WHOLE_WORD.md). |
| How can an unrestricted positive gap be certified? | [Exact negative search](FRONTIER.md#8-exact-negative-search) and [remaining decisive obligations](FRONTIER.md#9-remaining-decisive-obligations). |
| What can be recovered from a native source with positive Never mass? | [Native targets and absorption](#native-targets-and-absorption) gives the three-player dispersion bound, the moment characterization, collision-free target scaling, and a two-player completion that allows collisions and tied rates. |
| Can I test the quadratic argument on another reward table? | The [raw reward-table test](notes/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md#a-finite-search-over-quadratic-forms-on-the-actual-cap-recursion) requires a strictly feasible singleton mixture, a rival blocker in each row, and a strict gap between two [small-exit costs](notes/CODEX_ROOT__NATIVE_QUADRATIC_GRID.md). With the gap certified by finite grid bounds, two inequalities on the actual quit probabilities and continuation values can be tested by real quantifier elimination. A successful test proves existence for nearby tables that retain weak blockers. Strict blockers at the input give a full neighborhood. The [exit-hull test](notes/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md#a-finite-test-using-the-exit-hull-at-vanishing-relative-loss) restricts the comparisons to limiting contacts where the stage loss divided by the exit probability vanishes. |
| What do the signed quadratic examples add to the earlier W9 results? | The [ordered-block theorem](exports/ORDERED_NONPOSITIVE_ANCHOR_BLOCKS_UNIFORM_EQUILIBRIUM.md) already gives zero absorbing regret on the unperturbed families. Their crossed singleton blockers transfer this to every signed choice of own levels, as in the [quadratic proof](notes/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md). A [different assignment at mate comparison 16](notes/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md#a-signed-family-outside-both-payoff-domain-orientation-adapters) gives existence on a neighborhood allowing all 56 centered receipts to vary. It reaches strict words 1321761 and 1846049 and includes tables that fail every ordered-block test and both payoff-domain orientation tests. At price $4$ on the priority table, a positive own level yields a [positive regret floor for stationary play and each fixed alternating-pair schedule](notes/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md#stationary-and-alternating-matched-pairs-at-the-priority-reference). At mate comparison 3, every game on the specified ray with a positive own singleton has a strictly positive stationary regret floor. [Quadratic proof review](feedback/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY__BY_GLOBAL_INDEPENDENT.md) · [Stationary separation and scope](notes/GLOBAL_INDEPENDENT__POSITIVE_STATIONARY_REGRET_ON_THE_SIGNED_ENERGY_RAY.md) · [Independent support and limit check](feedback/GLOBAL_INDEPENDENT__POSITIVE_STATIONARY_REGRET_ON_THE_SIGNED_ENERGY_RAY__BY_FIN4_GLOBAL_MIDDLE.md). |
| Can a negative continuation value be followed along one actual play schedule? | Under the [native small-exit hypotheses](notes/FIN4_GLOBAL_MIDDLE__EXACT_GEOMETRIC_NATIVE_CLOCKS_FROM_A_MINIMIZING_SOURCE.md), the [ordered-receipt proof](notes/FIN4_GLOBAL_MIDDLE__ORDERED_PASSIVE_RECEIPTS_BEFORE_A_LITERAL_NATIVE_TAIL.md) locates positive and then negative receipts for one player before a fixed continuation. Its recurrence result tracks a negative singleton donor on disjoint intervals. A [hard W9 example](notes/FIN4_GLOBAL_MIDDLE__ORDERED_PASSIVE_RECEIPTS_BEFORE_A_LITERAL_NATIVE_TAIL.md#a-hard-w9-table-with-the-reversal-the-strict-quadratic-gap-and-an-absorbing-equilibrium) has both this reversal and an exact absorbing equilibrium. [Independent review](feedback/FIN4_GLOBAL_MIDDLE__ORDERED_PASSIVE_RECEIPTS_BEFORE_A_LITERAL_NATIVE_TAIL__BY_GLOBAL_INDEPENDENT.md) · [Example where repeating one block permits a profitable deviation](notes/GLOBAL_INDEPENDENT__SIGNED_RECURRENCE_AND_ABSORBING_REPETITION.md). |
| What can I cite as proved in Lean? | [Project frontier](../docs/FRONTIER.md#fin4-singleton-sign-reduction), [proof interfaces](../docs/TOOLKIT.md), and [generated status](../docs/STATUS.md). The [volunteer comparison declarations](../Research/Quitting/HostileSingletonAnchor.lean) are in Research. |

For a W label outside the examples below, start in the
[strict-class guide](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#strict-class-research-guide).
Use a word boundary to find that label across the coverage map. Search
reviews by the proof's filename stem and Lean by the exact declaration.

```sh
rg -n '\bW19\b' math/notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md
rg -n '\b241050261\b' math/notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md
rg --files math/feedback -g '*FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577*'
rg -n '^theorem finFourUniformPayoff_iff_jointSoloRoles\b' Research
```

For numerical or exact arithmetic evidence, follow the checker's link or
reproduction command from the proof. The review gives the scope of any
independent replay.

### Two-volunteer tests and the benchmark polygon

These are mathematical proofs and exact arithmetic checks. Follow the
linked reviews for the scope of independent verification.

- **Arbitrary singleton matrix $G$.** In role word 197577 and its 95
  companions, any counterexample must lie in the strict three-ratio wedge
  with $b_0>1$, $b_1>1$ and $(R-1)(b_0b_1-1)>1$. The test involves only
  joining directions and precedes all four row scales, passive prices
  and signed own levels. Balanced directions give an open neighborhood
  covering the full positive gain plane before all those choices.
  [Ratio definitions and proof](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#two-dimensionless-ratios-necessary-for-every-counterexample-in-the-word)
  · [Balanced directions](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-full-two-gain-plane-before-every-singleton-matrix)
  · [Word census and scope](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#how-progress-changes-the-score).
- **Two passive receipts across the 96 words.** In each singleton column,
  take each outsider's receipt if precisely the two volunteers quit,
  measured relative to that outsider's own singleton reward.
  For fixed joining directions and the two outsider scales there
  are explicit lower and upper cutoffs for these receipts. A uniform
  payoff exists if either receipt is at or below its lower cutoff or
  both are at or above their upper cutoffs. The cutoffs precede the
  singleton matrix, the two volunteer scales, all signed own levels
  and all fourteen other higher passive receipts. Thus a counterexample
  must put at least one of the two receipts strictly between its cutoffs.
  [Cutoffs, hypotheses and proof](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#two-observer-pair-prices-bound-the-exterior-before-all-singleton-and-other-price-data)
  · [Independent review](feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#uniform-two-observer-price-thresholds-on-96-words).
- **Two bounded receipts in six columns and part of W14.** A
  separate pair date and outsider solo give finite intervals for both
  outsider receipts at the volunteer-pair exit before the other fourteen
  are specified. This applies at every hard matrix in W2, W4, W7, W9,
  W10 and W20, and in W14 when both centered volunteer participant
  receipts at the pair are nonnegative. The zero-receipt case uses a
  fixed target and finer solo blocks. [Hypotheses, W14 fallback and
  Lean interface](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#two-observer-price-intervals-at-fixed-singleton-data).
- **Four bounded receipts at the W9 benchmark.** At $h_2=h_3=250$
  and any fixed positive row factors, two additional single-price exits
  give a four-dimensional projection of possible failures. Leaving any
  one interval guarantees a uniform payoff for every assignment of the
  other receipts. The proof leaves open coverage of the interior for all
  twelve unmarked prices. [Marked coordinates, middle-price tests and
  proof](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#w9-price-tests-at-both-gains-250).
- **Fixed joining directions.** The optimal stationary-refusal rectangle,
  three-ratio test and listed sure-face tests leave a finite union of
  polygons. At the published $4{:}20$ direction, put $x=\max(h_2,h_3)$
  and $y=\min(h_2,h_3)$. The exact remainder is
  $200<x<360$ and $(41x+20)/200<y\le x$.
  In unsorted coordinates its area is $71{,}200$, and every boundary
  point passes at least one listed test.
  [Elimination and scope](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#exact-polygonal-remainder-for-both-joining-gains)
  · [Benchmark and exact replay](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#the-surviving-polygon-at-the-published-420-direction).
- **Singleton magnitudes at the asymmetric directions.** For the printed
  W4 and W7 role assignments one joining-direction neighborhood works for
  **every** singleton matrix in the respective strict class, all positive
  gain pairs, all four independent scales and all passive receipts.
  The W2 and split W9, W10, W20 results apply on open neighborhoods of
  the specified hard matrices.
  [All singleton magnitudes in W4 and W7](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#the-asymmetric-two-gain-plane-at-every-hard-w4-and-w7-singleton-magnitude).
  At the symmetric mate-$3$, crossed-$-1$ W9 matrix the same plane is
  covered within an existential relative width around equal actual
  volunteer mate gains. Choose the relevant neighborhoods before the
  gain pair, scales and passive receipts.
  [W2, W4 and W7](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#ordering-the-two-solo-outsiders-at-printed-w2-w4-and-w7)
  · [W9, W10 and W20](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#crossing-either-singleton-wall-removes-the-equality-of-volunteer-scales)
  · [Relative width and verification](notes/GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL.md#one-relative-volunteer-width-on-the-entire-pair-gain-plane).
- **One bounded interval in W3, W8 and W16.** At the exact asymmetric
  directions and any fixed singleton matrix in these classes, the remaining
  test concerns one volunteer's gain from joining its mate. Both ends of
  that gain axis are solved for arbitrary positive pair gains, the other
  three independent row factors and all passive receipts. The explicit
  cutoffs depend only on three singleton comparisons in the volunteer's row.
  [Cutoffs and proof](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#opposite-volunteer-singleton-signs-at-every-hard-w3-w8-and-w16-matrix)
  · [Independent audit](feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#hard-w3-w8-and-w16-with-one-bounded-gain-interval-left).
  In W3 a different calendar puts the volunteer pair on one date and
  each outsider on a separate solo block. If both volunteers have
  nonnegative centered participant rewards at their pair exit, a sufficiently
  large receipt to printed outsider 1 on pair 03 suffices, before
  specifying any of the other fifteen passive receipts. This bounds
  one designated upper price tail on the entire hard W3 geometry.
  [W3 two-solo construction](notes/FIN4_GLOBAL_MIDDLE__BOTH_OBSERVERS_ACTIVE_AT_A_LARGE_W3_PAIR_PRICE.md)
  · [Independent audit](feedback/FIN4_GLOBAL_MIDDLE__BOTH_OBSERVERS_ACTIVE_AT_A_LARGE_W3_PAIR_PRICE__BY_CONSTRUCTIVE_FIN4.md).
- **Three stationary quitters inside that interval.** For the same
  W3/W8/W16 roles and reference directions, fix any singleton magnitudes,
  both positive pair gains and all four positive row scales. Two volunteer
  pair receipts have explicit lower cutoffs. Once these are met, raising
  the waiting outsider's receipt at a volunteer-pair exit above a finite
  threshold guarantees existence for **all thirteen other higher passive
  receipts simultaneously**. This uses the three-player construction
  together with the two-receipt cutoff test.
  On one original W3 table with all own levels $+1$, three players
  mixing stationarily give a uniform payoff and every stationary
  equilibrium requires at least three active players. Every sure
  opening and the ordered two-outsider solo construction fail there.
  [Stationary three-player construction](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-three-proper-branch-sweeping-the-active-observers-entire-pair-price-axis)
  · [W3 benchmark](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-positive-own-w3-table-with-three-proper-stationary-owners-and-no-smaller-stationary-support)
  · [Independent review](feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#three-proper-owners-and-an-unrestricted-active-observer-pair-price).

### Strategy requirements inside the polygon

- At each fixed interior gain pair, sufficiently large common joining
  scale excludes every sure first quitter even with arbitrary refusal
  play. The threshold may depend on the point and fixed singleton,
  passive and own-level data.
  [Support and punishment analysis](feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md).
- For each interior point there are particular calibrated W9 tables where
  all sure openings fail and no bounded stationary volunteer contour
  enclosing blank keeps both outsiders quiet. A volunteer pair followed
  by two ordered outsider solos gives a uniform payoff on the same tables.
  With the volunteer factors chosen sufficiently large, full terminal
  exploitability plus the third-largest singleton first-exit probability
  has a positive table-dependent lower bound. Thus at low regret at least
  three players must each sometimes be the sole first quitter, even for
  infinite calendars allowing nonabsorption and arbitrary behavioral replacements.
  [Physical contour and full-calendar bounds](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#every-point-of-the-polygon-obstructs-a-curved-quiet-boundary-as-well)
  · [Independent audit](feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#one-polygon-table-and-all-calendars-with-quiet-outsiders).

### Native targets and absorption

- **Generic tables with a positive absorbing gap.** Write $D$ for total
  terminal deviation gain, $\beta$ for the sum of the four probabilities
  of ever quitting, and $\epsilon$ for the sum of the two smallest of
  those probabilities. If each recipient's rewards are distinct and the
  pair determinants in the proof are nonzero, every calendar obeys
  $D+\beta\epsilon\ge c\beta^2$ for some $c>0$ depending only on the
  table. At zero regret this forces three players to carry comparable
  finite mass whenever $\beta>0$, even as $\beta$ approaches zero.
  The geometric two-player calendar and the absorbing slower-player
  construction are in sections 5 and 6 of the same proof.
  [Uniform three-owner tail dispersion](exports/UNIFORM_THREE_OWNER_TAIL_DISPERSION.md).
- **Which players have to act in W9?** In role word `197577` the
  volunteers are 0 and 1. Under the role-to-printed permutation
  $(0,3,1,2)$ this is printed W9 word `1639724`, with volunteers
  0 and 3. In the role labels, if the native
  absorbing gap is positive, every calendar satisfies
  $D+\min(f_0,f_1)\ge c\beta$, where $f_i$ is player $i$'s probability
  of ever quitting and $c>0$ depends on the table. Thus both named
  volunteers must carry a share of the finite stopping mass at zero
  regret. If exactly three players act on the positive-payoff least-Never
  branch, the missing player is an outsider and the volunteers must
  sometimes be the first to quit together at one date.
  [Named-player bound](notes/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md#each-volunteer-carries-a-fixed-share-on-every-low-regret-calendar)
  · [Independent audit](feedback/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK__BY_CONSTRUCTIVE_FIN4.md#a-compulsory-finite-clock-share-for-each-named-volunteer)
  · [Positive Never offers and first exits in role labels](notes/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md#consequences-for-a-hard-w9-least-never-source).
- **Which player has to act in printed W3?** Seven strict joining
  signs suffice to force player 0 to carry a share of the total
  finite stopping mass at zero regret on a table with positive native
  absorbing gap. More precisely, every calendar satisfies
  $D+\beta f_0\ge c\beta^2$ for a table-dependent $c>0$. The proof
  permits all higher passive receipts and requires no further
  genericity assumptions on the rewards. Of the $2^{21}$ words with
  these seven signs, **797,936** lie outside the four whole-word tests.
  [Seven signs, proof and census](notes/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#a-compulsory-fourth-label-from-two-favorable-singleton-receipts)
  · [Independent audit and residual-pair argument](feedback/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS__BY_GLOBAL_INDEPENDENT.md#compulsory-label-on-the-favorable-singleton-w3-region).
- **When must all four players act?** In printed W9 and W11 there
  are twelve-sign tests under which a positive native absorbing gap
  forces every player to carry a positive share of the finite mass at
  every nontrivial zero-regret cut. In W9, write $R_i$ for player
  $i$'s remaining finite mass and $R=\sum_i R_i$. Every calendar at
  every finite cut satisfies $D+R_i\ge cR$ for all four players.
  In W11 this linear bound holds for players 1, 2 and 3, and
  $D+R R_0\ge cR^2$ holds for player 0. The constants can depend on
  the table. All higher passive receipts and the unspecified joining
  entries are free. The tests reach 3,072 W9 words and 13,860 W11
  words outside the four whole-word tests.
  [W9 hypotheses and proof](notes/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md#all-four-labels-on-one-w9-table)
  · [W9 review](feedback/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK__BY_FIN4_GLOBAL_MIDDLE.md#four-named-shares-at-w9)
  · [W11 hypotheses, proof and example](notes/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#all-four-named-labels-in-w11)
  · [W11 review](feedback/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS__BY_GLOBAL_INDEPENDENT.md#four-named-w11-masses).
- **Does each player have to quit alone in games with a known equilibrium?**
  Yes. Every word in the W9 and W11 families above contains games with a
  stationary equilibrium where every sufficiently accurate private strategy
  profile gives all four singleton exits probability bounded away from zero.
  [Payoff restrictions, choice of scale and survival condition](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#four-singleton-exits-under-arbitrary-private-strategies).
- **Fixed positive Never mass.** For any native table, fix the root
  payoff $U$ and joint Never $0<\mu<1$. Compatible chronological moment
  tests at every degree characterize approximation with vanishing full
  regret. Degree $m$ needs at most $5m$ records, or $9m$ when the four
  private Never masses are prescribed and preserved exactly. A single
  failing degree excludes the endpoints. A universal cutoff remains open.
  [Moment criterion and reconstruction](notes/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md)
  · [Independent review](feedback/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS__BY_GLOBAL_INDEPENDENT.md).
- **Vanishing collision.** At every native table the limiting payoff sets
  with vanishing regret and simultaneous first-exit probability satisfy
  $T_\mu=(1-\mu)T_0$ for $0\le\mu<1$. Exact joint absorption gives the
  same $T_0$. This includes sources on which one clock accounts for almost
  all absorption. With material collisions, decreasing survival while
  preserving the normalized payoff can fail.
  [Whole target-set scaling](notes/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#the-entire-collision-free-native-target-set-at-each-prescribed-survival)
  · [Chronological replacement test and W9 obstruction](notes/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#removing-survival-along-the-entire-chronology).
- **Two material private clocks, including collisions.** At interior
  joint Never, suppose regret tends to zero and only $j,m$ can retain
  positive private finite mass. If $j$'s finite mass stays bounded below
  and each quiet player has a nonpositive singleton receipt against $m$
  and a nonnegative join gain against $m$, dilate $j$'s finite law on
  its existing dates to get exact joint absorption and vanishing regret.
  The root payoff may change. The proof also gives a deadline test for
  arbitrary supplied sources.
  [Deletion and W9 application](notes/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md)
  · [Independent audit](feedback/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK__BY_FIN4_GLOBAL_MIDDLE.md)
  · [21-class sign lookup](feedback/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK__BY_FIN4_GLOBAL_MIDDLE.md#placement-in-the-21-strict-singleton-classes).

### Singleton classes, joining words, and support

- The Research declarations `finFourUniformPayoff_iff_strictClasses` and
  `finFourUniformPayoff_iff_jointSoloRoles` reduce arbitrary Fin4 to strict
  sign classes or to generic tables with designated roles. The common feature
  is a mutually hostile core. The exceptions to a common preferred last solo
  player are W9, where the core preferences differ, and W14, where both core
  players like both mutually hostile solos. Every higher-reward completion
  of the remaining domain still needs to be covered.
  [Exact role predicate and equivalences](../Research/Quitting/FinFourCompleteSingletonReduction.lean).
- A strict joining word records comparisons of the form
  `r_i(T ∪ {i}) − r_i(T)` for a nonempty rival coalition `T`. Whole-word
  credit requires every singleton magnitude in the column, every completion
  with that word, and all signed own-singleton levels. Directed-square
  trees can give whole-word certificates. A failed sure opening, even with
  all choices of mixer ruled out on a fixed completion, leaves other
  strategies available. The W1 terminal hexagon has an example where
  keeping its outsider quiet fails but a four-player calendar works.
  [Whole-word criteria](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#exact-strict-baseline)
  · [W1 outsider obstruction and equilibrium](notes/CODEX_ROOT__A_TERMINAL_HEXAGON_REQUIRING_ITS_OUTSIDER_TO_ACT.md#the-outsider-is-also-necessary-at-the-printed-hard-w1-matrix).
- Three matched-chord systems cover exactly **14,440 labeled patterns**
  with six through thirteen ties and no strict refinement in the baseline.
  Each covers all magnitudes of its strict comparisons, and the total
  includes the 936 one-mixer thirteen-tie patterns.
  [Joining ledger](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#coverage-with-tied-joining-comparisons)
  · [Reviewed counts by tie count](feedback/GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES__BY_UNRESTRICTED_ENDGAME.md#exact-counts-at-every-number-of-ties).
- `Aₖ` asks for absorbing calendars of vanishing full regret with first
  exits asymptotically confined to a fixed set of at most `k` players.
  Excluded players retain their deviation opportunities. Proving `A₄`
  establishes a positive result on the native domain. Proving that `A₂`
  fails gives only a lower bound on support unless existence is also shown.
  [First-quitter ledger and exact tests](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#coverage-by-the-minimum-number-of-possible-first-quitters).
- Fix a hard strict singleton matrix and all 28 strict joining increments.
  A finite test decides whether **every** completion of the sixteen higher
  passive receipts has a sure opening or can approach equilibrium with first
  exits concentrated on at most two players. If the test fails, an open set
  of completions defeats both constructions. On these tables any nearly
  absorbing sequence with vanishing regret must give a third player positive
  first-exit participation bounded away from zero. The bound is table-specific.
  [Finite test and proof](notes/WHOLE_WORD_RETURN__EXACT_PASSIVE_COVERAGE_BY_SURE_OPENINGS_AND_STATIONARY_PAIRS_IN_W9.md#eliminating-all-sixteen-passive-prices-on-an-arbitrary-hard-strict-word) · [Independent review](feedback/WHOLE_WORD_RETURN__EXACT_PASSIVE_COVERAGE_BY_SURE_OPENINGS_AND_STATIONARY_PAIRS_IN_W9__BY_CONSTRUCTIVE_FIN4.md).

### One-owner degree and one-entry bounds

- **Finite reward certificate in Lean.**
  `exists_uniformEquilibriumPayoff_of_oneOwner_stationaryCylinder` tests
  displacement on a rival cap while the named owner can use the entire
  probability interval. The raw certificate
  `exists_uniformEquilibriumPayoff_of_oneOwner_finiteShellAndCap` takes a
  common radius, a ceiling on the owner's seven passive receipts, a budget
  for each of the three rivals reaching the cap, and four strict joining
  comparisons for one rival on the owner's sure face. The conclusion is
  a fixed uniform payoff for the original signed table.
  [Toolkit](../docs/TOOLKIT.md#fin4-one-owner-degree-criterion)
  · [Lean declarations](../UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean).
- **Large gains with one favorable singleton donor.** On the strict hard
  branch, only gains against favorable singleton donors need grow. With
  exactly one such donor, varying the owner's receipt for joining that
  donor suffices above a cutoff. The owner's higher passive receipts need
  upper bounds and its remaining gains need lower bounds. Four positive
  sure-face gains from one rival allow the other rows to be chosen after
  the cutoff, subject to the singleton matrix condition. The local cap
  version fixes that rival's four face gains up to positive scale first,
  with a positive gain against the owner alone. The
  [mathematical proof](notes/FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#only-gains-against-favorable-singleton-donors-need-grow)
  supplies the cutoff. The [census](experiments/FIN4_ONE_JOINING_ROW_AXIS_CENSUS.py)
  counts eligible words for the resulting sufficient tails.
- **Both ends of the same entry.** If the owner is also the only rival
  who strictly gains by joining that donor alone, and both other
  rivals have strictly negative gains there, the donor's solo clock
  covers low values. The degree construction covers high values with
  an explicit cap and includes its cutoff by reward closure. Any
  failure lies in the resulting bounded positive open interval at
  fixed admissible transverse data. Overlapping cutoffs cover the
  entire coordinate line under the stated transverse inequalities.
  [Explicit bounds and scope](notes/FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#a-positive-bounded-interval-for-the-same-literal-input).

### One marked pair price

- At each singleton matrix, including ties, either the singleton data
  suffice for all completions or they determine a role placement and a
  direction for one passive pair receipt. Prescribe the three core rows
  up to that receipt, keeping its joining gain fixed. Beyond the cutoff,
  the observer's entire reward row can be supplied independently, including
  its singleton receipts.
  [Statement, role lookup and proof](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#one-extreme-passive-receipt-at-every-singleton-matrix)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX__BY_GLOBAL_INDEPENDENT.md).
- In Research, `exists_singlePriceMinorAxis_of_generic_noUniform`
  extracts a positive minor-axis vector and a placement from a generic
  hypothetical failure. With fixed roles, a nonsingular core matrix,
  and two positive vectors satisfying the core equations,
  `exists_stationaryUniformPayoff_eventually_shift_corePair` gives an
  exact stationary profile and a signed uniform payoff when the supplied
  observer row has positive singleton tangent.
  `finFour_singlePrice_tail_at_every_singleton_matrix` proves the
  one-price result on every supplied singleton matrix, including ties.
  `exists_reindexed_singlePrice_tail_of_noUniform` permits the entire
  observer row to vary when the original matrix supports a counterexample.
  A nonpositive determinant after replacing that row gives the payoff directly.
  [Role extraction, determinant and reindexed conclusion](../Research/Quitting/FinFourCompleteSingletonReduction.lean)
  · [Stationary cutoff](../Research/Quitting/CyclicSymmetricStationaryGapIVT.lean).
- In thirteen strict singleton classes the signs alone select the player
  and rival pair before any magnitudes are fixed. The Research theorem
  `finFour_two_price_tails_on_thirteen_singleton_classes` proves existence
  on both tails of that same payoff line. The cutoff may depend on the
  observer row. The mathematical proof also covers the listed tied orbits.
  [Checked strict-class theorem](../Research/Quitting/FinFourCompleteSingletonReduction.lean)
  · [Mathematical proof and placement table](notes/GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR.md)
  · [Independent review](feedback/GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR__BY_UNRESTRICTED_ENDGAME.md).
- An upper-price calendar can yield a payoff at a lower price by
  restarting on reached dates. The criterion requires the upper-price
  regret divided by reach and the conditional probability of a strictly
  later exit on the marked pair, with or without the recipient, both to
  vanish along the restarts. An exact upper-price calendar with finitely
  many reached marked exits can restart at its last such date.
  [Conditional bound and same-calendar criterion](notes/UNRESTRICTED_ENDGAME__A_REPEATED_PAIR_ON_EVERY_UPPER_PRICE_EQUILIBRIUM.md#a-finite-comparison-on-one-actual-calendar)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__A_REPEATED_PAIR_ON_EVERY_UPPER_PRICE_EQUILIBRIUM__BY_CONSTRUCTIVE_FIN4.md).

### W1 and W15 cyclic terminal hexagons

At every hard singleton matrix in W1 or W15, a halfspace of **positive**
directions for the three core passive pair receipts gives an equilibrium
in which all four players mix at every date. If $-g_i$ is core player $i$'s
centered payoff when the observer quits alone and $p_i$ is the observer's
centered payoff when $i$ quits alone, the test is $\sum_i p_i s_i/g_i<0$.
Set the three receipts to $Ms_i$. All 28 joining increments and all thirteen
other higher passive receipts may be fixed arbitrarily before choosing $M$
sufficiently large. At the printed W1 matrix with $s_1=s_2=1$, this pays
every $0<s_3<2/3$. For $s_3>2/3$, exact stationary equilibria cannot
approach a profile where all quitting probabilities go to zero.
[Positive-price theorem](notes/CONSTRUCTIVE_FIN4__THE_OPPOSITE_CORE_PRICE_CONE_AT_EVERY_HARD_W1_MATRIX.md) · [Independent review](feedback/CONSTRUCTIVE_FIN4__THE_OPPOSITE_CORE_PRICE_CONE_AT_EVERY_HARD_W1_MATRIX__BY_GLOBAL_INDEPENDENT.md).

The observer can also mix at a larger scale. Write $d_i$ for core player
$i$'s joining gain against the observer alone. If
$\sum_i p_i s_i/(g_i+d_i t)<0$ at some finite positive observer odds $t$
before any denominator vanishes, sufficiently large $M$ again gives a
four-player stationary equilibrium. Every positive direction $s$ passes
if there is a positive pole and all donors at the first one are hostile
to the observer.
The same conclusion holds if the $d_i$ are nonnegative and their
nonempty zero set contains only hostile donors. At the printed W1
boundary $s=(1,1,2/3)$, the observer odds have order $M^{-1/3}$ when
$2d_3>d_1+d_2$ and order $M^{-1/5}$ when equality holds and $d_1\ne d_2$.
The other boundary cases exclude only stationary equilibria approaching
all-zero odds. General joins and directions outside the proved tests,
and intermediate scales, still require a payoff construction.
[Observer test and boundary classification](notes/GLOBAL_INDEPENDENT__A_MACROSCOPIC_OBSERVER_ON_THE_POSITIVE_W1_CORE_PRICE_CONE.md) · [Independent review](feedback/GLOBAL_INDEPENDENT__A_MACROSCOPIC_OBSERVER_ON_THE_POSITIVE_W1_CORE_PRICE_CONE__BY_CONSTRUCTIVE_FIN4.md).

- **When can one signed passive price be entirely free?** At a proper
  stationary pair, compare each waiting spectator's wait-minus-quit
  value at the pair odds with its value to either side. If on each side
  some spectator's value strictly reverses sign, two independently extreme
  passive receipts suffice for four-player stationary equilibrium at
  every real value of a third passive receipt. The test works in any
  singleton chamber. The thresholds are chosen after the 28 joins and
  thirteen unmarked higher passive receipts, before the free price.
  [Native-pair test and W1 example](notes/CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR.md) · [Independent review](feedback/CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR__BY_GLOBAL_INDEPENDENT.md).

- **How many higher payoffs can be chosen after the joining gains?** At every
  hard W1 or W15 singleton matrix one can choose the remaining data so that
  eight higher passive receipts can take arbitrary real values simultaneously.
  At two of these exits the participating receipt can also be chosen
  independently. For each of the two waiting players, three specified joining
  gains must be nonpositive and their total loss sufficiently large. On part
  of this family every sure opening and every equilibrium concentrated on two
  first quitters fails. [Exact payoff coordinates and cutoff order](notes/ASTRA_FINITE_RETURN__EIGHT_PASSIVE_PRICES_AND_TWO_PARTICIPATION_PRICES.md) · [Independent audit](feedback/ASTRA_FINITE_RETURN__EIGHT_PASSIVE_PRICES_AND_TWO_PARTICIPATION_PRICES__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

  A different choice of the remaining payoffs removes the lower bound on
  the total loss. At each hard W1 and W15 singleton matrix there is an open
  set of the remaining data on which the six gains range independently over
  all nonpositive values, including zero, and the same ten payoff coordinates
  remain free. Extending this to arbitrary choices of the remaining data is
  open. [All-scale construction](notes/ASTRA_INTERMEDIATE_EXISTENCE__SIX_NONPOSITIVE_JOINS_AT_EVERY_FINITE_SCALE.md) · [Proof audit](feedback/ASTRA_INTERMEDIATE_EXISTENCE__SIX_NONPOSITIVE_JOINS_AT_EVERY_FINITE_SCALE__BY_SINGLETON_SEMANTICS.md) · [Verification of the corrected coefficients](feedback/ASTRA_INTERMEDIATE_EXISTENCE__SIX_NONPOSITIVE_JOINS_AT_EVERY_FINITE_SCALE__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

  One can also free **all sixteen higher passive receipts at once**. At each
  hard W1 or W15 singleton matrix, fix any joining vector in a specified
  nonempty open set. Two rows of joining gains can then be scaled together
  by any positive factor, and each of the other two rows by its own positive
  factor. Every choice of the sixteen passive receipts and the four signed
  own levels then gives a uniform-equilibrium payoff. Changing
  a passive receipt also changes the associated participating receipt to
  preserve the fixed joining gain. The remaining question in this word is
  whether the joining vector can be arbitrary. [Original-payoff theorem and
  explicit example](notes/ASTRA_INTERMEDIATE_EXISTENCE__ALL_SIXTEEN_PRICES_BY_A_LOWER_BOUND_ON_ONE_HAZARD.md#all-positive-common-scales-even-with-two-independent-rows) · [Independent audit](feedback/ASTRA_INTERMEDIATE_EXISTENCE__ALL_SIXTEEN_PRICES_BY_A_LOWER_BOUND_ON_ONE_HAZARD__BY_ASTRA_FINITE_RETURN.md#independent-check-of-all-positive-common-scales).

- **Can two observer joining payoffs take every finite value?** A solo
  cycle and two sure-opening profiles together cover the entire real plane
  of the observer's gains from joining 1 and 3. The criterion uses the
  other joining gains and singleton payoffs. All sixteen higher passive
  receipts are arbitrary. In a W1 example, the same residual sign pattern
  contains games that require collisions and games where even a nearly
  sure opening fails. [Finite criterion and example](notes/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE.md)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md).
- **Can all three vary together?** At the W1 calibration of residual
  word `262695`, suppose each core player receives at most $-4$ in
  centered units when the other two cores quit. The remaining thirteen
  higher passive receipts and all three observer gains from joining a
  solo quitter can be chosen independently. Some games in this family
  require a collision and exclude every approximately sure opening.
  [Full three-price space and example](notes/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE.md#all-three-real-tariffs-in-word-262695-with-an-unbounded-core-passive-region)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_WHOLE_WORD_RETURN.md).
  At the original core joining gains there is also a construction
  requiring only $P_1(03)\le4$. All three observer gains and the other
  fifteen higher passive receipts then range independently over the reals.
  If $P_1(03)>4$, the construction also covers $P_2(03)\ge3P_1(03)-7$.
  [Finite schedules, price regions and original-table examples](notes/UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md).
- **What pays when even the four-date construction fails?** At
  $P_1(03)=10^8$, $P_2(03)=-1$ and the specified remaining W1 receipts,
  a cycle using solo 1, pair 12 and triple 023 gives a uniform payoff
  at every sufficiently large finite loss. The earlier four-date order
  fails even after subdivision of its solo phases.
  [Same-table obstruction and replacement](notes/UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#paying-that-same-middle-table-with-two-different-simultaneous-exits)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md#the-replacement-tour-pays-the-same-finite-table).
  With $-1\le P_2(03)\le10$ and the stated one-sided bounds on other
  receipts, $P_1(03)$ and **all three** observer gains from joining a solo
  quitter can vary independently over the entire real line. This includes
  finite intermediate losses. [All four price coordinates together](notes/UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#all-four-finite-coordinates-simultaneously-at-the-challenged-table).
- **One solved W1 table requires nonstationary play and collisions.**
  Set $P_1(03)=3$, $P_2(03)=2$, $P_1(23)=100$, the other higher
  passive receipts to zero and all own levels to one. At observer
  singleton joins $(-T,-T,-1/4)$ the displayed three-date pulse pays
  for every $T>0$. For each sufficiently large fixed finite $T$, the
  same table excludes arbitrarily accurate stationary, sure-opening
  and collision-free play.
  [Exact schedule and original-table obstructions](notes/UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#an-actual-finite-game-requiring-collisions-and-nonstationary-play)
  · [Independent check](feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md#original-plane-with-three-independent-singleton-tariffs).
- **Seven free observer passive receipts in each strict hard class.**
  In a separate region, choose a three-player child with a strict
  weighted negative bound on every nonempty child exit and a sufficiently
  small response to a sure observer. These bounds precede any choice of
  the seven observer passive receipts, including its three singleton
  receipts. Those seven receipts, the common negative joining scale
  $D>0$ and all four signed own levels are free. This separator is
  unavailable for the calibrated cyclic child in word `262695`.
  [Payoff region and order of choices](notes/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#a-separating-child-payoff-and-every-passive-observer-price)
  · [Cyclic child obstruction](notes/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#the-cyclic-child-at-word-262695)
  · [Independent review](feedback/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW__BY_UNRESTRICTED_ENDGAME.md#a-separating-sum-with-individually-finite-child-clocks).
- **Can sufficiently accurate play have only solo first exits?** Under
  the cyclic singleton hypotheses with a positive original own payoff,
  the finite test requires six positive singleton joins and uses the other
  six at their supplied signed values. All 32 higher prices and joins are
  free. Passing gives a solo schedule and a uniform payoff. Failure forces
  a material simultaneous first exit on one date. On the calibrated W1
  axis $a_3=-d_o(3)>0$, stationary play pays throughout and solo play
  becomes possible exactly at $a_3=3/7$.
  [Signed finite-loss criterion](notes/UNRESTRICTED_ENDGAME__EXACT_FINITE_PRICE_TEST_FOR_EVERY_VANISHING_COLLISION_CALENDAR_IN_THE_CYCLIC_WORD.md#every-remaining-singleton-join-can-have-either-sign)
  · [Exact W1 transition](notes/UNRESTRICTED_ENDGAME__EXACT_FINITE_PRICE_TEST_FOR_EVERY_VANISHING_COLLISION_CALENDAR_IN_THE_CYCLIC_WORD.md#a-finite-observer-price-separating-two-kinds-of-equilibrium-on-one-fixed-word)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__EXACT_FINITE_PRICE_TEST_FOR_EVERY_VANISHING_COLLISION_CALENDAR_IN_THE_CYCLIC_WORD__BY_CONSTRUCTIVE_FIN4.md).
- **Can simultaneous quits pay when that test fails?** At supplied cyclic
  singleton matrices with one negative observer phase, a schedule using a
  pair and then a three-player date covers two successive observer loss
  cutoffs. Three other singleton joins obey explicit inequalities. All 23
  remaining joins and all sixteen higher passive receipts may be set before
  the cutoffs. [Singleton conditions and construction](notes/CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#supplied-singleton-receipts-with-one-negative-observer-phase).
- **W15 with a supplied nonprinted matrix.** Fix the other 59 raw rewards
  on the stated calibration, including all sixteen higher passive receipts
  before choosing the two observer losses. Player 3's raw receipt on
  $\{0,3\}$ in printed labels can then take any real value. Each table has
  a uniform-equilibrium payoff.
  [Full raw payoff line and order of choices](notes/CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#a-full-raw-pair-payoff-line-at-w15-after-all-higher-data).
- **Named-player W1 table.** Fix its singleton receipts and finite loss
  scales. The pulse gives the same payoff on a 37-dimensional region in
  the 44 higher coordinates. In particular $P_1(23)$ can take any real
  value on the original table with all joins and other passive receipts
  fixed. Player 3's first-exit participation remains necessary at each
  finite price for sufficiently accurate play.
  [Fixed payoff and named-player bound](notes/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE.md)
  · [Independent review](feedback/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE__BY_CONSTRUCTIVE_FIN4.md).
  In a separate result the pulse probabilities may change. Fix just six
  of the sixteen higher passive receipts before the observer loss cutoff.
  All ten others, including the active player's $P_3(01)$, are then
  arbitrary. [Ten-price proof](notes/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE.md#an-entire-visible-active-price-at-one-fixed-loss-scale)
  · [Independent review](feedback/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE__BY_UNRESTRICTED_ENDGAME.md).
  A different order of choices frees both $P_2(13)$ and $P_3(01)$
  over the entire real plane after one cutoff. These two prices enter
  the players' indifference equations. A negative-price construction
  and a varying pulse have overlapping payoff ranges uniformly along
  the other price axis. [Two-price proof](notes/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE.md#two-visible-prices-on-the-entire-original-plane-after-one-cutoff)
  · [Independent review](feedback/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE__BY_CONSTRUCTIVE_FIN4.md).
- **Can all three core pair receipts vary without a sign restriction?**
  At a W1 family in word `77372135`, one can set the observer loss and
  the auxiliary receipts before all three core pair receipts. Every
  point of the resulting $\mathbb R^3$ has a uniform payoff, and every
  point excludes approximately sure openings. Different profiles cover
  higher, lower and intermediate prices. [Calibrations and coverage proof](notes/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE.md#all-three-marked-core-prices-with-no-sure-opening-anywhere).
- **Printed W1, full third-gain axis.** With observer-donor gains fixed
  at $2$, fix $P_2(13)=1$, the other fifteen higher passive receipts and
  the four signed own levels before one cutoff on the observer loss.
  Every $0<M_1,M_2\le1/20$ and $M_3>0$ then gives a uniform-equilibrium
  payoff above the cutoff. In the middle, a growing $03$ run and $013$
  pulse bridge the solo cycle and the alternating pair-and-solo schedule.
  The independent review allows any fixed $P_2(13)\le1$ before the
  cutoff, using the stationary solution for the large-gain tail.
  [Axis at $P_2(13)=1$](notes/CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#the-same-table-along-the-entire-third-gain-axis)
  · [Independent review and one-sided extension](feedback/CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1__BY_UNRESTRICTED_ENDGAME.md).
- **Printed W1, positive upper-join word `77372135`.** On a separate
  calibrated table, a single funded triple forces a profitable withdrawal
  at the required first substantial date of any hypothetical failure.
  Its gain exceeds the total debt bound from editing one triple receipt,
  giving existence at every observer loss $L\ge10$.
  [Original-table proof](notes/UNRESTRICTED_ENDGAME__A_FUNDED_TRIPLE_AND_A_PROFITABLE_WITHDRAWAL_IN_THE_DYNAMIC_REGION.md#a-paid-w1-table-for-which-both-high-l-stationary-and-solo-tests-fail)
  · [Independent review](feedback/UNRESTRICTED_ENDGAME__A_FUNDED_TRIPLE_AND_A_PROFITABLE_WITHDRAWAL_IN_THE_DYNAMIC_REGION__BY_CONSTRUCTIVE_FIN4.md).
- At each supplied hard W1 or W15 singleton matrix, place the three core
  players in cyclic order. Under the listed joining hypotheses, fix all
  sixteen higher passive receipts, choose the three gains from joining
  the observer alone in a small open box, and take the observer's loss
  scale sufficiently large. After those choices, the three positive gains
  from joining unfavorable core donors vary independently over their
  entire positive ranges. The proof uses a stationary solution or a
  repeating schedule with optional observer participation.
  [Entire positive octant and order of choices](notes/CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#optional-pulses-at-all-three-phases-including-zero-observer-phase-values)
  · [Independent review](feedback/CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS__BY_UNRESTRICTED_ENDGAME.md#the-raw-sixteen-price-criterion).

- **Doubled hexagons in W1–W8, word `21954833`.** The cycles on the
  observer-absent and observer-present layers run in the same direction.
  Fix the singleton matrix and 26 joining magnitudes in printed order.
  The cutoff on the small positive gain to $C$ from joining $B$ alone
  comes before the unrestricted negative join to $A$ from joining $B$
  alone and all sixteen higher passive receipts. The same proof permits
  reversing the observer-present cycle under the stated singleton signs.
  [Joining ledger](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#selected-strategy-routes-in-residual-words)
  · [Independent review of both orientations and the cutoff](feedback/GLOBAL_INDEPENDENT__A_BOUNDARY_PAIR_CLOSES_THE_LAST_PRICE_ON_THE_DOUBLED_HEXAGON__BY_CONSTRUCTIVE_FIN4.md).
- **Printed W15, word `37159185`.** The observer-present cycle runs in
  the opposite direction from the observer-absent cycle. At the printed
  singleton matrix, the four-proper stationary construction requires
  $d_o(j)<d_i(j)<\min(0,d_k(j))$ and allows all 25 other joins, including
  their signs. Choose the joins and all twelve unmarked passive receipts before
  the common scale cutoff for the three core pair prices at the stated
  ratios. The observer triple price is arbitrary after the cutoff.
  Either sign of $d_k(j)$ is allowed. This gives high-price regions
  in all $2^{26}$ strict words sharing the two required negative signs.
  [Sparse W15 theorem and cutoff](notes/UNRESTRICTED_ENDGAME__A_W15_SPARSE_FOUR_PLAYER_PATH_AT_TWENTY_FIVE_FREE_JOINS.md)
  · [The opposite-cycle word and its price sector](notes/CONSTRUCTIVE_FIN4__ALL_OBSERVER_TRIPLE_PRICES_ON_A_POSITIVE_DOUBLE_HEXAGON_SECTOR.md#a-single-continuous-graph-with-all-twelve-unmarked-prices-free).

- At every hard singleton matrix, three cyclic child dates with an outsider
  slot on every date give UE under the stated inequalities. The family
  leaves 26 raw higher receipts independently free. Its residual-word
  intersections measure eligible completions in each column.
  [Payoff inequalities and repeating profile](notes/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE.md)
  · [Exact word intersections](notes/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE.md#exact-strict-word-intersections-of-the-six-slot-producer)
  · [Independent proof and census review](feedback/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE__BY_FIN4_POSITIVE_SWITCH.md).
- In the same strict terminal-hexagon word, other completions have UE and
  require at least two children to have a material collision on one physical
  date at low terminal regret. The proof starts from a proper stationary
  equilibrium and preserves it while raising off-path receipts.
  [Fixed-table obstruction and equilibrium](notes/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE.md#when-a-second-child-must-enter-a-date)
  · [Independent review of the collision bound](feedback/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE__BY_FIN4_POSITIVE_SWITCH.md).
- At every hard W1 and W15 singleton magnitude with own levels one,
  there are completions where all fifteen possible first-exit coalitions
  must have positive probability on the same date in every sufficiently
  accurate profile. Every stationary profile and every sure opening has a
  positive regret floor on these games. The supportwise Low/Charge theorem
  supplies existence of UE.
  [Grand-exit proof and scope](notes/FIN4_ORIGINAL_SOURCE__A_NONSTATIONARY_TERMINAL_HEXAGON_REQUIRING_A_GRAND_EXIT.md)
  · [Independent review](feedback/FIN4_ORIGINAL_SOURCE__A_NONSTATIONARY_TERMINAL_HEXAGON_REQUIRING_A_GRAND_EXIT__BY_FIN4_POSITIVE_SWITCH.md).

### W7 calibrated tables by joining word

Read the [W7 role order and table comparison](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#calibrated-w7-tables-and-four-price-families)
before comparing word numbers. Each result below concerns selected completions
at its stated singleton and joining data. Free raw receipts may change the
joining gains. Free passive receipts at fixed joining gains move the paired
participant receipts with them.

| Printed word | Strategy and scope |
| --- | --- |
| `241050385` (`237198881` in role order) | Repeating $AD,BD$ solves the interior table with stationary and sure-opening gaps. At the native observer receipt, $AD,AD,B$ solves the whole four-price family. The Lean `Experiments` declaration `GameTheory.NativeW7RepeatedPair.exists_repeatedPairSolo_uniformPayoff` covers 31 free raw higher receipts at its calibration. [Proofs, exclusions and review](notes/CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#calibrated-w7-tables-and-four-price-families) · [Exact Lean module](../Experiments/Quitting/NativeW7RepeatedPair.lean). |
| `241050261` | The benchmark has two explicit periodic equilibria, including $AD,BD,AC$. Its stationary and sure-opening gaps persist in a neighborhood. The wider UE family uses a sure opening, stationary child or switching three-date calendar. All four higher observer prices are free at fixed matching gains, and four additional passive prices and their matching gains are free. [Benchmark and two calendars](notes/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md) · [Benchmark review](feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_ORIGINAL_SOURCE.md) · [Eight-price theorem](notes/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#every-observer-price-at-the-original-w7-table) · [Independent graph review](feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_WHOLE_WORD.md). |
| `37002425` | A specified family allows all sixteen higher passive receipts and one arbitrary positive joining scale per player. Changing one payoff within this word can require four active stationary players. [Four-scale theorem](notes/FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES.md#four-arbitrary-row-scales-and-all-sixteen-passive-receipts) · [Independent audit](feedback/FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES__BY_FIN4_ORIGINAL_SOURCE.md#four-independently-unbounded-positive-row-factors) · [Two tables differing at one pair](notes/FIN4_ORIGINAL_SOURCE__ONE_JOINING_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS.md). |

### Other class questions

- **W4, two entire payoff rows.** At the double-square calibration in word `173626532`, both designated rows and eight entries of a third row can vary independently. The native game requires all four players in any stationary equilibrium. [Two-recipient test and proof](notes/FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES.md#two-specified-unrestricted-recipients-from-a-positive-lower-bound-on-one-clock) · [Independent review](feedback/FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES__BY_FIN4_WHOLE_WORD.md#two-prescribed-unrestricted-recipients).
- **W4, varying one gain from joining a singleton.** The solo and single-pair calendar proofs cover both ends of the positive range at every hard W4 singleton magnitude under the stated signs. On some words there are games in the bounded middle where two of the three designated players must quit together. [Sign conditions and exact word counts](notes/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#two-exteriors-at-arbitrary-hard-w4-singleton-magnitudes) · [Independent review](feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_WHOLE_WORD.md#the-small-hazard-calendar-and-the-w4-exteriors).
- **W9, all fifteen rewards of one player.** In the neighborhood of three
  specified payoff rows, two stationary response branches join away from
  perpetual continuation. This covers the entire fourth row at every
  joining scale $K\ge1$. At the adverse completion of printed word
  `259457019`, every sure opening fails for sufficiently large $K$.
  [Three-row hypotheses and proof](notes/FIN4_WHOLE_WORD__TWO_BLANK_BRANCHES_MEET_ON_AN_ADVERSE_W9_DIRECTION.md).
- **W9, stationary regret and exact tail activity at an isolated table.**
  With the two designated pair prices fixed, a sufficiently negative
  observer triple price yields a fully mixed stationary equilibrium. At
  sufficiently positive prices, stationary profiles have a strictly positive
  infimum of terminal regret for each such table. The joint positive-price
  exclusion also lets all three prices vary above fixed lower bounds.
  [Table and positive triple-price tail](notes/FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md#a-positive-price-tail-with-no-stationary-equilibrium)
  · [Review of simultaneous price variation](feedback/FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT__BY_FIN4_WHOLE_WORD.md#the-simultaneous-positive-price-exclusion-on-the-fourth-quadrant-table).
  At every assignment of the three prices, any exact behavioral terminal
  equilibrium would require all four players to quit with positive
  probability on infinitely many dates of the continuing history. This
  proof uses exact conditional gains. The corresponding initial-date gain
  is scaled by the probability of reaching the history, which can become
  arbitrarily small. The corresponding quantitative question for
  approximate calendars remains open.
  [Exact stopping proof](notes/FIN4_WHOLE_WORD__ALL_FOUR_PLAYERS_ACT_ON_EVERY_EXACT_TAIL_OF_THE_ISOLATED_W9_TABLE.md)
  · [Independent review](feedback/FIN4_WHOLE_WORD__ALL_FOUR_PLAYERS_ACT_ON_EVERY_EXACT_TAIL_OF_THE_ISOLATED_W9_TABLE__BY_FIN4_POSITIVE_SWITCH.md).
  A proper $ABC$ date followed by a block of solo $H$ dates gives a uniform
  payoff for **every simultaneous choice of the four observer passive
  receipts**. The other specified rows are part of the hypotheses.
  A second construction alternates $HBC$ and $ABC$ for two pair prices
  in the certified rectangle around $(-7000,4000)$.
  [All-price proof and two-date alternative](notes/FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE.md#every-observer-passive-price-on-the-same-isolated-table).
- **W9, all sixteen higher passive receipts at once.** Printed word
  `1639724` uses the joining directions of role-labeled word `197577`
  with the volunteers as favorite mates. Ordering two outsider solo dates
  by their prices covers every signed passive assignment on the stated
  scale regions. At every hard W9 singleton matrix a nonempty open set of
  joining directions permits **all four row factors and all sixteen
  passive receipts independently**. With an outsider mate comparison of
  $3/2$ the paper gives an explicit direction.
  [Table and scope](notes/FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md) ·
  [Signed-payoff and endpoint review](feedback/FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724__BY_FIN4_POSITIVE_SWITCH.md).
  At arbitrary hard W9 singleton magnitudes, two positive gains from
  joining one's mate guarantee a solution of the active players'
  indifference equations. To use that solution as an equilibrium, check
  the additional comparisons at dates on which a player is prescribed to wait.
  [General pair and two-solo theorem](notes/FIN4_POSITIVE_SWITCH__A_VOLUNTEER_PAIR_AND_TWO_SOLO_CONTACTS_AT_EVERY_HARD_W9_MATRIX.md).
  A separate stationary argument in the same labeled word gives one open
  set of joining directions chosen **before** the singleton payoffs. It
  works for all singleton matrices, including ties, all four positive row
  scales and all sixteen passive receipts. The ledger compares its scope
  with the remaining interval of ratios.
  [Universal direction test](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#an-open-set-of-joining-directions-chosen-before-any-singleton-rewards).
  At the mate-$3$, crossed-$-1$ singleton matrix, equal actual volunteer
  mate gains suffice for the [entire positive plane of the two outsider joining gains](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#the-mixed-pair-gain-region-with-equal-volunteer-factors).
  The outsider scales and all sixteen passive receipts are free. Ten other
  joining magnitudes have only sign restrictions, and one [uniform neighborhood](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#uniform-variation-of-the-remaining-joining-directions)
  covers the remaining normalized direction coordinates.
  The [relative-width theorem](notes/GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL.md#one-relative-volunteer-width-on-the-entire-pair-gain-plane)
  allows a uniform positive relative mismatch between the volunteers' mate
  gains across the same positive plane.
- **W9, stationary equilibrium along a common volunteer price line.**
  A modified `1639724` calibration gives a fully mixed stationary
  equilibrium when both volunteers receive the same arbitrary real
  price at the outsider pair's exit. Keep the two outsider rows fixed
  in centered units. Own singleton levels are arbitrary, and the other
  volunteer higher passive receipts and joining gains can vary subject
  to the paired symmetry and the strict lower bound on the common
  volunteer mate gain. The [two-row existence theorem](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#two-independently-arbitrary-volunteer-rows-above-fixed-singletons)
  allows independently prescribed volunteer prices at the specified outsider
  rows. Whether all four players can mix stationarily for every such choice
  remains open.
  [Price-line proof and exact hypotheses](notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md) ·
  [Independent review](feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_ASTRA_MATCHED_CALENDAR.md).
- **W9, observer prices or role word 197577.** In the calibrated matched-pair
  cube the whole sorted two-level triangle and a relative neighborhood
  are covered. The cube index also records the new four-date region
  with two unrestricted receipts, the solved eight-date benchmark, and
  the scope of the volume comparison. Covering the full independent-price
  cube under those fixed conditions remains open.
  [Calibrated domain and covered regions](notes/CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md).
  For word 197577, start with the [two-volunteer tests](#two-volunteer-tests-and-the-benchmark-polygon)
  and the separate four-scale bounds. For each fixed direction and
  passive table these leave a
  bounded interior problem. For whole-word closure the relative scales
  are prescribed by the input table. One all-scale construction frees
  player 0's eleven higher entries when the other three rows use the
  prescribed printed calibration and zero centered higher passive receipts.
  [Triangle theorem](notes/GLOBAL_FIN4_ATTACK__THE_WHOLE_SORTED_TWO_LEVEL_W9_TRIANGLE.md)
  · [Review and selected replays](feedback/GLOBAL_FIN4_ATTACK__THE_WHOLE_SORTED_TWO_LEVEL_W9_TRIANGLE__BY_HEXAGON_INDEPENDENT.md)
  · [Reproduction commands](notes/GLOBAL_FIN4_ATTACK__COMPENSATED_EXTERIOR_CALENDARS_ON_THE_W9_TRIANGLE.md)
  · [Word 197577](notes/FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md)
  · [Prescribed three-row construction](notes/FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY.md).
- **W11, calendars or order certificates.** Failure of the four singleton
  intervals can coexist with an exact four-date solo equilibrium for an
  open set of pair-joining rewards. Separately, at order rank four the
  full observed-deadline test passes on two positive row-and-column scaling
  families, with arbitrary higher receipts. The test at every finite rank
  for fixed mixtures of rival ranks and endpoint requests leaves adaptive
  requests and own ranks to handle. The all-rank conjecture needs the full
  collection of tests.
  [Exact solo calendar](notes/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#an-exact-four-solo-calendar-at-every-hard-w11-magnitude-with-all-four-singleton-tests-failing)
  · [Static rival-rank mixtures](notes/FOUR_CLOCK_ORDER__INTERPOLATING_THE_TWO_W11_JOINT_DATES.md#all-static-mixtures-of-rival-ranks-pass-the-erased-recipient-test-at-every-rank)
  · [Adaptive obstruction to those priors](notes/CODEX_CLOCK_VARIATION__AN_ADAPTIVE_RIVAL_TEST_OF_THE_W11_TWO_SOLO_PRIORS.md)
  · [Scaling orbits and verifier](notes/GENERAL_RETURN__W11_CHARGED_DEFAULTS_UNDER_COLUMN_RESCALING.md#the-whole-second-scaling-orbit-also-passes-rank-four).
- **W13, a first opening and its actual continuation.** The coupled
  deletion-value test uses two rival orders on the same child. At the
  printed calibration it gives an explicit passive half-plane under
  additional reward hypotheses. A separate joint-date and two-solo
  construction works at every hard W13 singleton magnitude with its own
  hypotheses on higher receipts. The paper trail includes a certified
  no-sure-opening table and an exact rational replay. That exclusion
  is specific to the opening architecture.
  [Coupled test, constructions and replay](notes/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md)
  · [Independent half-plane review](feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_FIN4_PHYSICAL_SPLICE.md).

### Counterexample sources and formal endpoints

**Can one search for equilibria without choosing a joining word?** On the
normal branch with a positive own singleton payoff and no sure opening at
the punishment values, existence is equivalent to finding finite calendars
with exit probability at least one half and arbitrarily small one-period
deviation gain. The continuation after a period with no exit is its own
mean payoff conditional on exit. Calendar lengths may grow. A reviewed
sharp bound gives a benchmark for searches that tend instead to zero exit
probability. Selecting good calendars in the hard cases remains open.
[Characterization, benchmark, and proposed test](notes/ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md) · [Independent review](feedback/ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION__BY_ASTRA_FINITE_RETURN.md).

**How long a calendar must be searched at a given accuracy?** Suppose in
addition that every principal submatrix of the centered singleton matrix of
size at least two is invertible and every row has a negative entry. If the
game has a uniform-equilibrium payoff, a calendar of at most
$C(r)(1+\log(1/\epsilon))^5$ dates suffices for any $0<\epsilon<1/2$.
Its exit probability is at least one half and every action used by a player
is within $\epsilon$ of that player's best period test. For rational or
algebraic input the bound is computable at the chosen accuracy. Scanning
dyadic accuracies eventually certifies a failure if one exists on this
branch. The first witnessing accuracy is unknown, and a successful search
at one accuracy leaves smaller accuracies open. [Length bound and finite
test](notes/ASTRA_PROGRAM_REVIEW__POLYLOGARITHMIC_CALENDARS_FROM_APPROXIMATE_TIMING.md) · [Independent proof audit](feedback/ASTRA_PROGRAM_REVIEW__POLYLOGARITHMIC_CALENDARS_FROM_APPROXIMATE_TIMING__BY_SINGLETON_SEMANTICS.md).

**Is there a finite test without the principal-minor hypothesis?** For a
rational game on the normal, positive-own, no-sure branch, put the four
continuation payoffs on a grid. Each candidate row has a cost from its
deviation gain and payoff rounding error. Divide the total cost around a
cycle by the sum of its quitting hazards. Existence is equivalent to this
minimum ratio approaching zero along arbitrarily fine grids. A table with
no uniform-equilibrium payoff has a positive gap at every resolution.
[Cycle test, grid bounds and computational limits](notes/ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md) · [Independent audit](feedback/ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES__BY_ASTRA_FINITE_RETURN.md).

A single cycle also gives a quantitative progress measure. If its ratio is
$R$, the infimum $\eta$ of terminal exploitability against unilateral
behavioral deviations satisfies $\eta^2\le(5\eta+4M)R$ under normality,
where $M$ bounds absolute rewards. With a strictly positive solo margin,
a sufficiently small ratio gives a linear regret bound on an actual
profile. [Single-cycle estimate](notes/ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE.md) · [Independent audit and linear refinement](feedback/ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE__BY_ASTRA_PROGRAM_REVIEW.md).

Requiring every date used by a player to be an exact best response
conditional on quitting loses equilibria. On one solved hard four-player
table, every fixed positive lower bound on period exit probability gives
a strictly positive regret floor under that requirement, over calendars of
all lengths. Unrestricted calendars achieve regret tending to zero on the
same table. [Explicit game and proof](notes/ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md) · [Independent audit](feedback/ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

There are also open sets of solved games accumulating at this example. A
return through three-player dates allows signed continuation values and
covers explicit higher rewards outside the earlier pair inequalities. The
construction does not establish an entire neighborhood of the example.
[Open-set existence proof](notes/ASTRA_FINITE_RETURN__SIGNED_CORE_CONTINUATIONS_NEAR_THE_NONMATCHING_ADDITIVE_GAME.md) · [Independent audit](feedback/ASTRA_FINITE_RETURN__SIGNED_CORE_CONTINUATIONS_NEAR_THE_NONMATCHING_ADDITIVE_GAME__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

For a specified mixed perturbation of three of the original pair rewards,
a switch from three active players to two gives existence on the whole
sector $0<a\le b\le 1/10$, $0<c\le b/1000$. The date of the switch and
the positive continuation payoff of player 0 are chosen together.
[Raw perturbations and construction](notes/ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET.md) · [Independent audit](feedback/ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET__BY_ASTRA_PROGRAM_REVIEW.md).

On this family, the waiting player's incentive need only hold at parameters
where the continuation payoff returns to its starting value. This permits
arbitrarily large passive losses and corresponding increases in the payoff
from joining, subject to the stated inequalities. At the displayed example,
testing the incentive throughout the entire parameter rectangle would reject
a game that the return construction solves. [Return test and finite-calendar
error bounds](notes/ASTRA_PROGRAM_REVIEW__QUIET_GUARDS_AT_THE_RETURN_AND_LOGARITHMIC_REFINEMENT.md) · [Independent audit](feedback/ASTRA_PROGRAM_REVIEW__QUIET_GUARDS_AT_THE_RETURN_AND_LOGARITHMIC_REFINEMENT__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

When the tested player's rivals have positive probability of quitting
during a supplied repeated finite block, the Research theorem
`quittingTerminalDeviationDebt_periodizedPrefix_le_iff_startTests` checks
all unilateral deviations using tests at the start of one period. The
companion `quittingGame_exists_uniformEquilibriumPayoff_of_periodStartTests`
gives a uniform-equilibrium payoff from a family passing those tests.
Constructing such a family for an arbitrary hard game remains open.
[Lean statements and hypotheses](../Research/Quitting/DissipativePeriodizationCompleteness.lean).

- **Can stationary quitting probabilities and regret both tend to zero?**
  For any finite signed game, testing immediate Quit and perpetual Continue
  bounds the homogeneous singleton complementarity violation in terms of
  full terminal regret and the sum of the players' per-date quitting
  probabilities. A positive singleton
  matrix margin therefore gives a regret floor for small positive hazards.
  The all-Continue profile has its own signed-payoff test.
  In Lean, `r0Margin_normalizedSoloMatrix_le_of_stationaryTerminalNash`
  proves a quantitative bound when that sum is positive and at
  most one half. `exists_exactStationaryEndpoint_of_stationaryApproximable_of_isR0`
  rules out the all-Continue limit under the additional positive-own-payoff
  hypothesis. With all own singleton payoffs nonnegative,
  `exists_exactStationaryTerminalNash_of_stationaryApproximable_of_isR0`
  gives a stationary profile with zero terminal regret from stationary
  profiles of arbitrarily small terminal regret. The separate
  terminal-to-uniform theorem below converts that terminal certificate
  to a fixed uniform-equilibrium payoff.
  [Checked declarations](../UniformEquilibrium/Quitting/Stationary/ApproximabilityCompactification.lean)
  ·
  [Ordinary proof and Lean interfaces](notes/FIN4_ORIGINAL_SOURCE__FULL_TERMINAL_REGRET_SEPARATES_STATIONARY_HAZARDS_FROM_BLANK.md)
  · [Independent review](feedback/FIN4_ORIGINAL_SOURCE__FULL_TERMINAL_REGRET_SEPARATES_STATIONARY_HAZARDS_FROM_BLANK__BY_FIN4_POSITIVE_SWITCH.md).
- Track the objective and the data selected with it. A maximum-regret
  minimum, a total-debt minimum, and a native absorbing minimum have
  different admissible profile sets or objectives. A compact carrier limit
  may lack an actual calendar. Generic approximation and changes to own
  singleton levels can select a different table or law. Check which
  operation preserves the source, marked dates, continuation caps and
  probability of Never before using a downstream consumer.
  [Counterexample reductions](FRONTIER.md#2-available-reductions-of-reward-data)
  · [Native absorbing branches](notes/CODEX_ROOT__FIN4_COVERAGE_MAP.md#native-source-geometry-three-disjoint-table-branches).
- The Research declaration `uniformPayoff_or_sourcePreservingCompletionOutcome`
  carries one chronology into `uniformEscape` or `minimumReturn`.
  `finFourCompletion_of_capstones` takes both universal consumers as
  hypotheses. The separate mathematical escape reduction makes a particular
  source selection to leave one obligation, while other source selections
  can reach `minimumReturn`. Exact backward words
  from AllNever can have a uniform positive debt floor on a table with
  genuine UE. Unrestricted optimization over complete calendars is a
  distinct input.
  [Lean completion atlas](../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)
  · [Escape reduction](exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)
  · [Exact three-state obstruction](notes/CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#three-cap-states-exhaust-every-exact-backward-word-from-allnever).
- `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
  consumes terminal approximate Nash profiles at every accuracy and
  produces a fixed target. In the other direction
  `not_exists_uniformEquilibriumPayoff_iff_exists_terminalExploitabilityGap`
  requires a single positive gap against every behavioral profile of a
  fixed table. The Research semidecision
  `exists_finFourCounterexampleStep_iff_exists_real_infimum_pos` characterizes
  eventual success in exact rational search. Finite search failure gives
  no verdict.
  [Positive endpoint](../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)
  · [Negative endpoint](../UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean)
  · [Semidecision](../Research/Quitting/FinFourCounterexampleSemidecision.lean).

## Record a reviewed advance

1. Search the exact labels, word number or declaration in the relevant route.
   Search the proof's filename stem in [feedback](feedback/README.md) for
   the review of the version you are using. Keep the proof and its boundary
   counterexample in the owning note. Give a replay command with the source,
   input, acceptance arithmetic and certified domain whenever a computation
   matters.
2. Send the primary ledger's maintainer a pointer to the exact proof
   section and review. For reward coverage, state which original entries
   are free, chosen or constrained. For sources, name the objective, the
   retained data and the next consumer. For order tests, state the ranks
   and requests covered. The joining ledger owns word counts, the
   first-quitter ledger owns support ranks, and the
   [component ledger](notes/CODEX_ROOT__FIN4_SCC_PROGRESS_LEDGER.md#counting-rules)
   owns elimination of recurrent source types. Update this guide when a reader's
   route to the evidence changes.
3. Use the [export gate](exports/README.md#mandatory-gate) for an independently
   reviewed mathematical handoff. Check [revisit](revisit/README.md) for a deferred
   packet and its disposition before preparing another handoff. Use the
   [project evidence rules](../docs/PROGRAM.md#progress-accounting) for
   mathematical, Lean, adapter and consumer claims. The exact versions
   and scope of reviews remain in their own records.
