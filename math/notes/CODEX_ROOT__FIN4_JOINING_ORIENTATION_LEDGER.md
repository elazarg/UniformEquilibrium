# Fin4 progress by the 28 joining comparisons

## Current approach and later review

The [general four-player existence proof](../formalized/UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md)
covers every joining word and magnitude, including ties. This ledger
measures what can be proved by the more specialized tests below.
Residual counts measure the limits of those tests. They leave no
additional existence cases for the general proof.

The 21 singleton classes certify exhaustiveness and identify which
singleton geometry a proof needs. The [Lean reduction and class
map](CODEX_ROOT__FIN4_COVERAGE_MAP.md#fin4-handoff) explain why solving
all 21 would settle Fin4. Their closure count is too coarse to track
day-to-day progress. A theorem uniform in the singleton matrix counts
once, with scope “all 21.” Name individual columns when their geometry
changes the conclusion.

For a numerical comparison between classes, normalize the centered rewards
to $[-1,1]$. For each game take the infimum, over absorbing independent profiles, of
the largest unilateral gain, then take the supremum over games in the class.
The certified upper bounds range from $1/16$ in W9 to $1/8$ in W18–W21.
A bound of zero would close its class. These bounds do not order the
unknown true suprema. [Class bounds and exact checker](CODEX_ROOT__FIN4_COVERAGE_MAP.md#which-cases-count-toward-completion).

Measure progress by what remains possible after a proof:

- For existence across an entire joining word, update the deduplicated
  [baseline](#exact-strict-baseline) when a new whole-word test is counted.
  A cell is complete only when its certified regions cover every allowed
  reward magnitude and signed own level.
- For existence on part of a word, give the remaining inequalities and
  say which inputs were fixed before the cutoffs. In 96 words, one of
  two outsider receipts must lie in a bounded interval. Six singleton
  geometries let us bound **both** receipts before setting any passive
  price. A seventh admits a rectangle after four volunteer prices are
  fixed. Those are distinct advances even though neither closes a
  whole word. [Two-receipt tests](../FIN4_RESEARCH_GUIDE.md#two-volunteer-tests-and-the-benchmark-polygon)
- For a necessary property of a hypothetical counterexample, name the
  branch excluded and the surviving branches. A proof forcing all four
  players to act removes three-player sources under its hypotheses;
  the affected words remain open for existence. [Native source restrictions](../FIN4_RESEARCH_GUIDE.md#native-targets-and-absorption)

One cross-class test uses the six pairs, four triples and grand coalition.
For each coalition sum its members' receipts above their own singleton
receipts. If all eleven sums are nonpositive, the original signed table
has a uniform-equilibrium payoff. A positive sum leaves that table for
other tests. This is one exclusion stated in the original rewards, with
no increase to the whole-word count.
[Original-table theorem in Lean](../../docs/FRONTIER.md#fin4-singleton-sign-reduction)

Another cross-class test asks whether two independent one-stage
profiles can satisfy four sign conditions for each chosen set of
players. Failure on one set certifies equilibrium with every other
reward row free. A directed cycle of sole positive singleton suppliers
gives an application at 8 strict patterns and 63 tied patterns, subject
to conditions on the cycle players' higher rewards. Every residual
strict joining word also admits some choice of magnitudes passing all
the two-profile existence tests simultaneously. The whole-word count
therefore stays fixed. [Witness conditions and word-level limitation](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md) · [Cycle theorem, labels and census](ASTRA_FINITE_RETURN__ISOLATED_SUPPLIER_CYCLES_AND_THE_SINGLETON_CENSUS.md).

In each of the 21 strict and 95 tied singleton patterns, choose two
players who each lose when the other quits alone. Fix all 16 singleton
receipts. Of the 44 higher receipts, 32 are free subject only to
positive premiums for these two players when they quit together.
The other twelve are their remaining participating receipts. The proof
gives a nonempty open set of these twelve, chosen independently of the
two outside players' rows, that works for every choice of those rows.
Some completions rule out a sure Nash opening at any continuation.
The restrictions on those twelve receipts leave the whole-word count unchanged.
[Pair selection and proof](ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#two-entirely-unrestricted-rows-by-extending-the-pair-response) · [Independent audit](../feedback/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES__BY_HALCYON.md#two-entirely-unrestricted-rows).

Testing every equilibrium at one continuation yields an open existence
region above every fixed singleton matrix, including ties. After the
28 joining differences are chosen in a specified open set, eight
participating triple receipts and all four grand receipts are arbitrary.
The four other participating triple receipts may take any values up to
their respective own singleton levels. The paired passive receipts are
determined by the differences. No sure stage equilibrium is available
anywhere in this family. [Exact quantifiers, cyclic order and index proof](ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX.md#global-determinant-and-an-open-set-before-any-higher-offers) · [Independent audit](../feedback/ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX__BY_ASTRA_PROGRAM_REVIEW.md).

The tree theorem below shows what the word count measures: its 19,200
additional cases hold for all magnitudes and are disjoint from the
earlier certificates. The W1 hexagon shows where that measure stops.
Even with the singleton matrix and word held fixed, one completion
requires nonstationary play and another admits a full-support stationary
equilibrium. For work inside a word, use a fixed singleton
matrix when comparing examples, and record which equilibrium constructions
each example admits or rules out. Whole-word counts measure sign
patterns; they assign no probability or volume to the payoff tables.

### A bounded interval for one original participating payoff in all 21 classes

The singleton comparison signs select a player $i$ and a rival $j$.
Fix the other 59 original rewards.
If $i$'s payoff when exactly $i,j$ quit is sufficiently low or
sufficiently high, the game has a uniform-equilibrium payoff. Thus only
a bounded interval on this line can contain a counterexample. Both ends
vary **one original table entry** and keep the corresponding passive
receipt fixed. The bounds may depend on the 59 fixed entries.

The entry is selected before **any numerical payoff**. At W6 and W18
the proof selects player 2's receipt on the pair $\{2,3\}$ in the
printed labels. When that receipt is sufficiently negative a small
solo quitting probability for player 3 pays, and a positive singleton
inverse column supplies the other tail. The sign lookup also succeeds
on all 95 surviving orbits with tied singleton comparisons. If the
supplied singleton matrix already gives existence for every completion,
any entry works. The
separate two-tail Lean theorem in 13 classes shifts a passive receipt
and its matching participating receipt together.
[Original-payoff theorem and complete sign replay](UNRESTRICTED_ENDGAME__ONE_LARGE_CORE_ENTRY_AND_INDEPENDENT_ONE_SIDED_PRICES.md#a-single-literal-participating-pair-price-at-every-singleton-matrix) ·
[Independent tied-face census](../feedback/UNRESTRICTED_ENDGAME__ONE_LARGE_CORE_ENTRY_AND_INDEPENDENT_ONE_SIDED_PRICES__BY_GLOBAL_INDEPENDENT.md#both-tails-of-one-actual-participating-pair-on-every-surviving-face) ·
[Independent role and boundary-root audit](../feedback/UNRESTRICTED_ENDGAME__ONE_LARGE_CORE_ENTRY_AND_INDEPENDENT_ONE_SIDED_PRICES__BY_CONSTRUCTIVE_FIN4.md).

The Research theorem
`finFour_native_participant_tails_at_every_singleton_pattern` proves
the conclusion in Lean for **every original singleton matrix**.
It selects the ordered pair from the positive and nonnegative masks
before the reward table is supplied. For that table the same finite
bound on absolute price works for both tails. The selected role order
uses a full inverse column for one tail and either a volunteer or a
three-core construction for the other.
[Lean theorem](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Independent sign replay](../experiments/FIN4_PARTICIPANT_VOLUNTEER_OR_CORE.py).

### A three-price region in seventeen singleton classes

At every potentially failing singleton matrix in **17 of the 21 strict
classes**, select an observer and label the other three players as the
core. For each core player mark its receipt when the other two core
players quit together. The core singleton data specify a direction of
increase or decrease for each of these three prices. Fix the 21 core joins,
the nine other higher core passive receipts and the core own levels.
There is a common finite cutoff such that the game has a uniform payoff
whenever the three marked prices follow those signs and the **sum of their
absolute values** exceeds the cutoff. Any two prices may be zero.
Keeping the three joining increments fixed adjusts the corresponding
participating receipts along with the passive ones.

All fifteen original receipts of the observer may be chosen **after**
the three prices, including the observer's singleton comparisons. The
same proof works on an open neighborhood of the closed triangle of price
directions. The covered strict classes are W1–W5, W7, W8, W10, W12–W17
and W19–W21. The sign checks also give 30 of the 46 surviving one-tie
orbits, 18 of 39 two-tie orbits and 3 of 10 three-tie orbits. The
opposite signs and the bounded middle remain available to other tests.
This is one reviewed mathematical result across the classes.
[Payoff theorem and reproducible sign census](UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW.md) ·
[Independent analytic review](../feedback/UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW__BY_WHOLE_WORD_RETURN.md) ·
[Independent boundary and census check](../feedback/UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW__BY_CONSTRUCTIVE_FIN4.md).

There is a stronger, one-sided payoff test at these placements. Each
core player's four higher passive receipts and seven joining increments
have prescribed favorable directions. Bound only the amount each may go
in its opposite direction. One common cutoff now precedes all 33 favorable
amounts. It suffices that **one of twelve** core-only coordinates crosses
the cutoff in its favorable direction. For each player these are the
passive receipt when both core rivals quit, and the gains from joining
either core rival or both. The other favorable amounts are independent
and have no upper bound. The observer's entire row is still arbitrary.
In placements with only one eligible row the corresponding statement
allows that row's eleven favorable amounts and bounds the other core
rows on both sides. [Theorem and inequality on a supplied game](UNRESTRICTED_ENDGAME__ONE_LARGE_CORE_ENTRY_AND_INDEPENDENT_ONE_SIDED_PRICES.md) ·
[Review of the finite-payoff inference](../feedback/UNRESTRICTED_ENDGAME__ONE_LARGE_CORE_ENTRY_AND_INDEPENDENT_ONE_SIDED_PRICES__BY_GLOBAL_INDEPENDENT.md).

### One extreme passive receipt at every singleton matrix

Fix the four-player singleton matrix in its actual labels, including
any ties. Either its singleton data already give existence for every
completion, or they select four roles $o,j,n,p$ and a direction
(positive or negative) for **one** centered payoff: what $j$ receives
when $n$ and $p$ quit together. Prescribe the three core players'
joining gains and their other higher passive receipts. Varying the
marked receipt while holding its joining gain fixed also varies $j$'s
receipt when $j,n,p$ quit together by the same amount. Once the marked receipt is
sufficiently far in the selected direction, the game has a signed
uniform-equilibrium payoff for **every** payoff row of $o$.
All fifteen of $o$'s original receipts may be set after the cutoff,
even after the extreme receipt itself is chosen. This includes all
four singleton receipts and allows their comparison signs to change.
If the replacement singleton row makes the determinant nonpositive,
the singleton test already gives existence. In the positive case
the same stationary construction works. All signed own levels are allowed. The same roles
work for every joining pattern at that matrix. The opposite direction
and the intermediate range can still contain uncovered tables.

The proof follows a continuous family of best responses of $j,n,p$.
At one end all three mix and $o$ waits. If $o$ would gain by quitting
there, waiting is strictly better near the other end, where all quit
probabilities approach zero in proportions determined by the singleton
matrix. Somewhere in between $o$ is indifferent and all four mix.
The roles are available on all 21 surviving strict singleton sign
orbits and all 95 surviving orbits with ties.
[Mathematical theorem, role tables and exact replay](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md) ·
[Independent proof and scope check](../feedback/UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX__BY_GLOBAL_INDEPENDENT.md).

Lean checks `finFour_singlePrice_tail_at_every_singleton_matrix` for
every supplied matrix, including ties. Under this unconditional theorem
the observer's higher receipts may follow the cutoff while the singleton
matrix stays fixed. If the matrix admits a counterexample,
`exists_reindexed_singlePrice_tail_of_noUniform` permits replacing
all fifteen observer receipts, including the singletons.
The same module proves that a nonpositive singleton determinant
suffices for original-game existence, including at singular matrices.
[Checked Research reductions](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Stationary construction under a positive singleton tangent](../../Research/Quitting/CyclicSymmetricStationaryGapIVT.lean).

In **W1–W4, W7, W9–W14, W17 and W20**, the strict signs alone select
a player and rival pair before any magnitudes are fixed. The Research
theorem `finFour_two_price_tails_on_thirteen_singleton_classes` proves
existence on **both tails** of that same payoff line. The cutoff may
depend on the singleton rewards, 28 joins and other fifteen higher
passive receipts, including the observer's data. The mathematical
argument also covers 32 of the 46 surviving one-tie singleton orbits,
28 of the 39 two-tie orbits and 7 of the 10 three-tie orbits.
[Checked strict-class theorem](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Mathematical proof and role lookup](GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR.md) ·
[Independent calculation](../feedback/GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR__BY_UNRESTRICTED_ENDGAME.md).

An equilibrium at a higher price can also constrain the middle of the
line. Set $Y=P_j(np)$, keep $d_j(np)$ fixed, and let $Y_1>Y_0$. On an
actual calendar at $Y_1$ with maximum terminal regret at most $e$, let
$r_s$ be the probability of reaching date $s$ and $E_m$ the probability
of exiting on date $m$ with exactly $np$ or $jnp$. On a reached date,
restarting that same calendar gives maximum regret at $Y_0$ at most
$(e+(Y_1-Y_0)\sum_{m>s}E_m)/r_s$. Thus any failure below an upper-price
equilibrium forces recurring exits involving this particular pair on
that equilibrium. The reaches of these dates can decrease. The estimate
also gives a lower-price payoff from a sequence of restarts if both
the normalized regret and the conditional future pair exposure vanish.
[Deadline comparison and quantitative bound](UNRESTRICTED_ENDGAME__A_REPEATED_PAIR_ON_EVERY_UPPER_PRICE_EQUILIBRIUM.md).

There is a concrete obstruction inside the W1 price line. At
$P_1(23)=P_0(123)=-1/3$ in the given table, every stationary profile
and every sure opening fails. Cycling through players 1, 2 and 3,
with only the designated player quitting with probability $1/2$ on
its date, gives the signed payoff $(4/7,1,2,1)$. With the same
singleton matrix and the same twelve singleton joining gains, this
calendar still works at every higher passive price. Even after a
unilateral deviation it only reads singleton exits and the deviator's
receipt from quitting together with the scheduled player.
[Finite table and three-date equilibrium](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md) ·
[Independent payoff and obstruction check](../feedback/CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS__BY_GLOBAL_INDEPENDENT.md).

### Three cyclic joining gains at W1 and W15

A separate family at the printed W1 matrix connects games requiring
nonstationary play to games requiring simultaneous exits. For each
of the three core players let $M_h>0$ be its gain from joining its
unfavorable core donor. Under the stated calibration of the other
receipts, the cyclic schedule pays whenever $\max_h M_h\le1$.
A stationary three-player profile pays whenever
$\min_h M_h\ge13/15$ or $\max_h M_h\ge1000$. A fourth joining
gain and nine higher core passive receipts are independently free.
In particular every common scale works if the largest of the three
gains is at most $15/13$ times the smallest. The mixed region missed
by these tests lies in a bounded cube.
[Calibrated family and small-gain obstruction](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#a-four-gain-transition-from-singleton-exits-to-compulsory-collisions) ·
[Independent upper bound using the largest gain](../feedback/CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS__BY_UNRESTRICTED_ENDGAME.md).

At printed W1 there is also a full third-gain axis with all three
observer-donor gains fixed at $2$ and negative joins on the larger
observer-containing rival sets. Fix $P_2(13)=1$, the other fifteen
higher passive receipts and the four signed own levels before choosing
one observer loss cutoff. Above it, every $0<M_1,M_2\le1/20$ and every
$M_3>0$ gives a uniform-equilibrium payoff. A growing run of $03$ dates
and a $013$ pulse cover $1\le M_3\le12/5$, overlapping the solo cycle
below and the alternating $13$ pair and solo $2$ above. The independent
review extends the axis to every fixed $P_2(13)\le1$ before the same
order of choices, using the large-gain stationary solution for the
unbounded tail. This covers a region of one joining word at one
singleton matrix.
[Axis at $P_2(13)=1$](CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#the-same-table-along-the-entire-third-gain-axis) ·
[Independent review and one-sided extension](../feedback/CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1__BY_UNRESTRICTED_ENDGAME.md).

The growing-pair construction also works at a supplied cyclic singleton
matrix. Suppose the observer's three centered phase values have signs
$-,+,+$ and core player 3 dislikes the observer's singleton. In the
source's role order fix $d_1(3)<0<d_1(0)$ and $d_3(0)>-G_{30}$.
Choose the **other 23 joining increments**, all sixteen higher passive
receipts and the four own levels arbitrarily, reserving only the two
observer joins $d_0(3)$ and $d_0(1)$ for the cutoffs. More precisely,
choose the loss from joining 3 sufficiently large, fix it, and then
take the loss from joining 1 sufficiently large. Every resulting
signed table has a uniform payoff. This includes games where the solo
test fails because the adverse recipient gains more from joining than
it loses on the observer's negative phase.
[Exact singleton hypotheses, schedule and two cutoffs](CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#supplied-singleton-receipts-with-one-negative-observer-phase) ·
[Independent check of the pair run](../feedback/CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1__BY_UNRESTRICTED_ENDGAME.md).

At the calibrated **nonprinted W15 matrix**, the same construction
and two exterior calendars give existence along a whole raw payoff line.
Fix the listed singleton gains, all sixteen multiple-rival joins,
all sixteen higher passive receipts and the own levels. Choose
the two observer losses in the stated order and fix them before
varying player 3's raw receipt on $\{0,3\}$ in printed labels.
That receipt ranges over all real numbers while the other **59 raw
receipts** remain fixed. The uniform-equilibrium payoff may vary with
the receipt.
[Calibration and full raw payoff line](CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#a-full-raw-pair-payoff-line-at-w15-after-all-higher-data).

Separately, in the positive upper-join word `77372135`, a printed W1
table has a uniform-equilibrium payoff for every observer loss
$L\ge10$. Its core triple has participant surplus $10^{-4}$ and all
other nonsingleton participant sums are negative. Lowering a single
triple receipt bounds the original total deviation debt by $10^{-4}$.
At the funded date required by any hypothetical failure, withdrawing
from Quit yields an improvement greater than $.09$, contradicting that
bound. This gives existence along the observer-loss ray at the supplied
table. For large $L$ the table also excludes arbitrarily accurate
stationary play, and the word excludes sure openings.
[Original-table argument](UNRESTRICTED_ENDGAME__A_FUNDED_TRIPLE_AND_A_PROFITABLE_WITHDRAWAL_IN_THE_DYNAMIC_REGION.md#a-paid-w1-table-for-which-both-high-l-stationary-and-solo-tests-fail) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__A_FUNDED_TRIPLE_AND_A_PROFITABLE_WITHDRAWAL_IN_THE_DYNAMIC_REGION__BY_CONSTRUCTIVE_FIN4.md).

At the same printed W1 matrix, take player 1's gain from joining
player 0 alone to be $10^{-5}$ and player 3's to be $1/2$, with the
other data as specified in the proof. One sufficiently large observer
loss can be fixed **before all three** $M_1,M_2,M_3$. Every positive
triple then gives a uniform-equilibrium payoff, with no restrictions
on its scale or ratios. In part of the intermediate range, players
0, 1 and 3 can all quit on one date. Three successive phases allow
players 1, 2 and 3 to quit individually. Dividing a solo phase into
more dates keeps its total quitting probability and its target payoff
fixed while controlling unilateral deviations to the desired accuracy.
[Construction for the entire positive octant](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#three-independently-unrestricted-positive-joins-at-one-w1-calibration) ·
[Independent review](../feedback/CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS__BY_UNRESTRICTED_ENDGAME.md).

The three-gain conclusion also holds at **each supplied hard singleton
matrix in W1 and W15**. Place the three core players in cyclic order:
each likes one core donor, dislikes the other and dislikes the observer
as a donor. Fix all sixteen higher passive receipts, the six negative
core joining gains in the stated positions, the nine core joining
gains on larger coalitions containing the observer, and a strictly
negative direction for the observer's seven joining gains. Select the
three positive gains from joining the observer alone in a sufficiently
small open box. Once the observer's loss scale is large enough, the
three positive gains from joining unfavorable core donors are
**independently unrestricted**. The construction allows the observer
to mix at the start of a phase where waiting would pay too little.
The size restrictions on the three joins to the observer and on its
loss scale still leave other tables open.
[Supplied-matrix theorem and simultaneous phase choices](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#optional-pulses-at-all-three-phases-including-zero-observer-phase-values).

A different test for three large joins applies at any singleton
matrix. Choose a cyclic order for the three core players. In each
row the marked gain is the one for joining its predecessor alone.
Take its sign opposite to the gain from joining both core rivals.
In at least one core row, the gain from joining all three rivals
must have the marked sign. If the observer's gain from joining
the three cores is negative, all three marked magnitudes may grow
independently past a common cutoff. All twelve higher core passive
receipts are arbitrary before the cutoff. The observer's eight
singleton and higher passive receipts are arbitrary afterward.
When its other six joins are nonpositive, its entire row may follow
the cutoff subject only to these joining signs.
[Finite payoff tests and proof](UNRESTRICTED_ENDGAME__THREE_SIGNED_SINGLETON_JOINS_AND_AN_ARBITRARY_OBSERVER_ROW.md) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__THREE_SIGNED_SINGLETON_JOINS_AND_AN_ARBITRARY_OBSERVER_ROW__BY_CONSTRUCTIVE_FIN4.md).

Combining the finite calendar with the large-gain test gives a
single family with **six independent inputs** at each of the printed
W1 and W15 matrices. The three marked gains can take any positive
values, and three observer passive receipts can take any real values,
all after the same choices of the other data. For W1 these receipts
are $P_0(12),P_0(23),P_0(123)$; for W15 they are
$P_1(02),P_1(23),P_1(023)$. At bounded gains the calendar reads
none of them, even if the observer deviates. The stationary argument
covers the remaining scales. The finite-data conditions on the
other receipts and joins are part of the theorem.
[Six free coordinates and actual player labels](UNRESTRICTED_ENDGAME__THREE_SIGNED_SINGLETON_JOINS_AND_AN_ARBITRARY_OBSERVER_ROW.md#three-additional-free-observer-prices-at-the-printed-w1-and-w15-matrices).

At printed W1 the omitted observer receipt is $Y=P_0(13)$, which
can be paid at both signs. At $Y\ge-cL^2$ the other three observer
passive receipts are still arbitrary. At $Y<-cL^2$, the two other
pair receipts need only be bounded above by $\delta|Y|$, and the
triple receipt by $\delta|Y|^2$, for the constants in the proof.
Consequently all four observer passive receipts may vary independently
over their entire nonpositive half-lines after the calibration, at
every positive choice of the three core gains. An uncovered table
must combine a sufficiently negative $Y$ with a sufficiently positive
other observer receipt.
[The pulse-pair price and sign-dependent ranges](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#paying-the-negative-price-of-the-actual-pulse-pair).

There is a different strict family at **every hard W1 and W15
singleton matrix** where all four observer passive receipts are
unrestricted. Prescribe the nine negative core gains from joining a
coalition containing the observer and another rival, the six negative
core joins in their specified positions, and the other core receipts
as in the proof. Choose a sufficiently small positive response of
the three cores to a sure observer; it determines an open range of
the three gains for joining the observer alone. Fix a strictly
negative direction for the observer's seven joins. After these
choices, the three marked positive core gains, the positive multiplier
of that observer direction, and all four real observer passive receipts
vary independently. At small multipliers the observer can quit at once
and a hostile singleton can pay its refusal. At larger multipliers the
finite calendar or a stationary response provides the payoff.
[Distinction between upper-layer signs and proof for every multiplier](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#the-observer-multiplier-can-also-be-completely-free).

One explicit cyclic core permits **all three positive gains and the
entire observer row** to vary jointly, with all seven observer joins
strictly negative. The three core rows have fixed singleton comparisons,
fixed higher passive receipts and fixed unmarked joins. Among the
15 observer coordinates, its four singleton receipts and four higher
passive receipts can be any real numbers; the seven joining losses
can have any negative magnitudes. At every table a stationary
equilibrium has all three core players mixing. At each such table
every sequence of profiles with a sure opening has regret bounded away
from zero. This gives a region with eighteen independently varying
coordinates and no sure opening.
[Calibrated core, stationary proof and sure-opening obstruction](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md).
In printed labels the strict joining words are `77372135` for W1
and `149217788` for W15. The W1 word also contains the finite table
where every stationary profile fails and the alternating pair
$13$ and solo $2$ give the payoff. The equilibrium support therefore
changes with the monetary data even at fixed singleton signs and fixed
joining signs. [Label conventions and both W1 examples](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#matching-the-two-printed-strict-words-and-their-finite-countertests).

**At large observer losses there is an exhaustive test for stationary
play in these two words.** Fix all core monetary data and joining
magnitudes, the observer's monetary data and its strictly negative
joining direction. For each core player a quadratic equation gives
the unique positive odds for its favorable donor given the odds
for its unfavorable donor. Let $S$ be the composition of these
three scalar functions and let $K=\max_{x>0} S(x)/x$, with limiting
endpoint values included. If $K\ge1$, the three cores can mix and
the observer can wait at every sufficiently large observer loss scale.
If $K<1$ and at least one own singleton receipt is positive, every
stationary profile has terminal regret bounded away from zero,
uniformly at large scales. A payoff there needs a nonstationary
construction. The test uses six singleton comparisons, nine core
joins and three core passive receipts. Its stated singleton
hypotheses hold on the potentially failing W1 and W15 placements.
[Quadratics, exact test and boundary proof](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#an-exact-stationary-test-at-arbitrary-core-prices-in-the-same-strict-word).

**At finite observer losses there is a separate exact test for solo
first exits.** Under the cyclic singleton hypotheses and a positive
original own singleton receipt, require six positive singleton joins.
The other six singleton joins enter at their supplied signed values.
The two implications per phase depend on the observer's initial and
final continuation values and the quiet players' joining offers. All
sixteen multiple-rival joins and all sixteen higher passive receipts
are free. Passing gives a uniform payoff from solo first exits. Failing
forces a material collision on an actual date in every sufficiently
accurate profile. When the large-loss stationary test also gives $K<1$,
sufficiently accurate play requires both collision and nonstationarity.
[Signed finite-loss criterion](UNRESTRICTED_ENDGAME__EXACT_FINITE_PRICE_TEST_FOR_EVERY_VANISHING_COLLISION_CALENDAR_IN_THE_CYCLIC_WORD.md#every-remaining-singleton-join-can-have-either-sign) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__EXACT_FINITE_PRICE_TEST_FOR_EVERY_VANISHING_COLLISION_CALENDAR_IN_THE_CYCLIC_WORD__BY_CONSTRUCTIVE_FIN4.md) ·
[Earlier high-loss subdivision test](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#exactly-when-subdivisions-of-the-cyclic-three-player-child-pay) ·
[Collision-free limiting chronology](CONSTRUCTIVE_FIN4__ONLY_THE_CYCLIC_CHILD_CAN_HAVE_VANISHING_COLLISIONS.md).

At one printed W1 calibration, fix every other entry and vary only
$a_3=-d_o(3)>0$. A stationary equilibrium exists along the entire
axis and every sure opening fails. Every sufficiently accurate
profile must have a material collision below $3/7$. From $3/7$
onward a three-date solo equilibrium also exists.
[Payoff family at the exact transition](UNRESTRICTED_ENDGAME__EXACT_FINITE_PRICE_TEST_FOR_EVERY_VANISHING_COLLISION_CALENDAR_IN_THE_CYCLIC_WORD.md#a-finite-observer-price-separating-two-kinds-of-equilibrium-on-one-fixed-word).

Two joining payoffs can also be free on **the whole real plane**. The
observer's gains from joining 1 and 3 determine two thresholds in the
printed W1 example, $1/7$ and $-3/7$. At or below both thresholds a
solo cycle gives a uniform payoff. Above either threshold a sure observer
with two mixing rivals gives a uniform payoff. The proof also applies
at other cyclic singleton matrices satisfying its finite inequalities.
All sixteen higher passive receipts are arbitrary. In strict word
`262695`, large negative gains on the diagonal exclude even approximately
sure openings once those receipts are fixed. At a gain of $-1/4$ from
joining player 3, sufficiently accurate profiles require collisions in
that same word. The conditions on the other joins still restrict which
tables in the word are covered.
[Proof, thresholds and example](UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE.md) ·
[Independent proof review and word census](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md).

The Research theorem `FinFourTwoObserverPrices.exists_uniformPayoff_of_W1_twoObserverPrices`
checks the finite W1 plane under its native payoff inequalities.
`FinFourTwoObserverPrices.exists_uniformPayoff_planeReward` supplies
the printed family directly from the two real gains, the higher passive
receipts and the four own levels. The no-sure and compulsory-collision
parts of the comparison above are ordinary mathematical results.
[Two-price Lean theorems](../../Research/Quitting/FinFourTwoObserverPrices.lean).

At the same calibration fix 25 joining gains and allow the three observer
gains against solo donors to range independently over $\mathbb R^3$.
This whole space is covered whenever the three centered passive receipts
of a core player when both other cores quit are each at most $-4$.
The remaining thirteen higher passive receipts are arbitrary. When all
three gains are negative the word is `262695`. For each fixed choice of
those passive receipts, some tables in this word both exclude a nearly
sure opening and require collisions, while still having a uniform payoff.
[Fixed-point proof and quantifiers](UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE.md#all-three-real-tariffs-in-word-262695-with-an-unbounded-core-passive-region) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_WHOLE_WORD_RETURN.md).

Keep the original core joining gains, including $M_1=M_2=M_3=1$.
Write $x=P_1(03)$ and $y=P_2(03)$. A different schedule covers **all
three real observer gains and all fifteen other higher passive prices
whenever $x\le4$**. For $x>4$ it covers $y\ge3x-7$ with the other
fourteen higher passive receipts free. There is no magnitude cutoff
on these inputs. In the part of the negative observer quadrant missed
by the solo cycle, the observer and player 3 mix together on one date.
The construction varies their odds or inserts an additional earlier solo
opportunity. Its remaining case has $x>4$ and $y<3x-7$.
[Explicit schedules and finite price inequalities](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md)
· [Independent review](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md#original-plane-with-three-independent-singleton-tariffs).

For the explicit table $x=3$, $y=2$, $P_1(23)=100$, set all other
higher passive receipts to zero and all own levels to one. The
three-date pulse pays for every $T>0$ at observer singleton joins
$(-T,-T,-1/4)$. For each sufficiently large fixed finite $T$, this
same table excludes arbitrarily accurate stationary, sure-opening
and collision-free play. The exclusions concern the fixed table.
[Exact schedule and obstructions](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#an-actual-finite-game-requiring-collisions-and-nonstationary-play) ·
[Independent check](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md#original-plane-with-three-independent-singleton-tariffs).

A separate region in each strict hard class leaves all **seven observer
passive receipts** free, including its three singleton receipts. First
fix a child with a strict negative weighted bound on every nonempty
child exit, and a Nash response with sufficiently small odds against
a sure observer. These checks use child rewards and core joining gains
before any observer passive bounds or values are supplied. Every choice
of the seven passive receipts, the common negative joining scale $D>0$
and all four signed own levels gives a uniform payoff. The calibrated
cyclic child of `262695` cannot supply the separator: the average of its
three centered singleton columns is strictly positive. Its exact solo
cycle also admits an inserted blank with zero exit hazard, so a bound
compulsory for all accurate child calendars cannot hold there.
[Seven-price theorem and chamber placements](GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#a-separating-child-payoff-and-every-passive-observer-price) ·
[Cyclic child obstruction](GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#the-cyclic-child-at-word-262695) ·
[Independent review](../feedback/GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW__BY_UNRESTRICTED_ENDGAME.md#a-separating-sum-with-individually-finite-child-clocks).

If all the other original inputs, including the observer's three
joining gains, are fixed first, the unresolved subset of this
$(x,y)$ plane fits inside **one bounded rectangle**. A stationary
construction covers directions where $y/x$ stays below one as $x$
increases. A periodic construction covers the limiting directions
from one through three, including the boundary at one. Together with
the preceding half-plane and wedge this rules out escape to infinity
in both prices simultaneously. The rectangle can depend on the fixed
inputs. [Joint bound and proof at the common direction](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#a-bounded-two-price-remainder-on-each-fixed-original-table).

The middle includes a test family with $x=10^8$, $y=-1$,
$P_1(23)=100$ and observer gains $(-T,-T,-1/8)$, for sufficiently
large finite $T$. The preceding four-date order fails even after
subdividing its solo phases. Stationary play, sure openings and
collision-free approximations also fail. A different three-date cycle
pays on these same tables. Its successive sets of possible quitters are
$\{1\}$, $\{1,2\}$ and $\{0,2,3\}$. More generally, fix all sixteen
higher passive receipts subject only to $y\le10$, and fix the four
multiple-rival observer joins. Once $t_2$ is sufficiently negative,
$t_1$ and $t_3$ are independently arbitrary. The $t_2$ cutoff may
depend on the passive receipts. [New schedule and signed payoff proof](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#paying-that-same-middle-table-with-two-different-simultaneous-exits)
· [Independent review](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md#the-replacement-tour-pays-the-same-finite-table).

If the observer gain from joining $\{1,3\}$ is at least $-70$,
including its printed value $-1$, the cutoff on $t_2$ can also precede
$x$. Fix $y\le10$, the other fourteen passive receipts and the four
observer multiple-rival joins first. For every sufficiently negative
$t_2$, the resulting table has a uniform payoff for **all**
$(x,t_1,t_3)\in\mathbb R^3$ simultaneously. This proof covers orders
in which both the spectator payoff and the observer loss become large.
[Uniform three-price region and boundary proof](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#the-adverse-tariff-cutoff-can-precede-the-entire-spectator-price-line).

At the challenged W1 calibration one can also dispense with the loss
cutoff. For every $-1\le y\le10$, **all four** of $x,t_1,t_2,t_3$ range
independently over $\mathbb R$. Of the sixteen higher passive receipts,
eight, including $x$, are unrestricted, and seven have separate lower
bounds. The observer's multiple-rival joins obey the explicit inequalities
in the proof. These conditions include the $x=10^8$, $y=-1$ test family.
The new argument settles the bounded middle of these four coordinates
with the remaining calibration held fixed.
[Four-coordinate theorem and exact conditions](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#all-four-finite-coordinates-simultaneously-at-the-challenged-table)
· [Independent review](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md).

At the same singleton matrix, the four-coordinate conclusion also holds on
a region with relative interior in 18 of the 21 core joining increments.
Three increments remain fixed at one. Including the seven observer
increments gives relative dimension 25 inside word 262695, subject to
the stated passive-payoff conditions.
[Exact inequalities](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#an-eighteen-dimensional-set-of-core-joining-increments-in-the-same-strict-word) · [Independent review](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_GLOBAL_INDEPENDENT.md#eighteen-variable-core-joining-increments-at-the-printed-singleton-matrix).

On the other side, fix $y>10$. A strategy on players $0,2,3$ with
player 1 waiting covers every sufficiently high $x$, all three observer
gains and all fourteen other higher passive receipts. Its dates use
solo 2, solo 3 and the pair $03$. Its cutoff depends on $y$ and is
strictly above $y+3$ in the stated calculation, so an intermediate
range remains between this test and the earlier $x\le(y+7)/3$ region.
[Three-date solution above ten and cutoff comparison](GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#all-three-finite-tariffs-above-ten-before-any-other-higher-price).

For all sufficiently high $y$, a different four-date schedule fills
that intermediate range. A **single cutoff on $y$** precedes $x$,
all fourteen other higher passive receipts, the three observer gains
against solo quitters and the four own levels. The observer gain from
joining $13$ must be at least $-70$, while its other three multiple-rival
joining gains are unrestricted. This covers all $x$ and all three
observer gains together once $y$ clears the cutoff.
[Positive tail uniform in the other prices](GLOBAL_INDEPENDENT__A_COMPULSORY_CHILD_PAIR_PAYS_AN_ARBITRARY_QUIET_FOURTH_ROW.md#the-entire-spectator-price-line-above-a-single-positive-height).

For the seven unmarked passive receipts of the challenged table, a
five-date strategy also covers a joint lower region. A single finite
$K$ suffices for $x\ge4$ and $-y\ge(12/5)x+K$, with all three
observer gains still arbitrary. The strategy uses two different
core-player pairs before the final $03$ date. Its hypotheses keep
$P_3(12)=0$ as at the challenged table. [Lower region and strategy](UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE.md#a-different-finite-tour-for-an-arbitrarily-negative-price-at-the-unchanged-benchmark)
· [Independent review](../feedback/UNRESTRICTED_ENDGAME__AN_OBSERVER_AND_DONOR_THREE_ON_THE_ENTIRE_FINITE_TARIFF_SPACE__BY_WHOLE_WORD_RETURN.md).

Another family in this word has a two-date solution where stationary
play, sure openings and low-regret play with vanishing collisions all
fail at the **same** supplied table. In the example, players 1 and 2 mix
on the first date at odds $1/4$ and $3/4$, and player 3 quits with
probability $3/8$ on the second. The table keeps the third observer
joining gain fixed while the other two are sufficiently negative.
[Explicit table and obstruction proof](UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE.md#a-simultaneous-obstruction-at-those-same-two-date-games) ·
[Independent payoff and boundary checks](../feedback/UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE__BY_CONSTRUCTIVE_FIN4.md).

At a further W1 table in this region an explicit schedule gives a uniform
payoff. Every calendar with maximum terminal regret $e$ has probability at
least $(0.66-4.1e)/8.9$ that player 3 participates in the first exit.
The collision bound and this player-specific bound can concern different
exits. [Original payoffs and schedule](UNRESTRICTED_ENDGAME__A_NAMED_CORE_PLAYER_MUST_PARTICIPATE_IN_A_NONSTATIONARY_W1_GAME.md) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__A_NAMED_CORE_PLAYER_MUST_PARTICIPATE_IN_A_NONSTATIONARY_W1_GAME__BY_GLOBAL_INDEPENDENT.md).

Fix the singleton receipts and finite loss scales in that named-player
W1 table. The pulse keeps the **same payoff** on a 37-dimensional
region of the 44 higher coordinates, subject to seven affine equations
and the displayed inequalities. Twelve passive dimensions remain with
all joins fixed. In particular $P_1(23)$ runs over the whole real line
with its matching join and all other passive receipts fixed. In raw
units this shifts player 1's receipts on $23$ and $123$ by the same
amount. For a finite shift $y$, player 3's first-exit incidence is
at least $(0.66-4.1e)/(8.9+3|y|)$ at terminal regret $e$.
[Fixed payoff region and participation bound](GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE.md) ·
[Independent review](../feedback/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE__BY_CONSTRUCTIVE_FIN4.md).

Two payoff regions in these words allow **every joining magnitude**
consistent with its sign. In the cyclic singleton setting, first
prescribe the six negative core joins. A common upper bound on all
twelve core higher passive receipts can then be chosen before the
other 22 joins. Any twelve prices below that bound work independently.
Alternatively, at any singleton matrix prescribe the core joins and
nine core higher passive receipts arbitrarily. Only the three
remaining core receipts, one per player from its two core rivals,
must then be sufficiently negative. They need no ratio bounds.
In both versions the observer row may be chosen after the cutoff,
subject to the joining signs. The resulting equilibrium has positive,
strictly subunit quitting probabilities for all three core players.
[Two original-table tests and bounds](UNRESTRICTED_ENDGAME__INDEPENDENT_NEGATIVE_PRICE_ORTHANTS_WITH_EVERY_JOINING_MAGNITUDE_IN_THE_WORD.md).

### Arbitrary joining magnitudes in every strict pattern

Choose a player $j$ and inspect only the signs of the three gains from
joining $j$ alone. Those signs suffice to choose a hard singleton
matrix, the player labels and a range of signed ratios for three higher
passive receipts. Then **all 28 joining magnitudes** and twelve of
the sixteen higher passive receipts may be prescribed arbitrarily.
For every sufficiently large common scale of the three selected
receipts in that ratio range, the last passive receipt can take
**every real value**, even after the scale has been chosen. All four
players mix in the resulting stationary equilibrium.

Thus each strict joining pattern has a covered region at a singleton
matrix selected from its donor signs. For an already supplied singleton
matrix the proof gives explicit inequalities. The common scale cutoff
may depend on the joining magnitudes and the twelve unmarked receipts.
Covering intermediate scales and arbitrary singleton matrices remains
open. [Theorem and test on supplied data](CONSTRUCTIVE_FIN4__EVERY_JOINING_DIRECTION_AT_A_SIGNED_CORE_PRICE_SECTOR.md) ·
[Independent review of the signs and calibrations](../feedback/CONSTRUCTIVE_FIN4__ALL_OBSERVER_TRIPLE_PRICES_ON_A_POSITIVE_DOUBLE_HEXAGON_SECTOR__BY_UNRESTRICTED_ENDGAME.md#signed-large-slopes-and-arbitrary-joining-magnitudes-in-every-strict-word).

At a **fixed labeled** strict singleton matrix that could support
a counterexample, there is a second result for all 28 gains. Choose
the roles and a box of ratios for three core pair receipts using
that matrix alone. Prescribe any joins, including ties, and the
twelve unmarked higher receipts. At all sufficiently large scales
$M$ in that box, the observer can wait while all three cores mix
whenever its receipt $X$ from the triple satisfies $X\ge-cM^2$,
where $c>0$ depends only on the singleton matrix and the roles.
Nine of the unmarked receipts and twelve joins involving the
observer may even be chosen after the scale. The direct construction
uses a positive entry in the observer's row and a nonsingular
three-core principal submatrix. A positive inverse column supplies
both on the hard branch.
[Fixed-matrix construction](UNRESTRICTED_ENDGAME__A_THREE_CORE_PRICE_CONE_AT_THE_SUPPLIED_SINGLETON_MATRIX.md) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__A_THREE_CORE_PRICE_CONE_AT_THE_SUPPLIED_SINGLETON_MATRIX__BY_CONSTRUCTIVE_FIN4.md).

For W1, W3–W10, W13, W15, W17, W20 and W21, **the restriction on
$X$ can be removed** on a ratio box chosen at the supplied matrix.
If that strict matrix can support a counterexample, its signs and a
forced positive inverse column give a regular path between an
equilibrium with all four players mixing and one with the observer
waiting. Fix all 28 joins and the twelve unmarked higher receipts.
The cutoff on the three core pair receipts then works for every
real $X$. The same proof applies in other classes at matrices satisfying
the stated determinant test. At every strict counterexample candidate,
the very negative tail $X\le-KM^2$ is covered even without that test.
The three core receipts must still have the specified ratios and
sufficient scale. [Original-data theorem, transition and forced columns](GLOBAL_INDEPENDENT__AN_ALL_PRICE_TRANSITION_AT_A_STRICT_POSITIVE_INVERSE_COLUMN.md).

At the printed W19 matrix the payoff restriction reduces to **one
passive receipt**. In the original printed labels, fix all 28 joins
with any signs or ties, all four signed own levels, and fourteen of the
sixteen higher passive receipts. If player 2's centered receipt when
players 0 and 3 quit is sufficiently negative, player 1's receipt when
0, 2 and 3 quit may take any real value, chosen after the cutoff.
The cutoff can depend on all fourteen fixed receipts. The same result
holds for an open neighborhood of the printed singleton matrix.
[One-price theorem](UNRESTRICTED_ENDGAME__ONE_NEGATIVE_PAIR_PRICE_AND_EVERY_OBSERVER_PRICE_AT_FIXED_W19.md) ·
[Independent review](../feedback/UNRESTRICTED_ENDGAME__ONE_NEGATIVE_PAIR_PRICE_AND_EVERY_OBSERVER_PRICE_AT_FIXED_W19__BY_CONSTRUCTIVE_FIN4.md).

## What one case means

Keep W1–W21 as columns. Within each column use the same rows, defined
by the reward data. The 15 vertices are the nonempty first-quitter
coalitions. For each player $i$ and nonempty $T$ excluding $i$, join $T$
to $T\cup\{i\}$. Direct the edge toward the outcome that pays $i$ more.
The signed difference is $d_i(T)=r_i(T\cup\{i\})-r_i(T)$. There are
seven edges per player and 28 in total. A tied edge has no strict arrow.
Columns use the printed W labels. To identify a strict word in one
labeling, order edges by increasing nonempty coalition bitmask $T$ and
then increasing absent player $i$. Bit 1 means that joining is preferred.
Translate permuted examples back to the column's labeling before counting.

**Every sign word is realizable at every fixed singleton matrix.** In
each recipient's row, toggling that recipient partitions the relevant
reward entries into disjoint pairs. For a singleton $T$ the passive
reward is fixed and the joining reward is free. For a larger $T$ both
are free. Choose the difference on each edge independently. Changing
original own singleton levels adds a constant on nonempty exits in a
row and preserves every arrow; a closure certificate must still handle
the original signed game and its zero payoff on perpetual play.

A completed cell means UE for **every** singleton magnitude in the
column and **every** reward completion with that word, for every signed
choice of own levels and all unilateral behavioral replacements. A row
can be certified across all columns by one proof. A complete column
would settle the corresponding original singleton class. The Research
bridge to the strict classes is
`finFourUniformPayoff_iff_strictClasses`
(`Research/Quitting/FinFourCompleteSingletonReduction.lean`).

## Exact strict baseline

The disjoint rows below give the first applicable certificate. The same
counts hold in every column. The census counts labeled words, with no
probability distribution on games or weighting by conjectural difficulty.

| First applicable certificate | Additional strict words |
| --- | ---: |
| A coalition has no profitable unilateral toggle | 208,182,640 |
| An inward rectangular face has a fixed quitter, with no preceding certificate | 4,327,936 |
| A terminal fan of two or three directed squares, with no preceding certificate | 355,648 |
| A tree of directed squares with a four-vertex base, with no preceding certificate | 18,432 |
| A tree of directed squares with a five-vertex base, with no preceding certificate | 768 |
| A square or a sure quitter with three responding rivals, with one unfavorable coalition and no preceding certificate | 9,216 |
| The same choice with two unfavorable coalitions protected separately, with no preceding certificate | 192 |
| The rival who supplies the bound may wait on the square while another player quits for sure, with one unfavorable coalition and no preceding certificate | 6,144 |
| The same extension with two unfavorable coalitions, with no preceding certificate | 192 |
| **Certified by these tests** | **212,901,168** |
| **Outside the whole-word sure-opening baseline** | **55,534,288** |
| **All strict words** | **268,435,456** |

Other producers may already cover some of the residual; the baseline
counts exactly the union of the stated tests.

**This is the exact count for guarantees by a sure opening** on the
hard singleton branch. In each of the 212,901,168 certified words,
every compatible table admits arbitrarily accurate profiles with a sure
first-date quitter. In each of the other 55,534,288 words, first fix
*any* singleton matrix, signed own levels and all sixteen higher passive
receipts. One can then choose the 28 joining magnitudes so that no
sequence with vanishing full terminal regret on that table can have its
largest first-date quit probability tend to one. The choice defeats all
four possible sure owners and every continuation following a refusal
at once. Consequently, to add even one whole word to the payoff count,
a proof must handle a completion with no sure opening. Individual
tables in that same word can still have sure openings. This is a
reviewed mathematical theorem with an exhaustive integer computation.
[Proof, quantifiers and exact verifier](FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md) ·
[Independent analytic audit and replay](../feedback/FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md)

**Every residual word also has an open set of joining directions where
large multiples give an equilibrium requiring a nonsure opening.**
Choose the direction before choosing the hard singleton matrix, signed
own levels or sixteen higher passive receipts. Fix these data. For all
sufficiently large common multipliers, the resulting game has a
uniform-equilibrium payoff, and no sequence of profiles with vanishing
full regret can approach a sure opening on that game. The threshold
may depend on the direction and the fixed data. The exact verifier
checks the degree and the sure-opening obstruction on the same
direction. Directions outside the certified set and smaller multipliers
are still part of the whole-word problem.
[Theorem, degree calculation and exhaustive replay](CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md) · [Independent degree and enumeration audit](../feedback/CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md)

**All 55,534,288 residual words can also require a third first-quitter.**
The signs of the twelve singleton joins select a labeling of W1 or W7.
At every hard singleton matrix in that placement, one can choose relative
joining scales before fixing any of the sixteen higher passive receipts.
Fix these receipts and the own levels, with at least one positive. At every
sufficiently large common scale the game has a uniform-equilibrium payoff.
On that same table, sufficiently accurate play must both avoid a nearly sure
opening and give at least three distinct players first-exit participation
probabilities bounded away from zero. The players may quit on different
plays. The bound is for each fixed game. These examples prevent a proof
of any whole residual word using only sure openings and equilibria
concentrated on two players. The stationary construction has at least
three proper actors.
[Proof and quantifier order](WHOLE_WORD_RETURN__EXACT_PASSIVE_COVERAGE_BY_SURE_OPENINGS_AND_STATIONARY_PAIRS_IN_W9.md#every-residual-joining-word-can-require-a-third-first-quitter) · [Exact sign replay](../experiments/FIN4_THIRD_IDENTITY_IN_EVERY_RESIDUAL_WORD.py) · [Independent audit](../feedback/WHOLE_WORD_RETURN__EXACT_PASSIVE_COVERAGE_BY_SURE_OPENINGS_AND_STATIONARY_PAIRS_IN_W9__BY_CONSTRUCTIVE_FIN4.md#all-residual-strict-words).

### Stationary support in a W9 subfamily

At any hard W9 singleton matrix, take the joining gain against the mate
negative and both gains against hostile singleton rivals positive in
each row. Among the choices of the sixteen higher joining signs,
**10,993** are residual. Each admits a joining direction that, at every
sufficiently large common scale after all passive receipts are fixed,
gives an exact stationary equilibrium with four proper actors and
excludes near-sure openings. In **224** of these words, each player gains
from joining its two hostile rivals. If each player's centered passive
receipt on that rival pair is also nonpositive, *every absorbing exact
stationary equilibrium* on the constructed tables has four proper actors.
The other twelve higher passive receipts remain free.
[Native inequalities and scope](WHOLE_WORD_RETURN__EXACT_PASSIVE_COVERAGE_BY_SURE_OPENINGS_AND_STATIONARY_PAIRS_IN_W9.md#w9-forces-all-four-actors-on-the-shrinking-degree-branch) · [Independent proof review and count replay](../feedback/WHOLE_WORD_RETURN__EXACT_PASSIVE_COVERAGE_BY_SURE_OPENINGS_AND_STATIONARY_PAIRS_IN_W9__BY_GLOBAL_INDEPENDENT.md#four-proper-stationary-actors-in-the-w9-residual-subfamily).

### Four singleton exits under arbitrary private strategies

The four mate joining gains can have either sign. Among residual words,
**3,072** have all twelve gains from joining either hostile rival or their
pair strictly positive. These include the 224 above. At **every hard W9
singleton matrix** each of the 3,072 has a direction along which the game
has a stationary uniform equilibrium at every sufficiently large scale.
The four designated passive pair receipts must be nonpositive; the other
twelve higher passive receipts are free before choosing the scale. When at
least one own singleton level is positive, every sufficiently accurate
private calendar on the resulting game assigns a probability bounded away
from zero to **each player quitting alone first**. For arbitrary signed
own levels the same conclusion holds along nearly absorbing sequences
with vanishing regret. The bound can depend on the entire completed game.
[Original-payoff theorem and count](GLOBAL_INDEPENDENT__FOUR_ORIGINAL_FIRST_QUITTERS_AT_THE_W9_SHRINKING_BRANCH.md) · [Independent proof by deleting a player's clock](../feedback/GLOBAL_INDEPENDENT__FOUR_ORIGINAL_FIRST_QUITTERS_AT_THE_W9_SHRINKING_BRANCH__BY_WHOLE_WORD_RETURN.md).

In W11 the same four-singleton conclusion holds on families in **13,860**
further labeled words. Three specified passive pair receipts are nonpositive
and the fourth is nonnegative. The other twelve higher passive receipts
are arbitrary before the common scale is chosen. The W9 and W11 families
require opposite signs at the same printed joining comparison, giving
**16,932 distinct labeled words** with such examples before relabeling.
[W11 payoff conditions and count](GLOBAL_INDEPENDENT__FOUR_ORIGINAL_FIRST_QUITTERS_AT_THE_W9_SHRINKING_BRANCH.md#a-disjoint-w11-family-with-a-favorable-pair-in-the-deleted-row) · [Independent W11 proof review and replay](../feedback/GLOBAL_INDEPENDENT__FOUR_ORIGINAL_FIRST_QUITTERS_AT_THE_W9_SHRINKING_BRANCH__BY_ASTRA_INTERMEDIATE_EXISTENCE.md).

The final probability estimate is proved in Research as
`finFour_quittingTerminalSingletonMass_floor_of_participation`. If every
player participates in the first exit with probability at least $p>0$, and
each player's quitting probability is at most $u<1$ on dates reached with
probability at least $p/2$, each singleton exit has probability at least
$(1-u)^3p/2$. The W9 and W11 proofs supply the two input bounds in ordinary
mathematics. [Lean declaration](../../Research/Quitting/AnchoredSingletonClockCompression.lean).

These results use selected joining magnitudes at each singleton matrix,
with the common scale chosen after the passive receipts and own levels.
The whole-word problem still asks for a payoff at every magnitude
assignment compatible with the joining signs, for every hard singleton
matrix and arbitrary passive receipts and own singleton levels.

### Strategy classes in the baseline

At a sink the prescribed coalition quits. On an inward face the free
players use a mixed Nash equilibrium of their finite action game; the
fixed players have no profitable departure. If the sole sure quitter
refuses on a blank, a hostile rival can quit at a uniformly dispersed
future date, making the refusal gain arbitrarily small. Every hard
singleton matrix has such a rival for each player. The fan theorem
selects two mixing players by comparing the indifference probabilities
on the common edge. All three arguments deliver an original signed
uniform payoff. [Directed-square theorem and singleton punishment](ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE.md) ·
[Independent mathematical review](../feedback/ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE__BY_ASTRA_ORDERED_DEBT.md)

The tree proof lets the identity of the sure quitter depend on the reward
magnitudes. For example, strict word `2020115` (decimal, first comparison
least significant) has a path with three edges. Comparing their three
switching thresholds always selects an edge where two players can mix
and the remaining players are willing to follow their prescribed actions.
The proof covers all magnitudes, including equal thresholds. Across all
such trees, 19,200 distinct words pass none of the preceding tests.
[Tree theorem](CODEX_ROOT__SURE_OPENINGS_FROM_TREES_OF_DIRECTED_SQUARES.md) ·
[Reproducible census](../experiments/FIN4_JOINING_TREE_CENSUS.py) ·
[Independent proof and count review](../feedback/FIN4_JOINING_TREE_CENSUS__BY_GLOBAL_FIN4_ATTACK.md)

### Fixed sure quitters and the two-mixer limit

For a **prescribed** sure quitter, the whole-word test is exact. Its
three-rival cube must have every corner safe for that owner, a safe
pure sink, a safe closed square or a safe closed two-square fan. On failure
there is a compatible completion defeating that owner with arbitrary behavior
after a blank. Different owners may require different completions.
[Fixed-owner classification and replay](CODEX_ROOT__ORDINAL_CLASSIFICATION_FOR_A_PRESCRIBED_SURE_QUITTER.md).

**A sure quitter and at most two mixing players cannot close another
whole word beyond the tree tests.** Fix any of the 55,550,032 words left
after those tests and any hard
singleton table. There is a completion in that word on which every such
opening fails, even if the sure quitter and mixers can be chosen after
seeing all rewards and the continuation after a blank is arbitrary.
The exact verifier checks all 18 candidate squares against a single
choice of magnitudes for each word. This leaves sure openings with three
mixers and strategies with no sure quitter as possibilities. It also
leaves room for different constructions to cover different magnitudes
within one word.
[Theorem and scope](CODEX_ROOT__TWO_MIXERS_CANNOT_CLOSE_ANOTHER_RESIDUAL_WORD.md) ·
[Exact verifier](../experiments/FIN4_TWO_MIXER_COMPLETENESS.py) ·
[Independent review](../feedback/CODEX_ROOT__TWO_MIXERS_CANNOT_CLOSE_ANOTHER_RESIDUAL_WORD__BY_HEXAGON_INDEPENDENT.md)

Word `29816234` illustrates how to go beyond that obstruction.
The proof compares two ratios of joining gains. On one side of the
threshold, two players can mix on a square while a third quits for sure.
On the other side, a different player quits for sure and the three rivals
play a Nash equilibrium of their finite game. Their own incentives bound
the probability of the single coalition at which the sure quitter would
gain by waiting. Equality of the two ratios is covered. After relabeling
players and checking the possible actions at the base of the square,
this gives the 9,216 additional words in the table.
[Threshold proof](CODEX_ROOT__A_SWITCH_BETWEEN_A_SQUARE_AND_A_SURE_FACE.md) ·
[Census and overlap checks](../experiments/FIN4_RETURN_TO_A_SURE_FACE_CENSUS.py)

The checked Research theorem
`singleAnchor_uniformPayoff_of_hostileSingleton_and_meanInsertion`
gives the signed-payoff conclusion for a proposed sure quitter when a
hostile singleton bounds refusal, the rivals play an equilibrium of their
induced game, and the sure quitter's expected gain from joining is
nonnegative. Its companion
`exists_uniformPayoff_of_hostileSingleton_and_insertionDominance`
produces the equilibrium from pointwise joining inequalities. The new
threshold proofs still require a formal derivation of the appropriate
rival equilibrium and its mean inequality on each branch.
[Research declarations](../../Research/Quitting/HostileSingletonAnchor.lean)

The same reasoning applies to word `35953849` with two unfavorable
coalitions for the sure quitter. Two distinct rival incentives protect
them. The proof pairs each unfavorable outcome with a different
favorable one, so the two bounds may be added even when both rivals
mix. This gives a further 192 words after all preceding tests.
[Independent strategic review](../feedback/FIN4_TWO_OWNER_THRESHOLD__BY_GLOBAL_FIN4_ATTACK.md) ·
[Census for several unfavorable coalitions](../experiments/FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS.py)

The rival whose incentive gives the bound can also be prescribed to
wait on the alternative square, provided the other fixed player quits
for sure there. In that case the comparison uses the rival's incentive
to wait. Allowing that choice adds 6,144 one-coalition words and 192
two-coalition words. The four disjoint additions after the tree tests
total **15,744** words in every column.

Two normal-form determinant tests give zero additional whole words. They
bound the local Nash indices separately on supports with no sure player.
The strict artificial-blank test accepts 472 words and the zero-blank
test accepts 296. Both sets lie in the existing baseline. An argument
using the signed sum of indices at different roots remains open.
[Scope of the two tests](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#limits-of-excluding-every-positive-index-normal-form-root-without-a-sure-player) ·
[Exact determinant census](../experiments/FIN4_NO_SURE_INDEX_SIGNS.py)

Requiring positive local withdrawal index at each of the four target
axes still leaves all **55,534,288** residual words. The exact scan also
requires the four witnesses to belong to one component of the sign-based
graph. It lets the payoff magnitudes vary between witnesses and does
not certify that any one game realizes them together. A proof using
this route must recover information lost in those relaxations.
[Derivation and exhaustive replay](FIN4_GLOBAL_MIDDLE__LOCAL_WITHDRAWAL_INDICES_ACROSS_ALL_RESIDUAL_WORDS.md)

The named constructions below give explicit obstructions in
**3,662,047** of the residual words. At every fixed hard singleton
table there is a completion at which *every* sure opening fails,
including openings with three mixing rivals. Of these, 783,018 pass
the earlier rival, owner and terminal-hexagon obstructions. The
equal-magnitude test below adds 2,797,327 distinct words. A further
78,336 come from the exceptional order in the three-ratio test and
six from the orbit of word 197577. The sparse adverse-corner test
adds 1,116 distinct words. These include all 252 residual words in
which each player has exactly one unfavorable joining comparison.
A further 24 have two eligible pairs in the volunteer comparison.
The 295 compact-box words and their player relabelings add 1,236 after
overlap. Ten one-edge changes to word 29816234 and their relabelings give
another 240. Patterns with two possible volunteer faces on which all
three rivals must mix add 192. A second set of neighboring words adds
552, including one with a large-scale stationary equilibrium requiring
at least three owners to act. These counts describe the named
constructions. The [complete obstruction and independent replay](#exact-strict-baseline)
cover the full 55,534,288-word residual.
[Earlier obstruction and overlaps](CODEX_ROOT__TWO_MIXERS_CANNOT_CLOSE_ANOTHER_RESIDUAL_WORD.md) ·
[Integer magnitude witnesses](../experiments/FIN4_THREE_RATIO_SURE_OBSTRUCTIONS.py) ·
[Six-word orbit and refusal proof](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md) ·
[Sparse adverse corners and exact overlap](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md) ·
[Ten neighboring words and two W7 equilibria](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#one-bit-neighbors-of-the-square-and-three-rival-switch) ·
[Two volunteer faces with three mixing rivals](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#two-volunteer-faces-on-which-every-rival-must-mix) ·
[Crossed-threshold example and second roster](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#a-crossed-threshold-example-requiring-three-or-more-stationary-owners-at-large-scale) ·
[Two-pair witnesses](FIN4_WHOLE_WORD__TWO_VOLUNTEERS_WITH_THE_SAME_ADVERSE_COALITIONS.md) ·
[Compact-box witnesses and exact overlap](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#positive-lower-thresholds-for-all-four-row-factors-in-295-common-words) ·
[Independent review of the obstruction](../feedback/FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER__BY_GENERAL_RETURN.md)

The equal-magnitude test gives both outcomes on one specified family
inside every residual word. Fix the singleton table and all higher
passive receipts. Give each of the 28 joining increments its prescribed
sign and a common absolute value $K>0$. On **52,530,735** residual
words, a sure opening gives a uniform-equilibrium payoff for every
$K>0$. On the other **3,003,553**, every sufficiently large $K$ defeats
every sure opening on that table. The threshold may depend on the
fixed receipts. Both counts also hold when the absolute joining
increment of player $i$ against coalition $T$ equals
$K a_i\prod_{j\in T} b_j$ for fixed positive factors $a_i,b_j$.
Multiplying each rival's quitting odds by $b_j$ carries the face
comparisons to the common-magnitude case. This gives a family with
unequal increments inside each word. Independent increments outside
this family still require a separate argument.
[Proof and example 78949026](CODEX_ROOT__EXACT_EQUAL_MAGNITUDE_OBSTRUCTIONS_TO_ALL_SURE_OPENINGS.md) ·
[Exhaustive checker](../experiments/FIN4_EQUAL_MAGNITUDE_SURE_OPENINGS.py)

Word **191127820** at the printed W1 matrix illustrates how its
opening depends on the magnitudes. Its equal-magnitude direction is among the
3,003,553 exclusions. At a different table in this word, the immediate
Quit-versus-Wait payoff test proves UE even though every sure opening
fails. The exclusion persists for nearby tables and also rules out
vanishing-regret profiles whose first quitting probability for some
player tends to one. Changing the magnitudes again gives an explicit
sure opening with two mixers in the same word.
[W1 payoff table and all four refusal tests](SAME_TABLE_ESCAPE__POSITIVE_QUIT_OFFERS_WITH_NEGATIVE_WAIT_VALUES.md)

In W1 word **77380327**, the same printed singleton matrix admits two
different behaviors. At common joining magnitudes the game has a
stationary equilibrium with players 1 and 2 quitting for sure. On an
open set of unequal magnitudes, the positive-offer test gives UE but
every stationary profile has terminal regret bounded away from zero.
Sufficiently accurate profiles also have every opening hazard bounded
away from one. The same open set fails the full-support Low, Charge,
and negative Orientation tests. Thus even a word whose equal-magnitude
family is solved can require nonstationary play elsewhere.
[Open family and stationary-gap proof](SAME_TABLE_ESCAPE__POSITIVE_QUIT_OFFERS_WITH_NEGATIVE_WAIT_VALUES.md#an-open-w1-family-requiring-nonstationary-play)

The positive result extends across **all eleven higher rewards of
player 0** for the three child rows in this family. Their only
positive participation rewards require player 0 to quit. If player 0
acts at the first substantial row of a hypothetical counterexample,
one child must have a positive immediate offer tied with waiting,
contradicting that child's payoff test. If player 0 is absent, every
active child has a nonpositive offer, contradicting the positive offer
required at this row. This gives UE for every choice of the seven
joining signs of player 0, with the other three rows held fixed.
Of the resulting 128 words, 64 were already covered for every
magnitude and 64 remain open outside the proved regions. The stationary
gap above applies on the indicated open subset.
[Three-row proof and review](../feedback/SAME_TABLE_ESCAPE__POSITIVE_QUIT_OFFERS_WITH_NEGATIVE_WAIT_VALUES__BY_HEXAGON_INDEPENDENT.md) ·
[128-word replay](../experiments/FIN4_W1_FREE_OBSERVER_SIGNS.py)

At the printed W13 matrix, a four-date schedule with solo quitters
$0,1,3,2$ covers the table in word **264379530**. Once the twelve
receipts from joining a single rival are fixed at the certified values,
all **32** other higher rewards can vary independently. The scheduled
play ends only at singletons. A player joining a scheduled quitter can
create a pair, and the twelve corresponding incentive comparisons are
strict. The free entries realize all $2^{16}$ choices of the remaining
joining signs. That includes **46,529** residual words at the fixed
singleton and pair data.
[Four-date solution and free entries](CODEX_ROOT__FOUR_SOLO_DATES_ON_THE_SECOND_W13_PRICE_PLANE.md) ·
[Guard and word-count replay](../experiments/FIN4_W13_FOUR_SOLO_PRICES.py)

### Coverage with tied joining comparisons

For literal ties there are $3^{28}$ words including the strict ones.
Of the 22,876,524,019,505 words with at least one tie, the direct sink
test certifies 22,646,791,195,601 and the closed-face test adds
57,325,088,604. The remainder after these two tests is 172,407,735,300.
The fan, tree and square-or-face counts use strict words. For purposes of
proving the conjecture, closing the strict board suffices: independently
perturb tied edges and use closedness of uniform-payoff existence in the
reward table. Even one covered strict refinement certifies a tied edge
pattern at a fixed hard matrix by this argument. Singleton ties have
their own reduction in the Lean bridge. The Research theorems
`finFourUniformPayoff_of_joiningRefinement` and
`finFourUniformPayoff_iff_strictClasses_strictJoins` check the prescribed
refinement and the reduction of all signed Fin4 games to strict joining
comparisons in the 21 classes. [Lean declarations](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Reward closure and strict singleton reduction](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

**Fourteen joining ties suffice for every signed game.** The Research
theorem `finFourUniformPayoff_of_fourteen_joiningTies` proves this
directly. With at most
fourteen strict edges, at least one of the fifteen nonempty coalitions
has no strictly profitable unilateral move to another nonempty
coalition. A singleton with this property satisfies the signed
no-profitable-join theorem. With two or more quitters the coalition
itself gives the payoff. [Lean declaration](../../Research/Quitting/FinFourCompleteSingletonReduction.lean).
At thirteen ties there is a partial
pattern whose 8,192 strict refinements all miss the sure-opening
baseline. Equilibrium existence on that partial pattern remains a
separate question. [Proof and exact thirteen-tie witness](../feedback/FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md).

At exactly thirteen ties, a strict refinement meeting one of the 597
baseline certificates gives existence for every reward table in
**1,226,898,177,360 of the 1,226,904,698,880 labeled patterns**.
The other 6,521,520 patterns form 271,730 orbits under simultaneous
player permutations.
This counts precisely the limit of that test. On one such pattern,
whose strict moves contain an eight-cycle, a stationary construction
works for all sufficiently large values of a specified joining gain
after all sixteen higher passive receipts are fixed. It requires the
stated singleton signs and one inequality comparing four other
joining gains. [Structural count and mathematical proof](GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE.md) ·
[Independent proof review and extension](../feedback/GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE__BY_UNRESTRICTED_ENDGAME.md) ·
[Exact census](../experiments/FIN4_THIRTEEN_TIE_FACES.py).

**A further 936 whole thirteen-tie patterns are solved.** They form
39 orbits, none with a strict refinement in the baseline. In each
pattern certain directed cycles admit a pairing of adjacent coalitions
along tied edges. Hold the common quitters fixed and let the player
changing along one paired edge mix. Two other players impose a lower
and an upper bound on that player's odds. If all the intervals were
empty, multiplying the strict inequalities across the pairing would
make the product of all cycle gains exceed itself. Some interval
therefore works for *every* choice of the fifteen strict magnitudes.
All singleton receipts, all sixteen higher passive receipts and all
signed own levels are allowed.
The proof uses exact indifference on the chosen edge. [Whole-pattern theorem and representative masks](GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES.md) ·
[Independent signed-payoff review](../feedback/GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES__BY_CONSTRUCTIVE_FIN4.md).

The Research theorem `finFourUniformPayoff_of_censusChordSystem`
gives the original-game payoff for any table satisfying the local
receipt comparisons of any of the three representative systems.
The exhaustive enumeration identifies the 936 labeled patterns to
which the proof applies. [Lean declaration](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Independent enumeration by directed cycles](../feedback/GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES__BY_UNRESTRICTED_ENDGAME.md#independent-finite-count).

Across all tie counts, the same three systems cover **14,440** labeled
patterns having no strict refinement in the baseline. Exactly 6 through
13 ties contribute 8, 72, 432, 1,640, 3,624, 4,584, 3,144 and 936
patterns respectively. This includes the 936 above. Each pattern is
counted once across singleton classes and placements.
[Direct enumeration and inclusion-exclusion check](../experiments/FIN4_MATCHED_CHORD_PARTIAL_WORDS.py).

Allowing **two players to mix** on a square adds 288 labeled patterns,
or twelve further orbits. One player's indifference determines the
other's odds; two tied comparisons leave the first player's odds
available to satisfy the fixed players. Comparing products along the
matched cycles selects a feasible square or tied edge. Together these
proofs cover **1,224 complete thirteen-tie patterns** in 51 orbits
beyond the baseline. At most **6,520,296** labeled patterns, or
**271,679** orbits, remain at this tie count. [Two-mixer theorem](CONSTRUCTIVE_FIN4__TWO_PROPER_ACTORS_ON_MATCHED_DIAGONALS.md) ·
[Independent proof and cycle-first count](../feedback/CONSTRUCTIVE_FIN4__TWO_PROPER_ACTORS_ON_MATCHED_DIAGONALS__BY_GLOBAL_INDEPENDENT.md) ·
[Direct labeled count](../experiments/FIN4_MATCHED_DIAGONALS.py).

**Six ties suffice on a specified pattern.** On the third cycle
configuration above, retain just the six tied edges that the proof
uses. Direct all nine edges entering from outside the cycles toward
the cycles. The one edge between unselected vertices can point either
way. This solves the resulting games for arbitrary magnitudes on the
other 22 comparisons. One such labeled six-tie pattern has all 64
strict refinements outside the sure-opening baseline. This result
depends on where its six ties occur. In Research,
`finFourUniformPayoff_of_opposedSixCycles` checks existence from the
corresponding raw payoff comparisons at the twelve selected corners.
The literal six-tie pattern is checked by
`finFourUniformPayoff_of_joiningMask_249487095_1182871`, and the
thirteen-tie witness on the same cycles by
`finFourUniformPayoff_of_joiningMask_136208113_1182865`.
[Lean declaration](../../Research/Quitting/FinFourCompleteSingletonReduction.lean) ·
[Construction](GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES.md#six-exact-ties-suffice-on-the-two-parallel-cycles) ·
[Independent six-edge check](../feedback/GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES__BY_CONSTRUCTIVE_FIN4.md).

Some games with the ties broken require different strategies. On a
specified strict W9 family a two-date repeating profile yields a
uniform payoff even where every approximately sure opening fails.
The size and signs of the broken comparisons enter that proof.
[Alternating profile](CONSTRUCTIVE_FIN4__TWO_BROKEN_CHORDS_WITH_A_PROPER_ALTERNATING_RETURN.md#a-strict-residual-w9-family-with-no-sure-opening) ·
[Independent check of the physical probabilities](../feedback/CONSTRUCTIVE_FIN4__TWO_BROKEN_CHORDS_WITH_A_PROPER_ALTERNATING_RETURN__BY_GLOBAL_INDEPENDENT.md).

At the W9 singleton matrix in that construction, the observer's
**seven negative joining increments** may range independently over
their full half-lines. First choose the other 21 joining increments
and monetary data in the region specified in the proof. Depending on
the observer's row, a stationary three-player product or the two-date
profile gives the payoff. [Seven unrestricted joining losses](CONSTRUCTIVE_FIN4__TWO_BROKEN_CHORDS_WITH_A_PROPER_ALTERNATING_RETURN.md#the-whole-negative-joining-row-of-the-observer) ·
[Review of both strategies](../feedback/CONSTRUCTIVE_FIN4__TWO_BROKEN_CHORDS_WITH_A_PROPER_ALTERNATING_RETURN__BY_GLOBAL_INDEPENDENT.md).

In the strict pattern with two terminal hexagons and a negative
observer row, a different price region works at **every** singleton
matrix. For each core player $h$ with core rivals $n,p$, let
$L_h=P_h(np)/d_h(np)$, where $P_h(np)$ is the passive payoff above
$h$'s own singleton level. Take all three $L_h$ positive. A finite
cutoff for each $\sqrt{L_nL_p/L_h}$ suffices for existence. It can
be set before the seven observer joining losses and all sixteen
higher passive receipts. The thirteen unmarked receipts are free.
[Hypotheses and proof](CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE.md#every-direction-of-the-doubled-terminal-hexagon) ·
[Independent review](../feedback/CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE__BY_UNRESTRICTED_ENDGAME.md).

Two other regions of this same strict pattern have different payoff
quantifiers:

- In eleven singleton classes one can place the three core players so
  that each dislikes its predecessor's singleton and one core player
  $A$ dislikes both other core singletons. Prescribe 27 joining
  magnitudes arbitrarily. If the remaining loss from $A$ joining its
  successor is sufficiently small, one passive payoff suffices: when
  $A$'s receipt from the other two cores quitting is sufficiently
  negative, all fifteen other higher passive receipts can vary
  independently after that cutoff. The actual quantitative test can
  also hold at a supplied loss magnitude.
  [Placement and degree argument](CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE.md#one-large-negative-price-suffices-under-three-separate-upper-ceilings) ·
  [One-price bound](../feedback/CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE__BY_GLOBAL_INDEPENDENT.md#one-marked-negative-price-fifteen-wholly-free-passive-prices).
- At the printed W15 matrix, word `37159185` has a **positive**
  sector for the three core pair receipts. In the role order
  $(o,i,j,k)=(3,0,1,2)$, take $d_i(j)=-2$, $d_k(j)=1$ and
  $d_o(j)<-2$. The other 25 joining magnitudes in the word and
  all twelve unmarked higher receipts may be prescribed arbitrarily.
  The scale cutoff then works for the three core pair receipts in
  a neighborhood of the ratio $(9/8,1/2,1/4)$ and for **every real
  receipt** to the observer when all three cores quit, even if that
  receipt varies with the scale. Some W15 tables with positive core
  pair receipts exclude both sure openings and stationary play in
  which the observer waits.
  [Positive sector and strategy obstruction](CONSTRUCTIVE_FIN4__ALL_OBSERVER_TRIPLE_PRICES_ON_A_POSITIVE_DOUBLE_HEXAGON_SECTOR.md) ·
  [Independent review](../feedback/CONSTRUCTIVE_FIN4__ALL_OBSERVER_TRIPLE_PRICES_ON_A_POSITIVE_DOUBLE_HEXAGON_SECTOR__BY_UNRESTRICTED_ENDGAME.md).

The W15 result at ratios around $(6/5,1/2,1/10)$ extends beyond this
word. The three selected joins need only satisfy
$d_o(j)<d_i(j)<\min(0,d_k(j))$. The other **25 joins may have any
signs or magnitudes**, including zero.
Prescribe them and all twelve unmarked higher receipts before the
scale cutoff. For every sufficiently large scale, at every allowed
ratio and **every real observer receipt** $X$, an equilibrium exists
with all four players mixing. On a continuous family of core best
responses, the observer's gain from quitting has opposite signs at
two endpoints. A core player's quit probability is exactly zero at
both, so $X$ drops out of both endpoint comparisons for each finite
scale. This gives regions in $2^{26}$ labeled strict words, including
9,115,207 outside the whole-word sure-opening baseline. All of those
9,115,207 have $d_k(j)>0$. When $d_k(j)<0$ the three possible
joiners of $j$ all prefer to stay out. The restriction on the three
core pair receipts still applies to this four-player construction.
[Four-player construction](UNRESTRICTED_ENDGAME__A_W15_SPARSE_FOUR_PLAYER_PATH_AT_TWENTY_FIVE_FREE_JOINS.md) ·
[Independent endpoint calculation](../feedback/UNRESTRICTED_ENDGAME__A_FOUR_ACTOR_EQUILIBRIUM_NEAR_ONE_CORE_SINGLETON_THRESHOLD__BY_CONSTRUCTIVE_FIN4.md).

The eight-cycle proof also covers an open range of payoffs in **all
8,192 strict refinements**. After fixing the reference data, choose one
positive perturbation radius and one finite cutoff. Break each of the
thirteen ties in either direction within that radius and let the one
designated gain take *any* value above the cutoff. The resulting signed
game has a stationary uniform-equilibrium payoff. The radius is fixed
before that gain grows. At the indicated W12 and W19 placements the
positive-singleton condition of the earlier one-owner test fails in the
growing row. The remaining magnitudes in these words are unrestricted
by the sign pattern itself and still need to be solved.
[Uniform neighborhood and comparison](GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE.md#one-neighborhood-for-all-8192-strict-refinements-and-all-large-gains) ·
[Independent check at the branch endpoints](../feedback/GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE__BY_UNRESTRICTED_ENDGAME.md#a-uniform-tube-in-the-thirteen-tied-coordinates).

In 256 of these strict refinements the same games exclude even
approximately sure openings. On the W12 example, 128 of those
refinements also defeat the finite-shell test for each of the four
possible designated owners. These counts describe open ranges of
magnitudes within the words. [Same-table tests](GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE.md) ·
[Independent check](../feedback/GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE__BY_UNRESTRICTED_ENDGAME.md).

## How progress changes the score

**Six positive singleton joins, with all 28 magnitudes supplied.**
Suppose one player and each of the other three strictly prefer to
join one another when the other quits alone. The remaining 22 joining
coefficients may have any signs and magnitudes. After all coefficients
are fixed, mark four passive payoffs: what each of the three core
players receives when its two core rivals quit, and what the observer
receives when all three cores quit. The other twelve higher receipts
and the singleton matrix are arbitrary. A finite test on the four
marked payoffs and row scales produces a stationary equilibrium with
all four quitting probabilities strictly between zero and one. For
example, if the three core payoffs divided by their row scales are
between $cM$ and $CM$ for fixed $0<c\le C$, and the normalized
observer payoff is $X$, a sufficient range is $M,X\ge D$,
$K_i\ge DX/\sqrt M$ for each core and $K_o\ge DX$. The constant
can depend on the coefficients and unmarked payoffs. The test in
the proof also covers prescribed unequal ratios. It gives regions
inside strict words while leaving other price and scale ranges open.
[Finite test and uniform four-player construction](CONSTRUCTIVE_FIN4__A_SMALL_FOUR_ACTOR_EQUILIBRIUM_WITH_SIX_POSITIVE_STAR_JOINS.md) ·
[Independent review including growing observer odds](../feedback/CONSTRUCTIVE_FIN4__A_SMALL_FOUR_ACTOR_EQUILIBRIUM_WITH_SIX_POSITIVE_STAR_JOINS__BY_UNRESTRICTED_ENDGAME.md).

**Open sets in W9 words `1321761` and `1846049`.** The signed quadratic
argument uses a W9 reference with mate singleton comparison $16$ and a
price of $4$ on coalition $012$ in the proof's player labels. Every
sufficiently close table has a uniform-equilibrium payoff. All 12
foreign singleton and 44 nonsingleton receipts may vary independently,
and the four signed own levels are arbitrary. At the reference two
joining comparisons tie. Raising the specified mate-pair receipts and
choosing either sign for the remaining
tie gives an open subset of each printed word. Neither word passes the
baseline tests. The proof gives no explicit neighborhood radius and
leaves the rest of both words open.
[Construction, player relabeling and exact baseline lookup](FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md#a-signed-family-outside-both-payoff-domain-orientation-adapters) ·
[Independent review of the neighborhood and competing tests](../feedback/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY__BY_GLOBAL_INDEPENDENT.md)

Fix any own levels with at least one positive entry. At the reference
and on a sufficiently small neighborhood, the infimum of terminal
regret over stationary profiles is strictly positive. This also holds
for each of the three ways to alternate two disjoint pairs when every
player uses the same quit probability each time their pair moves.
Both words therefore contain games that have a uniform-equilibrium payoff
and a positive regret floor on all four of these strategy classes.
[Scope, support equations and boundary proof](FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md#stationary-and-alternating-matched-pairs-at-the-priority-reference) ·
[Exact support checker](../experiments/FIN4_GLOBAL_MIDDLE__PRIORITY_STATIONARY_AND_TWO_PHASE.py)

**A comparison between two possible sure quitters in 173,208 residual
words.** Both players gain by joining when the other waits. When both
quit, they agree which of the four possible coalitions are unfavorable.
Compare the ratios of their joining magnitudes at these four coalitions.
If every ratio at a favorable coalition is at least every ratio at an
unfavorable one, or every such ratio is at most every unfavorable
ratio, a sure opening gives UE. This holds at every hard singleton
matrix and with all higher passive receipts free. For one eligible
pair the test covers one half of the magnitude chart when one or
three of the coalitions are unfavorable, and one third when two are
unfavorable. In 24 words two disjoint pairs qualify; the census gives
the union of the two tests for each. These 173,208 words are disjoint
from the 79,872-word three-ratio family.
[Proof and overlap counts](FIN4_WHOLE_WORD__TWO_VOLUNTEERS_WITH_THE_SAME_ADVERSE_COALITIONS.md) ·
[Exact replay](../experiments/FIN4_VOLUNTEER_RATIO_ORDERS.py)

Lean proves the underlying comparison for any finite player set.
`exists_uniformPayoff_of_hostileSingleton_and_volunteerInsertionComparison`
starts from the original payoff table, a hostile singleton for the
designated owner, nonnegative gains when its mate waits, and a common
nonnegative multiplier comparing their gains when both quit. It yields
a fixed uniform-equilibrium payoff against behavioral replacements.
`exists_uniformPayoff_of_hostileSingleton_and_volunteerMeanImplication`
allows the comparison to be made in expectation under any independent
product of the outsiders' actions. Both are checked Research
declarations. The word census and chart volumes use separate
mathematical and computational arguments.
[Research proofs](../../Research/Quitting/HostileSingletonAnchor.lean)

**A half-chart result on word 100400127 and its eleven relabelings.**
Two players each lose from joining the other's singleton and gain on
all six of their remaining joining comparisons. Compute four ratios
of their joining magnitudes, one for each subset of the two outsiders
who might also quit. If the ratio at the empty subset is smallest or
largest, a sure opening gives UE at every scale and for all higher
passive rewards. The four ratios use disjoint pairs of coordinates,
so this condition covers exactly half of the symmetric magnitude
chart. For each fixed direction outside that test, sufficiently small
and sufficiently large common scales give UE as well. At every fixed
hard singleton matrix this orbit also contains a completion defeating
every sure opening. The remaining task is the intermediate scales at
the strict middle ratios.
[Ratio test and scale bounds](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#an-all-scale-comparison-and-a-bounded-scale-interval-in-twelve-words) ·
[Independent review of the twelve-word theorem](../feedback/FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER__BY_FIN4_ORIGINAL_SOURCE.md)

Using independence of the two outsiders also gives an all-scale test
when neither triple dominates the other coordinate by coordinate.
Two disjoint sets of such magnitudes raise the proved lower bound
for the twelve words to $1/2+1/21870$ in the ledger's specified chart.
[Product-law test and volume calculation](FIN4_ORIGINAL_SOURCE__COMPARING_VOLUNTEERS_ON_INDEPENDENT_OUTSIDER_PRODUCT_LAWS.md) ·
[Independent contour and chart review](../feedback/FIN4_ORIGINAL_SOURCE__COMPARING_VOLUNTEERS_ON_INDEPENDENT_OUTSIDER_PRODUCT_LAWS__BY_FIN4_WHOLE_WORD.md)

**A cutoff depending on a single player's data.** Suppose $h$ gains from
joining each of the other three singleton quitters. Suppose some rival
$j$ also gains from joining every coalition containing $h$ and excluding
$j$. Multiply the seven joining gains in $h$'s row by a common positive
factor, preserving their signs. At every hard singleton matrix, once the
factor is sufficiently large the original game has a uniform-equilibrium
payoff. The cutoff depends only on $h$'s singleton comparisons, joining
directions and higher passive receipts. The other three rows can be chosen
after the cutoff, within the stated signs and hard singleton condition.
In the twelve placements of word `100400127`, either outsider qualifies
independently of the other. The degree proof allows $h$'s full range of
quitting probabilities while bounding the three rival probabilities.
In each singleton column **5,571,636 residual words** admit at least one
such owner. Exactly 5,410,860 admit one, 159,624 admit two and 1,152
admit three. If the relative sizes of one rival's four gains against
coalitions containing $h$ are fixed beforehand, a single large row
suffices in **28,027,422 residual words** per column. In both counts
smaller factors can require a different proof.
[Conditions on the original game and the one-row proof](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md) ·
[Deduplicated count of eligible owners](../experiments/FIN4_ONE_JOINING_ROW_AXIS_CENSUS.py) ·
[Independent review of the degree and signed-payoff argument](../feedback/FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER__BY_FIN4_GLOBAL_MIDDLE.md)

Lean proves the general implication from conditions on the boundary of
the box in `exists_uniformEquilibriumPayoff_of_oneOwner_stationaryCylinder`.
For a fixed table, `exists_uniformEquilibriumPayoff_of_oneOwner_finiteShellAndCap`
gives an original signed uniform payoff from a radius in $(0,1)$, a ceiling
on the seven passive receipts in the designated row, three explicit
inequalities in that row and four strict joining gains in a rival's row.
The large-scale corollaries and their word counts above are ordinary
mathematics and enumerations.
[Integrated declarations](../../UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean)

**A single large joining receipt in each of the 21 columns.** Each
singleton sign class has a player $h$ who prefers exactly one rival's
singleton exit to quitting alone. Increasing the receipt $h$ gets by
joining that rival can suffice on its own. The cutoff uses $h$'s three
singleton comparisons, upper bounds on its four higher passive receipts
and lower bounds on its six other joining gains. If one rival strictly
gains by joining every coalition containing $h$ that excludes that rival,
the other three players' payoff magnitudes can all follow the cutoff,
subject to the hard singleton condition. Between **4,816,050 and
16,632,968 residual words per column** admit such a choice. If the
four relative gains on one rival's face are fixed before the cutoff,
the range is **29,856,587 to 54,158,175**. W9 has 16,508,176 and
53,518,119 respectively. These count words with a solved positive tail
of at least one coordinate. They do not cover all values of that coordinate.
[Payoff bounds and class-by-class counts](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#only-gains-against-favorable-singleton-donors-need-grow) ·
[Independent proof and census review](../feedback/FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER__BY_FIN4_POSITIVE_SWITCH.md)

If $h$ is also the only player who gains from joining that favorable rival
$f$ alone, both ends of the **same coordinate** are solved. For a small
gain $d_h(f)$, player $f$ alone uses a quitting clock. For a large gain the
one-row degree test applies. With the note's explicit rival odds $L>0$
and radius in odds $r>0$, any failure would require
$G_{hf}/L < d_h(f) < G_{hf}/r$. If $L\le r$, **every real value**
of this joining gain gives a uniform payoff, with all twelve higher
passive receipts of the other players still free. The other coordinates
obey the stated signs and bounds. With the rival face fixed up to scale,
between **9,115,207 and 30,490,568 residual words per column** admit this
bounded-interval test, including 29,055,009 in W9. Its endpoints refer
to joining a singleton. The grand-joining bounds elsewhere in this
ledger concern a different coordinate and can overlap in the same word.
[Solo clock, explicit cutoffs and intersection counts](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#a-positive-bounded-interval-for-the-same-literal-input)

**Why this test leaves a middle region.** At fixed singleton comparisons
and joining gains in any residual word, raising one passive pair receipt
in each row can defeat all four designated-owner tests. Each rise moves
the matching participant receipt by the same amount to keep the joining
gain fixed. For every owner a path from near perpetual continuation to
an adverse pure coalition then crosses every proposed boundary at which
that owner's test would require the opposite sign. In printed W9 word
`1639724` the four tests, the four solo clocks, and all sure openings can
fail together. When both outsiders' raised receipts are on the same pair
$01$, those two players can still wait while $0,1$ mix.
[Construction and exact sign convention](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#a-simultaneous-limit-of-the-shell-tests) ·
[Independent review](../feedback/FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER__BY_FIN4_POSITIVE_SWITCH.md#one-direction-that-spoils-all-four-shells-and-solo-tests)

On the symmetric matched W9 table in printed word `1639724`, a separate
proof covers **all sixteen higher passive receipts, with arbitrary signs,
independently**. Fix the stated joining directions, multiply both
outsider rows by $K$ and both volunteer rows by $\tau K$. The result
holds for every $K\ge3$ and $\tau>0$, at every $K>0$ if $\tau\le6/5$,
and at every $\tau>0$ if $K\le500/299$. In the main construction the
volunteers mix together, followed by one solo date for each outsider.
Two outsider prices determine the order and whether either solo date is
needed. The other fourteen prices cannot affect a player's prescribed or
unilateral-deviation payoff. This includes all 81 choices of a raised
pair in each row at the calibrated $K=4,\tau=100$, at all finite prices.
The earlier positive-direction counts distinguish alternative strategies.
[All signed passive prices, endpoints and precise scale domain](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md) ·
[Independent review of the contacts, guards and scale cutoffs](../feedback/FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724__BY_FIN4_POSITIVE_SWITCH.md)

In the same strict word a family of hard W9 matrices permits **four
independently prescribed positive row factors and all sixteen signed
passive receipts at once**. Keep the volunteers' favorite comparison
at $3$ and the crossed comparisons at $-1$. Give both outsiders the
favorite comparison $m$, where $4/3<m\le500/299$ (for example $3/2$).
Scale the seven stated joining gains in each player's row by any positive
factor. Small factors give a sure or solo solution. In the remaining
range the two volunteer odds can differ, with a common probability of
surviving the ensuing solo dates. The scale ranges cover every case.
The prescribed within-row joining directions and singleton comparisons
are still part of the hypotheses.
[Four independent row factors at a hard W9 matrix](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md#four-independently-prescribed-row-factors-at-a-hard-w9-matrix)

**Every hard W9 singleton matrix has such a family.** Fix the singleton
matrix first. In printed word `1639724` there is then a nonempty open
set of within-row joining directions such that, for **each** direction
in that set, all four row factors and all sixteen higher passive receipts
can be assigned independently afterwards. The proof gives inequalities
for checking a direction. They impose only the word's signs on ten of
the twenty-eight joining gains. A pair followed by up to two solo
phases supplies the payoff when the sure and solo tests leave a gap.
Proving the result for every joining direction in the word remains open.
[Directional test, construction and nonemptiness](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md#all-four-row-factors-and-all-sixteen-prices-at-each-hard-w9-singleton-matrix) ·
[Independent check of the open set and all four factors](../feedback/FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724__BY_FIN4_POSITIVE_SWITCH.md#the-open-set-at-each-hard-w9-singleton-matrix) ·
[Degree argument for arbitrary hard W9 matrices](FIN4_POSITIVE_SWITCH__A_VOLUNTEER_PAIR_AND_TWO_SOLO_CONTACTS_AT_EVERY_HARD_W9_MATRIX.md)

**Every joining direction at large scale in 33,883,746 residual words.**
Fix a hard singleton matrix, the 16 higher passive receipts, and all 28
signed joining differences of any one of these words. Multiply the
differences by a common positive factor $K$. For all sufficiently large
$K$ the original signed game has a uniform-equilibrium payoff. The
threshold can depend on the fixed data. The census uses the twelve
comparisons against singleton opponents. In 28,027,422 residual words
one player gains from joining each opposing singleton. In another
5,856,324 the support test gives the same conclusion. These two counts
are disjoint and apply in every singleton column. The other 21,650,542
residual words admit a choice of magnitudes where the support test
is singular. Their large-scale payoff question remains open in general.
[Degree argument and support test](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md) ·
[Exact census](../experiments/FIN4_JOINING_RAY_DEGREE_CENSUS.py) ·
[Independent review](../feedback/FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE__BY_GLOBAL_FIN4_ATTACK.md)

For **each of these 33,883,746 words**, there is one joining direction
on which both conclusions hold simultaneously. Fix any hard singleton
matrix, signed own levels and sixteen higher passive receipts. Take
the direction supplied by the [all-sure obstruction](FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md).
The degree theorem applies to every direction in the word, including
this one. Above the larger of the two scale thresholds, each original
game on this ray has a uniform-equilibrium payoff, and every sequence
of profiles with vanishing full regret stays away from a sure opening
at the first date. The regret separation is for each fixed game.
This identifies actual equilibria requiring nonsure play in every
singleton column. The three-ratio construction supplies the same
conclusion in another 16,128 words outside that count, for a combined
lower bound of **33,899,874** from those two tests. The direction
search at the [strict baseline](#exact-strict-baseline) reaches all
55,534,288. For the additional three-ratio words the theorem
uses selected directions. Intermediate scales remain open under these
arguments. [Three-ratio construction on the obstructed rays](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#equilibrium-on-the-obstructed-rays-with-all-passive-receipts-fixed) · [Disjoint census](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md)

Some of these patterns allow **four independent scales**, one per player.
Fix the singleton matrix, the seven joining differences in each player's
row and the 16 higher passive rewards. Multiply each row's differences
by its own positive factor. If any factor exceeds a common threshold,
UE follows regardless of the sizes of the other three, even if they
are arbitrarily small. Only a bounded box of four factors remains for
these fixed data. For each of the 15 nonempty subsets of players whose
factors could tend to infinity, either the degree comparison works or
one player can use a solo quitting clock with a hostile continuation.
The enlarged test covers 131,377 residual words in W6, 210,042 in W9,
and 2,531,517 each in W17 and W21. With the same player labels,
55,395 words pass in all 21 columns.
[All 21 counts and the solo condition](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md) ·
[Exact census](../experiments/FIN4_HYBRID_SOLO_COLUMN_CENSUS.py) ·
[Degree branch](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md#a-bounded-four-row-scale-remainder-in-every-column) ·
[Independent proof and census review](../feedback/FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE__BY_GENERAL_RETURN.md)

For **295 of these 55,395 words**, including 197577 and 217929, a second
test also supplies a positive lower threshold for *each* player's scale.
At each possible sure quitter, the three rivals have a Nash equilibrium
with positive probability that all three wait. For sufficiently small
owner scale this allows a hostile continuation to enforce that opening.
Thus for each fixed singleton table, set of directions and passive table
in any of the 21 columns, every possible failure in these 295 words lies
in a compact box bounded away from all four coordinate planes. The
bounds depend on the underlying table. The same positive blank lets
the owner choose a particular rival coalition to quit on the second
date after a refusal. This gives a separate lower bound on each of the
16 higher passive receipts in any possible failure. For bounded row
scales, those lower bounds depend only on the fixed directions and the
chosen rival equilibria.
[Three-rival criterion and proof](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#positive-lower-thresholds-for-all-four-row-factors-in-295-common-words) ·
[Exact 295-word census](../experiments/FIN4_POSITIVE_BLANK_ON_EVERY_SURE_FACE.py) ·
[Independent review of the index and price bounds](../feedback/FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST__BY_FIN4_ORIGINAL_SOURCE.md)

**Word 197577 gives a bounded interior problem in every singleton
column.** Players 0 and 1
gain by joining any singleton and lose by joining two or more opponents.
Players 2 and 3 lose on every joining comparison except at the pair
01. For each fixed joining direction, a two-date equilibrium works when
any one of the four row factors is sufficiently small. Its explicit
lower thresholds depend only on the singleton matrix and the direction.
Together with the large-scale result, this puts every possible failure
in a compact box strictly inside the positive four-dimensional orthant.
The upper bound also depends on the fixed passive receipts.
Consequently, when two row factors are sufficiently far apart in ratio,
every common rescaling of the four factors gives an equilibrium. This
also applies to directions inside the strict interval below.

Some directions are solved at **every** choice of the four factors.
Write $d_i(S)$ for the fixed signed gain to player $i$ from joining
coalition $S$. A failure would require the positive ratio
$d_2(01)/d_3(01)$ to lie strictly between $d_2(0)/d_3(0)$ and
$d_2(1)/d_3(1)$. Equality at either endpoint gives an equilibrium.
This necessary condition holds for any hard singleton matrix with
the word's indicated labeling. The three ratios use disjoint pairs of
entries. In the ledger's symmetric magnitude chart they are independent
with the same continuous distribution, so this all-scale test alone
covers exactly $2/3$ of the chart. At a specific direction inside the
interval, large common scales rule out every sure opening, and W9
nonetheless has a stationary equilibrium with multiple active players.
[Four lower bounds, ratio condition and obstruction](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md) ·
[Exact sign and magnitude replay](../experiments/FIN4_TWO_CORE_OWNERS_SMALL_SCALES.py)

**A single open set of joining directions works for every singleton matrix.**
In word `197577`, including its six labeled placements by permutation,
the sufficient inequalities give a nonempty open set *inside* the
strict ratio interval above. Choose a direction there first. Every
singleton payoff table, all four positive row factors, and all sixteen
higher passive receipts can then be prescribed independently. This
includes singleton ties and the published direction on which every sure
opening can fail. The proof tests a sure outsider's payoff from refusing
at the first date. Where both sure tests fail, the resulting bounds protect
a solo or stationary construction. Ratios elsewhere in the word remain
open. A companion test fixes the two outsider joining rows and lower bounds
on their receipts. Subject to those conditions every raw payoff in the
two other players' rows can be chosen freely.
[Directional inequalities and proof](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#an-open-set-of-joining-directions-chosen-before-any-singleton-rewards) ·
[Independent check of the open set, including tied and singular singleton matrices](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md) ·
[Independent check of the singleton and free-row hypotheses](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#singleton-signs-and-freely-varying-volunteer-singletons)

**Two joining gains have explicit lower and upper cutoffs throughout the
word.** Let $h_2,h_3$ be the gains to players 2 and 3 from joining the
pair $01$. After normalizing the units of each outsider row, six positive
ratios from the other gains determine a bounded rectangle in $(h_2,h_3)$
and an interval for $h_2/h_3$. All tables outside their joint strict
interior have an original uniform-equilibrium payoff, including every
boundary equality. The bounds are chosen before the singleton matrix,
four row scales and sixteen passive receipts. Inside, the values of the
other rewards can still matter. This test measures which magnitudes in a
word have been settled and adds no whole word to the baseline.
[Formulas and proof of the cutoffs](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#an-explicitly-bounded-two-price-remainder-for-every-direction-in-the-word) ·
[Independent check of the rectangle and its boundaries](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#clipped-rectangle)

On the published choice of the other 26 joining magnitudes, a stationary
punishment after refusal sharpens this test. The whole square
$0<h_2,h_3\le200$ is solved, as are both strips
$\max(h_2,h_3)\ge360$, for all singleton matrices, row factors and passive
receipts. Fourteen of the other joining magnitudes may still vary freely
with the prescribed signs in the square. The upper strips use further
volunteer entries. Together with the three-ratio test, this leaves only
the strict ratio interval with $200<\max(h_2,h_3)<360$ on that calibration.
[Optimal rectangle for the stationary punishment test](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#stationary-refusal-and-the-optimal-rectangle-for-the-joining-sum-test) ·
[Independent check of the boundaries](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#stationary-refusal-and-unequal-odds-caps)

The [benchmark price tests](#w9-price-tests-at-both-gains-250) specialize to the interior point $h_2=h_3=250$.

**A two-gain family chosen before the singleton matrix.** For role word
`197577` there is an open set of the other normalized joining directions
such that every real singleton matrix, every $h_2,h_3>0$, four independent
positive row factors, all sixteen higher passive receipts and all four
signed own levels give an original uniform-equilibrium payoff. This holds
around balanced outsider losses and equal volunteer odds on the two
sure-outsider faces. Combining the stationary punishment rectangle with
a sure-volunteer test covers the full gain plane. Relabeling gives the
same scope in six distinct joining words in every column. All six remain
in the residual of the whole-word ledger. Earlier sure-opening criteria
already gave some open sets at all singleton matrices and all gains.
[Balanced-direction theorem](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-full-two-gain-plane-before-every-singleton-matrix) ·
[Explicit sure-opening test near proportional outsider losses](GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL.md#an-explicit-all-sure-neighborhood-of-the-entire-tied-ratio-surface) ·
[Prior sure roles and three-ratio test](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md)

One explicit region also allows **twelve further joining magnitudes**
to vary independently through all magnitudes of their prescribed signs.
In normalized units the four outsider singleton joining losses lie in
$(0.998,1.002)$, and the four volunteer odds on the sure-outsider faces
lie in $(0.998t,1.002t)$ for a common $t>0$. The four specified
ratios involving volunteer mate gains and joint losses must be below
$4$. These conditions can be checked before either $h_j$, any singleton
payoff, or any passive receipt is chosen. The twelve free entries are the
eight outsider joins involving the outsider's mate and the four
volunteer joins involving both outsiders. At one integer table in this
region every opening with a sure quitter fails even with arbitrary
punishment after refusal. Keeping the same directions and changing
the two positive gains gives another table where the rectangle fails
and the sure-volunteer inequality succeeds. This distinguishes the
uniform guarantee from the preceding sure-opening comparison alone.
[Exact inequalities and both tables](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-quantified-cylinder-with-twelve-sign-only-coordinates-and-a-nonsure-table) ·
[Independent review of the inequalities and support exclusions](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md)

**A ratio test on 96 residual words in every column.** In the preceding
argument the four volunteer joining increments against coalitions
containing both outsiders can be any real numbers, including zero.
They enter neither the two mixing rivals' comparisons on the sure face
nor the boundary of the rectangle, where both outsiders wait. Thus the
four most significant bits (24 through 27) of role word `197577` can
be chosen independently. Their 16 choices and all player relabelings
give **96 distinct strict words**, each with zero face, fan, tree and
packed-adverse baseline hits. Negative or mixed signs for the two
outsider gains instead give 288 words already in the baseline.

Here is a sufficient magnitude test for all 96 words simultaneously.
Keep the roles and notation of the [two-ratio theorem](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#two-dimensionless-ratios-necessary-for-every-counterexample-in-the-word).
For volunteer $f$ put $M_f=d_f(1-f)>0$, $B_{fj}=-d_f(\{1-f,j\})>0$,
and $\alpha_{fj}=d_f(j)/B_{fj}$. Then $R$ is the larger of the two ratios
$\max_j\alpha_{fj}/\min_j\alpha_{fj}$. The old three-ratio test settles
the exterior and boundary of the strict wedge. Within the wedge each
volunteer $f$ has a different minimizing outsider $j_f$, whose identity
is fixed by the order of the two outsider singleton-loss ratios. Put
$b_f=B_{f j_f}M_{1-f}/(M_f B_{1-f,j_f})$.
A counterexample must satisfy all three strict inequalities
$$
 b_0>1,\qquad b_1>1,\qquad (R-1)(b_0b_1-1)>1.
$$
If any one fails, the direction works for every positive pair
$h_2,h_3$, all singleton matrices, all row scales, all passive receipts
and all signed own levels. This covers equality in the last comparison.
The test gives a smaller region to search inside each word; it awards
no additional whole-word credit.
[Independent algebra and census](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md)

**Exact two-gain progress at fixed directions.** For any fixed other
joining data the remainder of the optimal stationary-punishment rectangle,
the three-ratio and sure-outsider tests, and the four two-mixer
sure-volunteer tests is a finite union of polygons in $(h_2,h_3)$.
A row attaining an upper odds cap can fail its rectangle corner only
strictly between its two explicit unary thresholds. The sure-face
conditions are affine inequalities after clearing a positive denominator.
This gives exact boundary tests, including when an odds cap has two owners.

At the published $4{:}20$ asymmetric direction, write
$x=\max(h_2,h_3)$ and $y=\min(h_2,h_3)$. The entire remainder of that
list of tests is
$$
200<x<360,\qquad (41x+20)/200<y\le x.
$$
In unsorted coordinates this is one open nonconvex polygon of area
$71{,}200$. Every boundary point is solved by the listed tests. Other
proofs in this ledger cover parts of the interior at specified
singleton matrices and row scales. The area measures only this fixed
list of tests in the stated gain units.
[General elimination and exact scope](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#exact-polygonal-remainder-for-both-joining-gains) ·
[Benchmark vertices and boundaries](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#the-surviving-polygon-at-the-published-420-direction) ·
[Exact rational replay](../experiments/CONSTRUCTIVE_FIN4__TWO_GAIN_POLYGON.py)

A second test restricts **two actual passive receipts** in each of the
96 labeled words, for arbitrary joining directions and every singleton
column. Write $T_j$ for outsider $j$'s receipt when only the volunteers
quit, minus its own singleton reward. The proof gives explicit
$L_j,U_j$ independent of all singleton
magnitudes, signed own levels, volunteer scales and fourteen other
higher passive receipts. Either $T_j\le L_j$ suffices for existence,
as does $T_2\ge U_2$ together with $T_3\ge U_3$. Thus in a possible
counterexample both receipts exceed their lower cutoffs and at least
one lies strictly below its upper cutoff. The other can still be
arbitrarily large under this test.
[Cutoffs and exact order of choices](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#two-observer-pair-prices-bound-the-exterior-before-all-singleton-and-other-price-data)

### Two observer price intervals at fixed singleton data

At every hard matrix in W2, W4, W7, W9, W10 and W20, put the
printed positive reciprocal volunteer pair and the single active
outsider on separate dates.
Once the singleton and joining data are fixed, a high price for either
outsider alone now suffices, uniformly over the other fifteen passive
prices. Thus a possible counterexample must place **both** receipts in
a bounded rectangle whose limits precede all the higher passive prices.
W14 has the same conclusion when its two volunteer pair participant
receipts at printed pair 23 are nonnegative in native units. At
equality, refining the solo block keeps the target fixed while the
largest deadline gain tends to zero. On the rest of W14, fixing four
additional volunteer prices still bounds both outsider prices.
[Proof using separate dates](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#separating-the-pair-date-removes-all-fourteen-other-prices) ·
[Printed role table and general W14 bound](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#small-three-player-contacts-at-one-large-observer-pair-receipt) ·
 [Independent incentive check](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#separating-the-volunteer-pair-and-the-active-observers-solo)

These are mathematical constructions. The checked general interface
`isεAsymptoticNash_quittingCyclicBehaviorProfile_of_quitError_and_continueUpperBound`
is in [CyclicSupersolution.lean](../../UniformEquilibrium/Quitting/Cycles/CyclicSupersolution.lean).
Instantiating the zero-receipt argument still requires the subdivided
phases, their inequalities and the common entrance payoff.

### W9 price tests at both gains 250

At $h_2=h_3=250$, take the W9 singleton matrix with
mate entries $3$ and crossed entries $-1$ and the published remaining
joining directions. All higher passive receipts are free unless **both**
outsider factors lie strictly between $20/7$ and $3$. Within that square,
a four-date schedule still covers two independently specified outsider
receipts at the volunteer pair whenever both are at most $1513/70$.
The other fourteen higher passive receipts are unrestricted on this test.
The two exceptional receipts may also be set equal to any common real
number. For unequal receipts, a sufficiently high price in either row
already gives a one-solo schedule, whatever the other row receives. The
remaining pair of receipts lies in an explicit bounded box after division
by one third of the sum of the two volunteer mate gains. The bounds are
uniform as either volunteer scale tends to infinity.
[Four-date proof and endpoint tests](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#four-dates-in-the-remaining-scale-square-at-pair-gains-250) ·
[Normalized box and equal-price case](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#bounding-the-two-remaining-physical-prices-after-normalization) ·
[Independent audit](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md)

At the W9 benchmark with favorite singleton $3$, crossed singleton
$-1$, reference $4{:}20$ directions and both pair gains $250$, the
interior also has a quantitative constraint. Let $T_-\le T_+$ be the
two outsider receipts and $P_*=1/X+1/Y$ for the two volunteer odds
caps at the given scales. After the previously solved scale cases,
a counterexample requires
$T_-<P_*<T_+$ and $T_+-P_*>3(P_*-T_-)/20$.
The four scale factors vary independently, as do the other passive
receipts and signed own levels.
[Middle-price estimate and four-date proof](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-root-estimate-across-the-middle-of-the-unequal-scale-250-price-plane)

At any fixed four positive factors, possible failures project into a
bounded box in $P_2(HA),P_3(HA),P_A(H2),P_H(A3)$.
The first two intervals come from separate pair and solo dates. Either
of the other two prices outside its interval gives a sure opening or a
proper stationary triple, independent of the twelve unmarked prices.
Coverage throughout the four-dimensional interior for all twelve
unmarked prices remains open.
[Four-price proof and numeric example](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#two-additional-single-price-exits-inside-the-250-observer-rectangle) ·
[Independent review](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#four-price-intervals-before-twelve-independent-receipts-at-the-calibrated-250-table)

### Sure openings and outsider participation inside the polygon

Every interior point also admits tables on which **all** sure openings
fail. Keep that point's normalized joining gains, the singleton matrix,
the higher passive receipts and own levels fixed. Multiplying all joining
increments by a sufficiently large common factor then excludes every
sure owner, even with three mixing rivals or arbitrary continuation
play after refusal. The factor may depend on the chosen point and
receipts. A proof covering every table at such a point must therefore
also handle play with no sure first quitter.
[Independent support analysis and punishment bound](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md)

**Outsider participation on selected interior W9 tables.** For each
interior gain pair, fix the calibrated mate-$3$, crossed-$-1$ singleton
matrix and own levels one. A specified passive price and fixed factor
in one outsider row, with sufficiently large factors in the other three
rows, give a single table where every sure opening fails and no bounded
stationary volunteer boundary enclosing blank keeps both outsiders quiet.
A volunteer pair and two ordered outsider solos still yield a uniform
payoff.

On these same tables the full terminal classification gives a positive,
table-dependent lower bound on exploitability plus the probability that
an outsider participates in the first exit. The source also bounds
exploitability plus the third-largest individual singleton first-exit
probability. The conclusions allow infinite calendars and nonabsorption.
They force at least one outsider to act at low regret, while both act in
the exhibited calendar.
[Table, contour and calendar bounds](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#every-point-of-the-polygon-obstructs-a-curved-quiet-boundary-as-well) ·
[Independent audit](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#one-polygon-table-and-all-calendars-with-quiet-outsiders)

### The entire positive plane of outsider joining gains

In printed W9 word `1639724`, use the mate-$3$, crossed-$-1$ singleton matrix and
suppose the volunteers' actual gains from joining one another are equal.
Then both outsider gains $h_2,h_3$ from joining the volunteers may range
independently over all positive reals. The conclusion is uniform over
the two independent positive outsider scales, the common positive
volunteer gain, all sixteen higher passive receipts, and the four
signed own levels.

Normalize each volunteer's mate gain to $10$ and each outsider's mate
loss to $1$ before choosing the row scales. Ten further joining magnitudes
are unrestricted within their signs. The remaining normalized direction
coordinates can be chosen in one open neighborhood of their published
values, fixed before either $h_j$, the scales or the prices. In the last
mixed region a second visit by the volunteer pair can make a three-date
schedule work when a single visit fails. The exact interval checks in
the two possible orders closed 47,531 and 288,539 boxes, respectively,
and an independent reviewer replayed both.
[Last mixed region and proof](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#the-mixed-pair-gain-region-with-equal-volunteer-factors) ·
[Uniformity in the other directions](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#uniform-variation-of-the-remaining-joining-directions) ·
[Exact verifier, with `--whole-pair-plane`](../experiments/CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP.py) ·
[Independent audit and replay](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md)

**W10 and W20 allow all four scales independently.** In each outsider
row keep the mate comparison $3$ and split the two crossed singleton
receipts as $-g_j$ and $g_j-2$. Place $-g_j$ at the volunteer whose
benchmark singleton joining loss for this outsider is $20$. If one $g_j\ge2$ and the
other is positive, the same full positive plane of joining gains and the
same freedom in the other directions hold with **four independent row
scales**. All sixteen passive receipts and all signed own levels remain
free. A volunteer with a nonnegative singleton receipt for one outsider
can be blocked by only the other outsider. If that solo fails, the
resulting bounds on the two quit odds pay every incentive comparison
for a pair followed by up to two solo dates.

All four scales also vary freely on a strict W9 family: both designated
losses may be $1.21$ and their complementary losses $0.79$. This
singleton matrix passes the exact hard-magnitude tests. The same odds
argument covers every pair of designated losses at least $1.21$ in
the stated split family. Thus the equal-gain condition at the original
symmetric singleton matrix can be removed on an explicit region inside
the same W class.

The splits $(21/10,1)$ and $(21/10,21/10)$ give hard numerical matrices in
printed W10 and W20, respectively. The joining words are `418323` and
`1639724`. Both miss the four whole-word baseline tests. At each of the
three displayed W9, W10 and W20 examples, all twelve foreign singleton
entries can vary independently in an open neighborhood. Choose this
neighborhood together with the one for normalized joining directions
**before** selecting either positive gain, the four row scales or the
sixteen passive receipts. This result
covers regions inside the words, including unbounded independent
parameters. The proof on this side of the singleton boundary uses
analytic inequalities throughout.
[Crossed-singleton theorem, raw matrices and player labels](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#crossing-either-singleton-wall-removes-the-equality-of-volunteer-scales) ·
[Independent incentive and census check](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md) ·
[Independent degree and word check](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md)

**W2, W4 and W7 on the asymmetric joining directions.** A single
ordering of the volunteer pair and the two outsider solo dates covers
open neighborhoods of the three printed hard singleton matrices in
these columns. The joining words are `6424101` in W2 and W7, and
`1639724` in W4. Choose the singleton and joining-direction
neighborhoods before both positive outsider gains, all four independent
row scales and the sixteen independent passive receipts. In W2 both
outsiders dislike their mate. The loss from joining the pair pays the
negative continuation on the second solo owner's row. The bound uses
only ratios within a single volunteer's row and holds at every positive
scale. All signed own levels are free.
[Actual matrices, three-date construction and endpoint inequalities](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#ordering-the-two-solo-outsiders-at-printed-w2-w4-and-w7) ·
[Independent check including omitted solo dates](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md)

For **W4 and W7** one neighborhood of the asymmetric joining directions
works for the entire strict singleton column, including arbitrary
magnitudes of the twelve singleton comparisons consistent with that
column. Choose the direction neighborhood first, then the singleton
matrix, the two positive gains, four independent row factors and
all sixteen higher passive receipts. The two solo blocks can be divided
finely enough for each given table because each volunteer begins them
with positive continuation and dislikes both solo quitters. In W2 the
second solo owner's continuation can become negative under subdivision,
so this argument there still needs a magnitude bound.
[Proof and order of the choices](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#the-asymmetric-two-gain-plane-at-every-hard-w4-and-w7-singleton-magnitude) ·
[Independent check](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md)

In **W3, W8 and W16**, use printed word `1639724` and the exact
asymmetric $4{:}20$ directions. Fix any singleton matrix in the strict
class. Volunteer $A$ dislikes its mate ($p_A<0$) and likes either
outsider ($G_{A2},G_{A3}>0$ in the physical role labels).
Only the following interval in its actual gain $D_A$ from joining its
mate can remain:

$$
|p_A|/1.78 < D_A \le \max\{|p_A|,100G_{A2},100G_{A3}\}.
$$

Outside the benchmark polygon the earlier construction already applies.
Inside it, below or at the lower cutoff this volunteer can quit for sure.
Above the upper cutoff the ordered outsider trials give the required
strategy, including the solo boundary case. The other three row factors, both
positive pair gains, all sixteen passive receipts and all signed own
levels are arbitrary. The cutoffs may depend on the singleton matrix.
[Proof for opposite volunteer signs](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#opposite-volunteer-singleton-signs-at-every-hard-w3-w8-and-w16-matrix) ·
[Independent check](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#hard-w3-w8-and-w16-with-one-bounded-gain-interval-left)

A stationary three-player construction covers part of this middle interval
in all three columns at every singleton magnitude, both positive pair gains
and all four positive row scales. In the sixteen higher passive receipts,
two volunteer receipts must exceed cutoffs fixed by those data. Thirteen
others are free, including the active outsider's receipt when the two
volunteers quit. One remaining receipt to the waiting outsider has a lower
bound depending on the selected contact and the other quiet receipts.
At the exact positive-own W3 example, three is the minimum stationary
support size. Its passive prices and hazards are given explicitly.
[Three-player contacts and the W3 benchmark](CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md#a-three-proper-branch-sweeping-the-active-observers-entire-pair-price-axis) ·
[Independent check](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md#three-proper-owners-and-an-unrestricted-active-observer-pair-price)

At the published base values of the other joining gains, independent
volunteer scales and all prices are also covered when
$\min h_j\ge134$ and $\max h_j\ge800/3$. In the mixed region
$40<\min h_j<200<\max h_j\le800/3$, an outsider scale of at least
$3$ suffices. Both results use the volunteer pair followed by two solo
dates, after disposing of games with a sure opening.
[Unequal-scale bounds](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_GLOBAL_INDEPENDENT.md) ·
[Independent check against the equilibrium construction](../feedback/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE__BY_FIN4_GLOBAL_MIDDLE.md)

At the original mate-$3$, crossed-$-1$ matrix, the volunteers can
have unequal mate gains on the **whole positive plane** $h_2,h_3>0$.
One constant $\eta>0$ and one neighborhood of the other normalized
joining directions suffice whenever $|A_0-A_1|<\eta(A_0+A_1)/2$.
Choose both before the gains, the outsider scales, all sixteen passive
receipts and the signed own levels. The width is existential. The
additional limit check accepted 454,532 closed dyadic boxes to depth 26.
[Uniform relative width on the whole plane](GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL.md#one-relative-volunteer-width-on-the-entire-pair-gain-plane) ·
[Independent review](../feedback/GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL__BY_CONSTRUCTIVE_FIN4.md) ·
[Exact checker, with `--unequal-plane-limit`](../experiments/CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP.py)

Another family inside the strict ratio interval leaves both volunteers'
losses from joining the other three players independently unbounded.
Its open conditions on the other 26 magnitudes precede the singleton
matrix, row factors and passive receipts. The construction compares the
two volunteers' gains when both quit. When one would gain by waiting,
the comparison selects a single sure quitter with three mixing rivals.
[Sure openings for two independent grand-coalition losses](GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL.md#all-two-volunteer-grand-losses-across-an-open-set-of-the-remaining-joins) ·
[Independent review](../feedback/GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL__BY_CONSTRUCTIVE_FIN4.md)

One small row suffices even if all other row scales and passive
receipts can be arbitrarily large. This applies to word 197577 at
**every hard singleton matrix in all 21 columns**. Fix the ratios
within rows 1, 2 and 3. A comparison of two ratios selects player
2 or 3. An explicit upper bound on that player's row factor gives UE
for all positive scales of the other two rows, every choice of the
seven joining magnitudes in row 0 consistent with the word, and all
16 higher passive rewards. Two different sure openings cover the
possible magnitudes in row 0. [Row-selection rule, bound and proof](HEXAGON_INDEPENDENT__ONE_SMALL_OUTSIDER_ROW_IN_WORD_197577.md) ·
[Independent review](../feedback/HEXAGON_INDEPENDENT__ONE_SMALL_OUTSIDER_ROW_IN_WORD_197577__BY_FIN4_POSITIVE_SWITCH.md)

Even inside the strict interval, for any fixed W9 singleton matrix and
any fixed ratios within each player's row there is an explicit choice
of relative scale between players that gives UE at **every** common
scale. The relative factors are chosen before any of the 16 higher
passive rewards. Those rewards can subsequently be set arbitrarily,
at each scale. The construction uses either a sure opening or repeated
mixing by players 2 and 3, depending on how much players 0 and 1
receive when 2 and 3 quit together. Arbitrary *prescribed* relative
factors in the strict interval remain open in the bounded box.
[All-scale construction and factor inequalities](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md#explicit-row-gauges-giving-equilibrium-at-every-finite-scale-and-every-passive-table) ·
[Independent audit](../feedback/FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577__BY_GENERAL_RETURN.md)

**A repeating pair strategy in W9 that leaves every grand joining gain
free.** At each hard W9 singleton magnitude, alternate two disjoint
pairs whose members see each other's singleton exit negatively. Fix their
positive centered pair participation receipts and any finite ceiling on
the four designated passive pair receipts. If the twelve off-date gains
are sufficiently small from above, all four players mix on their assigned
dates. Twelve other higher passive receipts and twelve joining increments
are entirely free, including all four grand gains. At the printed labels,
7,713,519 distinct residual words admit payoff regions of this kind for
one or both pairings. The union includes the twelve volunteer words.
[Original payoff inequalities and signed equilibrium](FIN4_GLOBAL_MIDDLE__TWO_CROSSED_PAIRS_AT_BOUNDED_AND_DIVERGING_PASSIVE_PRICES.md) ·
[Matching census](../experiments/FIN4_W9_CROSSED_PAIR_JOINING_REGIONS.py) ·
[Independent proof audit](../feedback/FIN4_GLOBAL_MIDDLE__TWO_CROSSED_PAIRS_AT_BOUNDED_AND_DIVERGING_PASSIVE_PRICES__BY_FIN4_POSITIVE_SWITCH.md)

In 127,503 W9 residual words all eight joining gains against hostile
singletons are positive. Every nonzero stationary solution with
sufficiently small quitting odds then has all four players active.
In 116,510 of these words an additional positive gain against a favorite
singleton gives a fully mixed stationary equilibrium once two indicated
row scales are independently large, at fixed transverse data. In the
volunteer word `100400127` this supplies an equilibrium on a sector where
every sure opening and all three fixed disjoint-pair schedules fail.
[Full-support criterion and joint obstruction](FIN4_GLOBAL_MIDDLE__TWO_CROSSED_PAIRS_AT_BOUNDED_AND_DIVERGING_PASSIVE_PRICES.md#a-small-stationary-root-uses-all-four-owners)

At each hard W9 singleton matrix the volunteer pattern also admits a
region where **all four players mix on both dates**. Two passive pair
prices in the observer row can diverge at comparable speeds with opposite
signs. A test on the original singleton joining gains and price slopes
gives the alternating profile, with every higher joining gain fixed.
For the specified slopes and bounds, every nonblank stationary equilibrium
stays away from zero quitting odds along the same sequence of games,
while the two-date profiles approach zero. This construction covers part
of the finite interval between the sure-opening cutoffs.
[Two-date equations, price bounds and stationary exclusion](FIN4_GLOBAL_MIDDLE__TWO_CROSSED_PAIRS_AT_BOUNDED_AND_DIVERGING_PASSIVE_PRICES.md#a-positive-noncore-observer-price-and-an-alternating-fully-proper-equilibrium) ·
[Independent check of the exact Bellman equations and original payoffs](../feedback/FIN4_GLOBAL_MIDDLE__AN_ALTERNATING_FULLY_PROPER_EQUILIBRIUM_AT_A_POSITIVE_NONCORE_PRICE__BY_FIN4_WHOLE_WORD.md)

**A whole payoff row at every scale of the integer example.**
Give players 1, 2 and 3 their three printed singleton rows, their
specified joining gains times any common $K>0$, and zero centered
higher passive rewards. All eleven higher rewards of player 0 can be
chosen independently after $K$, with arbitrary signs and magnitudes.
The proof also allows any singleton row of player 0 with $G_{02}<0$
and $G_{01}+G_{02}+G_{03}>0$. In particular all hard W9 rows compatible
with the other three printed rows satisfy these conditions. All four
own singleton levels are arbitrary. At $K\ge1/40$ a stationary
equilibrium suffices. The proof for intermediate scales passes through
a stage where player 3 quits for sure and verifies that the waiting
player's incentive holds on the connecting branch. Extending this
conclusion to arbitrary rewards in the other three rows remains open.
[Small-scale proof](HEXAGON_INDEPENDENT__ONE_SMALL_OUTSIDER_ROW_IN_WORD_197577.md#all-eleven-row-0-entries-with-either-sign-at-the-printed-small-scale) ·
[Exact domain and interval proofs](FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY.md) ·
[Rational replay](../experiments/FIN4_UNGAUGED_197577_CONTINUATION.py) ·
[Independent support-switch review](../feedback/FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY__BY_HEXAGON_INDEPENDENT.md) ·
[Sure-3 proof review and scope of the interval checks](../feedback/FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY__BY_FIN4_ORIGINAL_SOURCE.md)

**Two unrestricted higher-payoff rows in six singleton columns.** The
eligible pairs, in printed player labels, are 13 in W2 and W7, 03 in
W4 and W20, 12 in W10, and either 03 or 12 in W9. At any hard singleton
matrix in these columns, choose a pair and order its members. The first
must gain from joining each singleton rival and the second must lose
from each. Fix both players' seven joining directions and their higher
passive receipts. Once the first player's scale is sufficiently large,
the second player's scale can be any positive number. All 22 higher
rewards of the other two players can be chosen independently *after*
the threshold, with arbitrary signs and magnitudes. The proof uses a
continuous family of best responses for the designated pair to obtain
a physical equilibrium or a solo clock with a hostile continuation.
There is also an all-scale case with one adverse pair comparison, an
explicit magnitude inequality and eight one-sided passive conditions.
The large-scale case reaches parts of 2,294,480 residual words in each
of W2, W4, W7, W10 and W20, and 4,486,588 in W9. These counts measure
nonempty certified regions, with overlaps between eligible pairs
removed within each column.
[Hypotheses, passive windows and all-scale case](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md) ·
[Independent mathematical review](../feedback/FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE__BY_FIN4_ORIGINAL_SOURCE.md) ·
[Exact word census](../experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py)

**All joining magnitudes and 15 of the 16 higher passive receipts.**
In the same six columns label the chosen pair 1 and 2 and the other
players 0 and 3. Player 2 loses from joining any nonempty rival
coalition. Player 1 gains from joining either leaf alone or any
coalition containing player 2. Its gain from joining 03 can have
either sign. The two leaves have arbitrary joining gains. The remaining
test bounds just one receipt from above, the amount player 1 gets
when 0 and 3 quit together, centered at its own singleton payoff.
Its threshold depends only on the singleton matrix, player 2's row
and player 1's gain from joining 03. Every other higher passive
receipt can take any real value. This proves original signed UE at
every scale under that price bound. For the adverse 03 comparison it
reaches parts of 8,192 residual words in W9 and 4,096 in each of the
other five columns. With the other independent coordinates held fixed,
both tails of the same price are covered in all 8,192 W9 words and in
2,048 W4 words with player 0 as volunteer. A three-player stationary
profile in which each player mixes also covers the high-price tail in
96 W7 and 192 W10 words. The threshold for the high-price tail can
depend on entries that were free after the low-price threshold was chosen.
For one ordered core, the 2,048 residual words
reduce to eight patterns when player 2 waits. Each admits all 256
choices of the two leaves' joining signs on coalitions containing player
2. This gives a finite list for checking whether a three-player solution
also protects the fourth player's incentives.
[One-price theorem and W9 exterior](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md) ·
[Independent proof review](../feedback/FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE__BY_FIN4_ORIGINAL_SOURCE.md)

**A bounded region in four passive rewards together.** Fix the singleton
matrix, the 28 joining gains, signed own levels and the other three
players' passive receipts. In 48 residual words each in W4 and W7,
384 in W9 and 96 in W10, the four passive receipts of the volunteer
can vary simultaneously. A sure opening covers each lower face and a
stationary profile with the volunteer waiting covers a positive
weighted-sum upper face. Every possible failure satisfies all five
strict inequalities. They describe a bounded open simplex, which may
be empty. The proof gives a test for emptiness and shows why the signs
alone need not force it. [Payoff coordinates, inequalities and examples](FIN4_WHOLE_WORD__FOUR_PASSIVE_PRICES_OF_A_VOLUNTEER_IN_A_BOUNDED_BOX.md) ·
[Exact word counts](../experiments/FIN4_FOUR_VOLUNTEER_PRICES.py) ·
[Independent review](../feedback/FIN4_WHOLE_WORD__FOUR_PASSIVE_PRICES_OF_A_VOLUNTEER_IN_A_BOUNDED_BOX__BY_FIN4_ORIGINAL_SOURCE.md)

### Cross-class two-date equilibria with no sure opening

Word `20901227` contains an open family at every fixed singleton
matrix, including all hard magnitudes in all 21 columns. At sufficiently
large joining scales, the repeat of pairs $01,23$ absorbs and gives a
uniform payoff. Every sure opening fails even with arbitrary refusal
play. Own levels are free, and the twelve higher passive prices unused
in the calendar may vary above the stated rowwise floors. A smaller
open family also has a fully mixed stationary equilibrium with a
distinct payoff. For coexistence the twelve prices must enter the
normalized stationary neighborhood, which can also be arranged by
fixing them first and taking the four row scales independently large.
These are mathematical results with exact checks on the benchmark.
[Raw conditions and two distinct payoffs](GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#the-same-no-sure-word-at-every-singleton-matrix) ·
[Exact checker](../experiments/GLOBAL_INDEPENDENT__CROSSED_PAIR_NO_SURE_OPENING.py) ·
[Independent sure-face audit](../feedback/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS__BY_FIN4_GLOBAL_MIDDLE.md#exact-exclusion-of-every-sure-opening-at-20901227)

### Selected strategy routes in residual words

- **Word `21954833`.** At every singleton matrix in W1 through W8,
  use the literal player order $(A,B,C,o)=(0,1,2,3)$. Prescribe
  26 joining magnitudes in this strict word. If the gain to $C$ from
  joining $B$ alone is positive and sufficiently small, the loss to
  $A$ from joining $B$ alone and **all sixteen higher passive receipts**
  may vary independently after that cutoff. All signed own levels
  are allowed. The proof covers the full line of $A$'s receipt from
  the pair $BC$ by overlapping the ranges of a three-player equilibrium
  and a stationary pair. It also handles a sole active $B$.
  The same argument permits reversing the directed cycle among the
  core players on the layer where the observer quits.
  [Payoff theorem and quantitative overlap](GLOBAL_INDEPENDENT__A_BOUNDARY_PAIR_CLOSES_THE_LAST_PRICE_ON_THE_DOUBLED_HEXAGON.md) ·
  [Independent proof and word check](../feedback/GLOBAL_INDEPENDENT__A_BOUNDARY_PAIR_CLOSES_THE_LAST_PRICE_ON_THE_DOUBLED_HEXAGON__BY_CONSTRUCTIVE_FIN4.md).

- **Word `971028`.** At every hard W14 singleton matrix one can place
  two mutually hostile players so that both remaining players favor
  both of them. Fix the other 24 joining coefficients. Once the two
  specified losses for joining the pair are large enough, the negative
  gains of the two players from joining each other's singleton may
  take *any* strict magnitudes. All sixteen higher passive receipts
  are free. A solo opening, the stationary pair, or a paid sure
  opening covers the three regions. [Hypotheses and proof](GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028.md) ·
  [Independent review](../feedback/GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028__BY_CONSTRUCTIVE_FIN4.md).

  At every fixed strict W14 singleton matrix, prescribe 22 other
  joining magnitudes arbitrarily. An open choice of the remaining two
  then allows **all four** marked negative joins to range over their
  entire half-lines. All sixteen higher passive receipts are
  independently free afterward. At one table in this family the
  four sure-opening thresholds are $-60000,-109,-10,-10$, while
  refusal guarantees at least $-3$. The stationary pair therefore
  covers a table where every sure opening fails.
  [W14 proof and signed witness](GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028.md#the-four-unrestricted-joins-at-every-strict-w14-singleton-magnitude) ·
  [Independent audit](../feedback/GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028__BY_CONSTRUCTIVE_FIN4.md).

  Every strict singleton class admits a placement of this word with
  the following guarantee. Prescribe thirteen joining magnitudes and
  take two reciprocal joining magnitudes sufficiently large in a
  specified open range of ratios. The other thirteen joins, all sixteen
  higher passive receipts and signed own levels may then vary freely
  within the word. In sixteen classes eleven prescribed joins suffice,
  leaving fifteen free. The active pair and the placement may depend
  on the singleton class. A compact subinterval of the allowed ratios
  has a common scale cutoff.
  [Construction and exact coordinate lists](GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028.md#thirteen-or-fifteen-transverse-joining-magnitudes-can-follow-the-cutoff) ·
  [Independent review](../feedback/GLOBAL_INDEPENDENT__TWO_UNRESTRICTED_RECIPROCAL_JOINS_AND_SIXTEEN_FREE_PRICES_IN_WORD_971028__BY_UNRESTRICTED_ENDGAME.md).

- **Word `37203044`.** Choose three core players and an observer. Write
  $P_i$ for what core player $i$ receives above its own singleton payoff
  when the other two cores quit, and $K_i$ for the multiplier of its
  seven joining gains. At **every hard singleton matrix**, place this
  word using a triple with a hostile singleton donor for each core.
  Prescribe four finite upper bounds on the observer's higher passive
  receipts. One joining direction can now be fixed **before any of
  the sixteen actual higher receipts**. All twelve higher receipts of
  the core players can be arbitrary, the observer's four can range independently below
  their bounds, and every vector of four positive row factors yields
  a uniform-equilibrium payoff in the original signed game. For each
  fixed choice of receipts, all sufficiently high individual factors
  also exclude even approximately sure openings. Those thresholds may
  depend on the realized receipts. The direction depends on the matrix
  and the four bounds. [Four-bound theorem](UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR.md#removing-the-three-core-ceilings) ·
  [Independent review](../feedback/UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR__BY_CONSTRUCTIVE_FIN4.md).

  Even **without preassigned observer bounds**, the same construction
  restricts a possible counterexample. Let $\ell$ be the positive
  observer grand joining coefficient in the normalized direction, and
  $\lambda_i=P_i/K_i$. Each $\lambda_i$ must exceed $.06/\ell^2$.
  For every core $i$ and the other two cores $j,k$, the ratio
  $\lambda_j\lambda_k/\lambda_i$ must exceed $.05/\ell^2$.
  Once these three prices and the scales are fixed, each of the four
  observer prices must lie between finite lower and upper bounds
  uniform over the nine remaining core prices. [Explicit price bounds](UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR.md#unrestricted-observer-prices-on-unbounded-sectors-of-the-three-core-prices) ·
  [Review of the simultaneous inequalities](../feedback/UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR__BY_CONSTRUCTIVE_FIN4.md#reciprocal-sectors-and-the-four-price-box).

  Other orders of choosing the direction and the payoff data give the
  following guarantees.

  | Inputs fixed first | Remaining choices and coverage |
  | --- | --- |
  | Any hard singleton matrix, all sixteen higher passive receipts and signed own levels | Place the word on a triple where each core has a hostile singleton donor. Of the 28 joining coefficients, 25 can be prescribed in an open set before the monetary data. The other three can be chosen using just six core singleton comparisons and the three $P_i$. All four factors are then independently free. On every such fixed table, even approximately sure openings fail once every factor exceeds a finite threshold. [Construction](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md) · [Review](../feedback/UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES__BY_CONSTRUCTIVE_FIN4.md) |
  | The displayed direction at a hard singleton matrix, with its three slacks fixed before passive prices | With observer grand join $1/100$, existence follows at every scale vector where **any one** $P_i/K_i\le1350$, whatever the other fifteen higher receipts. Alternatively, fix 27 joining coefficients and one arbitrary $P_i$. A sufficiently small positive observer grand join then allows the other fifteen receipts and all four factors to be chosen independently. [Raw inequality and one-coefficient choice](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md#one-final-join-after-only-one-passive-price) · [Review](../feedback/UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES__BY_CONSTRUCTIVE_FIN4.md) |
  | All 28 coefficients in an open set before any singleton or higher receipt | Allow arbitrary singleton signs. In each core row bound the six other centered passive receipts in absolute value by $K_i/5$, and in the observer row bound all seven by $K_o/25$. The three $P_i$ then range independently over **all real values**, even after the four multipliers are fixed. A sure opening or three-player stationary solution covers $\min_i P_i/K_i\le640$. A four-player stationary solution with strictly interior probabilities covers its complement. [Explicit overlap](CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH.md#one-fixed-open-set-of-full-directions-before-all-three-unrestricted-prices) · [Review](../feedback/CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH__BY_UNRESTRICTED_ENDGAME.md) |

  A second construction allows the three $P_i$ to be assigned last
  **without any scale floors**. At every hard singleton matrix, place
  the word as above and fix the thirteen other higher receipts
  arbitrarily. Choose the full joining direction from these data.
  All three $P_i$ and all four positive scales may now be chosen
  independently, in either order. The direction can depend on those
  thirteen receipts. [All-scale construction on the three-price family](CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH.md#four-independent-scales-after-calibrating-before-the-entire-three-price-vector) ·
  [Independent verification](../feedback/CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH__BY_UNRESTRICTED_ENDGAME.md).

  There is also a fixed W12 matrix and fixed direction at which **nine**
  higher receipts range over all reals, the other seven have only
  individual upper bounds, and all four positive factors are arbitrary.
  The general sufficient inequalities bound three core receipts above
  and compare the observer's largest positive and most negative passive
  receipts. [Conditions and W12 witness](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md#a-fixed-direction-criterion-with-all-three-internal-prices-and-all-four-scales-free) ·
  [Independent review](../feedback/UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES__BY_CONSTRUCTIVE_FIN4.md).

  For unrestricted values of the thirteen other higher receipts, the
  four-player construction still works with any prescribed positive
  floor on core factors when the three ratios and the observer factor
  are sufficiently high for those data. There are no upper or ratio
  bounds on the three prices. The earlier degree test already gave
  existence along every direction at large *common* scales in this
  word. Arbitrary within-row directions at finite scales remain open.
  [Four-player high-price proof](CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH.md).

- **Word `117244961`.** A W12 table has a proved interval of
  intermediate common joining scales with a uniform-equilibrium
  payoff. Keep its singleton and passive receipts fixed and take
  $0.9999\le K\le1.0001$. Every sure opening fails throughout the
  interval. The two degree calculations both give one, and the
  individual best-response bounds for the two active players permit
  their required continuation values. Those values are incompatible
  on the same continuation. Their incompatibility gives existence.
  The degree equality holds for all $K>0$ on this direction; the
  payoff and sure-opening conclusions here use the displayed interval.
  [Table and interval proof](UNRESTRICTED_ENDGAME__TWO_OPPOSITE_REFUSALS_ON_ONE_PHYSICAL_CHILD.md#equal-joining-degree-and-an-interval-with-no-sure-opening) · [Independent degree and interval check](../feedback/UNRESTRICTED_ENDGAME__TWO_OPPOSITE_REFUSALS_ON_ONE_PHYSICAL_CHILD__BY_GLOBAL_INDEPENDENT.md#common-multiplier-interval-at-joining-degree-one).
  The all-scale constructions for this word have different orders of
  choices. Here a row multiplier scales the seven joining gains of a
  single player together.

  | Inputs that may be prescribed | What the construction chooses | Scale range |
  | --- | --- | --- |
  | Any hard singleton matrix, signed own levels and thirteen higher passive receipts | Place the word at a row with two oppositely signed singleton comparisons. Choose a direction from the singleton data and three remaining passive receipts in specified open ranges. | All four row multipliers independently range over the positive reals. [Construction](UNRESTRICTED_ENDGAME__EVERY_COMMON_JOINING_SCALE_IN_A_DEGREE_ONE_W12_FAMILY.md#independent-row-scales-at-every-hard-singleton-matrix-after-placing-the-word) · [Review](../feedback/UNRESTRICTED_ENDGAME__EVERY_COMMON_JOINING_SCALE_IN_A_DEGREE_ONE_W12_FAMILY__BY_GLOBAL_INDEPENDENT.md) |
  | A direction in a fixed open set, any singleton matrix, signed own levels and fifteen higher passive receipts | Choose the one remaining passive receipt, $Z_2(013)$, below a finite cutoff. | Every common scale. More generally, the scales of 0 and 3 may exceed any prescribed positive multiples of the scale of 2, with 1's scale arbitrary. [Proof](CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md#one-passive-price-funds-every-common-scale-at-every-singleton-matrix) · [Review](../feedback/CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md#one-reserve-and-fifteen-arbitrary-prices-at-every-singleton-matrix) |
  | All signed monetary inputs, including **all sixteen** higher passive receipts, with a hostile singleton donor in the specified role; 27 joining coefficients in a fixed open set | Tune the last joining coefficient after seeing the inputs. | Every common scale, and the same lower-ratio extension. [One-coefficient construction](CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md#all-monetary-data-and-just-one-tunable-joining-coefficient) · [Independent audit](../feedback/CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md) |

  The calibrated W12 example also separates the solution from a sure
  opening. On its specified open neighborhood, every sure opening
  fails whenever the multipliers for 1 and 2 are at least one,
  independently of the positive multipliers for 0 and 3.
  [Four-scale payoff and support conditions](UNRESTRICTED_ENDGAME__EVERY_COMMON_JOINING_SCALE_IN_A_DEGREE_ONE_W12_FAMILY.md#every-independent-positive-row-multiplier) · [Independent verification](../feedback/UNRESTRICTED_ENDGAME__EVERY_COMMON_JOINING_SCALE_IN_A_DEGREE_ONE_W12_FAMILY__BY_GLOBAL_INDEPENDENT.md#four-independent-positive-recipient-row-scales).

- **Word `21615284`.** At every fixed hard W9 singleton matrix the
  positive construction uses a stationary triple 013 in printed labels.
  It raises the silent player's payoff on 013 and sets three passive
  pair prices by the proper players' indifference equations. The same
  open family excludes all sure openings and stationary play with one
  or two active players. It also excludes all-Never whenever some own
  singleton level is positive. The construction is ordinary mathematics.
  [Triple, prices and support analysis](GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#a-three-owner-stationary-equilibrium-after-excluding-every-sure-opening-and-every-smaller-stationary-support) · [Independent price and support check](../feedback/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS__BY_FIN4_GLOBAL_MIDDLE.md#three-proper-stationary-owners-on-21615284-at-every-hard-w9-magnitude).
  A separate result allows every joining magnitude at a fixed hard W9
  matrix. Choose the three passive receipts that players 0, 1 and 2
  receive at the exit of the complementary pair inside 012. When the
  last two receipts are independently large and positive, there is a
  proved interval for the first with width proportional to their sum.
  All thirteen other passive receipts can then be set arbitrarily.
  The construction gives either a sure opening by 3 or a stationary
  equilibrium with 0, 1 and 2 mixing. A second range allows the first
  two prices to have opposite signs.
  [Price regions](GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#a-sure-or-three-owner-stationary-equilibrium-with-thirteen-unrestricted-higher-prices) · [Review](../feedback/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS__BY_FIN4_GLOBAL_MIDDLE.md#thirteen-unrestricted-receipts-on-the-012-branch).
  There is also a concrete condition under which just **two** receipts
  need to be high. If
  $G_{32}/d_3(2)<G_{12}/d_1(2)<G_{02}/d_0(2)$, the passive receipts
  of 0 on 12 and of 1 on 02 may each exceed a single threshold chosen
  from the singleton and joining data. The other fourteen receipts are
  arbitrary, including the receipt of 2 on 01. Along the stationary
  branch, that last receipt runs from negative infinity to positive
  infinity. This ordering can occur at every hard W9 singleton matrix.
  [Two-price proof](GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#two-independently-high-positive-prices-with-all-fourteen-others-arbitrary) · [Independent endpoint and support review](../feedback/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS__BY_UNRESTRICTED_ENDGAME.md).
  Another construction permits the **same two prices to be any real
  numbers**. For a calibrated direction at every hard W9 matrix,
  first fix the specified stationary-triple prices and raise
  $Z_1(023)$ past its cutoff. The resulting theorem leaves seven
  prices wholly free. These are row 0 on 12, 13 and 123, row 2 on
  01, 13 and 013, and row 1 on 02. A subfamily excludes every sure
  opening and every nonblank stationary profile with at most two
  active players across all seven coordinates. When the auxiliary
  price is fixed in advance below its cutoff, the theorem only bounds
  the remaining two-price rectangle.
  [Seven-price construction](GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#a-bounded-two-price-remainder-and-a-transverse-price-that-removes-it) · [Independent review of the two-price plane](../feedback/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS__BY_UNRESTRICTED_ENDGAME.md).
- **Word `1995675`.** Nested mate-response regions give a sure-opening
  payoff for arbitrary hard singleton magnitudes and passive prices.
  Without a sure opening, the two joining curves must meet at positive
  finite odds and the two opposite signs must be realized on actual
  sure-face rival products. A separate proof covers a range of three
  passive pair receipts with signs $+,-,-$ in the order 0, 1, 2.
  It allows every singleton matrix, every joining magnitude in the word
  and all thirteen remaining passive receipts. The source gives the
  three product inequalities on the price ratios. A periodic
  construction on W9 also covers an upper ray of player 3's receipt
  on 12 before choosing any of the other fifteen receipts, under
  additional inequalities on the joins. Coverage of the whole crossing
  region remains open. [Curve test, roles and price ranges](FIN4_GLOBAL_MIDDLE__TWO_JOINING_CURVES_IN_WORD_1995675.md) · [Independent endpoint and calendar check](../feedback/FIN4_GLOBAL_MIDDLE__TWO_JOINING_CURVES_IN_WORD_1995675__BY_CONSTRUCTIVE_FIN4.md) · [Three-price proof review](../feedback/FIN4_GLOBAL_MIDDLE__TWO_JOINING_CURVES_IN_WORD_1995675__BY_GLOBAL_INDEPENDENT.md).

### Calibrated W7 tables and four-price families

Use role order $(B,A,D,C)$, with printed players $(0,1,3,2)$. The four
volunteer prices are $A$'s centered passive receipts on $BC,BD,CD,BCD$.
In the price families the corresponding joining increments can be held
fixed as these prices vary.

| Table or family | Strategy and scope | Evidence |
| --- | --- | --- |
| One-price example, word `262021905` in printed labels and `253992481` in role order | At $Z_A(BC)=165$ and own levels one, all stationary profiles have a positive regret floor. Sure $A$, two mixing rivals and a hostile continuation give UE. | [Table, strategy and replay](FIN4_POSITIVE_SWITCH__A_STATIONARY_GAP_INSIDE_THE_W7_PASSIVE_SLICE.md) · [Review](../feedback/FIN4_POSITIVE_SWITCH__A_STATIONARY_GAP_INSIDE_THE_W7_PASSIVE_SLICE__BY_FIN4_ORIGINAL_SOURCE.md) |
| Interior benchmark, word `241050385` printed and `237198881` in role order | With own levels one, both stationary approximations and all sure openings fail, even with arbitrary continuations after a blank. Repeating $AD,BD$ with $C$ quiet solves the same table and allows 27 unused higher receipts and signed own levels. The exclusions are about the calibrated witnesses. | [Exclusions and checker](FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md) · [Obstruction review](../feedback/FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_FIN4_POSITIVE_SWITCH.md) · [Two-date proof and replay](FIN4_POSITIVE_SWITCH__A_TWO_DATE_EQUILIBRIUM_INSIDE_THE_W7_FOUR_PRICE_BOX.md) · [Cycle review](../feedback/FIN4_POSITIVE_SWITCH__A_TWO_DATE_EQUILIBRIUM_INSIDE_THE_W7_FOUR_PRICE_BOX__BY_FIN4_ORIGINAL_SOURCE.md) |
| Entire four-price family at the native observer receipt $Z_C(AD)=-35$ | Repeat $AD,AD,B$ after three blanks, with $C$ quiet. The cycle frees 31 raw higher receipts at the stated calibration and arbitrary signed own levels. At fixed joining gains, only the higher passive receipts to $B,C$ at $AD$ are used, so the other 14 are free, including all four $A$ prices. The one-sided quiet guards and word intersections have wider scope than the fixed-receipt theorem. | [Three-date proof and free coordinates](FIN4_WHOLE_WORD__ONE_REPEATED_PAIR_AND_A_SOLO_AT_NATIVE_W7.md) · [Exact replay](../experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py) · [Independent review](../feedback/FIN4_WHOLE_WORD__ONE_REPEATED_PAIR_AND_A_SOLO_AT_NATIVE_W7__BY_FIN4_POSITIVE_SWITCH.md) |
| Entire four-price family at raised $Z_C(AD)\ge120$ | Sure lower tail, stationary middle and periodic upper tail, at the stated centered data or a common neighborhood in the other 51 centered coordinates. At $Z_C(AD)\ge965$ the middle can also be periodic. At 120 a witness still excludes every stationary approximation and sure opening. The switched proof at the native observer receipt covers the tails $Z_A(BD)\le-26958/1925$ or $Z_A(BD)\ge15$ with the other three prices free. | [Thresholds, switch and modified witness](FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH.md) · [Interval replay](../experiments/FIN4_W7_ALL_FOUR_VOLUNTEER_PRICES.py) · [Periodic review](../feedback/FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH__BY_FIN4_POSITIVE_SWITCH.md) · [Stationary and neighborhood review](../feedback/FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH__BY_FIN4_WHOLE_WORD.md) |

In the Lean `Experiments` library,
`GameTheory.NativeW7RepeatedPair.nashBellmanCycle_of_contact` verifies the
three-date cycle. `GameTheory.NativeW7RepeatedPair.exists_repeatedPairSolo_uniformPayoff`
chooses one cubic root before the free receipts and signed levels and gives
the first-phase value translated by those levels. The specialization
`GameTheory.NativeW7RepeatedPair.benchmark_has_uniformPayoff` covers the
displayed table. The one-sided extension, word intersections and exclusions
are in the ordinary proofs and exact `math/experiments` replays above.
The native fixed-receipt cycle intersects 50,768 residual words and its
one-sided extension intersects 5,774,280 at this singleton calibration.
The price families leave arbitrary completions of their joining words open.
[Exact Lean declarations](../../Experiments/Quitting/NativeW7RepeatedPair.lean).

In printed W7 word `37002425`, all 28 joining increments may be multiplied
by any common factor $K>0$. For the specified direction and three child
passive receipts $(6,0,0)$, all thirteen other higher passive receipts and
all signed own levels are arbitrary. The observer's joining increments
can take a further independent factor in $(0,6/5]$. The proof covers
small scales by a sure opening and the rest by a sure opening or a proper
three-player stationary equilibrium. The certificate covers the normalized
parameter by 1,070 closed intervals. The proof gives the joint neighborhood
in singleton entries, joining directions and child prices for the slightly
smaller observer-factor range $(0,7/6]$.
[Scale theorem and exact hypotheses](FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES.md#an-entire-positive-scale-axis-and-thirteen-independent-price-lines) ·
[Interval replay](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) ·
[Independent reconstruction and replay](../feedback/FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES__BY_FIN4_ORIGINAL_SOURCE.md)

**All sixteen higher passive receipts at a different direction in the same
printed W7 word.** Hold the singleton comparisons and the joining direction
fixed as specified in the proof. The joining increments of three rows may
take any common positive scale, and the fourth row may take any independent
positive scale. All sixteen passive receipts then range over the reals
simultaneously, with arbitrary signed own levels. A sure opening or a proper
three-player stationary equilibrium supplies the payoff. The directions of
the joining increments still vary across completions of the word.
[Sixteen-price proof and calibrated direction](FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES.md#all-sixteen-passive-prices-and-two-unbounded-joining-scales) ·
[Exact endpoint inequalities](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) ·
[Independent audit and open neighborhood at the printed singleton matrix](../feedback/FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES__BY_FIN4_ORIGINAL_SOURCE.md#all-sixteen-passive-receipts-and-two-independent-unbounded-scales)

At a further specified direction in `37002425`, **each of the four players
can have any prescribed positive row scale**, independently of the other
three. All sixteen higher passive receipts and all four signed own levels
remain arbitrary. At the printed center this fixes twelve singleton
comparisons and six joining-gain ratios per row. The proof also permits
open perturbations of those data before all four scale factors and the
passive receipts are chosen.
[Four independent scales and their exact domain](FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES.md#four-arbitrary-row-scales-and-all-sixteen-passive-receipts) ·
[Exact arithmetic checks](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) ·
[Independent reconstruction including perturbations](../feedback/FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES__BY_FIN4_ORIGINAL_SOURCE.md#four-independently-unbounded-positive-row-factors)

Changing only $Z$'s payoff when $X,Z$ quit together can make four
positive stationary quitting probabilities necessary in this same word.
Fix the printed singleton matrix, own levels one, all passive prices
zero and the factors $(128,128,16000,128)$ in printed player order.
At normalized $d_Z(X)=-5$ a stationary equilibrium with $Z$ quiet
exists. At $-1$ every sufficiently accurate stationary profile has all
four probabilities bounded away from zero. Both games have a fully
mixed stationary equilibrium and both exclude every sure opening.
[Paired tables and proof for approximate profiles](FIN4_ORIGINAL_SOURCE__ONE_JOINING_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS.md) ·
[Exact exclusions and positive roots](../experiments/FIN4_W7_SINGLE_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS.py) ·
[Independent review including the all-shrinking limit](../feedback/FIN4_ORIGINAL_SOURCE__ONE_JOINING_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS__BY_FIN4_POSITIVE_SWITCH.md)

For the family through these two games, the entire magnitude
$h=-d_Z(X)>0$ is covered, together with every common scale for $X,Y,H$
and every independent positive scale for $Z$. The sixteen passive receipts
here are zero or in a specified neighborhood of zero chosen before those
three parameters. Sure $H$, a stationary triple and a fully mixed product
cover the three regions used in the proof. The direct four-player branch
at the triple's indifference point can lead back into a region already
covered by the triple.
[Proof across the support change](FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES.md#an-entire-within-row-joining-magnitude-at-two-independently-prescribed-scales) ·
[Rational three-parameter certificate](../experiments/FIN4_W7_ONE_OBSERVER_DIRECTION.py) ·
[Independent review](../feedback/FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES__BY_FIN4_POSITIVE_SWITCH.md#every-observer-direction-and-two-independent-scales)

The same ratio $h$ has an exterior theorem with arbitrary data in more
coordinates. First prescribe all sixteen passive receipts and the three
other players' independent positive row scales at the stated directions.
There is then a threshold for $Z$'s scale above which **every** $h>0$
gives a uniform payoff. A fully mixed equilibrium for $h\le1.9$ and an
equilibrium with $Z$ quiet for $h\ge1.9$ meet at the same threshold.
[Uniformity in the within-row magnitude](FIN4_WHOLE_WORD__RECRUITING_AN_INVADER_BETWEEN_TWO_SURE_FACES.md#every-value-of-this-ratio-on-each-arbitrary-passive-fiber-at-large-observer-scale)

### Bounded grand joining gains

**A bounded grand joining gain in every singleton column.** Under
thirteen joining signs and three singleton signs, fix all data except
the magnitude of player $C$'s loss from joining when all three rivals
quit. At sufficiently small magnitudes two players quit for sure with
two proper mixers. At sufficiently large magnitudes the other three
players are active in a stationary equilibrium and $C$ waits. The small
cutoff uses only joining incentives. The large cutoff can depend on all
the fixed data. Each column admits an eligible role order at every hard
singleton magnitude. For each such order the two tails reach **22,696
residual words**. After removing overlap between orders, the number of
distinct words with at least one such coordinate ranges from 22,696
in W15–W19 and W21 to 136,592 in W9. It is 113,688 in W4 and 68,088
in W7. Different role orders can select different players' grand joining
gains. Only the interval between the cutoffs remains on each marked line.
[Signs, child equilibrium and both cutoffs](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md) ·
[Exact sign census](../experiments/FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND.py) ·
[Independent proof review](../feedback/FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT__BY_FIN4_WHOLE_WORD.md)

With one more positive joining sign, the two cutoffs can be chosen
**before all sixteen higher passive payoffs**, using only the other 27
joining gains. For large losses the volunteer chosen by a ratio test
quits for sure; a hostile player supplies the continuation after a
refusal. Each of the two possible volunteers needs a weakly hostile
donor, which every hard singleton matrix supplies. For small losses
both volunteers quit for sure. The twelve placements contribute 11,244
disjoint residual words each, hence **134,928 in every singleton column**
with these stronger cutoffs.
[Formulas and signed-payoff proof](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#a-bounded-grand-increment-before-every-higher-receipt) ·
[Exact census](../experiments/FIN4_VOLUNTEER_SURE_GRAND_INTERVAL.py) ·
[Independent review including the combined count](../feedback/FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER__BY_FIN4_POSITIVE_SWITCH.md)

The union of the thirteen- and fourteen-sign tests ranges from **146,380
to 226,544 distinct residual words per column**. It includes 203,640 in
W4, 169,284 in W7 and 226,544 in W9. Each word has at least one eligible
grand joining gain. The stronger, passive-independent cutoffs apply to
the common 134,928-word subset. The interval between the cutoffs still
requires its own equilibrium argument.

For a reciprocal-positive volunteer pair and a narrower set of joining
signs, the unresolved region can be bounded in **three coordinates at
once**. Under the stated ratio inequalities these are the grand loss,
one of the observer's two prices against a volunteer and player $B$,
and the price it receives when all three rivals quit. The child rows
determine which pair price is used. The box is chosen after fixing the
two other pair prices. On a hypothetical failure the price against $HA$
also has an independent upper bound. There are 60 compatible residual
words each in W2, W4, W7, W10 and W20, and 120 in W9.
[Two response components and the joint bounds](FIN4_WHOLE_WORD__A_BOUNDED_OBSERVER_BOX_FROM_TWO_CHILD_RESPONSE_COMPONENTS.md) ·
[Sign census](../experiments/FIN4_VOLUNTEER_SURE_GRAND_INTERVAL.py) ·
[Independent review of the boundary and the three-price box](../feedback/FIN4_WHOLE_WORD__A_BOUNDED_OBSERVER_BOX_FROM_TWO_CHILD_RESPONSE_COMPONENTS__BY_FIN4_POSITIVE_SWITCH.md)

The same inequalities bound all four observer passive prices and the
grand loss together if the two noncore pair prices have preassigned
upper bounds. At straddling child ratios there is also an explicit
overlap where one stationary profile works for **every** observer passive
price and every positive grand loss. This last branch requires a negative
observer gain against the indicated solo volunteer.
[Joint compactness and the exact overlap](FIN4_WHOLE_WORD__A_BOUNDED_OBSERVER_BOX_FROM_TWO_CHILD_RESPONSE_COMPONENTS.md#an-exact-child-price-test-when-the-ratios-straddle-the-threshold)

At the printed W9 calibration, a different argument covers **every value
of all fifteen terminal rewards of one player**. The three other rows
belong to a specified open neighborhood in scaled coordinates, uniform
for every common joining scale $K\ge1$. Two branches of their stationary
responses approach perpetual continuation. An exact boundary calculation
forces the branches to meet away from that limit. At the printed singleton
matrix the fourth player strictly prefers opposite actions near the two
ends, so some actual response makes that player indifferent. The singleton
reduction handles changes to the fourth player's singleton entries.
The family intersects 60 residual sign words, including printed word
`259457019`, where a particular completion rules out every sure opening
at large scale. Covering a whole word still requires arbitrary magnitudes
in the three specified rows.
[Scaled rows and connected-response proof](FIN4_WHOLE_WORD__TWO_BLANK_BRANCHES_MEET_ON_AN_ADVERSE_W9_DIRECTION.md) ·
[Exact boundary and sure-face checks](../experiments/FIN4_W9_CONNECTING_THE_TWO_BLANK_BRANCHES.py) ·
[Independent check of the full-row and uniform-scale conclusions](../feedback/FIN4_WHOLE_WORD__TWO_BLANK_BRANCHES_MEET_ON_AN_ADVERSE_W9_DIRECTION__BY_FIN4_POSITIVE_SWITCH.md)

Another calibration in the same orbit of sign words explains why the
three-row hypotheses matter. There the branch with player $B$ initially
waiting reaches a sure volunteer. It can return to observer odds
zero without meeting the fully mixed branch. For every choice of the three
specified observer prices, every stationary equilibrium would have to mix
all four players, every sure opening fails, and none of the three calendars
alternating fixed disjoint pairs works. A sufficiently negative observer
triple price does yield an actual fully mixed equilibrium after fixing the
two free pair prices. In the opposite direction, fix any lower bounds on
the three prices. If their maximum is sufficiently large, the infimum
of full terminal regret over stationary profiles is strictly positive
at each such table. The singleton matrix is $R_0$ and the own singletons
are positive, so the exact stationary exclusion suffices by
`exists_exactStationaryTerminalNash_of_stationaryApproximable_of_isR0`
(`UniformEquilibrium/Quitting/Stationary/ApproximabilityCompactification.lean`).
At the isolated table **all four observer passive receipts can be chosen
independently in the entire real line**, including every table in the
three-price stationary obstruction. Players $A,B,C$ mix on one date,
followed by a block of dates on which only $H$ can quit. Subdividing that
block preserves its overall survival probability and makes each individual
date's waiting condition hold. The number of dates can depend on the game.
The existence proof simultaneously allows eighteen unrestricted original
receipts that the schedule never uses, three freely chosen receipts for
joining $H$ alone, and a free receipt for $C$ at $AB$ with its matching
participant receipt adjusted to keep that joining gain fixed. Other
specified entries of the table still enter the proof. The stationary
exclusion uses the native data.
[All four observer prices and the exact schedule](FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE.md#every-observer-passive-price-on-the-same-isolated-table) ·
[Independent review of the degree, solo block and raw reward freedoms](../feedback/FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE__BY_FIN4_WHOLE_WORD.md#all-four-observer-prices-via-the-triple-and-a-subdivided-solo-block)

Around the two pair prices $(-7000,4000)$ there is also a period-two
equilibrium: $H,B,C$ mix on odd dates and $A,B,C$ on even dates.
All four terminal receipts containing both $H$ and $A$ may be varied
independently in each of the $B,C$ rows for this construction.
[Two alternating triples and the price rectangle](FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE.md) ·
[Exact six-equation check](../experiments/FIN4_W9_TWO_TRIPLES_ON_THE_ISOLATED_CHILD.py) ·
[Independent check of the eight free receipts and behavioral deviations](../feedback/FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE__BY_FIN4_WHOLE_WORD.md) ·
[Payoff table and excluded supports](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md#an-isolated-negative-response-curve-in-the-fourth-quadrant) ·
[Independent check of the component and the two-date limits](../feedback/FIN4_POSITIVE_SWITCH__FOURTH_QUADRANT_COMPONENT__BY_FIN4_GLOBAL_MIDDLE.md) ·
[Independent review of the positive-price exclusion](../feedback/FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT__BY_FIN4_WHOLE_WORD.md#the-simultaneous-positive-price-exclusion-on-the-fourth-quadrant-table)

For every assignment of those three prices, an exact behavioral terminal
Nash equilibrium on this table would give **each player positive quitting
probability on infinitely many dates** along the continuing history.
The proof compares stopping now with continuing at each reached date.
Late dates can have small reach, so this necessity alone leaves open
what profiles with vanishing regret can do.
[Four-player recurrence argument](FIN4_WHOLE_WORD__ALL_FOUR_PLAYERS_ACT_ON_EVERY_EXACT_TAIL_OF_THE_ISOLATED_W9_TABLE.md) ·
[Independent review of the stopping comparisons](../feedback/FIN4_WHOLE_WORD__ALL_FOUR_PLAYERS_ACT_ON_EVERY_EXACT_TAIL_OF_THE_ISOLATED_W9_TABLE__BY_FIN4_POSITIVE_SWITCH.md)

### Stationary three-price and folded one-price tests

**A stationary construction at every hard singleton magnitude in 15 columns.**
Fourteen columns use fixed role choices. W16 selects roles by a principal
determinant at the actual matrix. The roles give three mixing players
$A,B,D$ and a fourth player $C$ who waits. The test restricts two of the
28 joining gains and leaves the other 26 free. Choose the passive rewards
of $B$ at $AD$ and $D$ at $BA$ sufficiently far in the directions
specified by their singleton comparisons. These two bounds can be
chosen independently. After their values and the other observer rewards
are chosen, a sufficiently high passive reward of $C$ at $BA$ suffices.
This leaves 13 of the 16 higher passive rewards unrestricted in the
order specified by the theorem. In W7 this family reaches parts of
51,529,788 of the 55,534,288 residual words at **each** hard singleton
matrix. The proof gives analogous all-magnitude counts for W1–4, W8,
W10, W12–15, W17, W20 and W21. In W16 one principal determinant
selects the roles. The two possible role lists give a common set of
32,447,804 labeled residual words at every hard W16 matrix. W5, W6
and W19 have verified roles at their printed matrices. All counts describe existence of eligible
payoff magnitudes within a word.
[Exact price and joining hypotheses](FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md) ·
[Fixed roles and counts](FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md#fixed-role-choices-throughout-fourteen-hard-singleton-columns) ·
[Determinant-dependent W16 roles](FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md#w16-with-roles-depending-on-one-principal-determinant) ·
[Census replay](../experiments/FIN4_STATIONARY_PRICE_CURVE_WORDS.py) ·
[Independent proof and cofactor audit](../feedback/FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE__BY_FIN4_POSITIVE_SWITCH.md)

An earlier construction already gives an open stationary region in
every strict word at every singleton table. The three-price result
locates an unbounded region using the player's actual receipts and
permits the 26 joining gains to be specified in advance. Its word
counts measure where this stronger payoff test applies.
[Stationary subregions in every word](CODEX_ROOT__STATIONARY_SUBREGIONS_IN_EVERY_JOINING_WORD.md)

With seven specified joining signs, a second construction permits all
joining magnitudes and **15 of the 16 higher passive rewards** to be
chosen arbitrarily. Only $C$'s reward at $AB$ must be sufficiently
large. Its threshold depends on five of the remaining passive rewards
and can be fixed before all four volunteer prices. The verified counts
range from 201,144 to 434,272 residual words per fixed ordering at every
hard singleton magnitude in the fourteen columns with fixed roles.
In 4,592 W7 words a sure opening gives lower bounds on all four
observer prices as well. With the three relevant child prices fixed,
possible failures lie in a bounded box of observer prices, independent
of the nine other higher passive receipts.
Alternatively, fix all the observer's receipts and vary $A$'s passive
reward at $BCD$ with its joining gain fixed. One sufficiently extreme
direction gives a three- or four-player stationary equilibrium. In
eleven of the fourteen columns a suitable ordering also has the inverse
column needed for the opposite direction. Only a bounded interval of
this one reward remains in those slices.
[Curve through the two endpoint profiles](FIN4_POSITIVE_SWITCH__A_FOLDED_CHILD_CURVE_WITH_ONE_REMAINING_PASSIVE_PRICE.md) ·
[Counts by role](../experiments/FIN4_FOLDED_CHILD_CURVE_WORDS.py) ·
[Independent review](../feedback/FIN4_POSITIVE_SWITCH__A_FOLDED_CHILD_CURVE_WITH_ONE_REMAINING_PASSIVE_PRICE__BY_FIN4_WHOLE_WORD.md)

In printed W7 word `133525`, a benchmark in this folded analysis solves
13 passive prices simultaneously. A different family in that same word
has a fully proper stationary equilibrium at every hard W7 matrix and
forces all four owners to mix at sufficiently low stationary regret.
[Calibrated 13-price family](FIN4_POSITIVE_SWITCH__A_FOLDED_CHILD_CURVE_WITH_ONE_REMAINING_PASSIVE_PRICE.md#an-exact-collision-free-calendar-in-word-133525-needs-a-solo-tail)
· [Four proper hazards and their scope](FIN4_POSITIVE_SWITCH__A_FOLDED_CHILD_CURVE_WITH_ONE_REMAINING_PASSIVE_PRICE.md#inside-the-box-all-four-owners-can-be-necessary-for-stationarity).

In W7 word 241050261 the four-price box contains a table where both
stationary play and every sure opening have a positive regret floor.
Three dates solve it using the pairs $AD,BD,AC$ in succession. This
strategy still gives the same signed payoff when 20 higher receipts
vary independently, including each player's payoff when its three rivals
quit and its payoff when all four quit. A separate
two-date equilibrium also exists on the benchmark.
[W7 table, two calendars and exact free entries](FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md) ·
[Exact certificate](../experiments/FIN4_W7_FOLDED_BOX_241050261.py) ·
[Independent obstruction and equilibrium checks](../feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_ORIGINAL_SOURCE.md)

At this calibration a change of support across three-date calendars,
together with the sure and stationary alternatives, allows all four higher
passive receipts of $C$ and four further passive receipts of $A,B$ to vary
jointly without bound. The matching joining increments for those four
further receipts are also arbitrary. The simultaneous sure and stationary
obstructions apply at the benchmark inside this family.
[Eight-price theorem](FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#every-observer-price-at-the-original-w7-table) ·
[Exact graph checks](../experiments/FIN4_W7_FOLDED_OBSERVER_CALENDAR.py) ·
[Independent review of the support changes](../feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_WHOLE_WORD.md)

**Two tails of a single joining gain at every hard W4 singleton matrix.**
In 29,853 residual words fix the other singleton joining increments.
For players $B,D$, fix the passive receipt against $AC$ and the gain from
joining $AC$, in the proof's role order. Sufficiently small positive $d_C(A)$ admits
a solo clock at $A$, and sufficiently large $d_C(A)$ admits a repeating
calendar with only one simultaneous pair. The same bounded interval is
left to check regardless of all fourteen other higher passive receipts
and their fourteen joining increments. The census measures words with
both tails covered.
[W4 signs, roles and endpoint dependencies](FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#two-exteriors-at-arbitrary-hard-w4-singleton-magnitudes) ·
[Residual-word census](../experiments/FIN4_W7_FOLDED_OBSERVER_CALENDAR.py) ·
[Independent review of both counts and the support obstruction](../feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_WHOLE_WORD.md#the-small-hazard-calendar-and-the-w4-exteriors)

In **all 29,853 words** the bounded interval contains games where
every sufficiently accurate behavioral profile needs a multiple first
exit other than the pair $AC$, with positive probability on a single date.
In 15,617 of them at least two of $A,B,D$ must quit together.
The construction uses a path-free hard W4 matrix and at least one
positive own level. These games admit a proper stationary equilibrium
on $A,B,D$. In 4,844 words the game can also be chosen so that $B$ has a
profitable deviation from the $AC$ stationary pair, but allowing $B$ to
act still leaves every stationary profile with $D$ quiet outside equilibrium.
[Required joint exits and support tests](FIN4_WHOLE_WORD__WHICH_OBSERVER_PAIRS_CAN_SUPPORT_A_W4_MIDDLE_CALENDAR.md) ·
[Exact counts](../experiments/FIN4_W4_PERMITTED_OBSERVER_PAIRS.py) ·
[Independent audit](../feedback/FIN4_WHOLE_WORD__WHICH_OBSERVER_PAIRS_CAN_SUPPORT_A_W4_MIDDLE_CALENDAR__BY_FIN4_POSITIVE_SWITCH.md)

In 531 of these words, including `21562404`, one can choose an interior
game that also rules out every stationary equilibrium with $C$ quiet.
On that same game a sure opening by $C$ gives a uniform equilibrium,
and every sufficiently accurate behavioral profile still requires two
of the other three players to quit together on a single date. Within a
25-word subfamily an alternative construction leaves all three-player
payoff comparisons with $C$ quiet intact and makes $C$ prefer to enter.
[531-word construction](FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#two-upward-child-price-changes-force-the-same-goal-on-531-words) ·
[Independent audit](../feedback/FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX__BY_FIN4_WHOLE_WORD.md#the-larger-531-word-construction) ·
[25-word construction](FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#removing-the-quiet-observer-equilibrium-inside-the-w4-interval)

The positive-payoff least-Never alternative also gives a constraint on
**printed W9 word `197577`**, with favorite mate pairs 03 and 12
and positive singleton joining increments for players 0 and 1.
On a sequence of actual profiles realizing that source,
at least three players must retain positive finite quitting mass in
the limit. With exactly three, the remaining matched pair must have
a simultaneous first-exit date with probability bounded away from
zero. This date may move along the sequence. The pair's passive reward
to the absent player's mate must be strictly positive in native units. Thus
an argument using only successive solo exits would miss this case.
[Source restriction, proof and native-payoff conventions](HEXAGON_INDEPENDENT__POSITIVE_NATIVE_CONTINUATIONS_WITH_ONLY_THE_BLANK_ROOT.md#a-first-row-and-recruitment-restriction-on-w9-word-197577)

On a different W9 table family, **role word `197577`**, the two
volunteers are favorite mates. The role-to-printed permutation
$(0,3,1,2)$ gives **printed word `1639724`**. Here, if exactly three
players carry finite mass at zero regret, the missing player must be
an **outsider**. More quantitatively, in role labels let $f_i$ be player
$i$'s probability of ever quitting, $\beta=\sum_i f_i$, and $D$ the
sum of the four native terminal deviation gains. A positive native
absorbing gap implies $D+\min(f_0,f_1)\ge c\beta$ for every calendar,
with $c>0$ depending on the table. Thus each named volunteer carries
a fixed share at zero regret. For fixed roles the proof uses four
singleton comparisons and fourteen joining signs, leaving $2^{14}$
compatible joining words. Of these, **1,424** lie outside the four
whole-word tests. The count measures a restriction on possible sources.
A missing volunteer is excluded even when a simultaneous outsider pair
pays its mate a positive passive receipt.
[Named volunteers and exact sign hypotheses](GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md#each-volunteer-carries-a-fixed-share-on-every-low-regret-calendar)

In printed **W3**, seven joining signs give a separate restriction on
which player can disappear. Require $d_3(1),d_3(2),d_3(12)<0$,
$d_1(2)>0>d_2(1)$ and $d_0(3),d_0(1)>0$. If the native absorbing
gap is positive then $D+\beta f_0\ge c\beta^2$ for every calendar.
Thus along low-regret calendars with $D/\beta^2\to0$ and $\beta>0$,
player 0 has a positive lower bound on its share of the finite mass.
Every higher passive reward is free. Exactly **797,936** of the
$2^{21}$ sign completions lie outside the four whole-word tests,
including printed word `63943631`. The conclusion identifies one
required player and leaves the existence problem open on these words.
[Proof and reproducible census](FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#a-compulsory-fourth-label-from-two-favorable-singleton-receipts) ·
[Independent proof check](../feedback/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS__BY_GLOBAL_INDEPENDENT.md#compulsory-label-on-the-favorable-singleton-w3-region)

In printed W9 and W11 there are also twelve-sign tests under which
**every** player must retain a positive share of the remaining finite
quitting mass at every nontrivial zero-regret cut, assuming a positive
native absorbing gap. These reach respectively **3,072** and **13,860**
words outside the four whole-word tests. A player can act on a different
date from its rivals. The W9 estimate is linear in tail mass for each
player. The W11 estimate is quadratic for player 0 and linear for the
other three. All higher passive prices remain free in both columns.
[W9 test](GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md#all-four-labels-on-one-w9-table) ·
[W11 test](FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#all-four-named-labels-in-w11)

At the printed W9 matrix and the explicit unscaled obstruction
direction, every passive completion gives a sharper necessary condition.
If the native absorbing gap were positive and the least-Never source
had four positive payoffs, its realizing profiles would need **two
distinct dates** with positive limiting probability of simultaneous
quits. A source ending just after its first substantial date can be
improved by adding a tail with a small probability of quitting and
adjusting the first date's probabilities. For a
specified subset of the passive completions, the same source would
require arbitrarily many such dates. The probability bound depends on
the fixed game and may decrease with the number of dates required.
[Retuning and the second-date proof](HEXAGON_INDEPENDENT__POSITIVE_NATIVE_CONTINUATIONS_WITH_ONLY_THE_BLANK_ROOT.md#a-variation-that-strictly-lowers-original-never-at-a-proper-native-head) ·
[Independent proof and cutoff audit](../feedback/HEXAGON_INDEPENDENT__POSITIVE_NATIVE_CONTINUATIONS_WITH_ONLY_THE_BLANK_ROOT__BY_GENERAL_RETURN.md)

Lean proves the degree identity used on the outer boundary.
`Math.LinearProgramming.ambientDegree_otherCoordinateSumMinMap_eq_r0Degree`
applies to any zero-diagonal $R_0$ matrix on any bounded open
neighborhood of the origin. It covers the nonlinear multiplier even
on a coordinate axis. The comparison with the game's physical payoff
field and the resulting large-scale equilibrium theorem are ordinary
mathematics. [Lean degree identity](../../MathUE/LinearProgramming/R0AmbientDegree.lean)

The same count narrows the task at **arbitrary finite scales**. In those
33,883,746 words a hypothetical counterexample would yield a nearby generic
table after payoff normalization, still in the same strict word. On that
table, among zero-debt limits of actual profiles, minimize the probability
that nobody ever quits. At every minimizer this probability lies strictly
between zero and one and all four native payoffs are positive. The
alternative in which everyone always waits is excluded by the joining
matrix degree. A contradiction from the remaining positive-payoff case
would settle these words at every magnitude. This reduction allows the
singleton magnitudes and the minimizing profile to change.
[Least-Never alternatives and normalization](../exports/GLOBAL_LEAST_NEVER_SOURCE_REDUCTION.md) ·
[Application to the strict words](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md#dependence-on-the-direction)

**A five-sixths magnitude bound in 79,872 residual words.** In each of
these words in every singleton column, compute three ratios of absolute
joining increments. Five of the six strict orders, and all ties, give a
sure-opening uniform payoff for every choice of the other magnitudes and
all passive rewards. For instance, in word 3392932 only
$m_7/m_{21}<m_{12}/m_{24}<m_2/m_{16}$ escapes this test, where $m_j$
is the magnitude of edge $j$ in the ledger order. Each ratio uses two
entries disjoint from the other four. Consequently the test covers
exactly $5/6$ of each cell in the symmetric magnitude chart below.
The 79,872 words are disjoint from the whole-word baseline. The volume
includes overlap with earlier magnitude tests. In every one of these
words the sixth order contains a completion where every sure opening
fails, even after fixing the hard singleton matrix and passive receipts.
The integer witnesses cover 3,328 orbits under permutations of players.
[Ratio test and proof](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md) ·
[Exact census](../experiments/FIN4_SINGLE_ADVERSE_THREE_RATIOS.py) ·
[Independent proof and census review](../feedback/FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER__BY_HEXAGON_INDEPENDENT.md)

**There is a uniform payoff on those same obstruction examples.** Fix a
hard singleton matrix, signed own levels and any one of the 79,872
words. The witness gives signed joining increments $d_e$. For some
$\delta>0$ and all sufficiently large $K$, every joining increment
may vary independently within $\delta K$ of $Kd_e$, and every one
of the 16 higher passive rewards may vary independently within
$\delta K$ of its recipient's own singleton level. All these games
lie in the exceptional sixth order, admit a uniform-equilibrium payoff
and exclude every sure opening. In particular, fixing the 16 passive
rewards at arbitrary finite values works for sufficiently large $K$.
The proof gives a region of positive volume in the sixth order; its
volume and the rest of the order remain uncounted.
[Equilibrium on the obstruction examples](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#equilibrium-on-the-obstructed-rays-with-all-passive-receipts-fixed) ·
[Integer witness replay](../experiments/FIN4_THREE_RATIO_SURE_OBSTRUCTIONS.py) ·
[Independent review of the payoff proof](../feedback/FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER__BY_GENERAL_RETURN.md)

A whole-word proof in this family also needs more than a choice between
a sure opening and a stationary single-owner interval. For each of the
79,872 words at each of the 21 printed singleton matrices, an exact
check gives a completion where both tests fail. The interval test asks
whether one donor can use constant quitting odds while all three others
prefer to wait. A single failing matrix suffices to rule out these two
tests as a complete proof of that word in its column. This leaves
multi-owner profiles and more general nonstationary strategies available.
[Simultaneous obstruction and all-scale examples](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#a-complete-ray-at-every-positive-scale) ·
[Exact 1,677,312-case replay](../experiments/FIN4_THREE_RATIO_SOLO_INTERVALS.py) ·
[Independent review](../feedback/FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER__BY_GLOBAL_FIN4_ATTACK.md)

1. Take the union of the previously certified whole words and those in
   the scope of a proved theorem. Subtract overlap before counting. The
   primary score is the remaining word count in each W column, together
   with the number of columns at zero. A calendar on a different table,
   or a positive result with unfilled continuation hypotheses, supplies
   no whole-word certificate.
2. Within a remaining word record the exact subset certified by each
   magnitude-dependent theorem. Credit an enlargement of their union
   when there is an exact witness in the new region outside the earlier
   certified union being compared, or a proof of that difference's
   nonemptiness. List which earlier tests the comparison covers.
3. For a numerical subcell score, use the same chart in each strict
   word and singleton column. The independent coordinates are the 12
   absolute foreign singleton values, 28 absolute joining differences,
   and 16 signed passive higher receipts, all in centered units.
   Map each positive coordinate $x$ to $x/(1+x)$ and each signed
   coordinate $b$ to $(1+b/(1+|b|))/2$. Count the **union volume of
   certified rational boxes** in this unit cube. Each box must have a
   proof covering all its points. Keep lower-dimensional results as
   exact predicates. This volume is chart-dependent and is separate
   from whole-word closure; finitely many point samples certify no box.

**Every strict word has an open region with a stationary uniform equilibrium.**
Fix the singleton rewards, the word and any three players. There is a
nonempty open set of higher-coalition completions on which all three mix
and the fourth waits. The proof constructs a solution of the three
indifference equations that persists under small changes to all rewards.
This gives partial coverage even in every remaining word. Its contribution
to the box-volume score awaits explicit boxes and overlap accounting.
[Ordinary mathematical proof](CODEX_ROOT__STATIONARY_SUBREGIONS_IN_EVERY_JOINING_WORD.md) ·
[Independent review](../feedback/CODEX_ROOT__STATIONARY_SUBREGIONS_IN_EVERY_JOINING_WORD__BY_HEXAGON_PROOF.md)

At any fixed hard singleton matrix with no continuous singleton path and
at least one positive original own singleton reward, **every remaining
word contains games that require simultaneous quits**. An open set of
completions has both a three-player mixing stationary equilibrium and
this property: every sufficiently low-regret profile puts probability
at least $c>0$ on a simultaneous first exit at some single date. The
bound depends on the game, and the date may depend on the profile. A
proof covering a whole remaining word at such a matrix must accommodate
these games. [Proof by four pair rewards](CODEX_ROOT__COMPULSORY_COLLISIONS_IN_EVERY_RESIDUAL_JOINING_WORD.md)

The collision requirement has a quantitative form. Fix one completion
with a player who wants to join each singleton donor. For each donor
select one such player and raise that player's pair receipt by the
same amount $K$, keeping the other receipts fixed. With the hard
singleton and positive own-level assumptions above, every profile of
sufficiently small terminal regret has total probability of simultaneous
first exit at least $c/K$ for large $K$. At some single date that
probability is at least $c'/K^2$. On the same ray an exact stationary
equilibrium attains both upper bounds up to constant factors. The
constants depend on the fixed completion. There are exactly
157,351,936 strict words with the required entrant at every donor.
In each other word a singleton with no entrant supplies a collision-free
opening at every completion.
[Sharp rates and exact word condition](CODEX_ROOT__COMPULSORY_COLLISIONS_IN_EVERY_RESIDUAL_JOINING_WORD.md) ·
[Independent review](../feedback/CODEX_ROOT__COMPULSORY_COLLISIONS_IN_EVERY_RESIDUAL_JOINING_WORD__BY_GENERAL_RETURN.md)

A construction using a designated pair gives an existence test at
every hard singleton magnitude in all 21 columns. Fourteen higher
reward entries satisfy sufficient inequalities. The same inequalities
allow all values of the other thirty entries, including both
outsiders' receipts at a simultaneous quit by the pair. W14 word
196017634 intersects this region. [Twenty-column construction](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#a-single-joint-and-two-ordered-solos-in-twenty-singleton-classes) ·
[W14 and its residual word](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#the-remaining-w14-column-with-two-free-outsider-passive-prices) ·
[Independent review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_GLOBAL_FIN4_ATTACK.md)

In W14 word 187585846 four unbounded joining increments can vary
independently on the same set of games. Fix any hard W14 singleton
matrix. There is an open set of the other forty higher receipts for
which each member of the pair $2,3$ can gain any positive amount by
joining either singleton $0,1$. When all four gains are small, the
periodic construction applies. If one exceeds its threshold, the
corresponding pair member can quit for sure and the three rivals mix.
The proof chooses their probabilities independently of the four
variable gains. Covering all forty remaining receipts in this word
is still open.
[W14 four-price switch](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#all-four-core-to-solo-entrant-prices-on-an-open-slice-of-word-187585846) ·
[Independent review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_GLOBAL_FIN4_ATTACK.md#four-independently-unbounded-singleton-joining-premiums-in-w14)

In fourteen columns the joint date allows both
members of the selected pair to earn slightly less than their own
singleton rewards. Nine upper bounds on other participating receipts
suffice, leaving 33 higher entries free. For example an open set in
W13 word 252902731 satisfies this test with both pair awards below
their own singleton levels, and excludes every sure opening. The
allowable shortfall depends on the singleton matrix. The word count
above gives this additional region no whole-word credit.
[Fourteen-column criterion and W13 example](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#negative-participating-pair-receipts-across-fourteen-singleton-classes) ·
[Independent review](../feedback/GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING__BY_HEXAGON_INDEPENDENT.md)

The singleton matrix can also identify a player whose whole row of
higher-coalition rewards may vary. At a fixed strict matrix $G$ with
$G^{-1}e_o>0$ coordinatewise, there is a nonempty open set of the other
three players' 33 higher receipts on which every assignment of the 11
higher receipts of player $o$ admits a stationary uniform equilibrium.
The open set may depend on $G$ and on $o$. This applies to each strictly
positive inverse column, including the one guaranteed by the hard-matrix
reduction. It gives no additional whole-word count.
[Construction at a positive inverse column](CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md)
· [Independent review](../feedback/CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN__BY_GLOBAL_FIN4_ATTACK.md)

For a hard starting matrix with such a column, the other three players'
rows can be chosen before **all fifteen** raw receipts of $o$, including
its singleton receipts. Changing that entire row can change the singleton
class. A positive determinant of the new singleton matrix preserves the
needed initial sign on the three-player response curve. A nonpositive
determinant gives UE by the signed Fin4 determinant reduction.
[Entire-row corollary](CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md#replacing-the-observers-singleton-row-as-well) ·
[Proof and a W4 game requiring all four stationary players](FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES.md) ·
[Independent review of both constructions](../feedback/FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES__BY_FIN4_WHOLE_WORD.md)

At the W4 calibration in printed word `173626532`, a separate proof
allows **38 of the 60 raw terminal receipts** to be prescribed jointly
after a neighborhood of the remaining 22 is fixed. Both designated
recipients $A,C$ have entirely free rows. The eight receipts of $D$
when $B$ is among the quitters are also free. At the printed singleton
matrix this reaches parts of 23,864 residual words. At the original
table every sure opening and every stationary profile with a quiet
player fails, while two distinct fully mixed equilibria exist.
[Two-recipient test and exact domain](FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES.md#two-specified-unrestricted-recipients-from-a-positive-lower-bound-on-one-clock) ·
[Certificate and census](../experiments/FIN4_W4_FREE_OBSERVER_AT_THE_DOUBLE_SQUARE.py) ·
[Independent review](../feedback/FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES__BY_FIN4_WHOLE_WORD.md#two-prescribed-unrestricted-recipients)

Another completion of this same W4 word has a certified fully mixed
stationary equilibrium while all 24 assignments in the two-row test,
the fixed-increment negative-shell tests, every sure opening, and all
stationary supports of three or fewer players fail.
[Joint obstruction and fully mixed solution](FIN4_POSITIVE_SWITCH__AN_UNRESTRICTED_W4_OBSERVER_AFTER_TWO_SUPPORT_CHANGES.md#a-four-owner-stationary-payoff-outside-the-capped-negative-shell-and-sure-opening-tests)

There is also a stationary existence test that can be applied **inside
every strict word**. At each hard singleton matrix the table by W label
specifies one or two passive pair receipts. Fix the other controlled
reward coordinates and all joining differences. Lower each marked pair
receipt together with that player's receipt for joining the pair, so its
joining difference stays fixed. Beyond a finite downward shift of every
marked pair, there is a uniform equilibrium for arbitrary higher rewards
in the designated outsider row. The threshold can depend on the fixed
controlled data. One marked pair suffices in 17 classes; W8 and W19–W21
use two. Eleven classes allow two entire outsider rows to vary.
[Conditions, row choices and thresholds](CODEX_ROOT__FIXED_INCREMENT_PASSIVE_PAIR_EXTERIORS_IN_ALL_SINGLETON_CLASSES.md) ·
[Class table generator](../experiments/FIN4_PASSIVE_PAIR_SHELLS.py)

W1 admits a two-sided restriction inside **every** word and at **every**
hard singleton matrix of the class. Fix the 42 other higher receipts and
the difference $r_1(123)-r_1(23)$. Add the same real price $t$ to these
two receipts. Both sufficiently positive and sufficiently negative
values of $t$ give a stationary uniform equilibrium. Thus any failure
on the line must lie in a bounded interval. The interval may depend on
the 43 fixed coordinates; the theorem puts no common numerical bound on
the whole class. The same conclusion holds in W4 when player 0's
receipts at $13$ and $013$ move together, and in W11 when player 2's
receipts at $13$ and $123$ move together. In W3 and W12 the printed
singleton matrices admit a feasible support of just two players,
including the payer. This prevents the same negative-tail test from
forcing a pair of that payer's rivals. [Two-sided W1 price theorem](GLOBAL_FIN4_ATTACK__A_BOUNDED_CORE_PRICE_RANGE_AT_EVERY_HARD_W1_MAGNITUDE.md#unconditional-two-sided-interval-for-player-1) ·
[Three classes and the support obstruction](CODEX_ROOT__FIXED_INCREMENT_PASSIVE_PAIR_EXTERIORS_IN_ALL_SINGLETON_CLASSES.md#two-tails-on-the-same-one-dimensional-fiber)

For W9, the exterior where the four opposite-pair passive receipts
dominate is already covered for every combination of their signs. The
eight-reward extension also lets the corresponding four participating
triple receipts vary independently. The allowed sizes of the other
rewards depend on coalition size. For the remaining bounded region, the
matched-pair cube note identifies the covered faces and restrictions on
a possible gap at the canonical calibration.
[Four-reward theorem](../exports/STATIONARY_EQUILIBRIUM_FOR_DOMINANT_PASSIVE_MATCHED_PAIR_REWARDS.md) ·
[Eight-reward theorem](../exports/EIGHT_SIGNED_REWARDS_ON_MATCHED_PAIRS_AND_JOINING_TRIPLES.md) ·
[Bounded matched-pair cube](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md)

At every hard W9 singleton matrix, there is also an open range for
the four matched-pair participation rewards with the other 40 higher
rewards arbitrary. Fix a table in this range. If it admits arbitrarily
long blocks of alternating full matched-pair visits satisfying every
player's incentive comparisons, it suffices that the sums of hazards on
the first two backward visits have a common positive lower bound across
the blocks. Such blocks give a uniform-equilibrium payoff by taking a
limit. The result also holds when every centered matched participation
reward lies between one half and the full value of the corresponding
positive mate singleton reward. Proving the blocks exist on the fixed
table remains necessary to use either criterion.
[Long blocks at arbitrary hard W9 singleton magnitudes](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md#arbitrary-hard-w9-magnitudes-and-the-long-passage-criterion)

For an explicit box, in a W9 labeling with matched pairs $02,13$ interpret
integers as coalition bitmasks, with bit $i$ belonging to player $i$.
Use the cycle
$1,3,2,6,7,5,4,12,13,15,14,10,11,9,1$, add the path $10,8,12$,
and direct all remaining edges toward the smaller bitmask. The graph
is strongly connected, so it passes none of the ordinal tests above.
Give matched singleton comparisons magnitudes in $(3,4)$ and crossed
ones magnitudes in $(1,5/4)$, with the W9 signs. Give the four matched
singleton edges joining magnitudes in $(5,6)$ and all other edges
magnitudes in $(1/4,1/2)$. Put all 16 native passive higher receipts in
$(-2,-1)$. Every centered participating higher receipt is negative, so
the supportwise theorem certifies the whole open box. Its chart volume
in this labeled cell is
$(1/20)^4(1/18)^8(1/42)^4(2/15)^{24}(1/12)^{16}$.
The same cell also contains tables failing that theorem: holding the
arrows and their magnitudes fixed, set each of the three participants'
receipts at $012$ to 10 by raising the corresponding passive baselines.
All three forced offers are then positive near the sure triple, and
$d_0(12)>0$ violates its Charge test. This records a certified subregion
without deciding the remaining games in the cell.
[Supportwise Low and Charge](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md)

## A milestone with an exact payoff

Take the directed hexagon
$\{0\}\to01\to\{1\}\to12\to\{2\}\to02\to\{0\}$, or its reverse,
and require all boundary arrows to point into the six vertices. There
are **13,440** strict words in the current residual with this fixed
motif, and **53,760** across the four choices of triple. The four sets
are disjoint: two distinct closed strongly connected components cannot
share a vertex. Proving UE for the motif with all free magnitudes and
all hard singleton matrices would reduce the residual from 55,534,288
to **55,480,528** in every column. The tree and square-or-face censuses
verify that their additional words are disjoint from this target. The count alone establishes no
equilibrium for the motif. The directed-square paper already handles
terminal components with at most five vertices.

There is a limit to extending the square proof by choosing a different
player to quit for sure on the first date. In **5,768** of these words,
every such opening fails for every reward completion, even with arbitrary
continuations after a blank. In each of the **53,760** residual hexagon
words, every fixed hard singleton table admits completions where all such
openings fail. A proof covering the whole motif must therefore allow
other opening profiles. These exclusions leave the residual count unchanged.
[Sure-opening obstruction](CODEX_ROOT__SURE_OPENING_OBSTRUCTIONS_ON_THE_TERMINAL_HEXAGON.md) ·
[Independent review](../feedback/CODEX_ROOT__SURE_OPENING_OBSTRUCTIONS_ON_THE_TERMINAL_HEXAGON__BY_HEXAGON_INDEPENDENT.md)

In printed W1 labels, the word `1110011101011001001110010010` exhibits
two different behaviors. At the printed hard singleton magnitudes, an open
family has a uniform payoff even though every stationary profile has
positive regret bounded away from zero. The protected-player argument
gives existence on this family, including rewards where the Low/Charge
pair test fails.
[Nonstationary family](GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY.md) ·
[Independent review](../feedback/GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY__BY_HEXAGON_INDEPENDENT.md)

At that printed singleton matrix and in this same word, write
$J_{ij}=r_i(\{i,j\})-r_i(\{i\})$. The three-phase calendar gives a
uniform equilibrium for every completion satisfying
$$
J_{31}\le 0,\qquad J_{03}+\tfrac37\max(J_{23},0)\le\tfrac{18}7 .
$$
The word supplies the other hypotheses of the calendar test. Hence any
counterexample at this matrix in this word must violate at least one of
these inequalities. The other 41 higher-coalition receipts need only
respect the word. This identifies explicit ranges for three pair rewards
where a different proof is needed.
[Direct calendar and six-reward test](GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY.md#a-direct-calendar-beyond-the-protected-player-test)
· [Independent check of the three remaining rewards](../feedback/GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY__BY_HEXAGON_INDEPENDENT.md#three-prices-suffice-at-the-printed-matrix-inside-the-strict-word)

With the printed singleton matrix held fixed, the two inequalities cover
exactly $49/80+(21/32)\log(3/5)$ of this word's 44-dimensional reward
region in the chart above (about 27.73%). In the three positive
coordinates $x=d_3(1)$, $v=-d_0(3)$, $w=d_2(3)$, they say
$x\le1$ and $v\ge(3/7)\max(1,w)$. This conditional volume measures
the scope of the calendar. Other constructions can also succeed outside it.
[Volume calculation](GLOBAL_FIN4_ATTACK__WHEN_EVERY_COLLISIONLESS_W1_CALENDAR_MUST_USE_THE_CHILD_CYCLE.md)

There is also a converse concerning **simultaneous first exits**. Assume
at least one original own singleton payoff is positive and
$J_{10},J_{12},J_{20},J_{23},J_{30},J_{31}\ge0$. At these printed
magnitudes in this word, the two inequalities hold exactly when profiles
can have both arbitrarily small terminal regret and arbitrarily small
total probability of a simultaneous first exit along the same sequence.
If either inequality fails, every sufficiently accurate terminal profile
has some date with a positive lower bound, depending on the game, on the
unconditional probability that multiple players first quit together there.
At other hard W1 singleton magnitudes the corresponding test uses the
three phase inequalities evaluated at that matrix. This identifies the
need for a different kind of strategy on the failing branch while leaving
existence there open in general.
[Converse and scope](GLOBAL_FIN4_ATTACK__WHEN_EVERY_COLLISIONLESS_W1_CALENDAR_MUST_USE_THE_CHILD_CYCLE.md) ·
[Independent proof review](../feedback/GLOBAL_FIN4_ATTACK__WHEN_EVERY_COLLISIONLESS_W1_CALENDAR_MUST_USE_THE_CHILD_CYCLE__BY_HEXAGON_PROOF.md)

One open region on the side requiring simultaneous quits has an explicit
uniform equilibrium. Players 0 and 3 can both quit on the first date of
a three-date cycle. Player 1 has the next date and player 2 the third.
The cycle then repeats if play remains live. On the same tables, every
stationary profile has regret bounded away from zero, every opening with
a sure quitter fails, and every sufficiently accurate profile must put
positive mass on a simultaneous first exit at one date. In every
sufficiently accurate profile each of the four players also has a
positive lower bound on the probability of being the **sole** first
quitter. A joint first exit involving player 0 likewise has probability
bounded below. All these bounds hold together at the same table. The
constructed cycle realizes its joint exits through the pair $03$.
The necessity proof uses positive original own levels at the example.
[Four-player periodic construction](GLOBAL_FIN4_ATTACK__A_FOUR_PLAYER_RETURN_ON_THE_COLLISION_REQUIRED_W1_HEXAGON.md) ·
[Independent review of the construction and exclusions](../feedback/GLOBAL_FIN4_ATTACK__A_FOUR_PLAYER_RETURN_ON_THE_COLLISION_REQUIRED_W1_HEXAGON__BY_HEXAGON_PROOF.md)

At **every hard singleton magnitude in W1 and W15**, three players can
each be assigned one date in a repeating cycle, with the fourth allowed
to quit on any of the three dates. The theorem gives bounds on 18 of
the 44 higher receipts, leaving the other 26 arbitrary, including the
entire higher-payoff row of the fourth player. The three designated
players all mix strictly. The proof includes a strict terminal-hexagon
family where the earlier supportwise Low/Charge test fails. Six joining
signs determine which words are compatible with the receipt inequalities.
They give 626,355 residual words in each of W1 and W15.
[Calendar and actual reward inequalities](FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE.md) ·
[Sign-bit and word census](../experiments/FIN4_CYCLIC_CHILD_DATE_WORDS.py) ·
[Independent degree and incentive review](../feedback/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE__BY_FIN4_POSITIVE_SWITCH.md)

Other completions of the same terminal-hexagon word require two of those
three designated players to quit together. At a hard singleton matrix with
no continuous singleton path and at least one positive own level, the
construction preserves a proper stationary equilibrium on those three
players. Every sufficiently accurate profile has a game-dependent positive
probability of a joint exit by at least two of them on a single date, even
with the fourth player available on every date.
[Construction and single-date lower bound](FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE.md#when-a-second-child-must-enter-a-date) ·
[Independent review](../feedback/FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE__BY_FIN4_POSITIVE_SWITCH.md)

At every hard W1 and W15 singleton magnitude with own levels one there
are also completions of this word where every sufficiently accurate
behavioral profile has a date on which **all fifteen nonempty first-exit
coalitions** have probability at least a game-dependent constant. Every
stationary profile and every sure opening has a positive regret floor
on the same games. Supportwise Low/Charge supplies UE, and the three
regret and probability bounds persist on a full-dimensional open set.
[Grand-exit construction](FIN4_ORIGINAL_SOURCE__A_NONSTATIONARY_TERMINAL_HEXAGON_REQUIRING_A_GRAND_EXIT.md) ·
[Independent audit](../feedback/FIN4_ORIGINAL_SOURCE__A_NONSTATIONARY_TERMINAL_HEXAGON_REQUIRING_A_GRAND_EXIT__BY_FIN4_POSITIVE_SWITCH.md)

The same three-date construction covers an unbounded range on the
$J_{31}>0$ side of the solo-calendar test. Fix four rewards at the joint
exit $03$ in the proved range and six rewards that protect players 1 and
2 on that date. For arbitrarily large $J_{31}>0$, choosing $J_{01}$
sufficiently negative then gives a uniform payoff, with the other 32
higher rewards free subject to the word. Subdividing player 1's phase
gives an explicit inequality for how negative $J_{01}$ must be.
[Reward conditions and inequality](GLOBAL_FIN4_ATTACK__A_FOUR_PLAYER_RETURN_ON_THE_COLLISION_REQUIRED_W1_HEXAGON.md#an-eleven-entry-test-and-an-unbounded-pair-of-remaining-prices)
· [Review of the subdivision argument](../feedback/GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY__BY_HEXAGON_INDEPENDENT.md#the-four-player-return-and-remaining-price-wedge)

A stationary construction covers part of the region $J_{31}>0$. Fix the
printed singleton matrix. At the symmetric three-player reward tables
specified in the proof, every nonsingleton participating reward of a core
player has the same centered value $a$. For $27/32<a<1$ there is an open
neighborhood in the 33 higher-coalition rewards of the three core players
on which **all 11 higher-coalition rewards of the outsider may take
arbitrary real values**. The neighborhood is chosen before the outsider
rewards. It can be kept inside $J_{31}>0$. The proof follows a continuous
family of mixing probabilities for the core players until the outsider
can either mix or wait optimally. Closing the word still requires an
argument covering the complementary reward tables.
[Stationary construction and neighborhood proof](CODEX_ROOT__A_TERMINAL_HEXAGON_REQUIRING_ITS_OUTSIDER_TO_ACT.md#releasing-every-outsider-reward-at-larger-child-premiums)
· [Independent review and comparison with earlier W1 criteria](../feedback/CODEX_ROOT__A_TERMINAL_HEXAGON_REQUIRING_ITS_OUTSIDER_TO_ACT__BY_GLOBAL_FIN4_ATTACK.md#the-premium-branch-and-an-unrestricted-outsider-row)

At the printed matrix the same stationary existence conclusion holds
throughout unbounded one-sided ranges. Starting from the specified core
table, one may independently increase all 21 higher receipts of core
players who quit and decrease all 12 of their higher receipts when they
wait, while leaving all 11 higher receipts of player 0 free. The proof
uses degree on a bounded region of the three core players' quitting
probabilities. [One-sided reward ranges and degree proof](CODEX_ROOT__A_TERMINAL_HEXAGON_REQUIRING_ITS_OUTSIDER_TO_ACT.md#all-33-child-entries-may-vary-independently-in-one-sided-ranges)

With different singleton magnitudes in the same word, a table has an
equilibrium in which all four players mix at each date. Keeping the
outsider permanently quiet gives terminal regret greater than
$10^{-6}$ for every profile, including time-dependent profiles. This
table is already covered by a singleton test. A separate construction
at the printed hard W1 singleton matrix also rules out permanently
omitting this outsider and admits a full-support stationary equilibrium.
It changes the higher-coalition rewards from the nonstationary example.
[Outsider incentive and stationary profile](CODEX_ROOT__A_TERMINAL_HEXAGON_REQUIRING_ITS_OUTSIDER_TO_ACT.md) ·
[Review of the omission bound and word identification](../feedback/CODEX_ROOT__A_TERMINAL_HEXAGON_REQUIRING_ITS_OUTSIDER_TO_ACT__BY_GLOBAL_FIN4_ATTACK.md)

Reproduce the counts with
`python3 math/experiments/FIN4_JOINING_ORIENTATION_CENSUS.py`.
The script checks smaller cubes by direct enumeration, the four-player
sink counts by inclusion–exclusion, and deduplicates overlaps when
counting strict fans and the target hexagon.
[Census and conventions](../experiments/FIN4_JOINING_ORIENTATION_CENSUS.py)
