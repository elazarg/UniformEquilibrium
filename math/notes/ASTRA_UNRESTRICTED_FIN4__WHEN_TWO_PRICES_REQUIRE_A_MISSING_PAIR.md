# When a common solution at two prices requires a missing pair

Fix a hard strict singleton matrix and its original signed table, with
all singleton magnitudes, higher rewards and own levels retained.
Fix a pair \(C=\{a,b\}\). To each outsider \(h\) give a payment \(p_h\)
on precisely \(C\) and \(C+h\) in its own row. The two prices are
nonnegative. Use four individually finite clocks, so every unilateral
replacement faces certain rival absorption. Solving a price means that
all four full regrets vanish on the selected sequence.

Suppose the original table has no absorbing singleton solution and no
physical sure opening. Then the following statements are equivalent.

1. The original table has a solving sequence on which the probability
   of first exit by **exactly** \(C\) tends to zero.
2. There are two price pairs and a single sequence solving both, with
   limiting first-exit participation bounded positively below for some
   outsider whose price differs.

Under the first condition its original sequence, after subsequence
selection, solves the **entire** price quadrant and has such an outsider.
Under the second condition the original sequence obtained in the proof
may be a conditional suffix. Both implications use actual private laws
and allow arbitrary unilateral behavioral replacements. A solving
original sequence supplies one fixed signed uniform-equilibrium target.
[Semantics](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

For the first implication, the absent-coalition transfer applied to
each outsider says that the deleted rival probability of exactly \(C\)
vanishes as well. Consequently changing either pair of payments by
any fixed finite amount preserves every limiting incentive on the same
sequence. If both outsiders had vanishing participation, only the
two singletons in \(C\) could carry limiting exit mass. In the strict
case the collision-free part of the named-pair theorem then supplies
an absorbing singleton solution. Thus some outsider has a positive
participation limit along a subsequence.
[Absent-coalition transfer](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#transporting-an-absent-original-coalition-even-when-all-four-owners-act)
· [Complete named-pair test](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair)

For the converse, if statement 1 fails there is a number \(e>0\)
which bounds below the sum of maximum original regret and prescribed
exact-\(C\) probability over all four-finite laws. Every nonnegative
price excludes singleton solutions and true sure openings; the
singleton interval stays fixed, and head comparisons against sure
rivals preserve both matched payments while a sole sure owner's
punishment can decrease on returning to the original table. At any
fixed solved price, every solving sequence has prescribed exact-\(C\)
probability bounded away from zero. Otherwise absence transfer for
both outsiders on a subsequence would give an original solving sequence
still having vanishing exact-\(C\) probability, against \(e\).
The same bound applies at all fixed-positive-reach restarts because
the conditional regrets at the selected price vanish there.

The two members of \(C\) therefore have a material joint date on
every such suffix, and the probability of continuing through that
date remains positive by the no-sure-opening comparison. Iterating
these dates gives near-optimality of all four Never tests. Cutting
where the outsider has spent half its material first incidence and
using a later exact-\(C\) mark then gives a strictly positive price
slope in both directions, by the Never and private-redraw comparisons
in the price-set theorem. These are precisely its required hypotheses.
The same approximants cannot solve the second price. This proves the
contrapositive without assuming that the original game lacks UE.
[Repeated marks and two-sided estimate](ASTRA_UNRESTRICTED_FIN4__WHICH_PRICES_ONE_W14_CALENDAR_CAN_SOLVE.md#a-participating-recipient-loses-under-either-price-change)

In particular games requiring all six exact pairs in every sufficiently
accurate profile cannot pass the common-price criterion for any pair.
This does occur at the published W6 and W11 tables forcing all fifteen
coalitions and excluding true sure openings. Those witnesses are outside
the seven reciprocal sign classes. The fixed-matrix construction that
forces grand exits in each reciprocal class uses a pure grand opening
or a mixed opening with two sure anchors; it does not provide the
six-pair conclusion for the seven classes.
[W6 compulsory outcomes](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md#compulsory-grand-exits-together-with-a-positive-stationary-regret-gap)
· [W11 compulsory outcomes](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md)
· [Fixed-matrix grand constructions](ASTRA_CHILD_INDEX__WHEN_A_SINGLETON_MATRIX_CAN_FORCE_A_GRAND_EXIT.md)

## What a stationary construction can certify

There are solved examples at **every hard magnitude of every strict
class** for which a stationary common-price sequence with a positively
participating changed recipient cannot exist, for any choice of the
marked pair. Here stationary schedules use independent geometric clocks,
including quiet players. A player may be scheduled finitely sufficiently
far in the future if this approximates the prescriptions and all reply
offers on the stationary schedules.

To see the obstruction, first assume a table has positive original
stationary regret floor and no true sure opening. Consider a common
stationary solving sequence at two prices with changed recipient \(h\)
participating materially. Take a subsequential hazard limit. If either
marked hazard tends to zero, the deleted probability of the mark
against either outsider is at most \(\min(q_a,q_b)\). Indeed the summed
geometric bound is \(q_aq_b/[1-(1-q_a)(1-q_b)]\) when the denominator
is positive, and the mark is absent when the denominator is zero.
All original payoff comparisons then agree with the priced ones up
to vanishing error, contradicting the stationary floor. Here and in
this argument a priced stationary solution is tested at the actual
signed levels. With three or more active stationary owners, as in the
reciprocal exterior, centered and signed regrets agree exactly.

In the remaining case both marked hazards have positive limits.
Every unilateral replacement faces rival absorption bounded below on
each date, so payoffs and reply caps converge at the limiting hazards.
A limiting sure owner would give a priced sure opening that transfers
down to the original table. Thus all limiting hazards are below one.
Positive first participation of \(h\) implies positive limiting own
hazard, since its rivals' exit rate is bounded below. It mixes properly
in both stationary price comparisons. Let \(k\) be the other outsider
and \(H_h=\prod_{i\ne h}(1-q_i)\). The stationary residual, in the
convention passive one-stage receipt minus rival-exit probability
times immediate Quit offer, has price derivative
\(H_h q_aq_b(1-q_k)>0\). Its two zeroes at distinct prices are
impossible. In particular the reciprocal stationary exterior, whose
marked hazards are both positive, cannot produce a new original
inference through a shared calendar on this residual.

Finally fix any hard strict \(G\), take all original own levels one,
and use the exact zero-participating completion in the fixed-singleton
nonstationarity theorem. It gives original UE and a positive stationary
regret floor. At an original sure opening all forced Quit offers are
zero in centered units, so the true centered refusal cap is at least
zero by quitting immediately. If exactly one player is sure, its
one-stage passive contribution \(P\) must satisfy \(P\le0\). If it
faces positive rival exit probability, the same head repeated has
Never offer \(P/(1-H)\le0\) and immediate Quit optimal. If it faces
no quitting rival its signed own level one makes immediate Quit optimal
as well. Every other player's comparisons are final in the first stage.
Two or more sure owners also give a stationary equilibrium by repeating
the row. The stationary gap therefore excludes every sure opening on
these examples. This obstruction concerns the class of stationary
sources, including on games already solved by a different theorem.
[Fixed-singleton construction](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md#constructing-the-higher-rewards)

An affirmative use of a nonstationary common sequence still requires
producing a solution with some exact pair missing, or finding a
separate equilibrium on the class of games for which every exact pair
is compulsory. The equivalence does not construct such profiles for
unrestricted higher rewards in any of the seven classes.
