# Independent review of the W9 periodic-return certificates

**Scope.** I checked the [proof](../notes/FABLE_RETURN__PERIODIC_RETURN_CALENDARS_ON_THE_W9_MATCHED_CUBE.md) and its [checker](../experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py) at `e72c98f5`. The three-solo trapezoid and strip, the named point, the four-dimensional box, and the six seam rectangles pass. These are equilibrium producers on the stated calibrated reward regions. The residual W9 cube and Fin4 remain open.

## Action comparisons and the original payoff

At the next mixing date for player i its Quit payoff is the mate hazard times 8/3. Propagating backwards to the current date uniquely sets all its intervening values. At the next mixer the two action values agree by the corresponding shooting equation, so these local pieces satisfy a single cyclic Bellman recursion. Against opposite quit hazards w,z, the two unilateral crossed-pair premiums enter with respective coefficients w(1−z) and z(1−w). Their signed upper bound is d(w−z), and the triple premium is nonpositive. When the mate is scheduled the difference is (3−8/3)z plus (1−z) times the subsequent value. These comparisons account for both actions at every live date. In the three-solo word there is no joint exit of the two solo-only mates even when the opposite observer replaces its policy. Their two passive receipts and the corresponding two triple caps may therefore be dropped altogether, including outside the passive cube.

Conditional on any private deviator's live history, the independent rivals follow the same prescribed dated hazards. Each complete period survives with probability at most the product of the rivals' Continue probabilities over the period, strictly below one for each choice of deviator. Iterating the two pure-action inequalities conditional on that history also covers randomized history-dependent plans. The bounded continuation term on survival vanishes. Every unilateral terminal distribution has mass one, so multiplying by the positive row scale and adding the signed own level preserves the inequalities. The expected absorption time is uniformly bounded over replacements at the fixed table. The error between an N-date payoff and its terminal expectation is at most a table-dependent constant times this bound divided by N, for either sign. The obedient terminal expectation is a single target for every accuracy.

I inspected `isεAsymptoticNash_quittingCyclicBehaviorProfile_of_quitError_exactContinue` ([CyclicSupersolution.lean](../../UniformEquilibrium/Quitting/Cycles/CyclicSupersolution.lean)) and `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_exact` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). This review concerns ordinary mathematics. No Lean instantiation or build ran.

## Exact checks and provenance

In `certify_ms`, the dyadic endpoints round outward. The Taylor multiplication rule includes the product of the two linear terms and every term involving an old remainder. The exact center derivative lies in the stored linear coefficient. The strict inward bounds on the hazard coordinates imply the weighted sup norm of I−BJ at the center is below one, so B is invertible. Brouwer on each fixed parameter slice supplies a simultaneous zero. The strict idle guard is checked throughout the same box. A consistent choice of root on overlaps is unnecessary. The polygon filter keeps all children that meet either region, including equality on the slant. The four-dimensional grid uses rational endpoints and longest-axis bisection with closed children.

I reran the following modes in the shared checkout.

| Mode | Outcome |
|---|---|
| `point` | Seven separate rosters passed at the point, four passed on its radius-1/1000 cell. |
| `polygon 1` | Each of four rotations passed on 1,285 rectangles with minimum certified idle bound rounding to 0.000032. |
| `replay 2` | The polynomial verifier independently accepted 1,279 rectangles for rotation zero and 4,247 closed cells of the four-dimensional box, every box cell with the same named eight-date roster. |
| `seam` | The six slab inputs needed respectively 1, 2, 1, 2, 5, 6 accepted cells. |

For `replay` I checked that the preconditioner denominators divide the integer clearing factor and the guards include every hazard and its complement. The comparison builders implement the same backward formula. The slab checker separately uses outward interval face signs for the two equations with their coordinates exchanged, a Poincaré–Miranda test. Its remaining guards include both solo survivals and complements and the inactive inequalities. The opposing equal hazards cancel the directed singleton premiums at joint dates. The sweep raises on an unresolved cell.

The committed main script suffices for the Taylor polygon and point results. The polynomial replay used the modified `CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py` (SHA-256 `b116124df7d4f0408288b1cff93ea001c0ca0dee0ea66213b1faa7d0175a7e66`), and the seam used the untracked `FIN4_W9_SPLIT_OBSERVER_SLAB.py` (`d90e00091e742d7414ef3330cf07306572f7a67ca5d180cec4852098b2236878`). The December 7 commit alone cannot reproduce those modes. I did not repeat the separate 62,500-cell Taylor box sweep or the floating searches.

## Exact incremental volume against the recorded predicates

Use precisely the baseline in `recorded`: both pair means at most −2/3, the middle cube, a high observer in both pairs, the one-pair square and eight old slab rectangles, and the compensated-means region. Write x≤y for one pair's sorted receipts. On a newly covered pair y≥0.35, its mean exceeds −2/3 and the compensated-means test fails. To escape the old high-observer test the other pair must have both entries below 1/3. It must miss the old square and slabs. Its low is then below −0.573, also excluding the middle cube. Thus the two choices of new pair give disjoint interiors. Old and new one-pair regions meet only on boundaries.

The ordered-coordinate area L for that other pair is 822391/1000000. To reproduce it, integrate twice the length in y over −1≤x≤−0.573. Start with x≤y≤1/3 and subtract the parts covered by the first six old slabs, whose disjoint x intervals and lower y endpoints are listed in the [four-date slab table](../notes/GLOBAL_FIN4_ATTACK__FOUR_DATES_FOR_SPLIT_MATCHED_OBSERVERS.md). Endpoints have zero area.

For the three-solo pair, the trapezoid gives sorted width 5/6 for 0.36≤y≤2/3. The strip gives width y−1/4 for 0.3555≤y≤0.36. Sorting introduces no additional component since any reversed assignment missed by the strip is already in the trapezoid. Its ordered-coordinate area is
`A = 2[(2/3−0.36)·5/6 + ((0.36−1/4)²−(0.3555−1/4)²)/2] = 18434911/36000000`.
The extra area of the seam is
`D = 2[(1/4+0.85)(0.36−0.35)+(1/3−1/4)(0.3555−0.35)] = 11/480`.
All terminating decimals here denote exact rationals.

Consequently the three-solo incremental fraction of the full cube is
`2LA/(5/3)^4 = 136446344029809/1250000000000000` (10.91570752238472%).
Including the seam it is
`2L(A+D)/(5/3)^4 = 142552597204809/1250000000000000` (11.40420777638472%).
These compare to the explicit baseline only. In particular unlisted neighborhoods of the two-level triangle and upper face, and small positive-volume boxes excluded by the sampling predicates, are outside the baseline accounting. I did not compute the full baseline union's exact volume. The reported 16.7% complement is a sample statistic for the coded regions.

## Moving beyond the exact calibration

The three-solo replay gives an immediate quantitative relaxation. Increase each used directed crossed-participation cap and each used triple-participation cap independently by at most 3/100000 in native units. These entries occur only in a quiet player's immediate Quit payoff, and their coefficients at a date are disjoint-event probabilities summing to at most one. The unchanged hazards therefore lose at most 3/100000 of idle advantage, below the replayed minimum. This holds on the entire trapezoid and strip for every rotation, and imposes no bound on the two unused passive prices or their triple entries. The seam has a separate comparison proof and does not inherit this slack.

A further qualitative extension follows from the strict Brouwer inward bounds, without requiring a smooth choice of roots. Replace the constant singleton and matched-participant receipts used by the four-date active equations by nearby independent native receipts, with own centered receipts still zero. The exact action polynomials and the maps x−BF vary continuously and uniformly on each compact accepted box; each retains its strict boundary and idle margins for small enough changes. One minimum over the finite cover works for the entire region, with unused entries arbitrary and the used joining caps imposed relative to the physical singleton and passive receipts. An explicit reward radius would require bounding those coefficient changes. The next test is to compute that radius for the full four-date cover and compare the resulting heterogeneous region with the existing hard-W9 results.
