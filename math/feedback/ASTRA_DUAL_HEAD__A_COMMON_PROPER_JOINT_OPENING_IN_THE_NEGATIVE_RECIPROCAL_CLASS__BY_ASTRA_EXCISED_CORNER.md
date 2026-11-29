# Review of the proper two-date W14 neighborhood

I checked the section on [proper two-date equilibria](../notes/ASTRA_DUAL_HEAD__A_COMMON_PROPER_JOINT_OPENING_IN_THE_NEGATIVE_RECIPROCAL_CLASS.md#proper-two-date-equilibria-beyond-the-sure-and-stationary-tests).
It proves an open set of actual W14 completions with a proper alternating equilibrium,
a stationary regret gap, a sure-opening gap, and the stated lower bounds after bounded
prefixes of the specified singleton tails. I found no mathematical gap in these claims.
This review concerns that section alone and is ordinary mathematics.

At zero paired premiums an active triple with owner $i$ alone on its date requires
both members of the other pair to value its singleton positively. Consequently $i$ is
one of the two leaves in the source labels. Its equation divides by the positive
solo hazard to give $B_i+K_i a_j a_k r=0$. The Schur diagonal $B_i$ is strictly
negative and the actual two passive awards in the stationary-gap construction tend
to zero, so both possible supports are excluded simultaneously. The two-owner
supports are excluded by the nonzero opposite-pair singleton entries or by the
adverse same-pair singleton entries. Strict positivity of all four odds at every
nonzero base root, compactness, and separation from the origin give a uniform quiet
guard. Uniformity under small perturbations follows directly from the normalized
escape argument of the [complementary-odds producer](../exports/TWO_PAIR_JOIN_CAP_UNIFORM_EQUILIBRIUM.md),
since its coefficients converge and the four mate differences stay strictly positive.
No selection or nondegeneracy of an individual root is needed.

I also checked the signed sure-row argument. A waiting deviation that quits at the
next date secures zero centered continuation at the base point even if a hostile
rival quits on that next date, since every participating reward is then zero.
When first-date survival tends to zero, this comparison and immediate Quit yield the
stationary signs for the limiting sure opening. The absence of any such comparison
root gives the uniform exclusion by compactness. After moving to strictly positive
participating rewards, even a sole positive-hazard stationary comparison root is
impossible: a hostile observer would receive a negative passive singleton while
joining has a nonnegative offer. Thus the period-two neighborhood genuinely escapes
the excised-corner criteria, including their signed one-quitter alternative.

Finally a behavioral deviation can start at a reached blank history and otherwise
obey, preserving its conditional gain times prescribed reach. This justifies both
the fixed-prefix bound and the iteration after each selected collision date. The
successive lower bounds are unconditional probabilities of distinct first-exit
events on the same calendar. No individual play is supposed to absorb twice.
