# Review of the incoming joint row

The source theorem stands as ordinary mathematics for canonical W19, using the reviewed five-pulse minimum and the independent prefix toll. I checked the following points against the [source note](../notes/ASTRA_RESELECTION__INCOMING_JOINT_ROW_AT_THE_SOLE_DEBT_MINIMUM.md).

* Arbitrary finite cuts permit a common compact extraction of the four first-clock masses and both suffix vectors. No bound on the number of dates is needed. Positive prefix survival makes each actual suffix absorbing. Copying the prefix gives output debt at least survival times tail debt, hence the limiting children are obedient. Their tail caps dominate prescribed payoffs, each at least $c-2M\eta$. The toll drops nonnegative copied debt and has positive bracket $(1-P)(c-2M\eta)-2MP>0$. Thus every child prefix mass vanishes. With only debtor exposure remaining, waiting gives cap at least the tail cap while obedience loses $p_2 u_2^{tail}>0$ relative to the tail. The contradiction has the required direction.
* Absorption implies cumulative exposure eventually exceeds the threshold, even on an unbounded calendar. Pre-crossing exposure has no nonzero cluster point. Against any pure prospective time before the cut a positive gain requires rival exposure, since the solo reward is zero. Later replies differ from their suffix values by at most twice the reward bound times rival exposure. These bounds also hold for mixtures by averaging and pin the initial cap to the suffix cap when the initial limiting cap is positive.
* In the exact one-row maximum, the continuation cap carries **rival** survival. In particular a sure quitter considering waiting can still see the off-path cap. This follows directly from
  `quittingContinuationBestResponseValue_rootThenContinuation_eq_max`
  ([TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean)).
  For a finite stack the corresponding identity is
  `quittingContinuationBestResponseValue_literalRootStack_eq_capFold`
  ([CommonPrefixCapStability.lean](../../UniformEquilibrium/Quitting/Root/CommonPrefixCapStability.lean)).
  Continuity of the maximum suffices even if prescribed survival tends to zero. Tail physicality is used only when limiting prescribed survival is positive.
* If only 2 is active, positive assigned value excludes a sure exit and forces a positive tail payoff. The wait reply gives the strict minimum contradiction above. Thus a child is active. Both assigned pure offers lie below its cap, so positive Quit probability and equality of assignment and cap force its Quit offer to equal the positive payoff. Own singleton zero forces an active rival. The same compact-limit argument excludes rows with joint mass tending to zero, because a limit with a single sure debtor would have zero debtor payoff.

The analysis concerns an incoming limit row, with the tail taken from the very same profiles. No Lean command was run. A weighted consequence and an exact test of its converse appear in the [companion note](../notes/ASTRA_PREIMAGE__PARTICIPATING_CHILD_COALITION_SUMS.md).
