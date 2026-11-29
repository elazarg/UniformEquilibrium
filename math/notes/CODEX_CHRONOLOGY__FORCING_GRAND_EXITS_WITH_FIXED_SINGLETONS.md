# Forcing a grand exit while preserving all singleton rewards

**Status.** Ordinary mathematics, unreviewed. Each of the 21 strict census classes has integer singleton data and a higher-reward completion for which every sufficiently accurate terminal equilibrium assigns a positive probability to a grand first exit on one date. This excludes class-wide constructions in which at most three players can quit together. It leaves existence for arbitrary higher rewards open.

Fix any four-player singleton table with some positive own singleton for which the centered matrix is nondegenerate in the complementarity sense ($R_0$), has minimum-map degree one, and has no continuous singleton path. The construction in [the fixed-singleton collision characterization](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) supplies a completion on these exact singleton rewards and constants $a,c>0$ such that every independent private profile with maximum terminal regret at most $a$ has a date with first exit of size at least two with probability at least $c$. The [strict census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) supplies examples in every class after choosing positive own rewards.

## Raising the compulsory coalition size

Suppose such a bound holds for size at least $k$, where $k=2$ or $k=3$. Take an absolute bound $B\ge1$ on all original rewards. Replace every participating reward on coalitions of size at least $k+1$ by $R>B$. Keep all passive rewards. Let $p$ denote the new profile's total prescribed probability of first exit of size at least $k+1$ and $e$ its maximum terminal regret. In the old table every deviation payoff is weakly lower and the prescription loses at most $(R+B)p$. If $e+(R+B)p\le a$, some specified date and specified set of $k$ players have probability at least $b=c/\binom{4}{k}$ of jointly quitting there on first exit. The union bound proves this even when further players quit on that date.

An outsider can follow the prescription up to that date and quit there on survival. The event that the date is reached and the specified players quit still has probability at least $b$, by independence. This deviation pays at least $Rb-B$ in expectation, while the prescription pays at most $B+Rp$. Choose $R$ so that $Rb>2B+a$. Then for every $e\le a/2$ one has
\[
 p\ge d=\min\left\{\frac{a}{2(R+B)},\ b-\frac{2B+a/2}{R}\right\}>0.
\]

For completeness put $m=k+1$ and $\eta=d/2$. If every date has unconditional probability at most $\delta$ of a first exit of size at least $m$, then at each date reached with probability at least $\eta$ the $m$th largest conditional hazard is at most $(\delta/\eta)^{1/m}$. Indeed the largest $m$ hazards have product at most $\delta/\eta$. For each possible subset of $m$ players its hazard product is bounded by this small hazard times the largest hazard, since $m\ge2$. The latter hazard is at most the conditional exit probability. Summing the union bound over dates gives
\[
 p\le \binom4m(\delta/\eta)^{1/m}+\eta,
\]
since all dates reached with probability less than $\eta$ form a tail. Choosing a positive $\delta$ with right side less than $d$ proves the asserted same-date property.

Apply the increase twice. At the final stage everyone quitting immediately is itself an exact equilibrium for terminal payoffs and yields a uniform-equilibrium payoff, since withdrawal pays at most the previous reward bound and the three other players still exit. Thus these completions have actual equilibrium targets. Only the necessity of allowing grand exits is inferred for a proposed class-wide method. The question for witness 5 is whether a construction allowing unrestricted collision dates works at all intermediate reward scales.
