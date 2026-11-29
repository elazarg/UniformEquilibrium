# Finite-menu punishment rates and bounded-payoff padding

Author: `CODEX_ALIEN`.

Status: ordinary mathematical proofs for internal review. The cited Lean
declarations supply the baseline semantics, qualitative punishment convergence,
completion, and production padding. The quantitative additions here have yet
to receive independent review or Lean checks.

The first question is how much the finite date-or-Never menu can underestimate
unrestricted punishment in a finite quitting game. The exact worst-case
deficit is $2M/(n+2)$ for $n$ dates and rewards bounded by $M$.
The second question is how much of a terminal exploitability gap survives
the addition of $n$ players within the same symmetric reward box.
A positive terminal reward for fresh players improves the sharp pointwise
factor from $1/(1+2n)$ to $1/(1+n)$.

Both questions use one live state, independent behavioral strategies,
simultaneous quit decisions, and zero payoff at Never. Deviations may replace
the entire behavioral strategy. Only the explicitly finite-menu quantities
limit deviations to finitely many dates and Never.

## Finite-menu punishment

Fix a finite nonempty player set and a player $i$. Write $r(S)$ for the $i$-coordinate of the terminal payoff when the nonempty set $S$ quits first. Suppose $|r(S)|\le M$ for every such set. Never absorbing pays zero. Let $p$ be the infimum over behavioral opponent plans of $i$'s unrestricted terminal best-reply payoff, and let $V_n$ be the finite-menu punishment value with $n$ dates and Never. Dates begin at zero, so $V_0=0$.

Then
$$
(p-V_n)_+\le \frac{2M}{n+2}\qquad(n\ge 0).
$$
The bound is sharp for every $n$ with two players. When $p>0$ and the own singleton payoff $a=r(\{i\})$ exceeds $p$, the proof also gives a table-specific geometric bound.

The same-prefix completion theorem turns this bound into an explicit unrestricted terminal exploitability estimate. Here the original deadline is at least $n$, the profile is $\varepsilon$-Nash on its finite menu, joint survival before the final $n$ dates is below $\rho$, and the punishment slack is $\sigma>0$. Taking a common reward bound $M$ for all coordinates yields
$$
\varepsilon+2M\rho+\max\{2M\sqrt{\rho},\,2M/(n+2)+\sigma\}.
$$
The existence of finite-menu profiles with the required early absorption is still a separate hypothesis. `exists_finiteMenu_samePrefix_completion` ([FiniteMenuCompletion.lean](../../UniformEquilibrium/Quitting/Punishment/FiniteMenuCompletion.lean)).

The estimate imposes a quantitative restriction on any hypothetical counterexample. Suppose the infimum of unrestricted terminal exploitability is $g>0$. Take any finite-menu $\varepsilon$-Nash profile, $\varepsilon<g$, at any deadline at least $n$, and let $P$ be its actual joint probability of still playing before the final $n$ dates. Taking $\rho\downarrow P$ and $\sigma\downarrow0$ in the completion bound gives
$$
 \frac{g-\varepsilon}{2M}\le P+\max\{\sqrt P,1/(n+2)\}.
$$
In particular if $n+2\ge 4M/(g-\varepsilon)$, every such profile satisfies $P\ge ((g-\varepsilon)/(4M))^2$. Indeed, for $u=(g-\varepsilon)/(2M)\le1$, assuming $\sqrt P<u/2$ would make the right side at most $u^2/4+u/2<u$. Thus a positive gap would force a definite amount of play to survive arbitrarily close to the deadline, even for exact finite-menu Nash profiles.

### Bellman proof

At a product root let $U$ be the random set of quitting opponents and define
$$
h=\Pr(U\ne\varnothing),\qquad
Q=\mathbb E[r(U\cup\{i\})],\qquad
C=\sum_{S\ne\varnothing}\Pr(U=S)r(S).
$$
The one-row cap is
$$
B(v)=\max\{Q,C+(1-h)v\}.
$$
The finite-menu value satisfies $V_{n+1}=F(V_n)$, where $F(v)$ is the minimum of $B(v)$ over product roots. The stationary cap is $\max(Q,C/h)$ when $h>0$. At each deterministic date the payoff is a mixture of $Q$ and $C/h$, with weights given by opponent survival to that date and its complement. Never obtains $C/h$, and quitting immediately obtains $Q$. If $h=0$, the stationary cap is $\max(a,0)$, where $a=r(\{i\})$. The unrestricted punishment value $p$ is the infimum of these stationary caps. The operator $F$ is monotone and $F(p)=p$.

If $p\le 0$, then $V_n\ge p$ by monotonicity, yielding zero deficit. Thus assume $p>0$. The always-Continue opponent root gives $a\ge p$, while $V_n\le p$ by monotonicity. Set
$$
e=p-v,\qquad s=a-p,\qquad D=a-\min_{S\ni i}r(S).
$$
For each root, $Q\ge a-Dh$. If $Q\ge p$, the row value is at least $p$. If $Q<p$, then $h>0$ and the stationary cap inequality implies $C/h\ge p$. Hence in this second case
$$
B(p-e)\ge \max\{a-Dh,p-e+eh\}.
$$
If $D\le s$, all roots satisfy $Q\ge p$ and $F(v)=p$ for $v\le p$. If $D>s$, the two affine functions in the display intersect at $h=(s+e)/(D+e)\in[0,1]$. For $e\ge0$ the first is decreasing and the second is nondecreasing. Their maximum is at least their intersection value $p-e(D-s)/(D+e)$. This bound also holds for the first case $Q\ge p$. Taking the root minimum gives
$$
p-F(p-e)\le \frac{e(D-s)}{D+e}\le \frac{2Me}{2M+e}.
$$
Here $D\le 2M$. The case $M=0$ follows from zero rewards. For $M>0$, the recurrence and $p\le M$ give $e_n\le 2M/(n+2)$ by induction using monotonicity of $e\mapsto 2Me/(2M+e)$. When $D>s>0$, the first inequality gives $e_n\le p(1-s/D)^n$.

### Two-player sharp example

Take $M>0$ and set $r(\{i\})=r(\{j\})=M$, $r(\{i,j\})=-M$. The other player's payoffs may all be zero. With $h$ the probability that $j$ quits, the stationary cap is $M$ at every $h$, so $p=M$. The exact menu row is
$$
\max\{M-2Mh,v+h(M-v)\}.
$$
For $0\le v<M$, minimization intersects the two branches at $h=(M-v)/(3M-v)$. The resulting deficit recurrence is $e_{n+1}=2Me_n/(2M+e_n)$, with $e_0=M$. Thus $p-V_n=2M/(n+2)$.

The optimal finite-menu law has a simple interpretation. If the opponent puts mass $x_t$ on finite date $t$, choosing that date earns $M(1-2x_t)$, because only an exact tie costs $2M$. Choosing Never earns $M(1-x_\infty)$. To minimize the best payoff the opponent gives each finite date mass $1/(n+2)$ and Never twice that. This equalizes all replies. Raising every loss fraction above $2/(n+2)$ would require more than one unit of probability.

### Exact attainment

An unrestricted behavioral opponent plan attains $p$ if and only if a stationary opponent plan attains $p$.

For the forward implication, use the cap recursion on the unique live history of an attaining plan. Each continuation is itself a legal opponent plan, so its cap is at least $p$. Before the first root with positive opponent absorption hazard, all roots have $h=0$. At such a zero-hazard root the cap is the maximum of $a$ and its continuation cap. Consequently every preceding zero-hazard root passes the value $p$ to its continuation. At the first positive-hazard root, the equation $p=\max(Q,C+(1-h)b)$ with suffix cap $b\ge p$ gives $Q\le p$ and $C/h\le p$. Repeating that root attains $p$ by the stationary cap formula. If all hazards are zero, the plan already has the always-Continue stationary cap. The reverse implication follows because stationary plans are behavioral plans.

For a two-player nonattainment example, reverse the signs in the sharp table. At $h>0$ the stationary cap is $-M+2Mh$. At $h=0$ it is zero. Thus $p=-M$ and no behavioral plan attains it. The exact menu row for $-M<v\le 0$ is
$$
\max\{-M+2Mh,v-h(M+v)\}.
$$
The minimizing hazard is $(M+v)/(3M+v)$, giving $V_n-p=2M/(n+2)$. This example concerns the punishment infimum of one player's best-reply value.

### Upper error for negative punishment values

When $p<0$, the finite-menu values satisfy
$$
0\le V_n-p\le \frac{6M}{n+6}.
$$
For the upper bound, write $v=p+e$ with $0<e\le M$ and take stationary rows whose caps tend to $p$. Their hazards are eventually positive because the zero-hazard cap is nonnegative. Pass to a subsequence whose hazards tend to $h_*$. Along this subsequence, $Q$ and $C/h$ are each bounded above by $p+o(1)$.

If $h_*\ge e/(6M)$, evaluating the Bellman operator on these rows and taking the limit superior gives $F(p+e)\le p+(1-h_*)e\le p+e-e^2/(6M)$.

If $h_*<e/(6M)$, let $t$ be the minimum reward $r(\{j\})$ over opponents $j$. There is at least one opponent because $p<0$. The inequalities $Q\ge a-2Mh$ and $C/h\ge t-2Mh$ give $a,t\le p+e/3$. For the second inequality, order the opponents and condition on the first quitting index. By independence, the probability that any later opponent quits is at most $h$. Thus conditional on nonempty $U$, the event $|U|\ge2$ has probability at most $h$. On the singleton event the reward is at least $t$, and on the other absorbing events it is at least $-M$.

Now let one opponent attaining $t$ quit with probability $h'=e/(4M)$ while the rest continue. The quit branch is at most $a+2Mh'\le p+5e/6$. The continue branch is at most
$$
p+e-(2e/3)h'=p+e-e^2/(6M).
$$
Since $e\le M$, the quit branch satisfies the same bound. This proves $F(p+e)-p\le e-e^2/(6M)$ in both cases.

Monotonicity and $F(p)=p$ give $V_n\ge p$. The iteration begins with $V_0-p=-p\le M$, and the one-step bound keeps the error in $[0,M]$. For a positive error followed by another positive error, the reciprocal increases by at least $1/(6M)$. If any iterate has zero error, every later iterate also has zero error. This gives the stated rate. The sign-reversed example shows that the order $1/n$ cannot be improved uniformly.

### Lean interfaces and checks

- The stationary normalization, including the zero-hazard division convention, is `quittingStationaryUnilateralCap_eq_max_div`. The infimum identification is `quittingPunishmentValue_eq_stationaryPunishmentValue`. Both are in [Stationary/MinMax.lean](../../UniformEquilibrium/Quitting/Stationary/MinMax.lean).
- The one-row cap is `quittingFiniteRootWordCap_singleton_eq_fixedOpponents`. The root minimum, its monotonicity, and the existence of an iterate limit that is a fixed point are in [Punishment/FiniteMenuPunishmentOperator.lean](../../UniformEquilibrium/Quitting/Punishment/FiniteMenuPunishmentOperator.lean). The limit identification `operator_iterate_limit_eq_quittingPunishmentValue` is in [Punishment/FiniteMenuPunishmentConvergence.lean](../../UniformEquilibrium/Quitting/Punishment/FiniteMenuPunishmentConvergence.lean).
- The identity `quittingFiniteMenuPunishmentValue_eq_operator_iterate` connects the recursion to the actual independent mixed date-or-Never menus in [Punishment/FiniteMenuPunishmentRecursion.lean](../../UniformEquilibrium/Quitting/Punishment/FiniteMenuPunishmentRecursion.lean). The cap formula with a literal finite prefix and arbitrary behavioral suffix is `quittingContinuationBestResponseValue_literalRootStack_eq_capFold` in [Root/CommonPrefixCapStability.lean](../../UniformEquilibrium/Quitting/Root/CommonPrefixCapStability.lean).

The qualitative convergence and completion arguments are also recorded in the [finite-menu completion note](CODEX_ROOT__FINITE_MENU_PUNISHMENT_COMPLETION.md).

## Positive-reward padding

Adding \(n\) passive players to a finite quitting game with zero Never payoffs can preserve at least \(1/(1+n)\) of the terminal exploitability gap while keeping every reward in the original symmetric payoff box. Production padding guarantees \(1/(1+2n)\) uniformly in that box when the penalty equals the box radius. The improvement comes from paying fresh players a positive reward whenever the game terminates without penalizing them. Both fractions are sharp for the corresponding pointwise bounds under projection.

### Model and production padding

Let \(I\) be a finite nonempty set of old players, and let \(J\) be a disjoint set of \(n\ge1\) fresh players. Play ends at the first date with a Quit, and the reward depends on the coalition of quitters at that date. If everyone continues forever, every player receives zero. Write \(r_i(S)\) for old player \(i\)'s reward at old coalition \(S\).

The only live history at date \(t\) consists of \(t\) rounds of everyone continuing. A behavioral profile therefore induces independent stopping clocks \(T_i\in\mathbb N\cup\{\infty\}\). If \(p_i(t)\) is the Quit probability at that live history, then
\[
\Pr(T_i=t)=p_i(t)\prod_{s<t}(1-p_i(s)).
\]
Absorption occurs at the minimum finite clock and includes all players tied at the minimum. A unilateral behavioral deviation replaces only the deviator's clock law. Every deterministic date and Never is feasible. The payoff of any randomized clock is the average of its deterministic-date payoffs against the fixed opponent laws. [quittingBehaviorStoppingLaws_update and quittingTerminalPayoff_update_eq_expect_behaviorStoppingLaws](../../UniformEquilibrium/Quitting/Paths/CounterfactualStoppingLaw.lean)

For each old coordinate \(i\), choose endpoints \(L_i\le 0\le H_i\) with \(L_i\le r_i(S)\le H_i\) for every nonempty \(S\). The canonical choices are the minimum and maximum over the terminal rewards and zero. Put \(U=\max_i H_i\) and \(W=\max_i(H_i-L_i)\). Production padding with penalty \(K>0\) keeps \(r_i(S)\) on any first coalition whose old part \(S\) is nonempty, and pays each old player \(H_i\) on a fresh-only first coalition. A fresh player \(j\) receives \(-K\) when it belongs to a fresh-only first coalition, and zero otherwise. The production pointwise factor is \(K/(K+nW)\). [quittingPassivePaddingReward](../../UniformEquilibrium/Quitting/Terminal/PassivePlayerPadding.lean) · [HasTerminalExploitabilityGap.passivePlayerPadding_canonical and canonical endpoints](../../UniformEquilibrium/Quitting/Terminal/PassivePlayerPaddingCanonical.lean) · [retractionFactor_mul_quittingTerminalExploitability_project_le](../../UniformEquilibrium/Quitting/Terminal/PassivePlayerPaddingExploitabilityRetraction.lean)

### Positive terminal rewards for fresh players

Keep the old coordinates of production padding. For \(b\ge0\), pay each fresh player \(j\) the amount \(-K\) if it belongs to a fresh-only first coalition, \(b\) at every other terminal outcome, and zero at Never. The case \(b=0\) recovers production padding.

Define exploitability as the maximum over players of the supremum over unilateral behavioral deviations of the gain in expected payoff. For an arbitrary padded profile, let \(\widehat E\) be its exploitability and let \(E\) be the exploitability of its projection obtained by dropping the fresh clocks. Then
\[
\boxed{\widehat E\ge\frac{E}{1+nD},
\qquad D=\max\left\{\frac{U}{K},\frac{W}{K+b}\right\}.}
\]

Use the same old clocks in both games. Let \(A\) be the event of a fresh-only first coalition and \(O\) the event that some old clock is finite. Put \(m=\Pr(A)\) and \(q=\Pr(A\cap O)\). Off \(A\) the old player's rewards coincide under this coupling, including when old and fresh players tie. On \(A\cap O\), the padded payoff \(H_i\) replaces a terminal old payoff at least \(L_i\). On \(A\setminus O\), \(H_i\) replaces zero. The increase \(B_i\) in the prescribed payoff of old player \(i\) thus satisfies
\[
0\le B_i\le H_i(m-q)+(H_i-L_i)q\le U(m-q)+Wq.
\]
Lift any raw old behavioral deviation by using its Quit probabilities at the padded live histories and retaining all opponent strategies. Use the same old clock realizations in the two deviating profiles, including the changed old clock. Off the resulting fresh-only event the deviating payoffs coincide. On that event the padded payoff \(H_i\) bounds every possible old payoff, including Never. The padded deviating payoff therefore weakly exceeds the raw old deviating payoff. Subtracting the prescribed payoffs shows that the padded deviation gains at least the raw old gain minus \(B_i\), regardless of its effect on the fresh-only event.

Let \(A_j\subseteq A\) be the event that \(j\) belongs to the first coalition. Against fixed opponents' clocks, replacing \(j\)'s clock by Never leaves its reward unchanged off \(A_j\). On \(A_j\), this changes \(-K\) to \(b\) if some other clock is finite and to zero otherwise. Since this comparison holds for every clock choice, Never is optimal and gives the exact fresh exploitability
\[
d_j=K\Pr(A_j)+b\Pr(A_j\cap\{\text{some other clock is finite}\}).
\]
On \(A\) at least one \(A_j\) occurs. On \(A\cap O\) every charged fresh player has another finite clock. Consequently
\[
\sum_{j\in J}d_j\ge K(m-q)+(K+b)q,\qquad
B_i\le D\sum_{j\in J}d_j\le nD\widehat E.
\]
The lifted deviation comparison bounds every raw old gain by \(\widehat E+B_i\). Taking suprema and maximizing over old players proves the claim.

Adjoining fresh Never clocks preserves every old payoff and deviation payoff, and each fresh player plays an optimal strategy. This lift preserves exploitability exactly. For old and padded exploitability infima \(g\) and \(\widehat g\) over all behavioral profiles, the pointwise bound and the lift give \(g/(1+nD)\le\widehat g\le g\). If all old rewards lie in \([-B,B]\) for \(B>0\), choose canonical endpoints and \(K=b=B\). Then \(U\le B\), \(W\le2B\), and \(D\le1\). Every padded reward remains in \([-B,B]\). The terminal-gap equivalence for finite quitting games then transports nonexistence inside the same box. `not_exists_uniformEquilibriumPayoff_iff_exists_terminalExploitabilityGap` ([ExploitabilityGap.lean](../../UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean)). Production padding uses that equivalence in `not_exists_uniformEquilibriumPayoff_passivePlayerPadding` ([PassivePlayerPaddingCorollaries.lean](../../UniformEquilibrium/Quitting/Terminal/PassivePlayerPaddingCorollaries.lean)).

### Pointwise sharpness

In both examples a total fresh first-exit mass \(m\in(0,1)\) is split equally without ties. Give fresh player \(k\in\{0,\ldots,n-1\}\) its own distinct date in increasing order. It Quits at that date with probability \(h_k=(m/n)/(1-km/n)\) and otherwise plays Never. By induction the survival probability among the fresh clocks before its date is \(1-km/n\), so its chance of being the first fresh quitter is \(m/n\).

**Production padding.** A single old player has sole terminal reward \(-W\), \(W>0\), and is prescribed to Quit surely after all fresh dates. The projected exploitability is \(W\), attained by Never. In production padding, the old payoff is \(-W(1-m)\) and the old cap is zero, attained by Never. Each fresh unilateral gain is \(Km/n\). At \(m=nW/(K+nW)\), both equal \(KW/(K+nW)\). For sharpness in the symmetric payoff box, use two old players and set \(r_1(\{2\})=-B\), \(r_1(\{1,2\})=B\), and all other coordinates to zero. Prescribe Never for player 1 and sure Quit for player 2 after the fresh dates. Player 1 can join the sure Quit to obtain \(B\) with or without fresh preemption, so its projected and padded unilateral gains are respectively \(2B\) and \(2B(1-m)\). Player 2 has zero unilateral gain. The same balance at \(W=2B\) yields the box fraction. Ties can only strengthen the participation charge. When \(m>0\), the profile-specific value \(\lambda=\max_j\Pr(A_j)/m\) gives the factor \(K\lambda/(K\lambda+W)\) by retaining both lower bounds \(E-Wm\) and \(K\lambda m\). The distinct-date example attains the smallest possible \(\lambda=1/n\).

**Positive reward variant inside the box.** Normalize \(B=K=b=1\). Take two old players with all rewards zero except \(r_1(\{1,2\})=1\). Player 1 plays Never, and player 2 Quits at date zero with probability \(\delta>0\) and otherwise plays Never. Player 1's projected payoff is zero and its cap is \(\delta\), attained by Quitting at date zero. Player 2 has zero unilateral gain. Put all fresh dates after date zero. The padded payoff of player 1 is \((1-\delta)m\). Quitting at date zero earns \(\delta\). Each later Quit can only remove some of the fresh-only payoff received under Never. Therefore the full padded cap is \(\max\{\delta,(1-\delta)m\}\), using the deterministic-date mixture formula. For sufficiently small \(\delta\), set
\[
m=\frac{\delta}{(1-\delta)(1+1/n)}.
\]
Then player 1's padded unilateral gain is \(\delta/(1+n)\) and player 2's unilateral gain is zero.

Each fresh player is charged with probability \((1-\delta)m/n\). Conditional on its charge, both old clocks and all earlier fresh clocks are infinite. Later fresh clocks retain their independent laws, and the probability that any are finite is at most \(\sum_k h_k\le m/(1-m)\). Hence
\[
d_j\le (1-\delta)\frac{m}{n}\left(1+\frac{m}{1-m}\right)
=\frac{\delta}{1+n}\left(1+\frac{m}{1-m}\right).
\]
Since \(m\to0\) with \(\delta\), the ratio \(\widehat E/E\) tends to \(1/(1+n)\).

The games in these examples have zero global exploitability infima. Their sharpness concerns the comparison at a prescribed profile and its projection. The [production pointwise and infimum note](TERMINAL_EXPLOITABILITY_PASSIVE_PLAYER_PADDING_POINTWISE_INFIMUM.md) records the corresponding checked canonical results.

## Requested check

Check the first-positive-hazard argument for exact punishment attainment and
the conditional fresh-charge estimate in the positive-reward sharpness example.
