# When an invading clock can repair a three-player child

Ordinary mathematics pending independent review. Fix the original reward
table and an omitted player $o$. On the residual branch below, freeing
the entire stopping law of $o$ can give equilibria of arbitrarily small
regret along approximate three-player equilibria exactly when leaving
$o$ permanently quiet already does so along a subsequence. The comparison
is quantitative and uniform over all three original clocks. In particular
it applies to entrance dates that move to infinity and to laws using
arbitrarily many such dates. The remaining whole-class question is how to
change an incumbent's law jointly with the entrant's when the child fails.

Use independent private stopping clocks on positive dates and Never.
Payoffs equal the bounded vector $r(S)$ on first exit by $S$, and zero
on perpetual play. Put $M=\max(1,\max_{S,i}|r_i(S)|)$,
$s_i=r_i(\{i\})$, $G_{io}=r_i(\{o\})-s_i$, and
$J_{io}=r_i(\{o,i\})-s_i$. A debt allows any unilateral behavioral
replacement. With the three clocks $C$ outside $o$ fixed, write
$L(C)$ for $o$'s best-reply payoff minus its payoff from Never.
With an additional clock $X$ for $o$, write $e(C,X)$ for the largest
of the four original debts. The individual punishment cap $\mu_i$ is
the infimum over rival laws of $i$'s full response cap.

Assume there is no sure Nash opening at continuation $\mu$, and assume

$$
\eta=\min_{0\le p\le1}\max_{i\ne o}(pJ_{io}-G_{io})>0 .
$$

The second test concerns only this entrant. At a strict candidate
singleton matrix some rival dislikes the entrant's singleton. On the
positive-own normalization $s_o>0$, failure of the test gives a
positive $p$ and an exact stationary equilibrium. Use hazard $p$ for
$o$ and Never for every rival. Each rival's waiting payoff is
$r_i(\{o\})$, at least its immediate Quit payoff $s_i+pJ_{io}$.
Any finite deadline interpolates between these two payoffs. The entrant
gets its own singleton, which it weakly prefers to perpetual play. The
sure-opening test and the uniform separation of small-regret rows from
a sure hazard are proved in the
[restricted-calendar theorem](../exports/FORBIDDEN_COALITIONS_AND_FIXED_TARGET_MOMENTS.md).

## Exposure against three optimizing rivals

Consider an interval of a calendar starting at any positively reached
date. Let $e_C$ bound the three incumbents' conditional debts there.
The entrant can use any clock. Let $p$ be its first hazard and $D_o,D_C$
the probabilities that it, respectively all three incumbents, survives
through the interval. Independently of the behavior after the interval,

$$
\eta\le e_C+2M D_o+4M(1-D_C).                                      \tag{1}
$$

Indeed, except with probability at most $D_o+1-D_C$, the entrant quits
alone during the interval. Each incumbent's prescription then yields
$r_i(\{o\})$. Its forced first-date Quit earns $s_i+pJ_{io}$ up to
an error $2M(1-D_C)$, by coupling with the experiment in which the
other incumbents wait on that date. Subtract the prescribed upper bound
and maximize over the three incumbents. This uses only their regrets.

In particular if $e_C\le\eta/4$ and
$\sum_{t\text{ in block}}q_o(t)\ge K=\log(8M/\eta)$, then
$D_C\le1-a$, where $a=\eta/(8M)>0$. The bound holds for genuine
responses to any prescribed individually finite entrant clock. Such
responses exist to arbitrary accuracy by choosing a horizon with
negligible entrant survival, using finite backward induction with that
exogenous clock, and controlling any unexamined tail by its survival.
This construction supplies exact subgame choices up to finite-horizon
tail error on each fixed positively reached prefix.

## A uniform bound for every entrant law

There are constants $A<\infty,\ \beta>0$ depending only on the given
table and entrant such that

$$
                         L(C)\le A e(C,X)^\beta                        \tag{2}
$$

for all triples of clocks $C$ and all independent entrant clocks $X$.
In particular, a single profitable invasion of the quiet triple gives a
lower bound for *every* repair that changes only the entrant's clock.

To prove this, let $e=e(C,X)>0$, and write $v_t,H_t$ for the entrant's
and all three rivals' survival to the start of date $t$. Conditional
debt for each player there is at most $e/(v_t H_t)$, by following the
prescription until that history. There are numbers $e_0,\gamma>0$
such that a row of conditional four-player debt at most $e_0$ has all
hazards at most $1-\gamma$. Indeed take $e_0\downarrow0$ in a
violating sequence and take limits of the head hazards and later full
caps. The original row is a Nash row at those caps in the limit,
since its loss relative to that one-stage game is bounded by conditional
full debt. A limiting sure owner's continuation can be reduced to its
punishment cap without spoiling any head comparison. This yields the
excluded sure opening.

Take $E=\min(e_0,\eta/4)$ and $k=-\gamma\log(1-a)/(K+1)>0$.
Use $0<m<1$, $h=2(1-a)^{-1}m^k<1$, with $e\le E mh$. Stop at
the first date with $v_t\le m$ or $H_t\le h$. Before that cut the
conditional four-player error is at most $E$. Split the preceding
dates greedily into whole blocks whose entrant hazard sum first reaches
$K$, followed by an incomplete block. Each whole block uses at most
$K+1$ hazard and reduces rival survival by a factor at most $1-a$
by (1). If $v_t\le m$, that prefix has used at least
$\gamma\log(1/m)$ total entrant hazard, since
$-\log(1-q)\le q/\gamma$ for $q\le1-\gamma$. Its count of whole
blocks is at least $\gamma\log(1/m)/(K+1)-1$. Hence $H_t\le h/2$.
Every finite cut therefore has $H_t\le h$ and $v_t\ge\gamma m$,
the latter by the upper hazard bound on the last date before the cut.

Every pure entrant deadline at or after this cut, including Never, has
an offer within $2Mh$ of Never because only surviving rivals can
distinguish the two choices. The original private law gives this set
mass at least $\gamma m$. Its expectation of shortfall from the best offer is at
most $e$, so $L(C)\le2Mh+e/(\gamma m)$. If the cut is infinite, the
entrant gives Never mass at least $m$, yielding $L(C)\le e/m$.
Choose $m=[e(1-a)/(2E)]^{1/(1+k)}$ at small $e$. Both bounds are
$O(e^{k/(1+k)})$. For $e=0$ use arbitrary positive upper bounds
on the error and take the limit. Bounded payoffs cover larger $e$.

Consequently, for any sequence $C_n$ of actual child profiles with
three-player maximum debt tending to zero, the two properties below
are equivalent.

1. Along a subsequence some entrant laws $X_n$ give
   $e(C_n,X_n)\to0$.
2. Along a subsequence $e(C_n,\mathrm{Never})\to0$.

Indeed the power bound makes the omitted player's quiet
debt vanish on the very subsequence in assertion 1. Its quiet clock
leaves all three literal child debts unchanged. Assertion 2 itself
gives full original approximate equilibria and a fixed uniform target.
Conversely it supplies eligible entrant laws directly. On a table
where no quiet-$o$ sequence succeeds, any full-game vanishing-regret
sequence must therefore have its *three-player* debt after deleting
$o$ bounded away from zero. Outsider admission has to alter the
incumbents' incentives, including on games with positive joining prices.

For example, the [four compulsory first quitters](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md)
give a rational table and an open family where *every* deletion from
*every* sufficiently accurate four-player profile gives some remaining
player a fixed positive gain in its literal three-player game. These
tables exclude sure openings, have positive sole-owner margins and
require a positive singleton first-exit probability for each owner at
small regret. Thus every quiet lift has regret above a fixed threshold.
Apply the bound for each of the four entrants and take the smallest
threshold. If two child prescriptions have coordinate clock laws at
total variation distances $d_1,d_2,d_3$, their child maximum debts
differ by at most $4M\sum d_i$, by independent coupling of the retained
clocks before and after each replacement. Therefore on these tables all
four deletions simultaneously stay a positive distance, in this metric,
from arbitrarily accurate equilibria of their respective child games.

The existing [product opening calculation](../revisit/WITHDRAWAL_AND_PRODUCT_OPENINGS_FOR_A_QUIET_PLAYER.md)
characterizes the largest quiet debt over good child sequences.
The [deletion comparison on all four margins](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#a-necessary-test-on-the-identities-that-can-quit-first)
already proves asymptotic optimality of Never for every owner with a
positive own level somewhere and positive margins for all four owners.
The estimate here applies to one entrant with only its own margin
specified, allows arbitrary signs of own levels, and bounds its
quiet regret independently of the chosen repair clock.
The [fixed-singleton grand-exit construction](ASTRA_CHILD_INDEX__WHEN_A_SINGLETON_MATRIX_CAN_FORCE_A_GRAND_EXIT.md)
separately excludes changing the quiet identity across dates on specific
solved completions. Neither assumption on the higher rewards is used in
(1). In (2) the absence of a sure opening is essential to the proof.
The lower bound on rival exposure in (1) can be proportional to the
entrant exposure. Applying it to a finite imposed deadline gives no
lower bound on absorption *before* the entrant's final compulsory window.
Whether some joint rearrangement of the incumbent and entrant clocks
supplies a recurrent four-actor construction on every completion is open.

The semantic endpoints inspected are
`sSup_range_quittingTerminalPayoff_update_eq_pureTime` in
[BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
The literal three-player result is
`quittingGame_exists_uniformEquilibriumPayoff_threePlayer` in
[Existence.lean](../../UniformEquilibrium/Quitting/Classification/ThreePlayer/Existence.lean).
No Lean check was run.
