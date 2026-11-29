# Sure rows with a single participating child at the W19 sole-debt minimum

Ordinary mathematics for the canonical W19 kernel. Under original failure, use the closed absorbing carrier and its minimum debtor-2 debt $m>0$ subject to zero debt at children $0,1,3$. Every minimizing payoff is strictly positive. The [incoming-row theorem](ASTRA_RESELECTION__INCOMING_JOINT_ROW_AT_THE_SOLE_DEBT_MINIMUM.md) supplies an incoming product row at each minimum. The following tests concern rows with at least one sure actor.

## Simultaneous retuning on the sure faces

Let $L_i$ be the unrestricted punishment value for the native table. For each first row $q$, let $Q_i$ be the Quit offer, $A_i$ the unnormalized passive payoff from rival exits, and $H_i$ the probability that no rival quits. On the union $B$ of the sure faces let $U_i$ be the prescribed payoff and set
$$
D_i(q)=\max(Q_i,A_i+H_i L_i)-U_i .
$$
These quantities are continuous on $B$. The punishment values are computable as stationary infima over independent rival rows of $\max(Q_i,A_i/(1-H_i))$, with the quotient evaluated as zero for $H_i=1$. See `quittingPunishmentValue_eq_stationaryPunishmentValue` and `quittingStationaryUnilateralCap_eq_max_div` ([MinMax.lean](../../UniformEquilibrium/Quitting/Stationary/MinMax.lean)). In particular $L_i\le0$ by all-Continue rivals and zero own singleton. Strict W19 signs allow $L_2<0$, for example by setting $Z_2(12)=G_{21}<0$ and using sure 1. They also allow $L_2=0$ by making every reward to a participating 2 zero.

For fixed $q\in B$ the vector $D$ is the least achievable debt vector in the carrier closure over actual prescriptions beginning with that row. The unilateral cap recursion gives the lower bound. At most one $H_i$ is positive. If there is one, use successive true punishments approaching $L_i$ off path. Every prescribed profile absorbs in its first row and every other owner's cap is independent of the tail. If all $H_i$ vanish, choose any tail. These arguments also give the bound for limits with first rows tending to $q$ by continuity of the offers and boundedness of tail caps. The recursion is `quittingContinuationBestResponseValue_rootThenContinuation_eq_max` ([TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean)).

Thus $m\le\delta_B=\min\{D_2(q):q\in B,\ D_j(q)=0\ (j\ne2)\}$ when the feasible set is nonempty. Equality holds if a minimizing incoming row is sure. Indeed installing its optimal tail preserves all child obediences and can only lower debtor debt. In that event **every** optimizer of this finite semialgebraic problem yields positive payoff in all coordinates. In particular, exhibiting an optimizer with a nonpositive coordinate excludes *every* sure incoming row at the physical minimum. The [changed-tail test](CODEX_FRECHET_CYCLE__REACHED_ENTRANCE_GLOBAL_TAIL_PUNISHMENT_TEST.md) treats a fixed root at a sum-debt minimum. Here the feasible set enforces exact child obedience and its sure faces can be optimized jointly. The [sure-core descent](../formalized/ZERO_SINGLETON_BEHAVIORAL_LAW_PRODUCT_BASE_AND_SURE_CORE_DESCENT.md) uses a global semantic-debt minimum and does not supply this constrained minimizing hypothesis.

## The sole-sure debtor with one proper child

Suppose $q_2=1$, exactly one child $j$ has positive hazard $t$, and $0<t<1$. Write $J_{ij}=Z_i(\{i,j\})$ and $G_{ij}=Z_i(\{j\})$ for $i\ne j$. Child $j$ obtains $G_{j2}=J_{j2}>0$ by indifference, since it always faces 2. The debtor receives $tJ_{2j}>0$. With the optimized tail, its strict Wait advantage equals
$$
m=t(G_{2j}-J_{2j})+(1-t)L_2.
$$
Consequently $G_{2j}>J_{2j}>0$. The [W19 sign matrix](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md) has $G_{j2}>0$ only for $j=1,3$ and $G_{2j}>0$ only for $j=0,3$. **The only possible child is 3, and $J_{32}=G_{32}$.**

There must furthermore be a quiet child $k\in\{0,1\}$ whose Wait and Quit offers coincide and whose incentive breaks upon reducing $t$. In detail let
$$
f_k(s)=(1-s)(G_{k2}-J_{k2})+
 s\bigl(Z_k(23)-Z_k(23k)\bigr).
$$
Digits denote coalition members. Child 3 stays indifferent for every $s$, while the quiet children obey exactly when $f_k(s)\ge0$. The debtor's strictly positive debt has derivative $G_{23}-J_{23}-L_2>0$ at $s=t$. If no tight $f_k$ has positive slope, a short move to smaller $s$ preserves all children and strictly reduces debt. Thus some $f_k(t)=0$ has positive slope. In particular $J_{k2}>G_{k2}$ and $Z_k(23)>Z_k(23k)$ for this same $k$.

For a proof by contradiction on the whole strict class one can take $J_{32}\ne G_{32}$. If a counterexample existed on the equality, perturb just the reward to 3 at coalition 23 by less than half the original positive maximum-regret gap. Every prescribed payoff and full reply cap changes by at most the perturbation, so the maximum-regret gap stays positive. The singleton data stay fixed. This eliminates the sole-sure-2, single-proper-child configuration for such a generic counterexample. It does not remove the equality for a given fixed table. At $t=0$ the debtor's prescribed payoff is zero. At $t=1$ child indifference no longer follows. With both 2 and $j$ sure and no other actors the necessary conditions are $G_{2j}>J_{2j}>0$ and $J_{j2}>0$, $J_{j2}\ge G_{j2}$; these leave $j=0,3$. Several active children, a sure child with a nonsure debtor, and positive-survival incoming rows also remain possible. No whole-class equilibrium or Lean proof follows here.
