# A debtor band after the incoming child row at a W19 minimum

Ordinary mathematics, pending independent review. Suppose canonical W19 fails the fixed-target conjecture. Let $X=(u,b)$ be a minimizing physical carrier pair with only debtor $p=2$ and positive payoffs, and put $m=b_p-u_p$. Take a proper incoming row at $X$ with child hazards $r_j<1$, debtor hazard $x_0<1$, and physical post-row pair $Y$. The [incoming-row theorem](ASTRA_RESELECTION__INCOMING_JOINT_ROW_AT_THE_SOLE_DEBT_MINIMUM.md) supplies positive Quit contacts. The following test transports the selected child hazards to a new prefix of $X$. It uses one joint date and one diffuse band. The feasible region for exact child obedience is a polygon, and the test for strict decrease of debtor regret adds two affine strict inequalities. A global minimum makes this system infeasible.

## Physical construction and exact tests

Use two unconditional masses $x,y≥0$, $x+y≤1$, and write $z=1-x-y$. Independently of all child clocks, 2 stops at the joint date with probability $x$, stops at a uniformly chosen slot of the following band with probability $y$, and uses the fresh physical tail with probability $z$. Children use their incoming hazards at the joint date, wait through the band, and then use the same fresh tail. Take absorbing approximants of $X$ as that tail. These clocks are independent and the prescriptions absorb even at the boundary of the mass triangle.

For child $j$, let $T$ be the random subset of the other children quitting at the joint date, and $H_j=\Pr(T=\varnothing)>0$. Define
$$
 Q_j^e=\mathbb E Z_j(T\cup\{j\}\cup E),\qquad
 P_j^e=\mathbb E[1_{T\cup E\ne\varnothing}Z_j(T\cup E)],
$$
where $E=\{p\}$ for $e=1$ and is empty for $e=0$, with the empty payoff taken as zero in this expression. Put $g_j=Z_j(\{p\})$ and
$$
 Q_j=xQ_j^1+(1-x)Q_j^0,\quad P_j=xP_j^1+(1-x)P_j^0,\quad
 L_j=yg_j+zb_j .
$$
The assigned root-Wait payoff is $W_j=P_j+H_j L_j$, as the children obey in the tail. The full Wait offer is $P_j+H_j\max(0,L_j)$. To check the latter, conditional on no other child stopping at the root, a deadline inside a band of length $n$ gets its preceding fraction of $yg_j$, up to one tie with unconditional error at most $2My/n$ for a reward bound $M$. The first band slot tends to zero on this branch. Waiting to the tail gives $L_j$; when $g_j>0$ this dominates $yg_j$ since $b_j>0$. When $g_j\le0$ every intermediate value is at most zero in the limit. These comparisons include the last slot, the first tail date, and Never through the actual tail cap. All unnormalized terms include the root survival of the debtor where appropriate. No division by zero occurs at $x=1$.

Every child has positive root Wait weight. Its debt vanishes exactly under
$$
 L_j\ge0,\qquad Q_j\le W_j,\qquad
 Q_j=W_j\quad\text{if }r_j>0.                       \tag{1}
$$
This includes an inactive child. Even then the option of stopping at the start of the band counts. In W19 only child 0 can violate the band inequality, since $g_0=-a<0$ and $g_1,g_3>0$. Thus its one solvency constraint is $ay\le zb_0$.

For 2, write $Q$ for its immediate Quit offer against the full child row, $P$ for its passive contribution from nonempty child exits, and $H=\prod_j(1-r_j)>0$. Its cap and its payoff are respectively
$$
 B=\max(Q,P+Hb_p),\qquad U=xQ+(1-x)P+Hzu_p.        \tag{2}
$$
Indeed it can wait through the entire silent band on the surviving branch; its alternative of quitting alone yields zero, below $b_p$. Thus the objective for this particular fresh tail is even affine, since $B$ is constant. All limits here follow by taking longer bands over the same sequence of absorbing approximants. The resulting points belong to the physical carrier. By global minimality, (1) implies $U\le B-m$. Equivalently one can maximize $U$ over the closed polygon (1); feasibility with $U>B-m$ would contradict the source. An empty polygon is allowed.

## Pricing the incoming contacts

Let $t_j$ denote the child cap of $Y$. At a proper incoming root, positive joint survival transmits zero child debt to $Y$. For each active child, indifference gives
$$
 Q_j(x_0)=P_j(x_0)+H_j(1-x_0)t_j=b_j>0.
$$
Accordingly the equality in (1) has the following directly measurable residual, with $D_j=Q_j^1-Q_j^0-P_j^1+P_j^0+H_j b_j$:
$$
 (x-x_0)D_j+H_j\big((1-x_0)(t_j-b_j)+y(b_j-g_j)\big)=0. \tag{3}
$$
For a fixed debtor root mass $x=x_0$, all active children must have
$t_j=(1-\lambda)b_j+\lambda g_j$ for one common $\lambda=y/(1-x_0)$. In particular if 0 is active this forces $t_0\le b_0$ and uniquely fixes that mass. Formula (3) supplies a distinct second adjustment through $x$. With two independent active comparison equations it determines a single candidate point, then (1) and (2) test it. With three active children the augmented matrix of the three affine equations must have zero determinant for compatibility. These are exact constraints on a return to the selected minimum, without replacing $b(X)$ by $b(Y)$. No sign assumption on $t_j$ is used. The same polygon formulas apply to perturbations over $Y$ itself when all its caps are nonnegative, using its assigned debtor payoff and its own caps in the fresh-tail formulas. If a post-row cap is negative, inserting a silent band can raise a full cap even at zero band mass.

The [five singleton pulses](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md) price single-actor prefixes and the [proper-tail gap](CODEX_PIVOT_REVIEW__SURE_ROOT_AND_PROPER_LIMIT_REALIZATION.md) distinguishes minimum-to-minimum chains from higher-debt incoming tails. Here the debtor divides one private clock over both sides of the same joint date. The W19 signs alone have not proved feasibility and strict descent in (1)–(2). No stationary or repeated-head conclusion follows from this finite-prefix calculation.

The full one-row cap interface is `quittingContinuationBestResponseValue_rootThenContinuation_eq_max` ([TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean)). The fixed-target extraction is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). No Lean check was run.

## A physical obstruction with one active child

Start from any hard canonical singleton matrix and multiply the payoffs of owners 0 and 2 by positive factors so that $G_{02}=-1$ and $G_{20}=1$. This preserves the strict signs and the hard inverse-column condition. Use native rewards. Set $Z_0(02)=2$ and $Z_2(02)=7$, where a string of owners denotes their coalition. For the grand coalition set the rewards of 0 and 2 to 3 and 4. Set $Z_2(013)=5$. For each $k=1,3$ give the grand coalition reward $V_k=100(1+|G_{k0}|+|G_{k2}|)$. All unspecified nonsingleton entries are zero.

Take $Y$ to be the profile in which everyone quits at the first date. For each owner, waiting takes its rivals' triple reward. Thus the caps at $Y$ equal the grand rewards except for owner 2, whose cap is 5. Prepend half hazards of 0 and 2, leaving 1 and 3 inactive. At the resulting actual absorbing point $X$, child 0's two offers both equal 1. Each inactive child's immediate offer is zero and its prescribed Wait pays $(G_{k0}+G_{k2}+V_k)/4>0$, equal to its full Wait offer. Debtor 2's Quit offer is $7/2$ and its full Wait offer is $1/2+5/2=3$. Its assigned payoff is $3$, giving debt $1/2$. The incoming tail debt is $1$. In particular all source payoffs are positive, the proper head has an active child with positive Quit contact, the sole debt falls strictly at the head, and both source pairs are physically realized.

Freeze the incoming half hazard of child 0 in the return over $X$. Its indifference in (1) gives $2x=-x-y+z$, or $4x+2y=1$. The full cap of 2 in (2) remains $7/2$. Its assignment is $2+3x/2-3y/2$, at most $19/8$ on the entire feasible segment even before the other guards. Every child-obedient return of this form therefore has debt at least $9/8$, strictly above the source debt $1/2$. These physical data defeat an inference of descent from the listed local conditions. The example makes no claim that $X$ minimizes sole debt globally.

Changing the child hazard matters even on this table. Set $y=0$, $x=1/4$ and change the root hazard of 0 to $7/19$. Child 0 still has equal offers. For 2 the Quit and full Wait offers both equal $49/19$. The inactive children have zero Quit offers and positive Wait offers. Indeed their root survival is $9/19$ and their tail payoff is at least $(V_k-|G_{k0}|-|G_{k2}|)/4$, so even the worst passive singleton contribution cannot wipe it out. All owners are indifferent or best-responding at the root priced at the full tail caps. The output debtor debt is exactly root survival times the old debt, namely $9/38$. Thus this fixture also exhibits a physical decrease when the child hazard is freed.

More generally, retain just child 0 and debtor 2 at the root over a positive minimum. If $J_0=Z_0(02)>0$ and $J_2=Z_2(02)>G_{20}$, choose debtor hazard $b_0/(b_0+J_0-G_{02})$ and child hazard $b_2/(b_2+J_2-G_{20})$. Both lie strictly between zero and one. The two assigned root mixtures use actions tied at full tail caps by direct substitution. If both inactive children weakly prefer Wait priced at those caps, the same survival calculation strictly reduces positive sole debt. Consequently under failure at least one inactive child strictly prefers immediate Quit at this recalculated row. This additional alternative uses the positive premiums; the other signs of $J_2-G_{20}$ and the outside entry remain unresolved.
