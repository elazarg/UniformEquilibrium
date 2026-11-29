# Joint solvency for two owners with one common favorable donor

Ordinary mathematics, pending independent review. In strict chamber $(2,4,1,1)$ use the physical labels of the [three-cycle calculation](../revisit/THREE_CYCLE_WITH_A_DEPENDENT_AT_RANK_FOUR.md). Owners 0 and 1 each prefer donor 3 to their own singleton, and dislike each other and donor 2. Write $g_i=G_i/G_{i3}$ for their centered singleton rows and put $a=-g_{10}, b=-g_{01}, k_i=-g_{i2}$. Exchange the two testers if necessary so $\delta=k_1-k_0\ge0$.

Fix a strictly positive singleton first-exit probability vector $x$ summing to one. There exists an independent, atomless, almost surely absorbing race with this law in which both testers achieve their best possible centered payoff against all quitting deadlines if and only if
$$
 g_1x\ge0,\qquad 0\le b x_1-a x_0\le\delta x_2 .
$$
For necessity use races with each tested owner's rivals collectively absorbing even if that owner refuses to act; the construction satisfies this condition. Then signed row translations and Never are included. The necessity statement concerns genuine atomless races; it makes no claim about limits of arbitrary tied calendars. If $k_0=k_1$, the middle quantity must vanish exactly.

For a cut let $X_j$ be the remaining unconditional first-exit mass of owner $j$. At cuts of positive joint survival each $g_iX$ is nonnegative, since the tester can quit immediately and get its own centered zero. On its own exit measure it is zero almost everywhere. Indeed its deterministic deadline return is continuous and is a global maximum almost everywhere on its prescribed clock law. At such a cutoff, the reached continuation of the prescribed strategy must also achieve the global maximum, since conditioning on its own clock being later selects other maximizing deadlines. The difference of these two returns, multiplied by the probability of own survival, is precisely $g_iX$. All these identities also hold at limits by continuity. Equivalently, replacing the whole remaining clock by immediate Quit is a permitted unilateral change after joint survival.

Read the nonatomic exit measure backwards from the end, parametrized by total remaining mass going from zero to one. The four $X_j$ are absolutely continuous, nondecreasing and have derivatives summing to one. Write
$$D=(g_0-g_1)X=aX_0-bX_1+\delta X_2.$$
On $D<0$, owner 1 cannot act because $g_1X>0$, so $D'\ge0$. Since $D$ starts at zero it stays nonnegative. On $D-\delta X_2>0$ one has $D>0$, hence owner 0 cannot act and $(D-\delta X_2)'\le0$. Integration of the positive or negative part yields $0\le D\le\delta X_2$. Evaluating at the initial cut proves necessity.

For sufficiency set $C=a x_0$. Specify the following blocks in physical order by their *unconditional* masses, omitting zero blocks.

| Block | Masses |
| --- | --- |
| Solo 3 | $x_3-C-k_1x_2$ |
| Solo 1 | $x_1-C/b$ |
| Owners 2,3 | $(x_2,k_1x_2)$ |
| Owners 0,1,3 | $(x_0,C/b,C)$ |

The first mass equals $g_1x$. Each finite block is an independent constant-rate race with rates proportional to the listed masses, run to the time when its specified total mass has been absorbed. The last race runs forever. In the last block both normalized remaining payoffs vanish identically. Removing time backwards, block three keeps row 1 zero and adds $\delta x_2$ to row 0, monotonically. Block two keeps row 1 zero and removes $b x_1-C\le\delta x_2$ from row 0, monotonically. Block one increases both. Thus every reached continuation has nonnegative payoff and every acting tester is indifferent to immediate Quit. For any test deadline, the payoff difference from the prescription is zero on branches where a rival acts before the tester would act or deviate. Removing the tester's own hazard up to the deadline also gives zero difference from its later prescribed play by indifference; formally the time derivative of its conditional continuation $v_i$ is $\sum_{j\ne i}\lambda_j(v_i-g_{ij})+\lambda_i v_i$, with $\lambda_i v_i=0$. Integrating against rival survival gives the waiting-value identity up to every deadline. Quitting at the end of that wait replaces $v_i\ge0$ by zero. All three active final clocks have positive rate, so rival survival tends to zero even after deleting any one tester. Passing to infinite deadlines proves the Never comparison.

A discrete private implementation rounds each independent clock up on a mesh, including block boundaries. With bounded rates, each marginal assigns at most $K h$ to a finite bin of width $h$. Every rival-versus-rival or rival-versus-test tie has probability at most $K h$ by conditioning on the other time. A union bound over the fixed number of pairs bounds changes in every prescription and pure deadline offer by a constant times $h$ times the largest absolute reward, for arbitrary simultaneous prices. Truncate beyond time $T$ and assign all remaining clocks finite dates there. Each prescribed payoff and each pure offer changes only if all the relevant rivals survive to $T$, uniformly exponentially small by the final block. The Never offer obeys the same estimate. All rivals then have finite clocks, so signed own row levels translate every comparison exactly. The Lean semantic endpoints inspected are `sSup_range_quittingTerminalPayoff_update_eq_pureTime` ([BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)) and `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_tendsto` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). This calculation supplies only two of the four comparisons required for the latter consumer.

In particular the strip contains the positive inverse column at axis 2 whenever that column exists: $g_0x=g_1x=0$ forces the upper imbalance equality. The last block pays player 3 a negative conditional payoff, because it mixes 3 with two adverse donors. A physical head must absorb or cover this real liability; choosing an axis does not resolve all four comparisons.

## A three-solvent tail and its exact fourth cap

Keep the original physical labels, in particular $G_{21}>0>G_{20},G_{23}$, and suppose $\delta\ge0$. Put $V=G_{20}/a+G_{21}/b+G_{23}$. When $V>0$ use unnormalized masses
$$
 x_0=1/a,\quad x_2=V/(-G_{23}k_1),\quad
 A=\delta x_2/b,\quad x_1=1/b+A,\quad x_3=1+k_1 x_2 .
$$
Write $S=\sum x_i$. In physical order run solo 1 with mass $A$, solo 2 with mass $x_2$, solo 3 with mass $k_1 x_2$, then the stationary core race $(0,1,3)$ with masses $(1/a,1/b,1)$. Divide all block masses by $S$. The first two testers stay solvent: splitting the former mixed block into adverse 2 followed by favorable 3 raises each intermediate remaining payoff relative to the smaller of its two endpoint values. In particular tester 1 is indifferent on the opening solo phase. Quiet player 2 has positive conditional payoff throughout the stationary core, as its unnormalized contribution there equals $V$. Adding the preceding solo-3 mass backwards reduces this to zero without crossing zero. It is therefore indifferent throughout the solo-2 phase. Adding the opening solo-1 mass makes its remaining payoff nonnegative. The preceding verification by integrating against rival survival now applies to all three testers.

Player 3 can quit immediately for zero or stop just after solo 2 for $H/S$, where $H=G_{31}A+G_{32}x_2$. Those are its two global candidate maxima. Against a pure deadline the cumulative rival return decreases throughout solo 1, increases throughout solo 2, stays constant throughout solo 3 and decreases throughout the last core where both rivals are adverse. This includes waiting forever. Its prescription is $(H+G_{30}/a+G_{31}/b)/S$, hence its full debt is strictly positive. The terminal pair is
$$
 u=(0,0,G_{21}A/S,(H+G_{30}/a+G_{31}/b)/S),\qquad
 B=(0,0,G_{21}A/S,\max(0,H)/S).
$$
Mesh discretization and clipping apply to all four full caps, as the final core contains three positive clocks. For the standard integer witness, $S=18$, $x=(2,6,6,4)$ and $u=(0,0,1/3,2/9)$, with $B_3=1/2$.

A genuine atomic head can lower this sole debt on some completions. Suppose $A>0$, $B_3>0$, and the centered reward of owner 1 when it joins 0 satisfies $J_{10}\le G_{10}$. Prepend solo 0 with probability $h>0$. Owner 0 remains indifferent at zero. Owner 1's early offer $hJ_{10}$ is at most its new prescription $hG_{10}$, which is also its later best offer. The positive old caps of 2 and 3 keep waiting optimal for them by continuity for sufficiently small $h$. Thus owner 2 remains solvent and the new debt of 3 is exactly $(1-h)(B_3-u_3)$. This improvement uses the actual simultaneous payoff. The new prescribed payoff of 1 is strictly negative, so a repeated identical row requires a fresh comparison.

The sufficient condition $V>0$ does not follow from the known degree, inverse-column and no-singleton-path tests even when $\delta>0$. Take rows
$$
 (0,-4,-3,5),\quad(-1,0,-5,5),\quad(-2,6,0,-2),\quad(-4,-1,1,0).
$$
Here $a=1/5$, $b=4/5$, $k_0=3/5$, $k_1=1$ and $V=-9/2$. The determinant is 76; the positive adjugate columns 0 and 2 are $(20,52,132,136)$ and $(10,45,85,87)$. The exact sign checker's `actual_axis` returns true and `has_triangle` returns false. There is no oriented four-cycle since no player receives a positive singleton from 0. Every principal block of size at least two is invertible and every singleton column has a negative entry, excluding a constant path. [Sign checker](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) No uniform-equilibrium verdict on the original higher-reward completions follows from this diagnostic. The next question is whether either the single-debtor tail or an alternative tail on the same law admits indefinitely renewed joint exits.
