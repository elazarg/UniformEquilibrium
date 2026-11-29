# A W1 minimum weighted by its actual first-exit distribution

**Status.** On every hypothetical W1 counterexample the following test holds for every strictly positive vector of fifteen weights. The source is an actual absorbing-calendar limit and can depend on the weights. This is a necessary condition in ordinary mathematics. Whether it rules out every possible set of minimizing sources remains open.

Use the witness labels, native centering, low set and two physical return dates of the [W1 return proof](CODEX_ESCAPE_ATTACK__UNION_SUBLEVEL_AND_PHYSICAL_RETURN_ON_WITNESS_ONE.md). Thus $h=2$, $C=\{0,1,3\}$ and
$$
 L=\{b_3\le0\}\cup\{b_0\le0,b_1\le0\}.
$$
The strict census statement inspected was `finFourSingletonSign_mem_strictClasses_of_generic_noUniform` in [FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean). Higher rewards and original signed own levels are unrestricted. Suppose that the original game has no uniform-equilibrium payoff. On the native compact closure of absorbing prescriptions the sum of complete regrets has a strictly positive lower bound $A$. Attach to each point its distribution $\pi$ on nonempty first-exit coalitions by taking the joint compact closure with the fifteen probability coordinates. A finite head with probability $1-a$ of blank changes this distribution to $(1-a)\pi$ plus its fifteen unconditional exit probabilities. In particular attaching these coordinates preserves the physical graft and all limiting diffuse intervals used below.

For any strictly positive weights $w_S$ put $V=\sum_S w_S\pi_S$, $D=d_h/V$. On the face with $d_C=0$, let $r$ and $m$ be the minima of $D$ globally and on $L$, respectively. Both are attained by the compactness and axis construction of the W1 return proof, and $r\ge A/\max w>0$. Then $m>r$. Every global minimizer has $b_h>0$ and all three child caps positive. At every such minimizer,
$$
                      b_h>r w_{\{h\}}.                       \tag{1}
$$
There is a sharper necessary comparison. Let $x$ be the first-leg solo-$h$ exit, $j$ the first of 0 and 1 to reach zero, $y$ the second-leg solo-$j$ exit, and $V_f$ the final physical weight. At simultaneous first hits set $y=0$. Then
$$
0<(m-r)V_f\le
 (1-y)x(b_h-rw_{\{h\}})-yrw_{\{j\}}
 +[y(-G_{hj})_+-(1-y)b_h]_+.                               \tag{2}
$$

## Why the quotient admits the joint exit

At the low minimum use the same child penalty and finite Nash head as in the W1 proof, now minimizing $(d_h+N\sum_C d_i)/V$ on $L$. Pick $t<1$ with $(1-t)\max w<\min w$, and $t>0$. First extract a subsequence of the penalized minimizers, independently of the head, and then choose $t$ with $u_h+t d_h\ne0$ there. Use the child-cap decrease $\epsilon_N=o(1/N)$. For $P=d_h+N\sum_Cd_i$, the same head offers give
$$
 P'\le(1-ta)P+N\epsilon_N a,\qquad
 V'\ge(1-a)V+a\min w .
$$
Thus $PV'-P'V\ge a(P(\min w-(1-t)V)-N\epsilon_N V)>0$ for every nonblank finite head at large $N$, since $P\ge A$ and $V\le\max w$. The penalized limit has $d_C=0$ and minimizes $D$ on $L$. The finite outputs leave $L$. The W1 blank-limit exclusions based on child signs therefore apply without change. In the remaining all-zero-child case a short diffuse solo-3 interval of exit $s$ gives $d'_h=(1-s)d_h$, $V'=(1-s)V+s w_{\{3\}}$, and retains $b'_3=0$ and all three child equalities. This strictly decreases $D$ within $L$.

The limiting nonblank head decreases the quotient by a strict amount, with all three child debts zero. Hence $r<m$. At a global minimizer, using the same $t$ inequality with the unshifted three child caps, any nonblank Nash head would give strictly smaller $D$. This holds for every $t$ sufficiently close to one; blank optimality implies $b_C\ge0$ and $u_h+t d_h\ge0$. Since $d_h>0$ and $t<1$, the latter gives $b_h>0$. Outside $L$ at most one child has zero cap. If a child is at zero, its short solo interval preserves the three equalities and scales $d_h$ by $1-s$ while adding positive $s w_{\{j\}}$ to the correspondingly scaled $V$. This contradicts global minimality.

## The return calculation

Use the physical two-leg return in the W1 proof. The first leg holds $b_h$ fixed and changes $u_h$ to $(1-x)u_h$. The new numerator minus $r$ times its new denominator is exactly $x(b_h-rw_{\{h\}})$. Its endpoint has a zero child and therefore cannot itself be a global minimizer. This proves (1). The numerator at the end of the second leg is
$$
 d_f=(1-y)(d_h+xu_h)+[y(-G_{hj})_+-(1-y)b_h]_+ .
$$
Its denominator equals $(1-y)((1-x)V+xw_{\{h\}})+yw_{\{j\}}$. Subtract $rV_f$ and use $d_h=rV$ and $d_f\ge mV_f$ to obtain (2). In particular the clipping term vanishes for $j=1$.

## What remains at a single-coalition weight

Give $\{h\}$ weight one and all other coalitions weight $\eta>0$. The axis seed has positive $\pi_{\{h\}}$, so the global minima ratios are bounded above uniformly as $\eta\downarrow0$. Since $d_h\ge A$, their denominators stay uniformly positive. Compactness gives an original child-obedient limit minimizing $d_h/\pi_{\{h\}}$ among points of positive singleton mass. Equation (1) gives $b_h\pi_{\{h\}}\ge d_h$ on this selected limit. In particular it has an actual singleton first-exit probability bounded away from zero on realizing calendars. Equality in this limiting inequality has not been excluded. For the explicit diffuse axis seed of the W1 return paper, $\pi_{\{h\}}=5/19$, $b_h=1/2$ and $d_h=5/38$, so equality genuinely occurs on child-obedient physical data. The seed need not minimize this ratio. Selecting sources for several prices independently gives no common maximizing law. A class proof still needs a comparison on the original full calendar that rules out these selected laws, including their simultaneous exits.

## All Nash openings on one minimizing source at every singleton subsidy up to the minimum

Write $r_0=\min d_h/\pi_{\{h\}}>0$ on the positive-mass child-obedient face, whose attainment was just proved. Take **any** minimizer on that face. For each $0\le s\le r_0$, solve the finite simultaneous opening game with actual cap continuations $b_i$ and with a bonus of $s$ only to $h$ only at the singleton $\{h\}$. There is no modification to the physical table at the graft. Every Nash head of this finite problem, grafted to the same chosen tail, belongs to the same minimizing face. For $0\le s<r_0$ every such head has $q_h=0$. At $s=r_0$, whenever $q_h>0$ the debtor is exactly indifferent at the subsidized head, even when it chooses Quit surely. The original best response always permits Wait at this opening.

Indeed put $S=\prod_{j\ne h}(1-q_j)$ and $\alpha=(1-q_h)S$. Against the four actual continuation caps let $Q,W$ be the debtor's offers. Its original head loss is
$$
 e=\max(Q,W)-q_hQ-(1-q_h)W .
$$
Subsidization increases $Q$ by $sS$ and leaves $W$ fixed. Optimality in the resulting two-action problem gives $e\le s q_h S$. The child's unchanged Nash comparisons at its exact continuation preserve all three equalities. The exact native recursions give
$$
 d'_h=\alpha d_h+e,\qquad
 \pi'_{\{h\}}=\alpha\pi_{\{h\}}+q_hS .
$$
If $S=0$ then $d'_h=0$, contradicting the positive gap. Thus $S>0$ and the new singleton mass is positive whether $q_h<1$ or $q_h=1$. Minimality forces $e=r_0q_h S$. This proves invariance and excludes participation at all smaller subsidies. At the critical subsidy, if $q_h>0$ then $e>0$ and $Q+r_0S\ge W$. If $Q\ge W$, optimality at the strictly increased Quit offer requires $q_h=1$, giving $e=0$. Therefore $W>Q$ and $e=q_h(W-Q)$, proving the exact tie announced above. When $q_h=0$, the subsidized Wait comparison implies the original Wait comparison.

In particular, select among these ratio minimizers one of minimum debtor debt (the gap and the finite upper bound on $r_0$ keep its singleton mass away from zero). At this same source all Nash heads at **every** $s<r_0$ are blank, because any nonblank head with $q_h=0$ strictly reduces $d_h$ while preserving the minimum ratio. It follows that $b_C\ge0$ and $b_h\ge r_0$ on this source. At the critical subsidy every nonblank head at this source must involve $h$ and obey the exact tie. A source at which blank remains the unique head at that endpoint is still possible from these arguments. This finite-head optimality supplies no right to change the debtor's law on its own singleton event.

The [independent review](../feedback/ASTRA_COALITION_MASS__WEIGHTED_FIRST_EXIT_AT_A_W1_MINIMUM__BY_ASTRA_NEUTRAL_DATES.md) covers the positive weights, concentration and the complete critical-subsidy calculation.
