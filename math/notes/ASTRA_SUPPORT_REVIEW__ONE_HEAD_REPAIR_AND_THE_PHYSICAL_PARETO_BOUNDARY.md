# One-head proportional repair and the physical Pareto boundary

Ordinary mathematics, [independently reviewed](../feedback/ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY__BY_ASTRA_FOUR_COLUMNS.md). In a finite native quitting game, let $K$ be the compact closure of the prescribed-payoff and full unilateral-cap pairs of absorbing independent private prescriptions. Assume $\sum_i d_i\ge A>0$ on $K$, with $d_i=b_i-u_i$. For a nonempty set $S$ let $K_S$ require exact obedience outside $S$. In the 21 remaining strict four-player classes every sole-debt face is nonempty under hypothetical failure, hence every $K_S$ is nonempty. The [specified-minima construction](ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS.md#scope-over-the-strict-singleton-census) gives the axis sources.

## One physical repair from an arbitrary given tail

Fix $Y\in K_S$ and positive debt units $w_i$ on $S$. There is a single product head over this very tail that preserves outsider obedience, makes all output debts on $S$ proportional to the units, and satisfies
$$
 d'_i/w_i=E'\le\alpha E(Y)\quad(i\in S),\qquad
 E(Y)=\max_{i\in S}d_i(Y)/w_i,
$$
where $\alpha$ is joint head survival. If the input debts on $S$ are not proportional, this is a strict reduction of the weighted maximum. No sign of an input cap is assumed.

Let $z$ vary over the simplex on $S$ and impose the floors
$$
 \ell_i(z)=(z_i-\min_{j\in S}z_j)/\max_{j\in S} z_j\quad(i\in S),
 \qquad \ell_i=0\quad(i\notin S).
$$
Choose all constrained Nash roots priced at $b(Y)$. At any root a minimum-coordinate owner of $S$ is unrestricted, so its output debt is exactly $\alpha d_i(Y)$. Every outsider is unrestricted and retains zero debt. If $z_i=0$ there is a sure maximizer, so the unrestricted owner $i$ has exactly zero output debt. These assertions follow from the complete cap recursion: output debt is root regret priced at $b$ plus $\alpha d_i(Y)$. Prepending the same head to approximants of $Y$ realizes this identity in $K$; no correlation of private clocks is introduced.

Take a fixed point of the projected finite-game head map coupled with the simplex update $z\leftarrow\operatorname{proj}_\Delta(z-(d'_i/w_i)_{i\in S})$. Both maps are continuous on the product of the simplex and hazard cube. At a fixed point the scaled debts on the support have the common minimum. A missing coordinate would have zero debt, forcing zero on the support as well, and indeed each missing coordinate has zero. This would contradict $A>0$. Full support gives proportional output. The unrestricted minimum-coordinate player proves the bound. If $\alpha=1$, every hazard and every floor was zero. Blank is then an unrestricted Nash root at $b(Y)$, implying every cap is nonnegative because each native own singleton is zero. The physical blank prefix leaves $Y$ unchanged, so the input was already proportional. This handles negative input caps without assuming a silent prefix always leaves them unchanged.

## Radial description in debt coordinates

Take units summing to one on $S$ and extend $w$ by zero off $S$. Put $R(w)=\min_{Y\in K_S} E(Y)$, which exists and is positive. Every minimizer has exact debt vector $R(w)w$ by the one-head repair. In the full positive simplex the all-player tie at a positive maximum minimum was already proved by the [slack-aware solo-prefix argument](CODEX_HILBERT__GLOBAL_MAXIMUM_MINIMUM_ALL_PLAYER_TIES.md). Here the repair equalizes an arbitrary input in a single product row, preserves any initially specified outside obedience, and prices the decrease by that row's actual survival.

Every vector $R(w)w$ is strongly Pareto efficient among physical debts: if another physical vector were no larger in each coordinate with one strict improvement, it would still belong to $K_S$. If already proportional it has strictly smaller maximum; otherwise the repair strictly reduces its maximum to below $R(w)$. Conversely any efficient physical vector $d$ is nonzero. Choose its support and $w=d/\sum_i d_i$. Since $R(w)w\le d$, efficiency forces equality. This proves the radial description also for zero weights **with comparisons restricted to $K_S$ when defining $R$**. No expression divides a positive debt by a zero unit.

When all axis faces are nonempty, $R$ is continuous on the entire closed simplex. For $w^n\to w$, all coordinates in $S=\operatorname{supp}w$ eventually remain positive. A fixed minimizer at $w$ is feasible for $w^n$ and gives
$$
 R(w^n)\le R(w)\max_{i\in S} w_i/w_i^n .
$$
For the lower bound take a subsequence approaching the inferior limit and extract its physical minimizing pairs in $K$. Their exact debts $R(w^n)w^n$ converge to the corresponding multiple of $w$, a feasible vector in $K_S$. The defining minimum yields the reverse limiting inequality. Thus the efficient debt vectors form the continuous radial image of the simplex; this statement concerns debts and does not supply a continuous selection of physical strategies or payoff/cap pairs. For arbitrary unnormalized positive units on the same face, increasing any nonempty subset of units and decreasing none strictly lowers the minimax value: the old proportional minimizer either already has smaller maximum or becomes unbalanced and can be strictly repaired.

## The harmonic inequality at a specified global minimizer

Use all players, with arbitrary positive units $w_i$. At **each** minimizer $Y$, all debts equal $w_i E>0$. Every unrestricted Nash head at $v=u+t d$ for $0<t<1$ has output debt at most $[1-t(1-\alpha)]d_i$ for every $i$ by the [finite-stack bound](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md). A nonblank head would lower the global maximum. Nash existence thus makes blank a Nash head there, giving $u_i+t d_i\ge0$ and, on taking $t\downarrow0$, $u_i\ge0$. Consequently $b_i\ge d_i>0$. At small hazards all full offers strictly prefer Wait by continuity. Put $P=\sum_i d_i/b_i$. If $P>1$, prescribe $q_i=\epsilon d_i/(Pb_i)$ at one date. Then $1-\alpha=\epsilon+O(\epsilon^2)$, and each new debt is
$$
 d'_i=\alpha d_i+q_i(W_i-Q_i)
      =d_i+\epsilon d_i(1/P-1)+O(\epsilon^2).
$$
All would decrease, a contradiction. Hence $P\le1$; all $u_i$ are strictly positive when there are at least two players because every term is positive and no term can equal one. This recovers the [global harmonic condition](CODEX_COORDINATOR__HARMONIC_PREFIX_ORDER_TEST.md) directly on the normalized absorbing carrier.

In particular use the units $m_i$ from the [strict four-owner ceiling](ASTRA_SUPPORT_REVIEW__SINGLE_COMPULSORY_OWNER_BOUNDS_THE_FIXED_MINIMA_SADDLE.md#four-normalized-debts-simultaneously-below-their-sole-minima). Then the true minimum $E$ satisfies $A/\sum_i m_i\le E\le\min_h\rho_h<1$, and **every** minimizer simultaneously satisfies the tie, positive payoff and harmonic conclusions. This does not identify the global minimizer with a previously constructed specific height saddle.

There is also a direct height formulation. For the new simplex seed based at a prescribed global minimizer $Y$, the least finite-stack height from the four-stack construction equals $E$. The empty stack has height at most $E$ by the free minimum-coordinate bound. Every stack has height at least $E$, because its coupled face-preserving equations supply a proportional physical output. Any empty-stack output of height $E$ must have $\alpha=1$ and equals $Y$. Reseeding in this fashion attains the true variational level; strict contraction of a nonblank isolated head does not imply that another whole seed family has smaller height. Strict harmonic interior still permits the blank root and the equal-debt state. No global zero follows.

## An exact finite price displacement and a common cap envelope

Use unnormalized units $w$ in the strictly positive orthant, let $E(w)$ be the same weighted global minimax value and put $F(w)=1/E(w)$. Then $F$ is increasing and positively homogeneous of degree one. It is locally Lipschitz on the positive orthant: if all coordinate ratios between two unit vectors lie in $[1-\epsilon,1+\epsilon]$, monotonicity and homogeneity give the same bounds on the ratio of their $F$ values. It is thus differentiable almost everywhere. Where defined, its extension to a lower-dimensional face uses the exact-obedience minimax value on that face. The closed-simplex continuity proved above gives continuity on the nonnegative cone away from the origin.

Fix any specified minimizer with caps $b_i$ and $d_i=E(w)w_i$. For a particular player $j$, increase its unit by $\delta>0$. Give only $j$ positive root hazard
$$
 q=\frac{E(w)\delta}{b_j+E(w)\delta}.
$$
For all sufficiently small $\delta$, every actual Wait offer strictly dominates its immediate Quit offer, by $b_i>0$ and continuity at blank. The new debts are exactly $(1-q)d_i$ for $i\ne j$ and $(1-q)d_j+qb_j$ for $j$, since $j$'s rivals all wait at the head. They are proportional to the changed units. Comparing this physical point to the new infimum gives the finite one-sided estimate
$$
 F(w+\delta e_j)\ \ge\ F(w)+\delta/b_j.
$$
Compactness of the minimizing fiber and continuity of the caps give a smallest cap $\underline b_j(w)>0$ for that owner, even when the minimizing profiles for the four caps differ. At any differentiability point,
$$
 \partial_j F(w)\ge1/\underline b_j(w),\qquad
 \sum_j\frac{d_j}{\underline b_j(w)}\le1 .
$$
Indeed Euler's identity gives $F(w)=\sum_jw_j\partial_jF(w)$ and $d_j=w_j/F(w)$. The individual derivative comparisons use separate physical pulses over their own minimizing inputs and do not require that the four smallest caps be simultaneously attainable. At a nondifferentiability point the finite one-direction estimates still hold, without asserting the gradient identity there.

Let $M_i$ be the maximum of zero and all native terminal rewards for $i$. Under the positive-gap and full-axis assumptions every $M_i>0$. On any coordinate line segment contained in the positive orthant, $F$ is Lipschitz, hence absolutely continuous. Its one-variable derivative is at least $1/M_j$ almost everywhere on a segment increasing coordinate $j$, by the local finite estimate at every point of that segment. Integrate along coordinate segments starting at units $w_he_h+\epsilon\sum_{j\ne h}e_j$ and ending at $w$, with $0<\epsilon<\min_{j\ne h} w_j$. Then pass to the axis by continuity, where $F(w_he_h)=w_h/m_h$. This gives
$$
 F(w)\ge\max_h\left(\frac{w_h}{m_h}+\sum_{j\ne h}\frac{w_j}{M_j}\right),\qquad
 E((m_i)_i)\le\frac{1}{1+\max_h\sum_{j\ne h}m_j/M_j}.
$$
No derivative or absolute continuity at the axis is used. A global contradiction would require an independent lower bound on $E$ exceeding this upper bound. The separately chosen sole minima and the total-debt gap alone do not supply it.
