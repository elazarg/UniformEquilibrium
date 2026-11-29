# Five singleton pulses to the negative pair in the last strict class

Ordinary mathematics, independently [reviewed](../feedback/CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR__BY_CODEX_CLASS_ADAPTIVE.md), not checked in Lean. In canonical class $(2,12,9,6)$ a hypothetical failure gives a physical one-debtor source with caps zero at the mutually hostile owners 0 and 3. The strict order of the first hits follows from the selected inverse column. From any nonnegative cap vector on the same one-debtor carrier, at most five diffuse pulses return to that face. The precise cost below remains uncontrolled, so the class is open.

Use native rewards $Z_i(S)=r_i(S)-r_i(\{i\})$, absorbing prescribed profiles, and the closure of their pairs of actual payoffs $u$ and full unilateral caps $b$. Write $d=b_2-u_2$ and require $b_i=u_i$ for $i\ne2$. The cost under discussion is the infimum of $d$ on specified closed subsets of this carrier. Original failure gives positive absorbing total native debt infimum by the [native transfer](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md). An exact solution of the original problem would give the fixed target specified by `quittingUniformEquilibriumPayoffConjecture` in [Basic.lean](../../UniformEquilibrium/Quitting/Conjecture/Basic.lean). The all-errors equivalence is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

## A strict order from the inverse

Use positive letters for the displayed singleton comparisons

$$G=\begin{pmatrix}0&A&-a&-g\\-b&0&B&H\\ C&-c&0&D\\-e&F&K&0\end{pmatrix}.$$

The signs are the last canonical row masks in lexicographic order. They are integer witness 19 reordered by $(0,3,2,1)$, which fixes owner 2. On the hard branch, $X=G^{-1}e_2>0$ and $\det G>0$ by the [census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). In particular the diagonal cofactor at 2 is positive, giving $k=Fg/A-eH/b>0$. Substitute $X_1=(aX_2+gX_3)/A$ and $X_0=(BX_2+HX_3)/b$ into row 3. Its zero right side is $X_2 L+X_3k$, so

$$L=Fa/A+K-eB/b<0. \tag{1}$$

## Private pulses and the physical source

Masses below are unnormalized relative to suffix mass one. Adding a solo pulse of mass $x$ before a block of mass $T$ means its total probability of exit, conditional on reaching the pulse, is $x/(T+x)$. Spread its date uniformly among $m$ slots conditional on exiting. A quiet rival can wait throughout or stop before all exposure. With suffix cap $b_i$, its exact limiting cap multiplied by $T+x$ is $\max(0,Tb_i+xG_{ij})$ for a pulse of owner $j$ when $b_i\ge0$. Indeed any intermediate deadline's unnormalized payoff from the pulse alone lies between $0$ and $xG_{ij}$ up to the one tie, bounded by $2Mx/m$ for $|Z|\le M$. Waiting throughout gives $Tb_i+xG_{ij}$, and when $G_{ij}\ge0$ the latter dominates the intermediate offers. A prescribed waiter gets $Tu_i+xG_{ij}$. The mover's cap is $\max(0,b_j)$ and its unnormalized payoff is $Tu_j$. These operations are limits of actual independent calendars and preserve absorption. A finite succession of pulses uses the same formulas by continuity of the finite-head cap maps, or by sending each tie bound to zero. Never and every pure finite deadline are included.

Start with owner 1 stopping surely in a diffuse band, followed by a diffuse sure 0 as punishment for its refusal. The latter event has zero prescribed probability. Its sole purpose is to cap 1, who dislikes singleton 0. The starting payoffs are column 1, and the caps agree except at 2, whose cap is zero. Give 2 mass $A/a$, so that owner 0's cap is exactly zero. At this point unnormalized caps 0 and 2 vanish, cap 1 is $BA/a$, and cap 3 is $F+KA/a$. Give 0 a pulse until 3 first hits zero. If instead 1 were allowed just to hit zero, the added mass of 0 would be $BA/(ab)$, making 3's unclipped balance $(A/a)L<0$. Thus 3 strictly precedes 1. At the first hit the two remaining caps are strictly positive. Total unnormalized debtor-2 regret is still $c$. This source concerns the literal full cap, in contrast to the related [finite-cutoff anchor](CODEX_CLASS_FINITE_CERT__MONOCHROMATIC_DUAL_FOR_A_SINGLETON_SIGN_CLASS.md).

## Return from the same continuation

Begin with any such one-debtor continuation with $b_i\ge0$, suffix mass one. Prepend 2 of mass $x=b_0/a$ to exhaust 0. Only 2's unnormalized debt changes, from $d$ to $d+x b_2$. Next prepend 0 of mass

$$y=\min((b_1+xB)/b,(b_3+xK)/e).$$

Both pulses preserve the other three obediences. If the second entry of the minimum is attained, the return is complete, with normalized debt $(d+xb_2)/(1+x+y)$. This is below $d$ exactly when $y d>x u_2$.

If the first entry is strictly smaller, let $v_2=(1+x)b_2+yC$ and $v_3=b_3+xK-ye>0$ be the current unnormalized caps. Both 0 and 1 have cap zero. Prepend 1 with any mass $z\ge v_2/c$ such that $z>v_3/[-(A/a)L]$. This clips only 2's cap to zero, increases its unnormalized debt by $cz-v_2$, and gives 0 cap mass $zA$. Prepend 2 with mass $w=zA/a$ to exhaust 0. Now prepend 0 of mass $t=(v_3+zF+wK)/e$. If 1 were to hit first on this pulse the unclipped 3 balance would be $v_3+z(A/a)L<0$. The actual end has exactly the two desired zeros and positive other caps. The final debt is exactly

$$\frac{d+xb_2+cz-v_2}{1+x+y+z+w+t}. \tag{2}$$

Hence the return beats its input debt exactly when $d(y+z+w+t)>xu_2+cz-v_2$. All five masses and debits refer to the original continuation. When the initial case ties, the three-zero endpoint already lies in the closed face, and one may alternatively use the last three pulses with $v_3=0$ to reach its relative interior.

For an output of a joint head with some negative cap, repeatedly choose a Nash root with continuation equal to the full cap. The new payoff and cap are $F(q,u)$ and $F(q,b)$, where $F$ adds the unconditional exit reward to the blank probability times the input. Thus all debts multiply by the blank probability. Under a positive gap the product of these probabilities is bounded away from zero, so the sum of the absorption probabilities is finite. The caps converge, since their increments are bounded by twice the reward bound times the absorption probabilities. Hazards tend to zero, and the limiting blank root is Nash by closedness, forcing all limiting caps nonnegative. This gives an input to the same return in the closed physical carrier.

## What a true low minimum implies

On the closed face $b_0=b_3=0$, $b_1,b_2\ge0$, the debt attains a positive minimum $m$ under hypothetical failure. At an interior point of the face an exact nonblank cap-Nash head exists for every completion. In fact, if one of $J_{ij}=Z_i(\{i,j\})$ satisfies $J_{ij}\le G_{ij}$ for $\{i,j\}=\{0,3\}$, a sufficiently small single-date pulse of $j$ is Nash. Otherwise lower the two zero continuation values to $-\epsilon$ and select a finite-game Nash root. A sequence approaching blank would have the two positive-cap owners inactive, and the quit-minus-wait difference for either remaining owner is $q_j(J_{ij}-G_{ij})+(1-q_j)\epsilon>0$. Neither could have a small hazard, a contradiction. Compactness and closedness give a nonblank limit. A sure root has zero blank probability and therefore closes the game. The minimum need not be at an interior point of the face.

Suppose a minimizing state has such a proper head. After it and any exact cap-Nash grafts bringing the caps nonnegative, write $d=\alpha m$ for the resulting debt with accumulated blank factor $\alpha<1$. In the direct return branch, minimality gives

$$x(b_2-m)\ \ge\ m(1-\alpha+y).$$

In the five-pulse branch it gives $x(b_2-m)+cz-v_2\ge m(1-\alpha+y+z+w+t)$. These lower bounds are in the direction compatible with positive reentry cost. Tilting by $\theta(u_2)_+$ does not automatically reverse them. For example, if the direct return starts and ends with positive debtor payoff, putting $P=d+\theta u_2$ gives the exact tilted change multiplied by $1+x+y$ as $(1-\theta)xu_2+y(\theta C-P)$. The first term disappears as $\theta\to1$, while the sign of the second is undetermined by (1). The open question is whether a genuine joint output from a minimizing source satisfies a stronger cap bound or gives another return whose debits violate these necessary inequalities.

## The minimum where any obedient child has a nonpositive cap

Let $\mathcal L=\{\min(b_0,b_1,b_3)\le0\}$. Write $m_{\mathcal L}$ and $d_*$ for the one-debtor minima on this set and on the unrestricted carrier, respectively. Both feasible sets are nonempty by the physical source above. Under hypothetical failure, $m_{\mathcal L}>d_*>0$. There is a low minimizer admitting an exact joint head at an interpolated debtor value that leaves all three child caps strictly positive, keeps their debts zero, and strictly reduces the debtor's debt. This conclusion adapts the [low-set argument for a different child sign pattern](CODEX_ESCAPE_ATTACK__UNION_SUBLEVEL_AND_PHYSICAL_RETURN_ON_WITNESS_ONE.md).

Minimize $D_N=d_2+N\sum_{i\ne2}d_i$ on $\mathcal L$ without requiring child obedience, and pass to a convergent subsequence of minimizers. Compactness and comparison with a constrained minimizer give a limiting constrained minimum $m_{\mathcal L}$. Choose $0<t<1$ with limiting $v_2=u_2+td_2\ne0$. At each approximant choose a finite root Nash row for debtor annotation $u_2+td_2$ and child annotations $b_i-\epsilon_N$, with $0<N\epsilon_N<tA/2$, where $A>0$ is the total absorbing-debt lower bound. Blank cannot be Nash since a child has a negative annotation. If $H_i$ is rival survival at the head and $\alpha$ whole survival, raising any annotation by $\delta\ge0$ increases the row's best offer by at most $H_i\delta$ and its mixed assigned value by $\alpha\delta$. Hence the true output debts obey

$$d_i'\le\alpha d_i+(H_i-\alpha)\epsilon_N\ (i\ne2),\qquad d_2'\le\alpha d_2+(H_2-\alpha)(1-t)d_2.$$

As $H_i-\alpha$ is the probability exactly owner $i$ quits, their sum is at most $1-\alpha$. These bounds give $D_N'\le[1-t(1-\alpha)]D_N+N\epsilon_N(1-\alpha)<D_N$. Every output therefore leaves $\mathcal L$.

If these heads converge to blank along a subsequence, then $v_2>0$, so $b_2>0$ and debtor 2 is eventually inactive. All limiting child caps are nonnegative. Every owner with strictly positive limiting child cap is eventually inactive. At small roots all owners have Wait in their support, so each actual child cap after the graft is its Wait offer. Let $S$ be the nonempty set of children with zero limiting cap. If $S$ has one member, that owner faces no active opponent and keeps its nonpositive approximating cap. If $S=\{0,3\}$, any originally nonpositive child faces only its mutually hostile partner and still has nonpositive Wait cap. Both cases contradict leaving $\mathcal L$. In every other case $1\in S$ and all other children in $S$ like singleton 1. At the limiting minimum prepend a short diffuse pulse of 1. The mover stays at zero, the other zero children gain nonnegative caps and the initially positive caps remain positive. The debtor's positive cap stays on Wait, so its debt contracts by the survival factor. This is a strict improvement inside $\mathcal L$, again impossible.

The limit head is thus nonblank. Its child debts are zero and its debtor debt is strictly below $m_{\mathcal L}$, so it leaves $\mathcal L$. No child is sure since that would give zero debtor debt as well. A lone proper child would have $b_i=0$ by mixing and keep cap zero. A lone proper debtor would require $v_2=0$. A lone sure debtor gives $J_{i2}\le G_{i2}$ for every quiet child by their comparisons, and thus a native sure-2 equilibrium up to arbitrary error by the diffuse punishment from donor 1 after 2's refusal, since $G_{21}<0$. This contradicts the positive absorbing gap. Hence genuine joint activity is necessary.

At any unconstrained minimizer all such interpolated heads must be blank, since a nonblank one produces the same strict debt contraction. Taking $t\downarrow0$ gives $u_2\ge0$. All three child caps are positive by $d_*<m_{\mathcal L}$. The first pulse of 2 of mass $x=b_0/a>0$ reaches $\mathcal L$ and gives debt $d_*+xu_2/(1+x)$; therefore $u_2>0$. The following pulse of 0 stays in $\mathcal L$ until either 1 or 3 reaches zero, so also

$$0<m_{\mathcal L}-d_*\le\frac{xu_2-yd_*}{1+x+y}.$$

This is a strict obstruction at a genuine minimum, with the opposite sign from a debt-improving two-pulse return. It leaves open returns using another actual head.

## Trying to change the sole debtor on the same retained tail

Let a finite prefix, with arbitrary joint root hazards, reach its supplied suffix with prescribed probability $\beta$. For each owner $i$, the full output debt satisfies $d_i'\ge\beta d_i$: copy the prescription throughout the prefix and on survival switch to a reply within any given error of the tail cap. Thus a prefix of positive survival cannot turn a positive sole debt of 2 into a positive sole debt of a different player while retaining that actual continuation. The inequality passes to physical carrier limits with $\inf\beta>0$. Vanishing survival can erase the old debt; in that case the altered prefix must control the new debts on its own. The argument does not exclude a joint two-debtor renewal, or an alternative continuation reselected by a separate equilibrium argument.
