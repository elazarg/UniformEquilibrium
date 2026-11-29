# A union of low-cap faces and a physical return on census witness 1

**Status.** Ordinary mathematics. On the entire strict singleton sign class of witness 1, a hypothetical counterexample forces a joint physical exit at a one-debtor constrained minimum and a return from a global one-debtor minimum to the same low set with the three other players fully obedient. The return has a quantifiable positive cost. The strict inequality needed to exclude the class remains open.

All indices below are the original witness labels of the [strict census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). The canonical positive masks are \((2,4,1,1)\). In witness labels the four positive off-diagonal entries are \(G_{03},G_{13},G_{21},G_{32}\). All other foreign singleton entries are strictly negative. \(G\) is centered by subtracting each recipient's own singleton on every nonempty coalition. Higher centered rewards \(Z_i(S)\) and original own levels are arbitrary finite reals. Players use independent private clocks and may replace their full stopping laws, including by Never.

## An actual minimum and its strict joint exit

Suppose the original table fails to have a uniform-equilibrium payoff. Take the compact closure \(K\) of the native prescribed payoffs \(u\) and complete cap vectors \(b\) on actual absorbing calendars, with \(d_i=b_i-u_i\). The [native translation theorem](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md) implies \(\sum d_i\ge A>0\) throughout this carrier. Finite heads act continuously on \(K\). We use the centering and Bellman conventions of the [one-debtor joint exit](CODEX_CENSUS_AUDIT__JOINT_EXIT_WITH_ONE_DEBTOR_AND_NEGATIVE_CHILD_COLUMNS.md). In particular, all children staying fully obedient means equality of their prescription and their unrestricted cap on this physical carrier.

Take \(h=2,C=\{0,1,3\}\) and put
\[
 L=\{b_3\le0\}\ \cup\ \{b_0\le0,\ b_1\le0\}.
\]
Write \(m\) for the minimum of \(d_h\) in \(K\) with \(d_C=0\) on \(L\), and \(d_*\) for the same minimum without \(L\). The census forces \(G^{-1}e_h>0\). The limiting stationary axis calendar with rates proportional to this column gives \(b_C=u_C=0\), so both minima are attained. In particular \(m\ge d_*\ge A\). The second piece of \(L\) allows a return even if the child 3 still has strictly positive continuation. No nonnegative weight on the children has a strictly negative weighted sum on all three child singleton columns, since column 3 pays 0 and 1 strictly positively.

There exists a low minimizer \(X\), a number \(0<t<1\), and a genuine joint Nash head at the intermediate continuation \(v_h=u_h+tm,\ v_C=b_C\). The graft in \(K\) has \(d_C'=0,\ d_h'<m,\ b'_3>0,\ \max(b'_0,b'_1)>0\). Hence \(d_*<m\).

To prove this, minimize \(D_N=d_h+N\sum_Cd_i\) on the same \(L\), and take a subsequential minimizing limit as \(N\to\infty\). Compactness puts this limit at a low minimizer \(X\) with \(d_C=0\). Choose \(0<t<1\) with \(v_h\ne0\). At each approximating input choose a finite Nash head with the corresponding interpolated debtor value and each child cap decreased by \(0<\epsilon_N<tA/(2N)\). Blank fails since a low child has a strictly negative test continuation. With \(\alpha\) the joint blank probability the cap estimates of the one-debtor joint exit give
\[
 D_N'\le[1-t(1-\alpha)]D_N+N\epsilon_N(1-\alpha)<D_N .
\]
Thus all outputs leave the union, at the finite approximants as well.

At a hypothetical blank limit one has \(v_h>0,\ b_C\ge0\) and eventually \(q_h=0\). All players then have Wait in their support at the decreased continuations and Wait is optimal at their actual caps. Take a subsequence in one piece of the union. If \(b_3^N\le0\), row 3 faces only 0 and 1, both strictly negative at their singletons. Its passive exit term is nonpositive for sufficiently small \(q_0,q_1\), since any pair term is \(O((q_0+q_1)^2)\). Therefore \(b'_3\le0\). If \(b_0^N,b_1^N\le0\) and \(b_3>0\), then \(q_3=0\) eventually. Each of 0 and 1 faces only its mutually negative partner and has resulting cap nonpositive. Both conclusions contradict leaving the union. The remaining blank case has all three limiting child caps zero. At this low minimizer \(b_h>0\). Prepending a short diffuse solo interval of 3 preserves zero for the mover and gives 0 and 1 positive observer values. The debtor's cap stays on Wait for a sufficiently short interval and its debt strictly contracts. The result remains low through \(b_3=0\), contradicting the attained minimum.

Hence the limiting Nash head is nonblank, its true child debts vanish, and its debtor debt strictly contracts. It must leave \(L\) by minimality. No child is sure, since then the debtor faces a sure rival and has zero debt as well. A lone proper child \(j\) has input \(b_j=0\). If \(b_3\le0\), a lone 0 or 1 pushes row 3 towards a negative value and a lone 3 retains zero. If \(b_0,b_1\le0\), a lone 0 or 1 retains the two nonpositive values and a lone 3 would retain \(b_3=0\). Thus lone proper children cannot exit. A lone proper \(h\) would require \(v_h=0\). For a lone sure \(h\) its weak blocker can be used as a diffuse refusal continuation, giving vanishing complete absorbing debt as in the one-debtor joint exit. This proves joint activity.

## The return from every global minimum

At any unconstrained minimizer \(d_h=d_*\), every full Nash head at \((u_h+td_*,b_C)\) is blank for every \(0<t<1\), by the same strict contraction on a nonblank head. Thus \(u_h\ge0,\ b_h>0,\ b_C\ge0\). The gap \(d_*<m\) implies \(b_3>0\) and at least one of \(b_0,b_1\) is strictly positive. If there is a zero child, it is alone. A sufficiently short solo interval by that child leaves it indifferent, retains strict positivity for every other cap, and contracts \(d_h\), a contradiction. Thus every child cap is positive.

In backward generation order prepend diffuse solo \(h\) until 0 or 1 first reaches zero. Its total exit and the resulting child caps are
\[
 x=\min_{i=0,1} b_i/(b_i-G_{ih}),\qquad w_i=(1-x)b_i+xG_{ih}.
\]
Child 3 stays positive. All child caps are exact throughout, since each observer value stays nonnegative and its gain from joining one mesh pulse is uniformly \(O(\mathrm{mesh})\). More explicitly a deadline inside a diffuse solo interval of total exit \(s\) collects at most the larger of \(0,sG_{ij}\), up to the mesh error, while a reply continuing to the tail can earn \((1-s)b_i+sG_{ij}\). Taking the maximum proves the claimed observer formula whenever the intermediate wait values stay nonnegative and the input cap is nonnegative. The debtor's cap stays \(b_h>0\), and its prescription becomes \((1-x)u_h\). Its new debt is \(d_*+xu_h\). It follows now that \(u_h>0\), since otherwise this physical point would still be a global minimizer with a zero child. Compactness gives uniform strictly positive floors on \(u_h\) and the child caps over the global minima of this fixed game.

If both 0 and 1 reach zero together, take \(y=0\) and stop in \(L\). Otherwise let \(j\) be the first zero and \(l\) the other child among 0 and 1. Prepend diffuse solo \(j\) until \(l\) or 3 reaches zero, at
\[
 y=\min_{i=l,3}w_i/(w_i-G_{ij})\in(0,1).
\]
Both singleton receipts here are negative. The mover remains at zero, all other child caps remain exact, and the endpoint is in \(L\). The limiting full debtor cap on this second leg is \(\max\{y(G_{hj})_+,(1-y)b_h+yG_{hj}\}\). Consequently, for every one of the original global minimizers,
\[
 m\ \le\ (1-y)(d_*+x u_h)
       +[y(-G_{hj})_+-(1-y)b_h]_+ .                       \tag{1}
\]
At a tie \(y=0\) the formula is independent of \(j\). With \(j=1\) clipping is impossible and \((1-y)x u_h>y d_*\) is necessary. A cost lower bound on these minima does not give a contradiction.

On absolutely continuous normalized backward pulse paths with rates \(z_i\ge0,\ \sum z_i=1\), a child-obedient diffuse path from this positive source is forced until its first contact with \(L\). Indeed \(b_C'=G_{C\bullet}z-b_C\), \(b_C\ge0\), and \(z_i b_i=0\) for children. Before contact only \(h\) may act while all children are positive. At the first singleton zero \(j\) and while \(b_3>0\), row \(j\) receives negative contributions from \(h,l\) and zero from itself. Hence it stays zero and \(z_h=z_l=0\) almost everywhere, forcing precisely the second leg. A joint atomic head, which prices the actual higher rewards, is outside this path calculation.

## Varying the loss attached to the debtor's payoff

Let \(M_h\) bound the positive part of the debtor's exit rewards and use the cost \(\Phi_\theta=d_h+\theta(u_h)_+\), \(0\le\theta<1\). For sufficiently small positive \(\theta\), let \(m_\theta,d_\theta^*\) denote its low and global minima subject to \(d_C=0\). Then \(m_\theta>d_\theta^*\), and every global minimizer still has positive child caps and \(u_h>0\). In fact \(m_\theta\to m,\ d_\theta^*\to d_*\) by uniform convergence on \(K\), and every cluster point of the new global minima minimizes the original objective. Thus both conclusions follow directly by compactness, without requiring a new Nash selection.

For a no-clipping return with \(j=1\), the exact final \(\Phi_\theta\) gives
\[
 0<m_\theta-d_\theta^*
 \ \le\ (1-y)(1-\theta)x u_h-y(d_\theta^*-\theta G_{h1}).  \tag{2}
\]
The input \(x,y,u_h\) here belong to this tilted global minimizer. More generally the proof of a nonblank joint exit from the low set still applies at any \(\theta\) with \(0\le\theta<1,\ \theta M_h<A\). Choose \(t\) with \(\theta M_h<tA\) and \(v_h\ne0\) at the low limiting minimizer. The positive part of the true debtor prescription after any head is at most \(\alpha(u_h)_++(1-\alpha)M_h\). The penalized objective \(\Phi_\theta+N\sum_C d_i\) therefore contracts by at least \((1-\alpha)(tA-\theta M_h-N\epsilon_N)\). In the all-zero blank case the diffuse solo 3 pays the debtor negatively, so both its debt and its positive prescription part are at most \(1-s\) times their former values for sufficiently small total exit \(s\). All the other blank exclusions are unchanged. This argument provides no approach to \(\theta=1\) when the raw debtor rewards are large.

## Exact positive-output calibration

Take the native singleton rows
\[
 G=\begin{pmatrix}0&-1&-1&3\\-1&0&-1&2\\-1&2&0&-1\\-1&-1&2&0\end{pmatrix}.
\]
The thin stationary axis probabilities \(p=(3,7,5,4)/19\) give \(u_h=7/19,\ b_h=1/2,\ d=5/38,\ u_C=b_C=0\). Put \(v_h=33/76\) and \(v_C=0\). Choose \(W_0=2,W_1=W_3=1,W_2=H>1\). Besides the singletons set every higher entry zero except
\[
 Z_i(I-i)=8W_i-\sum_{j\ne i}G_{ij}-v_i,\qquad Z_i(I)=8W_i .
\]
At the head \(q_i=1/2\) every player's two pure offers at the intermediate continuation are both \(W_i\). The graft to the actual axis seed hence has \(U_C=B_C=W_C\). Its actual debtor cap and payoff are
\[
 B_h=H+(b_h-v_h)/8,\qquad U_h=H+(u_h-v_h)/16,\qquad B_h-U_h=3d/32 .
\]
The exit from \(L\) is strict, all four players mix, and its debt strictly improves. The physical return from this output has \(j=1,x=1/2,y=1/3\) with no clipping, so its final debt is \((2/3)(3d/32+U_h/2)\). This diverges as \(H\to\infty\) while the input debt, output debt and three output child caps all stay fixed. Thus no sign-only estimate of the required return loss follows from an actual strict joint exit, even with distinct zero-hitting times and positive payoff on the debtor. These contracts need not be global minima. Indeed the all-sure grand coalition is an exact equilibrium of every calibration table: solitary refusal facing three sure rivals gets \(8W_i-\sum_{j\ne i}G_{ij}-v_i\le8W_i\). This remains true if one arbitrarily changes the participating triple \(Z_1(123)\).

A global return below the low minimum, or an exclusion of these losses via another attained optimality condition, is the remaining class question.

## A two-dimensional price maximum with a designated debtor

A different choice \(h=1\) lets two individually specified native prices vary in one game family,
\[
 P=Z_1(23),\qquad J=Z_1(123).
\]
All other entries, including all original singletons, stay fixed. If the original table fails, the census gives \(G^{-1}e_0>0,\ G^{-1}e_1<0,\ \det G>0\). On \(S=123\) put \(D=\det G_{SS}=\det G\,(G^{-1})_{00}>0\). The cofactors in column 1 of the triple inverse have numerators \(-G_{23}G_{32},G_{23}G_{31},G_{32}G_{21}\), all strictly positive. For \(w=G_{SS}^{-1}e_1\), block elimination gives the strict outsider slack \(G_{0S}w=-\det G\,(G^{-1})_{01}/D>0\).

The whole exterior of a bounded set in the \((P,J)\)-plane has a stationary exact equilibrium, for any fixed other higher rewards. Here is the sign-reversed application of the [two-signed-reward exterior](../exports/TWO_SIGNED_REWARDS_FROM_A_SINGLETON_MATRIX.md). Write \(K=\max(|P|,\sqrt{|J|})\), take scaled hazards \(z/K\), and pass to a subsequence so \(p=P/K,\ j=J/K^2\) converge with \(\max(|p|,|j|)=1\). After scaling the stationarity field its limit is \(Gz+e_1z_2z_3(p-j\sum_{k\ne1}z_k)\). The full positive ray \(d=-G^{-1}e_1\) has target \(-1\), and the triple ray \(d=w\) has target \(+1\). Along either ray \(z=r d\) the scalar row divided by \(r\) equals that target plus \(r d_2d_3(p-jr\sum_{k\ne1}d_k)\). The signs near zero are opposite and the large finite-\(r\) signs are the same. Each transverse subsystem is invertible since the diagonal inverse element at 1 is nonzero. Solve the exact transverse rows continuously on a compact interval of positive radii between strict endpoints, keeping the triple outsider strict. The sign change on one support yields an exact root for each large index, giving the asserted uniform exterior by subsequence contradiction. At least three owners have positive stationary hazards, so every unilateral reply absorbs geometrically.

Over the compact annotation closure of native absorbing calendars with zero other-player debts, minimize the unrestricted debtor regret \(F(P,J)\). The closure is formed by keeping the debit-independent three regrets, the debtor's base payoff and its two actual incidences, and the closed convex hull of the three-dimensional reply menu (base payoff, passive-pair incidence, joining-triple incidence). All quantities are bounded, so Hausdorff compactness and the support-function formula give continuity and local uniformity at finite prices. The full-clock compact carrier or its absorbing equivalent is available here: a profile with a quiet owner on a geometric exterior can be approximated with all marginal clocks finite and vanishing error using the other-player geometric absorption. Thus \(F\) vanishes in the exterior. At the stipulated failing table it is positive by the absorbing transfer, so there is a positive global maximum on the plane. In the calibration above \(F\) is zero for the entire plane. The grand sure outcome survives changes in both prices because neither entry enters a player's comparison there. At every positive value of this native objective the native minimum total absorbing debt is also strictly positive by compactness. Thus the four fixed zero-column signed translations of this price table are genuine original counterexamples by the singleton-column identity. No conclusion about the original unshifted own levels at a modified price is needed.

There is a useful chronology constraint at this genuine maximum. For fixed rival laws let
\[
 a_t=\Pr(T_2=t)\Pr(T_3=t)\Pr(T_0>t),\qquad t<\infty .
\]
The exposure vector of \(h\)'s pure deadline \(t\) is
\[
 v(t)=\left(\sum_{s<t}a_s,\ a_t\right),\qquad
 v(\mathrm{Never})=\left(\sum_s a_s,\ 0\right).
\]
The conditional annotations use unconditional marginal clocks here, so these probabilities include survival to the actual date. Prescribed exposure \(\mu\) is the mixture of these same vectors by \(h\)'s law.

For every unit price direction \(n\), some minimizing annotation at the maximum has a best response with \(n\cdot(v-\mu)\le0\). To see this take minimizing annotations at the price displaced by \(\epsilon n\), and use their best responses at the original price as lower supports. Compactness and \(\epsilon\downarrow0\) give the assertion. It implies the convex hull of the union of the minimum-law maximizing exposure differences contains zero. With identical rival clocks along realizing sequences, one may privately mix the debtor marginals of minima: each child's true debt is a supremum of affine differences, hence remains zero in the limit, while the debtor prescription is affine and its cap unchanged. Consequently if the exposure convex hull already contains zero within a single *common rival realization* of minimizing laws, one actual limiting minimum has a gaining mixed reply preserving both marked probabilities. The cap and its complete maximizing face are identical on that common realization. One can mix the rows' best responses with the same convex weights used for the debtor marginals, and compactness reduces the plane exposure comparison to at most three types. This argument does not mix two unrelated rival calendars.

On a line of fixed \(P\) through a positive price there is also a price where every minimizing law has positive prescribed triple mass bounded below by the same \(\eta>0\). Indeed \(F(P,\cdot)\) is 1-Lipschitz with zero ends. On its decreasing side choose a differentiability point with derivative below \(-\eta\). Every touching convex pure-menu envelope has the derivative in its slope interval, hence some best reply has triple incidence at most \(\mu_J-\eta\). On actual approximating profiles put \(z_t=\Pr(T_1=t)a_t\). Hölder on the three participant atom sequences gives \(\sum_t z_t^{1/3}\le1\), so \(\sup_t z_t\ge(\sum_t z_t)^{3/2}\). Thus a reached date on each realizing sequence has limiting original prescribed triple mass at least \(\eta^{3/2}\). In particular both rival collision and actual debtor survival to a common date are present on these minima, with no counterfactual replacement.

The two-price neutral alternative excludes a concrete class of physical sources quantitatively. Fix a minimizing annotation with a reply preserving both marked incidences and giving gain \(M>0\) at the chosen price. Write \(R\) for the largest absolute debtor reward on that table. Along a realizing sequence choose any finite dates \(t_n\) with \(a_{t_n}\ge a>0\). Then
\[
 \liminf_n \Pr(\text{first rival exit is finite and occurs outside }t_n)
 \ \ge\ \frac{M}{R(2+4/a)}.
\]
Indeed let \(\delta_n\) be the probability on the left before taking limits. In the law of the first rival exit, temporarily move just that exceptional mass to Never. This is a linear calculation of offers; the modified law need not be supplied as an independent physical calendar. Every native deadline's monetary offer changes by at most \(R\delta_n\) since on paths thus moved its new reward is zero. Each exposure coordinate changes by at most \(\delta_n\). In this comparison the three deadline types before, at and after \(t_n\) have exposures \((0,0),(0,a_{t_n}),(a_{t_n},0)\). Never belongs to the last type, since the native own singleton pays zero. The two transformed exposures of the prescription and the gaining reply are within \(2\delta_n+o(1)\) of one another, so their probabilities on each of the last two types differ by at most \((2\delta_n+o(1))/a\). Within each type monetary payoff is constant, and it is zero before \(t_n\). Together with the two monetary approximation errors this proves the bound. In particular even if some rivals have arbitrary late private clocks after others absorb, a positive-mark neutral source cannot concentrate the *first rival exit* on one common date and Never. This is a constraint at a true positive maximum. The outstanding cases have distinct rival calendars on the two sides of the price optimum, no marked collision, or rival exits on additional dates. The estimate does not compare the different-debtor minima in (1).
