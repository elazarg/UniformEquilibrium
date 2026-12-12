# Coupled entry prices on witness one

Independently reviewed ordinary mathematics. [Review of both exterior results](../feedback/CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE__BY_CODEX_CADENCE.md). No Lean check. The full W1 class is open. Fix all signed original rewards except the four centered entries
\[
 A=Z_0(01),\quad B=Z_0(03),\quad C=Z_0(013),\quad D=Z_3(03).
\]
Assume all four are nonnegative. At every hard printed W1 singleton magnitude there is a finite threshold, depending only on the fixed data, such that the original game admits a stationary absorbing equilibrium whenever \(\max(A,B,C)\) exceeds the threshold. The bound is uniform over the entire nonnegative half-line for \(D\). There is a further singleton sector in which the same assertion holds with \(\max(A,B,C,D)\). These are sufficient conditions on the obstructed four-price fiber, with no assertion for its bounded interior.

Write \(G_{ij}=Z_i(j)\) for the singleton matrix. The hard W1 signs are \(G_{01},G_{02},G_{10},G_{12},G_{20},G_{23},G_{30},G_{31}<0\) and \(G_{03},G_{13},G_{21},G_{32}>0\). The [inverse-column census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) gives \(v=G^{-1}e_0>0\) on the hard branch; if the singleton necessities fail any higher rewards admit UE. The actual generic reduction is `finFourSingletonSign_mem_strictClasses_of_generic_noUniform` (Research/Quitting/FinFourCompleteSingletonReduction.lean).

For a stationary vector of hazards \(q\), write \(F_j=P_j-(1-H_j)Q_j\), where \(P_j\) is the unconditioned passive award over nonempty rival sets, \(H_j\) the probability of no rival draw and \(Q_j\) the expected award from quitting. Proper indifference is precisely \(F_j=0\). Centering makes \(F(0)=0\) and its derivative there is \(G\). At \(q=p(u,1,y,z)\) the scaled residual \(F/p\) extends polynomially through zero. Rows 1 and 2 do not see the four prices. On the bottom \(p=0\) their solution is
\[
 z(u)=(G_{21}+G_{20}u)/(-G_{23}),\qquad
 y(u)=(G_{13}z(u)+G_{10}u)/(-G_{12}).
\]
Both are strictly decreasing and positive at \(u_*=v_0/v_1\), since there they equal \(v_3/v_1,v_2/v_1\). Choose \(U>u_*\) sufficiently close that both remain positive through \(U\). The two-by-two Jacobian in \((y,z)\) is invertible, with determinant \(G_{12}G_{23}\). The implicit function theorem and compactness of \([0,U]\) give common continuous positive solutions \(y(p,u),z(p,u)\) near that segment, agreeing on overlaps by local uniqueness. Shrink the positive upper cutoff \(b\) to keep every hazard strictly below one.

On that strip set \(f_j=F_j/p\) after substitution. All four variable prices enter with nonpositive coefficients. The first three affect only \(f_0\); the fourth affects only \(f_3\), with coefficient zero on the left edge \(u=0\). At the bottom \(f_3=G_{31}+G_{30}u+G_{32}y(u)\) strictly decreases through zero at \(u_*\). The bottom \(f_0\) there equals \(1/v_1>0\). For the baseline four zero prices, shrinking \(b>0\) thus makes \(f_3\) positive on the left edge and negative on the right. Those signs hold for all allowed prices. On the top \(p=b\), the coefficients of all three prices in \(f_0\) are strictly negative uniformly, since hazards 1 and 3 are strictly positive and all hazards are proper. Hence a finite bound on \(\max(A,B,C)\) suffices for strict top negativity at every \(u\).

A rectangle lemma now gives a common interior zero. Indeed the left and right edges have opposite strict signs of \(f_3\), and the bottom \(f_3\) has its only zero where \(f_0>0\). Replace \(f_0\) by \(1-2p/b\) using a straight boundary homotopy, which preserves nonvanishing on both horizontal edges at zeros of \(f_3\). Then replace \(f_3\) by \(1-2u/U\) the same way using the strict vertical signs. The final boundary map has nonzero winding. Every resulting interior zero has all hazards strictly between zero and one. Each player's rival clocks absorb geometrically even after an arbitrary unilateral replacement. Since every deadline mixes the same two optimal stationary offers, all behavioral deviations are covered and the profile's fixed absorbing payoff transfers to uniform finite horizons at the original signed levels.

For an additional sector, suppose
\[
 G_{01}+G_{02}y(0)+G_{03}z(0)<0 .
\]
This is precisely the previously studied sector $S<0$, because the left side equals $G_{21}S/(-G_{23})$. [W1 magnitude regions](ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE.md#all-active-joining-prices-at-the-printed-matrix-and-a-magnitude-region)

On the top, by shrinking \(b\) the baseline \(f_0\) is strictly negative on a fixed neighborhood of \(u=0\). This persists under the three nonnegative prices. On the rest of the top the coefficient of \(D\) in \(f_3\) is uniformly strictly negative, since \(q_0>0\) and both other rival hazards are proper. Hence for sufficiently large \(D\), every top zero of \(f_3\) has \(f_0<0\), which is all the winding proof used. Under this singleton inequality the unresolved portion of the nonnegative four-price fiber is bounded. Without it, can the single unbounded \(D\) direction still always be removed?

## Eighteen independent signed changes from any base table

Fix arbitrary finite rewards with the hard singleton matrix above. Allow these eighteen nonnegative changes in any combination.

- In row 0, lower each of the four passive nonsingleton rewards, and raise each of the seven participating nonsingleton rewards.
- In row 3, lower its passive rewards on \(01,02,012\), and raise its participating rewards on \(03,013,023,0123\).

The top bound now applies to the largest **single change** in the eleven row-0 coordinates, uniformly in all other seventeen changes. At \(S<0\) it applies instead to the largest of **all eighteen** changes. All thresholds depend only on the fixed base table. No relative magnitude conditions are required.

Indeed each passive reduction in row \(j\) enters \(f_j\) with coefficient minus the probability of that exact rival set divided by \(p\); each participating increase has that coefficient multiplied by \(1-H_j\) for the set of partners. Every new row-0 change is therefore strictly decreasing uniformly along the top, even when \(u=0\). Each chosen row-3 change requires player 0 among the rival draws, so its coefficient vanishes on the entire left edge, is nonpositive on the right and is strictly negative on the top away from the left corner. The full bottom is unchanged by every finite change, since its linearization uses only the singleton matrix. The previous rectangle proof applies with these 18 coefficients even if the base rewards themselves have arbitrary signs.

## A common exterior for two complete rows

From any fixed finite base, allow the above eleven independent changes in row 0 together with eleven independently sized changes in the opposite direction in row 1 (raise passive higher receipts and lower participating higher receipts). A single sufficiently large change among the 22 ensures a proper stationary equilibrium, uniformly over the other 21 nonnegative changes.

Keep the parameterization \(q=p(u,1,y,z)\), but now solve the unchanged rows 2 and 3. On the bottom this gives
\[
 z=(G_{21}+G_{20}u)/(-G_{23}),\qquad y=(-G_{31}-G_{30}u)/G_{32}.
\]
Here \(z\) strictly decreases, \(y\) strictly increases, and both driver residuals \(g_i(u)=G_{i0}u+G_{i1}+G_{i2}y+G_{i3}z\), for \(i=0,1\), strictly decrease. At the ratio \(u_1=v_0/v_1\) of \(v=G^{-1}e_0>0\) we have \(g_1=0<g_0\); at the ratio \(u_0=w_0/w_1\) of \(w=-G^{-1}e_1>0\) we have \(g_1<0=g_0\). Thus \(0<u_1<u_0\). Both solved hazards are positive throughout \([0,U]\) with \(U\) slightly greater than \(u_0\). The bottom Jacobian in \((y,z)\) has determinant \(-G_{23}G_{32}\ne0\); as above we get a uniform strip of true positive solutions. For small fixed top \(b>0\), on the left \(f_1>0\) and on the right \(f_0<0\) at base prices. Changes preserve both signs. On the top every row-0 coefficient is uniformly strictly negative. The baseline row-1 residual is uniformly positive on a fixed neighborhood of the left edge, and all changes preserve it there. On the compact rest of the top every row-1 coefficient is uniformly strictly positive. If a single change is sufficiently large then either \(f_0<0\) everywhere on the top or \(f_1>0\) there. The bottom is independent of all finite changes.

To check the index use the invertible output coordinates \((f_0+f_1,f_0-f_1)\). On bottom, the strictly decreasing sum crosses zero once between \(u_1,u_0\), with strictly positive difference. On the other three edges the transformed curve avoids the closed positive vertical ray: on the ray one has \(f_0\ge0\ge f_1\), contrary to the indicated strict edge bounds. A closed boundary curve with one transverse intersection with this ray, away from the ray's endpoint, has nonzero winding. All four hazards at the interior zero are strictly positive and proper.

## All selected inverse columns at a common exterior

More generally, for any invertible singleton matrix and any collection of rows with \(v_i=\sigma_iG^{-1}e_i>0\) for some \(\sigma_i\in\{-1,1\}\), lower each of their four passive higher entries by \(\sigma_i c\), and raise each of their seven participating entries by \(\sigma_i c\), taking all the \(c\)'s independently nonnegative. From any fixed finite original base, whenever the largest single change is sufficiently large the changed game has an exact full-support stationary equilibrium. The threshold depends only on the base table. W1 thus allows 33 independent changes in rows 0,1,2, with signs \(+,-,+\); W9 allows 44, with all signs positive. These are oriented regions, and the result gives no bound independent of a changing transverse base.

The [eleven-entry sign-selected theorem](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#negative-inverse-columns-and-reference-rewards-of-both-signs) already treats all eleven entries in these rows at a zero unselected baseline. The claim here is the common exterior from an arbitrary fixed base, including a large change in just one participating pair. This uses the [positive-column cone construction](../revisit/POSITIVE_GRAND_REWARDS_AT_EVERY_SCALE.md) including the participating pair terms, as in the [W9 exterior construction](ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md). A direct proof gives the uniformity. For \(q\) a vector of proper hazards, write
\[
 q-G^{-1}F(q)=B(q)+\sum_i v_i \sum_T c_{iT}a_{iT}(q).
\]
Here \(B=q-G^{-1}F_{\rm base}=O(\|q\|^2)\); a passive coefficient \(a_{iT}\) is the probability of the exact rival coalition at that date, and a participating coefficient is the probability of the exact partner set times \(1-H_i\). All coefficients are strictly positive on the full proper interior and of order at least two at blank.

Take \(E=\{y:\sum y_i=1,\ y_i\ge d\}\) with \(d>0\) so small that every normalized positive column has minimum component at least \(4d\), and let \(w\) be the uniform probability vector with components also at least \(4d\). At \(q=r y\), let \(L=(q-G^{-1}F(q))/r\), with continuous extension zero at \(r=0\) for each fixed finite price vector. Let \(s=\mathbf1^\top L\) and \(N=L+(1-s)_+w\). On \(E\times[0,b]\) for a sufficiently small fixed \(b>0\), each coordinate of \(B(ry)/r\) is arbitrarily small independently of every change. Writing \(a\) for the sum of the nonnegative column contribution to \(L\), this gives \(|s-a|\le4\epsilon\) and
\[
 N_i\ge4d[a+(1-s)_+]-\epsilon
 \ge4d\max(1,s)-(1+16d)\epsilon .
\]
Since \(\sum_i N_i=\max(1,s)\), choose \(\epsilon\) small to obtain \(N/(\sum N_i)\in E\) throughout. At \(r=b<1\), every coefficient has a strictly positive minimum on \(E\), so \(s>1\) uniformly when any one change is sufficiently large. The continuous self-map on \(E\times[0,b]\) sending \((y,r)\) to
\[
 \left(N/(\sum N_i),\;\operatorname{proj}_{[0,b]}(r+1-s)\right)
\]
has a fixed point. Neither radial endpoint is fixed, since \(s=0\) on the inner face and \(s>1\) on the outer face. At an interior fixed point \(s=1\), \(y=L\), hence \(F(ry)=0\). All hazards are positive and proper as required.

## A physical three-player entrance when the spectator strictly prefers to join

Use the printed W1 matrix. In native units all passive rewards are the sums of the corresponding singleton entries. Give every participating nonsingleton entry the common positive value \(\tau\), except for \(Z_3(03)=(1+\delta)\tau\) with any fixed \(\delta>0\). The pair-only entrance with common active prices no longer satisfies the asymptotic row-3 comparison when both pair hazards have that same decay rate and the other spectator price is at its old threshold. An entrance on which players 0,1,3 are genuinely indifferent is available for all sufficiently small \(\tau>0\) at each fixed \(\delta\). The following is the local part of a joint construction with CODEX_CADENCE. The terminal pair adjustment and macro return are supplied in [the W1 calendar notebook](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md).

Write \(x=(p,q,v)\) for the next date's hazards in the order \(0,1,3\); player 2 is quiet. Each previous hazard triple \(z\) solves
\[
 \tau m(z)-G_{013}z-H(z)\tau m(x)=0,
\]
with \(H\) the diagonal rival-survival matrix and
\[
 m(x)=(q+v-qv,\;p+v-pv,\;(1+\delta)p+q-(1+\delta)pq).
\]
These are all three true physical indifferences. The derivative in \(z\) at \(\tau=0,z=0\) is \(-G_{013}\), invertible. Hence locally the backwards map \(z=\Psi(\tau,x)\) is analytic with \(\Psi(0,x)=\Psi(\tau,0)=0\). Its expansion satisfies, uniformly in a small ball,
\[
 \Psi(\tau,x)=\tau Bx+O_\delta(\tau\|x\|(\tau+\|x\|)),\qquad
 Bx=\big(p+(2\delta p+v)/5,\;
 q+(3\delta p-v)/5,\;(\delta p-2v)/5\big).
\]
Indeed \(B=(-G_{013})^{-1}m'(0)\); analyticity and the two exact zero slices give the indicated bound with its factor \(\|x\|\).

Fix any \(M\ge3\) and consider \(0\le v\le\delta p/3,\;0\le q\le M p\). At nonzero inputs the linear image lies strictly inside this cone. Normalizing \(p=1\), its first coordinate is at least one, its third at least \(\delta/15\), and its third divided by its first is at most \(\delta/(5+2\delta)<\delta/3\). The second coordinate is at least \(8\delta/15\), and \(M(Bx)_0-(Bx)_1\ge(2M-3)\delta/5\). These strict margins on the compact angular section survive the displayed perturbation for sufficiently small \(\tau,\|x\|\). Moreover \(\|\Psi(\tau,x)\|\le C_{\delta,M}\tau\|x\|\). Thus any sufficiently small nonzero input in this cone generates a summable infinite backwards sequence of proper positive three-player pulses. Short finite truncations of the sequence have an entrance annotation tending to zero in each active row. On a macro root tube the limiting row-2 entrance must still satisfy its original passive comparison.

For the first backwards triple following a last pair with probabilities \(p_0,q_0\), the proposed last-pair annotation is \(\tau(q_0,p_0,(1+\delta)p_0+q_0)\). Replacing \(\tau m(x)\) in the implicit equation by this annotation gives the leading solution \(\tau B(p_0,q_0,0)+O(\tau^2)\) uniformly for bounded \(p_0,q_0\). On a compact interior macro tube \(p_0,q_0\) stay positively bounded below; choose \(M\) larger than 3 and an upper bound on \(q_0/p_0\). Then the first backwards triple is already strictly in the cone, and sufficiently small to iterate the physical map above. The row-3 terminal annotation exceeds its actual last-pair Quit offer by \(\tau(1+\delta)p_0q_0>0\). The auxiliary enlarged terminal annotation requires the macro equations to produce this very value for the actual quiet 3; it cannot simply be inserted as a transfer.

## An arbitrary absolute premium for joining 0 on the printed matrix

Fix **any finite** \(D>0\). At the printed singleton matrix give each passive coalition its additive singleton receipt, set \(Z_3(03)=D\), and give every other participating nonsingleton receipt the common value \(\tau\). There is an original uniform-equilibrium payoff for every sufficiently small positive \(\tau\), with the threshold allowed to depend on \(D\). All original own levels are arbitrary. This handles a fixed large absolute joining reward as the other premiums go to zero.

Use solo 2 with aggregate hazard \(s=2t/(1+2t)\), then solo 3 with hazard \(t\), then a reverse accumulation of triple \(013\) pulses ending just before a single physical solo-1 pulse. The last pulse immediately precedes the next solo 2. The desired entrance at the accumulation is \((0,0,t/(1-t),0)\). Thus the desired solo-3 starting value is \((3t,2t,0,0)\), and that at solo 2 is \(b=(y,0,0,2s)\), \(y=t/(1+2t)\). On the last solo-1 pulse choose its hazard \(h\) of odds \(y/(1+\tau)\). Row 1 mixes at zero and quiet 0 is indifferent, with native value \(\tau h\). Row 2 waits for \(2h\), at least its offer \(\tau h\) if \(\tau<2\). Row 3 waits for \(b_3^*=2s(1-h)-h\); this exceeds its offer \(\tau h\) because \(2s>y\). In particular the value \(b_3^*\) really can be used on the preceding date, and the large price \(D\) is invisible at this solitary final pulse.

Write \(z=(p,q,v)\) for the triple's 0,1,3 hazards, \(H(z)\) for the diagonal matrix of their rival survival, and
\[
 Q_\tau(z)=(\tau(q+v-qv),\;\tau(p+v-pv),\;Dp(1-q)+\tau q).
\]
Its true triple indifference input is \(I_\tau(z)=H(z)^{-1}(Q_\tau(z)-G_{013}z)\). Start from the last pulse's input \((\tau h,0,b_3^*)\); invert \(I_\tau\) once to produce the last triple, then iterate \(z\longmapsto I_\tau^{-1}(Q_\tau(z))\) backwards. The following checks establish the relevant branches and their uniform convergence on \(1/100\le t\le4/5\), with \(D\) fixed.

At \(\tau=0\) each input has form \((0,0,B)\) with \(B>0\). Both zero equations force \(p=2v,q=3v\). The remaining equation has the unique solution \(0<v<1/3\) to
\[
 B=\frac{5v}{(1-2v)(1-3v)}+\frac{2Dv}{1-2v}.
\]
The right side increases strictly from zero to infinity and has positive derivative throughout. The next backwards input is \(B'=2Dv(1-3v)\le \rho B\), where \(\rho=2D/(5+2D)<1\). Also \(B-B'=5v+(1-(1-2v)(1-3v))B\ge5v\). Initially \(B=b_3^*=3h\) with \(h=t/(1+3t)\). These estimates give uniformly summable hazards and show that a common finite number of iterations gets the entire \(t\)-interval into any prescribed small neighborhood of zero. The first two rows of \(DI_0\) on this curve are the first two rows of \(-G_{013}\) divided by the corresponding positive rival survivals, since their numerators vanish. Their simultaneous kernel is the span of \((2,3,1)\). The third derivative on this vector is the strictly positive derivative of the displayed scalar. Thus the required local inverses exist at every finite step, including at zero, and the finite sequence of branches persists continuously under small \(\tau\), uniformly on the compact \(t\)-interval.

Near zero set \(\Phi_\tau(z)=I_\tau^{-1}(Q_\tau(z))\) with \(\Phi_\tau(0)=0\). Its derivative at \(\tau=0,z=0\) sends \((p,q,v)\) to \((2,3,1)Dp/(5+2D)\): the input derivative is \((0,0,Dp)\), and the preceding scalar equation has derivative \(5+2D\). For \(p>0,\;p\le q\le2p,\;p/3\le v\le2p/3\) the image direction is strictly inside these bounds and its 0-hazard is \(\rho p\). By continuity of the derivative on the compact angular section \(p=1\), the nonlinear map on sufficiently small vectors in this cone at sufficiently small \(\tau\ge0\) remains strictly inside, with its 0-hazard at most \((1+\rho)p/2\). Choose the finite-cut step above strictly inside this small neighborhood; at \(\tau=0\) its hazards are positive and satisfy the cone strictly. Compactness allows the cut point to remain there for all sufficiently small positive \(\tau\). The entire iterated triple sequence is consequently proper, positive and uniformly summable. Its three true active values tend to zero at the accumulation entrance.

Compute the quiet-2 values backwards on these triples, starting from its final solo-1 value \(2h\), using the passive numerator \(-p+2q-v\) and the survival of all three rivals. Let \(U_\tau(t)\) be the entrance limit. It exists and is continuous in \((t,\tau)\) by the uniform tail estimate. At \(\tau=0\) the passive numerator is \(3v>0\), and the reach to the solo-1 pulse is at least \(1-6\sum v\ge1-18h/5\). Hence at \(t=1/100\), \(U_0(t)\ge2h(1-18h/5)>t/(1-t)\). At \(t=4/5\) one has \(U_0(t)\le2<4\), since every row-2 native passive outcome pays at most two. The same strict crossing persists for every sufficiently small \(\tau>0\), giving a root \(U_\tau(t)=t/(1-t)\).

The original quiet-2 tests hold at every triple of this root. At \(\tau=0\) the positive last-pulse value \(2h\) and strictly positive aggregate survival give a uniform positive lower bound for all these native values over the compact \(t\)-interval: the log survival sums converge uniformly, and each factor is strictly positive. This lower bound persists at small \(\tau\) by finite-step continuity and the uniform summable tail bound; the actual forced offers are at most \(\tau\). The same facts justify the comparison on the limiting entrance without identifying it as a physical first pulse.

Fix one root before choosing the accuracy. Subdivide the two solo phases and finitely truncate the earlier end of the triple sequence. Every quiet solo value interpolates between its two nonnegative endpoints; a finite solo-substep offer is at most its hazard times the largest fixed entering award. The sole-1 date and all included triples have the true physical comparisons proved above. The only unmatched continuation is at the truncated entrance; its mismatch tends to zero. Even a unilateral replacement leaves at least one of the two aggregate solo hazards intact per period. Summing the seam error over a geometric bound and charging a finite stopping deadline only its single immediate-offer error gives full terminal vanishing regret; private mixtures and Never obey the same bounds. The fixed target is the own-level vector plus \(b\). Each fixed finite periodic approximation transfers uniformly over unilateral replacements to long finite horizons by that same geometric absorption. No uniform threshold in \(D\) or claim about remaining arbitrary W1 tables follows here.

## A complete freely specified observer row on the printed return

Keep the printed singleton magnitudes. Preassign **all eleven** higher receipts of row 2, with no inequality on any of them. In each of rows 0,1,3 preassign arbitrarily all seven higher receipts at coalitions containing 2. This gives 32 individually unrestricted higher receipts. On the remaining entries use the preceding printed passive and participating data, including the independently variable \(D=Z_3(03)\). There are \(D_0<\infty,\tau_0>0\) depending on the fixed row-2 data such that every \(D\ge D_0,\;0<\tau<\tau_0\) gives an original uniform-equilibrium payoff. The threshold does not depend on the 21 unspecified-by-the-arm receipts of the other three owners or on any signed own levels. In particular the observer's passive and participating triple and grand values can have either sign and any finite magnitude, selected before these thresholds.

Use the [uniform large-price scalar inversion](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md) on the fixed interval \(1/100\le t\le4/5\). The three active players, their immediate inputs at the last singleton-1 pulse and all their subsequent accumulative triple indifferences are unchanged by the new prices. They only ever encounter a nonsingleton involving 2 as an outsider's immediate offer in an increasingly fine solo-2 phase. Such errors tend to zero for each finite table.

For clarity, let \(p,q,v\) again denote the three successive hazards in one triple row. In the large-price proof the input in row 3 is bounded by \(3/4\), decreases by at least \(p+q\) backwards, and is at least \(Dp/(1-p)\). Also \(v\le p\le q\) and \(p+q\le3/4\). Consequently \(p,v\le1/D\) and
\[
 q=\frac{b_0+(3-b_0-\tau)v}{1+(b_0+\tau)(1-v)}
 \le \tau+3/D.
\]
Here \(b_0\le\tau\) even on the first triple. Uniformly on the entire interval the sum of \(p+q+v\) over all triples is at most \(3/2\). The aggregate probability of any collision on that arm, conditionally from any starting pulse, is at most the sum of \(pq+pv+qv\), hence at most \(C(\tau+1/D)\) with an absolute constant.

Let \(M\ge1\) bound the absolute changes of the four row-2 passive nonsingleton rewards from the additive table and all seven of its actual participating prices. Relative to the additive row, every waiting value on the triple sequence changes by at most \(CM(\tau+1/D)\) since the two laws differ in payoff only on a collision. The actual Quit offer on any triple is bounded above by \(M(p+q+v)\le CM(\tau+1/D)\). These estimates hold uniformly in \(t\) at the unmodified triple hazards, before imposing the macro root.

On the additive reference the observer-2 values on every triple are bounded below by \(2h\exp(-6)\): all passive stage expectations are \(-p+2q-v\ge0\), its last-pulse value is \(2h\), and \(\log(1-z)\ge-4z\) for \(0\le z\le3/4\). The minimum of \(h\) is positive on the fixed interval uniformly for small \(\tau\). The lower-end macro sign has a uniform strict margin from \(U(1/100)\ge2h(1-2b_3^*)\); at the upper end the additive bound \(U\le2<4\) is also strict. Thus choose \(D_0\) large and \(\tau_0\le1/100\) small so that the two errors above preserve the macro crossing and quiet comparisons, with \(D_0\ge20\tau_0\). The resulting root uses the observer's **actual** passive values on the full arm. Subdivide the entire final solo-1 phase as well, preserving its total hazard \(h\). The assigned value of mover 1 and its following value are both zero. In row 0 the respective initial and following values are \(\tau h,y\), in row 3 they are \(b_3^*,2s\), and in row 2 they are \(2h,0\). Every observer's intermediate waiting value interpolates between its two nonnegative endpoints and all the preceding triple continuation values are unchanged. Even an arbitrarily large positive \(J_{21}\) contributes at most that fixed receipt times one small solo-1 subhazard to a deadline error. The same estimate holds on the other two solo phases. The geometric seam estimate therefore gives the signed fixed target for exactly these preassigned data.

This theorem concerns a uniformly small-\(\tau\), large-\(D\) region after row 2 is chosen. It does not supply a table-independent threshold over unbounded choices of that row.
