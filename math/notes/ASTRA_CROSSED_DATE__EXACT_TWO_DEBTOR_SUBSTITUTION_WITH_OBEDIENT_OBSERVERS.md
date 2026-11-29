# Substituting two debtor clocks at a reached crossed date

Keep a physical suffix with assigned payoffs $u$ and full caps $b$. In a finite replacement prefix only two owners $j,k$ act; the two observers wait. Denote first-exit probabilities for $j$ alone, $k$ alone, jointly, and survival by $x,y,z,s$. Independence gives $xy\ge zs$: if $U,V$ are the two private probabilities of acting somewhere in the prefix, then $x\ge U(1-V)$, $y\ge V(1-U)$, $z\le UV$ and $s=(1-U)(1-V)$. Every such probability vector occurs in at most two dates. For $y>0$ first put $j$ alone at mass $r=x-zs/y$. The residual table $(x-r,y,z,s)$ has determinant zero, so after normalization it is a product row on the second date. Its normalization is positive since $y>0$. For $y=0$, either $z=0$ and one solo date suffices, or $s=0$ and a single date with $j$ sure realizes the law.

This is a terminal-law representation. For the chosen two dates with product rows $q^{(1)},q^{(2)}$, both observers' **complete** cap guards are explicit. Starting at $b_l$ update on row 2 and then row 1 by
$$
 C_l\longleftarrow\max\left\{
 \sum_{T\subseteq\{j,k\}}p_T Z_l(T+l), \sum_{\varnothing\ne T\subseteq\{j,k\}}p_T Z_l(T)+p_\varnothing C_l
 \right\},
$$
where $p_T$ is the product row's rival probability and $Z_l(l)=0$. For either debtor the identical update uses only its rival's hazard. Assigned vectors are $xG_{\cdot j}+yG_{\cdot k}+z Z(jk)+s u$. This verifies a particular prefix, without claiming canonical timing minimizes caps at fixed law. Unlike [the near-equilibrium two-owner support theorem](../exports/TWO_POSSIBLE_FIRST_QUITTERS_FORCE_STATIONARITY.md), the suffix may carry positive debts and is held fixed.

Suppose the original prefix is one solitary $j$ row of probability $q$. Preserving both observers' conditional payoffs amounts to the two linear constraints
$$
 (x-q)(G_{lj}-u_l)+y(G_{lk}-u_l)+z(Z_l(jk)-u_l)=0 .
$$
These equalities can matter when carrying obedience through an earlier physical calendar. They are sufficient to preserve the assigned observer payoffs upstream; if their replacement caps do not increase, their original upstream obedience is preserved as well. They are stronger than demanding some newly chosen source with obedient observers.

## A crossed physical row where both payoffs pin the entire prefix

Use W9 mates $01,23$, with mate singleton $3$, crossed singletons $-1$ except $G_{13}=-11/10$. The singleton matrix is in the hard matched chamber: the mate-column permutation is a strictly diagonally dominant $M$-matrix with irreducible negative crossed graph, so $G^{-1}>0$; the matched graph has only disjoint directed two-cycles. Take observers $0,1$ and debtors $j=2,k=3$. In the supplied suffix both observers quit surely together on its initial date; set both participants' rewards to $3$. Each has cap and assigned payoff exactly $3$ because withdrawal gives its mate singleton $3$. Give both observers passive payoff $3$ on $23$. Set $Z_0(02)=Z_1(12)=-2/3$, and $Z_0(023)=4$. Other free entries can be set to zero. Place a solitary 2 of probability $q=9/10$ on the date immediately before that suffix. For each observer the prescribed Wait earns $-q+3(1-q)=-3/5$ and immediate Quit earns $-2q/3=-3/5$. Thus both obey at genuine negative caps on this same crossed date. This is a local physical input, with no assumption of low-set optimality.

For this table the two observer constraints force $x=q,y=0$: their singleton columns after subtracting the tail values are $(-4,-4)$ and $(-4,-41/10)$, and the subtracted joint column is zero. With $s>0$, independence now forces $z=0$. Owner 3 cannot act anywhere in the prefix since there is positive probability owner 2 never acts there. To avoid increasing observer 0's cap, the initial prefix date must already put all of $q$ on owner 2: its immediate test earns $-2q_{\rm first}/3$. Thus further prefix dates are vacant on survival. They can only introduce more tests, with every original full response still available. No debtor debt is reduced.

Nor can $s=0$ bypass the guards. Here $z=1-q>0$, and $y=0$ implies owner 2 acts surely no later than any finite private attempt of 3. In a finite prefix independence orders their supports: owner 2's last possible date is at most 3's earliest possible date, with equality forced by the positive tie. Without changing earlier play, observer 0 can quit on that common date. Earlier exits are singleton 2 and stay unchanged. At the common date it gains $4-3$ on the tie and $(-2/3)-(-1)>0$ if 2 exits alone. This contradicts obedience. These conclusions concern any finite two-debtor prefix preserving both observers' conditional assigned payoffs over this fixed suffix. They give no impossibility result for other continuations, approximate substitutions, or the full W9 class.

## A payoff pinned by actual earlier activity, and a bound on arbitrary replacement tails

Consider a fixed finite prefix reaching a cut with joint survival $S>0$. For each owner $l$, let $p_l$ be its private probability of stopping in the prefix, $H_l$ its rival-only survival, and $L_l$ its expected passive revenue during that prefix when it waits. Thus $(1-p_l)H_l=S$. Write $K_l$ for its best deadline in the prefix and $E_l$ for the mean such offer conditional on its private clock stopping there (omit the $E_l$ term at $p_l=0$). No new vacant date is added. For any replacement tail $(u,b)$ the resulting assigned payoff and full cap are exactly
$$
 p_l E_l+(1-p_l)(L_l+H_l u_l),\qquad
 \max(K_l,L_l+H_l b_l).
$$
Independence gives the same rivals' law on the early and late branches. Both branches of the prescribed mixture are bounded by the full cap. Hence if $p_l>0$ initial obedience requires $E_l=K_l=L_l+H_l u_l$ and $u_l=b_l$; it also suffices. In particular this owner's conditional assigned payoff and cap are both pinned across *all* obedient tail replacements. When $p_l=0$, the precise requirement is $u_l=b_l$ and $L_l+H_l u_l\ge K_l$. If working along convergent prefixes with $S$ bounded below, extract limits of these bounded scalar coefficients, omitting any early conditional mean with limiting weight zero. The comparisons pass to these limits by the same equations, including for any fixed replacement tail from the physical closure glued by diagonal approximation.

At the [negative crossed date](ASTRA_MATCHED_SMOOTHING__A_REACHED_NEGATIVE_CAP_OR_PRESCRIBED_JOINT_EXIT.md#the-negative-cap-belongs-to-an-obedient-observer), use the prefix strictly before the selected date. The observer $i$ there has conditional payoff bounded strictly below zero because it has vanishing conditional debt and cap bounded strictly below zero. Its initial payoff tends to zero. All joint prescribed revenue is $O(MJ)$ with $J\to0$, own singleton pays zero, and the two debtor columns pay $i$ negatively. Thus the earlier probability of an actual singleton exit by its mate $l$ is bounded below by $(S[-u_i]-o(1))/G_{il}$. In particular $p_l$ has a positive limit along a subsequence. The mate's cut payoff is genuinely pinned by obedience. Its initial payoff and cap remain zero under obedient replacement, preserving the low-set condition even if the other observer's root payoff rises.

In the limiting sole-$k$ low-axis minimum, impose the above obedience conditions on each of the other three owners. For the mate of the negative observer the conditions pin its initial zero payoff; thus every such replacement belongs to the low axis. Global minimality yields the following price for **any physical replacement suffix** $(\tilde u,\tilde b)$ satisfying those conditions:
$$
 S(\tilde u_k-u_k)\ \le [L_k+H_k\tilde b_k-K_k]_+
 -[L_k+H_k b_k-K_k]_+ .
$$
Indeed the right side is precisely the change in the root cap, and the left side the change in assigned payoff. The original suffix attains equality. For example no admissible increase in the debtor's assigned payoff is possible if its conditional cap does not increase, or if both conditional caps remain below the threshold $(K_k-L_k)/H_k$. This inequality compares arbitrary physical continuations at this fixed reached cut; the existence of a better tail satisfying the observers' guards remains open.

## A low root with one actual pin and one binding lower guard

Use the same singleton matrix and labels as the preceding example, but replace the prepared suffix and the following higher rewards. In the suffix both debtors $2,3$ quit surely at its initial date; give both payoff $3$ there, and observers $0,1$ passive payoffs $(9,3)$. Set all other free rewards to zero except $Z_1(12)=-2/3$ (in particular $Z_1(01)=Z_0(02)=0$). All four obey in this suffix: the debtors receive their positive mate singleton if they withdraw, and each observer's joining triple pays zero. Place the solitary 2 of probability $9/10$ immediately before it, and prepend a solitary observer 0 of probability $1/6$. The observer caps and assigned payoffs at the intermediate crossed date are $(0,-3/5)$, by taking the larger of the immediate and Wait offers. Both root caps and assigned payoffs are zero: observer 0 is indifferent, and observer 1's early deadline pays zero while waiting gives $(1/6)3+(5/6)(-3/5)=0$. Owner 3 is obedient, receiving $-1$ on the first 0 exit and $3$ on survival. Its initial full cap is $7/3$. Owner 2 has cut cap $3$ and cut assigned payoff $3/10$, hence root cap $7/3$ and assigned payoff $1/12$. Unused private clocks can be completed at later finite dates.

Fix the first 0 row. Any alternative at the cut preserving root observer obedience must retain cut value zero for observer 0. Observer 1 must have cut assigned payoff at least $-3/5$ and obey. Now vary any finite two-debtor block over the specified sure-$23$ suffix, still writing $x,y,z,s$ for its outcome law. The pin gives $9-10(x+y)=0$. The other observer receives $3-4x-(41/10)y=-3/5-y/10$, so its lower guard forces $y=0$. For $s>0$ one gets $z=0$ by independence. Observer 1's earliest deadline then forces all original mass $q=9/10$ of owner 2 to occur immediately, as before. This particular positive-survival substitution cannot decrease a debtor's regret. This example is a real sole-debt low state with both observers' initial caps zero, but its sole debtor has positive cap, and the prepared sure-$23$ suffix already supplies an equilibrium. It separates the upstream pinning issue from the global optimality and zero-debtor-cap hypotheses.

## Full-duration diffuse transfers at the actual low-axis endpoint

Take the limiting sole-$k$ low minimum on the [excluded W9 orientation](ASTRA_MATCHED_LOW_SET__TWO_OBEDIENT_OUTSIDERS_AT_A_CAP_CROSSING.md#an-excluded-orientation-on-every-hard-matched-face), on the branch where the approximants have vanishing prescribed joint-exit probability. Its two observers $a,b$ have zero cap and payoff, the debtor has zero cap and $u_k=-d<0$, and its mate $h$ obeys. In fact the mate's payoff $B$ is strictly positive. Let $w^\top=\mathbf1^\top G^{-1}>0$. On every absorbing calendar,
$$
 w\cdot u=1+\sum_{|T|\ge2}(w\cdot Z(T)-1)\Pr(T\text{ is the first coalition}).
$$
Taking limits gives $B=(1+w_k d)/w_h$, independently of the temporal representation. The constant neutral ray competitor in the excluded-orientation calculation gives $d\le C-U<L_k$, where $L_k=-S_{kk}/T_k$ is the magnitude of $k$'s normalized negative drift on $r^k/T_k$. The strict second inequality follows there from $qA<1$ with its notation. A short diffuse pulse of either observer $l$ preserves all three outsider obediences (the other observer receives its positive mate singleton and $h$ stays positive) and leaves one observer cap zero. Optimality thus also implies $-G_{kl}\ge d$ for $l=a,b$.

Consider any finite-exposure diffuse prefix prepended to this actual endpoint. Require the new root to keep all three outsiders exactly obedient. Copying the prefix and optimizing on survival forces their obedience at every intermediate cut, since every finite interval has positive survival. Parameterize by total mass exposure $s$ in **prepending** order with rate proportions $x_i(s)\ge0$ summing to one almost everywhere. Each obeying player's assigned payoff and full cap coincide at $c_i\ge0$, with $c_i'=(Gx)_i-c_i$ and $x_i c_i=0$ almost everywhere (waiting through any exposed interval and optimizing on its continuation gives the weighted integral of $x_i c_i$ as improvement). These statements use the full physical tail over which the prefix is built.

The observers cannot simultaneously become positive. On any component where both are positive they both stay quiet, so both passive drifts are nonpositive. At the component's left end at least one of its caps is zero, including at the initial endpoint. The integrating factor precludes that cap becoming positive there. If just $a$ becomes positive on a component, $b$ stays zero and $a$ stays quiet. Thus $0=(Gx)_b=G_{bh}x_h+G_{bk}x_k$ almost everywhere on it, forcing both debtor rates to vanish. Only $b$ acts and $c_a'=G_{ab}-c_a$, which keeps $a$ strictly positive for the rest of any finite exposure. The roles can be exchanged. This excludes repeated excursions, including measurable controls with no isolated first switching time.

While both observer caps are still zero and $h$ is positive, $h$ stays quiet. Vanishing observer drifts force $x=r^k/T_k$. On this direction $h$'s passive drift is $P_h>0$, so $h$ cannot hit zero before an observer becomes positive. The complete normalized word therefore consists of an initial portion on $r^k/T_k$ and at most one final solo portion of an observer, allowing either portion to be empty. The latter portion drains $h$ toward a negative crossed singleton; it can end when $h$ reaches zero but cannot continue past that hit with obedience. The positive observer still forces both debtor rates to vanish even at the hit.

The debtor's passive drift throughout is either $-L_k$ or $G_{kl}$, hence negative. Its full cap stays at zero: waiting across any initial part of the new chronological prefix gives nonpositive passive receipts and stopping alone gives zero, including when the continuation cap is used. Its debt solves $d'=-(Gx)_k-d$ in prepending exposure time. The initial value is $d$ and both possible forcing values $L_k,-G_{kl}$ are at least $d$. Thus no finite diffuse transfer of any length preserves the three outsider obediences and strictly improves this sole debt. This tests prefixes, not arbitrary changes in the rest of the suffix. Also, at the pinned negative cut, a new initial vacancy on the original calendar preserves its nonnegative root caps. If that vacancy and the original prefix are then held fixed, an admissible improvement at unchanged debtor cap must either reduce $h$'s payoff or strictly increase the displayed weighted joint-price sum, since the two observers' root payoffs cannot fall below zero. The earlier best-deadline threshold limits the former decrease, but need not pin $h$ when its own prefix stopping mass vanishes.

## Two hazards restore both observer payoffs after changing the suffix

Use the [consecutive-date conclusion](ASTRA_MATCHED_SMOOTHING__A_REACHED_NEGATIVE_CAP_OR_PRESCRIBED_JOINT_EXIT.md#two-consecutive-physical-dates-in-the-negative-cap-excursion). Treat the branch where the first solitary observer $l$ is immediately followed by the **sole debtor** $k$, both at proper hazards. Denote the other observer by $i$ and the debtor's obedient mate by $h$. Keep the earlier physical prefix. Use units in which the tail following both dates has mass one. Let $r$ be $i$'s assigned value before the two dates. Its value strictly between the dates is negative, so $r<G_{il}$, a strict inequality even if $r$ is itself negative. The tail has positive assigned value $v_l$, since the second date brought $l$ to exactly zero against a negative singleton.

Allow a new physical tail with assigned vector $v$ and full caps $c$, requiring $c_e=v_e$ for $e=l,i,h$. Prepend the solo $k$ date of relative mass $X$ and then the solo $l$ date of mass $Y$, where
$$
 X=-v_l/G_{lk},\qquad
 Y=\frac{r-v_i+X(r-G_{ik})}{G_{il}-r},\qquad W=1+X+Y .
$$
The physical hazards in chronological order are $Y/W$ and $X/(1+X)$. At the original tail these are exactly the two old hazards and $X,Y>0$, so small changes stay proper. Both observer assigned values before the two dates are restored exactly: $l$ receives zero and $i$ receives $r$. This changes actual independent hazards on the same conditional calendar; it does not select a public mixture.

Write $J_{ed}=Z_e(ed)$. The complete guards for the three obedient owners within the two dates are as follows:
$$
 J_{lk}\le0,\qquad
 v_e+XG_{ek}\ge XJ_{ek}\quad(e=i,h),\qquad
 Wr\ge YJ_{il},\qquad
 H^*=v_h+XG_{hk}+YG_{hl}\ge YJ_{hl}.
$$
Indeed the $l$ cap in the middle is exactly zero, making $l$ indifferent on its proper first date. The other inequalities are the exact Wait branches against immediate Quit; $H^*/W$ is $h$'s new pre-date payoff and cap. To keep $h$ obedient upstream, use the earlier prefix test in this note: if $h$ put positive private mass there, pin $H^*/W$ to its old value, otherwise impose the single earlier lower-bound guard. After multiplying by $W$ this is affine too. The two restored observer payoff/cap pairs preserve their entire original prefix and the low condition.

Now change only player $k$'s private tail law, so $c_k$ is constant; mix the old and new laws privately with proportion $t$. All assigned tail coordinates and hence $X,Y,W$ are affine in $t$. With $c_+=\max(0,c_k)$, the new pre-date assigned payoff of $k$ has numerator $v_k+YG_{kl}$ over $W$. Its full cap has numerator $\max(YJ_{kl},YG_{kl}+(1+X)c_+)$. This includes every suffix deadline and both root dates, even at a negatively valued continuation.

Use the earlier prefix constants $S,H_k,L_k,K_k$ of the preceding section, with $U^0$ its unconditional prescribed receipt for $k$ and $m$ the global sole-$k$ low minimum. For an empty earlier prefix use a vacant initial date and $S=H_k=1,L_k=K_k=U^0=0$; all four original root caps are nonnegative. Every feasible replacement satisfies
$$
 S v_k\ \le\ \max\{K_kW,\ L_kW+H_kYJ_{kl},\ L_kW+H_k[YG_{kl}+(1+X)c_+]\}
 -(m+U^0)W-SYG_{kl}.
$$
The original has equality. Each branch on the right is an affine function of $v_i,v_l$ alone, independent of $v_h$ except through feasibility. This is the global minimum bound, not a claim that the original two-date conditional state itself minimizes.

In fact there are two common real prices for the two observer values. Take all changes of the debtor's tail law for which the stated guards and three tail obediences hold on some nonzero initial portion of the private segment. Let $g_b$ range over the gradients with respect to $(v_i,v_l)$ of the originally maximizing affine branches on the right, divided by $S$. Then some $g$ in their convex hull satisfies, for **every** such change,
$$
 \Delta v_k\le g\cdot(\Delta v_i,\Delta v_l).
$$
For each direction the original equality and a sufficiently small feasible $t$ first give the inequality with the maximum over the active gradients. Convex combinations of admissible directions remain admissible: on a common sufficiently short segment their fixed-tester tail gain inequalities and the rebalancing guards are affine, including any upstream $h$ pin after denominator clearing. Their positive cone therefore has no vector for which every active linear difference $g_b\cdot(\Delta v_i,\Delta v_l)-\Delta v_k$ is strictly negative. Separating its image from the open negative orthant gives nonnegative multipliers summing to one and proves the common-price assertion. For a limiting source use joint subsequences on the same physical approximants for each finite list of replacements; the joint attainable finite-comparison interpretation gives the same common prices for that list. No assertion combines unrelated subsequences without a common physical realization.

In particular an admissible full best reply of $k$ must increase the priced observer payoff by at least its positive tail debt, which is at least $m$ at this materially reached tail. Any feasible violation gives a strict physical repair for sufficiently small $t$. Signs of the singleton matrix alone do not identify such a direction: the changed clock must still preserve all three observers' full tail obedience, and the prices and feasibility guards depend on actual earlier tests. If the crossed mover is $h$ instead, varying the sole debtor's tail keeps its own cap fixed but the second-date mover now has an additional proper indifference equation. The two-date comparison above has not removed that constraint.

## Admitting the debtor when its obedient mate is the crossed mover

Now use the other branch of the same consecutive-date source: solitary $l$ is followed by its crossed debtor $h$, the obedient mate of the sole debtor $k$. Keep $r$ as the assigned value of the other observer $i$ before both dates. In particular $G_{il}>r$, the original deep payoff is $v_l>0$, and the original deep $h$ cap and payoff are zero, since $h$ mixes alone on the second date. A new continuation must satisfy $c_e=v_e$ for $e=h,i,l$. Changing only $k$'s private tail law fixes $c_k$. On the second date now admit $k$ beside $h$, with independent odds $Y,X$, respectively. With $A=Z_h(hk)-G_{hk}$, the complete indifference equation for $h$ is
$$
                     AY=v_h.
$$
Thus for $A\ne0$ every sufficiently small suffix perturbation with $v_h/A\ge0$ can restore this proper indifference by the new physical hazard. For $A=0$, the deep value must stay at zero, but the nonnegative odds $Y$ are free. These statements address this indifference only.

The remaining odds and mass are
$$
 X=-\frac{v_l+YG_{lk}}{G_{lh}+YZ_l(hk)},\quad
 D=(1+X)(1+Y),\quad E_e=v_e+XG_{eh}+YG_{ek}+XY Z_e(hk)\quad(e=i,l),
 \qquad T=\frac{rD-E_i}{G_{il}-r},\quad W=D+T .
$$
Here $T$ is the relative mass of the first, solitary $l$ date, with probability $T/W$. At $Y=0$ and the original tail the construction recovers the two actual proper hazards; both $X,T$ stay positive locally. The identities $E_l=0$ and $E_i+TG_{il}=rW$ restore the original two observer values. With $J_{ed}=Z_e(ed)$, the required complete waiting guards for $e=i,l$ on date two are
$$
 E_e\ge XJ_{eh}+YJ_{ek}+XY Z_e(ehk).
$$
On date one $l$ is indifferent at zero; $i$ needs $rW\ge T J_{il}$. For $h$, its second-date payoff is the common offer $Y Z_h(hk)/(1+Y)$, not the old zero value. It needs
$$
 H^*=(1+X)Y Z_h(hk)+TG_{hl}\ge T J_{hl}.
$$
Earlier obedience of $h$ pins $H^*/W$ exactly if its earlier stopping mass was positive; otherwise the earlier best-deadline guard is a lower bound. The old $i,l$ pairs are already restored. At the original source the $h$ date-one guard implies $J_{hl}\le G_{hl}<0$. For $Y>0$ the formerly tested coalition $hk$ now occurs on prescription with probability $XY/W$ after reaching this replacement block.

The debtor's assigned numerator is $N=v_k+XG_{kh}+XY Z_k(hk)+TG_{kl}$. Its cap numerator is the maximum of
$$
 T J_{kl},\qquad TG_{kl}+(1+Y)X Z_k(hk),\qquad TG_{kl}+(1+Y)(c_k+XG_{kh}).
$$
Indeed its second-date pure Quit and Wait offers are $X Z_k(hk)/(1+X)$ and $(c_k+XG_{kh})/(1+X)$, independently of its own hazard there. For the earlier physical prefix use the same $S,H_k,K_k,L_k,U^0$ as above. Every change meeting the exact guards satisfies the global bound
$$
 S N+(m+U^0)W\le
 \max\{K_kW,\ L_k W+H_k T J_{kl},\
 L_k W+H_k[TG_{kl}+(1+Y)X Z_k(hk)],\
 L_k W+H_k[TG_{kl}+(1+Y)(c_k+XG_{kh})]\}.
$$
Equality holds at the original clock, and a strict reverse inequality gives a physical improvement with both observer pins intact.

For a first-order test, mix the deep $k$ clock privately towards a chosen replacement. Write dots for derivatives at zero, $x$ for the old $X$, and $J=Z_k(hk)$. If $A\ne0$ use $\dot Y=\dot v_h/A\ge0$; otherwise require $v_h=0$ along the segment and choose $Y=t\dot Y$. Then
$$
 \dot X=-[\dot v_l+\dot Y(G_{lk}+xZ_l(hk))]/G_{lh},\qquad
 \dot D=\dot X+(1+x)\dot Y,\qquad
 \dot T=[r\dot D-\dot v_i-G_{ih}\dot X-(G_{ik}+xZ_i(hk))\dot Y]/(G_{il}-r).
$$
The assigned slope numerator is $\dot N=\dot v_k+G_{kh}\dot X+xJ\dot Y+G_{kl}\dot T$. The right derivative of the bound is the maximum derivative of its originally active branches. Hence a strictly larger $S\dot N+(m+U^0)(\dot D+\dot T)$ gives actual strict descent on any small feasible segment, also for a sequence of feasible positive parameters tending to zero. All coefficients multiplying the new odds are physical rewards or continuation values. The sign of $A$ alone does not control the charge to $k$. In particular the new joint payoff $J$ enters both the assigned numerator and a full test, and the activated observer triple guards may obstruct the move. Unlike the preceding affine construction, the guards after rational compensation need not define a convex set of directions, and a first-order equality does not establish an exact earlier $h$ pin. These constraints and tail obedience still prevent a whole-class conclusion.

## Restoring the earlier mate pin by mixing two new best replies

In the last construction fix an arbitrary new private deep clock for $k$ and the original deep clocks of $i,l$. Allow a full replacement of the remaining deep clock of $h$. Its full cap $c_h$ depends only on the three fixed rivals. Use any distribution on its maximizing deadlines, so $v_h=c_h$. Work at one common actual calendar, or on simultaneous finite-calendar approximants as specified below. Fix a finite $Y\ge0$ with $AY=c_h$ and $G_{lh}+YZ_l(hk)\ne0$. Then $X,D,E_i,T,W,H^*,N$ in the preceding formulas are affine functions of the chosen distribution of $h$. In particular the earlier pin discrepancy
$$
 p=H^*-u_h^{\rm old} W
$$
is affine. Impose $X,T>0$ on the candidates themselves, giving proper hazards and $W>0$. This permits a distant best reply even when the old deep clock of $h$ fails to optimize against the new clock of $k$.

For now omit just the earlier $h$ pin. Keep the stated two-date guards, and require the deep clocks of $i,l$ to be obedient. This is a convex domain in $h$'s law. Each fixed-deadline offer of either observer is affine against that law, as is its assigned payoff, so obedience is an intersection of affine half spaces. The two-date guards after clearing denominators are affine because $Y$ is fixed. Write $F$ for the left side minus the right side of the global bound in the preceding section. It is concave on this domain. Indeed $c_k$ is the supremum of the affine deep deadline offers against the variable clock of $h$, and it enters the maximum on the right only with the nonnegative constant coefficient $H_k(1+Y)$. The expression $F/W$ is exactly $m$ minus the new root debt of $k$, also when the omitted pin fails.

Suppose the earlier prefix stopped $h$ with positive mass. Two candidates with $p_-<0<p_+$ admit the private mixture with weights $p_+/(p_+-p_-)$ and $-p_-/(p_+-p_-)$ on the respective laws. At that mixture the old upstream cap and assigned value of $h$ are restored. All observer guards hold and the old low root condition persists. Thus the following is a sufficient physical descent test, even when one candidate has nonpositive gain:
$$
             p_+ F_- -p_- F_+>0.
$$
One must first privately mix the two deep clocks, then calculate the new hazards from this mixed law. This uses no public choice between two heads. At a genuine global minimum, if feasible pin discrepancies have both signs, a single finite real price $g$ satisfies $F\le gp$ for every feasible reply to this fixed new clock of $k$. Indeed the two-point test forces $F_+/p_+\le F_-/p_-$ for every oppositely signed pair. The two nonempty ratio sets bound one another, and $p=0$ already implies $F\le0$. Either endpoint of the intervening price interval works. If there was only an earlier lower guard, any candidate satisfying that one-sided inequality can instead be used directly.

Individual maximizing deadlines are eligible candidates only if they meet the two observer obedience conditions and remaining head guards. The extrema of the pin over all pure maximizing deadlines alone do not ensure these conditions. For limiting calendars take both candidates on the same physical approximants, retain joint limits of their annotated data, and, when needed, first pass to a common subsequence. Vanishing deep debts of the candidates suffice: the debt of each observer under the interpolated clock is at most the interpolation of its two debts, while $h$'s debt is exactly affine. Use the limiting mixture weight and the resulting limiting proper hazards on the approximants. Boundedness gives convergence of assigned values, convexity bounds the debtor cap from above, and the guards hold in the limit. For a possibly long retained upstream prefix its cap is the maximum of its best earlier offer and its wait-through offer, both with coefficients bounded by one on the continuation. Thus vanishing errors leave the same exact limiting root obediences. Strict descent contradicts minimality there. This comparison supplies a test for any compatible pair of replacements; availability of such a pair on every W9 table remains open.

## Splitting the crossed mate's date while keeping every prescribed payoff

Use the same reached solitary $h$ row in the $j=h$ branch, of total conditional exit mass $0<q<1$. Its deep $h$ payoff and cap are zero. Before the row the other two obedient owners have assigned payoffs and caps $C_i<0$ and $C_l=0$. For each rival $e$ abbreviate $G_e=G_{eh}$ and $J_e=Z_e(eh)$. Here $G_i,G_l<0<G_k$, and obedience gives $qJ_i\le C_i<0$ and $qJ_l\le0$. Replace this row by consecutive $h$-only dates, with cumulative actual mass running from zero to $q$. An increment $x\to y$ uses the independent hazard $(y-x)/(1-x)$. It offers a rival deadline exactly $xG_e+(y-x)J_e$, conditional on reaching the block. Waiting through still offers $W_e=qG_e+(1-q)c_e$ with deep cap $c_e$. Assigned receipts, continuation survival, the induced law of exit coalitions and every deadline outside the block (after relabeling) stay fixed. Owner $h$ retains cap and payoff zero throughout the block.

**Exact strict-decrease test.** Some finite subdivision keeps $i,l$ obedient and strictly lowers $k$'s full pre-block cap if and only if
$$
 J_k>G_k,\qquad qJ_k>W_k,\qquad
 \exists x\in(0,q):\quad xJ_i\le C_i,\quad xG_i+(q-x)J_i\le C_i .
$$
For necessity, waiting through cannot improve, so the original maximizing offer must have been $qJ_k>W_k$. On the final positive increment with preceding cumulative mass $a$, the offer is $qJ_k+a(G_k-J_k)$; strict improvement requires $a>0$ and $J_k>G_k$. Any vacant initial increment violates $C_i<0$. Keep the first positive increment $x$ and merge the rest. Since $J_i<0$, the merged offer is no greater than the second old deadline offer, giving both $i$ guards. Conversely implement just the two increments $0\to x\to q$. Both $l$ guards hold because $G_l,J_l\le0$. The $k$ offers $xJ_k$ and $xG_k+(q-x)J_k$ are strictly below $qJ_k$, since $J_k>G_k>0$. Its new full cap is the maximum of those two numbers and $W_k$. The proof reduces existence of strict improvement to two dates; the size of the best possible decrease can depend on the allowed number of dates. For arbitrarily large ranks with a uniform strict gain in a limit, the first cumulative mass stays bounded away from zero by $C_i/J_i$ and away from $q$ by the uniform gain at the first test. The last-increment inequality forces $J_k>G_k$ at the limit. The same two-date argument then applies to the limiting data. Fixed weak observer guards suffice on simultaneous finite approximants since their positive errors tend to zero.

Over the retained earlier prefix, write the root cap of $k$ as $\max(K,L+H C_k)$ in the notation above, with $C_k$ its pre-block cap. At material reach $H>0$. Thus the test strictly lowers the original root debt if and only if also $L+H qJ_k>K$. The unchanged observer assigned values and caps preserve the earlier pins and root low condition. Moreover, the pre-block cut itself is a separate low sole-$k$ competitor because $l$ has cap zero there. If its assigned value of $k$ is $u$, every feasible split must satisfy
$$
 \max\{W_k,\ xJ_k,\ xG_k+(q-x)J_k\}\ \ge\ m+u .
$$
Consequently if this cut itself attains $m$, the three strict-decrease conditions cannot coexist, irrespective of any earlier blocking deadline. General material cuts may have larger debt. The original source can also have a maximizing earlier deadline or a maximizing wait-through offer, so the signs at a crossed pair alone give no universal descent.

## Lowering all tied stopping offers together

The preceding solitary observer $l$ can itself give $k$ a binding earlier deadline. Subdivide both dates, or any collection of solitary rival dates, by the following simultaneous test. Keep every other date, including originally vacant ones, and the Never option. At an old solitary $j\ne k$ date write $p>0$ for its conditional hazard. For a tester $e\ne j$, let $A_e,H_e$ be the earlier passive receipt and survival with $e$ deleted. Its old offer is $A_e+H_epJ_e$, where $J_e=Z_e(ej)$ and $G_e=G_{ej}$. Its new offers are $A_e+H_e[xG_e+(y-x)J_e]$ on cumulative increments $x\to y$. These prefix coefficients are identical under *all* the subdivisions because every earlier block preserves the complete rival-only first-exit law through its end. For $e=j$ all deadlines inside its own block have the same original offer. Every outside deadline and Never have their original offers, and the complete prescribed terminal law stays fixed. This proof uses only independent private hazards. If $p=1$, the last positive increment is sure.

Give each protected observer $e\ne k,j$ a root cap bound at least equal to its original cap. For $H_e>0$ subtract $A_e$ and divide by $H_e$ to obtain the allowance $C_e\ge pJ_e$; when $H_e=0$ no inequality is needed. There is a split strictly lowering every new $k$ deadline below its old offer while respecting every allowance exactly when $H_k>0$, $J_k>\max(0,G_k)$ and some $0<x<p$ satisfies for all these observers
$$
                   xJ_e\le C_e,\qquad pJ_e+x(G_e-J_e)\le C_e .
$$
The two increments $x,p-x$ prove sufficiency. Conversely, let $a$ be the first positive increment and $b$ the cumulative mass before the last positive increment in any successful subdivision. The first and final positive deadlines force $J_k>0$, $J_k>G_k$, and $0<a\le b<p$. Every $x\in[a,b]$ satisfies both guards: for the first use $aJ_e\le C_e$ when $J_e<0$ and $pJ_e\le C_e$ otherwise; for the second use the original last test when $G_e>J_e$ and $pJ_e\le C_e$ otherwise. If the improvements have root margin $d>0$, then $H_k(p-a)J_k\ge d$ and $H_k b(J_k-G_k)\ge d$. Choosing $x=(a+b)/2$ preserves margin at least $d/2$ at both new deadlines.

In particular any finite set of tied or nearly tied $k$ deadlines satisfying the test can be suppressed together. A strict global improvement follows when every unmodified deadline, including Never, has a common strict margin from the old cap. The minimum margin on the finitely many splits is positive. This can lower root debt when splitting either of two tied maximizers alone leaves that debt unchanged. An original deadline tied with a later test can be suppressed here without strict wait-through slack at its own block.

There is a converse uniform in the length of the calendars. Suppose some collection of finite subdivisions gives global cap decrease $\delta>0$ while preserving the observer bounds. Write $M$ for a bound on absolute coalition rewards. Every old deadline within $\delta/2$ of the old cap must occur on a changed rival date, and every new offer there improves upon its old offer by at least $\delta/2$. In particular $H_k p J_k\ge\delta/2$. The masses $H_k p$ at those distinct dates are disjoint first-exit probabilities in the calendar with $k$ deleted. Hence at most $2M/\delta$ such dates occur. Split just these dates by the midpoint construction and leave everything else intact. The cap decrease is at least $\delta/4$, and every protected observer still meets its original bound. The count and margins hold on each physical approximant, allowing vanishing observer slack in these bounds and a uniform positive gain on a sequence. No identification of dates across unrelated calendars is needed. Thus this entire family of payoff-preserving improvements reduces to a bounded number of two-increment tests at every fixed positive gain. A persistent Never offer or an unsplittable maximizing deadline can still prevent any gain in this family at the actual low minimum.
