# Four solo dates on the second W13 price plane

The second table is given in [Two rival orders bound continuation payoffs](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#a-second-w13-table-where-every-sure-opening-fails).

The second W13 table, including its no-sure example at word 264379530, is covered by an explicit four-date solo calendar. The passive prices of 0 and 1 at coalition 23 can independently be any finite signed numbers. In fact every one of the 32 higher entries other than the twelve ordered pair-participation awards is unrestricted. The profile below and its payoff do not change with those entries. This classifies the second calibration by the existing unilateral endpoint argument for periodic solo games. The earlier [four-forward-solo construction](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md) and [cyclic-child theorem](../exports/FULL_DIMENSIONAL_CYCLIC_CHILD_UNIFORM_EQUILIBRIUM.md) use related calendars, with different singleton hypotheses and guards.

Repeat the solo order $(0,1,3,2)$. Put $c=4-\sqrt{14}$ and give the four slots first-period exit masses proportional to
$$
 (m_0,m_1,m_2,m_3)=(3+c,4-c,2+3c,7c).
$$
The position index in this display follows calendar order. Normalize by $A=(1-c)/\sum_k m_k$ and set each slot hazard to $A m_k/(1-A\sum_{j<k} m_j)$. These hazards are strictly between zero and one, and each subsequent period's exit masses are $c$ times the preceding ones. At position $k$ with scheduled owner $j_k$, the centered payoff to player $i$, divided by the slot hazard, is
$$
 T_{ik}=\frac{\sum_l m_l G_{i,j_l} c^{\mathbf1_{l<k}}}{(1-c)m_k}.
$$
The scheduled owner's numerator vanishes using $c^2=8c-2$. Because its own singleton pays zero in centered units and its hazard is proper, this also says that continuing instead at its scheduled date is indifferent. Every quiet player can quit immediately for $q_k J_{i,j_k}$ where $J_{ij}=Z_i(ij)$. Thus the twelve bounds $J_{i,j_k}\le T_{ik}$ suffice. The second table satisfies every bound strictly. The exact checker clears the positive denominators and reduces every comparison to an affine polynomial in $c$, using the rational isolating interval $(.2583426,.2583427)$. The first W13 example in word 128122122 violates exactly the guard $J_{02}\le-1$ for this order.

After deleting any one player, three distinct proper rivals recur. Hence every replacement faces a uniform geometric absorption bound. Iterating the active indifferences and quiet inequalities bounds any finite stopping deviation; the geometric tail controls Never, randomized stopping laws and the finite-horizon averaging error uniformly. The full original signed payoff vector is a single uniform target. At the second example all twelve strict guards persist on an open box of participating pair receipts. There are sixteen higher passive entries and sixteen participating triple or grand entries. Keeping pair participation and singletons fixed, those remaining entries realize all $2^{16}$ joining sign choices at rival cohorts of size at least two, since each participating receipt at that size has a unique matching passive receipt. The [exact W13 replay](../experiments/FIN4_W13_FOUR_SOLO_PRICES.py) counts 46,529 of these 65,536 strict words outside the four whole-word families in the ledger. This gives calibrated portions of those words. The inequalities concern twelve numerical prices.

## A joint date and two solo dates cover the first calibrated price plane

For the first table, word 128122122, replace the order above by three recurring dates. Players 0 and 2 mix at the first, only 1 mixes at the second, and only 3 mixes at the third. The authentic contact rates are in the box of maximum radius $10^{-7}$ about
$$
 (q_0,q_2,q_1,q_3)=(113031933,144030880,105159900,123141329)/10^9.
$$
This schedule likewise never prescribes both 2 and 3 at one date. No unilateral deviation by 0 or 1 can expose its passive award at exactly coalition 23.

For date $k$ let $h_k$ be its blank probability and $A_{ki}$ its unconditioned native receipt from nonempty outcomes. Set $D=1-h_0h_1h_2$. For cyclic successors $a,b$ of $k$, the physical continuation after that date is $(A_{ai}+h_a A_{bi}+h_a h_b A_{ki})/D$. The date comparison is native Wait minus Quit against the product of the other prescribed hazards, using this continuation on a rival blank. Multiply by $D$ to obtain polynomial comparisons. Require four active equalities, one for each displayed rate, and eight weak quiet inequalities.

In the [rational three-date certificate](../experiments/FIN4_W13_JOINT_AND_TWO_SOLOS.py) the checked self-map adds the residual correction from an approximate inverse to local coordinates about the box center. All its output coordinates have absolute value below one tenth of its radius. The absolute sums of the derivatives of each output are below one thousandth on the box. This also implies nonsingularity of the preconditioner. Each of the eight quiet polynomial numerators exceeds $1/200$. The fixed point consequently solves all four active contacts, with strict quiet comparisons. Every unilateral replacement faces recurring proper opponents, so the geometric survival and signed original conclusion above apply. The fixed point persists under small independent perturbations of the used rewards by the same strict bounds.

The twelve ordered pair-participation receipts are used. The only other higher receipts read are the passive rewards of players 1 and 3 at 02 and their respective awards for joining that pair. The remaining 28 higher receipts are independently arbitrary, including the entire $(u_0,u_1)$ plane. This is an application of the existing physical-periodic argument to a different calibrated table, not a uniform assertion about all the controlled rows of the general W13 half-plane.

## Four positive solo masses at every hard W13 singleton magnitude

In the printed W13 labeling, write the off-diagonal rows in ascending donor order as
$$
 (-a,-b,c),\quad(-d,e,-f),\quad(-g,h,i),\quad(j,k,-l)
$$
with all twelve letters positive. The construction uses two additional strict inequalities: $\det G>0$ and $\det G_{023}=clg-bij>0$. At every W13 matrix satisfying the singleton conditions necessary for an actual counterexample, both hold. Indeed the [forced inverse column table](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force) gives columns **1 and 3** in these labels; its hypotheses include $R_0$, degree one, positive determinant, a positive inverse column and absence of a continuous singleton path. Thus $\det G_{023}=\det G\,(G^{-1})_{11}>0$. The raw construction below also works with equality $clg=bij$ as long as $\det G>0$. The singleton signs alone do not imply the determinant hypotheses.

Use masses $1,x,y,z$ in date order $0,1,3,2$ and let $r$ be a candidate period survival. At the active owner's date require the corresponding discounted remaining singleton sum to vanish, multiplying masses in earlier slots by $r$. Solve the rows for owners $0,3,2$ by
$$
 x=\frac{cg-ib rj/l}{ch+ia+ib rk/l},\qquad
 z=r(j+kx)/l,\qquad y=(ax+bz)/c .
$$
For $0<r<1$ these are strictly positive as soon as $clg\ge bij$. The remaining row is $F(r)=-dr-fy+ez$. It is strictly negative at zero because $z=0$ and $y>0$. At one it is strictly positive. To see this, reorder the rows and columns of $G$ into $0,1,3,2$ and add $x$ times its second column, $y$ times its third and $z$ times its fourth to the first. The first column now vanishes except for $F(1)$ in row two. The relevant cofactor is $ail+chl+bki>0$. Thus the determinant has exactly the sign of $F(1)$, even if $x(1)=0$ at the endpoint equality. Choose a root strictly between zero and one and normalize as above. Every active contact holds. At the printed matrix this calculation gives $r=4-\sqrt{14}$.

All three joining awards against donor 1 are unrestricted. To prove that assertion use *unnormalized remaining singleton payoff sums* $W_{ik}$ at the start of each phase, per unit of the first-tour normalization. The end of phase $k$ has value $W_{ik}-m_kG_{i,j_k}$, and after the final phase the value returns to $rW_{i0}$. In particular the endpoints of donor 1's phase (columns 1 and 3 in the following display) are nonnegative in every row. The table shows the exact single-date thresholds $W_{ik}/m_k$ at all phases, with masses in order $1,x,y,z$.
$$
\begin{array}{c|rrrr}
 &0&1&3&2\\ \hline
 0&0&0&ax/y&-b\\
 1&-d&0&0&fy/z\\
 2&0&g/x&i&0\\
 3&j+kx&k&0&0
\end{array}
$$
For donor 1 subdivide its entire mass $x$ into $N$ equal exit masses. The Wait value in mass units interpolates between its two nonnegative endpoints. Any quiet player's immediate native offer in those units is at most $x\max(J_{i1},0)/N$. All honest remaining reaches within a period are bounded below by $r$, so any one-date guard loss tends uniformly to zero. A unilateral private deadline gains at most that one-date loss, since earlier prescribed active dates were contacts and waiting elsewhere preserves the continuation. A unilateral Never faces recurring proper rivals. Honest first-exit laws and targets are independent of subdivision; after choosing finite $N$ the recurring-rival geometric bound gives uniformity over all long finite horizons at the original signed levels.

At donors 0,3 and 2 impose the nine displayed upper bounds for quiet rows. Then **35** higher rewards are independently arbitrary. These include every higher passive reward and all participating triple and grand rewards. The earlier [three-date producer across fourteen classes](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) also applies in W13, with 36 free receipts, and uses a different physical hypothesis: in its printed W13 pair 02 both participating receipts must be nonnegative, while this solo test admits strictly negative $J_{02}$ and $J_{20}$ together. For the other direction its participating triple bounds do not follow from this solo test.

For donors 0,3,2, seven of the nine single-date thresholds are at least the corresponding native foreign singleton. The exceptions are
$$
 T_{03}=ax/y=c-bz/y<c,\qquad T_{12}=fy/z=e-dr/z<e .
$$
Thus if the other seven actual numeric guards hold and both exceptional increments are negative, a failure of this producer needs $T_{03}<J_{03}<c$ or $T_{12}<J_{12}<e$. The two strips may overlap. Subdividing donor 3 or donor 2 cannot uniformly raise the appropriate bound: its final subdate faces a strictly negative following continuation for the named observer, and taking a smaller last mass only lowers its normalized threshold. If all seven other guards are imposed by negative incoming signs alone, every incoming singleton-0 sign is negative and the existing pure-sure certificate already applies. A favorable singleton-0 sign can still satisfy the corresponding numerical bound. The 35-free result constrains actual rewards and makes no claim to a new completely solved strict word.

## A complementary order reaches both foreign-singleton ceilings

Continue with the hard W13 hypotheses and lettering above. There is a second choice of solo calendar at every such matrix which allows both exceptional prices up to their foreign singleton values $J_{03}\le c$ and $J_{12}\le e$. The other pair bounds can be different. In particular the complete negative-joining price quadrant for those two entries is covered on calibrated families of the remaining entries.

Put $r=ibj/(clg)<1$, $z_*=j/l$, $y_*=bj/(cl)$, and $Y=r(ez_*-d)-fy_*$. If $Y<0$ use order $0,2,1,3$ with masses $1,z,x,y$. For survival $r\le\rho\le1$ set
$$
 x=\frac{g\rho-ibj/(cl)}{h+i(a+bk/l)/c},\qquad z=(j+kx)/l,\qquad y=(ax+bz)/c.
$$
This solves the three active rows $0,2,3$ of this order. At $r$ the remaining residual $\rho(ez-d)-fy$ equals $Y<0$. At one it is strictly positive since its positive cofactor in the reordered determinant is $bik+ail+chl$. Hence an interior root exists, with all masses strictly positive. The exact pair price ceilings $W_{ik}/m_k$ are
$$
\begin{array}{c|rrrr}
 &0&2&1&3\\ \hline
 0&0&0&bz/x&c\\
 1&fy/\rho&e&0&0\\
 2&-g&0&0&-hx/y\\
 3&0&-j/z&k&0
\end{array}
$$
Thus only $J_{30},J_{21},J_{23}$ have ceilings below their respective foreign singleton values. The two previously exceptional entries reach exactly $c,e$. All 32 higher receipts beyond pair participation are unrestricted.

If $Y\ge0$ omit player 1 and take order $0,2,3$, with survival $r$ and masses $1,z_*,y_*$. The three active rows vanish by substitution. Put $B=(-d+ez_*-fy_*)/(1-r)$. The ceilings are
$$
\begin{array}{c|rrr}
 &0&2&3\\ \hline
 0&0&0&c\\
 1&B&e+Y/[(1-r)z_*]&Y/[(1-r)y_*]\\
 2&-g&0&0\\
 3&0&-l&0
\end{array}
$$
Here $B>0$ since $r(ez_*-d)\ge fy_*$ with $0<r<1$. Only $J_{30},J_{23}$ have ceilings strictly below their singleton values. All three joining prices against 1 are free because it never acts. In either case the previous geometric-deletion argument applies directly, including at guard equalities.

The union on the full pair-price space is explicit: take the union of the componentwise lower orthants specified by the two applicable tables (ignore each owner's own diagonal and use no bounds at the subdivided or omitted donor). The first order's failure at $J_{03}$ or $J_{12}$ does not imply the complementary order's tighter bounds on $J_{30}$ or $J_{23}$; the corresponding receipt pairs are independent coordinates. For example take both exceptional prices just below their singleton ceilings and raise $J_{30}$ above zero. Additional strategies could still solve such a table. Every word outside the pure singleton certificates has some positive incoming sign at donor 0, and both displayed orders use a material pure date from that donor. With the other prices held fixed, sending its named entrant's award to infinity eventually defeats either unrefined donor-0 date. On the first order subdividing donor 1 leaves donor 0 unchanged. Hence these two schedules alone give no completely new ordinal cell, even though the second order resolves the exceptional two-price quadrant on calibrated families.

The period mass to proper-hazard conversion is already formalized in [FourPhasePositiveMass.lean](../../MathUE/FourPhasePositiveMass.lean). The existing [four-phase singleton certificate](../../UniformEquilibrium/Quitting/Cycles/FourPhaseSingletonCertificate.lean) provides physical phase indexing and explicit coarse contacts in its own certificate format. The [strict](../../UniformEquilibrium/Quitting/Cycles/SignedFourCycleStrictSourceBridge.lean) and [larger source bridges](../../UniformEquilibrium/Quitting/Cycles/SignedFourCycleLargerSourceBridge.lean) are related signed consumers. The W13 determinant roots and independent original-price comparisons here are ordinary mathematics.
