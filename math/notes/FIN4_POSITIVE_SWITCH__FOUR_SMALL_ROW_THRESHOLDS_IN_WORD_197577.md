# Four small-row thresholds in joining word 197577

Use the joining ledger's player labels 0 through 3. In word 197577, rows 0 and 1 have strictly positive joining increments against any singleton and strictly negative ones against every larger rival set. Rows 2 and 3 have negative increments except against the pair 01, where they are positive. Let $d_h(T)$ denote the fixed signed joining direction and $K_h>0$ the factor multiplying all seven increments of row $h$. Set $G_{hj}=r_h(j)-r_h(h)$. All original singleton levels are arbitrary signed numbers. The small-scale and ratio tests below apply in every hard singleton column. The all-subsets bounded-remainder result used here refers to this particular word with the printed labels of W9.

## A compact remaining box for every fixed direction in W9

For each owner $h$ there is an explicitly constructed equilibrium of the three rivals when $h$ quits surely. No rival quits surely in this product. Write $p>0$ for its blank probability and
$$
 L_h=\sum_{\varnothing\ne T}\frac{\Pr(T)}p d_h(T).
$$
At date one use this product and let $h$ quit surely. After a blank let one hostile player $j$, with $G_{hj}<0$, quit surely at date two; the other three are prescribed to wait there. The centered value to $h$ upon reaching this date cannot exceed $G_{hj}+K_h\max(0,d_h(j))$, even under an arbitrary replacement. At the nonblank outcomes of the first date the owner gains the joining increments, and the passive receipts cancel. All replacements by another player terminate at date one since $h$ quits. Every replacement by $h$ terminates by date two. In particular the fixed prescribed terminal vector is an original signed uniform payoff whenever
$$
 K_h\,[\max(0,d_h(j))-L_h]\le -G_{hj}.
$$
For $j$ with $G_{hj}<0$ define $k_{hj}=+\infty$ if the bracket is nonpositive, and otherwise $k_{hj}=-G_{hj}/[\max(0,d_h(j))-L_h]$. One explicit lower threshold per owner is $k_h=\max_{j:G_{hj}<0} k_{hj}>0$. The strategy works for $K_h\le k_h$, including equality, at all choices of the other row factors. Every row has a hostile singleton in a hard column. All sixteen higher passive receipts can vary freely even after choosing the factors and do not enter these thresholds.

* For $h\in\{2,3\}$ its fellow in $\{2,3\}$ strictly prefers to wait. Players $a=0,b=1$ mix at odds $y_a=d_b(h)/|d_b(ah)|$, $y_b=d_a(h)/|d_a(bh)|$, respectively. Each active row's joining expression vanishes. Here $L_h=d_h(a)y_a+d_h(b)y_b+d_h(ab)y_a y_b$ and $d_h(j)<0$ at every singleton.
* For $h\in\{0,1\}$ write $b$ for the other member of $\{0,1\}$, distinct from $h$'s unique positive donor in the W9 singleton matrix. For $i=2,3$ let $t_{ih}=|d_i(h)|/d_i(01)$, and choose $c$ attaining $\min_i t_{ih}$. For $u\in\{0,1\}$ let $R_{uc}=d_u(v)/|d_u(vc)|$, with $v$ the other member of that pair. Mix $b$ at odds $t_{ch}$ and $c$ at odds $R_{bc}$. Their equations vanish. For the remaining rival $e$, conditional on $c$ waiting its expected joining increment is nonpositive since $t_{ch}\le t_{eh}$. Conditional on $c$ quitting, both its corner increments are negative. Thus it waits, including at a minimizing tie. In this product
$$
 L_h=t_{ch}|d_h(bc)|(R_{hc}-R_{bc})+d_h(c)R_{bc}.
$$
All the singleton $d_h(j)$ are positive in these two rows, so the date-two offer includes its positive joining term. All four rival products are independent of every $K_i$.

For every fixed hard $G$ in W9, every direction and every fixed choice of passive receipts, the 15 hybrid matrices from the large-scale theorem have degree zero and are $R_0$. In divergent-row-mask order 1 through 15, the positive-row class occurs at all masks except 4, 8 and 12, where the remaining universal $R_0$ class applies. Therefore there exists a finite $K_0$ such that every $\max_h K_h>K_0$ gives an original uniform payoff. This upper threshold may depend on $G$, the direction, and the passive receipts. Any genuine failure would lie inside the compact positive box $\prod_h[k_h,K_0]$, and equality at a lower threshold is already solved. If any lower threshold is infinite or exceeds $K_0$, all scales are solved for those fixed data. The generic game-level degree argument and this note are ordinary mathematics. [Hybrid degree proof](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md#a-bounded-four-row-scale-remainder-in-every-column)

## An all-scale ratio test, free in every higher passive receipt

If the sets of minimizers of $t_{c0}$ and $t_{c1}$ intersect, take a common $c$ and choose $h\in\{0,1\}$ with $R_{hc}\ge R_{bc}$. The displayed formula gives $L_h>0$ at every positive scale. The owner can now be protected using a hostile rival's independent private uniform clock on a long block after a blank. A replacement before this hostile clock yields at most the owner's own singleton, apart from a tie of probability at most the reciprocal of the block length; waiting past the clock yields the strictly worse hostile singleton. The clock remains sure to ring by the end under every deviation by $h$. The signed uniform comparison therefore follows at the fixed prescribed first-date vector. Nonowners always face the sure original owner even if they deviate, and only their first-date best responses matter.

The two minimizer sets can be disjoint only when $d_2(01)/d_3(01)$ lies strictly between $|d_2(0)|/|d_3(0)|$ and $|d_2(1)|/|d_3(1)|$. Thus the entire closed exterior of this interval is solved at all scales, all singleton matrices and all higher passive rewards in the hard columns. If the two endpoint ratios coincide then the only restriction besides the word is a single equality among four singleton joining magnitudes. All sixteen higher joining increments can then be chosen independently throughout the signed word. In the ledger's magnitude chart the three ratios use six different coordinates. All six magnitudes are independent with the same continuous law, so the ratios are independent, identically distributed and atomless. Each is the middle ratio with probability one third. Thus the common-minimizer test has exactly two thirds of the whole word's chart volume, with no dependence on the singleton or passive coordinates. Relabeling preserves this calculation. This adds a finite-scale branch to the compact box above. [Sure owner and the signed blank punishment](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md)

## A no-sure direction inside the interval

Here is a completion direction in which every sure opening fails at all sufficiently large common scales, even allowing an arbitrary continuation against refusal. The statement holds at each fixed hard matrix in all 21 singleton columns, all signed own levels and all sixteen fixed higher passive receipts. In fact only bounded native receipts are needed for the exclusion. The symmetry exchanging 0 with 1 and 2 with 3 specifies the two omitted rows in the table.

| Row | Signed increments at its seven rival sets |
|---|---|
| 0 | $d_0(1)=10$, $d_0(2)=d_0(3)=1$, $d_0(12)=-100$, $d_0(13)=d_0(23)=d_0(123)=-10$ |
| 2 | $d_2(0)=-4$, $d_2(1)=-20$, $d_2(01)=2$, $d_2(3)=d_2(03)=d_2(13)=d_2(013)=-1$ |

On the sure-0 face let $b=1,c=2,e=3$. If $c$ or $e$ is sure then $b$ strictly waits and consequently both outside players strictly wait, a contradiction. If $b$ is sure, the two outside players must mix at odds 2 each (a pure outsider has just been excluded). Then $b$ strictly waits by its negative corner sum $10-10\cdot2-100\cdot2-10\cdot4$. If $b$ waits surely the two outsiders strictly wait, and $b$ would quit. Hence $b$ mixes properly. When both outsiders mix, $e$'s indifference requires $y_b>10$, and $c$'s indifference implies $y_e=(2y_b-4)/(1+y_b)>1$. The row of $b$ then strictly prefers to wait because its first negative term in $y_e$ is $-100y_e$ against the positive constant 10. If $e$ mixes alone with $b$, the odds are $y_b=10,y_e=1/10$; the omitted $c$ strictly gains by joining, with unnormalized increment $16-11/10$. Both outsiders waiting would make $b$ strict. The unique rival equilibrium is therefore $b,c$ mixing at $y_b=2,y_c=1$, $e$ quiet. The sure owner has $L_0=20+1-200=-179$. The same bound applies on the sure-1 face by symmetry.

On the sure-2 face, row 3 strictly waits. The two core players' equilibria have one or the other acting surely alone, or both mixing at $y_0=1/10,y_1=1/100$. The owner respectively receives mean increment $-4$, $-20$, or a mean $pL_2$ with $L_2=-4/10-20/100+2/1000=-299/500$. The sure-3 face is identical by symmetry. Thus each compact rival equilibrium set gives a strictly negative unscaled mean, including the endpoints where $p=0$.

If $h$ refuses at date one and then waits forever, its continuation after a blank in **original payoff units** is bounded below by $\min(0,\min_{T\ne\varnothing}r_h(T))$, with the minimum over rival coalitions. In units centered at the own singleton, perpetual play pays $-r_h(h)$ and the lower bound is $\min(-r_h(h),\min_{T\ne\varnothing}Z_h(T))$. All these numbers stay fixed as the common scale grows. On a nonblank the difference between acceptance and refusal is exactly $K d_h(T)$. Hence for sufficiently large $K$ the strictly negative average gives a profitable refusal for every choice of continuation; a punitive continuation cannot reverse it. The strict rejection also excludes an arbitrarily accurate sequence of sure openings: a convergent subsequence of their first products would have rival best responses on the designated sure face, and its negative mean persists in a neighborhood. The finite-horizon cost of any signed terminal default for the wait-forever comparison is controlled by the same lower bound on the original zero default and the original passive receipts. The eventual gaps are strict for each fixed sufficiently large $K$.

In the W9 ordering, stationary single-owner profiles are excluded everywhere in the word. At donors $0,1,2,3$, respectively, the nonacting rows $1,0,0,1$ have $G_{ij}<0$ and $d_i(j)>0$. Their stationary waiting inequality $G_{ij}\ge w K_i d_i(j)$ fails for every positive odds $w$. The checked large-scale degree test consequently gives a nonsure multi-owner stationary uniform equilibrium on this no-sure ray in W9. The compact positive box is still unresolved for general directions in the strict ratio interval.

The sign orbit has six elements, all outside the previous 3,658,681-word all-sure obstruction union. The earlier rival/owner screen admits each; none has a terminal hexagon or three-ratio placement; equal magnitudes satisfy the common-minimizer sure theorem. The six new words are 197577, 334106, 418323, 1639724, 6424101, and 50594870. Relabeling the direction proves the all-sure obstruction separately for each fixed singleton column. The enlarged union is 3,658,687 per column. This is a strategy-class obstruction and contributes no unconditional whole word. Run `python3 math/experiments/FIN4_TWO_CORE_OWNERS_SMALL_SCALES.py` from the repository root to check the signs, previous whole-word masks, hybrid tests, orbit, overlap and exact refusal direction. [Exact checker](../experiments/FIN4_TWO_CORE_OWNERS_SMALL_SCALES.py) · [Prior obstruction union](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#every-one-of-the-79872-remaining-orders-contains-an-all-sure-obstruction)

## Explicit row gauges giving equilibrium at every finite scale and every passive table

Fix **any** hard W9 matrix $G$ and any joining direction in 197577, including one in the strict uncoupled-minimizer interval or the explicit direction above. There are explicit positive row factors $\lambda_i$, chosen from $G$ and the direction alone, such that **every** common scale $K>0$ with actual increments $K\lambda_i d_i(T)$ has an original signed uniform payoff for **every** assignment of the sixteen higher passive receipts. These receipts can be chosen after the gauge and $K$, with no magnitude bounds. The remaining requirements for a specified gauge can also be checked directly.

Choose $A,B>0$ with $\alpha_i=G_{i2}A+G_{i3}B>0$ for $i=0,1$. On the hard W9 branch there is a strictly positive $v$ with $Gv\gg0$, and the contributions from donors 0 and 1 to those two rows are nonpositive. Thus such coordinates exist. Explicitly set $A=1$ and take $B$ halfway between $|G_{02}|/G_{03}$ and $G_{12}/|G_{13}|$, in this strict order. Set
$$
 C=A+B,\quad D=AB,\quad
 \lambda_3=G_{32}/(A d_3(2)),\quad
 \lambda_2=G_{23}/(B d_2(3)).
$$
Both gauges are positive. For $i=0,1$ set $b_i=d_i(2)A+d_i(3)B>0$, $e_i=d_i(23)<0$, and $m_i=\max(0,b_i+C e_i)$. Use the previously calculated $L_i$ for its small-row rival equilibrium. The only new requirement on positive $\lambda_i$ is
$$
 \lambda_i\left[C b_i-D L_i+\frac{m_i^2}{4|e_i|}\right]\le\alpha_i,\qquad i=0,1. \tag{1}
$$
If the bracket is nonpositive any $\lambda_i>0$ works; otherwise all $0<\lambda_i\le\alpha_i/\text{bracket}$ work, including equality. Equivalently, given four positive gauges in advance, recompute $A=G_{32}/(\lambda_3 d_3(2))$, $B=G_{23}/(\lambda_2 d_2(3))$ and check (1) with these actual numbers. This covers an explicitly testable set of ungauged directions by setting all four gauges to one. [Hard W9 matrix facts](GLOBAL_FIN4_ATTACK__A_BOUNDED_FOUR_PRICE_REMAINDER_AT_EVERY_HARD_W9_MATRIX.md)

Write $P_i=Z_i(23)$ in centered units. If $P_i\le K\lambda_i L_i$ for either $i=0,1$, use that owner's sure face and have **both** 2 and 3 quit at date two after a blank. The refusing owner can wait for $P_i$ or join for $P_i+K\lambda_i e_i<P_i$. Thus $P_i$ is its exact best blank payoff, while its nonblank first-date gains sum to $pK\lambda_i L_i$. This validates the guard at every $K$, including equality. All replacements terminate by date two.

Otherwise let players 2 and 3 mix stationarily at respective odds $A/K$ and $B/K$, and let rows 0 and 1 wait. Both active rows are exactly indifferent because the rival odds at a proper two-player profile equal the foreign singleton difference divided by the actual joining increment. Each quiet row $i$ sees rival nonblank odds sum $C/K+D/K^2$. In the stationary wait-minus-quit residual divide by the squared probability of both rivals waiting, and multiply by $K^3$. The result is
$$
 [\alpha_i-\lambda_i C b_i]K^2+
 D[P_i-\lambda_i(b_i+C e_i)]K-\lambda_i D^2 e_i.
$$
This follows by expanding the passive odds sum $\alpha_i/K+DP_i/K^2$ minus the product of the nonblank odds sum and the joining sum $\lambda_i(b_i+D e_i/K)$. Using $P_i>K\lambda_i L_i$, (1) bounds the residual from below by
$$
 \lambda_i\left[\frac{m_i^2 K^2}{4|e_i|}-D m_i K+D^2 |e_i|\right]
 =\lambda_i\left[\frac{m_i K}{2\sqrt{|e_i|}}-D\sqrt{|e_i|}\right]^2\ge0 .
$$
Thus both quiet players can wait, however their two independent passive receipts were chosen. Because both active probabilities are strictly between zero and one, deletion of any one player preserves geometric absorption. The stationary terminal expected vector is an original signed uniform payoff. The other fourteen passive receipts never enter either branch.

For the printed integer W9 matrix and the exact no-sure direction above choose $A=B=1$, $\lambda_2=\lambda_3=1$. Here $\alpha_0=2,\alpha_1=1$, $b_i=2$, $e_i=-10$, $m_i=0$, and $L_i=-179$ for both quiet candidates. Equality is allowed in (1), so $\lambda_0=\lambda_1=1/183$ works. This gives a single rational joining ray with a uniform payoff at every $K>0$ and every passive table, despite eventual exclusion of all sure openings at each fixed passive table. For each fixed $G$, an entire open set of crossed directions has the same every-passive, every-scale guarantee by choosing the inequalities (1) strict around this construction. The unscaled direction need not satisfy (1). This leaves the central all-magnitudes W9 word problem open. [Independent review of the hybrid degree route](../feedback/FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE__BY_GENERAL_RETURN.md)

The original ungauged direction has a separate interval-certified continuation giving all eleven higher row-0 coordinates completely free at every scale, with the three specified child rows and a full region of observer singleton differences. [Ungauged physical continuation](FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY.md) · [Independent review of the small-row, no-sure and explicit-gauge results](../feedback/FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577__BY_GENERAL_RETURN.md)
