# Signed core continuations near the nonmatching additive game

**Ordinary mathematics awaiting review.** An open set of four-player games admits a uniform-equilibrium payoff via a sequence of three-player dates with signed continuation values. These open sets accumulate at the equal-factor additive example in the [timing obstruction](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md). The proof does not give a ball about that equal-factor point in every direction.

## An explicit nonadditive interior point

Set $g=6/5$ and use the singleton matrix
$$
 G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-g&4&0\end{pmatrix}.
$$
Subtract own singleton levels on finite exits. Centered receipts $Z_i(S)$ are sums of the singleton entries for members of S when i is outside S, and minus $v_i$ times that sum when i belongs to S. Use
$$
 v=(1,1,1,2),\qquad Z_0(03)=-4-\eta,\qquad \eta=1/1000,
$$
with the last entry overriding the rule. Every sufficiently small independent perturbation in the 56 centered coordinates has UE. The four own levels can be arbitrary signed reals. In fact the seven higher entries involving 2 in each of rows 0,1,3 are unrestricted finite reals. They affect only offers on subdivided solo dates.

This point violates (P) of the [nonmatching-pair export](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#raw-family) since $Z_3(13)=12/5>6/5=f u_0$. The roles are forced. The unique mutually hostile pair is 01, their common favorite is 3, and 3 likes 0 but dislikes 1. The export's 60-coordinate overlap of UE and no-exact play uses strict (P) around $v_1<v_3<v_0$. The [three-price theorem](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md) has $v_0=3$ and fixed retained rows. Here both the [zero-core construction](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#the-two-zero-arm-at-arbitrary-singleton-magnitudes) and the [pair reset](ASTRA_INTERPOSED_PAIR__RESETTING_TWO_NONADDITIVE_CORE_ROWS_ON_WITNESS_EIGHT.md#a-joint-date-with-both-core-payoffs-restored) face a literal negative value. With zero successor in row 0 and proper positive 1 and 3, its tied value is $-\eta q_3(1-q_1)/2<0$. It cannot be paid by a nonnegative 01 reset. No assertion excludes all other producers.

Even checking the actual paired path of the export instead of (P) fails at this point. In its notation $K_3=-2/15$, $X,Y>0$ and its zero endpoint requires $4s+Y-gX+K_3XY=0$. Its actual pair rows have
$$
 \lim_{j\to\infty}2^{j+1}(g q_{1,j}-q_{0,j})=
 gX/(1+X)-Y/(1+Y)>0,
$$
since the numerator after clearing denominators is $4s+XY/15$. The row-3 assigned value there is $g q_1-q_0-K_3q_0q_1$, but its immediate offer is $2(g q_1-q_0)$. A sufficiently late reverse date has a strict violation. For any such fixed date the preceding physical rival survival stays positive in the truncation limit by the summable hazards.

## Preparing the continuation

Use the [two-zero solo preparation](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#preparation-of-the-return) in reverse construction order. Start from $Te_2$ for $0<p\le9/100$, $T=5p/(1-p)$. Prepend solo 3 with probability p, then solo 2 with probability $4p/(5+4p)$, then solo 0 with probability $l=7p/(15+19p)$. These give $(0,0,l,d)$ with $d=55p/(15+19p)<3/10$. The probabilities successively set coordinates 2,0,1 to zero. Each mover's continuation and singleton receipt are zero and all intermediate endpoints are nonnegative. For nearby singleton data use $T=-G_{23}p/(1-p)$, then solve for the two other probabilities by the same zeros. The positive coordinates after each step persist by continuity after dividing by p, including at zero. In particular the final coordinates $l,d$ (now denoting receipts) vary continuously after that division.

## A closed region of signed continuations

The active successor coordinates in order 0,1,3 are $(w_0,w_1,d)$ with
$$
 0<d\le3/10,\qquad |w_0|,|w_1|\le d/100 .
$$
Row 2 waits. Choose proper hazards $(x,y,0,r)$ so that all three movers are indifferent, writing $P_i,Q_i,H_i$ for unconditional passive numerator, immediate offer and rival blank probability. The equations $P_i+H_iw_i=Q_i$ with $w_3=d$ reduce exactly to
$$
 F=-[w_0(1-r)+\eta r]/4,\qquad
 y=(2r-F)/(1-F),\qquad x=(r+w_1(1-r)/12)/(1+w_1(1-r)/12),
$$
$$
 m=gy-x,\qquad 3m=(1-x)(1-y)d.
$$
For $0.16d\le r\le0.25d$, $|F|<0.00257d$, $|y-2r|<0.0026d$, $|x-r|<0.00084d$. Thus $0<x<0.076$, $0<y<0.151$, and $|m-1.4r|<0.004d$. At the left end $3m/d\le0.684$ and the right side divided by d exceeds 0.78. At the right end $3m/d\ge1.038$. The residual is strictly increasing with derivative bounded away from zero because $|\partial_r F|\le0.001$, $1.99<\partial_r y<2.01$, $0.99<\partial_r x<1.01$. This gives a unique continuous choice in this interval.

The new active coordinates are
$$
 w'_0=(w_0(1-r)-\eta r)(1-y)/2,\qquad
 w'_1=w_1(1-x)(1-r)/2,\qquad d'=2(1-x)(1-y)d/3.
$$
In particular $0.52<d'/d<0.68$, $|w'_i|/d'<0.009$ for $i=0,1$. The region is strictly preserved. For the quiet player $P_2=x+3y-5r$, $Q_2=-P_2$, and
$$
 1.35 < P_2/m <1.5.
$$
Indeed $|P_2-2r|<0.00864d$, so the ratio lies between $(2-0.054)/(1.4+0.025)$ and $(2+0.054)/(1.4-0.025)$. Hence each nonnegative quiet continuation pays its test.

All estimates with strict room persist on one neighborhood of the actual rewards. Use the scaled variables $(w_0/d,w_1/d,r/d,d)$ and divide the indifferences by d. They extend smoothly to $d=0$ after scaling x and y by d, since all terms vanish at blank. The first two equations solve separately for y and x with uniformly nonzero coefficients, then the final equation has the uniform derivative and endpoint margins above. In the ratio test use $m=-P_3$ for the perturbed game. In particular $Q_2<0$, $P_2>0$, $d'=Q_3=H_3 d-m$, and all three acting hazards are uniformly comparable to d.

## Closing the return

Starting from the prepared continuation, iterate the chosen reverse rows. Denote successive values of row 2 by $U_j$, starting from l. They update by $U_{j+1}=P_{2,j}+H_{2,j}U_j$. They remain nonnegative, bounded, and converge uniformly to a continuous $R(p)$ since each change costs $O(d_j)$ and the d's decrease geometrically. The other three coordinates tend to zero. From $d_j-d_{j+1}=m_j+(1-H_{3,j})d_j$ we have $\sum m_j\le d$ and $\sum m_j=d+O(p^2)$ as $p\downarrow0$. Also $U_j=O(p)$ uniformly. Hence
$$
 l+1.35d-O(p^2)\le R(p)\le l+1.5d.
$$
At the printed data $(7+1.35\cdot55)/15>5$ gives $R>T$ for sufficiently small p, while at $p=9/100$ the upper bound is strictly less than $5p/(1-p)$. These strict tests persist. Fix an interior p with $R=T$.

Use N reverse rows in physical reverse order, then the solo blocks 0,2,3, and repeat. Each block can be subdivided into finitely many dates of arbitrarily small hazard. At every solo subdate the mover is indifferent, quiet owners have nonnegative assigned values by interpolation, and joining offers are at most a table-dependent constant times the largest solo hazard. Every triple date has exact active ties and obedient waiting by 2. The period seam error tends to zero. Each unilateral replacement leaves at least one of the fixed positive solo probabilities of 2 and 3, giving a geometric bound on rival survival in periods. Telescoping to any deadline charges the solo error at most once and the seam errors in a geometric sum. Never obeys the same bound by taking the limit. Arbitrary behavioral changes mix these deadlines on the unique blank history. The same survival bound gives uniform convergence of finite-horizon averages at each fixed finite period. Restoring own singleton levels is exact at termination and yields the fixed target $\ell+Te_2$ before accuracy is chosen.

## Approaching equal factors

Replace $v_3=2$ by any $1<v_3\le2$ and first take $\eta=0$. At zero core successor the same elimination gives $x=r,y=2r$ and
$$
 1.4(1+v_3)r=(1-r)(1-2r)d.
$$
There is a unique proper root for $0<d\le0.3$ with $r\le d/2.8$. At these central continuations $P_2/m=10/7$ and $d'/d=\theta(1-r)(1-2r)$ with $\theta=v_3/(1+v_3)>1/2$. This strictly contracts d, uniformly away from zero after division by d. At $d=0$ in scaled coordinates the two transverse multipliers for $w_i/d$ at zero are $1/(2\theta)<1$, since $w_i'=H_iw_i/2$ for $i=0,1$. Thus a sufficiently thin closed box about zero in the two scaled core coordinates maps strictly inside itself for $0\le d\le d_*$ with some $d_*>0$. The elimination has nonzero derivative throughout the central compact graph, including the scaled origin, so both this property and the strict ratio and quiet tests persist for arbitrary sufficiently small perturbations. The number of initial steps required to reach $d<d_*/2$ at the central data is bounded independently of p by geometric contraction. Continuity on the scaled compact parameter interval keeps those finitely many steps inside the proper graph and puts their output inside the thin box at $d<d_*$. The preceding sum bounds and strict crossing therefore apply with no uniformity requested as $v_3\downarrow1$.

This gives full-dimensional open sets of solvability converging to the equal-factor point. In particular lowering $Z_0(03)$ by any sufficiently small positive amount at each fixed $v_3>1$ still works outside (P) and both zero-core and nonnegative reset tests. The export excludes exact Nash at the additive centers with positive own levels. I do not claim an exact-Nash exclusion for the perturbed tables.

The semantic endpoint inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`). The proof uses direct geometric tails. No Lean checks ran. A remaining question is how to continue through loss of transverse contraction when an active core factor exceeds the factor of 3.

## A uniform neighborhood at equal factors and a test without proportionality

The [independent check of the preceding proof](../feedback/ASTRA_FINITE_RETURN__SIGNED_CORE_CONTINUATIONS_NEAR_THE_NONMATCHING_ADDITIVE_GAME__BY_ASTRA_INTERMEDIATE_EXISTENCE.md) concerns exactly the bytes before the blank line preceding this heading. This additional argument is separate.

At the equal-factor additive point there exists a **single relative neighborhood** in which every table satisfying just
$$
 Z_i(ij)=-v_iG_{ij}\qquad(i,j\in\{0,1,3\},\ i\ne j),
 \qquad 0<v_0,v_1\le v_3
$$
has UE. All other coordinates may move independently in the neighborhood, with the same 21 unrestricted entries and arbitrary own levels as before. The radius does not shrink as the factor gaps vanish. In fact the six equalities can be replaced by the following inequalities on a matrix computed from the same six receipts.

In order $0,1,3$ let A be the singleton principal matrix and J the hollow matrix of the six centered participating pair receipts. Put
$$
 M=J(J-A)^{-1}=\begin{pmatrix}B&b\\ c&h\end{pmatrix}
$$
in blocks of sizes two and one. At the center $J=-A$ and $\det A\ne0$. Use the sup norm on column vectors, its subordinate matrix norm on B, and the sum of absolute entries on c. There are fixed constants $0<\rho<R$ such that a sufficient condition throughout one common neighborhood is
$$
 \|B\|_\infty+\|b\|_\infty/\rho\ \le\ h-R\|c\|_1. \tag{5}
$$
For the proportional pairs, M is diagonal with entries $v_i/(1+v_i)$, proving the asserted uniform result. At strictly ordered transverse factors $v_0,v_1<v_3$ the test is strict and allows independent perturbations of **all six** entries. It also gives directions that need no strict factor gap.

To prove this, write $z=(w_0,w_1)/d$ and let $F(d,z)$ be the new two core coordinates divided by the new d. On a small fixed tube $0\le d\le0.3$, $\|z\|_\infty\le R$ the scaled tie equations have a smooth physical solution, with the scaled hazards uniformly positive, $0<d'/d\le\lambda<1$, the strict quiet inequalities and $1.35<P_2/m<1.5$. Indeed the central proper branch in the preceding section at $v_3=1$ has those margins and a simple final scalar equation throughout the compact d interval. Use $m=-P_3$. At $d=0$, if a denotes the vector of the three scaled hazards then $(J-A)a=(z,1)^T$ by the linear terms of the ties. Consequently
$$
 F(0,z)=(Bz+b)/(cz+h).
$$
Near the central data the denominator exceeds a fixed positive constant. Thus (5) implies $\|F(0,z)\|_\infty\le\max(\rho,\|z\|_\infty)$.

Write $\epsilon$ for the distance to the center on the restricted data. At central data $F(d,0)=0$ identically. Uniform smoothness gives
$$
 \|F(d,z)-F(0,z)\|_\infty\le Cd(\epsilon+\|z\|_\infty),
$$
by bounding $\partial_d F$ relative to its zero value at central data and $z=0$. Therefore $a_j=\epsilon+\max(\rho,\|z_j\|_\infty)$ satisfies $a_{j+1}\le(1+Cd_j)a_j$ while in the tube. Starting from $z_0=0$ this bounds every iterate by
$$
 (\epsilon+\rho)\exp(0.3C/(1-\lambda)).
$$
Choose R and the preliminary neighborhood first to obtain C and $\lambda$, then $\rho$ and the final neighborhood sufficiently small that this expression is below R. This proves invariance by induction. All steps of the quiet-coordinate crossing and the signed payoff argument now apply unchanged.

### A first-order obstruction to an unrestricted continuation of this branch

An independent perturbation of just $Z_0(03)$ can destroy this small tube. With the printed equal factors, decrease that entry by $\eta>0$ as above while keeping $v_3=1$. Start at zero core. Then row 1 stays zero and $x=r$ on every proper triple tie. With $d>0$ the ties give
$$
 d'=(1-r)(1-y)d/2,\qquad
 w'_0/d'=w_0/d-\eta r/((1-r)d).
$$
Inside any sufficiently small fixed tube, $r/d$ is bounded below positively. Thus the normalized core exits the tube in $O(1/\eta)$ steps. The obstacle is already linear in the perturbed pair receipt. This excludes indefinite use of this bounded-ratio branch. It does not exclude a different preparation, a change of support, a different normalization or UE. A useful next test is to change supports before this drift leaves the range of proper triples.

## Continuing after the drift by using the negative coordinate

**Further argument for separate review.** In fact the very perturbation obstructing the bounded-ratio construction also gives open sets of UE. Use all four equal factors one, and decrease the centered $Z_0(03)$ alone from $-4$ to $-4-\eta$. For every sufficiently small fixed $\eta>0$ the resulting game and an open neighborhood in all centered coordinates have UE. This violates the zero-core and nonnegative reset tests. It lies on the (P) boundary, but its open neighborhood contains games strictly violating (P), for example by then increasing $Z_3(13)$ slightly. Thus this extension is relevant even where the matrix test (5) fails. For that test, a negative drift already prevents a bounded tube starting at zero.

Fix a compact p interval $[p_L,9/100]$ with $p_L>0$ small enough for the strict scalar crossing at equal factors. At the unperturbed data the limiting quiet value $R(p)$ has a positive minimum on this interval: the initial l is positive and the triple contributions positive with strictly positive product survival by summability. At a sufficiently late fixed reverse index the three active values are uniformly small, the quiet value is close to $R(p)$ and all subsequent changes can be made uniformly small. The finite prefix in **reverse** order persists for small perturbations by simple roots and the strict quiet margins at those finitely many dates, since p is bounded away from zero. We detail why the remaining infinite iteration also persists.

First stay on the one-parameter family. The exact equations above give $w_1=0$, $x=r$, $a=-w_0\ge0$ and
$$
 a'=\tfrac12(1-y)((1-r)a+\eta r),\qquad
 d'=\tfrac12(1-r)(1-y)d .
$$
Use the new scale $L=a+d$. Near zero solve after dividing the ties by L, keeping $a/L,d/L$ on the closed unit simplex. The limiting hazards at first order are
$$
 r_{\rm lin}=\frac{2d+g a}{4(2g-1)+g\eta},\qquad
 y_{\rm lin}=(r_{\rm lin}+d/2)/g,\qquad x_{\rm lin}=r_{\rm lin}.
$$
Indeed $y=2r-(a-\eta r)/4$ at first order, and $2(gy-r)=d$. The denominator is positive. Uniform simple elimination on the simplex gives proper positive hazards bounded above and below by constants times L at every sufficiently small $L>0$ and all sufficiently small $\eta\ge0$. The displayed updates preserve the closed cone and give $0<L'\le0.6L$ after shrinking these bounds. At $\eta=0,a=0$ the branch is the original triple branch, so the finitely many preceding choices join it by local uniqueness.

The quiet immediate offer can now be **positive**. It and the change in quiet value on each reverse step are bounded in absolute value by $C L$ with a fixed C since rewards are bounded and rival exit probability is $O(L)$. Choose the earlier fixed reverse index so late that $CL/(1-0.6)$ at entry is less than one eighth of the positive quiet minimum and of each strict crossing margin, first at $\eta=0$, then by finite continuity. Require the same precision on the quiet value at entry relative to the central $R(p)$. The resulting positive quiet value pays every test. Uniform convergence gives a continuous return with both crossing signs unchanged. This proves existence along the direction by the same truncation and geometric payoff argument.

Finally fix such an $\eta>0$. By the exact ratio identity, $a/d$ grows by at least a positive constant times $\eta$ on every tail step, uniformly in p, since $r\ge cL$. Thus $d/a\to0$ uniformly, with $w_1=0$. Scale all three indifferences by a and use transverse variables $(w_1/a,d/a)$, allowing both signs. At zero scale and zero transverse coordinates the limiting solution still has all scaled hazards positive by the formulas above. The transverse map fixes zero and its derivative there is
$$
 \frac{1}{1+\eta g/[4(2g-1)+g\eta]} I_2 .
$$
Indeed the two numerator linear terms are $w_1/2,d/2$ and the denominator is $(a+\eta r_{\rm lin})/2$ on the axis. This derivative strictly contracts. A small closed transverse box is mapped strictly inside itself at all sufficiently small scales with $a'/a$ positive and bounded strictly below one, even with arbitrary sufficiently small independent payoff perturbations. This follows by the same smooth scaled elimination at the simple limiting solution. A finite further number of reverse steps reaches its interior uniformly in p at arbitrarily small scale. Repeat the finite continuity argument up to that index, using the preserved positive quiet margins. The remaining tail changes the quiet value by $O(a)$ uniformly by contraction, so the crossing and all quiet comparisons persist. This proves the open-neighborhood claim. The constants for this last step can depend on the fixed $\eta$.

## A direct test with six independent pair rewards

For a test at the literal equal-factor table, use either (5), which allows arbitrary nearby triple receipts, or the following **signed test**, which allows independent perturbations of all six pair receipts. The earlier explicit point at factor two and the negative-coordinate continuation establish additional open neighborhoods. All use the same solo preparation and scalar crossing. The signed test includes the decreasing one-entry perturbation itself. The separate negative-coordinate argument gives its stability in *all* directions.

Work near the printed equal-factor additive game. Only the same 21 higher receipts and own levels are exempt from the neighborhood restriction. On the active set $I=\{0,1,3\}$ use signs $\sigma=(-1,1,1)$ in this order. Choose positive multipliers $v_i$ near one for $i\in I$. For the two other members $j,k$ of I require
$$
 A_{ij}=\sigma_i(Z_i(ij)+v_i G_{ij})\ge0,\qquad
 A_{ik}=\sigma_i(Z_i(ik)+v_i G_{ik})\ge0,
$$
$$
 \sigma_i(Z_i(013)+v_i Z_i(jk))\ \ge\ -3(A_{ij}+A_{ik}). \tag{6}
$$
These suffice for UE on one common neighborhood, allowing weak equality. For a mechanical test all inequalities in each multiplier are affine. A convenient choice on the original singleton matrix is $v_i=1$. Independently **decrease** the two centered participation receipts of 0 on $01,03$ by any small nonnegative amounts and independently **increase** the four receipts of 1 on $01,13$ and 3 on $03,13$ by any small nonnegative amounts. All other receipts can stay fixed. These are changes of raw rewards with singleton levels and passive counterparts fixed.

### Why the signed test works

At each triple tie the output obeys
$$
 (1+v_i)w'_i=v_iH_iw_i+Q_i+v_iP_i.
$$
If the hazards are below $1/4$, (6) implies $\sigma_i(Q_i+v_iP_i)\ge0$. Indeed the weights of the two singleton events are each at least three times the joint event weight. Thus the region
$$
 (w_0,w_1,w_3)=(-a,b,d),\qquad a,b,d\ge0
$$
is preserved wherever such proper ties exist.

Take $L=a+b+d$. At the central table and zero scale the limiting hazard equations are
$$
 y=2r-a/4,\qquad x=r+b/12,\qquad gy-x=d/2,
$$
where all quantities in this linear system are scaled by L. In particular
$$
 r=\frac{d/2+g a/4+b/12}{2g-1},\qquad y=(x+d/2)/g .
$$
All three scaled hazards are strictly positive on the entire closed unit simplex $a+b+d=1$, even at each pure vertex. The system is nonsingular. The implicit function theorem on this compact simplex therefore gives proper hazards uniformly comparable to L for sufficiently small positive L and every sufficiently nearby table. The signed total $L'$ divided by L is identically $1/2$ in the central linearization. Consequently $0.4L<L'<0.6L$ uniformly after shrinking both ranges. This is a contraction of total size, with no dependence on which coordinate dominates.

Use the same compact p interval and strictly positive minimum of the central quiet return as in the preceding section. Choose the fixed finite reverse prefix long enough that the active total at its end lies strictly in the small range above, with $CL/(1-0.6)$ less than one eighth of the quiet minimum and of both crossing margins. Here C bounds the quiet change and offer per unit L on the compact tail region. All central prefix hazards are below $1/4$ since $r\le0.3/2.8$ and $y=2r$. At all finitely many steps the strict hazards, simple eliminations and quiet margins persist uniformly in p. For nearby tables obeying (6), the prefix starts in the signed region and stays there by the tie identity. Hence its endpoint is valid input for the small-scale theorem. The remaining changes and offers are summably bounded as in the preceding proof, giving the same continuous scalar crossing, vanishing seam and original fixed payoff.

### Benchmark and remaining directions

At own levels one and with the six independent changes all strictly positive in size, all inequalities in (6) are strict at $v_i=1$. Even the triple test is strict with the triple receipts unchanged. This is an open set after allowing perturbations of every centered coordinate. Since $Z_3(13)$ increases and $Z_0(01)$ decreases, (P) fails. Also $Z_0(03)$ decreases, so the immediate offer plus the passive contribution of 0 is strictly negative whenever a rival in 13 acts with proper odds, ruling out a joint date with zero core successor and nonnegative core output. These tables admit no nearly sure opening and no stationary approximations at sufficiently small perturbations. Both gaps at the additive center follow from the [export](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#a-separating-nonmatching-proportional-family), with the near-sure assertion also following by taking first-row limits in the [box test](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md#row-algebra-and-bounded-exposure). Each fixed-profile terminal gain changes by at most twice the sup-norm reward change. Since the equal-factor table also has no exact terminal Nash, it is important that the perturbation statement here uses only the two positive gaps. No new exact-Nash gap is inferred.

The [Low/Charge test](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md#finite-game-and-raw-hypotheses) fails on this same neighborhood. On 013 the hazards $(1/5,1/5,1/50)$ give strictly positive centered Quit offers at the additive center, while the joining increments against singleton 0 of 1 and 3 sum to 10. Both obstructions persist.

For example, reversing the sign of the $Z_0(03)$ change while keeping $Z_0(01)$ at its additive value forces $v_0\ge1$ and $v_0<1$ simultaneously in (6). If $Z_3(13)$ is also increased then (P) fails as well. The signed-region argument by itself gives no conclusion for those changes. This describes an uncovered direction of these tests, without excluding other equilibrium families.

## Where the triple sequence and a change to pair 13 both stop

The following is a sharper unresolved direction than just changing one pair. Use the printed equal-factor table and modify precisely
$$
 Z_0(03)=-4+a,\qquad Z_1(13)=-6-b,\qquad Z_3(13)=g+c,
 \quad 0<a\le b\le 1/10,\quad 0<c\le b/1000.
$$
For instance take $a=b=1/100$, $c=1/100000$. The last change breaks (P), and the first breaks (6) for every multiplier. Two specific continuation mechanisms fail below. Existence on such a mixed direction is not decided by these failures.

### Exact triple ties cannot continue indefinitely

Start as before at $(w_0,w_1,w_3)=(0,0,d)$ with $0<d\le0.3$. Write $A=w_0$, $B=-w_1$. At each proper reverse triple tie the updates are
$$
 2A'=(1-y)((1-r)A+ar),\quad
 2B'=(1-x)((1-r)B+br),\quad
 2d'=(1-x)((1-y)d+cy).
$$
Thus all three coordinates in this convention remain nonnegative. The tie equations are
$$
 4y=8r+(1-y)((1-r)A-ar),\qquad
 12(r-x)=(1-x)((1-r)B-br),
$$
$$
 (1-x)(1-y)d=2(gy-x)+c(1-x)y.
$$
They imply $y\ge1.975r$, $x\le1.009r$, hence $d\ge2r$ and $y\le(d+2x)/(2g)\le d$. In particular $d'\le(1+c)d/2$, so the range persists. Since $y>x$ and $a\le b$, induction gives $A\le B$. Also
$$
 (1-r)B=12(r-x)/(1-x)+br\le(12+b)r.
$$
Consequently $B\le15r$, $B/d\le7.5$, $y\le2r+B/4\le6r$. Using $x\le0.16$, $y\le0.3$ in the last tie gives $d\le25r$. Therefore
$$
 \frac{B'}{d'}-\frac{B}{d}
 =\frac{(y-r)B+br-cyB/d}{(1-y)d+cy}
 \ge \frac{(1-45/1000)b}{25+6/10000}>\frac b{27}.
$$
Thus fewer than $1+27\cdot7.5/b$ such steps are possible, independently of the starting d. Merely changing the scaling or allowing values of both signs cannot repair this exact triple branch.

### Why a terminal reverse sequence of 13 pairs fails

Consider an infinite tail in reverse construction order consisting only of proper 13 pairs and intended to approach zero in coordinates 0,1,3. Let $X=-w_1/6$, $Y=w_3/g$ be the input continuations. Write $u=1+b/6$, $v=1+c/g$, so $u>v$. At every such tie $X,Y>0$ and
$$
 r=X/(1+u+X),\quad y=Y/(1+v+Y),\quad X'=u r,\quad Y'=v y.
$$
The geometric summation from the [paired return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#two-solo-blocks-then-a-pair-block-in-reverse-construction-order) now gives $y/r\to0$. Indeed $X_j=(u/(1+u))^j X/[1+X(1-(u/(1+u))^j)]$, and similarly for Y with v. The zero limit in row 0 requires its continuation after the current prepend to satisfy
$$
 w'_0=2Y'-4X'+O(X'Y').
$$
To see this directly, the further prepends have total singleton weights $Y'+O(X'Y')$ and $X'+O(X'Y')$ after division by their survival product, and simultaneous weight $O(X'Y')$, by the same summation. But $Q_0=2y+(-4+a)r+O(yr)$. Hence $(w'_0-Q_0)/r\to-4(u-1)-a<0$, violating a quiet comparison. This also excludes that particular fixed infinite tail after any finite preparatory sequence. It does not exclude other changes of support, nonzero core targets, or a sequence of approximate calendars unrelated to truncating one exact infinite branch.
