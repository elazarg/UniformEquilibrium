# A private equilibrium on the entire real matched-pair split line

**Result.** In the canonical matched-pair family with passive rewards $(-1,-1,t,t)$, every real $t$ gives an original uniform-equilibrium payoff. The previous [split-line reduction](CODEX_CLASS_ATTACK__SPLIT_LINE_OUTSIDE_THE_FOLD_INTERVAL.md) supplied the two exterior regions. An ordered backward return covers the entire closed interval
$$
                 -833/2500\le t\le-331/1000
$$
in one construction, including the two-date fold $\tau$. The left endpoint is below $\tau$: in the formula for $t(B)$ in the split-line reduction, $B=5367/10000$ gives $t(B)+833/2500=148219587715895909/99042741571586339349000>0$, with $0<A(B)<B<3/4$. This and the preceding reduction give the result on the real line.

The four independent private clocks choose finite dates or Never. Normalized nonempty exit rewards have each owner's singleton zero, mate singleton 3, either opposite singleton $-1$, and matched-pair participation $M=8/3$. At these raw units an owner's passive reward at the opposite matched pair is $T_i$, and joining that entire pair pays at most $T_i$. Against the successor singleton its participating pair reward is at most $-1+1/10$, and against the predecessor singleton at most $-1-1/10$. All 24 other nonsingleton entries may have any finite values. Own singleton levels and positive row scales are arbitrary. The theorem on the displayed compact interval persists in a neighborhood of the twenty rewards used on scheduled exits, including four independently perturbed passive rewards, as detailed below. The results are ordinary mathematics with reproducible interval and rational enclosures. Arbitrary completions in strict class 9 remain open.

## One full date and two solo dates

There are two scheduled groups $A=\{0,2\}$ and $B=\{1,3\}$. The state $V=(X_l,X_h,W_l,W_h)$ lists the current group's two values in increasing player-index order and then those of the opposite group. A full backward date schedules the opposite group, with its high and low players using, respectively,
$$
 p=W_l/(W_l-c),\qquad h=W_h/(W_h-c),\qquad c=1/3.
$$
The state for the enlarged calendar, listed in the interchanged group order, is
$$
 g(V)=(Mp,Mh,-1+C(1+X_l),-1+C(1+X_h)+(1+t)ph),\qquad C=(1-p)(1-h).
$$
This makes each mover indifferent. For an idle player the wait advantage is at least $CX_i-(w-z)/10$, where $w,z$ are the scheduled successor and predecessor hazards. Both quiet guards and all properness bounds will be checked at every genuine date used.

For the two-solo reset use $b=(r,s)$ in the closed rectangle
$$
 {\cal B}=[1.2945,1.2960]\times[.0655,.0673].
$$
Directly after solo 3, player 2 has value $r$, player 1 has value $s$, and players 0 and 3 have value zero. Prepending solo 3 with hazard $y\in[.58,.80]$ gives the starting state in $B$ order
$$
 L(b,y)=(3y+(1-y)s,0,-y,(1-y)r-y).
$$
At the far end of an even number of full backward dates one needs $W_l=0$. Then solo 0 is admissible with hazard $x=X_h/(1+X_h)$ and gives player 3 value zero. The two other reset values are
$$
 r'=(3X_h+W_h)/(1+X_h),\qquad s'=(X_l-X_h)/(1+X_h).
$$
Closing requires $(r',s')=b$. The six solo guards are given in the [eight-date proof](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md). For solo 0 their positive numerators are $cX_h+W_h,X_l+X_h/10,9X_h/10$. For solo 3 they are $cy+(1-y)s,\ y/10,\ (1-y)r-y/10$. The latter three are strictly positive throughout the stated reset rectangle and hazard interval.

## The bounded ordered orbit

Use $V=V_0+P(u,z)$, with scalar $u$ and $z\in\mathbb R^3$, where
$$
 10^5 V_0=(143127,121343,-38618,-27833),\qquad
 10^5P=\begin{pmatrix}
 69120&-78560&58380&8700\\
 55316&-56470&-73370&0\\
 -40257&22430&4410&-24640\\
 -23282&11650&-660&22480
 \end{pmatrix}.
$$
The order cone is $K=\{(a,d): a>0,\ \|d\|_\infty<.3a\}$. Write $v\succ w$ for $v-w\in K$. In this chart let $G=P^{-1}(g(V_0+P\,\cdot)-V_0)$. The following finite bounds hold on the entire displayed parameter interval.

1. On the convex box $-.065\le u\le.055,\ |z_i|\le.013$, both possible idle-group guards are strictly positive and both hazards lie strictly between zero and one. The derivative $DG$ maps every nonzero direction in the closed order cone strictly into $K$. Therefore $G$ preserves strict order between any two points in the box, by integration along the segment.
2. In that box use the thinner set $|z-h(u,t)|_\infty\le.0007$ for the polynomial $h$ in the [tube checker](../experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE.py). Writing $(u',z')=G(u,z)$, one has $|z'-h(u',t)|_\infty<.00059$ throughout the thinner set. The thinner set has $|z_i|<.007$. At $u=-.065$ even the larger box has $u'-u<-.003$.
3. Every reset $L(b,y)$ has 26 proper, strictly guarded full dates, ends in the interior of the thinner set with $.01<u<.055$, and there has $v\succ G(v)$. At fixed $t$ *every* low reset $(b_1,.58)$ at count 28 is above *every* high reset $(b_2,.80)$ at count 26 in the same strict cone. All full dates counted before entrance use their physical phase.
4. Split the $t$ interval into 22 closed equal slabs. For each slab there are a reference $u_c\in(-.060,-.040)$ and $z_c\in\mathbb R^3$. For each fixed $t$ in this slab and $|z-z_c|_\infty\le.0012$ there is a continuous section $u=U(z)$, $|U-u_c|<.0007$, with Lipschitz constant less than one in the maximum norm. Starting from $(U(z),z)$ in even phase, precisely 20 further full steps have proper hazards, satisfy all quiet comparisons, and end with $W_l=0$, both output coordinates $(r',s')$ strictly inside $\mathcal B$, and all solo-0 guards strictly positive. When $|u-u_c|\le.0007$ one has $|h(u,t)-z_c|_\infty<.00045$.

Here the cubes, slab centers, polynomial correction and date counts are auxiliary. The stopping argument uses the existence of these inequalities throughout the parameter range. In particular it needs no positive lower bound on the speed past the fold.

Extend $U$ to all $z$ by componentwise clipping to its cube, and put $H(u,z)=u-U(z)$. The extension is still Lipschitz with constant less than one. Therefore $v\succ w$ implies $H(v)>H(w)$. In the thinner set, $H=0$ implies that $|z-z_c|_\infty<.0007+.00045<.0012$, so the section point is genuine. The whole entrance has $H>0$ and the floor $u=-.065$ has $H<0$.

From count 26 onward, use a continuous auxiliary iteration: compute $(u',z')=G(v)$, set $\bar u=\max(-.065,u')$, and clip each component of $z'$ into $h_i(\bar u,t)+[-.0007,.0007]$. Starting at an entrance no edit takes place before a floor crossing. As long as the dates are genuine, $v_k\succ v_{k+1}$ at consecutive counts, initially by bound 3 and then by cone preservation. Thus neither endpoint can leave through the top, and bound 2 propagates the thinner set. At the first floor crossing the center becomes $-.065$ and stays there by bound 2. An even value of $H$ that becomes nonpositive stays strictly negative at every later even count. A state with $H=0$ has never used the floor.

Fix the table. If an upper reset $L(b,.80)$ stays on the upcoming side $H>0$ at every even count, there is already an equilibrium. This orbit cannot have been clipped. Its center decreases to a limit. The cone inequality bounds each sum of stable-coordinate increments in absolute value by $.3$ times the total decrease of the center. Thus the states converge to a limit $v_*$ in the compact tube, and continuity gives $G(v_*)=v_*$. In physical group order this yields a two-date fixed cycle. Its proper hazards and strict idle guards follow from bound 1. A degeneracy in the fixed-point equations, including the fold itself, requires no change in this argument.

Otherwise every upper reset reaches $H\le0$ and then $H<0$ on some even date. The upper resets form a compact rectangle. The open cover by the strict negative events at even dates gives a uniform finite bound on their first nonpositive even counts. Let $N$ be the largest such first count and select an upper reset attaining it. All upper resets have $H\le0$ at $N$, and the selected one still has $H>0$ at $N-2$. In particular $N\ge28$ because every count-26 entrance has positive $H$. 

Every lower reset at count $N$ has $H>0$. Compare it, starting at count 28, with the selected upper reset starting at 26. The delayed ordering in bound 3 propagates strictly through their common operations. The selected, smaller orbit is genuine through $N-2$; any intervening floor on the larger orbit is impossible because its image has strictly larger center than the smaller one's genuine image. Hence the two compared endpoints are truly ordered at $N,N-2$. Their $H$ values have the same strict ordering.

Run the continuous clipped iteration from any $(b,y)$ through count $N$. Clip its final $z$ to the section cube, evaluate the 20-date section return there, and call the returned reset $\widehat b$. The map
$$
 (b,y)\longmapsto\big(\widehat b,\operatorname{clip}_{[.58,.80]}(y+H(v_N))\big)
$$
is a continuous self-map of $\mathcal B\times[.58,.80]$. At a fixed point the lower and upper $y$-face signs just proved force $H(v_N)=0$. This state, its entire prefix, and the 20 dates of its section return are genuine. Its two solo dates recover $b$ and repeat the entire calendar. Each owner faces a recurring proper rival. This gives a geometric bound on survival uniform over its replacements, including Never; iteration of the one-date endpoint inequalities gives exact terminal Nash for unrestricted private deviations. Signed row levels and positive rescalings preserve comparisons because rival absorption is almost sure. The same uniform geometric bound makes the finite-horizon payoffs converge uniformly over those deviations. The original terminal payoff is therefore a fixed uniform-equilibrium target.

## Checking the finite bounds

Run both scripts from the repository root with Python 3 and NumPy, without optimization flags. They require no Lean or Lake invocation.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE.py
OPENBLAS_NUM_THREADS=1 python3 math/experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_EXIT.py
~~~

The [tube calculation](../experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE.py) works in binary64 round-to-nearest, with a center $m$ and an absolute outward radius $r$ for each interval. The padding in the scalar sums, products and reciprocals is $2^{-44}$ times one plus the displayed absolute size bound, over 500 binary64 unit roundoffs. For products the unrounded radius bound is $|m_1|r_2+|m_2|r_1+r_1r_2$. For the reciprocal it is $r/[|m|(|m|-r)]$ when the guard $|m|-r>0$ passes with padding. In that subtraction a near cancellation is exact by Sterbenz's lemma; away from cancellation the usual relative bound suffices. These outward pads also dominate the rounding of each unrolled sum of at most ten nonnegative products in the center-radius and affine updates. Subdivision radii include $10^{-14}$ for rational grid conversion. Ordinary floating comparisons that combine a few final magnitude bounds use strict margins larger than $10^{-10}$ on bounded quantities. Constants and the inverse of $P$ originate in rational arithmetic. 

For cone preservation the six projected covectors $.3(P^{-1})_0\pm(P^{-1})_i$ are applied to the physical derivative, multiplied by $P$, and bounded below on directions $(1,e)$, $\|e\|_\infty\le.3$. The central derivative margin exceeds $.003$. To check the narrow strip, differentiate the residual $G_s(u,h(u,t))-h(G_0(u,h(u,t)),t)$ with respect to $u,t$ on each tile, and bound its change from the tile center. On the stable box add the absolute row sums of $D_zG_s-h_u D_zG_0$ times $.0007$. The resulting radius is below $.00059$. For the 26-date entrances the checker propagates affine forms in four independent unit parameters for $r,s,y,t$ with a rigorous box remainder. For each step it bounds the derivative on the complete current box, retains the midpoints of derivative images of the four columns, and adds the remaining radii plus the transported prior remainder. The delayed test takes independent hulls over the two reset rectangles within each common parameter cell. It retains a cone margin exceeding $.00021$.

The [exit calculation](../experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_EXIT.py) constructs the 20-date graph on each slab in rational polynomial arithmetic. The unknowns are $u$ and the 40 hazards; the parameters are the three section coordinates $z$ and $t$. The equations are the 40 active contacts and the final $W_l=0$. A rational approximate inverse $B$ of the center's unknown Jacobian $J$ provides the preconditioner. A rounded affine predictor $S\approx-BF_{\rm par}$ carries the parameter displacements into the unknowns. The remaining enclosure uses absolute polynomial coefficients, as in the [eight-date proof](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md). For a guard with unknown row $a$ and parameter row $b$ at the center, the linear parameter term is bounded by $|aS+b|\theta$, preserving its cancellation before the nonlinear remainder is added. This checks every hazard, guard, reset coordinate and solo-0 inequality on the actual graph.

For clarity about continuity and transversality, the exit checker also bounds $|I-BF_{\rm unknown}|$ throughout the enclosure by a nonnegative matrix $D$. Let $q$ bound the row sums of the three columns of $|BF_z|$, with $t$ fixed. A positive rational vector $d$ satisfies $Dd+q<d$ and $d_0<1$. Hence the Newton map is a contraction in the weighted maximum norm, its unique root in the affine enclosure gives a continuous section, and implicit differentiation bounds each row sum of the unknowns' derivatives by $d$. In particular $U$ has the required Lipschitz constant. Only a separate continuous graph at each fixed table and slab is used.

## Independent perturbations

There is a common positive tolerance on the whole displayed compact interval. The twelve foreign singleton rewards, four matched participating rewards and four passive rewards may move independently by this tolerance in the stated native units. The eight crossed participating rewards and four joining triple rewards may increase within a sufficiently small tolerance of their original caps or decrease by any amount. The other 24 nonsingleton entries remain free. This conclusion is existential in the tolerance.

Indeed the two physical full maps become different smooth perturbations. Each active mate hazard changes to $W_i/[W_i-(G_{im}-M_i)]$, its active value to $M_i$ times that hazard, and the passive heads use the actual two crossed singleton rewards and passive double-exit reward. The solo reset at $y$ uses the corresponding actual singleton payoffs. The other solo hazard is $X_h/(X_h-G_{30})$, still proper. All the finite inequalities above, the clamping margin, Lipschitz bound, root enclosures and physical endpoint guards are strict and uniform on finitely many compact parameter boxes. The implicit graphs and their bounds persist on those boxes. Equality constraints at the two solos are imposed by the same zero child and the new hazard formula.

For the orbit argument compare equal phases. At entrance the nominal comparison with the state two dates later lies strictly in $K$, as follows by adding the first strict decrease and its image by the cone-preserving map. Both the even entrance and the next, odd entrance are strictly below the top. These strict statements persist for the two distinct physical maps. Even-to-even order then propagates through each full two-step operation, and the intervening odd-to-odd order follows by the one-step derivative cone condition. A bounded upcoming orbit thus converges along even dates to a fixed point of the physical two-step map, giving an admissible two-date cycle. The delayed comparison always uses the same physical phase on both sides. The same compactness and reset proof therefore applies. This produces original-game equilibria on a neighborhood in the 20 scheduled rewards without requiring the existence or smoothness of a fold for the perturbed table.
