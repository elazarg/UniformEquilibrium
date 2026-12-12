# An unrestricted W4 recipient after two changes of stationary support

In physical order $(A,D,B,C)=(0,1,2,3)$, the nonempty rewards received by $C$ can be any fifteen real numbers. There is an open neighborhood of the three other centered rows around the calibration below, chosen **before** the whole row of $C$, on which every such game has an original uniform-equilibrium payoff. The three other own singleton levels can also be any real numbers. The displayed point with the printed W4 singleton matrix and word **173626532** excludes every sure opening and all stationary supports with at most three owners, yet has a four-proper stationary payoff. It is the word with two sure-$C$ square sign patterns among the earlier [25-word W4 construction](FIN4_POSITIVE_SWITCH__THREE_PAIR_DATES_INSIDE_THE_FOLDED_W7_BOX.md#two-exteriors-at-arbitrary-hard-w4-singleton-magnitudes). The full-word problem allows the other three rows to range beyond this neighborhood.

## Native calibration and its support obstruction

Let $s_i=r_i(i)$, $Z_i(T)=r_i(T)-s_i$ for nonempty $T$ omitting $i$, and $d_i(T)=r_i(Ti)-r_i(T)$. The centered singleton matrix is
$$
G=\begin{pmatrix}0&-1&-2&3\\-2&0&-1&3\\-1&3&0&-1\\3&-2&-1&0\end{pmatrix}.
$$
All higher passive receipts are zero. The seven increments in each row, ordered by increasing nonempty rival bitmask, are
$$
\begin{array}{c|rrrrrrr}
 A&-10&-60&-20&100&-20&-60&100\\
 D&-10&-10&-10&-10&60&10&-30\\
 B&-10&-100&-30&-10&10&60&-10\\
 C&100&60&10&30&20&20&-1000000
\end{array}.
$$
The [exact checker](../experiments/FIN4_W4_FREE_OBSERVER_AT_THE_DOUBLE_SQUARE.py) constructs the same rows from the ledger edge order and word.
At the obstruction calibration set all four original own levels to one. Reproduction from the repository root is `python3 math/experiments/FIN4_W4_FREE_OBSERVER_AT_THE_DOUBLE_SQUARE.py`. The 65 possible sure-opening statuses take 375 Bernstein nodes. The necessary sure-owner inequality uses the original refusal floor $\min(-1,\min_T Z_i(T))$ on a rival blank, so it permits arbitrary behavioral punishment after a refusal. For every proper pair and triple the analogous stationary zero-or-wait tests are excluded in 418 nodes. The four single-owner odds intervals are empty, and AllNever fails since each own level is positive. The [near-blank full regret bound](FIN4_ORIGINAL_SOURCE__FULL_TERMINAL_REGRET_SEPARATES_STATIONARY_HAZARDS_FROM_BLANK.md) applies because this printed singleton matrix is $R_0$. Limits at a nonblank solo still satisfy the rivals' scalar waiting guards, by continuity of the rival deadline and permanent-wait comparisons. Hence a sequence of stationary products with terminal regret tending to zero has every hazard bounded away from both zero and one. The benchmark checker also certifies a four-proper root in the physical hazard cube. These exclusions concern this calibration. Its 21 non-$C$ joining signs leave 128 strict refinements, of which 15, including the native word, lie outside the full sink/face/fan/tree/adverse-corner baseline.

## A curve determined solely by the three given rows

Write $x=(a,d,b,c)$ for odds. Put $x_T=\prod_{j\in T}x_j$ and sum below over nonempty rival coalitions. The stationary wait-minus-quit inequality, after multiplying by positive factors, is
$$
 F_i(x)=\sum_T Z_i(T)x_T-\left(\sum_T x_T\right)\left(\sum_T d_i(T)x_T\right)\ge0.
$$
For proper mixing equality is required. Against permanent rival hazards this compares the expected receipt at the first rival exit with the immediate quit offer. We construct a continuous path of actual best responses of $A,D,B$ with $a,c>0$ at every nonblank point.

First put $(d,b,c)=a(U,V,W)$. Divide the three child fields by $a$. At $a=0$ their linear equations in $(1,U,V,W)$ give $z=(1,7/10,13/10,11/10)$. The checker gives 146 closed interval charts of the same root for $0\le a\le81/1000$. For each chart it proves a strict contraction of the rationally preconditioned equations uniformly throughout the parameter interval. Point certificates inside both neighboring boxes identify the two roots on each seam by uniqueness. Both endpoint roots are checked inside the incident boxes. The floating point proposals enter only as rounded rational box centers and preconditioners. Throughout these boxes $V,W>0$, and $U>0$ through $a=0.0804$, whereas $U<0$ at $a=0.081$. Stop at its first zero. At every possible such point
$$
                0.0193<c<0.0195,\qquad 0<b<1/80.
$$
This first-zero test requires no monotonicity of $U$.

On $d=0$ the remaining $A,B$ equalities become respectively
$$
 -2b+3c-(b+c+bc)(-60b+100c-60bc)=0,\qquad
 -a-c-(a+c+ac)(-10a-10c+10ac)=0 .
$$
For $0.0193\le c\le0.03$ use the unique positive $a(c)$ root of the second quadratic and the lower $b(c)$ root of the first. Its constant $c(3-100c)$ is positive until $c=0.03$, where $b=0$. The leading coefficient is positive, its linear coefficient negative, and its discriminant strictly positive on the whole interval, as checked while evaluating the two explicit quadratic formulae. On the possible splice collar the first quadratic is strictly negative at $b=1/80$, identifying the physical incoming root with the lower one. Here the silent $D$ field equals
$$
 -2a-b+3c-(a+b+c+ab+ac+bc+abc)(-10a-10b-10ab-10c+60ac+10bc-30abc).
$$
Its derivative on the selected root is strictly positive for $0.0193\le c\le0.0195$, and its value is strictly positive on $[0.0195,0.03]$. Both assertions use 23 closed interval cells in total. It was zero at the splice by the incoming $D$ indifference. Thus $D$ can wait along the entire outgoing path.

At the second splice $d=b=0$ and $c=3/100=G_{AC}/d_A(C)$. Keep this $c$ and increase $a$ from the last $a(c)$ to any arbitrarily large finite value. The $A$ field is identically zero. The quiet $B$ field is its preceding quadratic in $a$ with positive leading coefficient and negative constant, so it is nonnegative starting at its unique positive zero. The $D$ field becomes $8.446a^2-1.445a+0.099$, with positive leading coefficient and negative discriminant. All three child comparisons remain lawful on this entire pair ray.

## Arbitrary observer rewards and signed payoffs

For any new row of $C$, form its actual centered singleton matrix $G'$ including the unchanged child rows. Write $M$ for the $A,D,B$ principal block. Block elimination yields
$$
  \lim_{a\downarrow0}F_C(x(a))/a=(G'z)_C
     ={z_C\det G'\over\det M},\qquad \det M=11.
$$
Indeed $M z_{ADB}+G'_{ADB,C}z_C=0$. If $\det G'\le0$, the existing original singleton theorem already gives UE on the new signed game, including singular matrices and tied comparisons. It states that any original no-UE game has strictly positive native determinant, without a genericity hypothesis. [Strict inverse-column reduction, Part I](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md)

For $\det G'>0$, $F_C>0$ near the blank for each fixed finite choice of all the new rewards. On the last ray the actual field is $a(G'_{CA}-a d_C(A))$. Thus if $d_C(A)>0$, or $d_C(A)=0$ and $G'_{CA}<0$, the ray reaches a strict negative value. By continuity at both splices there is a finite physical point with $F_C=0$. At it $A,C$ have positive finite odds, the two other owners satisfy their physical stationarity conditions, and every unilateral behavioral replacement faces a stationary rival of positive hazard. Comparing first actions or mixing over deterministic deadlines proves the terminal optimality against every replacement. Geometric survival under each deletion gives the signed uniform average statement with the actual honest terminal payoff as fixed target.

In the other cases $d_C(A)<0$, or $d_C(A)=0$ and $G'_{CA}\ge0$. Use sole owner $A$ at sufficiently large finite odds $w$ that $G'_{iA}\ge w d_i(A)$ for all $i\ne A$. This is possible because the two fixed children have $d_D(A),d_B(A)<0$. The owner has a hostile donor $D$ with $G_{AD}<0$ and $d_A(D)<0$. Apply the [signed proper-solo construction](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#equilibrium-on-the-obstructed-rays-with-all-passive-receipts-fixed), whose finite punishment and final anchor ensure absorption under every replacement. It covers arbitrary signed own levels. This branch and the determinant exit assert an original uniform payoff, with no claim that one stationary product alone handles every possible own level.

The determinant sign is the only restriction on $C$ used on the curve branch. The crossover point, the selected target and the horizon threshold can depend on the full assigned game. No finite cutoff or accuracy estimate uniform in its unbounded row is used.

## Stability and relation to earlier constructions

The compact first-sheet contractions and shared endpoint inclusions are strict. They persist after small changes of all three child rows, since their divided fields and derivatives extend polynomially to $a=0$, including arbitrary nearby higher passive values. The positive normalized tangent and $\det M>0$ persist. On the $D=0$ face the two equalities remain separate quadratics in $b$ and $a$. Each selected root is simple throughout the closed interval. Extend both slightly past the terminal $c$ as real roots before restricting to nonnegative odds. The lower root reaches zero at the new simple endpoint $c_0=G_{AC}/d_A(C)$, remains positive up to it, and the collar isolating it from the other root persists. Strict $D$ derivative on the splice collar and strict positivity thereafter persist. At $c_0$ the quiet $B$ quadratic still has positive leading coefficient and negative constant, and $D$'s quadratic still has positive leading coefficient and strictly negative discriminant. The signs of the fixed solo guards and hostile donor remain strict. These finitely many compact strict tests choose the neighborhood **before** all fifteen entries of $C$. The zero crossings of the observer's own arbitrary field need not be uniform or transverse.

The [one-free-higher-row construction](CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md) builds child rows around a designed arc with the outsider quiet at its endpoint. Here a fixed observed W4 word has a different child arc ending with the observer active and two children quiet. The earlier [two-unrestricted-recipient theorem](../revisit/TWO_UNRESTRICTED_RECIPIENTS_UNIFORM_EQUILIBRIUM.md) requires a core owner willing to join each singleton of the free pair. No $A,D,B$ accepts both $C$ and another child in the native word. The [reciprocal compact-core surface](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md) would need a prescribed core row willing to join all singleton rivals, which none of these three does. The [all-hard W4 two-date family](../feedback/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS__BY_RECIPROCAL_INTERIOR.md) covers open examples at every hard W4 magnitude where every stationary profile fails. Here the designated three child rows vary in a neighborhood of one calibration; the observer recipient varies across every singleton chamber, and at the displayed center four proper stationary owners actually suffice and are necessary within stationary play.

## An unrestricted recipient at every hard positive inverse column

There is a direct companion to the [constructed arc returning to a quiet observer](CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md). Start at **any strict hard singleton matrix** and select any $o$ with $G^{-1}e_o>0$. There exists an open choice of the 33 higher receipts of the three children, also permitting small perturbations of their nine foreign singleton comparisons, for which the **whole fifteen-entry original row of $o$** is free. The children can independently choose arbitrary own levels while holding their centered data fixed. Every resulting game has an original uniform-equilibrium payoff. On the new positive-determinant branch the payoff is stationary.

Indeed $M=G_{-o,-o}$ has determinant $(G^{-1})_{oo}\det G>0$. The positive initial child tangent of the designed arc, normalized by unit observer odds slope, is $v=-M^{-1}G_{-o,o}$. The equations, the chosen root arc and the positive-sign and negative-sign endpoint collars in its construction depend only on the child data. The regular continuation and its open neighborhood can therefore be fixed before selecting the observer row. After replacing that row by any original values, either $\det G'\le0$ and the signed singleton theorem applies, or the new initial observer slope is $G'_{o,-o}v=\det G'/\det M>0$. At the child arc's nonblank endpoint the observer is quiet. If it prefers to wait it can remain there, and otherwise its comparison vanishes earlier while the three children mix. In both cases a rival persists under each deletion. Small changes of the nine child singleton entries simply use the nearby positive tangent and positive minor. This proves the stronger quantifier without any uniform lower bound on the new determinant. The particular child values furnished by that designed construction need not include the word 173626532 calibration above.

## Two specified unrestricted recipients from a positive lower bound on one clock

A shorter proof on the W4 calibration frees all fifteen raw receipts of **each of the two designated recipients $A,C$**. In addition, all eight raw receipts of $D$ at coalitions containing $B$ are arbitrary. These 38 raw entries are independent, and are chosen after a neighborhood of the other 22 raw entries. The two other own levels may also undergo arbitrary row translations with their centered receipts preserved. Ten joining signs stay fixed, seven in $B$ and three in $D$ at coalitions of $A,C$. Of the $2^{18}$ strict refinements, 23,864 lie outside the previous whole-word baseline, including 173626532. These are subfamilies in those words at fixed printed singleton data. The full arbitrary-row conclusion also allows their singleton matrices to change.

Here is a sufficient test on just the specified data of $B,D$, with no W-class assumption. Set $L_i=(1-H_i)Q_i-P_i$ in the physical hazard cube, where $H_i$ is the probability all rivals wait, $Q_i$ is the expected centered immediate Quit offer, and $P_i$ is the centered unconditional contribution from rival exits on the current date when $i$ waits. Thus $L_i$ has the **quit-minus-wait** sign. Suppose $d_B(A)<0,d_D(A)<0$. Suppose for some fixed $0<t<1$ that
$$
 L_B(q_A,q_D,t)<0\quad(0\le q_A,q_D\le1),\qquad
 L_D(q_A,0,t)<0\quad(0\le q_A\le1),
$$
where the displayed $0$ fixes $B$ quiet and $t$ fixes $C$. The first condition uses only $B$'s row; the second sees no $B$ in the outcomes for $D$. This proves UE for all the other assigned rewards as follows.

If either potential solo owner's singleton row has no weak blocker, the original full-normal-core theorem already gives a uniform equilibrium. Thus a lone $A$ or $C$ can always be assumed to have some distinct donor $j$ with $G_{ij}\le0$. The [signed finite solo completion](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#equilibrium-on-the-obstructed-rays-with-all-passive-receipts-fixed) uses a private uniform hostile-clock punishment and a final owner anchor. Equality $G_{ij}=0$ suffices since the excess on a possible simultaneous quit is bounded in expectation by a constant divided by the length of the punishment block. A sure solo owner uses the same punishment immediately after a refused blank. Its rival guards are $d_i(C)\le0$ at sure $C$, or the analogous guards at sure $A$. These completions use the fixed original singleton payoff vector of the solo owner and give finite absorption even against unrestricted replacements. [Full-normal-core exit and checked declarations](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)

If $d_C(A)<0$, take a proper solo $A$ at sufficiently large odds $w$. For each $i\in\{B,D,C\}$, $G_{iA}\ge w d_i(A)$ eventually, regardless of actual singleton signs. Now take $d_C(A)\ge0$. At $q_C=t$ the conditions above force $B,D$ to wait at every stationary child response. If $A$ weakly wants to wait against $C$ alone, solo $C$ at $t$ already satisfies all rival guards. This includes equality. Otherwise $A$ strictly wants to quit at this boundary and every child response is $A$ sure with the other two quiet. Here $C$'s gain from quitting equals $d_C(A)\ge0$.

Take Brouwer's fixed point for the continuous map with coordinates $q_i\mapsto\Pi_{I_i}(q_i+L_i(q))$, where $I_C=[t,1]$ and $I_A=I_D=I_B=[0,1]$. Every child condition is physical. If the fixed point has $q_C=t$, its projection requires $L_C\le0$; the preceding child response has $L_C=d_C(A)\ge0$, so both signs force equality and $C$ can truly mix. This also covers $d_C(A)=0$. At $t<q_C<1$ physical equality holds by the projection, and at $q_C=1$ the weak preference to quit is a true sure-owner guard. If at least one child is active, every deletion leaves a positive rival hazard, even at faces with sure owners. The exact stationary payoff against every behavioral replacement and its uniform finite-average conclusion follow by geometric survival. If no child is active, $C$ is the only owner. Its rivals' true guards hold and the signed solo completion applies, including $q_C=1$. No connected-component, isolated-root or degree assumption on the cube is required.

At the calibration take $t=7/57$, corresponding to odds $7/50$. The nine degree-$(2,2)$ Bernstein coefficients of $L_B(q_A,q_D,t)$ have maximum $-140/3249$. For the second row the physical field is
$$
 L_D(q_A,0,t)=(-1540+3530q_A-6550q_A^2)/3249,
 \qquad 3530^2<4\cdot1540\cdot6550 .
$$
Together with $d_D(A)=d_B(A)=-10$ these four strict tests are stable in the constrained data. The [exact checker](../experiments/FIN4_W4_FREE_OBSERVER_AT_THE_DOUBLE_SQUARE.py) rebuilds the true fields, performs the two polynomial tests and replays the 23,864 count. At the native full table $A$ strictly quits at the lower boundary with $L_A=3850/3249$, and $d_C(A)=100>0$. The previous exclusions rule out all sure and smaller stationary supports and every solo. Hence the clipped-cube proof gives a four-proper stationary root with $q_C>7/57$. Its $C$ hazard differs from the previously certified root near $0.001455$.

For these **specified** free players $A,C$, the earlier [two-unrestricted-recipient criterion](../revisit/TWO_UNRESTRICTED_RECIPIENTS_UNIFORM_EQUILIBRIUM.md) would need one of $B,D$ to weakly want to join every nonempty subset of $A,C$. Both strictly refuse $A$ alone. Thus that criterion in neither ordering of the two incumbent rows can supply this 38-entry free set. One may change all 38 entries at once, including the signs of every $A,C$ comparison and of every $D$ comparison on a rival coalition containing $B$. No assertion about the other assignments of free players is needed for this distinction.

## A four-owner stationary payoff outside the capped, negative-shell and sure-opening tests

Stay in the very same word and printed matrix. From the original benchmark change $d_2(3)$ from $-10$ to $-5$ and $d_3(012)$ from $-10^6$ to $-10^8$. Set $Z_0(13)=Z_1(03)=10000$ and move both associated participating receipts by the same amounts. All other higher passive prices remain zero, and the original own levels are one. At this table every sure opening, proper solo, stationary pair and stationary triple fails. A four-proper product gives an exact uniform payoff. The final section of the [same checker](../experiments/FIN4_W4_FREE_OBSERVER_AT_THE_DOUBLE_SQUARE.py) verifies all 65 sure cases in 335 nodes, the ten pair and triple faces in 1,560 nodes, the four solo intervals, and a four-proper root near the physical hazard vector
$$
   (1006359611610,721652024178,23157424158630,1441167588034)/10^{15}.
$$
The sure test permits arbitrary refusal continuations, and the near-blank bound at the unchanged hard matrix excludes shrinking stationary products of vanishing regret. The all-four physical root leaves rivals under each deletion.

No assignment of the four roles in the preceding capped test works, even if it chooses its lower clock after the table is given. For a proposed $a,b,d,c$ check $d_b(a),d_d(a)<0$. At observer odds $w>0$, quiet at the solo $c$ requires $-G_{ic}+w d_i(c)\le0$ for $i=b,d$. Set the other rivals to deterministic hazards on the cap slice. Quiet against a sure set $T$ requires $d_i(T)+w d_i(Tc)\le0$, using $T=a$ for both rows and $T=d,ad$ additionally for $b$. Only $(2,0,1,3),(2,1,0,3)$ survive these corner tests. In both, physical owner 0 must wait when only 2 and 3 are active. Fix the odds of 2 to $1/50$. Row 0's resulting wait polynomial in the odds of 3 has leading coefficient $-12597/125$ and discriminant $-4363/3125$. It strictly wants to quit throughout.

The [fixed-increment negative passive exterior](CODEX_ROOT__FIXED_INCREMENT_PASSIVE_PAIR_EXTERIORS_IN_ALL_SINGLETON_CLASSES.md) requires a negative controlled physical wait field somewhere on each nonnegative direction of a common small shell. On **every** shell of maximum hazard in $(0,1/2]$, take odds $(y,y,y/4,y)$, $0<y\le1$. All four fields are strictly positive. The singleton terms of the four odds fields divided by $y$ are $(3/2,3/4,1,3/4)$. In each of rows 0 and 1 the passive pair contributes $10000y^2$, whereas the subtracted product is at most $7\cdot700 y^2$, since the rival mass is at most $7y$ and the positive increments are at most 100 each. In row 2 the joining sum is $-115y+40y^2-10y^3<0$. In row 3 the rival mass and joining sum are respectively
$$
 S=(9/4)y+(3/2)y^2+y^3/4,\qquad J=(335/2)y+20y^2-25000000y^3.
$$
For $y\ge0.003$, $J\le0$ since $J/y$ is decreasing there. For $y\le0.003$, $S/y<2.255$. Up to $y=0.0018$ use $J/y\le167.56$; from $0.0018$ to $0.003$ use $J/y\le86.56$. In either interval $SJ/y<3/4$. This proves the shell obstruction on the actual fields for every choice of controlled rows.

All three exclusions (sure openings, capped test and negative small shell) persist if just $Z_0(13)$ and its matching participant increase further. Its associated sure-face increments and signed refusal floor stay fixed, the exposed row-0 cap comparison does not see 13, and its shell contribution increases. The exclusions of proper pairs and triples above are certified at the displayed table. On this last-price tail the previously established [positive exterior of the W4 negative inverse column](CODEX_ROOT__FIXED_INCREMENT_PASSIVE_PAIR_EXTERIORS_IN_ALL_SINGLETON_CLASSES.md#two-tails-on-the-same-one-dimensional-fiber) eventually gives a fully proper solution as well. The finite rational root here supplies a target directly at 10000 without assuming it exceeds that asymptotic threshold.

For comparison, lowering **all sixteen** higher passive prices to $-K$ with the increments fixed defeats the adaptive capped test on any strict residual word for large $K$, but the existing negative exterior covers that very direction in every strict hard singleton column. To see the first assertion, fix $q_a=q_d=1/2$. The physical quit field is $(1-H)\mathbb E[d_b]-H\mathbb E[Z_b]$, with the empty event contributing zero, $H=(1-t)/4$, and probability of at least two rivals at least $1/4$. Thus a feasible cap has $K(1-t)/16\le2M$, where $M$ bounds all fixed increments and singleton comparisons. Along a putative sequence of feasible placements choose one ordering on a subsequence. At $t\to1$ all four toggles $d_b(cT)$, $T\subseteq\{a,d\}$, and $d_d(c),d_d(ac)$ must be negative. With the required $d_b(a),d_d(a)<0$ this yields a singleton $c$ sink if $d_a(c)<0$, a pair $ac$ sink if $d_a(c),d_c(a)>0$, or a singleton $a$ sink otherwise. Residuality excludes all three. For the positive existence statement use the negative exterior's arbitrary simultaneous downward moves from fixed baselines in its unmarked controlled prices and its unrestricted outside rows. It has no moving cutoff on this common negative ray.
