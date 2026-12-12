# A compensated pair-mean region and two survival variables on the bounded matched cube

Use the canonical data and cyclic player labels in [the matched cube](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md). In particular the two matched groups are A={0,2}, B={1,3}, the mate pays 3, crossed singletons pay −1, own-pair participation pays M=8/3 and c=3−M=1/3. The four passive rewards T are in [−1,2/3]. The two directed crossed caps have d=1/10 and each opposite joining triple is capped by the corresponding T. All 24 unrestricted higher receipts, positive row scales and original signed own levels are allowed. This note uses the existing two-date original-game consumer. The new inputs are an explicit compensated region and an exact decision test for the proper two-date calendar. The derivations are ordinary mathematics.

## One group can exceed the former mean bound

Let μ_g and Δ_g be the mean and absolute difference of the two T values in group g. Assume all T≤−1/3 and both spreads Δ_g≤2/3. Interchanging the group names is allowed. The two-date matched schedule has an exact original uniform equilibrium whenever
$$
 \mu_A=-2/3+e,\qquad 0\le e\le 1/10,\qquad \mu_B\le-2/3-(8/5)e.
$$

Use the product equations (2) in the [independent pair mean proof](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md#two-independent-pair-means). On its same survival curve C_A C_B=1/16, with C_B between 9/40 and 5/18, they give continuous products D_g and true hazards between 19/48 and 3/4 realizing both required reward gaps. These equations depend on the two spreads and survivals only. Sharpen their product bounds to
$$
 1/5 < D_g < 5/18 .
$$
Indeed the gap δ_g between the actual two hazards is at most 1/8, and D_g=1+C_g−√(4C_g+δ_g²). For the lower bound use (4/5+C_g)²−4C_g>1/64 on this interval, checked at its right endpoint where this expression is smallest. For the upper bound use √(9/40)>9/19 and (10/19)²<5/18.

For η_g=μ_g+2/3 the scaled residual of its mean contact is
$$
 E'_g=15/4-15C_h+4C_hD_g-D_h-3\eta_g D_h,\qquad h\ne g.
$$
The lower contact inequality is E'_g≥0. The two members have equal residuals because their prescribed gaps already solve the difference condition. At C_B=9/40 one has E'_A>3/8−(1+3/10)5/18>0, whereas at C_B=5/18 even the value at e=0 is strictly negative by the earlier endpoint bound. Choose a zero of E'_A. The same exact dependence on C_A C_B gives
$$
 E'_B+4C_A E'_A=-3(\eta_B D_A+4C_A eD_B).
$$
Since 4C_A D_B/D_A<125/81<8/5, E'_B≥0. These hazards are a lower corner of the four-dimensional response box. The monotonicity of K in the opposing hazards for s≥19/48, w,z≤3/4 and T≤−1/3 and its upper-sign bound at 3/4 are precisely those of the earlier pair-means proof. Brouwer gives four proper contacts. The original quiet guards hold strictly by the same bounds M(1/4)²(19/48)>d(3/4−19/48), and geometric survival after deleting each clock gives the fixed signed uniform target.

For example take T in player order (−11/20,−4/5,−13/20,−9/10). The means are −3/5 and −17/20 and e=1/15. Both groups split; the A mean exceeds −2/3; every entry is strictly below −1/2; no group has an entry at least 1/3. This misses the named tied-pair, two-observer slab, both-low-means, middle cube, adjacent-low/high, two-high-observer and benchmark-line regions. Neither any single entry above 2/3 nor all four entries at most −1 occur. The more general preexisting response-box theorem consumes the lower hazards produced here, so the novelty is the directly evaluable raw region relative to these named cube regions.

## Exact decision for arbitrary cube rewards on the proper two-date calendar

Take both group survivals C_g in (0,1). Write D_g for their two-hazard products, restricted by 0<D_g≤(1−√C_g)². These bounds permit positive hazards strictly below one. Let a_g=c/C_g+MC_h>0 and b_g=c/C_g−MC_h. The two mean equations are linear in D_A,D_B:
$$
 (1+\mu_g)D_h-\tfrac12 b_gD_g=1-C_h-\tfrac12 a_g(1-C_g).
$$
The two differences are equivalent to
$$
 (1+C_g-D_g)^2-4C_g=(\Delta_g D_h/a_g)^2 .
$$
Indeed the sum of group g's hazards is 1−C_g+D_g and their absolute difference is the square root of the left side. The difference of the two active costs is that hazard difference times a_g, exactly as follows by subtracting c s/(1−s)+MC_h s at the two mate hazards. Assign the higher hazard to the owner with the higher T, so its mate, whose contact uses that higher hazard, has the lower passive receipt. With equal T the two hazards coincide. These equations therefore reproduce both original contacts in each group.

For each candidate check the four quiet inequalities at the recovered hazards. Against opposing hazards w,z (successor, predecessor) and with mate hazard s, the worst-case cap test is C_h M s≥d(w−z). For a specified physical completion replace d(w−z) by its actual forced-Quit head minus its passive head. The saturated-cap case attains the displayed upper bound and is itself an allowed completion, hence these worst-case tests characterize the existence of this calendar uniformly over completions at fixed T.

Only the two survivals require continuous search. If the mean matrix is invertible, substitute its unique rational solution into the two difference equations and check the bounds and guards. For rank one, first check consistency. If a spread is zero its difference equation fixes the corresponding D_g=(1−√C_g)², and the opposite difference equation then fixes the remaining product by its physical square-root branch. If both spreads are positive, either difference equation is a nondegenerate hyperbola in (D_g,D_h) and has at most two intersections with the affine solution line; check each candidate. Rank zero requires both coefficients 1+μ_g=0, hence all four T=−1 in the cube; both differences then fix the products directly, after checking the two constant mean equations. Clearing positive denominators and expressing each positive square root by its defining inequality gives a finite real-algebraic decision procedure, including all singular parameter loci.

There is also a continuous formula avoiding all mean-matrix singularities. For given survivals use the clipped functions
$$
 f_g(t)=\max\{0,1+C_g-\sqrt{4C_g+(\Delta_g t/a_g)^2}\}.
$$
They map [0,1] into itself and are Lipschitz with constants Δ_g/a_g. The product of these constants is at most 25/32 throughout the cube because each spread is at most 5/3 and
$$
 a_Aa_B=(c/\sqrt{C_AC_B}+M\sqrt{C_AC_B})^2\ge 4cM=32/9.
$$
Thus iterating the composite from any starting value gives the unique pair of clipped products. The contraction estimate bounds its geometric error uniformly. The products are continuous in the survivals by uniform convergence of the iterates. Discard zero products and check the two scalar mean equations and quiet inequalities at the unique remaining candidate. The affine and quadratic test above gives an exact algebraic alternative for replay.

Within this cube a proper nonzero two-date equilibrium must have all four hazards positive. With only one positive clock in total an opposite player prefers leaving, and two mates alone cannot both mix since waiting against the mate pays 3. With one positive clock per group the active owner faces an opposite adverse singleton without a mate. For three positive clocks the equation for each of the two opposing mates gives the same rate v with v[c/(1−v)+M(1−p)]=p, where 0<p<1 is the sole clock in the other group. Hence v<3/4; that sole clock would require T_i=2(1/v−1)>2/3. This excludes all proper boundary cases. With the crossed caps saturated, any sure clock forces its mate to wait (waiting yields 3 and acting yields 8/3), and an off-group player gains d at the corresponding date, excluding sure-clock robust certificates. The exact decision concerns this prescribed calendar; longer or nonperiodic profiles can still give the original equilibrium.

## Four independent rewards below the two-level envelope

Write the two actual sorted levels in group $g$ as $(L_g,H_g)$ and set $L=\max_g L_g$, $H=\max_g H_g$. If $L\le-2/3$ and $H\le S(L)$ for the [sharp two-level boundary](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md), the full original two-date equilibrium exists. The complementary necessity in the cited proof uses the *minima* over the two lows and highs. Thus the two envelope tests are sharp when the groups have identical sorted levels. The survival test above handles independent groups between them.

Use the genuine two-level template at $(L,H)$, assigning the smaller hazard $a$ to each group's lower observer, and $b$ to its higher observer. We give the interval estimates because monotonicity of a scheduled contact over the entire unit cube would be false. Put $U=11/16$. The benchmark cubic in the earlier derivation puts all feasible $b$ in $(1/3,U)$. From the formula in the two-level proof,
$$
 \frac{a}{b}\ \ge\ \frac{a_{-1}(b)}b
 =\frac{c/(1-b)+M(1-b)-1}{(1-b)(1+Mb)}
 \ \ge\ \frac{2\sqrt{cM}-1}{1+(M-1)^2/(4M)}>\frac23 .
$$
In particular all four lower hazards exceed $2/9$. Since every actual reward is at most $S(-1)<-3/10$, on the box from the template to upper hazard $U$ the partial derivative of $K(s,w,z;T)$ in either opposing hazard is at least
$$
 1-\frac{17}{10}U + M\frac29(1-U)>0.
$$
Each original lower contact holds because the corresponding actual $T_i$ is at most its template value and $K$ decreases in $T_i$. The upper contact is bounded by $K(U,U,U;-1)<0$, using the same monotonicity and checking the rational value at $U$. Thus the four responses have a Brouwer fixed point in this box. All idle comparisons are strict since $M(1-U)^2(2/9)>d(U-2/9)$. The same original-game consumer applies.

An explicit four-dimensional box permits each group's low to vary anywhere in $[-1,-1+1/100000]$ and its high anywhere in $[-1/3+1/100000,-1/3+1/20000]$, independently with either assignment of labels. Indeed at $L=-1+1/100000$, $b=7/13$ yields $a_L(b)=78050000/170999181$ and
$$
 h(a_L(b),b)+1/3=
 6566310421248442057/95426534622284645850000>1/20000 .
$$
Use the template for the two common upper endpoints and decrease each coordinate individually. Every point has both its pair means above $-2/3$ and both high coordinates above $-1/3$. The entire box is outside the preceding compensated-mean region, both-low-means region, tied-pair region, two-observer slab, middle cube, adjacent low/high six-date boxes and high-observer region. Its interior contains an open set with both pairs' sorted levels different, outside the common-level surface. No claim of exclusion from general existential response-box consumers is needed.

## All high levels when the common low is at least −5/8

Suppose both matched groups have sorted observer rewards $(L,H)$ in the canonical bounded cube, with independently chosen low owners and
$$
              -5/8\le L\le H\le 2/3.
$$
Every such game has a proper periodic original uniform equilibrium on the same 24-free-coordinate domain. The [two-level necessity](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md) excludes every nonblank proper two-date matched profile throughout this strip. For example the prior named cube regions and the four-date split-observer slabs leave the point $L=-3/5,H=-11/20$, now in the covered strip.

Here is the parameter cover. The earlier middle cube gives the result whenever $L\ge-1/2$, and the high-observer region whenever $H\ge1/3$. For $L\in[-5/8,-3/5]$ the [four-date observer slabs](GLOBAL_FIN4_ATTACK__FOUR_DATES_FOR_SPLIT_MATCHED_OBSERVERS.md) already cover $H\in[-1/10,1/3]$. For $L\in[-3/5,-573/1000]$ they cover $H\in[-8/25,1/3]$, and for $L\in[-573/1000,-1/2]$ they cover every $H\in[L,1/3]$. The remaining closed domains are included in the following three sets.

* The triangle $-5/8\le L\le H\le-1/2$.
* The rectangle $-5/8\le L\le-3/5$, $-1/2\le H\le-1/10$.
* The rectangle $-3/5\le L\le-573/1000$, $-1/2\le H\le-8/25$.

On each of these sets a rational parameter cover gives an even number of alternating full matched-pair visits followed by two solo visits. The [physical reset equations](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md) and [exact certificate](../experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py) are unchanged. The new [two-level replay](../experiments/FIN4_W9_NEAR_DIAGONAL_SPLIT_LEVELS.py) supplies the full parameter domains, the period choices and the finite coverage check. Run it once with argument **triangle** and once with **upper**, using Python 3 and NumPy. The triangle accepted 52, 333, 392 and 168 closed boxes using respectively 6, 8, 10 and 12 joint dates, at a maximum 14 bisections. For the union of the two rectangles the counts were 2, 427 and 117 with 4, 6 and 8 joint dates, at a maximum 10 bisections. Thus 1,491 boxes certify the three domains, with overlap with older regions. Candidate floating roots and raw margins only select possible profiles. The accepted box contains an exact root by the prior rational Brouwer inequalities and has all required strict hazard and quiet-obedience margins. The pairs of low owners form the four cyclic rotations of one adjacent pair, so both label assignments in either group are included.

The 1,491 certificates price all four passive entries independently in their leaf intervals. Their strict rational margins also give an open four-price neighborhood of the entire certified triangle and rectangles by finite covering and continuity. Across the rest of the strip, $H>1/3$ or $L>-1/2$ lies in the relative interior of an earlier cube region. At the seams $H=1/3$ or $L=-1/2$, the four-date slab certificates have strict cell inequalities and extend locally; when both entries exceed $-1/2$ the earlier middle cube suffices directly. At $L=-1/2$ and $H\in[-1/2,1/3]$ one can also use the split-observer slab with first interval $[-573/1000,-1/2]$. Compactness therefore yields one positive, unspecified tolerance on the sorted two-level strip within the bounded cube. The result does not classify all lower levels: the previously solved line $L=-1$, its neighborhoods and other earlier regions require separate arguments.
