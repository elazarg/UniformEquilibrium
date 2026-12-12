# The two-date boundary when both matched pairs have the same two observer levels

On the canonical W9 cube use the original directed caps, row scales and signed levels from the [bounded cube note](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md). In each matched group give one observer passive level L and the other H, independently assigning the labels, with −1≤L≤H≤2/3. Write c=1/3 and M=8/3.

For L≤−2/3 define
```
 a_L(b) = b [c/(1−b)+M(1−b)−1] / [1−(2+L)b+Mb(1−b)]
 h(a,b) = [a+b−a(c/(1−a)+M(1−a)(1−b))]/(ab)−2 .
 S(L) = max h(a_L(b),b) over 0<b≤3/4, a_L(b)≤b .
```
There is a proper nonblank two-date matched equilibrium exactly when L≤−2/3 and H≤S(L). When these inequalities hold a two-rate equilibrium works on every permitted higher completion, including saturated caps. Failure excludes every proper two-date matched calendar, allowing the two groups and all four rates to differ. At saturated crossed caps every sure opening of this prescribed alternating schedule also fails. Other schedules can remain feasible.

To prove necessity, every proper nonblank two-date equilibrium has four positive hazards, by the separate boundary classification. All rates are at most 3/4 since the passive loss at an opposite visit is at most one. At either visit the high observer owns the higher rate: its mate's contact uses a decreasing function of the mate rate and of its own passive reward. Let a and b be the maxima of the low and high rates over both groups, so 0<a≤b≤3/4. Write
```
 K(s,w,z;T)=w+z−(2+T)wz−s[c/(1−s)+M(1−w)(1−z)].
```
The contact producing b sees a passive level L. First truncate L from above at −1/2 if necessary. On the opposing rectangle with hazards at most b, this K is strictly increasing in each opposing argument: its smaller derivative bound is 1−(2+min(L,−1/2))b+Mb(1−b)>0 on [0,3/4], by concavity and the two endpoint values. Monotonicity in T gives K(b,a,b;min(L,−1/2))≥0. In particular K(b,b,b;min(L,−1/2))≥0. This implies
```
 min(L,−1/2) ≤ −2/3 − (3−2b)(2b−1)²/[3b(1−b)].
```
Thus L≤−2/3, the truncation was unnecessary and a≥a_L(b)≥a_{−1}(b)>0. In particular the feasible b's form a compact set away from zero and 3/4, containing b=1/2. The display is precisely the criterion a_L(b)≤b.

For the contact producing a, use t=min(0,H). On the opposing low/high rectangle [0,a]×[0,b] the derivatives of K(a,w,z;t) are at least 1−2b+M(1−b)a_{−1}(b)>0. Positivity on this interval is the cubic Bernstein check in the existing L=−1 proof. Hence K(a,a,b;t)≥0, or t≤h(a,b). For a≤b the derivative of h in a is strictly negative. Consequently t≤h(a_L(b),b)≤S(L)≤S(−1)<0, where the penultimate inequality uses a_L≥a_{−1} and inclusion of the feasible b domains. The final bound is the existing sharp one-low-observer cutoff. This proves necessity. [Boundary classification](CODEX_ROOT__COMPENSATED_MEANS_AND_TWO_SURVIVALS_ON_THE_MATCHED_CUBE.md) · [Cubic and derivative checks](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md#the-sharp-cutoff-when-each-group-has-a-high-observer)

For sufficiency take the connected component of feasible b containing a maximizer. At each endpoint a_L(b)=b and h(b,b)=L. The singleton component case gives only H=L. Otherwise continuity produces a b in this component with h(a_L(b),b)=H. Set a=a_L(b) and give the high observer of each group rate b and the low observer rate a. By construction K(b,a,b;L)=K(a,a,b;H)=0. These are all four scheduled contacts regardless of the labeling. The bound a≥a_{−1}(b)>b/2 from the earlier cutoff and b≤3/4 imply M(1−a)(1−b)a≥Ma/16>d(b−a), since M/16>d. Thus every quiet comparison holds on the original worst-case caps. At each fixed table geometric rival absorption persists under unilateral replacement, giving the original signed uniform target. L=−2/3 allows only b=a=1/2 and H=−2/3.

For arbitrary split pairs with different lows and highs the same necessity proof applies using L equal to the smaller low and H equal to the smaller high. In the symmetric two-level case above it is sharp. This is a strategy-class boundary inside the canonical cube. The earlier L=−1 formula and the independent two-survival test are recovered on their common domains.

## A uniform neighborhood of the entire bounded split line

There is an ε>0 such that there is an original uniform equilibrium payoff at every passive vector in the canonical cube within sup-norm distance ε of some (−1,−1,t,t), −1≤t≤2/3, with all other canonical conditions and all 24 free entries as above. The equilibrium period can vary and can exceed four. The full statement for split levels therefore covers every H in the cube for all L sufficiently close to −1, with four independent level perturbations as well.

For the lower end put t₀=−833/2500. In the L=−1 formula, taking b=5367/10000 gives a_{−1}(b)<b and h(a_{−1}(b),b)>t₀ by the rational calculation in the ordered-fold proof. Both inequalities persist at some L'>−1 and allow a fixed H'>t₀ below S(L'). By the four-coordinate lower-envelope theorem every vector whose two sorted pairs are dominated by (L',H') has a proper original payoff if its entries lie in the canonical cube. This covers a neighborhood relative to that cube of the whole segment −1≤t≤t₀. [Four independent rewards below the two-level envelope](CODEX_ROOT__COMPENSATED_MEANS_AND_TWO_SURVIVALS_ON_THE_MATCHED_CUBE.md#four-independent-rewards-below-the-two-level-envelope)

Over [t₀,−331/1000] the ordered-fold theorem explicitly gives a common positive tolerance for independent changes to the four passive rewards. From −331/1000 to −1/10 the finite sweep proves each root by a strict inward-box inequality and strictly positive idle guards over each accepted parameter interval. The same finite list of inequalities stays strict for small independent perturbations of all four passive coordinates, even for cells whose original transverse widths were zero. The fixed centers, inverse proposals and radii still verify a continuous self-map after increasing those widths sufficiently little. The two finite sweeps from −1/10 through 1/3 already include transverse intervals. For t>1/3 each pair has a high observer strictly above 1/3, which is relatively open throughout the cube. The high endpoint 2/3 uses exactly this relative high-observer test. The overlapping open neighborhoods therefore contain the compact split segment, giving a common positive ε. No numerical size is asserted for this combined tolerance. [Independent perturbations across the fold](CODEX_CLASS_ATTACK__ORDERED_RETURN_THROUGH_THE_MATCHED_FOLD.md#independent-perturbations) · [Finite proper sweeps](CODEX_CLASS_ATTACK__SPLIT_LINE_OUTSIDE_THE_FOLD_INTERVAL.md) · [High observers](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md#four-and-six-dates-with-independent-split-rewards)

## The quadratic fold and its three contracting directions at every low level

Throughout −1≤L≤−2/3 the profile function b↦h(a_L(b),b) has strictly negative second derivative on [1/3,11/16]. Its derivative is positive at the left endpoint and negative at the right. The endpoints of the admissible hazard domain are interior to this larger interval, by the benchmark cubic. If L<−2/3 then a_L(1/2)<1/2, giving h(a_L(1/2),1/2)>h(1/2,1/2)=−2/3>L. Both endpoints of the feasible component have high reward L. Thus the unique critical point on the large interval belongs to the feasible component, giving its unique maximum. At L=−2/3, direct differentiation at b=1/2 gives the same critical point and it is the entire feasible component. The optimizer b(L), a_L(b(L)) and S(L) are real analytic locally by the implicit function theorem, including one-sided continuation at both parameter endpoints.

The full-joint backward map at the split table interchanges the active groups. In coordinates (X_l,X_h,W_l,W_h) let p=W_l/(W_l−c) and q=W_h/(W_h−c), with C=(1−p)(1−q). Its output is
```
 (Mp,Mq, −1+C(1+X_l)+(1+L)pq, −1+C(1+X_h)+(1+H)pq).
```
At the boundary fixed point p=b, q=a_L(b) and H=S(L). Its four eigenvalues consist of a simple eigenvalue 1 and three eigenvalues strictly inside the circle of radius 9/10. In particular the loss of two-date equilibria is a nondegenerate fold all along the arc. To see the unit eigenvalue, differentiate the smooth fixed-point curve written in b at its critical H=b↦h(a_L(b),b). The derivative of its physical state is nonzero since X_l=Mb, whereas H'=0. Locally in the fixed-point equations the active X and W values are determined by p,q, the lower observer equation solves q=a_L(p) with strictly positive clearing denominator, and the remaining equation solves H=h(q,p) with coefficient pq>0. The nonzero second derivative therefore gives a quadratic tangency with a transverse high-reward parameter, also at L=−2/3 if the levels are continued as labeled physical rewards.

For the spectral check put p₁=b, p₂=a_L(b), T₁=L,T₂=H and m_i=(1−p_i)²/c. The linearized map has upper blocks zero and −M diag(m_i) and lower blocks C times identity and D, where
```
 D_ij=m_j[(1−p_{3−j})(1+M p_i)−(1+T_i)p_{3−j}].
```
Its characteristic polynomial equals det(λ²I−λD+diag(k_i)), k_i=MCm_i. Dividing by the established factor λ−1 leaves a cubic with coefficients 1, 1−tr D, D₁₁k₂+D₂₂k₁−k₁k₂, −k₁k₂. After replacing λ by (9/10)z and dividing by (9/10)³, denote its coefficients by 1,u,v,w. For real coefficients the Schur recursion reduces it to the quadratic with coefficients A=1−w², B=u−wv, D'=v−wu. The six strict inequalities 1±w>0, A±D'>0 and A±B+D'>0 place all roots in the open unit disk. This proves simplicity at unity as well.

An outward-rounded interval calculation covers the full L,b rectangle in 2,424 closed cells with at most 14 bisections. It evaluates h, its first derivative and its second derivative using the product and reciprocal rules, checking the curvature and the two endpoint derivative signs. Wherever the first derivative enclosure contains zero it checks all six strict Schur inequalities from the rational formulas above. The max-norm arithmetic uses scaled integers with exact floor and ceiling for each product and reciprocal. Run `python3 math/experiments/FIN4_W9_TWO_LEVEL_FOLD_SPECTRUM.py`. [Interval certificate](../experiments/FIN4_W9_TWO_LEVEL_FOLD_SPECTRUM.py)

For comparison the symmetric endpoint has unit block eigenvalues 1,1/2 and antisymmetric block eigenvalues ±i/√2. More generally every fold point has a neighborhood with a strictly invariant cone around the neutral eigenvector for the derivative of the backward map. Indeed split off its one-dimensional eigenspace and choose a norm on the complementary invariant subspace in which the derivative contracts strictly. Such a norm follows by weighting successive powers of its stable matrix with a geometric weight between 0.9 and one. In these coordinates an axial cone maps strictly inside itself at the fold and continues to do so locally. The fold rates have a uniformly positive properness and quiet-guard margin by compactness and the earlier a>b/2 bound. These facts alone give no global two-solo reset. The existing ordered-return proof at L=−1 additionally needs a specific entrance after 26 proper dates, delayed ordering between distinct reset endpoints, and a 20-date exit with the correct three terminal equations and six solo inequalities. Transporting these global sections to other L requires separate estimates.

The dependence of the global cone on L is visible at the symmetric endpoint. Use the two-solo reset from the ordered-return proof with r=677/500, s=0. Take the difference between the 28-date backward image at y=29/50 and the 26-date image at y=4/5. At L=H=−2/3 all 54 prefix comparisons use proper hazards and strictly guarded idle choices. In the earlier proof's fixed chart the difference d has positive axial coordinate but satisfies d₄+(3/10)d₁<−19/100000 (indices here start at one). The earlier cone instead requires |d₄|<(3/10)d₁. The endpoint part of the spectrum checker verifies this by 224-bit outward dyadic iteration of the actual backward recursion and rational inversion of the printed chart. This tests the named moving-center reset and the specific fixed cone; it places no restriction on alternative cones or reset endpoints.

## A long backward passage already suffices without a periodic limit

This observation applies to every canonical matched cube table, even with four different observer levels. Consider a backward sequence consisting entirely of full proper joint dates, alternating the two matched groups. Each date satisfies its two active contacts; require its other two players' quiet inequalities as well. Let S_n be the sum of the two hazards at the nth backward date, C_n its survival and D_n its joint product. Write the two hazards as p_(n,i), where the indexing matches contacts across consecutive backward states. The recurrence in the respective two rows has the form

    c p_(n+1,i)/(1−p_(n+1,i)) + M C_n p_(n−1,i) = S_n−(2+T_i)D_n .

Only the pair of labels associated with i changes on successive dates. Summing gives M C_n S_(n−1) ≤ 2 S_n since both left summands are nonnegative and every T_i≥−1. Whenever S_n<1−2/M=1/4, we have C_n≥1−S_n>2/M, so S_n>S_(n−1). Hence the hazard sums throughout any such passage are bounded below by the minimum of 1/4 and the initial positive hazard sums, starting after the two seed dates where needed.

Consequently arbitrarily long guarded passages from uniformly positive starting sums produce an original equilibrium, whether or not individual backward states converge or are ordered. Reverse the finite blocks to obtain forward prefixes and extract a subsequence converging at every fixed date, choosing a common initial group parity. The assigned continuation values stay bounded since full-date active values belong to [0,M] and an intervening passive head plus survival times such a value is bounded by the finite table. The one-step equalities and inequalities persist by continuity. Every unilateral replacement still faces the whole other matched pair on every second date, at least one of its hazards being at least half the common sum floor. This gives uniform geometric survival and identifies the bounded assigned values with actual terminal expectations by iteration. It also gives the fixed signed original uniform payoff under every full replacement. Thus when using the fold construction one may assume that every compact, uniformly positive reset family has a finite bound on lengths of genuine guarded full-joint passages, or the table is already solved.

There is a further explicit exit check on the symmetric plane at L=H=−2/3. For equal hazards in each pair let s_n be the survival of either individual at a full date. The exact backward contact gives

    1/s_(n+1) = 3+2s_n−(12−8s_(n−1))s_n² .

If 1/2<s_(n−1)≤s_n<1, then either the next continuation is already at or past W=0 (the displayed denominator on the right is at most one), or s_(n+1)>s_n. Indeed s[3+2s−(12−8s)s²]−1=(2s−1)²(2s+1)(s−1)<0. An increasing infinite subunit trajectory would have limiting survival 1 by the same identity, whereas 3+2s−(12−8s)s²<1 throughout an interval immediately below 1. Thus the outgoing symmetric trajectory reaches or passes its physical boundary in a finite number of steps. The shooting problem requires an actual equality at a selected date and a continuation back to its reset box.

## Arbitrary hard W9 magnitudes and the long-passage criterion

Use any strict hard W9 singleton matrix G, denote the mate of label j by m(j) and write J_ij for i's centered payoff when i and j both quit. Fix its four centered matched-participation receipts with 0<J_ij≤G_ij when j=m(i). Suppose there are positive real weights w_i such that for each column j

    A_j = w_m(j) J_m(j),j > B_j = sum over i crossed from j of w_i (−G_ij).

Every other higher receipt is arbitrary and finite. In particular the 40 remaining raw higher entries can be fixed independently, including every cross-participation, passive pair, triple and grand receipt. The four original own singleton levels have arbitrary signs. For every hard W9 matrix this marked-receipt condition has a nonempty open range: take the positive row vector w=1ᵀG⁻¹, giving strict column inequalities with margin one at J_ij=G_ij, then lower all four J_ij a sufficiently small amount.

Consider, at one such fixed table, fully guarded consecutive **backward** dates alternating between the two positive matched pairs, with both members of the scheduled pair proper at every date. An arbitrarily long sequence of such passages suffices for an original uniform payoff if their initial two scheduled sums of hazards are bounded below by one common positive number, independent of their lengths. Each passage may have different terminal or reset data. The contacts and quiet inequalities must hold for the physical continuation values along the passage. There is no assertion that such guarded words exist from the reward bounds alone.

Indeed, at date n with scheduled pair j,k write S for their hazards' sum, C for their joint survival, and U_n=A_j q_j+A_k q_k. In the row of opposing owner i let c_i=G_i,m(i)−J_i,m(i)≥0 and let T_i be its native passive reward at jk. Its next backward scheduled contact requires its value after the current date to be −c_i q_(n+1,m(i))/(1−q_(n+1,m(i))). Its own preceding backward active value is J_i,m(i) q_(n−1,m(i)). Dynamic consistency gives

    c_i q_(n+1,m(i))/(1−q_(n+1,m(i))) + J_i,m(i) C q_(n−1,m(i))
      = (−G_ij)q_j+(−G_ik)q_k−(T_i−G_ij−G_ik)q_jq_k .

Summing the two rows with weights w_i and discarding the nonnegative first terms yields C U_(n−1) ≤ (1−η)U_n + K U_n², where η=min_j(1−B_j/A_j)>0 and K is finite for the fixed table. Also C≥1−S≥1−U_n/min_j A_j. For every sufficiently small positive U_n these two bounds give U_(n−1)<U_n. The smallness threshold may depend on the actual passive rewards, but it is independent of passage length. Consequently U_n stays bounded below by the smaller of that threshold and the common lower bound on its initial two values. This implies the corresponding sum floor at physical dates.

At least once in each two-date block every deviator faces a whole opposing pair with that floor. The reverse-prefix compactness argument above therefore gives the same original uniform payoff conclusion. All assigned values in the compactness argument remain bounded by a constant of the fixed table: after a full date the two active values are their finite matched-participation offers, and an intervening passive contact uses a finite passive head and one such bounded continuation. The compactness and absorption bounds are claimed separately at each fixed game; no uniform tail rate over unbounded transverse receipts is needed.

### An alternative half-price condition

The same long-passage conclusion holds throughout a second explicit region at every hard W9 matrix. Keep 0<J_m(j),j≤G_m(j),j and define κ_g as the maximum of (G_m(j),j−J_m(j),j)/J_m(j),j over j in matched group g. Assume κ_A κ_B≤1. In particular the entire closed half-to-full range G_m(j),j/2≤J_m(j),j≤G_m(j),j is covered. The other 40 higher entries are still arbitrary finite values and the hypothesis still requires uniform positive starting hazard sums on arbitrarily long physically guarded full-joint words. This alternative does not require the preceding weighted inequalities on J.

Use the positive row vector w=1ᵀG⁻¹. Write a_j=w_m(j)J_m(j),j, c_j=w_m(j)(G_m(j),j−J_m(j),j) and b_j for the sum of w_i(−G_ij) over the crossed recipients. Then a+c−b is the all-ones vector. Extend q_n by zero off its currently scheduled matched group. On interior dates n=2,…,N−1 of a genuine N-date backward passage the preceding weighted contacts give

    c·q_(n+1) + C_n a·q_(n−1) ≤ b·q_n + K S_n²,

with K finite for the fixed table, since replacing q/(1−q) by q decreases the left side. At small S_n we have C_n≥1−S_n, so a·q_(n−1)≤K' S_n. Replacing C_n by one therefore incurs only another bounded multiple of S_n². With D_n=a·q_n−c·q_(n+1) we obtain

    D_n−D_(n−1) ≥ S_n−K'' S_n² ≥ S_n/2

whenever S_n is sufficiently small.

Choose positive scales t_A,t_B with κ_g t_other≤t_g for each group g. Such scales exist when the product is at most one, including either zero coefficient. Set U_n=t_g a·q_n. Select a fixed δ>0 below the common initial U₁,U₂ floors, so small that U_n<δ implies the two small-S_n estimates. Consider any interval of consecutive dates with U_n<δ, stopping at N−1. At its first index j its predecessor has U_(j−1)≥δ. Hence a·q_(j−1)≥δ/t_other and c·q_j≤κ_g a·q_j≤κ_g δ/t_g≤δ/t_other. This proves D_(j−1)≥0. Moreover the small-hazard estimate a·q_(j−1)≤K' S_j forces S_j≥δ/(K' max t_g). Thus D_j≥S_j/2 has a common positive floor, and D increases throughout the rest of the interval. Since a·q_n≥D_n, each such date has a common positive hazard sum. Off those intervals U_n≥δ supplies the same conclusion after reducing the constant. Discard the last backward date N, whose next contact is unavailable. The remaining forward prefixes still have unbounded lengths, all retained continuation tests, and the uniform two-date deletion floor needed by the preceding compactness proof.

The long-word premise can fail inside the half-price region already at two consecutive dates. Choose each matched receipt strictly between half and all of its positive mate-singleton comparison, and in each row make both crossed-pair participating rewards and the participating triple at the opposite matched pair strictly positive in native units. Suppose a date schedules a full proper matched pair. For either active i its contact requires the following continuation to equal −(G_im−J_im)q_m/(1−q_m)<0. If the next date schedules only the other matched pair, i can quit then with nonnegative native payoff in every outcome, since the empty rival outcome pays its own singleton and all three nonempty forced exits pay positively. The required quiet guard therefore fails. Applying this in all four rows rules out both orderings of two consecutive full matched visits on this strict open region. This argument excludes the proposed calendars only; many completions can admit other original equilibria.

## Exit transversality and the angular recurrence

For matched groups with identical sorted levels (L,H), let p_n,q_n be the hazards at the two-labeled full backward visit, so X_l=Mp_n and X_h=Mq_n. Write C_n=(1−p_n)(1−q_n), D_n=p_nq_n and Δ_n=p_n−q_n. Subtracting the two passive backward values gives M C_n Δ_(n−1)+(L−H)D_n. The difference of the next contact hazards W/(W−c) equals this quantity times −C_(n+1)/c. Thus

    c Δ_(n+1) = −C_(n+1)[M C_n Δ_(n−1)+(L−H)D_n].

This identity holds through every full proper segment, without assuming a fixed or periodic state. At equal levels it gives a strict two-step contraction whenever C_(n+1) C_n<c/M; the multiplier at the symmetric parabolic point equals 1/2.

On the outgoing symmetric plane at L=H=−2/3, write F(x,y)=1/[3+2x−(12−8y)x²], with x the current survival and y the previous survival. While 1/2≤y≤x and the next survival is still at most one, the denominator is ≥1 and x≤(1+√5)/4<81/100, except for the blank endpoint. This upper estimate follows from 3+2x−(12−8x)x²≥1. On this range F_y<0 and F_x+F_y>1 when x>1/2. For the latter estimate it suffices to check

    24x−24x²−2−[3+2x−12x²+8x³]²>0 .

After division by z=x−1/2, the polynomial is 16−40z−32z²+64z³−64z⁵. All six degree-five Bernstein coefficients on 0≤z≤31/100 are positive (the smallest exceeds two). Hence the derivative of (y,x)↦(x,F(x,y)) sends directions 0≤dy≤dx, dx>0 to 0<dx<dF. Along monotonically increasing symmetric histories this gives a transverse crossing of W=0 as the initial survival data vary in that cone.

If the outgoing symmetric history has at least eight preceding proper full dates with individual survivals in [1/2,1), nondecreasing, its exact crossing at W=0 returns a reset value strictly between 1.353 and 1.354, with second reset coordinate zero. Indeed the next survival at the crossing equals one. If x is the current survival, the reset formula gives r=3M(1−x)/(1+M(1−x)). The previous survival at any consecutive states (x,y_next) is exactly

    3/2−1/(4x)−(3−1/y_next)/(8x²).

Starting from the complement of the proposed open r interval in 1/2≤x≤81/100, evaluate eight such inverse steps. Intersect each enclosure with [1/2,x] and discard it if empty. Exact dyadic subdivision exhausts the forbidden initial x in 85 closed cells, as verified by the endpoint part of the spectrum script. This proves the returned reset location for the specified symmetric increasing histories. It supplies neither a passage from every two-solo reset nor an exit section in all nonsymmetric directions at other L.

At the same symmetric endpoint a whole incoming set need not have equal individual hazards. Write x,y for the current and previous mean individual survivals and z,v for their signed half-differences, using consistent low/high labels. Set e=1/2−x. The region

    0<e≤3/250,   2e²≤x−y≤7e²,   |z|≤3e²/4,   |v|≤e²

is forward invariant for backward full visits and every such orbit converges on the incoming side of the fold. All hazards remain proper. At these small deviations from one half the quiet guards are strict, since the survival times the previous active value dominates d times the hazard difference uniformly.

Indeed C=x²−z² and the next individual reciprocal survivals are D±8vC, where D=3+2x−(12−8y)x²+(12−8y)z². Thus x'=1/[D−64v²C²/D] and |z'|=8CC'|v|, where C'≤(x')². Write x−y=t e², z=u e², v=w e². Put

    Q=−8e−8t x²+(12−8y)u²e²,    D=2+4e+e²Q,
    A=Q−64e²w²C²/D,    R=2+4e+e²A,
    j=(4−xA)/R,    f=1−ej.

Then x'−x=je² and e'=ef. A single interval evaluation with 0≤e≤3/250, 2≤t≤7, u²≤9/16 and w²≤1, checking all rational operations outward, proves j>0, f>0, f²≥3/4 and 2≤j/f²≤7. The entire interval calculation is included in the spectrum script. Thus e decreases and the mean increment stays in its required normalized interval. Since x,x'≤1/2 we have 8CC'≤1/2; the two skew bounds propagate using f²≥3/4. Any positive limit of e contradicts x'−x≥2(e')². This verifies the incoming side for initial states already in this explicit region.

## Most of the sorted two-level parameter triangle

Every table in this canonical two-level family with −1≤L≤−5/8, L≤H≤2/3 and L+H≥−6/5 gives an original uniform equilibrium payoff. Both groups have the same sorted levels, with arbitrary within-group assignment; the four possible labelings are cyclic rotations of (L,L,H,H). The signed original own rewards and positive native row scales are unrestricted, as are the 24 unpriced higher entries under the canonical inequalities.

For H≥1/3 use the existing high-observer result. On the remaining domain the exact replay tests the closed parameter cells against the split-observer slabs and the four-date appropriate physical comparisons first, then against bounded proper runs of alternating full matched visits followed by two solos. The original two-reset equations and all idle, positivity and coin-survival inequalities are checked by inward rational polynomial enclosures. The numerical stage proposes only the hazards, preconditioners and radii. Each accepted rectangle covers its whole indicated intersection with the sorted parameter domain. Exclusion of cells strictly outside the half-plane or triangle discards no boundary points. Parameter subdivisions start on the proved slab endpoints. A failed finite cover raises an error.

The finite cover has 6,498 accepted closed cells. The number of full joint visits before the two solos is 4 on 380 cells, 6 on 1,355 cells, 8 on 2,299 cells, 10 on 2,340 cells and 12 on 25 cells. Another 84 cells use four-date interval certificates and 15 invoke the previously verified slabs. Run `OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_MEAN_BAND.py`. [Mean-band checker](../experiments/FIN4_W9_TWO_LEVEL_MEAN_BAND.py) · [Four-date guards and signed payoff](GLOBAL_FIN4_ATTACK__FOUR_DATES_FOR_SPLIT_MATCHED_OBSERVERS.md)

In the complete sorted canonical triangle −1≤L≤H≤2/3, any remaining failure must have L<−5/8 and −4/3<L+H<−6/5. The lower sum bound comes from the earlier both-pair-means theorem, and the complementary strip L≥−5/8 has its own finite cover. For −1≤L≤−2/3 the indicated vertical width is 2/15 over length 1/3. For −2/3≤L≤−5/8 the lower boundary is H=L, so the width decreases linearly from 2/15 to 1/20 over length 1/24. The residual area is therefore at most 139/2880 out of 25/18, or 139/4000 = 3.475%. At least 96.525% of this specific two-dimensional uniform-area parameter chart is certified, before subtracting the open collar or the sharper fold curve. This is a bound on a single calibrated W9 slice and leaves the bounded four-dimensional cube and the full W9 singleton class open. [Complementary near-diagonal strip](CODEX_ROOT__COMPENSATED_MEANS_AND_TWO_SURVIVALS_ON_THE_MATCHED_CUBE.md) · [Both-low-means theorem](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md#two-independent-pair-means)

A second open collar applies at the symmetric endpoint of the fold. The four independent prices may vary in a neighborhood of (−2/3,−2/3,−2/3,−2/3), with the same 24 free entries. An ordered return between two solo dates supplies a periodic equilibrium whenever the alternating full visits fail to converge to a guarded two-date cycle. [Symmetric-fold proof and entrance checker](GLOBAL_FIN4_ATTACK__AN_ORDERED_RETURN_NEAR_THE_SYMMETRIC_MATCHED_FOLD.md)

An explicit interior rectangle also crosses the fold at every |L+5/6|≤.00001 and −.500015≤H≤−.499950. The same 24 unconstrained entries are allowed. [Interior fold proof and replay](GLOBAL_FIN4_ATTACK__AN_ORDERED_RETURN_THROUGH_AN_INTERIOR_W9_FOLD.md)

The complete interval −1≤L≤−2/3 now has a common positive collar in the two-level chart. Every H≤S(L)+.000006 in the sorted cube is covered, with a common neighborhood of the entire fold band under independent perturbations of the four prices. [Complete W9 fold-arc proof and 200-tile replay](GLOBAL_FIN4_ATTACK__A_UNIFORM_RETURN_THROUGH_THE_ENTIRE_W9_TWO_LEVEL_FOLD.md)
