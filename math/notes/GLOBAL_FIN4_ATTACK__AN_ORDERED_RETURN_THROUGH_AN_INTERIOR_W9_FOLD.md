# An ordered return through an interior W9 fold

In the canonical W9 two-level family every game with
$$
 |L+5/6| ≤ 10^{-5}, \qquad -.500015 ≤ H ≤ -.499950
$$
has an original uniform-equilibrium payoff. The two matched pairs both have sorted observer levels (L,H), with either within-pair assignment. The canonical native mate receipt is 3, the crossed singleton receipts are −1 and each matched participation pays 8/3. Crossed participation is bounded by the corresponding directed −1±1/10 cap and joining the whole other matched pair pays at most its passive receipt. The other 24 higher receipts are arbitrary finite real numbers, as are the signed original own singleton levels. Positive native row rescalings are allowed.

On this closed L interval the two-date fold height satisfies −.500002<S(L)<−.499981. Thus each vertical fiber of the certified rectangle crosses the actual two-date boundary in both directions. There is also an open neighborhood of the *whole rectangle* in the four independent passive prices, with the same 24 arbitrary entries and the corresponding prescribed joining caps. The explicit L width above is .00002. The independent four-dimensional tolerance is existential.

## Physical returns on the rectangle

Use the two solos and alternating full visits from the [ordered-return proof](CODEX_CLASS_ATTACK__ORDERED_RETURN_THROUGH_THE_MATCHED_FOLD.md). Put c=1/3, M=8/3. In group order the state is V=(X_l,X_h,W_l,W_h). The proper rates are p=W_l/(W_l−c), q=W_h/(W_h−c), with C=(1−p)(1−q). Prepending one visit maps V to
$$
 (Mp,Mq,-1+C(1+X_l)+(1+L)pq,-1+C(1+X_h)+(1+H)pq).
$$
It suffices to check the two idle inequalities at their worst canonical caps, giving CX_l and CX_h against the two opposite signed quantities ±(p−q)/10 in the proper phase. A reset (r,s) in [1.324,1.327]×[.032,.034] and a solo-3 hazard t in [.58,.80] give the initial state (3t+(1−t)s,0,−t,(1−t)r−t). The final solo 0 requires W_l=0; its hazard is X_h/(1+X_h), and the physical reset is ((3X_h+W_h)/(1+X_h),(X_l−X_h)/(1+X_h)). Both solo dates and all twenty full dates of the terminal section have strict guards except for the active contacts imposed by equations. In particular the three initial solo guard numerators are ct+(1−t)s, t/10 and (1−t)r−t/10, strictly positive on the specified rectangle.

Use the rational four-coordinate affine chart V=V₀+P(u,z) and polynomial h(u) explicitly listed in the checker. On −.05≤u≤.06 take the tube |z−h(u)|∞≤.00038. The following enclosures hold throughout the parameter rectangle.

1. All full date guards hold on the convex box used by the checker, which contains the tube. The one-step derivative strictly preserves the cone δu>0, |δz|∞<.3δu. The minimum checked face margin on unit axial directions exceeds .038. A true update satisfies |z'−h(u')|∞<.000320, so it remains in the tube until crossing an axial endpoint. The upper face advances by more than .0034.
2. At count 26 every entrance is physical, has −.044<u<−.036, and its stable error is below .000312. Its next increment lies in the strict cone. Every independent hot entrance at count 26 exceeds every cold entrance at count 28 by the cone order, with face margin greater than .000046. Here counts are actual full visits, excluding the solo.
3. A twenty-visit physical section is the graph u=U(z) over a closed stable cube of radius .00065 about its prescribed center. In every parameter fiber the genuine branch has W_l=0. Its slope in maximum norm is below .079 and its output lies strictly inside the reset rectangle. The rational implicit enclosure bounds its axial coordinate within .0007 of its center. Even after extending U by clipping z to this cube, a zero of u−U(z) in the tube still has z strictly inside the cube by the verified bound on |h(u)−z_center|∞+.00038. Every upper-face state has positive u−U(z); the 26-date entrances have negative values.

## Closing and reproducing the proof

Use the increasing orientation of the [symmetric ordered return](GLOBAL_FIN4_ATTACK__AN_ORDERED_RETURN_NEAR_THE_SYMMETRIC_MATCHED_FOLD.md). After 26 visits clip the upper axial endpoint and clip the stable coordinates back to the tube around the clipped axial value. Before the first upper crossing the updates are physical. All successive genuine states increase in the cone, by induction from the entrance increment and derivative bound on the convex box. The upper face stays fixed after clipping. The section test u−U(z) strictly increases on genuinely ordered states, and stays positive after an upper crossing.

If some hot reset fails to cross the section, bounded advance and the cone inequality give convergence of each coordinate. Its limiting two-visit cycle is physical with recurring proper rivals and all its idle guards. Otherwise every hot reset crosses and subsequently has strictly positive section test at some even count. Compactness of the reset rectangle bounds the first nonnegative even counts. At their maximum m all hot resets have nonnegative test, while some last-arriving hot reset still has negative test at m−2. The delayed ordering forces every cold reset's count-m test to be strictly negative. This comparison propagates through the last-arriving hot reset's genuine prefix; a smaller cold center cannot have used the upper clipping there. The sign conditions also ensure m≥28.

The continuous map on reset and hazard sends the reset to the twenty-visit output at the clipped section coordinates and sends t to its projection of t−(u−U(z)) onto [.58,.80]. At a Brouwer fixed point the boundary signs force the section test to vanish. Its entire prefix and its terminal section are genuine. There are an even number of full visits before solo 0 and the returned reset closes the same calendar. Both the periodic cycle and the two-solo solution have uniformly geometric survival bounds under any one replacement because a proper rival recurs. Iteration of the one-date comparisons then yields a fixed original terminal target and the required comparisons at all sufficiently large horizons after restoring signed levels and scales.

The numerical candidates for the chart and the shooting center are fixed inputs. The affine entrance and interval derivative tests use the outward binary64 arithmetic documented in the endpoint proof. They check 4,400 reset boxes and 2,048 axial slices. The final graph, slope, reset, and guards use exact rational polynomial enclosures for 41 unknowns with five varying parameters (three stable section coordinates, H and 1+L). The last test bisects the strictly decreasing derivative of the known fold profile at each L endpoint and encloses the height there. Monotonicity of S follows from the response envelope and orders the entire intervening range. [Fold profile and strict concavity](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md)

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_INTERIOR_ORDERED_FOLD.py
~~~

Strict inequalities on compact physical domains persist when the two group maps acquire independently perturbed prices. The actual equality W_l=0 persists by the nonsingular implicit graph, and the cone, guards, tube trapping and delayed order persist through their finite certificates. The two-step maps restore the same group order, with genuine odd intermediates. Compactness gives a common neighborhood of the parameter rectangle. This establishes a segment through the interior fold, leaving intervals between this segment and the two endpoint collars open. [Replay source](../experiments/FIN4_W9_INTERIOR_ORDERED_FOLD.py)

## A connected six-percent segment of the full fold arc

Write ℓ=L+5/6. Every canonical game with |ℓ|≤.01 and |H+.49999112+ℓ|≤.000012 has an original uniform-equilibrium payoff. This strip of L width .02 covers six percent of the full L interval [−1,−2/3]. It contains the true fold strictly in its interior in every vertical fiber and admits a common neighborhood in the four independent prices. The other 24 entries, the original signed levels and positive scales have the same freedom as in the rectangle above.

Split this interval into 50 overlapping-at-endpoint tiles of width .0004 and put m at each tile center. Use the same basis P but replace V₀ by V₀+ℓD, D=(−.2945,.3621,.1595,−.1662). In chart coordinates put h_m(u)=h(u)+mu(.143,.281,1.104). The reset rectangle shifts by (.155m,−.20m). In the coordinate m+δ=ℓ the two price perturbations are δ on the low level and −δ+ξ on the high level, |ξ|≤.000012. The extra derivative in the moving coordinates is

$$
 J P^{-1}D-P^{-1}D+P^{-1}(0,0,pq,-pq).
$$

Here J is the derivative of the conjugated full map with respect to the chart state at fixed physical prices. The two raw terms ±pq come from differentiating the passive double-exit rewards. Subtracting the moving origin controls the error from one tile uniformly through all 26 entrance visits. The replay propagates a fifth affine uncertainty column for δ, with the usual other four for the reset, solo hazard and normal price. It tests the cone on the rectangular hull of the moving tube, the inward transverse bound and upper-face advance, all entrance and delayed inequalities, and the exact nonsingular twenty-visit section with pricing parameters ξ,δ. The reset guards use the physical W_h term. The earlier clipping and Brouwer argument applies separately at every price point of each tile.

For the fold inclusion use strict concavity to bracket the critical b throughout each of 1,000 shorter intervals in L. At the maximum S'(L) is the partial derivative of h(a_L(b),b) holding b fixed. Here ∂_L a=ab/[1−(2+L)b+Mb(1−b)] and ∂_a h=−1/a²−[c/(1−a)²−M(1−b)]/b. Exact dyadic bounds give |1+S'(L)|<.001 on the whole segment; at the central low level the nominal height differs from S by less than .0000001. The resulting .0000101 total bound is strictly smaller than the .000012 half-width. All physical and section inequalities have uniform strict slack on the finite cover.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_MOVING_INTERIOR_FOLD.py
~~~

All 50 tiles passed. The six-percent figure measures the low-level interval along the fold parameterization and does not measure area in the four-price cube or coverage of an entire singleton class. [Moving-fold checker](../experiments/FIN4_W9_MOVING_INTERIOR_FOLD.py)

## The complete central low-price fiber

For L=−5/6 and **every** H in [−5/6,2/3], the canonical original game has a uniform-equilibrium payoff for every permitted completion. A common neighborhood of this entire compact fiber in the four independent passive rewards is also covered, relatively to the canonical cube. The 24 free rewards and original levels retain their full freedom.

Below the fold use the sharp two-date theorem. The certified interior rectangle contains the fold and includes the start of the following transverse strip. For the normal prices −.499990≤H≤−.494890 at the specified L, split the interval into 51 closed cells of half-width .00005. On each cell use a degree-six stable polynomial now including its constant and linear terms at the higher price center. Shooting the genuine twenty-visit terminal W_l=0 on this graph proposes the reset rectangle and final graph center. The 26-visit hot and cold order, one-step cone, physical idle and solo guards, return to the exact reset, and section nesting are all checked on the full cell. Here the entrance axis is below .018 and the entire section has center above .019 with width at most .0007; the section is strictly ahead of the entrance. The upper face .06 still advances. Thus the same clipped Brouwer proof works, with no assumed continuation along an unverified branch. The cells even allow |L+5/6|≤.00001 when the two high prices shift oppositely to the low-price displacement. The proof uses a separate true section on each cell.

On the interval −.495≤H≤−11/30 the finite multiple-shooting checker accepts 326 closed cells. Each has two proper solo dates after an even number of full visits between 10 and 52. Rational polynomial bounds verify the physical equations and guards on the entire cell, with independent high-price uncertainties. No uniform choice of period is required. Finally H≥−11/30 implies L+H≥−6/5 and the existing mean-band result covers the remainder. This fiber joins across both thresholds because −.495 lies strictly inside the 51-cell strip and the last exterior bound equals the mean-band cutoff. [Mean-band proof](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md#most-of-the-sorted-two-level-parameter-triangle)

For independent nearby levels below the fold choose a slightly larger common low price and a high price strictly below its fold but above −.500015. The four-coordinate lower-envelope criterion covers the whole remaining lower segment and overlaps the interior rectangle. The implicit and finite multiple-shooting certificates have strict margins on their closed parameter boxes. The finite mean-band certificates also extend near their boundary points, including the H=1/3 endpoint, with the strictly high-observer test above that value. Compactness supplies the common four-dimensional neighborhood. This argument establishes an entire H fiber with the given central L, and does not assert the same for every L along the fold.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TRANSVERSE_RETURN_AT_NEGATIVE_FIVE_SIXTHS.py
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TRANSVERSE_RETURN_AT_NEGATIVE_FIVE_SIXTHS.py --exterior
~~~

[Transverse returns and exterior finite certificates](../experiments/FIN4_W9_TRANSVERSE_RETURN_AT_NEGATIVE_FIVE_SIXTHS.py)
