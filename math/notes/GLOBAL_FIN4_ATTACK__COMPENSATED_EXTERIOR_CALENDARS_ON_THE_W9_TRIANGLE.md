# Compensated exterior calendars on the sorted W9 triangle

In the canonical sorted two-level W9 cube write g=H+L+4/3. Every table with −1≤L≤−5/8, L≤H and 1/200≤g≤2/15 admits an original uniform-equilibrium payoff. The proof allows arbitrary signed own singleton levels, positive native row scales, all 24 unpriced higher receipts, and all four within-pair assignments of the sorted observer levels. The remaining inequalities are the canonical mate/cross singleton, matched participation, two directed crossed joining caps and opposite triple cap. [Canonical physical conventions](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md)

## A quadratic predictor with signed coefficients

Use the physical calendar of n even full matched visits and two proper solos. The z variables are the three reset and solo coordinates and the 2n proper hazards. The source polynomial system F consists of the active contacts and reset closure; its guards G include every inactive comparison and both solo endpoints. The original payoff follows from geometric rival absorption under every unilateral replacement. [Physical polynomial system](../experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN.py)

On a price box of center L_c,g_c and half-widths a,b, write L=L_c+ax, H=g_c−4/3−L_c−ax+by with |x|,|y|≤1. Rotate all four labels together if the candidate calendar begins in another orientation. Around a proposed center z₀ compute a rational matrix B approximating the inverse contact Jacobian. A linear implicit predictor S(x,y) is proposed from the two price derivatives. Evaluating F at this predictor and multiplying its pure quadratic terms by −B proposes a quadratic correction. Round both coefficient arrays to rationals and put z=Z(x,y)+e for the resulting quadratic predictor Z. All of these choices may be replaced by arbitrary proposals before the exact test.

Collect equal monomials of the fully expanded physical system in the two prices and all error coordinates e. First apply B, with signs, to the vector coefficient of each pure price monomial. Their absolute sum gives the componentwise bound c for |BF(Z)|. For the linear e terms collect the matrix coefficient J_k for each distinct price monomial k. Put D=|I−BJ_empty| plus the sum of |BJ_k| over the nonconstant price monomials. Preconditioning occurs before the absolute values. This retains cancellations between adjacent physical contacts even for long returns. For terms containing at least two error factors, N(r) is the row-wise sum of their absolute coefficients times the corresponding products of positive error radii r, ignoring price factors bounded by one.

The exact acceptance condition is c+Dr+|B|N(r)<r componentwise. Thus for every fixed price pair the map e↦e−BF(Z+e) takes the closed error box strictly into itself. The bound Dr<r also ensures B is invertible: the preconditioned derivative at zero error differs from the identity by an operator of norm less than one in the weighted maximum norm. Brouwer's fixed point solves every physical contact. For each polynomial guard the constant exceeds the absolute sum of all other monomials on this same parameter and error box. This verifies the prescribed hazards and all deviation comparisons simultaneously. The algorithm multiplies the signed matrices by clearing their exact denominators and accumulating sparse columns in arbitrary-precision integers.

## Certified price boxes

Split boxes until one exact certificate covers their entire price range. A box strictly outside H≥L is discarded only when its largest g is smaller than 2 times its smallest L plus 4/3. Numerical simulation proposes periods, rotations, centers and preconditioners. Every accepted rectangle, including boundary cells, passes the rational test above.

| Closed g interval | Accepted cells | Numbers of full visits |
| --- | ---: | --- |
| [1/200,1/100] | 249 | even, from 38 to 52 |
| [1/100,1/50] | 174 | even, from 26 to 38 |
| [1/50,1/25] | 114 | even, from 18 to 26 |
| [1/25,2/15] | 147 | even, from 10 to 18 |

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py 1/200 1/100
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py 1/100 1/50
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py 1/50 1/25
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py 1/25 2/15
~~~

The upper boundary joins the verified mean band. The part above −2/3 in L is included wherever it meets the sorted triangle. Each compact certified set has an open neighborhood for four independent passive prices by the strict inequalities. These conclusions concern the calibrated two-level cube. [Exterior replay](../experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py) · [Mean-band theorem](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md#most-of-the-sorted-two-level-parameter-triangle)

For the full sorted triangle any uncovered table now has 0<g<1/200 and L<−2/3+1/400, using the earlier both-means producer, mean band and region L≥−5/8. With b=1/200 this strip has area at most b/3+b²/4=803/480000. Sorting makes its width on L>−2/3 decrease linearly to zero. The denominator is 25/18 for this specific two-dimensional chart. Thus its uncovered fraction is at most 2409/2000000=0.12045%, before subtracting the already certified full fold collar.

## The entire region where the two-date fold has ended

All sorted canonical games with L≥−2/3 have a uniform-equilibrium payoff. It suffices to treat −2/3≤L≤−5/8 and 0≤g≤1/200. Sorting gives g≥2(L+2/3); the exterior proof covers larger g up through the mean band, and the previous near-diagonal result covers L≥−5/8.

The near-band verifier accepted 14 genuine twenty-visit returning sections and 56 price subboxes for the physical tube, 26-visit entrance, and delayed comparison. In a price rectangle with local tangent δ and normal ξ it uses the moving coordinates and stable-polynomial graph from the [interior fold proof](GLOBAL_FIN4_ATTACK__AN_ORDERED_RETURN_THROUGH_AN_INTERIOR_W9_FOLD.md). The nominal chart and graph may be proposed at unsorted center prices. Every acceptance condition tests the actual physical price box. Sorting discards a box only when its upper g is strictly below 2L+4/3 everywhere on its low interval.

For each rectangle certify one exact implicit twenty-visit section with its two proper solos and its strict physical reset. Verify the cone, tube, and genuine prefix on a finite cover by smaller price boxes. Within each price subbox translate the origin by D times its low-price center displacement, retaining the total physical origin V₀+Dδ. The affine reset enclosure includes shared directions for both price changes. For the first increment compare the six cone face functionals, adding each direct price derivative to the propagated column for that same price *before* bounding it. For the delayed comparison the hot and cold resets range independently over their full reset boxes, while their two shared price columns are subtracted at corresponding physical prices. All numerical inclusions use outward-padded intervals. The section nesting and clipping then close either a proper full-visit cycle or a genuine periodic two-solo return, exactly as in the interior proof. This argument also gives an open neighborhood in four independent prices and leaves the 24 free entries arbitrary.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py 0 1/200 --low-min=-2/3
~~~

With this tip removed, a remaining point has −1≤L<−2/3 and 0<g<1/200. Its area is bounded by (1/3)(1/200)=1/600 out of 25/18, or 0.12% of the sorted parameter chart, before subtracting the proven fold collar. [Near-band replay](../experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py)

## Guarded returns on full strips in the compensated parameter

On the whole sorted domain with $-1\le L\le-5/8$, the same returning sections cover the full strip $1/2000\le g\le1/1000$. The replay accepts 67 returning sections and 1,000 boxes for their physical tests. In the separate partition mode the invariant tube, the genuine finite entrance and the delayed comparison can each use its own cover of the same physical rectangle. For a fixed set of prices all three tests therefore hold together. The box total counts verified subtests across these covers. The section graph and the common moving physical origin stay fixed throughout each of the three partitions.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py 1/2000 1/1000 --separate
~~~

The adjacent strip $0\le g\le1/2000$ passes with 67 returning sections and 1,072 physical subtest boxes over the same domain. Both closed bands meet at the common compensated level.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py 0 1/2000 --separate
~~~

A further 67 returning sections and 932 physical subtest boxes cover $1/1000\le g\le3/2000$ over the same low interval.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py 1/1000 3/2000 --separate
~~~

The fourth adjoining strip, $3/2000\le g\le1/500$, passes with 67 returning sections and 876 physical subtest boxes.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py 3/2000 1/500 --separate
~~~

The fifth closed strip, $1/500\le g\le1/400$, passes with 67 returning sections and 836 physical subtest boxes. The five near strips together use 335 sections and 4,716 subtest boxes. The remaining outer strip $1/400\le g\le1/200$ passes with 510 rational cells, with the following numbers by full visit count.

| Visits | 52 | 54 | 56 | 58 | 60 | 62 | 64 | 66 | 68 | 70 | 72 | 74 | 76 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Cells | 11 | 40 | 42 | 43 | 40 | 44 | 46 | 53 | 52 | 47 | 53 | 34 | 5 |

~~~sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py 1/500 1/400 --separate
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py 1/400 1/200
~~~

Thus all five exterior bands total 1,194 closed rational cells. Including the lower mean test, the near-diagonal strip, and the upper mean band now covers the [entire sorted triangle and one relative neighborhood in the four independent passive receipts](GLOBAL_FIN4_ATTACK__THE_WHOLE_SORTED_TWO_LEVEL_W9_TRIANGLE.md).
