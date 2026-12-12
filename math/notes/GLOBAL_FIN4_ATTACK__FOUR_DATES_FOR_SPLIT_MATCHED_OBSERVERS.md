# Four dates for split matched observers

Use the cyclic labels and canonical W9 rewards of the [bounded matched cube](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md). At dates 0 and 2 pair 0,2 acts. At dates 1 and 3 only players 1 and 3 respectively act. A prescribed active probability is strictly between zero and one; unlisted probabilities are zero. The two solo observers' passive receipts at the opposing pair are A and B. The following closed rectangles in (A,B) admit a four-date terminal equilibrium. Either assignment to the two solo observers is allowed, and either pair may play the solo roles. The two other observer receipts are independently arbitrary.

| A | B |
|---|---|
| [−0.85,−0.8] | [0.33,0.35] |
| [−0.8,−0.75] | [0.25,0.35] |
| [−0.75,−0.7] | [0.15,0.35] |
| [−0.7,−0.65] | [0.05,0.35] |
| [−0.65,−0.6] | [−0.1,0.35] |
| [−0.6,−0.573] | [−0.32,0.35] |
| [−0.573,−0.5] | [−0.573,0.35] |
| [−0.5,1/3] | [1/3,0.35] |

In particular with the previously covered observer square the full square [−0.573,1/3]² now works. In actual cyclic order T=(−0.7,−0.8,0.25,0.20) is covered even though the minimum of the two pair highs is positive and hence the two-date equilibrium fails. It misses the tied-pair test, both-low-means test, middle cube, paired-observer interval and the high observer test. This is the existing four-date strategy family with a larger certified input region. [Previous observer interval](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md#a-bounded-interval-for-two-opposite-observers)

## The equations and signed payoff

Write c=1/3, M=8/3, d=1/10. At the two joint dates use equal quitting probabilities v at the first and w at the second. Define solo survivals s=(1−cv/(1−v))/(1+Mw) and t=(1−cw/(1−w))/(1+Mv). They enforce both joint owners' active comparisons. Write E(v,T)=−2v+(2+T)v². The two solo owners' contact residuals are
```
 f = E(w,A)+(1−w)²[3(1−t)+t E(v,A)],
 g = E(v,B)+(1−v)²[3(1−s)+s E(w,B)].
```
Each term follows its owner's waiting value until the next own solo visit, at which its native quitting value is zero. For the two inactive mates at the solo dates check c(1−s)+s E(w,B)≥0 and c(1−t)+t E(v,A)≥0. Their passive mate singleton pays 3 and immediate joining pays M. For a joint player waiting at a solo date the worst-case bound is sMw−d(1−s)≥0 or tMv−d(1−t)≥0, depending on the phase. At a joint date the two opposing singleton hazards are identical; the directed crossed-reward caps bound their combined one-step joining gain by zero. The triple cap at the joint pair also bounds the gain by zero. The survival contribution is nonnegative because the next solo owner has value zero and its mate has value at least its positive immediate joining offer.

These comparisons are exact or bounds at the individual unilateral action. They involve higher receipts only on the matched pairs for a member or observer, the deviator joining an opposite singleton, or a solo observer joining the opposite matched pair. No other reward can enter an obedient or one-date unilateral comparison, including every one of the canonical 24 unpriced entries. The two passive receipts to the joint pair when both solo owners quit are also unused. Every player faces a positive recurring rival hazard, giving uniform geometric absorption even against a complete unilateral replacement. Iterating the one-step bounds gives its terminal deviation bound. Restoring signed own levels and positive row scales preserves it; the uniformly bounded expected time to absorption bounds the horizon-average discrepancy by a constant divided by the horizon. The stationary-periodic terminal expectation supplies one fixed original target.

The finite checker operates on each rectangle and proposes a box for v,w using approximate contact roots at the parameter corners. It verifies strictly positive and negative signs of f on the two w faces and g on the two v faces, then all eight quiet, survival and strict-hazard comparisons on the full box, using outward-rounded integer interval operations. Poincaré–Miranda yields a common root for each physical parameter point, without requiring adjacent boxes to select the same root. Auxiliary subdivisions reduce interval dependency. A failed check subdivides the parameter rectangle and a finite depth limit raises an error. Run `python3 math/experiments/FIN4_W9_SPLIT_OBSERVER_SLAB.py`. [Exact checker](../experiments/FIN4_W9_SPLIT_OBSERVER_SLAB.py)

## Why equal hazards exhaust this four-date support on a split pair

Allow independent hazards for both members of the joint pair at each visit and independent positive proper solo hazards. Let s,t be the two solo survival probabilities. For either joint owner let x,y be its mate's successive survival probabilities. Its two contacts give
```
 xy = a_s x+b_s = a_t y+b_t,
 a_s=((M+1)s−(1+c))/(Ms),    b_s=c/(Ms).
```
Both x,y exceed 1/4: the contact at a joint visit implies c(1−x)/x≤1−s<1 and similarly at the other. Since b_s−b_t=−(a_s−a_t)/4, we have a_s(x−1/4)=a_t(y−1/4). If both coefficients are nonzero they have the same sign. Eliminating y gives the quadratic
```
 a_s x²+(b_s−a_t a_s−b_t)x−a_t b_s=0 .
```
Its roots have opposite signs, so the positive root for either player is identical. The other possibility is s=t=k=(1+c)/(1+M)=4/11.

In that case each joint member's successive survivals multiply to L=c/(Mk)=11/32. In cyclic order starting immediately after the first solo visit let C₁,D₁ be the survival and joint-exit product of the first joint visit, and C₂,D₂ those of the second. Put p=C₁/L. Then C₂=L/p and pD₂=D₁+(1−L)(p−1), by multiplying the two individual complementary hazards. Let x=1−k. For the first solo observer i put h_j(T)=C_j−1+(1+T)D_j, the passive head on joint visit j. Write g_i=cx+k h₂(T_i) for the idle-mate advantage at the other owner's solo visit, and g_m=cx+k h₁(T_m) for its mate's advantage. The two active equations are h₁(T_i)+C₁(Mx+g_i)=0 and h₂(T_m)+C₂(Mx+g_m)=0. Substitution of the survival and product identities gives
```
 g_i = k[(1+T_i)(1−L)−1−L](p−1)/[p(1+kL)],
 g_m = k[1+L−(1+T_m)(1−L)](p−1)/(1+kL).
```
In the cube (1+T)(1−L)≤(5/3)(21/32)<1+L. Both guards require p=1. Consequently C₁=C₂, D₁=D₂>0 and both active equations force T_i=T_m. Thus for split solo observers the unequal-hazard branch is impossible. This classification covers the stated support with six strictly proper entries. Calendars with vanished entries, sure quits or other phase supports require separate tests.

## A residual point for this support

At T=(−1,−1,−1/5,1/4) in cyclic order, saturate all crossed and triple caps. The two choices of solo pair have respective passive levels (−1,−1/5) and (−1,1/4). For each of these the checker exhausts the hazard square [0,3/4]² for v,w, where the upper bound follows from the joint owners' contacts. On each closed cell either the interval of f or g excludes zero, or a required guard is strictly negative at saturation. The corner with v,w≤1/16 admits a direct bound. With δ=1/16, 1−t≥(Mv+cw)/(1+Mδ), E(q,T)≥−2q, and the analogous estimate holds for 1−s. Therefore f+g≥[3(1−δ)²(M+c)/(1+Mδ)−4](v+w)>0 unless both vanish. The positive-probability support excludes that origin. Swapping the solo ordering simply swaps the joint visits. Hence every calendar of this four-date support fails at this point; the positive high of one pair and high −1/5 of the other exceed S(−1)<−0.3, so every proper two-date matched calendar fails as well. This gives no obstruction to other four-date supports, six-date schedules or general uniform play. [Sharp two-date frontier](GLOBAL_FIN4_ATTACK__THE_TWO_DATE_FRONTIER_FOR_TWO_MATCHED_OBSERVER_LEVELS.md)

## An entire second split line with a numerical independent tolerance

For every H in [−3/5,2/3] and every vector in the canonical cube within coordinatewise distance 1/10000 of (−3/5,−3/5,H,H), the original game has a uniform equilibrium payoff. Any cyclic rotation has the same conclusion. The own levels, positive row scales and all 24 unused higher rewards retain their original freedoms.

On [−3/5,−1/10], use an even number of alternating joint dates followed by two solos. The exact multiple-shooting sweep verifies 48 closed cells. Respectively 18, 22 and 8 cells use six, eight and ten joint dates. Each parameter cell expands by 1/10000 in all four coordinates independently, with the original canonical caps in force. The hazards for each candidate come from the existing backward reset equations at the actual four rewards. Upon introducing the two reset values and the solo-3 hazard as extra unknowns, the two active indifferences per joint visit and the three equations closing the solo-0 return are polynomial. The shared exact checker preconditions those equations by a rational matrix. It tests that the fixed-point map lies strictly inside its hazard and reset box for every specified reward perturbation, and that all the idle guards are strictly positive. Thus the dated profile satisfies the prescribed contacts, faces recurring proper rivals and yields a fixed original signed uniform target. Reproduce with `OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_SPLIT_LINE_AT_NEGATIVE_THREE_FIFTHS.py`. [Exact sweep](../experiments/FIN4_W9_SPLIT_LINE_AT_NEGATIVE_THREE_FIFTHS.py) · [Reset equations and quiet guards](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md#eight-private-dates)

For larger H, if either of the two high entries is between −1/10 and 0.35, its own matched pair passes one of the four-date slabs, since that pair's low is within 1/10000 of −3/5. If both highs are below −1/10 they are within 1/10000 of that endpoint, covered by the sweep. In the remaining case both highs exceed 1/3: the two highs differ by at most 2/10000, so a high above 0.35 cannot coexist with one below −1/10. Apply the established high-observer theorem throughout the canonical cube. This also handles independently perturbed highs at the joins; no matching between calendars chosen on adjacent cells is required.

## Two independently variable receipts on the entire upper square

In canonical cyclic order every table satisfying

    −3/5 ≤ T₀,T₁ ≤ −5999/10000,     −3/5 ≤ T₂,T₃ ≤ 2/3

has a uniform equilibrium payoff. All four intervals are independent. Cyclic rotations give the corresponding placements of the two narrow adjacent intervals. The proof uses the actual orientation of the crossed caps. It verifies both mixed rectangles separately and needs no reflection symmetry. All 24 unrestricted higher entries, signed own levels and positive row scales remain free.

Whenever one of T₂,T₃ lies in [−8/25,7/20], its mate is in [−3/5,−5999/10000] and their pair belongs to the sixth four-date slab. When both exceed 7/20, use the two-high-observer theorem. For both in [−3/5,−8/25], the independent square sweep accepts 1,023 closed cells: 312, 547 and 164 use respectively six, eight and ten full joint dates followed by two solos. In the two remaining mixed rectangles the exact replay with T₂ low and T₃ high accepts 47 cells (37 four joint dates then two solos, five ordinary four-date rosters and five ordinary six-date rosters). The reversed placement accepts 185 cells (62 four-joint and six six-joint resets, 107 ordinary four-date rosters and ten ordinary six-date rosters). The pass regions include all shared endpoints.

The ordinary four-date schedules use cyclic relabelings and time origins of either an alternating schedule with one solo owner of each group, or three joint visits and one solo. The six-date roster in order is (2), (1,3), (0,2), (3), (0,2), (1). Every allowed positive probability is strictly proper. On an ordinary roster compute a player's continuation by backward substitution from its next own active visit, when the value is M times the mate hazard. Check active indifferences and the earlier one-step inequalities on every idle row. The shared rational box checker verifies each polynomial guard and preconditioned contact just as on the longer joint-reset schedules. In the source output positive keys give the number of joint dates before the two solos; negative keys give the full length of an ordinary roster. Run the same command with arguments `--square` and `--mixed` to reproduce these three rectangle counts. [Independent parameter-square replay](../experiments/FIN4_W9_SPLIT_LINE_AT_NEGATIVE_THREE_FIFTHS.py)
