# A solo donor in the hybrid row-scale test

For each hard four-player singleton column, fix arbitrary magnitudes for its singleton comparisons, original own singleton levels, all 28 strict joining directions and all sixteen higher passive receipts. Multiply the seven joining increments of each row $i$ by its own factor $K_i>0$. The hybrid degree test for large row factors also succeeds when some hybrid column has no positive entry in the sign convention below. A properly completed solo donor supplies the original signed uniform payoff in that case. The resulting bounded-remainder counts range from 131,377 residual words in W6 to 2,531,517 each in W17 and W21. The bound is for fixed underlying data. A finite box of factors remains unresolved.

## The additional alternative

Write $G_{ij}=r_i(j)-r_i(i)$ for the fixed singleton differences, $D_{ij}=d_i(j)$ for the singleton joining directions, and use zero diagonals. In any sequence with $\max_i K_i\to\infty$, extract a subsequence on which all factors converge in $[0,\infty]$. Let $S$ be the nonempty set of indices converging to infinity. Form $A^S$ with rows $-D_i$ on $S$ and $G_i$ off $S$. The earlier theorem gives an original uniform payoff for all sufficiently advanced games, using a proper stationary profile with several active players or the signed completion of a single active player, if $A^S$ is $R_0$ of degree different from $\deg(G)=1$, including the sign classes 1 and 2 of its census. [Hybrid degree and uniform-payoff conversion](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md#a-bounded-four-row-scale-remainder-in-every-column)

Suppose instead that $-A^S$ has a column $j$ with no positive off-diagonal entry, the earlier class 0. Strict signs give
$$
 D_{ij}<0 \quad (i\in S,\ i\ne j),\qquad
 G_{ij}>0 \quad (i\notin S,\ i\ne j).
$$
Only $j$ acts, with stationary odds $w>0$. A quiet player $i$ is willing to wait precisely when $G_{ij}\ge wK_iD_{ij}$. A positive lower bound on $w$ can occur only when $G_{ij}<0$, necessarily in $S$ with $D_{ij}<0$. Its value $|G_{ij}|/(K_i|D_{ij}|)$ tends to zero. An upper bound can occur only when $D_{ij}>0$, necessarily outside $S$ with $G_{ij}>0$. The positive bound $G_{ij}/(K_iD_{ij})$ stays bounded away from zero on the subsequence since $K_i$ stays bounded above, including when it tends to zero. All other rows impose no restriction on $w$. With the convention of zero for a missing lower bound and infinity for a missing upper bound, a strictly positive $w$ satisfies all inequalities for every sufficiently advanced game.

The original target is the vector paid at $j$'s singleton. To protect the owner even for signed rewards, truncate its geometric stopping clock after $N$ dates. On a blank after the block, let a hostile rival quit at a uniformly dispersed private date in a later finite block, with a final sure date for $j$. The owner can gain over its own singleton only in a tie with the hostile clock, with probability at most the reciprocal of the block length. A quiet rival's possible gain from the change to the stationary tail is bounded by a fixed multiple of $(1+w)^{-N}$. All replacements absorb in bounded time for each accuracy. The fixed singleton payoff then satisfies delivery and the deviation bound at all sufficiently large horizons. Each game can use its own positive odds, block lengths and horizon threshold. This proof uses only the singleton receipts and singleton joining increments for the solo inequalities and places no restrictions on the higher passive receipts. [Signed solo completion](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#equilibrium-on-the-obstructed-rays-with-all-passive-receipts-fixed)

Thus if every nonempty $S$ gives class 0, 1 or 2, the original games have a uniform payoff whenever $\max_iK_i>K_0$ for some finite $K_0$ depending on the fixed data. Otherwise a sequence of failures with diverging maximum would have a subsequence covered by one of the preceding two arguments. One may also apply the theorem only to prescribed divergent sets. Class 3 records the limits of this sign-only test and admits particular matrices on which stronger degree tests work.

## Exact counts outside the 212,901,168-word baseline

Each row uses the printed column labeling. Counts measure words passing all 15 hybrid masks. The last column gives a specific word newly passing in that column. The two criteria use the identical 55,534,288-word residual and identical twelve-bit singleton-edge histogram.

| W | Degree only | Degree or solo | Additional | New example |
| --- | ---: | ---: | ---: | ---: |
| 1 | 55,395 | 318,253 | 262,858 | 197577 |
| 2 | 55,395 | 1,032,915 | 977,520 | 197577 |
| 3 | 55,395 | 1,032,915 | 977,520 | 197577 |
| 4 | 94,329 | 530,722 | 436,393 | 197577 |
| 5 | 55,395 | 318,253 | 262,858 | 197577 |
| 6 | 16,461 | 131,377 | 114,916 | 197577 |
| 7 | 29,802 | 1,032,915 | 1,003,113 | 197577 |
| 8 | 16,461 | 601,369 | 584,908 | 197577 |
| 9 | 158,856 | 210,042 | 51,186 | 402067 |
| 10 | 94,329 | 530,722 | 436,393 | 131657 |
| 11 | 55,395 | 1,358,517 | 1,303,122 | 65865 |
| 12 | 55,395 | 1,708,691 | 1,653,296 | 65865 |
| 13 | 55,395 | 1,358,517 | 1,303,122 | 65865 |
| 14 | 55,395 | 1,350,679 | 1,295,284 | 264466 |
| 15 | 16,461 | 846,141 | 829,680 | 131657 |
| 16 | 16,461 | 846,141 | 829,680 | 131657 |
| 17 | 16,461 | 2,531,517 | 2,515,056 | 131657 |
| 18 | 16,461 | 846,141 | 829,680 | 131657 |
| 19 | 16,461 | 1,056,249 | 1,039,788 | 131657 |
| 20 | 29,802 | 1,032,915 | 1,003,113 | 197577 |
| 21 | 16,461 | 2,531,517 | 2,515,056 | 131657 |

Four singleton-edge masks satisfy the expanded test simultaneously in all 21 printed columns, comprising 55,395 distinct full residual words. The earlier intersection had two masks and 16,461 words. The fixed labeling matters for this intersection. Run `python3 math/experiments/FIN4_HYBRID_SOLO_COLUMN_CENSUS.py` from the repository root. The [checker](../experiments/FIN4_HYBRID_SOLO_COLUMN_CENSUS.py) reuses the complete earlier C++ baseline scan and sign classifier, checks the residual histogram, verifies every displayed example and prints the independent counts for the weaker test requiring at least three rows to diverge.

## A compact positive box for word 197577 in every printed column

In its original labels, the singleton-edge mask of 197577 underlies 25,593 full residual words. It passes the expanded test in every printed column. It passed the earlier all-subset degree-only test in W9–W14. For 197577 itself, the explicit small-row hostile continuations cover each $K_h\le k_h$ for some $k_h>0$ depending on the fixed data (possibly infinity). Consequently at every hard singleton matrix in **every** printed W column and every fixed direction and passive table, any unresolved factors lie in the compact positive box $\prod_h[k_h,K_0]$, with the lower faces already covered. The same statement need not hold at those lower faces in the other words sharing the singleton-edge mask. [Small-row continuations in the original word](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md#a-compact-remaining-box-for-every-fixed-direction-in-w9)

For another example, in W14, word 61845494 gives class 0 for precisely the three divergent sets contained in $\{0,1\}$, and class 1 for every set containing player 2 or 3. This proves a bounded four-scale remainder on this word despite its previously exhibited obstruction to every sure opening. It does not imply universal existence at the intermediate factors. [Two volunteer pairs and the physical obstruction](FIN4_WHOLE_WORD__TWO_VOLUNTEERS_WITH_THE_SAME_ADVERSE_COALITIONS.md#all-four-double-pair-orbits-have-completions-requiring-a-nonsure-opening)

## Positive lower thresholds for all four row factors in 295 common words

In 295 of the 55,395 words passing the upper-box criterion in all 21 printed W columns, every owner's three-rival game has a Nash product with positive probability of a blank. This holds at the actual payoff magnitudes, without a genericity assumption. The words include 197577 and 217929. Together with the large-scale result this confines any failure, at fixed singleton table, directions and passive receipts, to a bounded box separated from every zero-factor face.

Fix a sure owner $h$. Use the twelve strict differences in its rivals' binary three-player game. A pure all-wait Nash gives positive blank directly. So does an equilibrium on a square with one rival waiting, two proper mixers, and the waiting rival strictly preferring to wait at all four corners. The square exists precisely when each mixer's two comparisons on it have opposite signs.

Here is a separate index criterion. Let $p$ be the number of nonblank pure Nash vertices of the three-rival cube. For each of its three faces fixing rival $k$ to quit, check whether the other two rows reverse on that face. If either fails to reverse, discard the face. Otherwise assign the index $\sigma=-\operatorname{sign}(s_i s_j)$, where each $s$ is the slope of the owner's joining comparison in the other mixer's probability. Discard this contribution when $k$ prefers to wait at all four corners. When it prefers to quit at all four corners include $\sigma$ unconditionally. In the remaining cases its possible contribution is either zero or $\sigma$. If $p$ plus these contributions cannot sum to one, the three-rival game has a Nash product with positive blank.

Indeed suppose it has none, and cap each rival's probability at $U<1$ sufficiently close to one. Use the fixed-point update obtained by adding each owner's joining advantage to its probability and projecting to $[0,U]$. Its index sum is one: extend the update to a larger open cube by clipping inputs before evaluation and homotope the update to a constant interior point. Every fixed point must have at least one coordinate $U$, since an equilibrium having all coordinates strictly below $U$ would be a Nash product of the original game with positive blank.

All eight clipped vertex tests have the same strict signs as on the original cube for $U$ close to one, so the nonblank pure equilibria contribute $p$. Exactly one interior probability cannot occur, since a player then faces two coordinates at clipped vertices and its advantage has a nonzero sign there. For exactly two interior probabilities the third coordinate must be $U$. The two affine indifferences have a unique solution in $(0,U)^2$ precisely on the enumerated reversing faces for $U$ close to one. Strict opposite endpoint signs preserve the solution and its interior location, and strict same signs exclude it. If the third rival's comparison vanishes at this solution, that rival too is indifferent at its physical probability $U<1$, giving an original positive-blank Nash contrary to assumption. Therefore each contributing square has strictly positive third-rival advantage. Near the fixed point the projected update fixes that coordinate at $U$, so identity minus the update has an identity row there. The tangential determinant is $-s_i s_j$, giving its displayed index. The signs for a uniformly positive or negative third-rival row persist at the clipped cube. All fixed points under the hypothesis are therefore isolated and their index sum is among the stated possibilities. This proves the criterion even if a square at the original upper boundary had a tied third-rival comparison.

For each certified owner select such a product against it, let $p_h>0$ be its rival blank probability and put $L_h=\sum_{T\ne\varnothing}\Pr(T)d_h(T)/p_h$. A hostile singleton $j$ played surely on the date after a blank gives an original uniform payoff when
$$
 K_h[\max(0,d_h(j))-L_h]\le-G_{hj}.
$$
This covers a positive interval in $K_h$ regardless of all other row factors and all higher passive receipts. The rivals' Nash inequalities use only their joining directions and are invariant under the other row factors. Selecting one product per certified owner gives a positive lower threshold for each indicated factor at the fixed data. [Signed payoff comparison](FIN4_WHOLE_WORD__TWO_VOLUNTEERS_WITH_THE_SAME_ADVERSE_COALITIONS.md#a-small-scale-conclusion-without-constraints-on-the-outsider-rows)

The [exact census](../experiments/FIN4_POSITIVE_BLANK_ON_EVERY_SURE_FACE.py) checks all four rival cubes of each common residual word. The numbers with respectively zero through four certified owners are **30,120; 17,612; 4,784; 2,584; 295**. They count the three sufficient tests above. For 217929 the first three owners pass the index test and the fourth has an obedient quiet square. For 197577 the first two pass the index test and the last two have obedient quiet squares. Of the 295, respectively 163, 66, 66 and zero come from the four common singleton-edge masks in their printed order 63, 511, 3647 and 4095. Run `python3 math/experiments/FIN4_POSITIVE_BLANK_ON_EVERY_SURE_FACE.py` from the root.

### Simultaneous lower bounds on all sixteen higher passive receipts

On one of these 295 words, first fix the singleton table and the joining directions. Independently choose one positive-blank rival Nash product for each $h$; both $p_h$ and $L_h$ above now depend only on the joining directions and the product selection, not on any row factors, own levels or higher passive receipts. At scale vector $K$, fix a nonempty rival coalition $T$ of $h$. After refusal on a first-date rival blank, prescribe all of $T$ surely quitting next date. The maximum centered reward available to the refuser there is
$$
 Z_h(T)+K_h\max(0,d_h(T)).
$$
Its nonblank opening gain divided by the blank probability is $K_hL_h$. Thus **failure of uniform-payoff existence implies**, simultaneously for every $h$ and every nonempty rival $T$,
$$
 Z_h(T)>K_h\,[L_h-\max(0,d_h(T))].
$$
In particular these are sixteen individual lower bounds in native centered units at the rival pairs and triple of each owner. Equality already gives the fixed first-date uniform payoff, with all deviations terminating by the second date. The coefficient in each inequality is independent of every passive receipt and all other row factors. A bound on $K_h$ gives a finite lower bound uniform over those factors and the other passive prices. This provides no upper bound on the passive coordinates. On an all-sure obstruction direction every face's chosen $L_h$ is strictly negative, so bounded passive receipts automatically meet these strict inequalities at sufficiently large common scale. Such necessary price inequalities are compatible with known solved games. [Independent review of the clipped index, census and price bounds](../feedback/FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST__BY_FIN4_ORIGINAL_SOURCE.md)

### Every one of the 295 words also has an all-sure obstruction

At each fixed hard singleton table and fixed higher passive receipts, every one of the 295 words has an integer direction excluding all sure openings at sufficiently large common scales. Their permutation closure comprises **1,242** labeled words, certified by 75 distinct orbit witnesses. Exactly six, the orbit of 197577, were in the previous 3,659,827-word union. Thus this adds **1,236** labeled words in each column. Within the original fixed-label set of 295 the earlier overlap is 197577 alone, leaving 294 previously unrecorded strategy-class obstructions there. The enlarged obstruction union has **3,661,063** words; **51,873,225** baseline-residual words remain outside this union. No part of this subtraction changes the number of original-game whole words certified.

For instance word 217929 uses integer seed 2398110738 and multiplies the negative magnitudes by four. The [75 seeds and negative multipliers](../experiments/FIN4_POSITIVE_BLANK_OBSTRUCTION_SEEDS.txt) are replayed by the same [positive-blank census](../experiments/FIN4_POSITIVE_BLANK_ON_EVERY_SURE_FACE.py). It checks the four rival faces and all earlier overlap tests. Every orbit representative other than 8649545 admits a two-mixer sure square at equal magnitudes. For 8649545, take player bit 1 sure. Each of the three rivals is indifferent at the uniform product, and its owner's mean joining increment is $1/8$ at unit magnitudes. This excludes overlap with the equal-magnitude obstruction in the final orbit as well. The strategic large-scale refusal argument uses each owner's actual original signed reward, unchanged passive receipts and strict maximum loss over the compact set of rival Nash products. [Refusal proof](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#the-certificates)
