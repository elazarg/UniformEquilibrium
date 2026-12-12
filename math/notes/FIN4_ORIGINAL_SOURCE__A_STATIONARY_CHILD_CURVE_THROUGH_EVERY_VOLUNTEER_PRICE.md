# A stationary three-player curve through every volunteer price

Four different owners are denoted $A,B,D,C$. Write $G_{ij}=r_i(j)-r_i(i)$, $d_i(T)=r_i(T+i)-r_i(T)$ and $Z_i(T)=r_i(T)-r_i(i)$ for a nonempty rival coalition $T$. A higher passive receipt has $|T|\ge2$; there are sixteen. All own singleton levels may have either sign. Assume the following strict native singleton tests:
$$
 \beta=-G_{DA}/G_{DB}>0,\qquad \omega=-G_{BA}/G_{BD}>0,\qquad
 \alpha=\beta G_{AB}+\omega G_{AD},\qquad \alpha G_{AB}<0,\qquad
 \gamma=\beta G_{CB}+G_{CA}+\omega G_{CD}>0.                         \tag{1}
$$
The three singleton entries paid to $A,B,D$ when $C$ quits are unrestricted. The other entries enter only through (1). Take
$$
 a_* = G_{BA}/d_B(A)>0,\qquad
 G_{DA}\,[G_{DA}-a_*d_D(A)]>0.                                     \tag{2}
$$
These are the only requirements on the 28 joining increments. The second is automatic for the opposite sign of $d_D(A)$ and $G_{DA}$, and permits the same sign if its magnitude is small enough relative to $a_*$. The other **26 increments are arbitrary with no magnitude or sign restrictions**.

At every such choice of singletons and increments, the following sufficient conditions leave thirteen higher passive coordinates unrestricted. Thresholds are finite and may depend on the indicated earlier choices.

1. Take $Z_B(AD)$ sufficiently far in the direction of $\operatorname{sgn}G_{BD}$ and $Z_D(BA)$ sufficiently far in the direction of $\operatorname{sgn}G_{DB}$. The two one-sided thresholds can be selected independently, as functions of the singleton and increment data alone. Any magnitudes beyond those thresholds work, with no ratio condition.
2. Choose all three other higher passive receipts of $C$ arbitrarily. For the actual selected $Z_B(AD), Z_D(BA)$ take $Z_C(BA)$ sufficiently high. This threshold depends on the observer's data and the selected two prices, independently of the other ten higher passive receipts. It can additionally accommodate arbitrary increases in each of the observer's other three receipts after its selection.
3. Choose all four higher passive receipts of $A$ and the other three of each of $B,D$ arbitrarily, independently, with no upper or lower bound. The resulting original game has an exact stationary terminal Nash equilibrium and the same profile supplies a fixed original uniform-equilibrium payoff. $A,B,D$ are all strictly proper, and $C$ always waits.

Thus all thirteen free receipts may also be selected *first*, with the dependencies above. One cannot interchange the choice of $Z_C(BA)$ and arbitrary changes in its three other receipts in both directions. The result works at actual finite thresholds depending on the earlier data. No degree, invertibility hypothesis on the full matrix, or payoff normalization is needed.

## Constructing a complete price curve

Let $(a,b,w)$ be the stationary odds of $(A,B,D)$ with $C$ quiet. For every owner let $S_i=\sum_{\varnothing\ne T\subseteq-i}x_T$ on its active rivals. The physical wait comparison has the sign of
$$
 F_i=\sum_{T\ne\varnothing} Z_i(T)x_T-S_i\sum_{T\ne\varnothing}d_i(T)x_T .
$$
At a proper owner prescribe equality. At a quiet owner prescribe $F_i\ge0$.

For $i=B$ take $k=D$, and for $i=D$ take $k=B$. Write $s=w$ in the first case and $s=b$ in the second, $P=Z_i(Ak)$. Then
$$
 f_i(a,s)=aG_{iA}+sG_{ik}+asP
       -(a+s+as)\,[a d_i(A)+s d_i(k)+as d_i(Ak)] .                   \tag{3}
$$
The constant term is $a[G_{iA}-a d_i(A)]$. By (1)–(2), for $0<a<a_*$ it has sign opposite to $G_{ik}$ in either row. For $B$ it vanishes at both endpoints. For $D$ it vanishes at zero and keeps its strict opposite sign at $a_*$.

Here is a uniform small-root selection for each of the two rows. Put $\sigma=\operatorname{sgn}G_{ik}$ and write
$$
 \sigma f_i(a,s)=c(a)+s[|G_{ik}|+a\sigma P+h(a)]+s^2j(a),
$$
where $h,j$ are polynomials independent of $P$ and $h(0)=0$. Choose $\delta_i>0$ as small as desired with $|G_{ik}|>2\delta_i|j(0)|$. For $D$ choose it small enough also that $G_{AB}-b d_A(B)$ has the strict sign of $G_{AB}$ for all $0\le b\le\delta_D$. At $a=0$ the normalized field is strictly positive at $s=\delta_i$ and its derivative in $s$ is strictly positive throughout $[0,\delta_i]$. These strict bounds hold also on a small fixed collar of $a=0$ whenever $\sigma P\ge0$, since the omitted $a\sigma P$ terms are nonnegative. On the compact remaining $a$-interval, taking $\sigma P$ sufficiently large makes the field at $\delta_i$ and its derivative on the entire $s$-interval strictly positive. The constant term $c(a)$ is negative in the interior. Thus there is exactly one selected zero in $[0,\delta_i]$ for every $a\in[0,a_*]$, continuous by compactness and simple by the derivative bound. The construction works for every larger $\sigma P$ independently in the two rows. It uses no signs of $d_i(k)$ or $d_i(Ak)$.

The selected roots satisfy $w(0)=b(0)=w(a_*)=0$ and $b(a_*)>0$. In the open interval $b,w>0$. Implicit differentiation of (3) at the empty endpoint gives $b'(0)=\beta$, $w'(0)=\omega$. Let $F_A^0$ be the actual $A$ residual with $Z_A(BD)=0$ holding the corresponding joining increment fixed. It depends only on $b,w$, the two singleton receipts and three joining increments seen by $A$. At the origin $F_A^0/a\to\alpha$. At the other endpoint its value is
$$
 b(a_*)[G_{AB}-b(a_*)d_A(B)],
$$
with the strict sign of $G_{AB}$. These endpoint signs are opposite. The continuous price
$$
 z(a)=-F_A^0/(bw),\qquad 0<a<a_*,
$$
makes $F_A=0$ exactly at $Z_A(BD)=z(a)$. Near zero its magnitude tends to infinity since $bw/a^2\to\beta\omega>0$ and $\alpha\ne0$. At the other end $bw\to0$ with nonzero numerator of the opposite sign. Its values consequently include **every real price**. The other three higher passive receipts of $A$ are absent because every such rival coalition contains $C$. The same observation removes three higher passive receipts apiece in the $B,D$ equations.

It remains to make the quiet $C$ comparison work on this noncompact price fiber. At zero observer price $Z_C(BA)$, its actual $F_C/a$ tends to $\gamma>0$. This uses only the singleton tangent. For the chosen observer data and selected $B,D$ prices there is a collar $0<a\le\epsilon$ with $F_C>0$. The coefficient of $Z_C(BA)$ is precisely $ab$, since its matched participant receipt moves with the price. It is nonnegative everywhere and strictly positive on the compact interval $[\epsilon,a_*]$. There a single finite nonnegative observer price suffices to make $F_C\ge0$, including at the far endpoint where $w=0$. Any later increases of the observer's other passive receipts add their nonnegative rival odds products as well. No $A$ price occurs in this operation. We only use interior $a$ when selecting an equilibrium for a finite $z$.

Each such profile leaves at least two proper owners after every unilateral replacement, so a fixed geometric tail bound holds for the game and profile. A waiting owner's literal Never payoff is at least its immediate quit offer and a proper owner's is equal. Every unilateral deadline has a payoff between those two, and mixtures include every behavioral replacement on the unique live path. The same tail bounds the expected absorption time and hence the discrepancy of the finite Cesàro expectations from the terminal payoffs, uniformly over replacements. Restoring the signed own levels at all finite exits gives the fixed original target.

## Scope at the printed singleton witnesses

The [exact count](../experiments/FIN4_STATIONARY_PRICE_CURVE_WORDS.py) evaluates (1) on each of the 24 choices of roles at each printed W matrix. For one such role choice, in a strict word only the sign of $d_B(A)$ restricts whether **some** choice of its magnitudes satisfies (2). Once that sign is fixed, either strict sign of $d_D(A)$ is possible by taking the same-sign magnitude sufficiently small. Every other joining sign is arbitrary. The union over role choices is compared to the 55,534,288-word face, fan, tree and adverse-corner baseline. This is an exact count of intersections at those **particular singleton magnitudes**. The matrix tests are strict and extend to open neighborhoods. A missing role choice at a witness makes no claim about other magnitudes in its singleton column. The counts do not give unconditional coverage of any full joining word.

| Printed W | Distinct singleton joining tests | Residual words intersected |
|---:|---:|---:|
| 1 | 2 | 43,343,143 |
| 2 | 5 | 52,804,624 |
| 3 | 3 | 48,316,616 |
| 4 | 3 | 48,316,616 |
| 5 | 2 | 43,670,887 |
| 6 | 2 | 43,904,211 |
| 7 | 4 | 51,529,788 |
| 8 | 4 | 51,542,248 |
| 9 | 0 | 0 |
| 10 | 3 | 48,316,616 |
| 11 | 0 | 0 |
| 12 | 3 | 48,316,616 |
| 13 | 2 | 42,047,732 |
| 14 | 4 | 52,422,664 |
| 15 | 2 | 43,343,143 |
| 16 | 2 | 43,343,143 |
| 17 | 2 | 39,164,257 |
| 18 | 0 | 0 |
| 19 | 5 | 53,910,080 |
| 20 | 4 | 52,511,172 |
| 21 | 2 | 42,047,732 |

Run `python3 math/experiments/FIN4_STATIONARY_PRICE_CURVE_WORDS.py`. The script splits the words into 12 singleton and 16 higher comparisons, then counts all compatible higher words for each singleton assignment exactly, before testing the union of the eligible ordered triples. No numerical search supplies an equilibrium in this theorem.

## Comparison with existing exteriors

The [negative passive-price shell](CODEX_ROOT__FIXED_INCREMENT_PASSIVE_PAIR_EXTERIORS_IN_ALL_SINGLETON_CLASSES.md) chooses signs using the support of all nonnegative singleton directions and gives a negative exterior at all hard magnitudes of each class, with one or two free outsider rows. The result here prescribes three particular proper owners and a particular quiet owner. It allows every other passive price to be chosen without a sign restriction, and leaves the ten receipts outside the observer row and the two selected child prices arbitrary even after *all* thresholds are fixed. The tradeoff is the sequential observer threshold and the actual magnitude tests (1)–(2). Its positive observer price can grow while the $A$ price traverses the entire real line on a continuous child curve.

At the physical W7 benchmark the roles give $Z_B(AD)$ positive, $Z_D(BA)$ negative, and $Z_C(BA)$ positive as the three favorable directions. The singleton direction $(b,a,w,c)=(0,1,1,0)$ has image $(1,3,3,0)\ge0$ and misses $B$. Thus the only forced negative pair, $D@BA$, fails the support requirement of the one-negative-mark shell even if all four rows are controlled. No other negative mark is forced here. The [sparse reward shell](CODEX_ROOT__SPARSE_LARGE_COALITION_REWARDS.md) instead requires control of adverse native entries relative to its favorable scale. Here every free row's higher passive prices can vary independently of the selected child thresholds, including a volunteer grand participant moving with an arbitrarily negative triple receipt. The [reciprocal-pair exterior](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md) controls higher entries of both reciprocal core owners relative to a designated leaf scale. At the W7 orientation the positive core is $A,D$, and arbitrarily large entries of $A$ may be chosen after both leaf rows are already fixed here. These comparisons distinguish the stated sufficient conditions and producers. They do not exclude different applications of other methods to individual games.

The [W7 switched-profile theorem](FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH.md) uses the *different* adjustable observer receipt $Z_C(AD)$, with the source $Z_C(BA)=-5$ fixed. Its joint-obstruction point at $Z_C(AD)=120$ and $z=55$ is inside its four-price family and has positive terminal stationary regret. The stationary-curve theorem above does not supply that point. Its observer constant uses $ab$, which stays positive at the far endpoint; $aw$ for the earlier observer choice tends to zero there.

## Fixed role choices throughout fourteen hard singleton columns

At hard singleton data the full determinant is positive. For $P=G_{DB}G_{BD}$, direct expansion of the two three-by-three cofactors gives
$$
 \alpha=-\frac{\det(G)(G^{-1})_{CC}}{P},\qquad
 \gamma=\frac{\det(G)(G^{-1})_{CA}}{P}.
$$
For the first identity the two summands in $-P\alpha$ are the cyclic monomials in the principal determinant on $A,B,D$. For the second, the vector with coordinates $(1,\beta,\omega,0)$ in order $(A,B,D,C)$ has image $(\alpha,0,0,\gamma)$. The deleted-row/deleted-column cofactor at inverse entry $CA$ has numerator $G_{CA}P-G_{CB}G_{DA}G_{BD}-G_{CD}G_{BA}G_{DB}$, with the sign from the transposed cofactor. Thus after the two opposing row-sign tests for $\beta,\omega$, the remaining singleton conditions are exactly
$$
 P(G^{-1})_{CA}>0,\qquad P G_{AB}(G^{-1})_{CC}>0.
$$

Use the [strict-class forced positive columns and their normalization proof](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force). The hard hypothesis here includes the prior singleton exits, in particular the absence of a solving continuous singleton path. Their forced positive columns give strict signs for all entries in those columns. At a forced positive pivot $h$, if $G_{ij},G_{ji}$ have the same sign and $G_{ih},G_{jh}$ have the opposite sign, the established positive-axis degree test forces positive principal determinant on $h,i,j$. This strict conclusion also holds at nongeneric hard data: an equality could be perturbed to a negative principal determinant while preserving $R_0$, degree, positive full determinant and the positive inverse column $h$, contradicting the generic degree test. A principal triple's determinant depends on each of its nonzero off-diagonal entries with a nonzero coefficient at strict data. These positive principal determinants supply additional positive diagonal cofactors.

For other entries use any forced positive pivot and scale columns by $G^{-1}e_h$, then normalize each row by the sum of its positive entries. Signs of inverse entries and all the tests above are preserved. Each nonpivot row is a strict convex combination of its vectors $e_j-e_k$ with $G_{ij}>0>G_{ik}$. In the pivot row also allow every $e_j$ over the positive donors. These are strict convex combinations using all permitted vertices, since the positive donor distribution and the negative donor distribution with any leftover zero mass can be coupled independently. Each cofactor is separately affine in these four rows. If all its vertex values have a common weak sign, with one strict, then that strict sign holds throughout the normalized interior. This finite test, together with the forced signs above, is the entire additional certification used here.

Each following tuple lists $(A,B,D,C)$ in the *printed singleton labels*. Every one of its role choices satisfies (1) for **all hard singleton magnitudes in that column**, with no role reselection. The last column counts the union of the strict joining subcubes for just these roles, again intersected with the 55,534,288-word baseline. It measures words containing some allowed joining-magnitude choices at *each* hard matrix. The two conditions (2) on actual increments and the three price-tail conditions still apply.

| W | Guaranteed $(A,B,D,C)$ | Residual intersections at every hard magnitude |
|---:|---|---:|
| 1 | 1230 | 29,856,587 |
| 2 | 0312, 2130 | 39,492,001 |
| 3 | 0312, 1032 | 39,164,257 |
| 4 | 0132, 1302, 3012 | 48,316,616 |
| 7 | 0312, 1032, 2130, 3102 | 51,529,788 |
| 8 | 0312, 3102 | 42,047,732 |
| 10 | 2130, 3210 | 42,047,732 |
| 12 | 0321, 2031, 3201 | 48,316,616 |
| 13 | 3021 | 29,856,587 |
| 14 | 0321, 1230 | 43,670,887 |
| 15 | 3021 | 29,856,587 |
| 17 | 1302 | 25,677,701 |
| 20 | 1302, 2031 | 39,492,001 |
| 21 | 1302 | 25,677,701 |

The preceding [census script](../experiments/FIN4_STATIONARY_PRICE_CURVE_WORDS.py) prints both the witness-specific counts and this forced-role table. It deduplicates by the actual singleton joining-comparison slot and counts each full word once. The printed-matrix qualifications in W5, W6, W16 and W19 have no all-magnitude certificate from this test. Even in the fourteen columns some printed roles need additional cofactor signs, so their larger witness-specific counts in the first table have the narrower scope stated there. The test does not rule out unlisted roles through other arguments.

### W16 with roles depending on one principal determinant

The strict signs of the three rows on $S=\{0,2,3\}$ in W16 are mixed on their two other members. For $C=1$ the same forced-cofactor computation gives $(G^{-1})_{10}<0$ and $(G^{-1})_{13}<0$. Taking either $A=0$ or $A=3$ and the other two members as $B,D$ makes $P<0$, so $\gamma>0$ for both pivots regardless of the order of $B,D$. The principal determinant on $S$ cannot vanish at a hard matrix. Otherwise $\alpha=0$ and the nonzero vector $(1,\beta,\omega,0)$ in role order has three active zero residuals and positive outsider slack, contradicting $R_0$. The remaining $A$ comparison can therefore be satisfied by selecting the order of $B,D$.

For negative $(G^{-1})_{11}$ use either of the roles $0321,3201$. For positive $(G^{-1})_{11}$ use either $0231,3021$. Intersecting the two unions of joining-sign tests (rather than adding their counts) gives 32,447,804 surviving strict words with some allowed magnitudes at *every* hard W16 singleton matrix. The separate branch counts are 39,164,257 and 43,343,143. This fifteenth column uses a determinant-dependent choice, while the previous fourteen use fixed roles throughout. The three-price and joining-magnitude hypotheses still apply to each actual game.

## Next whole-word question

When the child curve exists at the *actual* two child prices and the outsider fails its quiet guard at part of it, try allowing $C$ a hazard and following the three native child equations with $C$'s odds as a parameter. A sufficient closure claim would connect a material quiet-$C$ child to a sure-$C$ face, with every child optimal and at least two physical donors along the connection. Negative observer guard at the starting child and positive guard later give an interior zero, while negative guard at the sure end already permits $C$ to quit. The missing proof is to exclude disappearance of the material branch into a distinct child or the homogeneous empty-boundary roots for an entire strict word without any receipt bounds. The positive observer tangent at one empty-boundary direction does not settle that question. This is a different requirement from making a passive price large to force an outsider to wait.
