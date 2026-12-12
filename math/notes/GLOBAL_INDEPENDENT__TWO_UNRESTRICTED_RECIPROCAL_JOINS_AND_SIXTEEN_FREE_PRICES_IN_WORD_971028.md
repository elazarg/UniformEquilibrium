# Two unrestricted reciprocal joins and sixteen free prices in word 971028

Use the following strict joining rows. A rival coalition not listed in
its positive column has a negative joining increment.

| Owner | Positive rival coalitions |
|---|---|
| 0 | 2 |
| 1 | 3, 03 |
| 2 | 1, 3 |
| 3 | 0, 02, 12, 012 |

Fix $G_{01},G_{10}<0$ and $G_{20},G_{21},G_{30},G_{31}>0$. This
placement occurs for every singleton magnitude in strict class W14:
the two mutually hostile volunteers are liked by both other players.
No other singleton comparisons or signed own levels are constrained.

Fix any magnitudes for the 24 joins other than $d_0(1),d_1(0),d_2(01),
d_3(01)$. Define $X=G_{30}/d_3(0)>0$, $Y=G_{21}/d_2(1)>0$.
For sure 2, let 1 wait and let 0,3 mix with odds
\[
 u_0=-d_3(2)/d_3(02),\qquad u_3=-d_0(2)/d_0(23).
\]
Both odds are positive. Each is determined by the *other* actor's
comparison conditional on 2. All four joins of player 1 on corners
containing 2 are negative. Define
$c_2=u_0d_2(0)+u_3d_2(3)+u_0u_3d_2(03)$.
For sure 3, let 0 wait and let 1,2 mix with odds
\[
 v_1=-d_2(3)/d_2(13),\qquad v_2=-d_1(3)/d_1(23).
\]
Again the signs give two proper actors and row 0 strictly waits at all
four corners containing 3. Set
$c_3=v_1d_3(1)+v_2d_3(2)+v_1v_2d_3(12)$.
These two constants use none of the four reserved joins.

Allow $d_0(1),d_1(0)$ to be **arbitrary negative reals** and all
sixteen higher passive receipts to be arbitrary real numbers. Independently
allow both exceptional joining losses any magnitudes satisfying
\[
 -d_2(01)\ge d_2(1)/X+(-c_2)_+/(XY),\qquad
 -d_3(01)\ge d_3(0)/Y+(-c_3)_+/(XY).
\]
Every such signed game has an original uniform-equilibrium payoff.
The thresholds can be fixed before all four reserved joins and all
sixteen prices. They use only six singleton comparisons (in fact
only $G_{21},G_{30}$ quantitatively). The result permits simultaneous
divergence of those prices with any of the reserved joins.

**Proof.** Put $x=G_{10}/d_1(0)>0$ and $y=G_{01}/d_0(1)>0$.
If $x\le X$, let only 0 act at odds $x$. The rival stationary guard
is $G_{i0}\ge x d_i(0)$. Row 1 has equality, row 2 has positive left
side and negative join, and row 3 satisfies the inequality by $x\le X$.
The original signed solo completion pays, using punishment normality on
any hypothesized failure as in the
[solo-donor proof](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md).
If $y\le Y$ use solo 1 instead: row 0 has equality, row 3 a negative
join and positive singleton, and row 2 waits by the definition of $Y$.

For $x>X,y>Y$, let 0,1 act together at those odds. Against its sole
geometric rival each is exactly indifferent, and the stationary pair
absorbs uniformly after any deletion. For $h=2,3$, let
$D_h=x d_h(0)+y d_h(1)+xy d_h(01)$ be its odds-weighted joining sum.
The two loss bounds, with $d_2(0)<0$ and $d_3(1)<0$, give
$D_h\le c_h$ (also when $c_h\ge0$). For example
$xy(-d_2(01))\ge y d_2(1)+(-c_2)_+$.
Let $W_h$ be the centered passive mean conditional on at least one rival
exit. If both $W_h\ge D_h$, the pair pays both silent actors. If one
fails, use that owner's previously exhibited sure opening. On a refusal
blank repeat the pair independently from then on. The refuser may wait
forever for $W_h$, and its immediate quit offer is
$(S W_h+D_h)/(1+S)$ where $S=x+y+xy$. Every deadline, including Never,
is bounded by the larger of the two offers, which is less than or equal
to $D_h\le c_h$. The sure opening pays exactly when its blank refusal
cap is at most $c_h$, by multiplying its comparison by the positive
inverse rival-blank probability. The designated product therefore works.
The original signed conclusion follows from geometric rival absorption
on both the pair and the punishment child.

The word has 5 positive singleton joins; each of the previously listed
295 words (and every permutation thereof) has 6, 9 or 12. Its bit mask
is 971028 and no one of the 597 baseline masks is compatible. This
distinguishes the stated complete two-coordinate and two-tail region
from the [earlier fixed-direction price floors](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#simultaneous-lower-bounds-on-all-sixteen-higher-passive-receipts).
Both results use the same elementary refusal-punishment transfer.
The present conclusion still imposes both displayed joining bounds.

## No bounds on any of the four reserved joining magnitudes

Here is a second original-game construction on the very same four
coordinates. The transverse comparisons must satisfy an open set of
conditions, but now all four reserved negative magnitudes and all
sixteen higher passive receipts are wholly unrestricted on their stated
domains, including joint divergence. Suppose $G_{03}<0<G_{30}$ and
define $x=G_{30}/d_3(0)$, $z=G_{03}/d_0(3)$ (both positive).
At pair 03 use odds $x,z$ for 0,3 respectively. In addition to the
sure-2 candidate already described, use sure 1 with 0 quiet and 2,3
mixing at odds
\[
 v_2=-d_3(1)/d_3(12),\qquad v_3=-d_2(1)/d_2(13),\qquad
 c_1=v_2d_1(2)+v_3d_1(3)+v_2v_3d_1(23).
\]
These conditional comparisons are independent of the four reserved
magnitudes. If either sure product works we are done. Otherwise its
refusal against the certain pair 03 gives
$Z_h(03)>L_h=c_h-\max(0,d_h(03))$, for $h=1,2$. Put $S=x+z+xz$.
Thus the conditional passive mean at pair 03 exceeds
\[
 W_h^{\min}=(G_{h0}x+G_{h3}z+L_hxz)/S.
\]
The joining sums are bounded above independently of the four reserved
magnitudes by $D_1^{\max}=zd_1(3)+xz d_1(03)$ and
$D_2^{\max}=x d_2(0)+z d_2(3)+xz d_2(03)$. In particular the
unbounded negative term $x d_1(0)$ only helps. It suffices that,
in each of the two quiet rows separately, either
$W_h^{\min}\ge D_h^{\max}$ or $c_h\ge D_h^{\max}$. The former
inequality pays waiting directly and the latter uses the identical-pair
punishment if waiting fails. These tests involve only transverse data.

One way to meet the strict inequalities at arbitrary values of the other
22 transverse joins is to find $\theta>0$ with
$G_{10}+\theta G_{13}>0$ and $G_{20}+\theta G_{23}>0$. Choose both
active joins so $z=\theta x$ and $x>0$ is sufficiently small.
Neither $c_1$ nor $c_2$ involves either of the two active joins.
The lower mean bounds then have strictly positive limits while the
joining sum upper bounds tend to zero. The direction can therefore
be fixed before four unrestricted negative joining increments and all
sixteen future passive choices. The same argument is uniform when
$\theta$ ranges over a compact subinterval of the strict inequalities.
This additional singleton comparison is met in an open subset of the
swapped W14 chamber, whereas the previous two-tail result applied
at every W14 magnitude.

For a rational example take the printed W14 witness after exchanging
2 and 3:
\[
 G=\begin{pmatrix}0&-1&3&-2\\-1&0&-2&3\\2&1&0&-3\\1&3&-3&0\end{pmatrix}.
\]
Use magnitude one on all 24 transverse joins except
$d_1(23)=d_2(03)=d_3(1)=-10$, $d_3(0)=10000$, $d_0(3)=-40000$.
This gives $x=1/10000$, $z=x/2$, $c_1=-109$, $c_2=-10$.
The two lower numerators are at least $x/2-110xz$,
giving $W_h^{\min}>.32$ in both rows, while each $D_h^{\max}<.000051$.
The margins persist on an open set of all 24 transverse joins and all
twelve singleton comparisons. Own levels and all higher passive prices
are free after this choice.

At the point where the four reserved joins all equal $-1$, let every
own level equal one and every higher centered passive receipt equal
zero. Both joining-loss threshold hypotheses in the first result fail.
Every sure opening is also excluded, even with arbitrary refusal plans.
Indeed, on the four sure faces the named quiet actor (respectively
2,0,1,0) strictly waits at all rival corners. For owners 0,1,2 the
other two rivals have a two-by-two game with opposite strict switching
directions and a unique proper equilibrium. For sure 3 their directions
instead agree (both prefer quitting without the other); the two pure
equilibria have either 1 or 2 sure, against whom 3 strictly prefers
withdrawing. The proper response yields $c_3=-10$. For sure 0 the
rival odds of 1 and 3 are $10000,1$ and $c_0=-60000$.
All four thresholds lie below $-3$. After any blank, literal Never
guarantees at least $-3$ in centered units (the payoff of no absorption
is $-1$ in these units). Hence no sole sure owner can be obedient.
Compactness at this finite table gives the same impossibility for
approaching a sure opening at vanishing terminal regret. The exhibited
stationary pair 03 nevertheless pays the signed original game.

## Two large reciprocal joins after all other joins at each hard matrix

Here is the general transfer, separately from the placement check. Fix
a pair $a,b$. For each omitted owner $h$, suppose its sure face admits
a selected rival Nash product with positive probability of a blank under
those rivals. The response and its centered joining numerator $c_h$ do
not depend on $d_a(b),d_b(a)$: every joining comparison seen by another
rival has an opponent coalition containing $h$, and $c_h$ uses only row
$h$. Suppose the signs of the two marked joins agree with $G_{ab},G_{ba}$,
respectively. For any compact interval of positive $\theta$ such that
$G_{ha}+\theta G_{hb}>0$ for both omitted rows, choose active pair odds
$(x,\theta x)$ by setting $d_a(b)=G_{ab}/(\theta x)$ and
$d_b(a)=G_{ba}/x$. For all sufficiently small $x>0$ this produces an
original equilibrium **uniformly over the sixteen higher passive
receipts**, at every signed own level. The threshold is selected after
all other 26 joining increments and the fixed singleton matrix but
before the passive table. Common positive row-scaling is not assumed.

Indeed absence of the two selected sure solutions gives
$Z_h(ab)>c_h-\max(0,d_h(ab))$ from their certain-$ab$ punishments.
Thus the passive mean at the pair has a lower bound tending uniformly
to $(G_{ha}+\theta G_{hb})/(1+\theta)>0$. Its joining sum is uniformly
$O(x)$ since all three terms of that omitted row remain fixed. The
stationary pair pays. The proof permits unused unchanged coordinates
to be arbitrary; it does not claim uniformity in any changed
transverse ratio that is needed for a selected response.

If the omitted rows $h,k$ satisfy $G_{hk}<0$ and $G_{kh}<0$, then at
every singleton matrix capable of a failed game the required interval
of $\theta$ exists. Failure forces standard Q of the **same** singleton
matrix by `finFourSingletonMatrix_standardQ_r0Degree_of_noUniform`
in [FinFourStrictSingletonReduction.lean](../../Research/Quitting/FinFourStrictSingletonReduction.lean).
Standard Q at right-hand side $-\mathbf 1$ gives $w\ge0$ with
$Gw\ge\mathbf1$; alternatively use
`exists_simplex_positive_residual_of_standardQ` in
[StandardQSimplexImage.lean](../../MathUE/LinearProgramming/StandardQSimplexImage.lean).
One may perturb $w$ to a strictly positive vector with $Gw>0$.
Deleting the $h,k$ coordinates can only raise the two indicated rows,
since their diagonals vanish and their cross entries are negative.
Use $\theta=w_b/w_a$, then a compact positive interval around it.
If the given singleton matrix admits no such $w$, no completion of
that singleton matrix fails. No singleton magnitude has been altered
in producing the two-coordinate family.

In word 971028 each of the four owners has the requisite positive-blank
rival product at every choice of strict magnitudes, as described above.
To replay the full strict placement check:

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from itertools import combinations, permutations
from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import EDGES,WITNESSES,cube
edges = cube(4)
positive = {(i,j): bool(971028 >> edges.index((1<<j,(1<<i)|(1<<j))) & 1)
            for i,j in EDGES}
counts = []
for witness in WITNESSES:
    g = dict(zip(EDGES,witness))
    def good(p,a,b):
        h,k = set(range(4))-{a,b}
        return (max(g[p[h],p[k]],g[p[k],p[h]])<0
                and (g[p[a],p[b]]>0)==positive[a,b]
                and (g[p[b],p[a]]>0)==positive[b,a])
    counts.append(sum(any(good(p,a,b) for a,b in combinations(range(4),2))
                      for p in permutations(range(4))))
assert counts == [14,8,10,14,14,10,8,10,16,14,14,10,14,8,10,10,10,10,10,8,10]
PY
```

This proves the stated two-coordinate exterior on all 21 classes up to
simultaneous relabeling. Each individual magnitude ratio in the open
cone has a tail threshold; a compact subinterval has a common one.
On the much earlier [single-owner-axis criterion](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md),
the marked entries belong to one recipient and the signs of its
favorable donors matter. Here the two selected entries belong to
different recipients, and the uniformity includes all higher passive
prices after the scale choice.

## The four unrestricted joins at every strict W14 singleton magnitude

Use printed W14 order before the swap and positive magnitudes
\[
 G=\begin{pmatrix}
 0&-a&-b&c\\-d&0&e&-f\\g&h&0&-i\\j&k&-l&0
 \end{pmatrix}.
\]
On a generic failed table the two positive inverse columns are at
0 and 1 and $\det G>0$. This follows from
`exists_jointSoloRoles_of_generic_noUniform` in
[FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean):
among the mutually hostile pairs, only the pair $0,1$ is liked at both
endpoints by both complementary owners. Equivalently use the [W14
two-positive-axis placement](GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.md#the-remaining-w14-column-with-two-free-outsider-passive-prices).
Let $S$ be the Schur complement of the bottom-right block. Then
$\det S=-\det G/(il)<0$, and the first two rows of the first two
inverse columns give $S^{-1}$. In particular
\[
 S_{10}=-d+ej/l-fg/i>0,\qquad S_{01}=-a+ch/i-bk/l>0.
\]
These Schur signs also appear in the [reciprocal-pair reduction](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md).
At any fixed strict W14 matrix admitting a failed table, reward-openness
of failure and density of generic singleton matrices give the weak
versions: approximate that failed table by failed tables with generic
singleton matrices in the same strict chamber and pass to the limit in
these continuous expressions. This step never assumes an inverse at
the possibly singular limiting matrix. Since $fg/i$ and $bk/l$ are
strictly positive, the weak inequalities still imply the strict bounds
$d/e<j/l$ and $a/c<h/i$.

After exchanging printed players 2,3, the common favorable quiet
mixture needed for the four-free construction is precisely
$d/e<\theta<j/l$. Thus either the original strict W14 singleton
matrix already has existence on all tables or the mixture for that
same matrix exists. Fix the other 22 transverse joining magnitudes
arbitrarily. The earlier small pair 03 selection now provides an
open choice of the last two transverse joins *before* all four
unrestricted negative marked magnitudes and all sixteen passive
prices, at every fixed strict W14 singleton matrix. The previous
rational example witnesses a completion requiring a nonsure opening.

## Thirteen or fifteen transverse joining magnitudes can follow the cutoff

In the all-21 transfer the threshold need only see, for each omitted
owner, the four coefficients determining its selected rivals' two odds,
the **negative** coefficients contributing to its $c_h$, and the
**positive** coefficients in $d_h(a),d_h(b),d_h(ab)$. With those fixed,
replace $c_h$ by the sum of just its negative contributions. This
gives a common lower bound, even if omitted positive contributions go to
infinity. The three positive joining terms suffice for a common upper
estimate on $D_h$ and for the subtraction of $\max(0,d_h(ab))$ in the
worst passive price. Every unused joining magnitude may therefore vary
without bound and independently, even as a function of $x$ or of the
passive prices, as long as its word sign is retained.

For pair 01 the following list suffices; for pair 02 the second list
suffices. Entries within a table cell are rival coalitions for the
indicated recipient.

| Active pair | Row 0 | Row 1 | Row 2 | Row 3 | Number fixed before the cutoff |
|---|---|---|---|---|---:|
| 01 | 2,23 | 3,23 | 0,1,3,03,13 | 0,1,2,02 | 13 |
| 02 | none | 2,3,23 | 1,3,13 | 0,1,2,02,12 | 11 |

The role/sign check above restricted to the single active pair 02
succeeds in precisely W1,3,4,5,6,8,10,11,12,13,15,16,17,18,19,21.
In the remaining five classes W2,7,9,14,20 the pair 01 succeeds.
Thus after at most thirteen arbitrarily preassigned joining magnitudes,
one pair of marked joins is taken in the stated large cone. At least
thirteen other joining magnitudes, all sixteen higher passive receipts
and all four signed own levels can still be chosen after the cutoff;
in the sixteen pair-02 classes there are fifteen unrestricted
post-cutoff joining magnitudes. This statement is uniform over their
combined unbounded domains. It does not assert unrestricted relative
magnitudes of the two marked joins or a conclusion at small scale.
