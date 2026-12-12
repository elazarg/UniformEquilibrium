# Two price tails on the same marked core pair

Use the roles and hypotheses of the [one-mark theorem](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md).
In particular $y=G^{-1}e_o\gg0$, $\det G>0$, and
$a=\sigma G_C^{-1}e_j\gg0$. Write $C=\{j,n,p\}$, and put
$Y=P_j(np)$, its actual centered passive price. **If also**
$-\sigma G^{-1}e_j\gg0$, every fixed choice of the other fifteen
passive prices, all 28 joins, and signed singleton levels leaves at
most a bounded interval of $Y$ for a counterexample. Both tails are
at the very same labeled price. On $Y=-\sigma M$, $M$ large, the
one-mark theorem even permits the whole observer row after the cutoff.

**Opposite side.** On $Y=\sigma M$ designate $-\sigma$ as the
sign of the full inverse column at $j$. Use the [signed all-scale
positive-column theorem](../revisit/POSITIVE_GRAND_REWARDS_AT_EVERY_SCALE.md#an-all-scale-test-with-several-coalition-sizes-and-both-signs)
with sole reference passive magnitude $U_{j,np}=M$, $t=1/M$.
All remaining data fixed, the passive remainder at the reference
coordinate is zero. Its participating remainder is $\sigma M+d_j(np)$
and is multiplied by $h_*=O(t)$ in the combined error. The prescribed
pair tolerance is $\delta/t$; the separate participating bound is
$\delta(1+t)^4/t^2$. All tests therefore hold eventually. This
produces a fully proper physical stationary equilibrium.

In fact both noncompact prices can move on part of this opposite side.
Write $X=P_o(C)$. Keep the fourteen other passive prices and all joins
fixed before $M$. There is $c=c(G,o,j)>0$ such that **every**
$X\le cM^2$ works for $Y=\sigma M$ sufficiently large. For $X\le0$
take both reference passive magnitudes $U_{j,np}=M$ and
$U_{o,C}=-X$, choosing $t>0$ by $Mt+(-X)t^2=1$. For $X>0$ use
$t=1/M$ and only the first reference coordinate. In the first case
the respective participating remainders are $O(1/t)$ and $O(1/t^2)$;
multiplication by $h_*=O(t)$ makes both errors strictly smaller than
the respective allowed orders $\delta/t$ and $\delta/t^2$. In the
second case the unmarked positive triple contributes at most
$c/t^2+O(1/t)$ against the latter tolerance, so a sufficiently small
$c$ works. The separate participating bounds and finite pair-joining
bounds hold uniformly. This extension gives no claim for arbitrarily
large positive $X/M^2$ on the opposite side.

**Which faces force this?** At the eligible inverse column of positive
determinant the minor cofactor sign is
$\sigma=\operatorname{sgn}(-G_{np}G_{pn})$ (its $j$ component).
Both core ratios must be strictly favorable on the literal face.
The full inverse sign is from the actual-matrix
[positive and negative column classifications](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
Across all strict magnitudes on the hard branch the test gives
the following original printed $(o,j)$ choices:
W1/01, W2/02, W3/20, W4/12, W7/02, W9/03, W10/02,
W11/02, W12/10, W13/13, W14/01, W17/21, W20/12.
For example W1 has forced positive inverse column 0 and forced
strictly negative inverse column 1, with positive minor column at 1;
W9 has all four columns positive and the minor column at 3 negative.
On a surviving tied face use the actual tied comparisons and its
strictly sign-definite full inverse columns. The counts for
zero, one, two and three ties are respectively 13, 32, 28, 7, out
of 21, 46, 39, 10. If the necessary singleton conditions fail,
existence follows already on every completion. These counts measure
the sign test, not completeness among possible two-tail proofs.

## Checked strict-chamber theorem

`finFour_two_price_tails_on_thirteen_singleton_classes` in
[FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)
proves the original signed payoff conclusion on the thirteen strict chambers listed above.
The chamber selects a permutation before all singleton magnitudes and higher prices.
Each base table then determines a finite cutoff for both signs of the same labeled
shift. The shift adds the same amount to the marked passive receipt and its matching
participant receipt, preserving the joining increment. The opposite tail keeps the
observer row fixed. Twelve chambers supply two positive full columns on a hypothetical
failure at the same singleton matrix. W1 supplies a negative full column at the marked
owner. The finite role check can use W11/13 as an alternative to W11/02.

The matrix theorem `finFour_two_tails_of_opposite_signed_columns` takes the actual
signed columns as input, including at tied matrices. The 67 tied chamber memberships
above and the growing observer-price estimates are mathematical results with a separate
scope from the checked strict-chamber theorem.

Reproduce from the repository root:

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from itertools import permutations
from SIGN_SELECTED_AXES import I,WITNESSES,matrix,canonical,boundary_faces,refined_sets,negative_axes
for z,faces in boundary_faces({canonical(matrix(w)) for w in WITNESSES}):
    accepted=0
    for face in faces:
        g=matrix(face)
        positive,_=refined_sets(face)
        negative,_=negative_axes(g,positive)
        for o,j in permutations(I,2):
            n,p=sorted(set(I)-{o,j})
            if o not in positive or g[n][j]*g[n][p]>=0 or g[p][j]*g[p][n]>=0:
                continue
            if j in (positive if g[n][p]*g[p][n]>0 else negative):
                accepted+=1
                break
    assert accepted==(13,32,28,7)[z]
PY
```

[Independent proof and count review](../feedback/GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR__BY_UNRESTRICTED_ENDGAME.md).

## A different W1 axis with a physical lower bound on stationary hazards

On the same printed W1 singleton matrix, take $o=0$, $j=3$ and the
marked price $Y=P_3(12)$. The minor inverse column is $(1,4,2)/7$;
the full inverse column is proportional with positive factor to
$(-1,0,3,1)$. Fix **arbitrary** joining increments and all fifteen
other passive prices. There exists $\eta>0$ such that for **every**
$Y\ge0$, every nonblank exact stationary equilibrium has some
hazard at least $\eta$. With positive own levels blank is excluded
as well. This is the opposite sign from the one-mark construction.

Otherwise take stationary equilibria with all odds vanishing and
pass to a common nonempty support $S$. A singleton donor has a
strictly hostile recipient. The recipient gains by quitting at once
for all sufficiently small odds, since the pair joining increment
is fixed, while waiting receives the donor's negative singleton.
All nonblank products with at least two owners have geometric rival
absorption. Divide the actual stationary contact equations for
$i\in S$ by the sum of odds, and let $v$ be the limiting normalized
vector restricted to $S$. All unmarked higher terms and all
$J_iW_i$ terms vanish in this normalization, since the joins are
fixed. The exceptional term can occur only for $\{1,2,3\}\subseteq S$.
Otherwise $G_{SS}v=0$ is impossible: every principal submatrix of
size at least two is nonsingular for this printed numeric matrix.
If the exceptional term occurs, its normalized coefficient
$Y u_1u_2/(\sum_i u_i)$ is bounded by row 3's equality and is
nonnegative. Along a subsequence it tends to $\lambda\ge0$ and
$v=-\lambda G_{SS}^{-1}e_3$. For $S=123$ this is nonpositive;
for full $S$ it has mixed signs unless zero. Neither can be the
nonnegative normalized vector of sum one. Thus no choice of a
different small-odds rate restores an exact stationary solution
along this entire opposite tail. The estimate leaves stationary
profiles away from blank and nonstationary equilibria open.
