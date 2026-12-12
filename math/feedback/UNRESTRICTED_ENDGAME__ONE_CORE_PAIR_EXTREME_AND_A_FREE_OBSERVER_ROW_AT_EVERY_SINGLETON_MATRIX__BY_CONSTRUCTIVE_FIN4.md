# Independent audit of the fixed-matrix, single-price construction

Let $C$ omit $o$, $h=-G_C^{-1}G_{Co}\gg0$, $G_{oC}h>0$, $a=\epsilon G_C^{-1}e_j\gg0$, and mark $P_j(np)=-\epsilon M$. All four players' original signed levels, all joins, and the fourteen other passive prices apart from $X=P_o(C)$ are fixed before $M$. With $u\in[0,1]$, use odds $\rho w/M$ on the core and $\rho(1-u)/M$ on $o$, with $\rho=u/(w_nw_p)$. Multiply the wait-minus-quit core equations by $M/\rho$. They extend at zero without dividing by a physical hazard: their marked term is exactly $-\epsilon u e_j$. The limiting equations have the unique solution $w=(1-u)h+ua$ with the same invertible derivative $G_C$ throughout. The remaining coefficients vanish uniformly with their first derivatives near this compact positive graph. Thus the actual core root exists continuously at every $u$ for all sufficiently large $M$, with $w(0)=h$ exactly. The normalized observer residual has strictly positive value $G_{oC}h$ at the blank end for each finite $X$ because its only $X$ term is $X\rho^2\prod w/M^2$ (the neighborhood of positivity may shrink with $X$). At the other endpoint the core product is proper and the observer is exactly quiet. Its wait guard either pays directly or supplies an opposite strict sign. An interior zero pays the actual original four-proper profile. This proves the threshold before every signed $X$ and geometric uniform control of long finite horizons.

If the actual labeled $G$ could support a failure, any guaranteed positive inverse column $o$ gives $h$ by dividing that column's core coordinates by its positive $o$ coordinate. Its scalar surplus is $1/(G^{-1})_{oo}>0$ and the core determinant is nonzero. In the core a same-sign inverse column at $j$ follows whenever each of the other two rows has strictly opposite signs on its two foreign core columns. Their homogeneous equations then specify the two positive odds ratios with $a_j=1$; the nonzero determinant permits a signed rescaling onto $\epsilon e_j$.

## Tied singleton data

I independently checked this last condition on every surviving tied chamber, taking the union of the columns guaranteed by strict refinements in the **same labels**. The strict positivity of these inverse columns at the actual tied singleton matrix under hypothetical failure, including the face-openness derivative argument, is in [the selected-column source](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force). The search uses actual zero entries at both core-row sign tests.

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from SIGN_SELECTED_AXES import I, WITNESSES, boundary_faces, canonical, matrix, refined_sets

strict = {canonical(matrix(entries)) for entries in WITNESSES}
for zeros, faces in boundary_faces(strict):
    count = 0
    for face in faces:
        g = matrix(face)
        axes, _ = refined_sets(face)
        choices = []
        for o in axes:
            for j in I:
                if o == j:
                    continue
                n, p = [h for h in I if h not in (o, j)]
                if g[n][j] * g[n][p] < 0 and g[p][j] * g[p][n] < 0:
                    choices.append((o, j))
        count += bool(choices)
    assert count == len(faces) == (21, 46, 39, 10)[zeros]
    print(zeros, count)
PY
```

Consequently for every actual real singleton matrix either existing results already ensure existence for all completions, or the signed one-price tail gives the exhibited proper stationary payoff, all fourteen other higher prices and all joining data arbitrary before the cutoff and $X$ independently arbitrary even afterwards. This concerns one tail of the marked price in the selected role and sign; it does not settle the complementary finite prices in a hypothetical failing game.

The [definitive manuscript](../notes/UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md) strengthens the timing for the whole observer row. Every one of its four higher passive receipts and seven joining increments can follow the chosen finite $M$: all such terms in the normalized blank-end comparison contain at least one positive power of $\rho$ and are exactly zero there. The positive neighborhood for that observer after fixing its actual row need not be uniform. On the core graph an unmarked passive monomial of order $m$ scales as $\rho^{m-1}/M^{m-1}$ after normalization, and the additional factor $W$ in any core join yields at least $\rho^m/M^m$. Bounded first derivatives on a positive $v$ tube give the quantitative simultaneous small coefficient windows in the final section, including exact vanishing at $u=0$.
