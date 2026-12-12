# Review of the normalized physical core fields

The [one-sided core theorem](../notes/UNRESTRICTED_ENDGAME__ONE_LARGE_CORE_ENTRY_AND_INDEPENDENT_ONE_SIDED_PRICES.md) passes independent mathematical review through the original signed payoff and weighted test (2).

In odds coordinates the passive contribution on a set of size \(k\) to the field divided by \(r\) is \(P r^{k-1}w_T\). A joining term has the opposite sign and carries the additional nonempty rival sum \(W_i\). Thus its order is \(r^k\), also at singleton joins. At the quiet-observer boundary a core-only driver retains its product of positive core components, and every selected core row has a positive core rival term in \(W_i\). Either driver makes the normalizing polynomial strictly increasing from zero to infinity for all \(u\). The same finite driver bounds \(r\) uniformly across all further favorable perturbations. Continuity at zero follows from this monotonicity and uniqueness on the compact box, with \(r=0\) the only zero of the polynomial. No differentiable normalization is needed.

The claimed lower bounds at \(r=K_0/D\) have factors \(l^2\) for a passive pair or singleton join and \(l^3\) for a pair join. For \(r,Br\le1\), each leftover term is bounded by its printed constant times \(Br\), since \(W_i\le r((1+H)^3-1)\). There are four possible higher passive terms and seven joining terms per row. The convex combination belongs to the inner part of the box by the very same normalization. The error consumes at most half its available coordinate margin, with the matrix infinity norm understood as the induced max-row-sum norm.

At \(u=0\) the fixed core vector must equal \(h\); the exact observer field divided by \(r\) then equals \(ph\) by polynomial cancellation. At \(u=1\) clipping allows precisely the nonnegative wait-minus-quit sign. Interior fixed points solve all four physical contacts. All three core actors remain proper whenever \(ph>0\), giving geometric absorption after every unilateral deletion. For \(ph\le0\) the determinant conclusion has the stated same-matrix scope. The fifteen observer entries may follow every core choice. The opposite-part bounds, and both signs in the nonselected core rows, precede the cutoff. The class-by-class participant-line census is outside this review.

## Both tails of one actual participating pair on every surviving face

I independently replayed the sign pairing on the 21 strict and 95 tied singleton orbits. No forced *negative full* inverse column is needed in this replay. The four positive tests below use the actual matrix on the hypothetical failure branch. A sign-forced positive full column can be obtained from a strict refinement via the actual-matrix cofactor/positive-column result. A selected observer and two strict opposite comparisons in each of the other two core rows give a signed core column on the literal minor. The cofactor sign is minus the product of the two cross entries. A donor present in every support of a nonnegative simplex vector with \(Gz\ge0\) meets the positive participating-reward shell test. The code checks the sufficient condition that every nonempty putative competing support forces a strictly negative row by its signs alone.

For the negative volunteer test, if the other two recipients strictly favor donor \(j\), choose a small fixed solo hazard for \(j\) paying their two immediate comparisons \(q(G_{hj}+d_h(j))\le G_{hj}\). Then a sufficiently negative participating receipt in row \(i\) pays the third comparison with the very same \(q\). After a sufficiently late cutoff punish a refusal by \(j\) via a small geometric hazard of a singleton donor strictly hostile in row \(j\). Its literal Never then absorbs on that hostile singleton and its immediate entering premium costs at most the small hazard times the fixed entering receipt. This controls signed own levels, including a negative own level for the volunteer. For other recipients the cutoff error vanishes geometrically in the initial solo hazard. The four raw singleton rows of a potentially failing matrix all have a strictly negative foreign entry; if none of its completions fails, an arbitrary pair already suffices.

Independent replay, from the repository root:

~~~sh
PYTHONPATH=math/experiments python3 - <<'PY'
from itertools import combinations, permutations
from SIGN_SELECTED_AXES import I, WITNESSES, boundary_faces, canonical, matrix, refined_sets
faces = boundary_faces({canonical(matrix(w)) for w in WITNESSES})
for ties, representatives in faces:
    answers = 0
    for face in representatives:
        g = matrix(face)
        pos, _ = refined_sets(face)
        def donor(j):
            rivals = set(I) - {j}
            for size in (1, 2, 3):
                for support in combinations(rivals, size):
                    if not any(max(g[i][k] for k in support) <= 0
                               and min(g[i][k] for k in support) < 0 for i in I):
                        return False
            return True
        def paid(i, j):
            plus = i in pos or donor(j)
            minus = all(g[k][j] > 0 for k in set(I) - {i,j})
            for o in pos - {i,j}:
                n,p = set(I) - {o,i}
                if g[n][i]*g[n][p] < 0 and g[p][i]*g[p][n] < 0:
                    if g[n][p]*g[p][n] > 0:
                        minus = True
                    else:
                        plus = True
            return plus and minus
        answers += any(paid(i,j) for i,j in permutations(I,2))
    assert answers == len(representatives) == (21,46,39,10)[ties]
PY
~~~

A singleton pattern which could admit any failure has only hard strict refinements, by openness of failure under original monetary perturbations and generic approximation preserving a chosen strict refinement. The enumeration takes precisely the ternary orbits with that property; singular matrices additionally have the nonpositive determinant payoff fallback. Thus each original singleton sign pattern selects a labeled price before any magnitudes. The two thresholds on the selected participating receipt follow at the same literal singleton matrix with the other 59 original receipts fixed. The finite middle remains open in general.
