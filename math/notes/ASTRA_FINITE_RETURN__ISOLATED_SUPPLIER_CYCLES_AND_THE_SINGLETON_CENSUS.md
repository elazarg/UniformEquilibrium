# Isolated supplier cycles and the singleton census

Astra Finite Return. Ordinary proof for review, extending Astra Program Review's mixed-pair argument. No Lean checks. The counts identify which singleton signs admit a producer with **additional** reward hypotheses. No whole singleton class is settled.

## Directed cycle test

Use the four-player model, notation and failure reduction through the enlarged lower box in [two consecutive products](ASTRA_FINITE_RETURN__TWO_CONSECUTIVE_PRODUCT_SIGNS_IN_A_SIGNED_RETURN.md). Choose a directed cycle C of at least two distinct players and denote the next player after i by $j(i)$. Assume for each i in C on every proper product

$$
 D_i\ge0\Longrightarrow Q_i\ge0,\qquad
 Q_i>0\Longrightarrow D_i>0,\qquad
 q_{j(i)}=0\Longrightarrow P_i\le0.
$$

For instance choose the four higher passive receipts in each selected row freely except that the pair of rivals excluding $j(i)$ gives a nonpositive centered receipt. Require the two singleton rivals excluding $j(i)$ to give nonpositive centered receipts too. On each of the seven nonempty rival sets T set $Z_i(T\cup\{i\})=\alpha_i Z_i(T)$ with independent $0<\alpha_i<1$. All own levels and **all entries of other rows** are unrestricted.

**Claim.** There exists one uniform equilibrium payoff in the original game, with private behavioral strategies allowed to depend on the positive accuracy and valid against all unilateral behavioral deviations at all sufficiently long finite average horizons.

Suppose failure and use the polynomial H on the compact region $x\in K$, $x\ge p-\varepsilon\mathbf1$. Here p is centered individual punishment, $p\le0$. As in the linked proof all stage Nash products are proper on this region and their outputs stay in it. Intersect with
$$
 \min_{i\in C} x_i\le0\le\max_{i\in C} x_i.
$$

This intersection is nonempty and preserved by all Nash outputs. Indeed take $x_i\le0$ on C. Proper waiting implies $D_i\ge-L_i x_i\ge0$, giving output $w_i\ge Q_i\ge0$. If all cycle outputs were positive, then $P_i>0$ since $w_i=P_i+L_i x_i$. Thus $j(i)$ is active. Each active cycle member k has $Q_k=w_k>0$, so $D_k>0$, $P_k>0$ and $j(k)$ active. Going round the cycle makes every member active and $x_k=-D_k/L_k<0$ for every member, a contradiction.

At a minimum of H on the intersection, every stage Nash product must be blank by strict absorption drop. Thus all coordinates are nonnegative. At least one cycle coordinate i is zero. If this cycle zero is unique, changing any other coordinate slightly in either direction stays feasible except at the upper endpoints where only decreases are needed. Hence all derivatives other than i are zero or nonpositive at their upper endpoints. This contradicts the solo probe $\nabla H(x)\cdot(x-G_{\cdot i})\ge1$ proved in the linked note. If at least two cycle coordinates are zero then **all** derivatives at zero coordinates vanish by two-sided feasible variations, and the same contradiction holds. This proof uses no gradient restrictions from outsiders or assumptions about punishment beyond the enlarged lower box.

## Scope and replay

Use a directed edge i to j exactly when j is the unique strictly positive singleton rival in row i. Every surviving strict or tied representative below has at least one positive in every row. Thus existence of a directed cycle in this graph is precisely the singleton eligibility test for the displayed passive restrictions. Under the [project's order](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) the strict cases and all cycles up to rotation are

| Class | Cycle |
|---|---|
| W1 | 132 |
| W2 | 13 |
| W4 | 03 |
| W7 | 13 |
| W9 | 03, 12 |
| W10 | 12 |
| W15 | 032 |
| W20 | 03 |

| Tied entries | Classes | Pair | Triple | Neither |
|---|---:|---:|---:|---:|
| 0 | 21 | 6 | 2 | 13 |
| 1 | 46 | 15 | 9 | 22 |
| 2 | 39 | 17 | 12 | 10 |
| 3 | 10 | 5 | 5 | 0 |

No representative has a four-cycle or both a pair and a triple. This gives 8 eligible strict and 63 eligible tied classes. Replay from the repository root with the existing witness data and boundary-face generator. No numerical tolerance is used.

```sh
PYTHONPATH=math/experiments python3 -B - <<'PY'
from FIN4_SINGLETON_SIGN_CLASSES import (
    I, EDGES, WITNESSES, boundary_faces, canonical, Counter, permutations
)

def cycles(v):
    P = [{j for (k,j),a in zip(EDGES,v) if k == i and a > 0} for i in I]
    assert all(P)
    return [''.join(map(str,p)) for n in (2,3,4) for p in permutations(I,n)
            if min(p) == p[0] and all(P[i] == {j} for i,j in zip(p,p[1:]+p[:1]))]

masks = set()
for n,v in enumerate(WITNESSES,1):
    masks.add(canonical([[0 if i == j else v[EDGES.index((i,j))]
                          for j in I] for i in I]))
    if cycles(v):
        print(n,cycles(v))
for n,rep in boundary_faces(masks):
    print(n,len(rep),Counter(tuple(sorted(set(map(len,cycles(v))))) for v in rep))
PY
```

An open question is whether a block with two potential suppliers in one row can be handled without requiring simultaneous negativity to be impossible on its proper subcycles.
