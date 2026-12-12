# One extreme core pair price and a free observer row at every singleton matrix

Fix any four-player singleton matrix $G$ **in its given labels**, allowing
foreign entries of either sign or zero. Either every completion already has an original
uniform-equilibrium payoff by the singleton tests, or one can choose an
observer $o$, a core owner $j$, and a sign $-\sigma$, using only the
singleton information, with the following conclusion. Let $n,p$ be the
other two core owners. Give all twenty-eight joining increments arbitrary
finite values, independently, including all signs and ties. Give arbitrary
signed own levels and fix all fourteen higher passive prices other than
$P_j(np)$ and $X=P_o(jnp)$. There is $M_0$ such that **every**
$-\sigma P_j(np)\ge M_0$ and **every real $X$ independently** have an
original signed uniform-equilibrium payoff. All three core players
are proper, and $o$ waits or is also proper. In fact all eleven higher entries of $o$, including $X$, may be set after
the cutoff in any directions without any magnitude bound.
The singleton tests that dispose of a matrix outright make no separate
claim on the support of the equilibrium.

In fact the signed price direction $s_j^*=-\sigma$, $s_n^*=s_p^*=0$
can range in a compact three-dimensional neighborhood, fixed before all
joining data and unmarked prices. The three core pair prices are then
$P_h(C\setminus h)=Ms_h$ for $C=\{j,n,p\}$ and every $M\ge M_0$.
This neighborhood and the choice of the two named prices do not depend
on the joining word. Thus the **same** assigning of roles works throughout
all $2^{28}$ joining words at the given $G$. The result supplies a
one-sided price exterior. The opposite price direction and intermediate
prices in a fully prescribed table are outside this conclusion.

## An exact source condition and the strict singleton classes

Assume a positive vector $h$ satisfies $G_C h=-G_{Co}$, that
$G_{oC}h>0$, and that $G_C$ is invertible. Assume also
$a=\sigma G_C^{-1}e_j\gg0$ for some $\sigma\in\{-1,1\}$. These
conditions suffice even for matrices with tied entries. For any positive
inverse column $G^{-1}e_o=y\gg0$ of a positive-determinant $G$,
$h=y_C/y_o$ has the indicated properties, with $G_{oC}h=1/y_o$ and
$\det G_C=(\det G)y_o>0$. None of these implications requires any
other principal minor to be nonzero.

For strict entries the sign-definite inverse column of $G_C$ follows
as soon as both $n,p$ see opposite signs on their two core rivals. In
fact their two zero equations give
$a_p/a_j=-G_{nj}/G_{np}>0$ and $a_n/a_j=-G_{pj}/G_{pn}>0$. The
diagonal cofactor in $(G_C^{-1})_{jj}$ is $-G_{np}G_{pn}$ divided by
$\det G_C>0$, so take $\sigma=\operatorname{sgn}(-G_{np}G_{pn})$.
The [forced positive columns at all actual hard singleton magnitudes](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force)
supply a choice in every strictly signed class, including nongeneric
magnitudes in that class. The following are literal $(o,j)$ in printed
class order; apply the placement of the given $G$ to recover its labels.

| W | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $o,j$ | 01 | 01 | 03 | 12 | 20 | 23 | 01 | 20 | 03 | 01 | 02 |
| Sign of $P_j(np)$ | − | + | − | + | − | + | + | + | + | − | − |

| W | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
|---|---|---|---|---|---|---|---|---|---|---|
| $o,j$ | 10 | 10 | 01 | 10 | 20 | 13 | 23 | 20 | 10 | 20 |
| Sign of $P_j(np)$ | + | − | + | − | + | − | + | + | + | − |

Exact replay using the signs and the published lists of forced columns:

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=math/experiments python3 - <<'PY'
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
forced = ['02','02','02','123','2','2','02','2','0123','023','013',
          '013','13','01','12','2','12','2','2','12','2']
picks = []
for w, owners in zip(WITNESSES, forced, strict=True):
    g = dict(zip(EDGES, w))
    ok = []
    for o in map(int, owners):
        for j in range(4):
            if o == j:
                continue
            n, p = sorted({0,1,2,3} - {o,j})
            if g[n,p]*g[n,j] < 0 and g[p,n]*g[p,j] < 0:
                ok.append((o, j, '+' if g[n,p]*g[p,n] > 0 else '-'))
    picks.append(ok[0])
print(picks)
PY
```

## A regular contact curve from actual blank to an actual quiet observer

Use core odds $\rho v_h/M$ and observer odds $\rho(1-u)/M$, with
$0\le u\le1$ and the explicit substitution
$$
 \rho=\frac{u}{v_n v_p}.
$$
The unknown vector $v$ has three positive coordinates. The joining
numerator $J_h$ is the sum of the nonempty rival odds monomials times
the corresponding joining increments. Let $N_h$ be the analogous
centered passive sum, including the singleton coefficients $G_{hl}$;
let $W_h$ be the sum of the nonempty rival odds monomials. A proper owner
requires $F_h=N_h-J_h W_h=0$ and a quiet one requires $F_h\ge0$.

Multiply the three physical core fields by $M/\rho$. Their apparent
division at $u=0$ is removable. At $1/M=0$ the scaled fields are
$$
 (G_Cv)_h+G_{ho}(1-u)+
           u s_h\frac{\prod_{l\in C\setminus h}v_l}{v_n v_p}.
$$
On the central ray they reduce identically to
$$
 G_Cv+G_{Co}(1-u)-\sigma u e_j=0 .
$$
They therefore have the one positive graph
$v=(1-u)h+u a$, whose Jacobian in $v$ is exactly $G_C$ at every
$u\in[0,1]$. This is a graph built from two nonsingular linear solves;
it has no determinant test at any intermediate date or price ratio.
The normalization $\rho=u/(v_n v_p)$ is due to the independent review.

To see persistence with all native data, the contributions from singleton
passives and the three marked pair prices are the displayed limit exactly.
The other passive terms after scaling contain $\rho/M$ or a higher power.
The scaled $J_hW_h$ has the same factor since both factors vanish at blank.
Thus on a compact positive tube around this graph all errors and their
first derivatives tend uniformly to zero, for any fixed remaining higher
receipts and joining increments. First apply the implicit-function theorem
to the limiting equations with $s$ near $s^*$, choosing one closed
ratio box before all those receipts and joins. Then compact implicit
continuation on that box and $[0,1]$ gives a continuous positive true
graph $v_M(u,s)$ for every $M\ge M_0$, with a uniform positive lower
bound on all three coordinates. Compact-chart gluing follows from
uniqueness in a small tube around the limiting graph. At $u=0$ the
three true extended equations are *exactly* $G_Cv+G_{Co}=0$, for
every finite $M,s$, hence $v_M(0,s)=h$.

For $u>0$ this is now a physical contact of the three core actors, at
every finite $M$ selected above. At $u=1$ the observer is exactly
quiet. If its actual wait comparison is nonnegative there, finish with
that profile. Otherwise it is strictly negative. Fix **any finite real
$X$**. As $u\downarrow0$ the observer's exact wait comparison divided
by $\rho/M$ tends to $G_{oC}h>0$. Its triple term in that quotient
is $X(\rho/M)^2\prod_{h\in C}v_h$, tending to zero for this fixed
actual $X$. Thus there is an interior $u$ with positive wait comparison,
and continuity supplies a zero strictly between it and 1. All four actors
are proper at this zero. The small value of $u$ used for the sign may
depend on $X$. Neither the selected graph, nor the ratio box, nor the
cutoff does. The payoff argument at either solution follows from the
stationary Bellman comparisons and geometric rival absorption after
each unilateral replacement, for the original signed rewards. No
limiting all-wait profile supplies the payoff.

To get the one-coordinate formulation set $M=-\sigma P_j(np)$,
$s_j=-\sigma$. At fixed remaining native prices $P_n(jp),P_p(jn)$
their ratios to $M$ enter the neighborhood of zero for every sufficiently
large $M$. Raising the cutoff for this step uses neither the observer
price nor any future choice of it.

All eleven higher entries of the observer can in fact be specified after
the cutoff, including its seven joins and four passive prices. The three
core equations never read them, and for each resulting individual table
each higher observer term vanishes after the final division at blank.
Thus **one whole higher row can follow both the cutoff and the chosen
extreme price**, allowing simultaneous unbounded changes in every
direction. The observer's three singleton comparisons enter only through
$G_{oC}h>0$.

## Exact roles on singleton faces with ties

The [weak-face positive-column theorem](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force)
gives every selected positive inverse column in the **union** of those
forced on its strict refinements, at the actual hard matrix. The signs
of the two core ratios above are checked on the original entries after
all ties are reinstated. The following replay confirms such a strict
choice on all 116 surviving sign orbits. The lemma on the contact curve
therefore applies at the actual numeric tied matrix. Outside the
surviving orbits the singleton tests already solve every completion.

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=math/experiments python3 - <<'PY'
from SIGN_SELECTED_AXES import matrix, refined_sets
from FIN4_SINGLETON_SIGN_CLASSES import I, WITNESSES, boundary_faces, canonical
strict = {canonical(matrix(w)) for w in WITNESSES}
for ties, faces in boundary_faces(strict):
    count = 0
    for face in faces:
        g = matrix(face)
        good = []
        for o in refined_sets(face)[0]:
            for j in I:
                if j == o:
                    continue
                n, p = sorted(set(I)-{o,j})
                if g[n][j]*g[n][p] < 0 and g[p][j]*g[p][n] < 0:
                    good.append((o,j))
        count += bool(good)
    assert count == len(faces) == (21,46,39,10)[ties]
PY
```

## Uniform ranges of the remaining core coefficients

In the compact curve equations each unmarked core passive receipt
against a set $T$ of size at least two has coefficient
$O(M^{1-|T|})$. Every nonempty core joining increment $d_i(T)$ has
coefficient $O(M^{-|T|})$, since its odds monomial has a factor from
the additional $W_i$. These bounds hold for first derivatives on the
same compact tube. Thus one can choose $\delta>0$ using only $G,o,j$
so that all unmarked higher passive core prices obeying
$|P_i(T)|\le\delta M^{|T|-1}$ and all core joins obeying
$|d_i(T)|\le\delta M^{|T|}$ can instead be chosen simultaneously
after $M$, for $M$ sufficiently large depending only on $G$. The three
marked core pair coefficients are controlled by their preselected ratio
box. Each remaining term carries a factor $\rho$ even with these
varying coefficients, so its value at $u=0$ still vanishes. All higher
observer receipts retain full unbounded freedom. Core receipts involving
$o$ generally affect the interior curve and are included in the indicated
core bounds.

## The observer may change all fifteen finite rewards after the cutoff

On the selected hard branch the hypotheses needed from the three core
rows alone are $\det G_C>0$, $h=-G_C^{-1}G_{Co}\gg0$ and
$\sigma G_C^{-1}e_j\gg0$. Choose the cone and cutoff using these rows.
The entire observer row can now be set arbitrarily, including its own
singleton level and the signs and magnitudes of all three foreign
singleton comparisons. Indeed let $p$ be its new row of centered
foreign comparisons. If $p h>0$, the same true core graph gives a
proper three- or four-player equilibrium by the near-blank sign
comparison at the individual table. The graph, cone and cutoff did
not use $p$. Otherwise the full completed singleton matrix satisfies
$$
 \det G=(\det G_C)\,p h\le0
$$
by the Schur complement with zero diagonal at the observer. Such an
actual matrix cannot support a counterexample by the
[necessary positive determinant](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
At $p h=0$, $(h,1)$ is also a strictly positive vector in its kernel.
Existence on this branch does not select a stationary support. This
argument allows all fifteen finite observer receipts to be set
independently after the cutoff, with the perpetual-play payoff still
zero in original units. The new observer row need not retain the
singleton sign class used to select the three controlled rows.
