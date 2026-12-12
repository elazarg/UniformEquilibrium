# One large core entry and independent one-sided prices

This is a finite original-payoff test. Fix the three core singleton rows, an observer $o$ with core $C$, and a nonempty set $I\subseteq C$. Suppose
$$
  \det G_C>0,\qquad h=-G_C^{-1}G_{Co}\gg0,\qquad
  b^i=\sigma_iG_C^{-1}e_i\gg0\quad(i\in I),
  \qquad \sigma_i\in\{-1,1\}.
$$
In every selected row orient its four higher passive receipts $P_i(T)$ in direction $-\sigma_i$ and its seven joining increments $d_i(T)$ in direction $+\sigma_i$. These eleven centered input coordinates are independently specified. Give their **opposite parts** arbitrary finite upper bounds. In every unselected core row fix arbitrary finite bounds on *both* parts of the eleven coordinates.

There is now a cutoff with the following order of choices.

* One or more selected entries *against core rivals alone* must be large on their oriented sides. In each selected row the four possible entries are its single passive receipt at the other two cores, or its join against either single remaining core or against both. The choice of which one is large may be made after the cutoff.
* All $11|I|$ oriented components may independently go to infinity on their prescribed sides, before or after selecting the large entry, with no relative-size requirements. They are **one-sided**, with the opposite parts bounded as above. Choosing $I=C$ gives 33 such components and twelve candidate large entries. Fixed size and sign choices not moving in this sector may be absorbed in the initial bounds.
* The entire fifteen finite observer rewards and the three original core own levels are **unrestricted in both directions** after these choices. Every resulting original game has a uniform-equilibrium payoff. When its actual observer singleton row $p$ has $ph>0$, it has a stationary equilibrium with three proper core players and a quiet or proper observer.

In particular a *single participating pair receipt* can drive the theorem with all passive prices fixed. This case holds at the actual large finite price, including when its change makes a prescribed participating reward very negative. The magnitude cutoff may depend on the core singleton rows and opposite-part bounds. It precedes both the unbounded favorable parts and the entire observer row. An unrestricted original table can be checked with the weighted inequality below.

## Exact physical normalization

Put core odds $r v_i$ and observer odds $r(1-u)$, with $u\in[0,1]$. Write $w=(v,1-u)$ in the corresponding labels, $w_T=\prod_{j\in T}w_j$ and $W_i=\sum_{\varnothing\ne T\subseteq[4]\setminus i}r^{|T|}w_T$. The stationary field divided by $r$ is
$$
 (G_Cv)_i+(1-u)G_{io}
 +\sum_{|T|\ge2}P_i(T)r^{|T|-1}w_T
 -\sum_{|T|\ge1}d_i(T)r^{|T|-1}w_T W_i.
$$
In each selected row define a nonnegative polynomial $C_i(r,v,u)$ by inserting $[-\sigma_i P_i(T)]_+$ into the first sum and $[\sigma_i d_i(T)]_+$ into the second sum and adding both. Thus the selected, oriented contribution to the actual field is **exactly** $-\sigma_i C_i$. A joining term includes the real $W_i$, even when it is against a singleton. Set $C_i=0$ in an unselected row. Denote all other higher terms in the scaled fields by $E$. Select $r\ge0$ uniquely by
$$
                         \sum_i C_i(r,v,u)=u .                \tag{1}
$$
At $u=0$ take $r=0$. On any compact box $0<l\le v_i\le L$, the polynomial is zero at $r=0$ and increases strictly to infinity because the large entry is against core rivals alone; in its joining case $W_i\ge rl$ even at $u=1$. This proves existence and uniqueness. Continuity of $r$ in $u,v$ follows by uniqueness and boundedness, without differentiability at $u=0$. Small $r$ is uniform in every additional favorable coefficient, even if different ones grow at arbitrarily disparate rates.

Here are explicit weighted bounds if desired. Let $D$ be the maximum over the four possible oriented large entries per selected row, using its positive oriented-part magnitude for a passive pair or singleton join, and the square root of that magnitude for a two-rival join. Let $B$ be the maximum of all oppositely oriented passive-part magnitudes raised to $1/(|T|-1)$ and oppositely oriented joining-part magnitudes raised to $1/|T|$, including the corresponding absolute magnitudes in every unselected row. Choose $l$ half the minimum coordinate among $h,b^i$, and $L$ twice the largest of one and their coordinates. On $[l,L]^3$ put
$$
 K_0=\max(1,l^{-2},l^{-3/2}),\qquad H=\max(1,L),\qquad
 A= H^3\big[4+7((1+H)^3-1)\big].
$$
At $r=K_0/D$ a maximizing passive pair or singleton join contributes at least $l^2K_0$, and a maximizing double-core join contributes at least $l^3K_0^2$. Hence $r\le K_0/D$. When $r,Br\le1$, each leftover passive term is bounded by $H^3(Br)^{|T|-1}$; the individual joining bound is $H^3((1+H)^3-1)(Br)^{|T|}$ since $W_i\le r((1+H)^3-1)$. Therefore $\|E\|_\infty\le ABr$. For example, the following supplied-table test suffices:
$$
 D\ \ge\ K_0(1+B)\max\left(1,\frac{2A\|G_C^{-1}\|_\infty}
 {\min(l,L/2)}\right).                                    \tag{2}
$$
Its right hand side uses **no** favorable coefficient or observer entry.

On this box and the unit interval take the continuous self-map with first three components
$$
                 (1-u)h+\sum_{i\in I} C_i b^i-G_C^{-1}E .
$$
The first terms are a convex combination by (1), with coordinate margins at least $\min(l,L/2)$ from the box boundary. The last term consumes at most half that margin by (2). As fourth component take $\operatorname{clip}_{[0,1]}(u+F_o/r)$, where $F_o$ is the exact observer wait-minus-quit field in odds form. Its quotient is continuous by polynomial cancellation even for $r=0$. These equations form one Brouwer map on a box for each *final* finite observer table. A fixed point has all three scaled core contacts exactly zero. At $u=0$ it must have $r=0$, $C_i=0$, $E=0$, $v=h$ and $F_o/r=ph$. Thus a positive $ph$ forbids this endpoint. At $u=1$ the fixed point requires $F_o/r\ge0$, exactly the quiet observer guard. At an interior fixed point it requires $F_o=0$ for a proper observer. The core odds are positive in both cases. Absorption remains geometric after deleting any single player's moves, yielding original signed equilibrium comparisons for sufficiently long horizons. If the chosen observer row has $ph\le0$, its completed singleton determinant is $(\det G_C)ph\le0$ and the [necessary positive determinant for failure](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) already gives an original payoff, without a support conclusion.

The [regular signed-simplex theorem](UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW.md) gives a differentiable limiting curve with all three core passive marks and earlier core data. Normalization (1) instead uses the *actual* mass of all favorable higher coefficients, so observer-containing core prices may grow without a ratio bound and participating pair prices may drive the conclusion. The earlier [W1 donor-support shell](GLOBAL_FIN4_ATTACK__A_BOUNDED_CORE_PRICE_RANGE_AT_EVERY_HARD_W1_MAGNITUDE.md) already covers the twelve favorable core drivers at W1 for its outward component signs. This proof also permits mixed orientations across core rows and a negative participating driver. At reversed W12 roles with core $013$, the passive directions are $(+,-,+)$ and joining directions $(-,+,-)$, including literal negative participating tails with all observer receipts free. The statement on all 33 one-sided coordinates applies at each of the 17 strict sign chambers in the regular simplex note. A single signed column always exists in a suitable placement at every surviving strict or tied hard singleton matrix, giving eleven one-sided coordinates and four possible drivers there. Matrices already solved by their singleton tests pay independently.

## Two tails of a literal participant reward

The following conclusions fix the actual singleton matrix and every higher coordinate other than the stated single participating pair receipt. Both tails then pay on the **same original reward line**, so all possible failures on the line are confined to a bounded interval. The coordinate, and the source of each tail, depend only on the singleton sign chamber and its placement, before any higher rewards or actual allowed singleton magnitudes. The finite endpoints may depend on all fixed transverse data, and the two proof branches need not leave the same observer free.

In the table $i,j$ select the native receipt of owner $i$ on coalition $\{i,j\}$ (with its passive counterpart fixed). A numeric certificate label $o$ in a tail column uses the theorem above, omitting $o$. Label F uses a sign-definite full inverse column at $i$. Label S uses the existing positive participating-price shell for the indicated donor. These are alternatives on fixed labels of the [published strict witnesses](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).

| W | $i,j$ | positive tail | negative tail |
|---|---|---|---|
| 1 | 3,1 | 0 | 2 |
| 2 | 1,3 | 2 | 0 |
| 3 | 3,1 | 0 | 2 |
| 4 | 0,1 | 2 | F |
| 5 | 1,3 | S | 2 |
| 7 | 1,3 | 2 | 0 |
| 8 | 0,3 | S | 2 |
| 9 | 0,1 | F | 3 |
| 10 | 1,3 | 0 | 2 |
| 11 | 0,1 | F | 3 |
| 12 | 0,1 | F | 3 |
| 13 | 0,2 | 1 | 3 |
| 14 | 2,3 | 0 | 1 |
| 15 | 3,0 | 1 | 2 |
| 16 | 0,3 | S | 2 |
| 17 | 3,0 | 1 | 2 |
| 19 | 0,3 | S | 2 |
| 20 | 0,3 | 2 | 1 |
| 21 | 1,3 | S | 2 |

For F, if $c=\epsilon G^{-1}e_i\gg0$ and $d_i(j)=\epsilon M$, put all four odds equal to $r v_k$ and normalize $Mv_j W_i=1$ on a compact positive box about $c$. The exact vector field divided by $r$ is $Gv-\epsilon e_i+E$, with $r=O(1/M)$ and $E=O(r)$ for the other fixed entries. Brouwer on $v\mapsto c-G^{-1}E$ gives an all-proper original equilibrium. This direct proof includes singletons among the rival sets of a marked joining increment. The source signs for F are the forced positive full columns and, for W4 row 0, the forced strictly negative column in the cited classification.

For S, donor $j$ is some recipient's *only* positive foreign singleton. Any probability vector $z$ with $Gz\ge0$ must have $z_j>0$: otherwise that recipient's row forces concentration on its own singleton, contrary to the negative entry in each hard column. Apply the [controlled-row donor-set shell](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#forcing-a-specified-joint-exit-using-the-two-controlled-rows) with all four rows controlled, one marked participating receipt and rival set $\{j\}$. It yields an actual original payoff for every sufficiently high finite receipt; no assertion merely about small regret as prices diverge is used.

For W6 and W18 take the two original participating pair entries of row 3 against donors 0 and 1. On a fixed line add the same real parameter to both entries, holding the other 58 rewards fixed. Its two tails pay at all allowed singleton magnitudes. On the negative side omit 2; row 3 has $\sigma_3=-1$ and its two marked entries are both core-only singleton joins. Equation (2) is uniform as both decrease, since neither appears among its opposite-part bounds once negative. On the positive side every $z\ge0$, $\sum z=1$, $Gz\ge0$ has at least one of $z_0,z_1$ positive: if both vanish, row 2 forces $z_3=0$ and row 0 rejects the resulting sole 2. The same shell with the two marked entries and singleton donor sets $\{0\},\{1\}$ gives an actual positive tail when **both** prices exceed its common threshold. This bounds the failure interval on a two-entry diagonal at these two chambers. These arguments alone do not give either single-entry positive tail at every W6/W18 magnitude.

To replay the 19 literal lines and the signs in the remaining two at the strict matrices:

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=math/experiments python3 - <<'PY'
from FIN4_SINGLETON_SIGN_CLASSES import I, WITNESSES
from SIGN_SELECTED_AXES import matrix
positive=['02','02','02','123','2','2','02','2','0123','023','013',
          '013','13','01','12','2','12','2','2','12','2']
negative={1:1,3:1,4:0,11:2,12:2}
choices=[(3,1,0,2),(1,3,2,0),(3,1,0,2),(0,1,2,'F'),(1,3,'S',2),None,
         (1,3,2,0),(0,3,'S',2),(0,1,'F',3),(1,3,0,2),(0,1,'F',3),
         (0,1,'F',3),(0,2,1,3),(2,3,0,1),(3,0,1,2),(0,3,'S',2),
         (3,0,1,2),None,(0,3,'S',2),(0,3,2,1),(1,3,'S',2)]
for n,(w,cols,choice) in enumerate(zip(WITNESSES,positive,choices,strict=True),1):
    g=matrix(w)
    def proper(i,j,o,sgn):
        if str(o) not in cols or o in (i,j): return False
        a,b=sorted(set(I)-{i,o})
        return (g[a][i]*g[a][b]<0 and g[b][i]*g[b][a]<0 and
                -sgn*g[a][b]*g[b][a]>0)
    if choice is None:
        assert all(proper(3,j,2,-1) for j in (0,1))
        assert g[2][3]<0 and g[0][2]<0
        continue
    i,j,plus,minus=choice
    for mark,sign in [(plus,1),(minus,-1)]:
        if mark=='F':
            assert str(i) in cols if sign==1 else negative[n]==i
        elif mark=='S':
            assert sign==1 and any([t for t in I if g[k][t]>0]==[j] for k in I)
        else:
            assert proper(i,j,mark,sign)
print('19 literal participating lines and two synchronized lines verified')
PY
```

For an arbitrary supplied failure, (2) must fail in **every** eligible role placement, evaluated with that placement's own opposite-part bounds; the full-coordinate lines separately confine one designated reward once all others are fixed. This leaves two kinds of unresolved game: one can stay at intermediate size on its calibrated fiber, or multiple adverse components in different rows may grow fast enough to defeat every relevant inequality (2). The union of results above does not confine all 44 higher rewards to one bounded region.

## A single literal participating-pair price at every singleton matrix

For **every** real four-player singleton matrix, including all its ties, one can select a single ordered pair $i\ne j$ from the singleton *sign pattern alone*. Fix the other 59 original finite receipts, including the singleton levels. As the single original participating receipt $r_i(\{i,j\})$ varies over $\mathbb R$, every sufficiently large positive value and every sufficiently large negative value yield an original signed uniform-equilibrium payoff. Any failure on this same supplied line must therefore lie in a bounded interval. Neither cutoff is uniform over arbitrary choices of the other 59 receipts. The positive and negative tails can use different strategies and targets.

The [original-matrix singleton reduction](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force) states that if some completion of this actual numerical matrix fails, then it is $R_0$ of homogeneous degree one, has positive determinant, and has the strict inverse columns selected on its indicated strict or tied face. Its proof recovers the strict forced-column signs at the actual matrix, including nongeneric matrices and on the actual tie face. Every hard strict column has a negative recipient, and each surviving strict or tied row has a genuinely negative foreign donor, as also checked below. Outside the surviving sign orbits all completions already pay. Thus no generically chosen pivot or simultaneous perturbation of the unspecified remaining receipts is needed for this statement.

There are two additional simple sign certificates for the preceding table. A **negative volunteer tail** for $i,j$ applies if both players outside $\{i,j\}$ strictly like singleton $j$. Fix a small hazard $q>0$ for sole volunteer $j$ so $q d_k(j)\le(1-q)G_{kj}$ for those two owners. The same inequality for $i$ holds for all sufficiently negative $d_i(j)$. The [solo volunteer with a hostile-donor continuation](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#completely-unrestricted-outside-rows-and-a-singleton-mixture-test) supplies an original finite-calendar uniform equilibrium: approximate the constant volunteer through a long prefix and punish its refusal using a diffuse hostile donor, which costs vanishing probability under all other unilateral replacements. The donor has a strict hostile foreign singleton in each application. A **positive donor-shell tail** applies whenever every nonempty support $S$ avoiding $j$ has a row with all its entries on $S$ nonpositive and at least one negative. No probability vector with that support can satisfy $Gz\ge0$, so the earlier donor-shell theorem applies with its true actual-payoff conclusion.

In W6 and W18 the single pair $(2,3)$ works before all singleton magnitudes by these criteria: outsiders 0 and 1 strictly like donor 3, the positive tail follows from the forced positive full inverse column 2, and donor 3 has a hostile singleton. This replaces the two synchronized entries if one wants a single literal line. More generally the following entire sign replay finds a sign-only choice in every one of the 116 actual residual sign orbits. It takes the first common signed certificate in each canonical label order. Simultaneous relabeling transports the selection to the supplied game. It uses the forced strict signs of the inverse columns from the cited actual-matrix proof.

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=math/experiments python3 - <<'PY'
from itertools import combinations
from FIN4_SINGLETON_SIGN_CLASSES import I, WITNESSES, canonical, boundary_faces
from SIGN_SELECTED_AXES import matrix, refined_sets, negative_axes
strict={canonical(matrix(w)) for w in WITNESSES}
for ties,faces in boundary_faces(strict):
    paid=0
    for face in faces:
        g=matrix(face)
        positive=refined_sets(face)[0]
        negative=negative_axes(g,positive)[0]
        plus,minus=set(),set()
        assert all(any(g[i][k]<0 for k in I) for i in I)
        for i in I:
            for j in set(I)-{i}:
                if i in positive: plus.add((i,j))
                if i in negative or all(g[k][j]>0 for k in set(I)-{i,j}):
                    minus.add((i,j))
                supports=(S for n in (1,2,3) for S in combinations(set(I)-{j},n))
                if all(any(max(g[k][a] for a in S)<=0 and
                           min(g[k][a] for a in S)<0 for k in I) for S in supports):
                    plus.add((i,j))
        for o in positive:
            for i in set(I)-{o}:
                n,p=sorted(set(I)-{o,i})
                if g[n][i]*g[n][p]<0 and g[p][i]*g[p][n]<0:
                    which=minus if g[n][p]*g[p][n]>0 else plus
                    which.update(((i,n),(i,p)))
        selected=sorted(plus & minus)
        assert selected
        paid+=1
    assert paid==(21,46,39,10)[ties]
    print(ties,paid)
PY
```

### A separate positive-tail theorem for each strict recipient

There is also a positive-tail result for **each** recipient $i$ at every strict hard numerical matrix, giving at least two donors selected from the actual singleton magnitudes before any higher entries. It does not require a sign-definite full inverse column in that row. Consider the complementarity map $v\mapsto\min(v,Gv-e_i)$ componentwise on $\mathbb R^4$. Its zero set is bounded and its total degree is one, by homogeneous $R_0$, degree one and the bounded-target homotopy. Every solution has $v_i>0$: otherwise it would be a nonzero homogeneous complementary vector. A sole $i$ cannot satisfy its target since $G_{ii}=0$, and a two-row support with another owner $k$ would require $G_{ki}v_i=0$. Thus there are at least two other proper donor coordinates. Every triple containing $i$ gives at most one candidate, since the diagonal $i$ cofactor of its active block is $-G_{ab}G_{ba}\ne0$. If that block is singular the active system with target $e_i$ is inconsistent. Invertibility gives at most one candidate of full support. Finiteness and additivity of degree supply an isolated solution $v^*$ of nonzero local degree.

Choose any two distinct donors $j,k$ in its positive support other than $i$. Both participating pair receipts of $i$ against those donors can increase arbitrarily from a fixed baseline, with only their maximum required to be sufficiently large. In a small ball about $v^*$ normalize the common radial scale by
$$
                     (M_j v_j+M_k v_k)W_i(rv)=1
$$
where $M_j,M_k\ge0$ are the respective added increments. This defines a small positive continuous $r=O(1/\max M)$ even on the full Euclidean ball when some *other* coordinate of $v$ is slightly negative: the derivative at zero of $W_i(rv)$ is $\sum_{a\ne i}v_a>0$ uniformly there. The normalized physical minimum map is $\min(v,Gv-e_i+O(r))$, uniformly close on the boundary of this isolating ball. Its nonzero local degree gives a zero inside. There $v\ge0$ and the true stationary guards hold, with at least $i,j,k$ proper, giving an original equilibrium by geometric absorption. The argument is a localized instance of the project's [complementary-degree construction at finite individual prices](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md). It applies to both large coordinates simultaneously as well as either one alone.

For an alternative sign/ratio check at W6 and W18 apply this construction at row 3. Every target solution has $v_2,v_3>0$ and some $v_j>0$ for $j=0,1$. At W18 necessarily $v_0>0$, for otherwise row 1 binds while both its active receipts from 2,3 are positive. At W6 take $j$ minimizing $G_{j3}/|G_{j2}|$ among 0,1. If $j$ were absent the other owner $k$ would bind, giving $v_3/v_2=|G_{k2}|/G_{k3}$. Row $j$ would then have strictly negative $G_{jk}v_k$ plus a nonpositive multiple of $v_2$, a contradiction. At a ratio tie both donors are positive. This yields the positive literal $d_3(j)$ tail and its opposite negative tail by the omitted-2 argument. The direct $(2,3)$ volunteer/full-column selection above is independent even of the W6 singleton ratios.
