# The entire signed core-price simplex with a free observer row

Fix the three core singleton rows in a four-player signed quitting game, with core $C$ and observer $o$. Entries below are centered by the recipient's own singleton receipt. Write $G_C$ for the core block and $g=G_{Co}$. Assume
$$
 \det G_C>0,\qquad h=-G_C^{-1}g\gg0,\qquad
 b^i=\sigma_iG_C^{-1}e_i\gg0\quad(i\in C)
$$
for signs $\sigma_i\in\{+1,-1\}$. The choice of the closed simplex
$$
 \Delta=\{s_i=-\sigma_i a_i:\ a_i\ge0,\ \sum_{i\in C}a_i=1\}
$$
and of a fixed open neighborhood of it in $\mathbb R^3$ depend only on these core singleton rows. Preassign arbitrary finite values to the 21 core joining increments and nine higher core passive receipts involving $o$, of every sign. There is a finite $M_0$ after which, for **every** $M\ge M_0$ and every $s$ in that neighborhood, setting the three remaining core passive prices $P_i(C\setminus\{i\})=Ms_i$ gives an original signed uniform-equilibrium payoff. The **entire fifteen finite rewards of the observer may be set arbitrarily after all these choices**, including its own level and singleton comparisons. The core own levels are arbitrary as well. The direction set precedes all joining magnitudes; the cutoff generally depends on the core magnitudes. The closed simplex includes its edges and axes.

Let $p=G_{oC}$ be the eventual observer singleton row. For $ph>0$ the proof constructs a stationary product with all three core players proper and $o$ quiet or proper at the original table. When $ph\le0$, the actual completed matrix has $\det G=(\det G_C)ph\le0$, so the existing necessary positive determinant for failure gives an original payoff without the specified support. See the [actual determinant condition](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) and the [single-mark free-row proof](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md#the-observer-may-change-all-fifteen-finite-rewards-after-the-cutoff).

## One regular graph for every face and vertex

Prescribe core odds $\rho v_i/M$, and observer odds $\rho(1-u)/M$, for $0\le u\le1$, with
$$
                   \rho=\frac{u}{\prod_{i\in C}v_i}.
$$
The unknown $v$ lies in the positive orthant. Against stationary rivals, write $N_i$ for the unnormalized passive numerator, $J_i$ for the joining-increment numerator, and $W_i$ for the sum of all nonempty rival odds monomials. The actual stationary contact is $F_i=N_i-J_iW_i=0$. The three scaled core fields $MF_i/\rho$ have removable factors at $u=0$. At $1/M=0$ they are
$$
       G_Cv+(1-u)g+u\,(s_i/v_i)_{i\in C}.
$$
Indeed the marked pair contribution after scaling is $s_i\rho\prod_{j\ne i}v_j=us_i/v_i$. Premultiplication by $G_C^{-1}$ therefore gives the fixed equations
$$
          v=(1-u)h+uA(1/v),\qquad A=-G_C^{-1}\operatorname{diag}(s).
                                                               \tag{1}
$$
Here $1/v$ is componentwise. On $\Delta$, column $i$ of $A$ is $a_i b^i$, with $b^i\gg0$ even when its coefficient vanishes.

Every positive solution lies in one compact subset of the open orthant uniformly over $u,s$. Indeed the right side is a positive linear combination of the four fixed strictly positive vectors $h,b^i$. All coordinate ratios of $v$ lie in one fixed compact positive interval. If one coordinate diverged, all would diverge and the right side would stay bounded. If one vanished, all would vanish. The term $(1-u)h$ then forces $u\to1$, but some $a_i\ge1/3$ makes the right side diverge. These sequential arguments give simultaneous upper and positive lower bounds.

For fixed $u,s$ differentiate the logarithm of the right side of (1) in the coordinates $\log v$. The derivative is $-B$, where
$$
             B_{ij}=\frac{u A_{ij}/v_j}{(1-u)h_i+u\sum_k A_{ik}/v_k}.
$$
For $u<1$ the row sums are strictly less than one. At $u=1$ every row sums to one, and has strictly positive entries precisely in the common nonempty set $J=\{i:a_i>0\}$. Thus $I+B$ is nonsingular: if $Bw=-w$ for real $w\ne0$, at a coordinate with maximum absolute value all entries of $w$ in $J$ must achieve the opposite extremum. Applying the equality in a row belonging to $J$ contradicts its positive diagonal. The same proof works for the average of these matrices along the line segment between any two log vectors with $u,s$ fixed. Integrating the difference of the log versions of (1) along that segment proves uniqueness. Starting at $u=0$ with $v=h$, the implicit function theorem gives openness of the solution set along $[0,1]$; the compactness just proved gives closedness. Hence (1) has a unique positive solution for each $(u,s)$, including the axes at $u=1$. Its graph is compact and regular and varies continuously jointly, by uniqueness and compactness.

The original scaled fields on a compact positive neighborhood of this graph are smooth in $v,u,s,1/M$, including at $u=0$. The remaining core terms after removal of $\rho/M$ have size and first $v$-derivative $O(1/M)$ for the fixed unmarked data. Compact implicit continuation gives one close positive solution graph for all $u$, all directions of $\Delta$, and all sufficiently large $M$. For clarity on the order of choices, first extend (1) itself regularly to a common closed neighborhood of $[0,1]\times\Delta$ in parameter space. A finite cover by implicit neighborhoods and local uniqueness along the compact graph glue the close branches on overlaps; equivalently uniform inversion of the field at the reference solution gives a uniform contraction radius. Only then supply the other core coefficients and take the scaled physical perturbation small on that neighborhood. This yields the announced open tube, including small changes of signs across zero price coordinates. At $u=0$ the physical graph still has $v=h$ exactly, since every unmarked term has another factor of $\rho$.

## Returning to the actual observer and signed horizons

For any completed observer row with $ph>0$, evaluate its physical wait-minus-quit field $F_o$ along this graph. At small positive $u$, $(M/\rho)F_o\to ph>0$ at fixed finite $M$ and fixed finite observer data, however large. If $F_o(1)\ge0$, use the actual positive core odds at the quiet end. Otherwise a positive $u<1$ has $F_o=0$ and all four odds are positive and finite. The core contacts are exact along the whole graph. Against stationary rivals a player can obtain precisely the larger of its immediate-Quit expectation and its passive mean conditional on rival absorption by an arbitrary stopping rule. All three core players are proper, so after deleting any single player's moves the others absorb geometrically, giving original signed uniform comparisons and one fixed target at each table. The proof needs no uniform horizon bound over subsequently unbounded observer prices.

As in the [weighted perturbation bounds](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md#uniform-ranges-of-the-remaining-core-coefficients), one may instead allow all unmarked core passive prices indexed by $T$ to have size $\delta M^{|T|-1}$ and all joining increments $\delta M^{|T|}$, for some sufficiently small $\delta>0$ fixed from the core singleton rows. Their scaled coefficients and first derivatives are then small on the same compact graph. The three marked coefficients use the simplex tube. This alternative still places no bound at all on the observer's fifteen rewards.

## Actual hard singleton chambers

At an actual matrix with positive inverse column $o$ and positive determinant, the scalar minor has $\det G_C>0$ and $h\gg0$. If each of its three rows has opposite signs on its two core rivals, then all three inverse columns have the sign required: in column $G_C^{-1}e_i$ the two homogeneous equations give positive ratios, and the diagonal sign is that of the cofactor $-G_{np}G_{pn}$. These conditions use strict entries only *within* the chosen core block. The existing actual-matrix theorem gives the necessary positive column on the tied faces as well.

Of the 21 strict hard chambers, this covers W1, W2, W3, W4, W5, W7, W8, W10, W12, W13, W14, W15, W16, W17, W19, W20 and W21 at every potentially failing numerical matrix. There are respectively 30/46, 18/39 and 3/10 eligible surviving tied orbits with one, two and three zero foreign comparisons. To replay the signs at the tied matrices and their forced column labels:

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=math/experiments python3 - <<'PY'
from SIGN_SELECTED_AXES import matrix, refined_sets
from FIN4_SINGLETON_SIGN_CLASSES import I, WITNESSES, boundary_faces, canonical
strict = {canonical(matrix(w)) for w in WITNESSES}
for ties, faces in boundary_faces(strict):
    good = 0
    for face in faces:
        g = matrix(face)
        for o in refined_sets(face)[0]:
            C = set(I) - {o}
            if all(g[i][j]*g[i][k] < 0 for i in C for j,k in [sorted(C-{i})]):
                good += 1
                break
    assert good == (17,30,18,3)[ties]
    print(ties, good, len(faces))
PY
```

On the reversed W12 core $013$ the price signs are $(+,-,+)$; on the natural W1 and W15 cyclic cores they are all negative. The [W12 closed-simplex quiet-actor proof](WHOLE_WORD_RETURN__AN_INTERIOR_SECURITY_THRESHOLD_IN_A_HARD_W12_WORD.md) uses a reciprocal-odds convexity inequality on the fixed observer row and gives a quiet observer at every direction there. The present continuation allows its entire row after the cutoff and may use a proper observer. The previous one-mark theorem gives an open neighborhood of an individual axis; the present simplex compactly fills all directions and their seams. No claim is made for the opposite simplex or arbitrary intermediate price magnitude.
