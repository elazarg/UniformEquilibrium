# Four small positive returns and the W14 exception

The small-hazard test for an entirely blank Nash correspondence near a positive direction succeeds on exactly seventeen of the twenty-one **printed** singleton matrices. Changing magnitudes within three of the four remaining sign patterns makes it succeed there as well. W14 alone prevents this particular obstruction at every magnitude: a fixed pair works at every sufficiently small positive core price, for all zero-participation completions. The larger-price obstruction on every hard matrix, including W14, remains in force. The local statements are ordinary mathematics and give no whole-class existence proof. [Small-hazard test, positive physical prices, and large-price obstruction](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md)

## A positive pair or triple at four printed matrices

Give every participating owner centered reward zero. Write $G_{ij}=Z_i(j)$ on singletons, with zero diagonal. At a positive continuation $u$, the original Wait-minus-Quit vector on a proposed head with stopping odds $y_i$ has signs equal to those of

$$u_i+(Gy)_i+\sum_{|T|\ge2,\ i\notin T} Z_i(T)\prod_{j\in T}y_j.$$

All entries with at least two rivals are arbitrary finite passive rewards. At $u=hv+O(h^2)$ for a fixed $v\gg0$, a strictly complementary solution of $x\perp v+Gx\ge0$, $x\ge0$, with nonempty active set $S$ and invertible $G_{SS}$, gives a nonblank original Nash head at all sufficiently small positive $h$. Indeed solve the active polynomial equations for their odds as a function of $u$ at zero using $G_{SS}$. For this continuation the solution is $y_S=h x_S+O(h^2)$ and all outside coordinates have strictly positive Wait advantages. No uniformity over unbounded passive rewards or tangential directions on the boundary is needed.

For the four matrices below the nonzero strict solution exists for **every** $v\gg0$, even without requiring $G^{-1}v\gg0$.

* On W9 choose $a$ with the lesser $v$ in $\{0,3\}$ and $b$ with the lesser $v$ in $\{1,2\}$. Every crossed singleton comparison is $-1$, and within each named pair it is strictly positive. Put $x_a=v_b,x_b=v_a$. At the unused mate of $a$ the slack is at least $v_{\mathrm{mate}}-v_a$ plus its strictly positive receipt from $a$. The unused mate of $b$ works identically.
* On W10 choose $02$ when $v_2\le v_1$, with $x_0=v_2,x_2=v_0$. The remaining slacks are $2v_0+v_1-v_2$ and $v_0+v_2+v_3$. Otherwise choose $123$ with $(x_1,x_2,x_3)=((v_2-v_1)/2+v_3, v_2-v_1+v_3,2v_2-v_1+2v_3)$. All are positive and the quiet slack is $v_0-3v_1/2+9v_2/2+4v_3>0$. The determinant of the active triple is $2$.
* On W14 choose $01$, with $x_0=v_1,x_1=v_0$. Both outsiders receive strictly positive singleton entries from both movers, so both slacks are positive.
* On W20 choose $01$ if $v_0\le v_3$, with $x_0=v_1/2,x_1=v_0$. The outside slacks are $v_2+v_0+v_1/2$ and $v_3-v_0+v_1$. If $v_0>v_3$ choose $23$ with $x_2=v_3,x_3=v_2/2$. The outside slacks are $v_0+3v_2/2-v_3$ and $v_1+v_2/2+v_3$.

All chosen pairs consist of reciprocally negative singleton entries, hence their active matrices are invertible. The other seventeen printed matrices have strict rational certificates for the opposite assertion at suitable positive directions. [Printed singleton arrays](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

## Changing magnitudes in the three other classes

Here are three hard singleton matrices, in the respective printed labels, with positive test directions. Determinants of the four principal triples are in lexicographic order. For each of the eleven supports of sizes two through four set $x_S=-G_{SS}^{-1}v_S$ and let $c_S$ be the least active coordinate or outside slack $v_k+G_{kS}x_S$. Only the displayed strict rejection maximum and positive inverse-direction minimum are needed.

| Class | Rows of $G$ | $v$ | Triple determinants | $\det G$ | $\min_i (G^{-1}v)_i$ | $\max_S c_S$ |
| --- | --- | --- | --- | --- | --- | --- |
| W9 | $(0,-3,-6,7);(-3,0,8,-1);(-2,7,0,-5);(7,-4,-1,0)$ | $(76,29,87,33)$ | $(174,105,224,167)$ | 742 | $25653/742$ | $-1/224$ |
| W10 | $(0,-1,-1,8);(-5,0,7,-6);(-1,2,0,-8);(6,-4,3,0)$ | $(1,2,2,1)$ | $(17,196,24,188)$ | 42 | $89/14$ | $-3/196$ |
| W20 | $(0,-6,-8,7);(-4,0,7,8);(2,2,0,-6);(1,-4,-3,0)$ | $(4,1,1,2)$ | $(-20,64,6,120)$ | 86 | $39/86$ | $-1/8$ |

The complete lists of $c_S$, in increasing size and lexicographic order, are

$$\begin{array}{r|rrrrrr|rrrr|r}
9&-2/3&-1/6&-76/7&-87/7&-1/4&-1/5&-1/87&-2/35&-1/224&-1/167&-61681/742\\
10&-3/5&-1&-1/6&-1&-1/6&-11/6&-1/17&-3/196&-10/3&-1/47&-236/7\\
20&-5/12&-1/2&-2&-1/2&-1/8&-1/6&-143/10&-5/32&-1/2&-11/15&-431/43.
\end{array}$$

These entries follow by finite rational elimination. Each matrix has a negative entry in every column, nonsingular principal blocks of sizes at least two, positive determinant and a strictly positive inverse column 0. The regular-axis degree test `actual_axis` and the continuous-triangle test `has_triangle` from the printed census give respectively True and False for each. There is no opposite-sign directed four-cycle in these three sign patterns. Thus the homogeneous index and path hypotheses for the actual fixed-singleton zero-participation completion hold. The same small-hazard construction now applies, and its strict tests persist on neighborhoods of the matrices. [Degree and path criteria](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Fixed-magnitude nonstationarity and collision construction](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md)

## W14 uniformly near the two core coordinates

On an arbitrary matrix with W14 signs, pair $01$ remains mutually negative and both outsiders still receive positive singleton rewards from both members. At every positive continuation use $y_0=u_1/(-G_{10})$ and $y_1=u_0/(-G_{01})$. The only quiet expressions are

$$u_k+G_{k0}y_0+G_{k1}y_1+Z_k(01)y_0y_1,\qquad k=2,3.$$

For each fixed choice of the two passive pair entries there is $\delta>0$ such that both expressions are positive whenever $\min(y_0,y_1)<\delta$. Indeed, for a negative pair entry with magnitude $C$ it suffices that $y_1<G_{k0}/C$ or $y_0<G_{k1}/C$. This allows the other core coordinate and the two outside continuations to be arbitrary positive numbers. Thus W14 has no small-direction blank-only example of this particular type, even if the directions vary toward a coordinate face. An analogous result holds when the participating rewards are changed: require $L_{01},L_{10}>0$ and $L_{k0},L_{k1}<0$ for both outsiders, where $L_{ij}=Z_i(ij)-G_{ij}$. Replace $-G$ in the odds by $L$ and the outside pair joining increment by $C_k=Z_k(01k)-Z_k(01)$. If a positive payoff has only the blank Nash head, one outsider must then have $C_k>0$ and simultaneously

$$ y_0> (-L_{k1})/C_k,\qquad y_1>(-L_{k0})/C_k.$$

In particular this is a lower bound on both core coordinates at the actual positive full-debt minimum if that table fails. It places no upper bound there and allows the scaled positive-box counterexamples. A class proof still needs an original return when the core coordinates remain above these thresholds or the stated raw joining comparisons fail. [Full-debt minimum and physical hull criterion](ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL.md)
