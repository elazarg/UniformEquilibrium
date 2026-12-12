# Two blank branches meet on an adverse W9 direction

At the printed W9 singleton calibration put $(H,A,B,C)=(0,3,1,2)$. In the three child rows assign zero centered higher passive prices, arbitrary signed own levels, and the following joining gains multiplied by **any** common $K\ge1$. The columns use increasing nonempty bitmasks in the three rival labels indicated for each row.
$$
\begin{array}{c|c|rrrrrrr}
 &\text{rivals}&1&2&3&4&5&6&7\\\hline
 H&A,B,C&-3&1&1&1&1&1&1\\
 A&H,B,C&-5&1/10&1&1&4&1&2\\
 B&H,A,C&1&1&-1&1&1&1&1
\end{array}
$$
The **entire original row of $C$**, all fifteen nonempty terminal receipts, is independently unrestricted. All resulting games have a fixed uniform-equilibrium payoff against unrestricted unilateral behavioral deviations. At the printed singleton matrix, a stationary profile with $H,A,C$ proper always suffices, allowing $B$ to wait or mix. After arbitrary changes to the observer singleton comparisons the general singleton exit can also be used. A neighborhood of the three centered child rows, in the scaled coordinates below, is valid before the unbounded scale and observer choices.

For an adverse completion use $(1000,1/10,1,1,1000,1/10,-4)$ in the observer row, indices in $H,A,B$ order, also times $K$. This is the explicit joining direction supplied by the author of the [three-child grand interval](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md). Its printed word is 259457019, a relabeling of 100400127. The [exact checker](../experiments/FIN4_W9_CONNECTING_THE_TWO_BLANK_BRANCHES.py) verifies negative zero-blank owner advantage on all sure faces for this direction. For any fixed original own levels and fixed passive receipts, all sufficiently large $K$ therefore exclude every sure opening even with arbitrary refusal continuations, by the uniform compact loss and Never comparison in the [single-adverse obstruction](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#the-certificates). The arbitrary-observer existence statement also applies at the finite endpoint $K=1$; the all-sure exclusion is the separate large-scale conclusion. With those 21 child signs fixed, 60 of the 128 observer sign refinements are outside the full ordinal baseline. No full word is counted.

## A two-variable check on the three child rows

Use $t=1/K$ and actual child and observer odds $t(h,a,b,c)$. At finite $K$, multiply each stationary wait field by $K$. The scaled equations are polynomial at $t=0$; this endpoint is used to control all sufficiently large finite $K$. Fix the rectangle
$$
                 0\le b\le 2/5,\qquad 0\le c\le 3/5.
$$
For each volunteer $i$, let $v$ denote its mate's scaled odds, $g=G_{ij}$ (respectively 3 and 2), and let $(d_1,\ldots,d_7)$ be its displayed row. Define
$$
 s=b+c+tbc,\quad u=1+ts,\quad j=d_2b+d_4c+t d_6bc,\quad
 z=d_1+t(d_3 b+d_5 c+t d_7bc).
$$
The volunteer's contact is the quadratic
$$
            F_i(v)=(-uz)v^2+(g-u j-s z)v-b-c-sj=0 .
$$
On the entire *closed* three-parameter box both $z$ are strictly negative. Off $(b,c)=(0,0)$ the constant term is strictly negative. The positive root is unique, and it extends to the simple zero at the origin. Call the roots $a(b,c)$ from $H$'s equation and $h(b,c)$ from $A$'s. The $B$ wait field on the two contacts is
$$
 R(b,c)=-h-a+2c
 -(h+a+c+t(ha+hc+ac+t hac))(h+a+c+t(-ha+hc+ac+t hac)).
$$
The zero conditions for $B$ in the rectangle are $R=0$ for $b>0$ and $R\ge0$ for $b=0$. Positive finite $h,a$ are always lawful at these points.

At both $b=2/5$ and $c=3/5$ the exact field $R$ is strictly negative. The checker uses 52 and 8 closed interval cells respectively in $t$ and the remaining edge coordinate, enclosing the actual positive quadratic roots with directed rational rounding. There is no division by $t$ in the root or boundary formulas, in particular at $t=0$. At $c=0$ it also verifies in one cell that the $A$ quadratic is strictly positive at $h=1$. Thus $h<1$ for $0<b\le2/5$, and $h+a-t ha>0$. This gives $R(b,0)<0$ on the whole punctured bottom edge without asserting a strict margin at the blank.

Near blank the tangent of the two root functions is $a=(b+c)/3+O((b+c)^2)$ and $h=(b+c)/2+O((b+c)^2)$. Consequently
$$
                 R(b,c)=(7c-5b)/6+O((b+c)^2).
$$
At all sufficiently small positive $c$ there are precisely two physical responses inside the rectangle. The quiet $b=0$ one has locally positive wait margin and index $+1$ in the scalar $b$ residual. The positive one has $b/c\to7/5$ and index $-1$. Local uniqueness follows from the nonzero $b$ derivative; compactness and the punctured bottom exclusion prevent additional material zeros approaching $c=0$.

These two branches belong to one component **away from blank**. Fix a sufficiently small positive $\delta$ and consider the compact semialgebraic graph of zeros of $\min(b,R(b,c))$ for $\delta\le c\le3/5$ on the prescribed $b$ interval. Extend the root functions locally near $b=0$ by their simple equations for computing scalar degree. Both sides in $b$ are isolated by a negative residual (use negative $b$ on the left), and the far $c$ slice has no zeros. Any connected component is separated from all others by an isolating neighborhood, since there are finitely many. Its degree is constant over $c$ by excision and homotopy invariance. If the two small-slice roots belonged to different components, one would have nonzero degree at $\delta$ and zero degree at $3/5$. Connected semialgebraic sets are path-connected. Adjoining both regular branches down to $c>0$ yields a single connected set of actual child responses. No global parametrization or exclusion of folds is needed.

This argument gives a general sufficient test on three original rows: two positive volunteer contacts parameterized continuously on a rectangle, a $B$ wait field with exactly the quiet and regular opposite-index branches near one edge, no other limiting material roots there, and strict exclusion on the far edges. An observer with opposite initial wait signs on those two branches must become indifferent at a material point. At the printed matrix the initial $C$ slopes divided by $c$ are $-5/6$ on the quiet branch and $4/5$ on the fully proper branch. All observer higher terms have order at least two for every fixed assignment, with no common bound required. At the crossing $C$ is proper and each deleting player leaves a positive stationary rival. Geometric absorption gives the fixed original target and the uniform long-horizon comparisons.

## Arbitrary singleton data in the observer row, and stability

For other strict choices of the three foreign singleton comparisons of $C$, the three-child response set is unchanged. The existing original singleton reduction gives a uniform payoff unless the new matrix is hard. Any surviving strict matrix with these same positively reciprocal core rows is covered by the [reciprocal Schur reduction](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior): the core rows have positive mate and negative outsider entries, its leaf Schur block has negative diagonal, positive off-diagonal and negative determinant. On the quiet-$B$ arm the new $C$ slope is its negative diagonal. On the full arm it is its determinant divided by the negative $B$ diagonal, strictly positive. These are the same two physical contacts used in the preceding paragraph. Tied observer singleton comparisons follow by approximating them by strict comparisons at fixed other inputs. Original uniform-payoff existence is closed in the rewards: finite-horizon expectations of a fixed profile or deviation are 1-Lipschitz in the reward sup norm, and for a convergent sequence of tables an accumulation point of bounded target payoffs works, taking a sufficiently close table separately for each accuracy. [Closure in original reward data](../exports/CROSSED_MATCHING_UNIFORM_EQUILIBRIUM.md)

The native external $G$ entries of the three children may vary in one open neighborhood of the printed values. Use all 21 integer-direction coordinates $d_i(T)/K$ near their displayed values and each normalized higher child passive $[r_i(T)-r_i(i)]/K^{|T|-1}$ near zero. In the scaled equations the normalized passives enter as bounded polynomial coefficients. The two positive leading coefficients retain a common margin, and the negative constant term remains strictly negative off blank: its singleton part is bounded above by a negative multiple of $b+c$, which absorbs any small passive pair term. The strict north/east estimates persist on their compact boundaries. On the punctured bottom $h<1$ persists by the strict test at one; a small $B$ passive $HA$ term is dominated by the strict negative singleton contributions there, as $h,a$ are uniformly bounded and $ha\le C(h+a)$. The two initial slopes in the $B$ scalar residual retain their strict signs. These choices are uniform on $0\le t\le1$ before the scale, all observer assignments and all own levels. The exact strict hard-matrix exit for the new observer singletons can be applied afterwards. The local two-branch condition is a sufficient rectangle test on actual coefficients at other singleton matrices as well.

## The four-price recession cone at the printed $K=1$ child

For price directions ordered as $(P_{HA},P_{HB},P_{AB},P_{HAB})$, the normalized linear part at a finite three-positive point is $(1/b,1/a,1/h,1)$. A failure would require nonnegative evaluation along each physical child response attached to the positive observer arm and nonpositive evaluation along the negative arm. On their shared component both requirements force zero for every homogeneous recession direction. On the $B=0$ subarc, use the unnormalized passive coefficient: only the $HA$ mass is positive, so the $HA$ direction is zero. The remaining identity on the full branch becomes
$$
                        p_{HB}h+p_{AB}a+p_{HAB}h a=0 .
$$
At $K=1$ the exact Taylor coefficients of $(h,a,ha)$ in degrees one, two, three of $c$ have determinant $10467732/390625\ne0$. The checker obtains them recursively from the original three stationary equations and their invertible child singleton Jacobian. Thus the actual common-component recession cone is precisely $\{0\}$ at this calibration; a nonzero direction cannot be hidden by choosing the triple price. The stronger game-semantic conclusion above follows from the opposite signs themselves and applies for every $K\ge1$ even without this rank calculation.

Run `python3 math/experiments/FIN4_W9_CONNECTING_THE_TWO_BLANK_BRANCHES.py` from the repository root. This is ordinary mathematics with exact finite arithmetic.
