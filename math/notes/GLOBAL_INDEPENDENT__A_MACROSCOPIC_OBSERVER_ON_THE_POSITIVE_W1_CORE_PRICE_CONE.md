# A macroscopic observer on the positive W1 and W15 core-price cone

Use the roles, hypotheses and original payoff coordinates of [the cyclic Möbius core](CONSTRUCTIVE_FIN4__THE_OPPOSITE_CORE_PRICE_CONE_AT_EVERY_HARD_W1_MATRIX.md). Thus the core singleton block is $C$, the three observer singleton receipts in the core rows are $-g_i<0$, $h=C^{-1}g\gg0$, the cyclic favorable product exceeds the adverse product, and $ph>0$ for the observer row $p$. The three opposite-core-pair passive receipts are $Ms_i$, where $s\gg0$; their paired participating receipts vary with them. Write $d_i=d_i(o)$ for the joining difference of core owner $i$ against the observer alone. The other joins, the thirteen unmarked higher passive receipts and the signed own levels are fixed arbitrary inputs.

## An actual passage across the entire positive orthant

Suppose some $t_*>0$ satisfies
$$
 g_i+d_it>0\quad(0\le t\le t_*,\ \text{all }i),\qquad
 \sum_i\frac{p_i s_i}{g_i+d_i t_*}<0 .
$$
Then all sufficiently large finite $M$ admit an original four-proper stationary uniform-equilibrium payoff. In particular, if a negative $d_i$ exists and **every donor attaining the first positive zero of $g_i+d_it$ is strictly hostile to the observer**, the conclusion holds for *every* strictly positive direction $s$. No restrictions on the other 25 joins enter; the cutoff is locally uniform on the open cone of directions, hence uniform on its compact subsets. It need not be uniform as the weight of the hostile donor vanishes. A hostile donor exists in each strict W1 and W15 observer sign chamber, so this is a nonempty open set of the three joins at every such numerical singleton matrix satisfying the stated hypotheses. The original small-odds argument pays the opposite-sign halfspace on arbitrary joins. The fixed-observer-odds balance used here was also communicated by Constructive Fin4.

For actual observer odds $t$ put $\kappa=1/\sqrt{Mt}$ and use core odds $t\kappa v_i$. Divide each physical core numerator $N_i-W_iJ_i$ by $t$. All unmarked terms extend polynomially in $t,\kappa,v$, including at zero. The marked quadratic monomial is exactly $s_i v_{F(i)}v_{A(i)}$. At $\kappa=0$ the equations read
$$
 s_i v_{F(i)}v_{A(i)}=g_i+d_i t .
$$
The unique positive solution is $v_i=(\prod v)s_i/(g_i+d_i t)$ and its core Jacobian is invertible: in logarithmic coordinates the off-diagonal all-ones matrix is invertible and the rows are multiplied by positive numbers. An implicit solution $v(t,\kappa)$ near this branch exists on $0\le t\le t_*$ for all sufficiently small $|\kappa|$, by compactness and local uniqueness. The true observer numerator divided by $t\kappa$ at $t_*$ consequently tends to a strictly negative value.

For the lower endpoint take a fixed $K$ sufficiently large that $1/\sqrt K$ is interior to this uniform implicit chart. At $t=K/M$ the limiting core correction at $(0,1/\sqrt K)$ satisfies
$$
 s_i v_{F(i)}v_{A(i)}+(Cv)_i/\sqrt K=g_i .
$$
Thus $\sqrt K v=x(K)$, the unique positive Möbius solution in the linked note. The core equations and their derivatives are nonsingular at that solution. After expressing both finite-$M$ roots in the same coordinates, local uniqueness identifies them at this actual common endpoint. On the compact original-scale interval from a sufficiently small fixed positive $k_0$ to $K$ the Möbius branch lifts regularly as in the source. At $k_0/M$ the physical observer sign is positive since $x(k)/k\to h$ and $ph>0$. On the upper interval $K/M\le t\le t_*$ use the actual graph $v(t,1/\sqrt{Mt})$. The intermediate value theorem now gives a zero on one continuous physical core branch. All four hazards are proper and every unilateral deletion leaves geometric absorption, which gives the signed finite-horizon payoff. Strict endpoint signs and the regular core tubes persist locally in $s$. For the stated first-zero test, as $t$ approaches the first zero from below the hostile summands diverge to minus infinity and the other summands remain bounded. Choose a finite $t_*$ before that zero.

There is also an infinite-endpoint version of the all-directions test. If all $d_i\ge0$, some are zero, and all zero indices are hostile donors, the terms with $d_i>0$ tend to zero while the others have a strictly negative sum. Again a finite $t_*$ suffices for each positive direction. For strict signs the finite first-pole condition holds throughout any joining word in which the negative joins against the observer form a nonempty subset of its hostile donors and all other such joins are positive. Their magnitudes and the remaining twenty-five joins are completely arbitrary before the payoff scale. This is an exterior theorem in these words; the marked-price directions and their common scale still matter. The infinite-endpoint observation is due to the independent reviewer.

## The printed boundary direction, including a fifth-root return

At the printed W1 singleton table set $s=(1,1,2/3)$ exactly and write $D=2d_3-d_1-d_2$. For fixed arbitrary unmarked inputs:

- If $D>0$, all large finite $M$ admit a four-proper stationary payoff with observer odds of order $M^{-1/3}$ and core odds of order $M^{-2/3}$.
- If $D=0$ and $d_1\ne d_2$, the same conclusion holds with respective orders $M^{-1/5}$ and $M^{-3/5}$.
- If $D<0$, or if $d_1=d_2=d_3$, there is a fixed neighborhood of blank containing no nonblank exact stationary equilibrium at any $M\ge0$. This does not exclude a macroscopic stationary equilibrium.

The cubic scale and its coefficient were also obtained independently by Constructive Fin4. For the proof set $b_i=s_i/\sqrt{\prod s}$, so $p b=0$. In the preceding chart near $(t,\kappa)=(0,0)$ write $E(t,\kappa)$ for the physical observer field divided by $t\kappa$, extended polynomially before substituting the analytic core graph. At $\kappa=0$,
$$
 E(t,0)=\sqrt{\prod_i(1+d_i t)}\sum_i\frac{p_i b_i}{1+d_i t}.
$$
At $t=0$ the normalized core equations are $s_i v_{F(i)}v_{A(i)}+\kappa(Cv)_i=1$. Writing $v'_i=b_i l_i$ at the origin gives $l_{F(i)}+l_{A(i)}=-(Cb)_i$. The common scalar in solving for the $l_i$ drops out upon multiplication by $p_i b_i$ and summation. The unmarked observer terms are of order $t\kappa$ after division, so
$$
 \partial_\kappa E(0,0)=\sum_i p_i b_i(Cb)_i=1/2 .
$$
Consequently $E(t,\kappa)=E(t,0)+\kappa(1/2+o(1))$ uniformly near the origin. Its pure-$t$ linear coefficient is $-\sqrt{3/2}\,D$. If $D=0$, the quadratic coefficient is $-\sqrt{3/2}(d_1-d_2)^2/2$. If all three joins coincide then $E(t,0)$ vanishes identically.

For a negative leading pure-$t$ term $-c t^j$ ($j=1$ or $2$), use $t=L M^{-1/(2j+1)}$ for fixed small and large positive $L$. Dividing by $M^{-j/(2j+1)}$ gives limits $-cL^j+1/(2\sqrt L)$ of opposite signs. A true zero between them has the asserted odds orders and yields the original payoff. In the two exclusion cases the exact field is positive throughout the positive small-$t$, small-$\kappa$ quadrant.

To see why this local field sign excludes *all* approaches to blank, use the support reductions of the linked sharp-threshold proof: if at most two children act, one active child has only hostile donors and no marked term, or a solitary donor is invaded. With all children and quiet observer the core sum is positive at small odds. In the fully proper case write $m=\max z_i$ for actual core odds and let $t$ denote actual observer odds. If $t/m$ stays bounded, the divergent-$Mm$ case violates the observer's nonzero singleton coefficients. In the bounded-$Mm$ case a physical limit would require $Q(u)=2/3$ at some $0<u<3/2$, or a nonphysical endpoint. The explicit factorization in the linked note gives $Q(u)<2/3$ on this entire open interval and the endpoints where a core ratio vanishes are nonphysical; $u=3/2$ cannot satisfy the first two equations at a finite normalized multiplier. Therefore $t/m\to\infty$ along a further subsequence. The core equations then give $Ms_i z_{F(i)}z_{A(i)}/t\to1$ for every $i$, so $z_i/\sqrt{t/M}\to b_i$ and $\kappa\to0$. Every such solution lies in the unique local chart whose positive field already gave a contradiction. This establishes the stated uniform-in-$M$ stationary exclusion at each fixed table of other data.
