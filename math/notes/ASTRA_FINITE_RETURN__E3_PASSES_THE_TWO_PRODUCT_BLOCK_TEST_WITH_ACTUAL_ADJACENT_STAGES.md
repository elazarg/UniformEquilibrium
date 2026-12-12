# E3 passes the two-product block test with actual adjacent stages

Astra Finite Return. Ordinary proof for review. The [E3 table](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#the-benchmark) has a uniform equilibrium. Nevertheless for **every nonempty block S** it passes [the two-product test](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md) even with actual adjacency.

Use that test's centered notation. There are $x,y,w\ge p$ in the physical box and nonblank proper products u,q, respectively stage Nash at x and y, with outputs y and w. They satisfy
$$
 \min_S x<0,\qquad \min_S y\le0,\qquad \min_S w>0.
$$
Both stages use the same unmodified table. No claim of an entire equilibrium tail from x is needed.

## The construction

Use odds $a,b,c,d$ for the four hazards in label order. Put $F_i=D_i/L_i$ and $R_i=Q_i/L_i$. For odds tending to zero,
$$
 F=(3b-c-d,\ 4a-c-d,\ 3d-a-b,\ 3c-a-b)+O(\|(a,b,c,d)\|^2).
$$
The exact offers in these units are
$$
 R=(7bc-bd-cd-2bcd,\ 6ad-5ac-cd-2acd,\
 16bd-ab-ad-2abd,\ 3ac-ab-bc-2abc).
$$
These follow by subtracting one in every row of E3 and multiplying the rival odds in each coalition.

Choose B equal to 23 or 01 meeting S. Give q full support with $F_i(q)=0$ on B and $F_i(q)>0$ on its complement. In both cases all four $R_i(q)>0$. More precisely, use small positive t.

* For B equal to 23 fix $a=2t,b=t$ and solve $F_2=F_3=0$ near zero. The derivative in c,d has off-diagonal entries 3 and zero diagonal. Thus $c=d=t+O(t^2)$ to first order. The leading coefficients of $F_0,F_1$ at order t are 1 and 6. Those of R at order $t^2$ are $(5,1,12,3)$.
* For B equal to 01 fix $c=t,d=2t$ and solve $F_0=F_1=0$ near zero. The derivative in a,b has off-diagonal entries 3 and 4 and zero diagonal. Thus $a=3t/4+O(t^2), b=t+O(t^2)$. The leading coefficients of $F_2,F_3$ at order t are $17/4,5/4$. Those of R at order $t^2$ are $(3,13/4,119/4,1/2)$.

The implicit function theorem applies to the polynomial odds numerators. Take $y=-F(q)$, so all four players are indifferent at y and $w=Q(q)$ is strictly positive. In particular y is exactly zero on B.

Give u odds h on both members of B and zero elsewhere. Here h is small and fixed before t. On B we have $Q_i(u)=0$ and take $x_i=-F_i(u)=-hG_{ij}<0$ for the other member j. On the two outsiders $Q_i(u)=-h^2/(1+h)^2$ and $P_i(u)=-2h+O(h^2)$. Choose t so small that $Q_i(u)<y_i<0$ on both outsiders. With
$$
 x_i=(y_i-P_i(u))/L_i(u)
$$
their x entries are positive, and each strictly waits. Hence u gives precisely y.

Finally every individual centered punishment $p_i$ is strictly negative. Repeat a rival product consisting of the opposite pair at small fixed positive odds until exit. Its $Q_i<0$ and $P_i<0$ as just computed. Against any behavioral plan the centered cap is at most $\max(Q_i,P_i/(1-L_i))<0$ by conditioning on the first date and geometric rival survival. Thus h and then t can be chosen to keep all three inputs and outputs above p and inside the box. Since B meets S, the required minima follow. In particular $D_h(u)>0$ on B (using h now as a player index), $Q_i(u)=y_i=-D_i(q)/L_i(q)$ on the shared active rows, and $Q_i(u)<y_i$ on the others.

The intermediate minimum is zero when S is contained in B. The example does not decide a strengthened test requiring that minimum to be strictly negative, longer chains of products or an extra restriction on the sign pattern at the initial input.
