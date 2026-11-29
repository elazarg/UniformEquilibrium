# A two-sided stationary exterior for the common triple reward on W19

Fix any strict W19 singleton matrix and any native higher rewards. Write $K=\{0,1,3\}$. There exist positive constants $C_j$ depending only on the singleton matrix such that subtracting $s C_j$ from both $Z_j(K)$ and $Z_j(I)$ for every $j\in K$ yields an absorbing stationary equilibrium for all sufficiently large $|s|$. In the positive tail all three members of $K$ mix properly and 2 waits strictly. This tail also works if only the three entries $Z_j(K)$ change. The negative tail has three sure movers.

Choose $x_0=1,x_3=t,x_1=t^2$ for small fixed $t>0$. The restricted singleton sum $g_j=(G_{KK}x)_j$ is negative in each row: its leading term is $G_{03}t$ for 0, $G_{10}$ for 1 and $G_{30}$ for 3. The outside row sum $(G_{2K}x)$ tends to $G_{20}>0$. For each $j\in K$ with partners $a,b$, set
$$
 C_j=-g_j/[x_a x_b(x_a+x_b)].
$$
Seek stationary hazards $q_j=y_j/\sqrt{s}$, $q_2=0$. After multiplying the passive receipt minus rival exit probability times immediate Quit offer by $\sqrt s$, its limit for active row $j$ is
$$
 F_j(y)=(G_{KK}y)_j+C_j y_a y_b(y_a+y_b).
$$
Indeed the priced joining event requires both other core members to quit, and their combined exit probability is $(y_a+y_b)/\sqrt s+O(s^{-1})$. The convergence is uniform on bounded sets. At $x$ the diagonal derivatives are zero. The derivative with respect to $\log y_a$ is
$$
 G_{ja}x_a-g_j[1+x_a/(x_a+x_b)].
$$
In each row one partner has the leading negative contribution and its hazard dominates the other's: 3 for row 0 and 0 for each of rows 1,3. Dividing both off-diagonal derivatives by $-g_j$ gives limit one as $t\downarrow0$ for both partners. Fix $t$ sufficiently small so all six derivatives are positive. A hollow three-by-three matrix with positive off-diagonals has positive determinant. The limit root is regular, so for all sufficiently large $s$ there is a nearby scaled root. The scaled residual of the unpriced external row is strictly positive near it by $(G_{2K}x)>0$. This verifies the full stationary inequalities and all deadline tests, since even after one owner's replacement at least two of the three proper clocks absorb geometrically.

As $s\to-\infty$, require all three members of $K$ to quit surely. Owner 2 chooses its best of joining and waiting. Each member of $K$ receives its large reward on either resulting coalition when joining; its refusal obtains an unpriced reward on either resulting smaller coalition. This gives the negative exterior independently of the unpriced pivot comparison.

For fixed original table the line therefore has only bounded positive-regret components. The price is common in the precise sense that every member's prescribed change divided by $-C_j$ equals $s$ times the very same probability that the three clocks in $K$ quit together no later than 2. The construction does not give a support continuation throughout the bounded intermediate region.
