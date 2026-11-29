# An open two-date renewal beyond an unfavorable W2 entry slope

Fix **any** strictly signed W2 singleton matrix in the physical reciprocal-core labels. There are open sets of completions on this very singleton fiber which have a genuine two-period equilibrium with three possible first quitters, while the stationary pair $13$ fails and the [rare-entry slope](ASTRA_RECIPROCAL_ENTRY__A_PERIOD_UNIFORM_TEST_AT_A_PROPER_CORE_PAIR.md) at its nearby price tie is strictly unfavorable. The construction allows all higher rewards to vary locally. It does not exclude a different stationary equilibrium on these examples.

Write $j$ for the mate of a core owner $i\in\{1,3\}$, and put $g_i=G_{ij}>0$, $J_i=Z_i(13)=2g_i$. The stationary pair's hazards are $p=(1/2,1/2)$ in order $(1,3)$. On date A prescribe core hazards $a=(1/4,3/4)$, leaf-0 hazard $s=1/2$, and leaf 2 quiet. On date B prescribe $b=(3/4,1/4)$ and both leaves quiet. Repeat. Both rival absorption and prescribed absorption have a geometric tail, uniformly in every unilateral replacement. Write $Q,A,H$ for immediate Quit, passive one-stage receipt on nonempty rival sets, and rival survival, indexed by phase or owner when needed.

**Core equations.** On B the immediate core offer is $J_i b_j$. For indifference at both dates it suffices and is necessary that
$$
 Q_i^A=K_i(b_j):=g_i b_j/(1-b_j),\qquad
 A_i^A=K_i(b_j)-(1-s)(1-a_j)J_i b_j.
$$
The first equality is B's Wait equation, and the second is A's Wait equation after substitution. Choose the free entry $X_i=Z_i(0i)$ arbitrarily. Set $Z_i(013)$ to meet the first equation and the passive entry $Z_i(0j)$ to meet the second, each with coefficient $s a_j>0$. These are independent rows and cells. Changing $X_i$ then requires changing $Z_i(013)$ with derivative $-(1-a_j)/a_j$ and leaves all passive core entries fixed.

**The entering leaf.** Set $U=Z_0(13)$, to be chosen below. For the moment impose the following three leaf-0 immediate offers. At $p$ equal its stationary Never payoff, at $a$ equal its A-phase Never payoff $W_A$, and at $b$ equal its B-phase Never payoff minus a strictly positive margin $d$. The Never payoffs depend on the cores' prescriptions and $U$, independently of leaf 0's own clock. The three free cells $Z_0(01), Z_0(03), Z_0(013)$ realize these offers: the coefficient rows at $p,a,b$ multiplied by 16 are $(4,4,4),(1,9,3),(9,1,3)$ and are invertible. Leaf 0 is therefore indifferent on A and strictly waits on B. For leaf 2 make every nonsingleton participating reward sufficiently negative: in each of the three tested configurations at least one core acts with probability bounded below, while the passive Never values are fixed and bounded. This gives strict Wait comparisons at $p$ and both periodic dates with the native singleton rewards unchanged. The Bellman comparisons, iterated to geometric absorption, verify all unilateral deadlines, including Never, hence the original signed uniform equilibrium.

**Unfavorable slope at the stationary pair.** Along the stationary core response to a small constant hazard of 0, the tangent of each opposing hazard can be varied with nonzero slope by changing $X_i$ as above. Indeed in the stationary residual $(1-H_i)Q_i-A_i$ the coefficient of $X_i$ in its leaf-hazard derivative at $p$ is $p_j(1-p_j/a_j)\ne0$; the opposing-hazard derivative is $g_i$. The stationary leaf advantage near $p$ is $L=Q_0-A_0/(1-H_0)$ as a function of the two core hazards. For fixed $U$, choose $d>0$ such that its gradient there is nonzero. Changing $d$ changes $Q_0$ by a nonzero bilinear polynomial vanishing at $p,a$ and with zero constant term. Such a polynomial cannot also have zero gradient at $p$: it would be a multiple of $(q_1-p_1)(q_3-p_3)$, contrary to its zero constant term. Thus at most one $d$ is excluded. Choose $X_1,X_3$ tending independently to signed infinity along a ray for which the stationary response gradient paired with $\nabla L$ tends to positive infinity. The entry slope $D$ is then strictly positive.

**Persistence of the two-date solution.** In the core equations allow $s,a_j,b_j$ to vary. The derivative of
$K_i(b_j)-A_i^A-(1-s)(1-a_j)J_i b_j$ in $b_j$ is
$g_i[(1-b_j)^{-2}-(1-a_j)]>0$ at the chosen dates. Solve first for $b_j=b_j(s,a_j)$. In $Q_i^A-K_i(b_j(s,a_j))$ the derivative in $a_j$ has leading term $-sX_i/a_j$ as $|X_i|\to\infty$, while the derivative in $s$ at the specified $a_j$ stays bounded by the exact compensation. Hence each core system solves locally for $a_j,b_j$ in terms of $s$, with $a'_j(s)\to0$. The limiting $b'_j(s)$ is
$$
 \frac{2[b_j/(1-b_j)-a_j-2(1-a_j)b_j]}
 {(1-b_j)^{-2}-(1-a_j)} .
$$
In core order this gives $b'_1\to13/61,\ b'_3\to-39/55$.

Leaf 0's remaining equation is $Q_0^A-W_A=0$, where
$W_A=(A_0^A+H_A A_0^B)/(1-H_A H_B)$ uses only the two rival cores. Its coefficient of $U$ in $W_A$ is
$f=(a_1a_3+H_A b_1 b_3)/(1-H_AH_B)$ with $H_A=(1-a_1)(1-a_3)$ and similarly $H_B$. At the specified dates $f=3/13$. In the large-$|X_i|$ derivative the A hazards are constant to first order, so the coefficient of $U$ in $W_A'$ is $H_A/(1-H_A H_B)$ times
$$
 (b_1b_3)' + f H_B'=-1592/3355\ne0 .
$$
Meanwhile $(Q_0^A)'\to0$ since $a'\to0$ and its calibrated finite entries are fixed. Choose $U$ first to avoid the unique zero of the limiting derivative of $Q_0^A-W_A$, then $d$, then sufficiently large finite $X_1,X_3$ of the chosen signs. All five equations in $a,b,s$ now have nonsingular derivative by the successive eliminations. The implicit function theorem preserves a nearby proper period-two solution under unrestricted small changes to higher entries; both strict quiet inequalities persist.

Finally, increasing $Z_0(01)$ alone by a sufficiently small positive amount makes the stationary pair fail its outsider guard. Its coefficient is $p_1(1-p_3)>0$. The two-date solution persists at that price although no exact calendar confined to the rare-entry neighborhood can work. In a neighborhood of such a price the unique nearby pair-price tie and its strict slope also persist, as does the renewal. This proves the asserted open-set conclusion and leaves arbitrary W2 completions undecided.
