# Opposite joining guards and a change of the deep observer clock

Start on the proper priced branch of the [W19 solitary-observer comparison](ASTRA_SECOND_DATE__A_JOINING_OFFER_AT_EACH_PROPER_SOLITARY_OBSERVER.md). At the incoming proper $02$ date the observer entry guards are strict. On the reached second date only observer $k$ acts, with odds $p=q/(1-q)>0$; player 0 strictly prefers Wait. Let $l$ be the other observer. Suppose 2 and $l$ are both indifferent to joining on this date. Put $g_i=Z_i(ik)-G_{ik}$ for $i=2,l$ and assume these two numbers have opposite strict signs. This includes a guard orientation excluded from the [two simultaneous admissions](ASTRA_SECOND_DATE__BALANCING_TWO_SIMULTANEOUS_JOINING_GUARDS.md) and places no restrictions on $k$'s own joining increments.

Let $u,b$ denote the deep assigned payoffs and full caps after these two dates. Then $u_i=b_i$ for $i=1,2,3$, with $u_k=b_k=0$. Binding gives $u_i=pg_i$ for $i=2,l$, because the Wait-minus-Quit guard multiplied by $1+p$ is exactly $u_i-pg_i$. In particular the two deep payoffs have opposite signs. At a solo-3 date $g_2<0$ since $qZ_2(23)<0<G_{23}$. Opposite signs then force $Z_1(13)>G_{13}>0$.

**Changing the physical continuation.** Change only $k$'s deep private clock to another full best reply against its original deep rivals, and mix it with the old one with weight $t$. Its own cap and payoff stay zero. Write $v_i$ for the change between endpoint and original assigned payoff, so $u_i(t)=u_i+t v_i$. Require that the deep clocks of 2 and $l$ remain obedient on some initial positive interval. This exact condition tests all their deviations; each zero-debt set in $t$ is an interval. Let $j_-,j_+$ denote the owners with negative and positive $g_i$ respectively. With new second-date odds $p(t)=p+t\theta$, all three nondebtors remain obedient on that date exactly when
$$
       v_{j_-}/g_{j_-}\ \le\ \theta\ \le\ v_{j_+}/g_{j_+}.
$$
Thus the two opposition constraints reduce to one scalar interval test, even for equality of the endpoints. Check the deep obedience separately. This two-date construction introduces no secondary hazard on the formerly solitary date.

Set $B=J_0-G_{02}>0$, $D=G_{20}-J_2>0$, $A=B+G_{0k}$, $E=D-G_{2k}$. At the original source the full pre-second-date cap $C$ of 0 is positive, and that of 2 is $V<0$. For small feasible changes the strict preference of 0 for Wait persists. The caps are
$$
 C(t)=[b_0(t)+p(t)G_{0k}]/[1+p(t)],\qquad
 V(t)=[u_2(t)+p(t)G_{2k}]/[1+p(t)] .
$$
Here $b_0(t)$ is the **true** altered deep cap of 0. Reset the two incoming hazards to $-V(t)/(D-V(t))$ and $C(t)/(B+C(t))$. They remain proper, and the original strict observer entry guards persist by continuity. The complete sole-0 debt is
$$
 F(t)=\frac{BD[b_0(t)-u_0(t)][1+p(t)]}
 {[B+b_0(t)+A p(t)][D-u_2(t)+E p(t)]}.
$$
Indeed the second-date deficit is its inherited deep deficit divided by $1+p(t)$, and the incoming core mixes optimally.

**An endpoint price and a common optimal response.** Define positive $d=b_0-u_0$, $N=B+b_0+Ap$, $T=D-u_2+Ep$, and
$$
 \alpha=1/d-1/N,\qquad K=1/(1+p)-A/N-E/T.
$$
In the strict priced branch the second-date payoff of 0 exceeds $-B$, so $N-d=(1+p)(B+u^{\rm second}_0)>0$. For the comparison below the nonnegative inequality suffices. For each replacement let $c'$ be the right derivative of $b_0(t)$ at zero. Positive global minimality forces
$$
 v_0/d\le \alpha c'+v_2/T+
       \min\{K v_{j_-}/g_{j_-}, K v_{j_+}/g_{j_+}\}
$$
whenever the interval test holds. This is the logarithmic derivative of $F$ at each feasible endpoint. A strict reverse inequality gives strictly lower actual full debt at sufficiently small positive $t$ for the minimizing endpoint. There is no convex mixing of root payoff/cap vectors.

For any compatible finite list of such replacements there is a **single mixed original maximizing response of 0**, in the closure sense specified below, whose separate payoff changes can replace all the individual $c'$ in these inequalities. To see this, take all pure deadlines of 0, recording their monetary offers against the original and each alternative deep $k$ law. The resulting bounded payoff vectors have compact closure. The true cap along any private mixture is the maximum of the corresponding linear interpolants. Its directional slope at zero is the maximum change among vectors attaining the original cap, by compactness. For every direction in the finite list choose the better feasible endpoint of the odds interval. Convex combinations of these private directions and their chosen odds derivatives remain feasible for a common small positive $t$: deep obedience of 2 and $l$ is an intersection of affine test inequalities, and both head inequalities are affine after odds normalization. Applying minimality to the combination gives that its weighted mean linear price deficit can be covered by some original maximizing vector's mean payoff change times $\alpha$. Since $\alpha\ge0$, finite-dimensional separation (equivalently minimax over the simplex of directions and the convex hull of the compact maximizing vectors) gives one convex combination of maximizing vectors covering every listed deficit simultaneously. If $\alpha=0$ the individual inequalities already suffice.

On a single actual calendar the closure includes limit deadline payoff vectors and the response can be approximated monetarily by mixed deadlines. On a compact-limit source take the original and all listed alternative deep clocks together on the same finite approximants. Extract joint limits of the endpoint assigned payoffs and Hausdorff limits of the simultaneous pure-offer vector sets for each tester, including 2 and $l$. Their support functions give all limiting caps and preserve the affine obedience tests for mixtures. Each fixed odds and opening adjustment is implemented on those same approximants. The conclusion covers compatible finite comparisons, without identifying prices across unrelated minimizing profiles.

A violating deep direction has to preserve the two stated deep obediences and keep the odds interval nonempty. The existence of such a direction, or of a violation for either endpoint when it exists, remains open for arbitrary W19 completions.
