# A stationary triple at the cross-pair boundary

Ordinary mathematics pending independent review. In the four-price slice of the hard W2 singleton matrix, a missing-leaf boundary of the cross-pair degree argument admits a different stationary construction on its three remaining players. There is one explicit outsider comparison. It can fail. Existence for arbitrary completions is open.

Use the [cross-pair degree argument and W2 notation](CLASS_JOINT_RETURN__ALTERNATING_THE_LEAF_PAIR_AND_THE_CORE_PAIR.md). Suppose leaf 0 was missing, so that the core's passive entry $K=Z_1(23)$ is positive. Assume $0<J_1<f$ and $0<J_3<k$ for the two native participating premiums on 13. Set all participation except those two and the arbitrary leaf prices on 02 to zero. Denote $V=Z_3(12)$ and $U=Z_2(13)$. Every other passive entry is arbitrary. We first produce stationary play on 123 that involves all three with positive probability. Whether it works in the original game is decided by leaf 0's comparison below.

Use respective odds $x,z,y$ for owners 1,2,3. For every $x>0$ with $l-Vx>0$, determine $z$ then $y$ by
$$
 kx-(l-Vx)z=J_3x\left(1-\frac1{(1+x)(1+z)}\right),\qquad
 (f+Kz-J_1)y+\frac{J_1y}{(1+y)(1+z)}=ez .
$$
The first difference of left and right sides strictly decreases from positive to negative infinity. The second left side strictly increases from zero to infinity. Thus both roots are unique, strictly positive, and continuous. These are the complete stationary contacts of 3 and 1. In fact the one-step Wait passive contribution must equal the Quit offer multiplied by the probability of some rival exiting. The Quit offer of a core is its premium times the probability of its mate alone quitting.

The passive numerator of leaf 2 is $H=h x-i y+Uxy$ and its Quit offer is zero. At the origin $z\sim kx/l$ and $y\sim ez/f$, hence $H/x\to h-iek/(fl)<0$ by the hard Schur sign $c_2>0$. Stop at the first positive zero of $H$ if one exists. This gives three proper stationary mixers. Otherwise $H<0$ throughout. If $V>0$ then $x\to l/V$ and $z\to\infty$ by $(l-Vx)z\ge(k-J_3)x$. If $V=0$, both $x$ and $z$ tend to infinity by the same bound. In both cases $y\to e/K$ by the second equation divided by $z$ (which first yields boundedness of $y$). Leaf 2 is sure at the limit, so its nonpositive passive contribution is exactly the inequality needed there. The two core contacts persist in physical probabilities.

If $V<0$, take $x\to\infty$. Then $z\to z_*=(k-J_3)/(-V)>0$ by division by $x$ in the first equality. Write $y_*$ for the second equation's root there. Since $H<0$, $h+Uy_*\le0$, hence $U<0$ and $0<y_0=-h/U\le y_*$. Prescribe sure 1 and odds $z_*,y_0$ on 2 and 3. The change in $y$ does not alter 3's contact. Leaf 2 is now indifferent, since its rival 1 is sure and $h+Uy_0=0$. The left side of the second contact is increasing, so at $y_0$ core 1's passive contribution is at most its own Quit offer times the rival exit probability. Sure 1 is optimal. This adjustment matters because at the unadjusted endpoint the leaf can still strictly prefer Quit despite using a proper hazard.

At each returned profile compute $N_0$, the one-step unconditional passive exit contribution for leaf 0, and $s_0$, the probability that all three rivals wait. The original game has a stationary equilibrium at these hazards if and only if
$$
 N_0\ \ge\ (1-s_0)J_0 q_2(1-q_1)(1-q_3).
$$
Its right side is independent of the other leaf's premium $J_2$, which is completely free. In the sure-core endpoint it is zero even at arbitrarily large $J_0$. In particular a direct four-player producer, independent of both leaf prices, is obtained whenever $V,U<0$, $0<J_3<k$, the second contact left side at $(z_*,y_0)$ is at most $e z_*$, and
$$
 -a+Z_0(12)z_*+Z_0(13)y_0+Z_0(123)z_*y_0\ge0.
$$
This direct test needs no constraint on $K,J_1$ since it requires the sure core's inequality directly. The sign of the other core's price relative to its native mate comparison remains unrestricted. Each player faces positive rival absorption independent of its own strategy. Iteration of the comparisons caps every unilateral behavioral deviation, with geometric tails. Adding back each player's singleton level yields an original uniform payoff for arbitrary signed own levels. The semantic endpoint inspected was `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_tendsto` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean checks were run.

The first-zero and endpoint constructions do not control the passive entries of 0 on pairs or triples containing 1. In particular all three such higher entries can be arbitrarily negative with the subgame construction fixed. A different producer is needed on a failed outsider comparison.

## The other triple and a two-sided passive-price change

Retain $K=Z_1(23)>0$ and $K_0=Z_0(23)<0$. The other sign of $K_0$ gives a stationary pure 23 in the four-player game. In the subgame 023 there is always a stationary equilibrium with a simultaneous exit of positive probability. When $Z_3(02)\ge0$, take pure 02. Otherwise 3 strictly prefers to be sure against every rival law with some mover, since all its passive singleton and pair rewards on 02 are negative and its own joining rewards are zero. Conditional on sure 3, the two leaves have a finite game. If $B=Z_2(03)\le0$, use pure 023. If $B>0$, take leaf odds $t=i/B$ for 0 and $z=-c/K_0$ for 2. Both leaf Wait offers vanish, as do their Quit offers against sure 3. In this proper-leaves case the omitted core's exact guard is
$$
 (f-J_1)+Z_1(03)t+K z+Z_1(023)tz\ge0 .
$$
For pure 02 or 023 its guard is simply $Z_1(02)\ge0$ or $Z_1(023)\ge0$, respectively. This gives a second original stationary producer for arbitrary leaf premiums, complementing the sure-1 endpoint above.

For example, translate *only* the three passive entries $Z_1(02),Z_1(03),Z_1(023)$ by a common real $R$. Leave all other data fixed. The preceding guard holds for all sufficiently large positive $R$. At the sure-1 repair above assume the leaf-0 guard fails strictly, and that $Z_0(123)<0$. Then all sufficiently negative $R$ also work. To see this, force 1 sure and take any Nash equilibrium of the finite game of the other three on this face. None can have 0 quiet. Indeed with 0 quiet, the remaining two players 2 and 3 each strictly prefer Wait when the other waits and strictly prefer Quit when the other quits, since $h>0,U<0,k>J_3,V<0$. Their equilibria are both waiting, both quitting, and the unique mixed profile at $(z_*,y_0)$. Leaf 0 strictly wants to enter at all three, by $-a<0$, $Z_0(123)<0$, and the failed guard. The selected equilibrium thus has $q_0>0$ and is independent of $R$. If either 2 or 3 has positive hazard, the probability of 0 quitting together with one of them is strictly positive. Sending $R$ down makes the one-step passive contribution to 1 tend to minus infinity, while its sure Quit offer stays fixed. If both are quiet, 0 strictly quits against sure 1, and sure 1 itself prefers its zero reward to waiting against 0. Repetition verifies the original equilibrium in either case. This argument prices the two ends of the same passive change even if all four genuine participating premiums remain finite and strictly positive. It leaves the interval between the two thresholds open. The failure of one guard does not imply that of the other.

## A finite-price head past both omitted-player comparisons

The previous sure-1 test can be sharpened when it is played as a single opening date. Against any conditional Nash equilibrium of the other three, let $Q_1$ be the native payoff of sure 1, $N_1$ its unconditional passive exit contribution on Wait, and $s_1$ its rival blank probability. If the date ends blank, prescribe that 0 quits surely at the next date with every other player waiting. For the sole possible first-date deviator at such a history, owner 1, this yields a best payoff of zero: joining 0 pays zero on 01 and waiting pays $-d$. Hence $N_1\le Q_1$ suffices for an exact terminal Nash equilibrium even if $N_1>(1-s_1)Q_1$. In this construction every unilateral deviation absorbs within two dates. The same argument applies to any single sure mover with an adverse singleton rival whose two-player joining payoff is nonpositive. No public randomization is required.

For a concrete instance take the second integer W2 witness and the following passive higher entries, in rival-pair lexicographic order followed by the rival triple:
$$
\begin{array}{c|rrrr}
0&3&1&-1&-2\\
1&23/8&0&5&-6\\
2&-1&1&-10&9\\
3&1&-1&-4&1
\end{array}
$$
Set $J_1=J_3=2$. The two leaf premiums can be any finite positive numbers. All other native participating rewards vanish. This is genuinely a cross-pair boundary example. The 01 date has only core 1 at probability $1/20$ and the 23 date has odds $1/5,1/10$ on 2,3. On 23 the core's passive numerator is $-2/5+3/10+5/50=0$. Leaf 2 and core 3 have their required next payoffs $1/10,1/5$ from their singleton comparisons on 1. On 23 leaf 0's zero-child passive offer is $(1/5-1/50)/(33/25)=3/22>2/19$, satisfying its 01 comparison. These are fixed-point checks for the scheduled cross-pair gains before testing quiet entry.

The direct sure-1 triple repair has $z_*=1/2,y_0=1/5$ and its core inequality holds ($7/10+2/9<1$). Its omitted-leaf numerator is $-1/2$. The opposite sure-3 producer has $t=1,z=4$ and its omitted-core numerator is $1+20-24=-3$. Thus both explicit stationary ways of completing the two subgames fail their outsider tests on these data.

Instead prescribe sure 1 and independent probabilities $1/2$ at all three opponents on the first date. For 0 the numerator of its Wait-minus-Quit difference is $-2+3+1-2=0$. For 2 it is $2-1-10+9=0$, and for 3 it is $4-2+1-4+1=0$. For owner 1, $Q_1=1/4$, $N_1=15/64$ and $s_1=1/8$. The stationary comparison fails since $(1-s_1)Q_1=14/64$. The one-date head followed by 0's punishment is exact since $N_1<16/64$. Its original fixed payoff target is the expected first-date payoff. These strict inequalities distinguish two uses of the same row. They do not exclude other stationary equilibria on this example.

This last opening persists under arbitrary sufficiently small perturbations of the singleton and higher rewards. At the conditional mixed point the Jacobian of the three Wait-minus-Quit expectations in hazards $(q_0,q_2,q_3)$ has rows $(0,1,-1),(8,0,-1),(2,-3,0)$, with determinant 22. The implicit function theorem preserves three proper conditional contacts. The sure owner has strict margin $1/64$ in the opening comparison. Under unrestricted perturbations the punishment cap becomes the maximum of the two native entries against sure 0, which tends to zero. The strict margin and the two failed stationary guards therefore persist. No neighborhood restriction is needed on the two leaf prices themselves as they are never received in this opening or punishment.

## Removing the upper bound on the other core price

The three-positive subgame construction with $K>0$ works whenever $0<J_1\le f$, even for arbitrary $J_3>0$. For equality $J_1=f$, the unique positive $y(z)$ and its continuous endpoint at zero still follow from the second equation; its derivative in $y$ at the origin is $f$. Only the path selecting $x,z$ requires extension. Write
$$
 F(x,z)=x(k-J_3)+\frac{J_3x}{(1+x)(1+z)}+(Vx-l)z.
$$
For $J_3=k$ and $V>0$ the increasing-$x$ path tends to $x=l/V,z=\infty$, since no finite root exists at $l/V$. If $V\le0$, take $x\to\infty$. For $V<0$, $z\to0$ by the equation, so $y\to0$ and $H>0$ before the endpoint. For $V=0$, $lz(1+z)=kx/(1+x)$ yields a strictly positive finite limit. At sure 1 the core-3 contact then holds at every $z$, since $V=0$ and $J_3=k$. Reduce $y$ to $-h/U$ if no earlier $H$ zero, exactly as in the previous sure-core repair.

If $J_3>k$, put $b=k/(J_3-k)$. For $V\le0$ the decreasing-in-$z$ root runs to $x=b,z=0$; hence $H>0$ eventually and a three-proper root occurs. The same is true if $V>0$ and $b\le d=l/V$. At $b=d$ the limiting $F(b,z)$ is strictly negative at all positive $z$, and the comparison at each fixed positive $z$ bounds the root away from infinity and makes it tend to zero.

It remains to take $0<d<b$. Follow the unique root through $x=d$, where it is finite, positive and has negative derivative in $z$. On $d<x<b$ the function $F(x,z)$ is strictly convex in $z$, is positive at zero and tends to positive infinity. On an initial right neighborhood of $d$ there are two simple positive roots, as can be seen by using any fixed $z$ above the root at $d$ as a negative test. Follow the smaller root up to the first $x$ with a double root, or to $b$ if neither root collides before then. On compact subintervals of $(d,b]$ positive roots stay bounded because $Vx-l$ stays positive. Thus disappearance in the open interval can occur only at the double root. If a double root occurs, return on the larger simple branch to $d$; its $z$ tends to infinity since at $d$ only one finite simple root exists. This endpoint gives a sure leaf as above. If there is no earlier collision, the smaller root tends to zero at $b$: $F(b,0)=0$, and strict convexity either gives negative values arbitrarily near zero or makes zero the only nonnegative root. Again $H>0$ eventually. Every trajectory starts with $H<0$. A zero on it produces the three proper contacts and the physical endpoint handles the remaining case. Thus the sole unresolved test on this entire one-low-core regime is the outsider guard **for this three-player producer**. This does not assert four-player existence when the guard fails.

## The complementary one-low-core case by index

Assume $K>0$ and $0<J_3<k$ with arbitrary finite positive $J_1$. The subgame 123 again has a stationary equilibrium with **all three** players positive. This also covers $J_1>f$. To prove it, on the physical three-cube take the fixed-point map that projects $q_m+D_m$ onto $[0,1]$ for each owner, where $D_m=(1-s_m)Q_m-N_m$ uses that owner's rival blank probability, Quit offer and unconditional passive exit contribution. Its total index is one.

The only fixed points with a zero coordinate are the sole-1 segment $[0,1]\times\{0\}\times\{0\}$, in order 1,2,3, and pure 23. Indeed on support 13 with both present, owner 3 strictly prefers Wait since its native waiting value is $k>J_3q_1$. On support 12 leaf 2 strictly prefers Wait. On support 23 both members strictly prefer Quit. A sole 2 or a sole 3 loses the opposite adverse waiter. Sole 1 satisfies both outsiders, and pure 23 satisfies its outsider by $K>0$. The latter is a strictly attracting corner of the projected map since all three inequalities there are strict, so has index one.

The closed sole-1 segment has index one as well. For positive $q_1$ its outsiders have strict Wait inequalities, also at $q_1=1$. Near the origin there cannot be any fixed point with all three hazards positive and small. In fact $D_2=D_3=0$ imply
$$
 q_2/q_1\to k/l,\qquad q_3/q_1\to h/i
$$
along any such putative sequence. Divide the two linear expansions by the largest hazard and extract a subsequential limit to see that its first coordinate is positive, giving both ratios. Then $D_1/q_1\to ek/l-fh/i>0$, contradicting the remaining interior contact. This proves isolation of the segment together with the boundary classification.

Now perturb only $D_1$ upwards by $\epsilon>0$. In a sufficiently small neighborhood of the segment and for small $\epsilon$ the unique perturbed root is sure 1, which has index one by strictness of all three projected inequalities. Otherwise take an offending sequence converging to the segment. At a positive $q_1$ the two strict outer inequalities persist and $D_1+\epsilon=\epsilon$ forces sure 1. At zero the displayed ratios and strict sign also exclude the three-positive case after perturbation. With $q_1=0$ and at least one of 2,3 positive near zero, the other must also quit and the two adverse members would both have to be sure. With $q_1>0,q_2=0$, owner 3 strictly waits against 1. With $q_1>0,q_3=0$, leaf 2 strictly waits against 1. In either case the perturbed positive increment on the segment forces sure 1. At zero itself that increment again excludes a fixed point. Homotopy invariance gives the claimed index. The two isolated sets of index one require a further fixed point because the total is one. Its three owners are positive by the zero-coordinate classification, so their stationary comparisons are genuine terminal best replies. Applying the omitted 0 comparison gives the full-game conclusion when it holds.

This argument uses the same singleton inequalities as the previous branch analysis and does not supply a sign for the omitted owner's comparison. The two one-low-core results concern existence of a new three-active law, beyond pure 23, which was already a subgame equilibrium.

## A failed outsider guard can require a nonlocal change of strategy

This ordinary mathematical obstruction applies inside the four-positive slice itself. There are hard witness-two tables with a regular equilibrium on support 123 at a critical $J_0$. After increasing only $J_0$ by an arbitrarily small positive amount, no exact terminal equilibrium can stay uniformly close to repeating that row, for any finite period or even an aperiodic blank-history sequence. Thus the local decrease of outsider slack need not force a nearby physical joint phase. The result leaves uniform-payoff existence open on these completions.

Use the integer matrix above, set $J_2=1$ and $J_1=J_3=\eta$ for all sufficiently small fixed positive $\eta$. Use odds $(x,z,y)=(1,1,1/4)$ on 123. The stationary contacts hold at $q_0=0$ if
$$K=5+3\eta/5,\qquad U=-7,\qquad V=-3+3\eta/4.$$
Indeed the raw stationary equality for an owner with mate odds $v$ is $\sum_T Z_i(T)X_T=(1-s_i)J_i v$, where the sum is over nonempty rival sets, $X_T$ is the product of their odds and $s_i$ is rival survival. At $\eta=0$ the Jacobian of the three passive polynomials in $(x,z,y)$ has rows $(0,-3/4,8),(1/4,0,-8),(1,-4,0)$ and determinant $-2$. The stationary derivative remains invertible for small positive $\eta$.

Set the omitted owner's passive entries on $12,13,23,123$ respectively at $61/20,0,-1,0$. At $J_0=1$ its stationary raw gap $F_0=(1-s_0)J_0 z-\sum_T Z_0(T)X_T$ vanishes. Its derivative in $x$ is $-19/20$. These passive data still admit the three-active cross-pair boundary: its solo core-1 probability is $v=1/(4K)<1/20$, and its leaf-0 comparison is $2v/(1-v)\le (4v-8v^2)/[(1+4v)(1+2v)]$. Clearing denominators gives $1-12v-4v^2\ge0$, valid on the stated interval.

Prescribe the tangent $(x',z',y')=(-1,0,0)$ of the three exact stationary contacts when the odds $b$ of 0 are increased from zero. This is attainable with finite entries by choosing $Z_1(02),Z_2(01),Z_3(01)$ separately. Each occurs in the raw passive term for just its owner, and its derivative in $b$ is respectively $z,x,x$, all nonzero. Fix the other unassigned passive entries at zero, and solve the three separate scalar linear equalities obtained by differentiating the contacts. The implicit function theorem supplies the corresponding stationary branch. On this branch $F_0'=19/20>0$ since the raw gap is independent of own odds. Increasing $J_0$ also increases $F_0$, strictly. No nearby positive stationary entry can repair this crossing.

To check unrestricted time variation, denote by $u_t$ the displacement of the three 123 odds on date $t$ and by $b_t\ge0$ the entering leaf's odds. A calendar uniformly close to the base law has three proper mixers and permits Wait for 0 at every date. Every finite blank history has positive probability. For each proper mixer $i$ its value is its current Quit offer $Q_i(t)$. Its local comparison, after clearing rival survival, is exactly
$$
 J_i X_{\mathrm{mate}}(t)-\sum_T Z_i(T)X_T(t)-Q_i(t+1)=0.
$$
Linearize these three equations in the present and next 123 odds, with blocks $A,B$. At $\eta=0$ the present block is the negative of the invertible passive derivative above and the future block vanishes. Indeed leaf 2's Quit offer on any absent-0 row is zero; the two cores' offers have the factor $\eta$. Choose $\eta$ small enough that $\|A^{-1}B\|<1/2$. For a fixed small neighborhood of radius $\rho$, Taylor expansion now implies
$$
 \|u_t\|\le c\|u_{t+1}\|+C(b_t+b_{t+1}),\qquad c<1.
$$
The remainders before absorption are bounded by a constant times $\rho$ times the sum of the four displacements at the two dates. Summing yields $\sum_{t<N}\|u_t\|\le C'\sum_{t<N}b_t+O(1)$, with boundary terms bounded independently of $N$. Summing the three expansions once more and shifting the next-date terms gives
$$
 \sum_{t<N}u_t=(-1,0,0)\sum_{t<N}b_t+O(\rho)\sum_{t<N}b_t+O(1).
$$
Here $A+B$ is precisely the stationary contact derivative, so its elimination gives the prescribed stationary tangent.

Write $w_t$ for 0's payoff from always waiting. In an equilibrium it is also its actual value, since Wait is used everywhere and rival survival per date is bounded uniformly below one in this neighborhood. It satisfies $w_t=N_0(t)+s_0(t)w_{t+1}$. Its displacement from the base value has a sum of absolute values over $N$ dates bounded by $C\sum_{t<N}\|u_t\|+O(1)$ by this contracting recursion. Summing its linearization eliminates the future value by the factor $1-s_0$ at the base. Consequently the coefficient of the summed $u_t$ in the inequality $Q_0(t)-w_t\le0$ is precisely the derivative of the stationary expression $Q_0-N_0/(1-s_0)$. At the base this expression has the sign and differential of $F_0$ multiplied by a strictly positive factor, since $F_0=0$. With $J_0=1+\lambda$ we thus obtain
$$
 0\ge (1/5+O(\rho))N\lambda+(c_*+O(\rho))\sum_{t<N}b_t-O(1),\qquad c_*>0 .
$$
The first coefficient is the base probability of leaf 2 alone quitting among 0's rivals. The second is $19/20$ multiplied by the positive stationary normalization. Taylor errors are controlled by the two absolute-sum bounds. Choose the neighborhood small and let $N\to\infty$ to exclude any fixed sufficiently small $\lambda>0$. This handles nearby switches of the active set and arbitrary changes of period, since the proof only uses the upper comparison for 0. The argument does not exclude distant returns, approximate equilibria with occasional macroscopic departures, or other equilibria even at this completed table.
