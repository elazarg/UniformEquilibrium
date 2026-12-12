# Four arbitrary volunteer receipts through a switch between two repeating profiles

Start with the [W7 interior payoff table](FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md), in its displayed physical player order $(B,A,D,C)=(0,1,2,3)$. Center each nonempty receipt at its own recipient's singleton. Hold all singleton differences and joining increments fixed. Allow each own singleton level to be an arbitrary signed real. Take the passive receipt $Z_C(AD)$ anywhere in $[120,\infty)$, keeping $d_C(AD)=20$. Then the four higher passive prices of $A$ may be set **simultaneously to any four real numbers** and the resulting original game has a uniform-equilibrium payoff. The other centered data are as in the stated table. This family lies in the same residual joining word 237198881 in the displayed labels. The bound on $Z_C(AD)$ is independent of all four prices. For $Z_C(AD)\ge965$ the two periodic portions and the sure opening suffice by themselves. The sharper bound uses a stationary three-player middle portion. At $Z_C(AD)=120$ this four-price family contains an explicit point excluding every stationary equilibrium approximation and every sure opening.

At the native $Z_C(AD)=-35$ this construction proves the same assertion for arbitrary $Z_A(BC),Z_A(CD),Z_A(BCD)$ whenever $z=Z_A(BD)\ge15$ or $z\le-26958/1925$. It includes the native $z=55$. The argument only certifies the entire intervening interval at the changed observer price. The baseline exclusion of all sure openings and of stationary approximations concerned the original individual table with own levels one. The final section checks the exclusions separately at the changed price 120. This is an ordinary mathematical proof using exact rational enclosures.

## Two periodic portions and the sure lower tail

Use the sure-$A$ opening of the [four-price argument](FIN4_WHOLE_WORD__FOUR_PASSIVE_PRICES_OF_A_VOLUNTEER_IN_A_BOUNDED_BOX.md) if $z\le-26958/1925$. The $B,C$ mixing odds are $2/35,2/55$ and $D$ waits. When $A$ refuses on a blank, $B,D$ both quit the next date. The continuation best response for $A$ then pays $z+2$ in centered units. The first-stage joining credit per unit blank mass is $L=-23108/1925$, so $z+2\le L$ is sufficient. The changed $C$ price does not enter $C$'s mixing comparison, since $D$ waits in the opening. Absorption by the second date holds even after a unilateral replacement.

For the other prices $C$ always waits. The four independent $A$ coordinates move with their corresponding participant receipts at fixed joining increments. Only $z$ and $z+2$ occur at any date, including the date at which $A$ compares quitting to waiting. Use the following hazards, with the two dates repeated after every blank.

| Date | $B$ | $A$ | $D$ | $C$ |
|---|---:|---:|---:|---:|
| I | $0$ | $p$ | $u$ | $0$ |
| II | $q$ | $t$ | $v$ | $0$ |

For each row write $P_i,Q_i,H_i$ for the expected centered passive receipt on nonblank rival outcomes, the expected centered immediate quit payoff including rival blanks, and the rival-blank probability. An active player takes value $Q_i$ and must have $P_i+H_iV_i^{\rm next}=Q_i$. A quiet player takes the wait value and requires it to be at least $Q_i$.

### First portion with $t=0$

Use $p=1/51,q=1/25$. These solve both $D$ equations $-17p=3p-10q(1-p)$ and $-10q=-2q-17p(1-q)$. The active $B$ equation and then the active $A$ equation yield
$$
 u=\frac{2p-(1-p)v-2v/(1-v)}{3+2p-(1-p)v},\qquad
 z=\frac{q-(3-2q)v-5u(1-q)(1-v)+2u/(1-u)}{qv}.
$$
These follow by letting each wait through its inactive date before evaluating its next active offer, as in the [individual two-date equilibrium](FIN4_POSITIVE_SWITCH__A_TWO_DATE_EQUILIBRIUM_INSIDE_THE_W7_FOUR_PRICE_BOX.md). The numerator in $z$ has strictly positive limit at $v=0$, where $u=2/155$. Therefore $z\to+\infty$. The actual $v=0$ endpoint requires no payoff.

The date-II $A$ guard is equivalent to
$$
 5u\ \ge\ \frac{q}{1-q}+\frac{2v}{(1-q)(1-v)}.                       \tag{1}
$$
The left side strictly decreases on $[0,1/300]$. Indeed the numerator $N$ of $u$ there is positive and less than $2p$, the denominator $D_0$ exceeds 3, and $N'<-(1-p)$ while $D_0'=-(1-p)$. The right side strictly increases. The switch below constructs an equality at $0<v_*<1/300$, so (1) holds for every $0<v\le v_*$. On this interval $0<u<1$ and the three $B,C$ quiet guards are strictly positive with the original $C$ price, as verified directly by the checker. The extension of those quiet guards to $v=0$ has positive denominators. The price image contains every $z\ge z(v_*)$ by continuity.

### Switched portion with $A$ active both dates

Use $y=t/(1-t)$ as parameter in $[0,11/20]$ and $x=q/(1-q)$. Set
$$
 W=8x+20y+20xy,\qquad N=10x+17y+1918xy .
$$
On date I player $D$ faces only $A$, with quit offer $-17p$ and passive offer $3p$. On date II its quit offer is $-N/((1+x)(1+y))$, and its negative weighted joining increments per unit blank mass sum to $W$. Its two equalities are consequently $17p=W$ and $20p/(1-p)=N/((1+x)(1+y))$. Select the larger quadratic root $x$ of
$$
 20W(1+x)(1+y)-(17-W)N=0.                                             \tag{2}
$$
The leading coefficient is positive. The checker verifies positive discriminant throughout the closed interval and $0<p,q<1$.

The date-II $A$ equation is independent of $z$ once its current quit offer cancels the same passive receipts. Since the date-I quit offer is $5u$, it is precisely equality in (1), now with the varying $q$. Equivalently $(1-v)u=[x+(2+x)v]/5$. The $B$ quit offer at date II is $Q=-4t+v-2tv$. Its active equation becomes
$$
 0=-2t+3v+2tv-Q+(1-t)(1-v)
     [-2p+3u+2pu+(1-p)(1-u)Q].                                      \tag{3}
$$
Substitution of $(1-v)u$ gives a quadratic $av^2+bv+c$. Set $v=-2c/(b+\sqrt{b^2-4ac})$. The discriminant and denominator are strictly positive, and $0<u,v<1$ throughout. The remaining date-I $A$ equation says its next quit offer equals $2u/(1-u)$. Therefore use the price
$$
 z=\frac{2u/(1-u)-5v(1-q)}{qv}-2 .                                 \tag{4}
$$
All functions are continuous through both endpoints. At $y=0$, equation (2) is $x(240x-10)=0$, so the larger root is $x=1/24$. This gives $p=1/51,q=1/25$. Equation (3) at $t=0$ is just the first portion's $B$ equality. Its uniquely specified $u$ as a function of $v$ thus agrees. The resulting $0<v_*<1/300$ attains equality in (1). At that point both portions impose the same active date-I $A$ equation, since the date-II $A$ wait and quit values agree. Its coefficient of $z$ is nonzero, so they assign exactly the same price. This proves gluing without evaluating an approximate switch price.

For $Z_C(AD)=965$ all quiet guards on the entire switched portion are strictly positive. At its endpoint $y=11/20$ the price (4) is strictly below $-26958/1925$. The intermediate value theorem covers every price between this endpoint and the first portion, without any monotonicity assumption on (4). Combined with the sure opening this covers every real $z$. With $Z_C(AD)=-35$, the same positive quiet guards hold up to $y=3/5000$, whose price is strictly below 15. The shorter interval proves the stated native upper half-line.

Increasing $Z_C(AD)$ by any $M\ge0$ also increases $C$'s participant receipt on $ACD$ by $M$. At either date the current values $P_C$ and $Q_C$ increase by the same amount. The two literal-Never continuation values increase weakly, because they integrate a fixed nonnegative change in the passive reward function. Hence both quiet guards $P_C-Q_C+H_CV_C^{\rm next}$ can only increase. This also applies to the original portion preceding the switch.

## Exact enclosures and signed consumer

Run `python3 math/experiments/FIN4_W7_ALL_FOUR_VOLUNTEER_PRICES.py` from the repository root. The [checker](../experiments/FIN4_W7_ALL_FOUR_VOLUNTEER_PRICES.py) uses outward-rounded dyadic arithmetic and integer square roots. Every interval verifies the explicit radical formulas themselves, so there is one common continuous choice at adjacent boundaries. The complete run needs one interval on the first portion, nine on the short switched portion, and 2,692 on the full switched portion. On each switched interval it checks all nonzero hazards are proper (allowing $t=0$ at the initial endpoint), both radical domains, and the three remaining quiet guards. It evaluates $B$'s first guard with its actual second quit offer. For $C$, if $a,b$ are its two passive offers and $h,k$ its two rival-blank probabilities, its two wait values are $(a+hb)/(1-hk)$ and $(b+ka)/(1-hk)$, from which the checker subtracts the respective actual quit offers. The two finite end prices are separately enclosed.

For each fixed game choose one of the profiles on the indicated price image. Its equilibrium target is the actual two-phase terminal payoff starting on date I, shifted back by the signed own levels. On the periodic portions $A,B,D$ each have a fixed positive chance of quitting in every two-date period. Removing any single player's prescribed actions therefore leaves a probability strictly below one to survive a period. Iteration of the Bellman comparisons bounds the expected terminal payoff of every unilateral behavioral replacement, including literal Never, by the incumbent value. The residual tail tends to zero geometrically uniformly over replacements. For the long finite Cesàro evaluations, the difference from the terminal payoff is bounded by a game-dependent constant times the expected absorption time divided by the horizon, uniformly over those replacements. For the sure opening the absorption time is at most two. Thus the same physical profile and target for that game work to every prescribed accuracy at sufficiently long horizons. No positivity assumption on an original singleton level enters.

The receipt change for $C$ is essential to this particular long-arc guard certificate. The native interval $-26958/1925<z<15$ lies outside the coverage proved here for these two-date supports. A separate [three-date $AD,AD,B$ construction](FIN4_WHOLE_WORD__ONE_REPEATED_PAIR_AND_A_SOLO_AT_NATIVE_W7.md) covers the whole four-price space at the native observer data. Neither construction handles unrestricted magnitudes throughout the joining word.

## A stationary middle portion lowers the sufficient observer price to 120

In the same labels write $(b,a,w)$ for the stationary odds of $(B,A,D)$, with $C$ quiet. Let $239/250\le a\le481/500$. For any acting owner $i$, the finite-odds equality is
$$
 F_i=\sum_{T\ne\varnothing}Z_i(T)x_T-
        \bigg(\sum_{T\ne\varnothing}x_T\bigg)
        \bigg(\sum_{T\ne\varnothing}d_i(T)x_T\bigg)=0
$$
with sums over its rivals. For a quiet owner the inequality is $F_i\ge0$. Using the source table, the two volunteer-independent equations are
$$
\begin{aligned}
F_D&=-2b+3a-1898ab+(a+b+ab)(8b+20a+20ab),\\
F_B&=-2a+3w+3aw+(a+w+aw)(2a+2w+8aw).
\end{aligned}
$$
Both are quadratics in their respective unknowns. Select the smaller positive root $b$ of the first and the positive root $w$ of the second. Throughout the parameter interval both discriminants are strictly positive. With $E,F,G$ the quadratic, linear, and constant coefficients, the checker evaluates $b=2G/(-F+\sqrt{F^2-4EG})$ and $w=-2G/(F+\sqrt{F^2-4EG})$, confirming both are finite and strictly positive. Thus these are continuous choices. The volunteer's remaining equation $F_A=0$ amounts to
$$
 z=\frac{b-3w+(b+w+bw)(b+2w+2bw)}{bw}.
$$
At the left endpoint this is strictly below $-26958/1925$. At the right endpoint it is strictly above 15. No entries involving $C$ can enter any of these three active equations. All three other $A$ prices can vary independently.

At $Z_C(AD)=120$, the checker verifies $F_C>0$ over the whole parameter interval using nine outward-rounded boxes for the two radicals. The price change relative to the original table is 155 at exactly the two $C$-row masks 6 and 14; every joining increment stays fixed. Any further increase by $M\ge0$ adds $Maw$ to $F_C$. Thus the same profile remains valid for all higher observer prices. Every point is a genuine signed stationary equilibrium since every deletion leaves two proper rivals. The continuous stationary price image spans the strict gap between the sure lower tail and the short periodic upper tail already proved at the original observer price. Together these three constructions prove the full four-price assertion for every $Z_C(AD)\ge120$.

An explicit member requiring a strategy beyond both stationary profiles and sure openings has $Z_C(AD)=120$, all four volunteer passive prices at the original $(Z_{BC},z,Z_{CD},Z_{BCD})=(24,55,5,35)$, and all own singleton levels one. The checker independently rebuilds its two physical comparison fields from these changed rows and reruns the [exclusion argument](FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md#the-exclusions) over all 65 sure and all 80 nonempty stationary statuses. The complete exclusions use 85 and 4,192 nodes, respectively, with solo statuses tested by their exact bounds. The native singleton matrix and its nonsingular principal submatrices, adverse entry in each column, and strictly positive raw own singletons are identical, so the same empty-hazard compactness proof gives a strictly positive terminal stationary-regret floor. For the sure statuses the centered refusal floors are recomputed at the changed rows, which preserves the force of the arbitrary-refusal-continuation test. The periodic upper portion at $z=55$ still gives a signed uniform equilibrium. This is one point inside the all-four-price family where the additional strategy class is required.

The periodic arcs and original price coverage are [independently reviewed](../feedback/FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH__BY_FIN4_POSITIVE_SWITCH.md). The shorter stationary middle portion and the modified-table exclusion are separate computations in the same checker.

## An open set of independent payoff data times four full price lines

Use the independent centered coordinates $(G_{ij},d_i(T),Z_i(T))$, with $Z_i(T)$ separate only for rival coalitions of size at least two. There are 56 such coordinates for four players. Remove the four $A$ passive prices and $Z_C(AD)$, leaving 51. There is an open neighborhood of the benchmark in these 51 coordinates such that **for every member, every $Z_C(AD)\ge120$, every vector of four $A$ prices in $\mathbb R^4$, and all signed own levels**, the game has an original uniform-equilibrium payoff. The open neighborhood does not depend on the five subsequently selected prices or the own levels. In particular this gives an open set of all the other centered data (take $Z_C(AD)>120$) times the four full price lines. At some of its members neither stationary strategies nor sure openings can approximate equilibrium. This covers open magnitude regions of the same strict joining word.

Here are the continuations under payoff perturbation. First use the fixed reference $Z_C(AD)=120$. In the sure lower tail the strictly proper response odds of $B,C$ depend continuously on their four nonzero opposing increments when $A$ is sure. The refuser still strictly waits. The sufficient lower-tail cutoff $L-\max(0,d_A(BD))$ varies continuously with the perturbed data and is independent of all five passive coordinates. On the stationary middle portion, the two equations for $D,B$ remain quadratics in $b,w$ respectively for every $a$ in the same compact interval. Their coefficients depend continuously on the data. The selected roots are simple, finite and positive uniformly there, by the discriminant, denominator and positivity checks. The passive price $z$ still has coefficient $bw>0$ in $F_A$. The minimum quiet-$C$ margin is positive. Thus the whole middle portion and its two endpoint prices vary continuously, without any choice of a stationary root at different prices.

For the short switched portion take $0\le y\le3/5000$. Write $l_i(T)=Z_i(T)+d_i(T)$ for a nonempty rival coalition, using $Z_i(j)=G_{ij}$ on singletons. For player $D$ the two active equations for general nearby data are
$$
 p=\frac{x d_D(B)+y d_D(A)+xy d_D(BA)}{l_D(A)},\qquad
 (1-p)\,[x l_D(B)+y l_D(A)+xy l_D(BA)]
       -p\,d_D(A)(1+x)(1+y)=0 .
$$
The second equation after the first substitution is quadratic in $x$. At the source it is (2) up to a constant factor, with strictly positive discriminant and positive simple selected root on the closed interval. Its root and $p,q$ continue under small changes of all the relevant data. Next, the date-II $A$ equation is
$$
 u\,l_A(D)=x d_A(B)+\frac{v}{1-v}\,[d_A(D)+x d_A(BD)] .             \tag{5}
$$
Here $l_A(D)$ is near 5. It follows that $(1-v)u$ remains affine in $v$. The date-II $B$ equation remains quadratic in $v$, because $P_B^{II},Q_B^{II}$ are affine in $v$, $P_B^I$ is affine in $u$, and the wait-through-date-I term is
$$
 (1-t)(1-v)[P_B^I+(1-p)(1-u)Q_B^{II}].
$$
The strictly positive discriminant in (3), its nonvanishing radical denominator, and the properness of $u,v$ on the compact interval guarantee continuation of the same simple root. The last date-I $A$ requirement is $Q_A^{II}=u d_A(D)/(1-u)$, with $z$ entering $Q_A^{II}$ with the strictly positive coefficient $qv$. Thus $z$ and both endpoints on this portion vary continuously. The $B,C$ quiet guards are independent of the unbounded $A$ coordinates and stay strictly positive by compactness. At $y=0$, all equations continue to hold with $t=0$.

For the unbounded upper tail use this $y=0$ solution of the $D$ equations for the two fixed phase hazards $p,q$. When $t=0$ and $A$ waits on date II, the active $B$ equations require
$$
 P_B^I+(1-p)(1-u) v l_B(D)=\frac{v d_B(D)}{1-v}.
$$
This is affine in $u$ with coefficient $3+2p-(1-p)v$ at the benchmark, bounded away from zero on $0\le v\le1/300$. It supplies a smooth $u(v)$ there, still positive and proper after small perturbations. The date-II $A$ guard is that the left hand side of (5) exceeds or equals the right. At the benchmark the difference has strictly negative derivative on the full closed interval, and the same holds nearby by continuity of the derivative. The switched solution at $y=0$ gives an equality at $v_*$ strictly inside this interval, with exactly the same $B$ equation. Thus the guard holds for every $0<v\le v_*$ and the two constructions agree at their common endpoint. The other quiet guards have a strictly positive minimum on the closed interval. The first portion's price satisfies
$$
 qv z=\frac{u d_A(D)}{1-u}-q(1-v)G_{AB}-(1-q)vG_{AD}
                       -(1-q)(1-v)u l_A(D).
$$
The right hand side extends smoothly to $v=0$ and is strictly positive there at the source. It remains strictly positive at zero uniformly on a sufficiently small neighborhood. This yields the entire upper half-line on every such slice although $z$ itself is unbounded. At the switch equality in (5) says the second-date $A$ wait and quit values coincide. Solving the remaining date-I $A$ condition with either value assigns the same price there.

At the reference data, the stationary left endpoint lies strictly below the sure cutoff and the stationary right endpoint lies strictly above 15. The short periodic endpoint lies strictly below 15. These three strict inequalities survive a common perturbation and exhibit complete coverage of the price line. All checks of strict signs, radical denominators and root ranges taking place on compact fixed intervals can use one common neighborhood in the 51 coordinates. Neither the missing three $A$ prices nor the own levels occur in these checks. Once the claims hold for the reference $C$ price 120, changing only this passive coordinate upward in the resulting perturbed game can only increase the periodic and stationary quiet guards, by exactly the same monotonicity arguments as above. The sure construction does not use this price. This establishes the stated order of quantifiers.

For the mechanism exclusion, take the jointly excluded point at $Z_C(AD)=120$ and the four displayed native $A$ prices with all own levels one. The positive lower bound on maximum terminal regret over stationary profiles persists under perturbation of the complete raw game, since each fixed profile and each fixed unilateral replacement induces a payoff distribution independent of the receipts, with expectation 1-Lipschitz in their sup norm. The same Lipschitz reasoning applies to the infimum of terminal regret over profiles having at least one sure first-date owner: a positive gap there follows from the exact exclusion, compactness of the first-date product, and the uniformly valid continuous lower bound from refusing and then never quitting. In detail, along a vanishing-regret sequence take a convergent subsequence of products with the same sure owner. For every rival with a strictly proper limiting first probability both exact first-date actions must tie; at an endpoint the supported action must be optimal, since the sure owner absorbs. The sure owner's refusal-floor test passes to the limit. This would give an excluded sure status, regardless of later histories. Hence there are also examples with $Z_C(AD)>120$ in the open magnitude region above at which the periodic construction works and both restricted classes have a positive regret gap.

The [stationary child curve through every volunteer price](FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md) changes a different $C$ price and selects two child prices one-sidedly. It allows 13 free higher passive receipts and 26 completely unrestricted joining increments on its singleton and two-remaining-increment domain.
