# A six-price W21 table outside the stationary and two three-date constructions

This original table lies in one of the four six-position supports admitting a stationary three-player return on part of price space. At this point every stationary profile has a positive regret gap at common positive own levels. Every opening with a sure quitter fails even with unrestricted punishment after a blank. The two previously constructed proper three-date calendars for this assignment also fail. A different proper three-date equilibrium has now been constructed at this same table. The final section proves that four first-quitter identities are necessary here and gives a complete three-identity test across both passive-$N$ six-price supports. The results are ordinary mathematics with reproducible integer and rational calculations. [Three-date original return](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md) · [Scoped review of the exclusions and necessity](../feedback/ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN__BY_ASTRA_TRIPLE_RAY.md)

## Original rewards

Use the printed W21 labels in the order $(u,v,a,b)=(1,0,2,3)$. With both rows and columns in this order the centered singleton matrix is
\[
G=\begin{pmatrix}0&-8&8&3\\-5&0&-1&4\\9&9&0&-1\\-4&1&5&0\end{pmatrix}.
\]
Write $I=uvab$. The six nonzero centered higher rewards are
\[
 Z_a(uva)=K=8800,\qquad Z_u(vb)=N=33,\qquad Z_a(uvb)=L=17400,
 \qquad (Z_u(I),Z_v(I),Z_b(I))=(10000,6880000,1756000).
\]
Call the last three entries $R_u,R_v,R_b$. Add one to each owner's payoffs at every exit, keeping the running payoff zero. The pairwise joining rewards all vanish in centered units. The condition $KN>8L$ holds.

For completeness, $G$ passes the usual singleton degree and path tests. The six pair determinants in lexicographic order are $-40,-72,12,9,-4,5$, the four triple determinants are $-288,113,167,181$, and $\det G=3418$. Thus a nonzero homogeneous complementarity point would have singleton support, which each column's strictly negative recipient excludes. At the regular target $d=(19,97,877,2287)$, solve each principal system $G_{TT}x_T=d_T$ and check positivity of $x_T$ and $G_{T^cT}x_T-d_{T^c}$. In the same pair, triple, full order the signs of the smallest coordinate of these combined vectors are
\[
 (-,-,-,-,-,-),\qquad (-,-,-,+),\qquad - .
\]
For a direct check their values are $-88471/40,-191873/72,-72349/12,-24071/9,-72969/4,-20312/5$, then $-172571/144,-968356/113,-830810/167,20312/181$, then $-268047/1709$. The only contributing support has degree $+1$. Singleton supports cannot attain a strictly positive target. The edges carrying opposite reciprocal signs form the undirected path $u,b,a,v$. In particular the directed-switch test gives no triangle or quadrilateral. These checks place the matrix on the surviving singleton branch. [Degree test](../revisit/UNIVERSAL_REDUCED_SINGLETON_DEGREE.md) · [Finite singleton path test](../revisit/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md)

## Every sure opening and every proper stationary face

The [exhaustive sure-opening scalar tests](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#all-sure-openings-on-the-residual-template) leave only sole $v$ or sole $b$, since $KN>8L$. All singleton signs are strict, each row has a weak blocker and each column has a negative recipient as required there.

For sole $v$ set $H=1/R_b$, and let $Y$ be the unique root in $(0,\min(33/10000,KH/9))$ of
\[
 (K-9Y/H)(N-R_uY)=8L.
\]
The residual, left minus right, is positive at $Y_-=266/10^6$ and negative at $Y_+=267/10^6$. The exact sure-owner comparison requires $5H/Y+Y+(R_vH-4)8/(N-R_uY)\ge0$. As $R_vH-4<0$, an upper bound is
\[
 5H/Y_-+Y_++(R_vH-4)8/(N-R_uY_-)
 =-943425987907/88573079000000.
\]
For sole $b$ put $C=1/L,E=4/R_v$. Its positive root solves $3X^2+NCX-R_uCE=0$. At $X_+=144/10^6$ the residual is $4297/3653320312500>0$. The sure gain is at most $4X_+^2-C-5E+R_bCE=-31587013/19484375000000<0$. Both tests use the actual minimal refusal payoff after a blank, so alternative punishments cannot repair these inequalities.

No one- or two-identity vanishing-regret absorbing sequence exists by the [complete pair test on this support](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#original-table-and-stationary-triple). For a proper stationary triple that omits $u$, player $b$ receives strictly positive passive singleton terms from $v,a$ and has zero forced offer. On the triple omitting $v$, player $u$ has the same strict comparison from $a,b$. On the triple omitting $b$, player $v$ receives strictly negative passive singleton terms from $u,a$ and has zero forced offer. In each case indifference is impossible.

On the remaining triple $uvb$, the stationary $v,b$ comparisons require odds $(4t/5,16t/5,0,t)$. The $u$ comparison gives $t=113/528$. The passive guard of $a$ is exactly
\[
 K\le \frac{35}{(4/5)(16/5)t h}+\frac{Lt}{h},
 \qquad h=1-\frac{1}{(1+4t/5)(1+16t/5)(1+t)}.
\]
The right side is $1297072750094725/199496165044<6502$. This excludes the last proper three-owner stationary profile. [Original three-owner indifferences](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#original-table-and-stationary-triple)

## A finite certificate on the four-dimensional cube

For an original product row with probabilities $q_j$, sample two independent copies $S,T$ of its quitter set. Write the empty centered reward as zero. The polynomial
\[
 F_i(q)=\mathbb E\left[Z_i(S\setminus i)
       -\mathbf1_{T\setminus i\ne\varnothing} Z_i(S\cup i)\right]
\]
is the passive one-row payoff minus the true forced offer times the rival exit probability. Under positive proper hazards, Never gives the passive one-row payoff divided by that rival exit probability. Each interior player must therefore have $F_i=0$. The calculation excludes all common zeros except the blank vertex on the entire closed cube.

Here are the full reproduction instructions. The standard-library Python program [W21 six-price stationary exclusion](../experiments/ASTRA_ORDERED_DEBT__W21_SIX_PRICE_STATIONARY_EXCLUSION.py) runs with

```
python3 math/experiments/ASTRA_ORDERED_DEBT__W21_SIX_PRICE_STATIONARY_EXCLUSION.py
```

Its initial reparametrization is $q_j=\tau_j r_j/(1-r_j+\tau_j r_j)$ with $\tau=(1/64,1,1/64,1)$. Each coordinate map is an increasing bijection of $[0,1]$. Multiply $F$ by the common positive denominator $\prod_j(1-r_j+\tau_j r_j)^2$. For each of the two independent samples record the total number $c_j\in\{0,1,2\}$ of quits by $j$. Conditional on the counts, all ordered outcomes have the same weight; the coefficient in the tensor Bernstein basis of degree two per coordinate is the average of their four fields times $\prod_j\tau_j^{c_j}$. The program multiplies all coefficients by $16$ to replace the per-outcome weights by $\prod_j \tau_j^{c_j}2^{\mathbf1_{c_j\ne1}}$ and clears a common rational denominator.

Put $M=G\operatorname{diag}(\tau)$. Append the four constant linear combinations $M^{-1}F$ and their sum to the original four fields, all with the same cleared denominator. A box closes if one resulting row has all Bernstein coefficients strictly positive or all strictly negative. At the origin we allow a zero corner coefficient in the last row when every other coefficient is positive. Every point except that vertex assigns positive Bernstein weight to at least one other coefficient. Bisect cyclically in the four coordinates. For any univariate degree-two fiber $(a,b,c)$ the integer child fibers, multiplied by four, are
\[
 (4a,2(a+b),a+2b+c),\qquad (a+2b+c,2(b+c),4c).
\]
The program closes the resulting binary tree after inspecting **20,117 boxes to depth 39**. Every test uses exact integers. The tree excludes positive proper four-player indifference at these prices.

At these original positive own levels even a sequence of stationary profiles with vanishing regret is impossible. Pass to convergent probabilities. If two or more limiting coordinates are positive, each owner has positive limiting rival exit probability. The passive long-run value and immediate offer are continuous, and local obedience in the limit would yield one of the exact profiles already excluded. If exactly one limiting coordinate $j$ is positive, a hostile recipient $i$ has limiting passive payoff $G_{ij}<0$, prescribed payoff $G_{ij}$ and immediate offer zero in centered units. If all coordinates tend to zero through nonzero rows, normalize by their sum and pass to a simplex limit $d$. The prescribed payoff tends to $(Gd)_i$ and immediate quitting to zero. Thus $Gd\ge0$. For $0<d_i<1$, Never tends to $(Gd)_i/(1-d_i)$ in centered units, forcing $(Gd)_i=0$. A unit vector $d$ has a hostile recipient. Any remaining $d$ would give the nonzero homogeneous complementary point excluded above. An identically blank row has a strict solo deviation at the chosen common positive own levels.

## The two previous proper three-date calendars

First consider the date order $(uv),a,b$. The [pair followed by two solos](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#a-three-date-equilibrium-on-the-six-entry-frontier) uses the positive $a$ inverse-column masses normalized to $b=1$,
\[
 (x,y,w,1)=(195,215,113,272)/272 .
\]
Indeed indifference sets the native values of the mates to zero at their pair date, $b$ to zero there by its preceding solo, and $a$ to zero on its own solo and the following $b$ date. Summing rewards in one period gives the three zero rows of $G(x,y,w,1)^\top$ and $-1+\rho D=0$ with $D=9(x+y)=1845/136$. Independence on the pair date gives joint mass $P$ as the unique positive solution of
\[
 xy=P\left[w+1+\frac{\rho}{1-\rho}(x+y+w+1+P)\right].
\]
Owner $a$'s quiet guard there is $KP\le D$. Substituting $P=D/K$ gives left minus right $6904605355113/12239261900800>0$. Hence the required $P$ is too large. This excludes any proper three-date period with exactly those supports in that order.

Next consider $(uva),b,(uvb)$, the other [three-date schedule](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#an-exact-three-date-equilibrium-with-two-different-triple-dates). Write $S$ for the solo-$b$ probability and $X,Y,W$ for the first-date odds of $u,v,a$. Their active comparisons give $X=(4S-W)/5$, $Y=(3S+8W)/8$: $u,v$ have zero forced offers at each triple date, and strictly positive singleton rewards $3,4$ on the solo date. Write $W=wS,X=xS,Y=yS$. Thus
\[
 x=(4-w)/5,\quad y=3/8+w,\qquad B=5w-4x+y .
\]
At the first triple date the quiet $b$'s passive value, after multiplying by $(1+X)(1+Y)(1+W)$, equals $BS$; the blank continuation on the following solo date is zero by its indifference. Its quiet guard requires $R_bxywS^2\le B$. In particular $113/272<w<4$.

Let $A_\beta$ be the passive value of $a$ at the second triple date. It is positive. Indeed for odds $(U,V,T)$ there the $v,u$ equations give $U=4T/5$, $V=3T/(8-NT)$, so $9U+9V-T>0$. Its other numerator terms are $LUVT$ and the nonnegative next first-date forced offer of $a$. The active first-date $a$ comparison is
\[
 KXY=9X+9Y-S+(1-S)A_\beta.
\]
It follows that $KxyS\ge9(x+y)-1>0$. Combining the two guards would require
\[
 R_b w[9(x+y)-1]^2-K^2xyB\le0 .
\]
The polynomial on the left is cubic in $w$. Its four Bernstein coefficients on $[113/272,4]$ in increasing order are
\[
 18110777795875/157216,\quad 1145327880375/4624,\quad
 349647226625/544,\quad 10343827750 .
\]
All are positive. This excludes the entire proper period with the specified supports, independently of the sufficient constants in its construction.

The stationary exclusions and these two period exclusions concern different candidate strategy classes. Neither a positive stationary regret gap nor the strict inequalities on the two periods imply a positive gap over arbitrary original stopping laws. The three-date equilibrium using two fully mixed dates is checked separately, and the next section proves its four identities are necessary.

## A three-identity criterion over the whole two passive-withdrawal supports

Use any hard W21 singleton matrix and $(u,v,a,b)=(1,0,2,3)$. Keep **all six prices independently positive**, with $N=Z_u(vb)$ passive, and allow either $L=Z_a(uvb)$ passive ($\ell=1$) or $-L=Z_a(I)$ participating ($\ell=0$). Use positive coefficients
\[
G_{uv}=-m,\quad G_{vu}=-n,\quad G_{ub}=c,\quad G_{vb}=d,\quad
G_{bu}=-k,\quad G_{bv}=l,\quad G_{au}=h,\quad G_{av}=i,\quad G_{ab}=-j.
\]
Put $\alpha=d/n,\beta=k\alpha/l,D=m\beta-c>0,W=h\alpha+i\beta-j>0$ as in the [three-player ray proof](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#original-table-and-stationary-triple), and $t=D/(N\beta)$, $H=1-1/[(1+\alpha t)(1+\beta t)(1+t)]$.

When $KN>mL$, an absorbing vanishing-regret sequence with at most three first-quitter identities exists **if and only if**
\[
 (K-(1-\ell)Lt)H\ \le\ \ell Lt+\frac{W}{\alpha\beta t}.                 \tag{1}
\]
Here omission means that the probability that the first exit contains the fourth owner tends to zero. One may equivalently allow the prescribed perpetual survival probability to tend to zero. An exact stationary equilibrium on $uvb$ supplies the affirmative branch, with unrestricted behavioral deviations and arbitrary signed own levels. When (1) fails, **every** nearly absorbing vanishing-regret sequence requires all four identities. This latter implication does not require the existence of such a sequence. In particular our six-price table requires four. For $KN\le mL$ the [two-sure construction](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md) uses $u,v$ sure, $a$ quiet and only $b$ mixing. Its interval $K/(K+L)\le q_b\le m/(m+N)$ is nonempty. Every named-pair test fails on the full support at all positive prices. Thus on the entire price orthant exact rank three occurs precisely when $KN\le mL$ **or** (1) holds.

### Material joint dates in an arbitrary input

Assume an approximating sequence on at most three owners. On the present supports the [rank exclusions](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#twelve-supports-on-which-all-four-first-quitter-identities-are-necessary) leave only $uvb$. In particular omission of $b$ is impossible since $v$ has two strictly negative singleton receipts on $uva$ and all its higher receipts there vanish. We use three quantitative facts already established in that proof. At every fixed positive lower bound for initial survival, conditional full regret, $a$'s conditional incidence and perpetual probability vanish uniformly. There are constants $\gamma,z_*>0$ independent of the survival floor such that, eventually above each fixed floor, all four Continue probabilities are at least $\gamma$, and each of $u,v,b$ has conditional future singleton probability at least $z_*$. This uses the failure of the pair tests and the fact that any possible sure opening has positive incidence of all four owners. Thus $a$'s own probability of quitting at any of these reached dates vanishes too. We center values at their original own levels throughout.

On every such suffix the actual assigned values of $u,v,b$ are at least $-o(1)$ by the immediate Quit tests. Their immediate offers are $o(1)$, since all their nonzero participating edits require $a$. The sum over dates of reached prescribed quit probabilities times the corresponding nonnegative losses of choosing Quit over the full cap is at most the initial full regret. This is the telescoped first-action cap inequality, equally valid on a suffix at relative reach one.

Write $X,Y,Z$ for the conditional probabilities of singleton $u,v,b$ and $J$ for that of exactly $vb$. On an entire suffix the three assigned values, in order $u,v,b$, are
\[
 -mY+cZ+NJ+o(1),\qquad -nX+dZ+o(1),\qquad -kX+lY+o(1).
                                                               \tag{2}
\]
All errors here are bounded by constants times the disappearing probabilities of $a$ and perpetual play. From any fixed reached start, some later date at uniformly positive relative survival has $v$'s assigned value $o(1)$. Indeed there is at least $z_*$ subsequent participation by $v$; the part after relative survival falls below $z_*/2$ contributes at most $z_*/2$. On the rest select a $v$-quit action of cap loss $o(1)$ by the preceding sum. At this date $X=\alpha Z+o(1)$ and $Y\ge\beta Z-o(1)$, so (2) gives $NJ\ge DZ-o(1)\ge Dz_*-o(1)$.

Fix $0<\theta<1$ sufficiently small, and mark a date when **both** $q_v,q_b\ge\theta$. The preceding suffix contains such a date at uniformly positive conditional survival. Indeed before its relative survival falls below $Dz_*/(4N)$ the discarded tail costs at most that number, and all dates with $\min(q_v,q_b)<\theta$ together contribute at most $\theta$ to $J$. For this last bound, the sum of the reached larger hazard at each date is at most one, by comparison with the probability of any exit. Take $\theta<Dz_*/(4N)$. Thresholds may always be decreased, and $Dz_*/N\le1+o(1)$ under the assumed sequence.

At every marked date above a fixed survival floor all three designated hazards are bounded below. For $u$ this follows from $v$'s own active comparison. If $q_u$ were arbitrarily small, its nonnegative successor up to $o(1)$, the positive $b$ singleton with $q_b\ge\theta$, and $q_a=o(1)$ would make $v$'s Wait action strictly positive. Both of $v$'s actions have bounded positive prescribed probability there, whereas its Quit offer tends to zero. The uniform regret excludes this. Thus all three assigned native values tend uniformly to zero at marked dates. Successor survival is at least $\gamma^4$ times the date's survival. Applying the previous marked-date existence after that successor, the first and each of any **fixed finite number** of subsequent marks lie above a common positive initial survival floor, independent of the sequence index. Dates and intervening physical durations may vary with the input.

### Between two marks

Take the open interval of dates between consecutive marks above this floor. On a remaining suffix of this interval use $X,Y,Z,J$ for probabilities of the same four exits **before the next mark**, conditional on survival to the suffix start. The three payoff identities (2) still hold: the blank continuation at the next mark has native vector $o(1)$ in these rows. On each unmarked date the contribution to $J$ is at most $\eta$ times the sum of the contributions to $Y,Z$, with $\eta=\theta/(1-\theta)$. For example, if $q_b<\theta$ the $vb$ and solo $v$ probabilities have ratio $q_b/(1-q_b)$, including the identical blank factors for $u,a$. The same comparison with solo $b$ applies if $q_v<\theta$. Hence $J\le\eta(Y+Z)$ on **every** remaining suffix. Nonnegativity up to $o(1)$ of the $u,b$ values gives
\[
 (m-N\eta)Y\le(c+N\eta)Z+o(1),\qquad kX\le lY+o(1).
\]
In particular $v$'s assigned value there is at least
\[
 \left[\frac{d(m-N\eta)}{c+N\eta}-\frac{nl}{k}\right]Y-o(1).
\]
The bracket is strictly positive for sufficiently small fixed $\theta$ because $D=m k d/(ln)-c>0$.

It follows that the total $v$ participation between the marks tends to zero. Otherwise accumulate the first half of that participation mass in chronological order, including the date that crosses half. Every selected date then still sees at least half the interval's original participation remaining, including itself. On the retained interval every date has all Continue probabilities bounded below by $\gamma$, so its conditional remaining singleton $Y$ is at least $\gamma^3$ times that half. The preceding positive lower bound for $v$'s payoff gives a uniform positive loss on choosing Quit at all selected dates, contradicting the total cap-loss bound. Taking the full interval, $kX\le lY+o(1)$ and the same singleton-to-participation comparison remove all $u$ participation as well. The omitted $a$ is already negligible. Thus along a subsequence the only limiting exit between these two marks is solo $b$, with probability $p$ conditional on surviving the first mark. All remaining mass $1-p$ reaches the next mark; it is bounded away from zero for the finitely many intervals under discussion.

### The required increase at a marked date

Pass to limits for any fixed finite list of consecutive marks. At one such mark let $x,y,z$ be the odds of $u,v,b$, and let $p$ be the intervening solo-$b$ probability just obtained. The three successor native values are $(cp,dp,0)$ because the next mark gives zero in these three rows. At the current mark they all mix with positive proper hazards. Their Wait comparisons with their zero immediate offers give
\[
 -nx+dz+dp=0,\qquad -kx+ly=0,\qquad -my+cz+Nyz+cp=0 .
\]
Consequently $x=\alpha(z+p),y=\beta(z+p)$ and $N\beta z=D$, since $z+p>0$. In particular **every marked date has the same $b$ odds $t$**, even when the intervening probability $p$ varies.

Set $s=t+p$, $E=(1+\alpha s)(1+\beta s)(1+t)$, and let $A,A'$ denote the limiting actual native values of $a$ at this and the next marks. Its prescribed accounting and immediate Quit comparison give
\[
 E A=Ws+\ell Lxy t+(1-p)A',\qquad E A\ge [K-(1-\ell)Lt]xy .
\]
The first equation includes $-jp$ from the intervening solo $b$ and $-jt$ from the current singleton. On forcing Quit the additional $K$ is obtained against $uv$, and in the participating implementation $-L$ against $uvb$. These are comparisons at the original table. Therefore
\[
 (1-p)(A'-A)\ge xy\left[(K-(1-\ell)Lt)
       \left(1-\frac{1-p}{E}\right)-\ell Lt-\frac{W}{\alpha\beta(t+p)}\right].
\]
If (1) fails, $K-(1-\ell)Lt>0$, the bracket at $p=0$ is strictly positive, and it only increases with $p\in[0,1)$. Moreover $xy\ge\alpha\beta t^2>0$. Every mark thus increases the bounded native payoff by a fixed positive amount before the next mark. Choosing a fixed number of marks greater than the possible payoff range divided by that increase contradicts boundedness. This proves necessity. Conversely (1) is exactly the original quiet-$a$ guard at $p=0$, so the known stationary triple supplies sufficiency, including equality.

At the displayed six-price point the negative decision and the independently certified three-date equilibrium give **exact rank four**. This exact rank and the positive stationary regret gap persist for common positive own payoffs on an open neighborhood in the full original payoff space. Indeed a vanishing-regret, nearly absorbing sequence on three fixed labels along converging tables would also work at their limit: each change in an original payoff by at most $e$ moves each unilateral gain by at most $2e$. Take a subsequence to fix the omitted label. The same comparison preserves the strictly positive stationary regret gap locally. The three-date proof supplies original existence throughout a possibly smaller open neighborhood. Neither necessity criterion decides four-player existence on the whole remaining region of either support. [Three-date return and perturbation](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md)

## A finite named-omission decision with 32 arbitrary higher rewards

At the same hard W21 singleton data hold fixed **only the twelve internal higher rewards on $T=uvb$** received by $u,v,b$ when $a$ is absent: keep $Z_u(vb)=N>0$ and set the other eleven to zero. All 32 remaining higher rewards may be arbitrary real numbers, as may all own levels. The following finite original-payoff test decides whether an absorbing vanishing-regret sequence can omit $a$. It includes equilibria which use $a$ in an off-path punishment.

First accept if one of the three [complete named-pair tests](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair) for a pair in $T$ succeeds, or if a [sure opening with $a$ quiet at original punishment](CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED.md#the-quantities-that-depend-only-on-the-fixed-entries) is possible. Both are finite original-table tests. On the complement accept exactly when the following two scalar inequalities have a common solution $0\le p<1$.

Use $t,\alpha,\beta$ above and set $(x,y,z)=(\alpha(t+p),\beta(t+p),t)$. For $B\subseteq T$ write $w_B=\prod_{j\in B}(x,y,z)_j$ in role order $u,v,b$, with empty product one. Put
\[
 E=(1+x)(1+y)(1+z),\quad P(p)=\sum_{\emptyset\ne B\subseteq T}w_B Z_a(B),
 \quad Q(p)= E^{-1}\sum_{B\subseteq T}w_B Z_a(B+a).
\]
Thus $Q(p)$ is the immediate offer against a genuine product row. Write $g=G_{ab}<0$ and $J=Z_a(ab)$. Define
\[
 C(p)=\frac{P(p)+g p}{E-1+p}.
\]
The two comparisons are
\[
 C(p)\ge Q(p),\qquad p=0\quad\text{or}\quad
      p g+(1-p)C(p)\ge p\min(J,0).                                  \tag{3}
\]
The denominator of $C(p)$ is positive. In particular the remaining test uses univariate polynomials and the eleven outsider rewards, with no search over stopping laws. The 21 unseen coordinates may enter the original punishment tests. This supplies the previously missing common-calendar decision on this internal slice of the [named-omission fiber](CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED.md).

For necessity take an input omitting $a$ on the complement of the initial finite tests. In the marked-date proof above the active rows were used only through their receipts on $T$ and the vanishing incidence of $a$. The same estimates therefore apply, including to the original immediate offers: the additional terms from forcing Quit require a current draw by $a$ and hence vanish uniformly on each fixed reached region. The uniform properness argument needs exactly the excluded sure openings **with $a$ quiet**. The lower participation margin for all three owners in $T$ needs only the excluded pairs contained in $T$: otherwise there is a subsequence which omits $a$ and also one of those three. All singleton lower bounds and subsequent extraction steps follow as before. The lower bound on the relative survival to the next mark depends only on the fixed table, by the explicit $z_*,\gamma,\theta$ construction. It is uniform across the ranks of the chosen marks, even though the lower bound on their initial survival decays with rank.

By diagonal subsequence obtain an infinite list of limiting marked values $A_n$ for $a$, and probabilities $p_n\in[0,1-\sigma]$ of sole $b$ in the intervening blocks with some $\sigma>0$. The current odds use $p_n$ as above. Direct original accounting gives
\[
 E(p_n) A_n=P(p_n)+g p_n+(1-p_n)A_{n+1},\qquad A_n\ge Q(p_n).
\]
If $p_n>0$ there is at least one intervening physical date eventually. At its start $a$'s assigned value tends to $g p_n+(1-p_n)A_{n+1}$, and the $u,v$ hazards there tend to zero because their entire interval incidence vanishes and the reaches are bounded below. Along a further subsequence the $b$ hazard on that first date tends to some $h\in[0,p_n]$, giving $a$ the limiting immediate offer $Jh\ge p_n\min(J,0)$. This yields the necessary second comparison with $A_{n+1}$ on the left.

Let $A^*=\sup_n A_n$. Select indices whose values approach $A^*$ and pass to $p_n\to p\in[0,1-\sigma]$. The same argument permits a constant selection if the supremum is attained. Since $A_{n+1}\le A^*$ and the coefficient on it is nonnegative, the accounting identity gives $A^*\le C(p)$ and $Q(p)\le A^*$. If $p>0$ the limiting solo comparison gives $p g+(1-p)A^*\ge p\min(J,0)$. These are (3).

Conversely repeat the proper $uvb$ row with the stated odds and, following each such row, a $b$-only phase of total conditional absorption $p$. Omit that phase entirely if $p=0$. The three active recipients' values are zero on the marked row, and $(cp,dp,0)$ on entering the solo phase. Their exact comparisons follow from the three indifferences already proved, from the positive singleton rewards $c,d$ of the waiting mates, and from their zero offers against a solo $b$. The absent observer's assigned marked value is exactly $C(p)$. Its full-row guard is the first comparison in (3).

When $p>0$ and $J\le0$, use a single solo date with probability $p$. Its observer guard is exactly the second comparison. When $p>0$ and $J>0$, that comparison says the observer has nonnegative value at the phase entrance. As $g<0$ this implies $C(p)>0$, and thus $r g+(1-r)C(p)\ge0$ at every remaining phase mass $0\le r\le p$. Split the phase into $k$ equal conditional hazards $1-(1-p)^{1/k}$. The observer's immediate offer on each is bounded above by $J[1-(1-p)^{1/k}]$, tending to zero. Every deterministic deadline therefore gains at most this one-date error, uniformly in the number of periods, since before its first Quit the observer agrees with the prescription. Other owners' comparisons are exact on each refinement. Every unilateral replacement faces a recurring rival on the full row, so the terminal comparisons and the fixed target transfer to the original uniform-payoff problem at all signed own levels. The coarse marked payoff is independent of $k$.

This decision concerns the one named omission $a$. On the full 32-coordinate fiber a different omission or a return using all four remains a separate existence problem.

The positive-$p$ branch can supply a named omission that the stationary triple and every sure opening on $T$ miss. At the printed integer W21 singleton matrix, take $K=L=1$, $N=15$, both withdrawals passive, the three grand prices arbitrary and positive, and additionally $J=Z_a(ab)=16$. All remaining edits vanish. Starting from the original six-price template, raising this single receipt of the absent owner only makes its waiting tests harder at stationary products or sure openings on $T$. The initial template has no passing named pair and, since $KN>mL$, no sure opening supported on $T$. For the pair exclusion along general calendars one can also use the complete named-pair test: its singleton, sure, and proper comparisons for a quiet $a$ can only tighten. None of the three retained players' own receipts or refusal punishments changed.

Here $(\alpha,\beta,W,t)=(2,4,4,1/20)$, $g=-2$. With $J$ left as a variable, the first guard in (3) at $p=0$ requires $J\le135433/9650<16$. On the other hand at $p=1/10$ that guard is $J\le45789/2675>16$, and the solo entrance value is $971/4280>0$. Divide this solo phase into ten dates of equal unconditional absorption $1/100$ relative to its entrance. Each actual hazard is at most $1/90$, so its observer offer is at most $16/90<971/4280$. All ten quiet guards hold strictly. The resulting eleven-date period is an exact original equilibrium omitting $a$ for every choice of those three positive grand prices. The preceding argument establishes the need for nonstationarity among equilibria with the designated omission; another equilibrium may use the fourth owner.
