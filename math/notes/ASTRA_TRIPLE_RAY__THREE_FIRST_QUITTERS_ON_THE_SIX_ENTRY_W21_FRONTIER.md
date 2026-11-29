# Three first quitters on the six-entry W21 frontier

At every hard W21 singleton magnitude an explicit stationary equilibrium uses precisely players 0, 1 and 3 on part of four of the sixteen exceptional six-position supports. The upper bound on player 2's triple reward grows quadratically with a positive passive withdrawal or linearly with a negative participating withdrawal, independently of the three grand rewards. An explicit family satisfies the bound while every sure opening fails. All sixteen templates fail the complete two-first-quitter test. Under the strict inequality which excludes two sure quitters, a separate argument rules out either mate staying quiet in **any** three-first-quitter approximation. These are ordinary mathematical results. Existence on dense W21 and on the full six-entry templates remains open.

The [four-owner construction](#a-four-player-stationary-return-for-every-triple-and-grand-withdrawal-price) subsequently covers the whole positive $(K,L,R_v)$ region under two explicit bounds depending only on the singleton matrix and withdrawal $N$. The [first-quitter lower bound](#twelve-supports-on-which-all-four-first-quitter-identities-are-necessary) requires all four owners on twelve supports when $KN>(-G_{uv})L$, and identifies rank four in the known positive subfamilies there. Independent checks of the three-owner ray, the support lower bounds and the four-owner construction are in the [scoped review](../feedback/ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER__BY_ASTRA_ORDERED_DEBT.md).

The [all-price three-identity criterion](#exact-three-identity-test-for-every-participating-withdrawal) and its passive-withdrawal counterpart decide three-owner equilibrium throughout all sixteen supports. The [large-withdrawal stationary thresholds](#two-scalar-thresholds-for-the-large-withdrawal-on-four-other-supports) give original four-owner equilibria beyond the earlier three-date schedules and delimit families requiring nonstationary strategies.

At the printed singleton magnitude, on the support with $(u,v,a,b)=(1,0,2,3)$, passive $N$ and participating $L$, the [bounded-withdrawal theorem](#every-bounded-passive-withdrawal-including-its-zero-limit) gives existence at large $K$ independently of all four other prices. For unbounded $N$, the [balanced-corner theorem](#the-balanced-corner-with-a-smaller-grand-reward-for-the-second-mate) gives all $N,L,R_v,R_b>0$ once $K$ is sufficiently large and $R_u\le C(1+N^2)$, for each fixed $C$. The [quadratic-withdrawal range](#every-grand-price-when-the-entrant-reward-dominates-the-square-of-the-withdrawal) also allows all four other prices independently when $N^2/K$ is sufficiently small. The [balanced two-date return](#the-balanced-two-date-return-and-compact-scaled-prices) forces a possible high-$K$ failure to have $K$ comparable to $N^2$ and each of $L,R_u,R_v,R_b$ comparable to $N^3$.

## Original table and stationary triple

Use the **printed** W21 labels. Thus the singleton comparisons have signs

```
0 - - +
- 0 + +
+ + 0 -
+ - + 0
```

Write $G_{ij}=r_i(j)-r_i(i)$, and $Z_i(T)=r_i(T)-r_i(i)$ for a nonempty first exit. Each of the four private clocks can be replaced by an arbitrary behavioral strategy. Signed own levels are free. The [six-entry theorem](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md) leaves the following sixteen labeled supports at this matrix. The mutually negative mates are 0 and 1. Name the withdrawing mate $u$, the other $v$, the rewarded entrant $a$ and the other outsider $b$. There are two choices for $u$, two for $a$, and two implementations of each withdrawal. The six positive magnitudes specify

- $Z_a(uva)=K$, and $Z_i(I)=R_i$ for $i=u,v,b$.
- Either $Z_a(uvb)=L>0$ or $Z_a(I)=-L<0$. Write $L_p,L_n$ for the respective positive magnitudes, assigning zero to the unused one.
- Either $Z_u(vb)=N>0$ or $Z_u(uvb)=-N<0$.

Unspecified higher rewards vanish. For all $16$ choices the minimum possible number of first quitters is at least three whenever an absorbing approximate equilibrium exists. Indeed all pair joining rewards are zero and every column has a negative singleton recipient, excluding all singleton intervals. The strict reciprocal singleton comparisons exclude every proper pair and every partially mixed partner of a sole sure owner. For a sure pair other than $01$, some member prefers withdrawing for a positive singleton. At $01$ the outsider $a$ wants to join for $K$. This exhausts the [three alternatives on a named pair](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair).

Take $(u,v,a,b)=(1,0,2,3)$, covering four of the sixteen supports. Write

$$
 \alpha=\frac{G_{vb}}{-G_{vu}},\quad
 \beta=\frac{-G_{bu}}{G_{bv}}\alpha,\quad
 D=-G_{uv}\beta-G_{ub},\quad W=G_{au}\alpha+G_{av}\beta+G_{ab}.
$$

On the hard matrix branch both $D,W$ are strictly positive. To check this, $G^{-1}e_a>0$ and $\det G>0$ by the [positive-axis proof on all six-entry chambers](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#a-positive-axis-throughout-all-six-entry-sign-chambers). The cofactor at $a$ gives $0<\det G_{uvb}=(-G_{vu})G_{bv}D$. Normalize $G^{-1}e_a$ to $x_b=1$. The $v$ equation gives $x_u<\alpha$ since $G_{va}<0$. The $b$ equation gives $x_v<\beta$ since $G_{ba}>0$. Both mate singletons are positive for $a$, so $W>(Gx)_a>0$. If the cited hard-matrix necessities fail, every completion already has UE, without a claim on its rank.

Use stationary odds $(p_u,p_v,p_a,p_b)=(\alpha t,\beta t,0,t)$. Set

$$
 h_u(t)=1-\frac{1}{(1+\beta t)(1+t)},\qquad
 h_a(t)=1-\frac{1}{(1+\alpha t)(1+\beta t)(1+t)}.
$$

For a passive $N$ put $t=D/(N\beta)$. For a participating $N$ let $t$ be the unique positive solution of $N\beta t h_u(t)=D$. The latter left side increases continuously from zero to infinity. The exact quiet guard is

$$
 K\ \le\ \frac{W}{\alpha\beta t h_a(t)}
       +t\left(L_n+\frac{L_p}{h_a(t)}\right).                 \tag{1}
$$

To verify it, for each recipient divide its passive native one-row receipt $P_i$ and its forced native Quit offer $Q_i$ by its positive rival blank probability. At positive rival hazards the stationary field is $P_i-h_i Q_i$, where $h_i$ is the one-row rival exit probability. The scaled $v,b$ fields vanish by the definitions of $\alpha,\beta$. The $u$ field divided further by $t$ is $-D+N\beta t$ or $-D+N\beta t h_u(t)$ according to the withdrawal. The scaled $a$ field divided by $t$ is

$$
 W+L_p\alpha\beta t^2-h_a(t)\alpha\beta t(K-L_nt).
$$

This is nonnegative precisely in (1). These calculations also give uniqueness of the stationary odds on the indicated three-player support with all its hazards strictly below one. The $v,b$ equalities first force the ray and the $u$ equality fixes the scale. Every finite deadline interpolates between the stationary passive value and the immediate offer. All three active owners are indifferent, the quiet owner prefers waiting, and a unilateral replacement always faces geometric rival absorption. Adding back the signed own levels gives a fixed original uniform-equilibrium payoff, the conditional mean exit reward of this one row. The two-owner exclusions make its minimum rank exactly three.

In a counterexample on these four supports (1) must therefore be **strictly reversed**, in addition to all existing exclusions. The other twelve supports are unrestricted by this ray. None of the sixteen entire supports is removed by this result. To see the growth rate without using $L$, let $N\to\infty$. For passive $N$ the first term on the right of (1) is asymptotic to

$$\frac{W\beta}{\alpha(1+\alpha+\beta)D^2}N^2.$$

For participating $N$ it is asymptotic to

$$\frac{W(1+\beta)}{\alpha(1+\alpha+\beta)D}N.$$

The same construction tolerates arbitrary payoffs to the three active recipients on the 21 higher positions containing $a$ in their rows. They are never tested by that recipient's deviation because $a$ is quiet. The eleven higher rewards of $a$ itself may likewise be changed subject to its single stationary comparison, evaluated at the displayed odds. These extensions give existence, with the minimum-rank assertion only where the six pair tests still fail.

## A family beyond all sure openings

Take printed W21 with rows $(0,-1,-1,2)$, $(-1,0,2,1)$, $(1,1,0,-2)$, $(1,-2,1,0)$. Then $(\alpha,\beta,D,W)=(2,4,3,4)$. Use passive $N$, $K=N^2/16$, $R_b=3KN/10$, $L=3R_b$ and $R_u=R_v=1$. Either implementation of $L$ works. The first term alone in (1) is asymptotic to $(8/63)N^2>K$. All sufficiently large finite $N$ therefore give exact rank three. The marked triple price exceeds every fixed small-price bound on this same singleton matrix.

The [exhaustive sure-opening tests](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#all-sure-openings-on-the-residual-template) leave only sole $v$ and sole $b$ since $KN>L$. For sole $v$, its three rivals' required odds $X,Y,Z$ (respectively $u,a,b$) satisfy

$$Z=(N-Y)^{-1},\qquad Y=(K-LZ)/R_b,\qquad X=1/(R_bY).$$

From $0<Y<K/R_b=10/(3N)$ one gets $NZ\to1$, $NY\to1/3$ and $NX\to0$. The sure owner's gain numerator is $X+Y-2Z+Z/R_b$, whose product with $N$ tends to $-5/3$. For sole $b$ put $C=2/L$, $E=2/R_v=2$. Its positive root satisfies $X^2+NCX=R_uCE$, so $X^2\le4/L$. Its gain numerator $2X^2-C-E+R_bCE$ tends to $-2/3$. Thus no sure opening passes.

## Two unavoidable first-quitter identities

Suppose $KN>(-G_{uv})L$ in **any** of the sixteen W21 templates. Every possible sure opening at the true original punishment vector then uses all four owners with positive first-exit incidence, by the same sure-opening classification. No sequence of vanishing full regret and vanishing perpetual survival with one omitted first-quitter identity can asymptotically omit 0 or 1. If $a=3$, it cannot omit 3 either. Consequently the only possible three-identity support in that assignment is $013$. The claim refers to first-exit participation, including simultaneous exits. The necessary support alone does not give an equilibrium.

Here is the general implication used. Assume all six named-pair tests fail. Fix a triple $T$ with omitted owner $o$, suppose no sure Nash opening at original punishment has support contained in $T$, and suppose one $i\in T$ has native payoff zero on every subset of $T$ containing $i$, nonnegative on the pair $T-i$, and strictly positive on both rival singletons in $T-i$. Then $T$ cannot carry a sequence of absorbing private calendars of vanishing regret whose first-exit incidence of $o$ vanishes. The same is true with perpetual survival merely tending to zero. Entries involving $o$ are arbitrary.

For a proof, suppose such a sequence exists and let $M$ bound the native rewards and signed own levels. At dates of pre-date survival at least a fixed $s>0$, the conditional full regret is at most the initial regret divided by $s$, by copying the prescribed prefix. The conditional incidence of $o$ and probability of perpetual survival obey the same bound with their own initial quantities in the numerator. There exists $\gamma>0$, independent of $s$, such that for every fixed $s$ all four Continue probabilities at all these dates are at least $\gamma$ for all sufficiently accurate members. Indeed a contrary diagonal sequence with conditional regret and $o$'s conditional incidence tending to zero gives a limiting sure row with $o$ quiet, Nash at the limiting true child caps by the two first-action comparisons. Lowering the continuation to the original punishment vector can only favor a sole sure owner's prescribed action and has no effect on owners facing a sure rival. Compactness of the bounded row/cap data yields the uniform margin.

Failure of all six pair tests gives some $\delta>0$ such that whenever regret and perpetual survival are sufficiently small at least three first-quitter identities have participation at least $\delta$. Otherwise two fixed labels suffice along a subsequence. Apply this at every suffix of initial reach at least $s$. Both $j,k\in T-i$ then have conditional incidence at least $\delta$, since $o$'s incidence is small. For either rival discard the part beyond the first date at which conditional survival falls below $\delta/2$. The remaining dates all have initial reach at least $s\delta/2$, and carry at least $\delta/2$ of that rival's conditional first-exit incidence. At each such date the probability of its **singleton** is at least $\gamma^3$ times its participation by independence. On exits in $T$ every payoff of $i$ is nonnegative and these two singleton rewards are positive. All other exits and perpetual play have vanishing conditional probability. Thus $i$'s conditional assigned payoff at each date of initial reach at least $s$ exceeds its own level by a common $c>0$ eventually, where $c$ depends on $G,\delta,\gamma$ and can be chosen independent of $s$.

On those same dates $i$'s immediate offer differs from its own level by $o(1)$ uniformly since the only nonzero centered quit rewards require the disappearing $o$, whose hazard there tends uniformly to zero. Thus assigning any positive probability to immediate Quit costs at least $c/2$ per unit of that probability, measured against the full cap. Iterating the two first-action cap inequalities bounds $i$'s total initial regret from below by the sum of these losses weighted by prescribed reach. Its total first-exit incidence before survival falls below $s$ therefore vanishes. Thereafter at most $s$ mass can exit. Sending $s\downarrow0$ eliminates $i$ as a third owner, contradicting the failure of the pair tests. All original signed comparisons here use terminal rewards, so perpetual play contributes $-r_i(i)$ in the centered calculation.

On $T=123$ choose $i=1$, and on $T=023$ choose $i=3$. Their three higher participating rewards and the passive pair vanish inside the indicated face, and both rival singletons are positive. If $a=3$, on $T=012$ use $i=2$ for the same reason. The four-player clock theorem used for the final fixed-target interpretation is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`), and the sign-class reduction is `finFourUniformPayoff_iff_strictClasses` (`Research/Quitting/FinFourCompleteSingletonReduction.lean`). These declarations were inspected without running Lean.

**Remaining question.** On $(u,v,a,b)=(1,0,2,3)$ beyond (1), the same stationary triple gives $a$ a strictly profitable immediate deviation. Can varying the entrant's hazard and the three original hazards together connect that point to a four-player equilibrium before a sure boundary is reached?

## Twelve supports on which all four first-quitter identities are necessary

Assume $KN>(-G_{uv})L$ and the hard W21 matrix conditions, including absence of a continuous singleton path. In each of the eight supports with $a=3$ and the four with $(a,u)=(2,0)$, **every** sequence of nearly absorbing original calendars with full regret tending to zero must give all four owners first-exit incidence bounded below. Consequently all four owners are necessary on twelve of the sixteen templates in this price range, whether or not a sequence exists. For the other four, the stationary construction above realizes rank three when (1) passes. None of these necessity statements supplies existence. As an affirmative calibration on the twelve supports, the three-date theorem with $a=2,u=0$ and $K$ below its singleton threshold already supplies a uniform equilibrium at every hard magnitude, with $N$ chosen large enough that $KN>(-G_{uv})L$. This identifies the exact minimum rank of those solved tables.

Suppose to the contrary that an approximating sequence omits some owner. Take a subsequence with a fixed omitted label. By the preceding section the only possible omitted labels are 2 or 3. With $a=2$ and 3 omitted, player 0's prescribed native payoff on $012$ equals $G_{01}$ times the probability of singleton 1 plus $G_{02}$ times that of singleton 2. Both coefficients are negative, and each singleton probability is bounded below as above. All higher payoffs of 0 on $012$ vanish. Immediate Quit gives original own payoff plus $o(1)$, a contradiction. With $a=3$ and 3 omitted the preceding section already excluded $012$. The candidate triple in every case is therefore $013$.

Write $S_d$ for initial survival to a date $d$. The properness and pair-test arguments above give a single $z_*>0$ such that for **every** fixed $s>0$, eventually the conditional probability of singleton 3 from **every** date with $S_d\ge s$ is at least $z_*$. The same holds for each other member of $013$. Explicitly one can take $z_*=\gamma^3\delta/2$ in the earlier notation. The errors in conditional exit-payoff identities, full regrets, and immediate offers due to the omitted player and perpetual survival tend uniformly to zero on each such range. All are original conditional comparisons centered at the original own level. In the following calculations $X,Y,Z$ denote conditional probabilities of the three specified singleton exits and $T$ the conditional probability of the triple $013$, from the current date onward. Each quantity denotes an actual probability on the input sequence.

**An increase in two rivals' hazards.** At any such date, let $i,j,k$ be the members of $013$ and put $P=q_jq_k$ for the product of the two rival hazards at that date. If $T\ge P+\eta$, with fixed $\eta>0$, some later or equal date has conditional pre-date survival at least $\eta/4$, $q_i>\eta/8$, and $q_jq_k>P+\eta/2$. Indeed $T$ is at most the sum of the conditionally reached products $q_iq_jq_k$. The part after conditional survival falls below $\eta/4$ has triple mass at most $\eta/4$. Dates with $q_i\le\eta/8$ contribute at most $\eta/8$ because the reached $q_jq_k$ sums to at most one. The rest of the dates at which $q_jq_k\le P+\eta/2$ contribute at most $P+\eta/2$, since reached $q_i$ sums to at most one. This proves the assertion; the strict increase makes the date later. A fixed finite number of iterations remains at initial reach bounded below for that number of steps. Conditional $o(1)$ errors can therefore be made arbitrarily small throughout the iterations. A fixed positive increase cannot iterate more than $2/\eta$ times.

**The eight choices with $a=3$.** Name the mates 0 and 1, regardless of the withdrawal owner, and set

$$n=-G_{10},\quad m=-G_{01},\quad d=G_{13},\quad c=G_{03},\quad f=G_{30},\quad k=-G_{31}.$$

All six constants are positive. Let $X,Y,Z$ be the singleton probabilities in order $0,1,3$. Inside $013$ both mates earn zero whenever they quit; on waiting their only nonzero receipts are singletons. Player 3's only nonzero higher payoff there is $K$ on $013$. Thus its assigned centered payoff is $fX-kY+KT+o(1)$ and its immediate offer is $Kq_0q_1+o(1)$. Suppose a date at uniformly positive initial reach has both mate hazards bounded below along a subsequence. Each mate's conditional prescribed value then differs by $o(1)$ from its immediate Quit payoff: its positive prescribed hazard times the loss of that action is at most the vanishing conditional regret. The two mate values yield

$$X=(d/n)Z+o(1),\qquad Y=(c/m)Z+o(1).$$

Here $E=kc/m-fd/n>0$, since $mnE=\det G_{013}>0$ by the positive $2$ cofactor. Comparing player 3's assigned value with its immediate offer gives

$$ T\ \ge\ q_0q_1+EZ/K-o(1). $$

Use $Z\ge z_*$ and fix sufficiently small $\eta>0$, for instance $\min(1/4,Ez_*/(2K))$. The increase just proved gives a later date with both mates' hazards bounded below and the product increased by $\eta/2$. Iteration contradicts its unit bound. Hence there is no date of uniformly positive reach with $q_0q_1$ bounded below.

The other pairs cannot have a material simultaneous first exit either. If a mate $i$ and 3 have hazards bounded below at positive reach, the other mate's hazard tends to zero by the first conclusion. Owner $i$'s immediate offer tends to its own level. Its Wait action gets a strictly positive native contribution from 3's singleton, a vanishing contribution from the other mate or omitted 2, and a nonnegative successor value up to $o(1)$. For the last assertion the successor has positive initial reach by properness and the mate can quit there for its own level up to $o(1)$. This contradicts the positive prescribed quit hazard. The omitted player's hazard also vanishes at positive reach. Total collision probability now tends to zero: for each fixed reach floor, every pair product tends uniformly to zero there, and the reached sum of each pair product is bounded by the supremum of its smaller hazard times the reached sum of the larger hazard, which is at most one because the larger hazard is bounded by the one-date probability of any exit. Below the floor the remaining first-exit mass is at most the floor.

Finally add one common constant $C>0$ to every finite payoff, large enough to make every own level positive. On each prescribed calendar the new regret is at most the old regret plus $C$ times the prescribed probability of perpetual play: under a deviation the absorption probability increases by at most that much. Both the centered singleton comparisons and the pair joining rewards are unchanged. With total collision and regret tending to zero in this positive-own table, the [protected-row converse for vanishing collisions](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md) supplies a continuous singleton path, since every pair joining payoff is zero. This contradicts the hard matrix condition and excludes $013$ on these eight supports.

**The four choices with $a=2,u=0$.** Use $X,Y,Z$ in order $0,1,3$ and the same six constants. Within $013$ players 1 and 3 have zero immediate offers and their only nonzero prescribed receipts are singletons. Hence at every date of fixed positive reach,

$$X\le (d/n)Z+o(1),\qquad Y\le(f/k)X+o(1).$$

Consequently the singleton contribution to 0's prescribed payoff is at least $D'Z-o(1)$, with $D'=c-mfd/(kn)>0$ by the same determinant. For a passive $N$ the only other term on the face is nonnegative, whereas its immediate native Quit offer is zero. As in the preceding section, summing the cost at 0's assigned quit dates rules out its material first-exit participation.

For a participating $N$, the additional term is $-NT$ and 0's immediate native offer is $-N q_1q_3+o(1)$. There exists an initially materially reached date at which that offer is within $o(1)$ of its full cap. Indeed 0 has at least $\delta/2$ prescribed participation above a fixed sufficiently small reach floor, and the reached $q_0$-weighted sum of these nonnegative action losses is at most its initial regret. On that date its assigned payoff agrees with its immediate offer up to $o(1)$. Therefore

$$ T\ \ge\ q_1q_3+D'Z/N-o(1). $$

Choose $\eta=\min(1/4,D'z_*/(2N))$. The increase gives a later reached date with larger $q_1q_3$ and $q_0>\eta/8$. At this date the local conditional regret now directly gives equality of the assigned payoff and the immediate offer up to $o(1)$. The same lower bound repeats. This is the same impossible fixed positive increase, excluding the last candidate triple.

## A four-player stationary return for every triple and grand-withdrawal price

Keep $(u,v,a,b)=(1,0,2,3)$. For **every** hard W21 singleton matrix and **every** $N>0$, there are explicit positive bounds on $R_u,R_b$ depending only on $(G,N)$ under which **all three prices $K,L,R_v$ vary independently over $(0,\infty)$**. Both implementations of both withdrawals work. A three-owner stationary equilibrium applies if (1) holds; when it fails there is a stationary equilibrium in which all four use strictly positive proper hazards. The bounds on $R_u,R_b$ grow as $N^3$ for passive $N$ and as $N^{3/2}$ for participating $N$ as $N\to\infty$. In particular for any fixed finite $R_u,R_b$, large enough $N$ suffices uniformly in the other three prices. The conclusion concerns fixed original uniform payoffs against all behavioral replacements.

Name the positive singleton constants

$$m=-G_{uv},\quad n=-G_{vu},\quad c=G_{ub},\quad d=G_{vb},\quad e=G_{ua},\quad f=-G_{va},\quad k=-G_{bu},\quad l=G_{bv},\quad g=G_{ba}.$$

Write $\tau=t$ for the three-owner equilibrium candidate's scale from (1), $y_*=\beta\tau$, $z_*=d/f$, $T_*=m y_*/c$, and

$$ H_U=\min\{1,y_*+(1+z_*)T_*\},\qquad H_B=\min\{1,(\alpha+\beta+z_*)\tau\}.$$

Here $z_*$ is a ratio of odds, independent of the singleton probability bound used in the proof of the preceding section. Sufficient price bounds are

$$3R_u y_* T_*H_U\le e/2,\qquad
 R_b\alpha\tau^2H_B <\min\{l/z_*,(g+k f/n)/\beta\}.                 \tag{2}$$

Use odds $p_v=y$, $p_b=t$, $p_a=z t$ and $p_u=x$. Vary $(y,z)$ in $0<y\le y_*$ and $0\le z\le z_*$. Write $h_i$ for one-date rival exit probability. For $u$, let $H_N=1$ for passive $N$, and $H_N=h_u$ for participating $N$. Solve its indifference by

$$ m y=(c+ez)t+Ny t H_N-R_u z y t^2 h_u,\qquad
 h_u=1-[(1+y)(1+zt)(1+t)]^{-1}.                             \tag{3}$$

For $t\le T_*$ we have $h_u\le H_U$ and $t\partial_t h_u\le h_u$. For the derivative bound, if $H=1-h_u$ then $t\partial_t h_u=H[q_a+q_b]$ is at most the one-date probability of exactly one rival quit. Hence the derivative of the negative term in (3) has magnitude at most $3R_u z y_* T_* H_U\le ez/2$. The other $N$ term is nondecreasing. The right side starts at zero, is strictly increasing, and is at least $cT_*=m y_*$ at the right endpoint. Thus it selects a unique $t\in(0,T_*]$, continuously. The $v$ indifference

$$ (n+h_v R_v zt^2)x=(d-fz)t $$

likewise selects a unique continuous $x\ge0$, positive except at $z=z_*$. Its left side increases with $x$ for arbitrarily large $R_v$. Put $X=x/t$, $Y=y/t$. The scaled $b$ field, after division by its positive rival blank probability and by $t$, is

$$ B(y,z)=-kX+lY+gz-h_bR_b z t^2 X Y .                         \tag{4}$$

On $z=0$ we have $X=\alpha$. For $y<y_*$ substituting $t=y/\beta$ in (3) gives a right side strictly below $my$: after dividing by $y$, it equals $c/\beta+Ny H_N(y,0,y/\beta)/\beta$, strictly increasing to $m$ at $y=y_*$. Thus $Y<\beta$ and $B<0$. On $z=z_*$ we have $X=0$, so $B>0$.

On the upper face $y=y_*$, $z>0$, the right side of (3) at $t=\tau$ strictly exceeds $m y_*$. At $z=0$ it equals that value; increasing $z$ adds $ez\tau$ and increases $H_N$, and the negative term is bounded by $ez\tau/2$ using (2) and $\tau<T_*$. It follows that $t<\tau$, $Y>\beta$, $X\le\alpha-fz/n$ and $h_b\le H_B$. Since $l-h_bR_b zt^2X\ge0$, (4) gives

$$ B(y_*,z)\ge z[g+k f/n-\beta H_B R_b\tau^2\alpha]>0. $$

Therefore the only upper-face zero of (4) is at $z=0$, the original three-owner stationary candidate. The scaled quiet comparison there is strictly negative if (1) fails.

At the opposite end, as $y\downarrow0$ one has $t=O(y)$ uniformly by (3) and its derivative lower bound. Uniformly in $z$, $Y\to(c+ez)/m$ and $X\to(d-fz)/n$ for each fixed table. The limiting value of $B$ is strictly increasing affine in $z$, negative at zero and positive at $z_*$. Its unique zero gives a strictly positive vector with $b$ coordinate one annihilating the $u,v,b$ singleton rows. It is the normalized $G^{-1}e_a$ by invertibility, and its $a$ singleton row is strictly positive. Therefore every zero of $B$ at sufficiently small $y>0$ has strictly positive scaled $a$ field (the remaining terms are $o(1)$ for each fixed $K,L$). At $y<y_*$ sufficiently close to $y_*$ all zeros of $B$ have strictly negative scaled $a$ field, by compactness and the preceding upper-face argument.

Between these two chosen $y$ values a connected subset of $B=0$ meets both slices. Indeed the continuous semialgebraic function $B(y,\cdot)$ is strictly negative at zero and strictly positive at $z_*$. Its interval degree is one on every slice. The zero set in the compact rectangle has finitely many compact connected components. Each can be isolated from the others, and its section degree is locally constant in $y$ by compactness, excision and homotopy invariance. Thus some component has nonzero degree on every slice. On it the scaled $a$ field has both signs and therefore vanishes. Its chosen point has $y,t,x,z>0$, yielding four actual proper stationary hazards, with all indifferences proved on the original table. Geometric rival absorption gives the signed fixed uniform payoff as in (1). If (1) holds, the previous triple already works.

Finally $y_*,T_*$ are fixed multiples of $\tau$. At large $N$, $\tau$ is of order $N^{-1}$ or $N^{-1/2}$ respectively, and both $H_U,H_B$ have order $\tau$. Thus both upper price bounds in (2) have the asserted orders. The entire $K,L,R_v$ conclusion is literal at each fixed table: only the lower $y$ slice selected in the proof may depend on those three prices.


At every hard W21 magnitude this also permits all $K,L,N>0$ independently if the three grand rewards $R_u,R_v,R_b$ are sufficiently small. If $G^{-1}e_v>0$ additionally, $R_v$ is unrestricted, leaving just two small grand rewards. Indeed the [small-$N$ all-scale theorem](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#independent-large-prices-for-the-three-date-assignment) supplies a common sufficiently small threshold for $N$ and all unmarked grand rewards; mark none for the first conclusion and mark $v$ for the second. For all $N$ above that fixed positive threshold the bounds on $R_u,R_b$ in (2) have a common positive lower bound, since $\tau$ decreases as $N$ increases. Combining the two original-game constructions proves the assertions, with either withdrawal implementation. Strict positivity of inverse column $v$ is the only extra test in the second assertion.

## Four players near the zero-withdrawal boundary

Continue with the same four supports and singleton constants. Write $i=G_{av}>0$, $h=G_{au}>0$ and $j=-G_{ab}>0$. Suppose $mj\ge ci$, a strict inequality at the printed singleton matrix. Consider any sequence with fixed singleton magnitudes and

$$ N\downarrow0,\quad L/N\to\lambda>0,\quad R_u/N\to\nu>0,\quad K\to K_0>m\lambda,\quad R_b\to r>0,\quad R_v\to d r/l .             \tag{3a}$$

All sufficiently late games have an original uniform equilibrium. Either a sure opening at original punishment passes, or there is a proper full stationary return. Both implementations of both withdrawals are allowed. The conclusion is uniform on compact sets of the indicated limiting parameters with the strict inequalities, by the subsequence criterion. The closeness of the grand rewards in (3a) is forced at a potentially failing boundary with the first five limits: failure of the sure-$v$ and sure-$b$ inequalities gives $0<R_b-lR_v/d<gL/j$. The rate or the limiting ratio of that difference to $N$ is not an input to the construction.

Let $x,s$ be the proper odds of $u,a$. Write $p,q$ for the **inverse** odds of $v,b$ respectively. Zero inverse odds prescribes a sure exit; all the following residuals extend continuously to it. Set $p=N\theta T$, $q=N(1-\theta)T$, $0\le\theta\le1$. For $u,a$ divide the scaled indifferences by $N$ after multiplying by $pq$, giving

$$
\begin{aligned}
0&=c p/N-m q/N+e s pq/N + H_N-(R_u/N)s h_u,\\
0&=h x pq/N +(i-K x h_a)q/N-jp/N+(L_p/N+L_n h_a/N)x .
\end{aligned}                                                 \tag{4a}
$$

Here $h_u=1-pq/[(1+p)(1+q)(1+s)]$, and $h_a$ uses $1+x$ in place of $1+s$. The expression $H_N$ is $1$ or $h_u$ as before. Use normalized residuals for the two owners close to sure,

$$V=1-q(nx+fs)/d-(R_v/d)xs h_v,\qquad B_b=1+p(-kx+gs)/l-(R_b/l)xs h_b,$$

where $h_v=1-q/[(1+x)(1+s)(1+q)]$ and $h_b$ has $p$ in place of $q$. Their signs at proper odds are those of the stationary Wait-minus-Quit fields. Impose the single equation $(1-\theta)B_b+\theta V=0$ in addition to (4a).

At the parameter limit this last equation gives $s=l/(rx)$, and (4a) becomes

$$C T=1-U/x,\qquad (w x+D_0)T=\lambda x,$$

with $U=\nu l/r>0$, $C=m(1-\theta)-c\theta$, $w=K_0(1-\theta)$ and $D_0=j\theta-i(1-\theta)$. The required positive $x$ is a simple root of

$$ F(x)=(x-U)(w x+D_0)-\lambda C x^2=0 . $$

Its leading coefficient $(K_0-\lambda m)(1-\theta)+\lambda c\theta$ is positive. If $D_0<0$, then $C>0$ by $mj\ge ci$. The polynomial is strictly negative at both $U$ and $-D_0/w$, so its larger root exceeds both. If $D_0>0$ the unique positive root is simple since the constant term is negative. When $D_0=0$, the nonzero root is $wU/(w-\lambda C)>0$. In every case the selected root is the larger root, its derivative is positive, and $w x+D_0>0$. Thus $T=\lambda x/(w x+D_0)>0$. These roots, and $s$, vary continuously throughout the compact $\theta$ interval and are bounded above and away from zero there.

The three equations have nonsingular derivative in $(s,T,x)$ along this limit. The convex-combination equation solves for $s$, the second reduced equation for $T$, and the remaining scalar equation is a nonzero smooth factor times $F(x)$ with nonzero derivative at its positive solution. The exact equations extend smoothly in $N$, the two withdrawal ratios, and the grand and triple parameters across their limits after substituting $p,q=N T(\theta,1-\theta)$. By compactness and local uniqueness of the implicit charts a single continuous positive solution of the three exact equations exists on all $0\le\theta\le1$ for every sufficiently late member of the sequence. Deal with either fixed implementation on a subsequence if they vary.

If an endpoint gives an original sure equilibrium, the game is solved. Otherwise, at $\theta=0$ owner $v$ is sure and all three rivals are exactly indifferent (the interpolation sets $B_b=0$). Its actual reward for waiting through an empty rival exit can be held to its own level by the original punishment described in the [sure-opening proof](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#all-sure-openings-on-the-residual-template). Since this opening fails, its centered unconditional first-date passive receipt strictly exceeds its centered forced Quit offer. The latter is nonnegative for $v$, owing to its sole participating premium $R_v$. Its stationary field (which subtracts only $h_v$ times the forced offer) is therefore strictly positive, so $V-B_b>0$. At $\theta=1$ owner $b$ is sure and the interpolation sets $V=0$; the identical argument gives $V-B_b<0$. The intermediate value theorem now makes all four fields zero at an interior ratio on the **same original table**. The four proper odds yield the asserted fixed uniform payoff. The proof leaves open zero limiting ratios, $K_0=m\lambda$, and parameter ranges far from this boundary.

**Nontriviality of this boundary.** At printed W21 use $K_0=P$, $\lambda=9P/10$, $\nu=1$, $r=P^2/1000$ and take $P$ a sufficiently large fixed number. Set $K=P$, $L=\lambda N$, $R_u=N$, $R_b=r$, $R_v=2(r-PN/5)$. For all sufficiently small $N>0$ the triple guard and every sure opening fail for either implementation. Indeed $N\tau\to3/4$, $h_a(\tau)\to1$, and the right side of (1) tends to $(3/4)\lambda<P$. Also $KN>mL$. For sole $v$, the required odds $x,s$ have $xs=1/r$, and $Q=1/(N p_b)=(1-\nu s)/m$ for the actual finite prices (here $p_b$ means odds). At $N\downarrow0$ the positive $x$ solves the limiting quadratic at $\theta=0$ above. As $P\to\infty$ one has $P x\to10$, $P s\to100$ and $Q\to1$, by substituting $U=1000/P^2$, $i=m=c=1$ in that quadratic. The normalized sure guard would require $r(x+s)Q/2\ge P/5$, while its left side divided by $P$ tends to $11/200<1/5$. For sole $b$ the positive $x$ solves $c x^2+NC'x=R_u C'E'$ with $C'=2/L$ and $E'=2/R_v$; hence $x\le R_u E'/N=E'$. Its guard multiplied by $r-PN/5$ is $2(r-PN/5)x^2+2P/(5\lambda)-1$, strictly negative since the first term is $O(1/r)$ at small $N$. Thus the return is genuinely through a four-player proper stationary profile even when the two candidate sure owners each strictly prefer withdrawal. The limits in this example are taken first in $N$ at fixed $P$, then in $P$ to verify strict signs for all sufficiently large fixed $P$.

### All four remaining prices unrestricted when $N$ is small

On the four supports of this section with $mj\ge ci$, for every fixed hard $G$ and every fixed $R_b>0$ there is $N_0(G,R_b)>0$ such that **all $0<N<N_0$ and all $K,L,R_u,R_v>0$** have an original uniform equilibrium. The conclusion is uniform for $R_b$ in compact positive intervals. We supply the missing boundary arguments, continuing to use the original sure openings and the four-player comparisons (4a).

Suppose instead along a sequence $N\downarrow0$, $R_b\to r>0$, the original games fail. The [single grand price theorem](ASTRA_ORDERED_DEBT__A_THREE_OR_FOUR_PLAYER_RETURN_AT_A_WITNESS_TWENTY_ONE_TRIPLE_PRICE.md#a-single-bounded-grand-price-with-the-other-five-prices-unrestricted) bounds $K$ above, since every fixed bounded $R_b$ is covered at large $K$ uniformly in all the other prices. The small-$K$ theorem bounds $K$ away from zero. Pass to $K\to K_0>0$. The sure pair forces $L<KN/m$; the two failed sole-owner tests imply

$$0<\Delta=R_b-lR_v/d<gL/j,\qquad R_u\le C_G(L+N\sqrt{R_b}).$$

For the latter bound the sole-$b$ odds $x$ satisfy $c x^2+NC'x=R_u C'E'$ with $C'=j/L$, $E'=d/R_v$, and failure gives $kx^2<gE'$ because $R_bE'>l$. These are the same bounds as in the cited single-grand theorem and do not depend on the withdrawal implementations. Thus $L/N\to\lambda\ge0$, $R_u/N\to\nu\ge0$ on a subsequence and $R_v\to d r/l$. Use the unique sole-$v$ candidate, with odds $x,s,z$ for its three rivals $u,a,b$. The exact conditions and failed guard give

$$xs=l/R_b,\quad m=(N-R_us)z,\quad K=i/x+Lz,\quad n x+f s< d\Delta z/R_b.$$

The right side is bounded by $dgK/(jR_b)$ and the product $xs$ stays bounded above and below. Hence $x,s$ lie in a common compact positive interval and $Lz$ is bounded below by a positive constant. Since $Nz\ge m$, the identity for $K$ also gives $K_0>m\lambda$ with a uniform positive margin. If $\lambda,\nu$ are both positive the previous proof applies.

If $\lambda=0$, the lower bound on $Lz$ forces $Nz\to\infty$, hence $(R_u/N)s\to1$. In particular $\nu>0$, $s\to1/\nu$, $x\to U=l\nu/r>0$, and $K_0U>i$ since $K-i/x=Lz$ is bounded below. Change the inverse-odds scale to $p=L\theta T$, $q=L(1-\theta)T$. Divide the $u$ field as in (4a) by $N$ and the $a$ field by $L$. At the limit their equations are $1-\nu s=0$ and

$$ [(K_0x-i)(1-\theta)+j\theta]T=x . $$

The weighted $v,b$ comparison again gives $xs=l/r$. These three equations successively determine $s,x,T$ with nonsingular derivatives and positive bounded values across the entire interval. The exact smooth parameters here may be taken to be $L,L/N,R_u/N,K,R_v,R_b$. In particular the formerly quadratic term $pq/N$ has coefficient $L(L/N)$. The same compact implicit charts and opposite signs at failed sure endpoints give an original full stationary equilibrium. The argument for this $\lambda=0$ case does not use $mj\ge ci$. More generally it also covers $L\to0$, $L/N\to0$ with $N$ bounded above and away from zero in the same compact positive $K,R_b$ range and both sure openings failing: the limit equations after division by $N,L$ are identical.

Finally let $\lambda>0$ and $\nu=0$. Use the scale $p,q=N T(\theta,1-\theta)$ from (4a). Put $\theta_*=i/(i+j)$. On every compact initial interval $0\le\theta\le\theta_1<\theta_*$, we have $D_0<0$ and $C>0$ by $mj\ge ci$. The positive simple solution of the limiting equations is now

$$x=-D_0/[K_0(1-\theta)-\lambda C],\qquad s=l/(rx),\qquad T=1/C.$$

The denominator of $x$ is positive since $K_0>m\lambda$. Thus the true three equations have a continuous positive branch throughout every such fixed interval. As $\theta\uparrow\theta_*$ the limiting $x\downarrow0$ and $s\to\infty$. One can stop the branch at a **fixed** $\theta_1<\theta_*$ before either limiting value degenerates. Indeed extract $\Delta/N\to D_1\in[0,g\lambda/j]$. Along the branch the exact difference of the two normalized fields has, at each fixed $\theta$, the limit

$$\lim\frac{V-B_b}{N}=\frac{D_1xs}{l}
 +T\left[-(1-\theta)\frac{nx+fs}{d}-\theta\frac{-kx+gs}{l}
       +\frac{1-2\theta}{(1+x)(1+s)}\right].                 \tag{5a}$$

This follows directly from the underlying formula for $V-B_b$, using $1-h_v=q/[(1+x)(1+s)(1+q)]$ and its $b$ analogue. No convergence rate of the odds is needed because the order-zero grand difference is exactly $\Delta xs/l$. The first term stays bounded. In the bracket the terms in $s$ have a uniform strictly negative coefficient, while $x\to0$ and the reciprocal term remains bounded. Also $T\ge 1/m$. Choose $\theta_1$ close enough to $\theta_*$ that (5a) is strictly negative there. At zero the failed sole-$v$ opening gives $V-B_b>0$ for every sufficiently late game, even if its limit divided by $N$ is zero. A crossing on this shorter interval gives an original proper full equilibrium. This rules out the last possible limiting ratios and proves the claimed uniform small-$N$ result.

Combining this with (2), the single-grand bound and the sure-opening inequalities gives a bounded parameter search at fixed $R_b$ for these four supports. In detail, $K$ stays in a compact positive interval, the triple guard then bounds $N$ above, and the new result bounds $N$ away from zero. The displayed sure bounds also bound $L,R_u,R_v$ above. In fact $L$ is separated from zero as well: a sequence with $L\to0$ would fall under the extended $\lambda=0$ argument just given. Some parameters may still vary throughout continuous intervals. This restricts the original six-entry counterexample search; it supplies no proof on that remaining bounded region or on dense W21 games.

## Solved examples requiring four different solitary exits

At every hard W21 singleton magnitude each of the twelve supports in the all-four necessity theorem has positive prices and a fixed original uniform-equilibrium payoff for which every sufficiently accurate nearly absorbing original calendar has **all four singleton first-exit probabilities** at least a table-dependent positive constant. The constants may differ between the twelve tables. Simultaneous participation alone would not imply this strengthened requirement if a sure opening were available.

On any of the eight supports with $a=3,b=2$ choose $K=N=1$, say, and $m=-G_{uv}$. Here both $G_{bv},G_{va}>0$ and $G_{ab}>0$, for either withdrawing mate. For a large parameter $B$ put

$$Y=B^{3/4},\quad X=B^{1/4},\quad Z=2m/N,\quad R_b=G_{bv}/B,\quad R_u=N/(2Y),\quad R_v=1/B,\quad L=(K-G_{av}Y/B)/Z.$$

Then $L>0$ and $KN>mL$ for all sufficiently large $B$. These are exactly the unique candidate odds $X,Y,Z$ for the three rivals of a sole sure $v$, by the three original stage indifferences. Its own numerator is $(-G_{vu})X-G_{va}Y-G_{vb}Z+Z$, strictly negative because $G_{va}>0$. Sole $b$ fails already at $G_{ab}>0$, so every sure opening fails. The [accumulating return](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#a-return-for-the-opposite-assignment-on-every-surviving-singleton-matrix) supplies the original equilibrium for sufficiently small $R_b$, uniformly over these other four price choices with $K$ fixed. Its prescribed calendars are absorbing.

For each of the four supports with $a=2,u=0$, pick $0<K<K_*(G)$ for the [three-date equilibrium](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#a-positive-axis-throughout-all-six-entry-sign-chambers), $L=1$, and $N$ large enough that $KN>(-G_{uv})L$. Sole $v=1$ fails because $G_{bv}<0$. For sole $b$ put $C=-G_{ab}/L>0$ and $D=G_{vb}/R_v$. Choose $R_b>0$ small enough that $CR_b<G_{ba}/2$. Its required gain at any candidate $X$ is

$$-G_{bu}X^2-G_{bv}C-(G_{ba}-R_b C)D,$$

strictly negative at sufficiently small positive $R_v$ since $G_{bu}>0$. Any $R_u>0$ works, with either withdrawal implementation. Thus these examples too have no sure opening and have the stated original payoff.

In either family the preceding rank theorem supplies a uniform positive lower bound on every owner's total first-exit participation along any sequence of vanishing full regret and vanishing perpetual survival. Since all sure openings at original punishment fail, at each fixed positive survival floor all Continue probabilities are eventually bounded below by a common $\gamma>0$, by the earlier compactness argument without an omitted player. Discarding the tail below a sufficiently small reach floor loses at most that floor in each owner's incidence. On the retained prefix every first-exit participation by a named owner contributes at least a fraction $\gamma^3$ to that owner's singleton probability. The same compactness-by-sequences argument gives the claimed fixed positive margins for all sufficiently accurate nearly absorbing calendars. If some original own singleton is positive, vanishing regret already forces vanishing perpetual survival by the terminal Never bound; for general signed translations the stated survival condition matters.

## Two scalar thresholds for the large withdrawal on four other supports

Use the printed roles $(u,v,a,b)=(0,1,2,3)$, on any hard W21 singleton matrix. All four withdrawal implementations are covered. In this section write the rows in role order as
$$
(0,-m,-f,c),\quad (-n,0,e,d),\quad(h,i,0,-j),\quad(k,-l,g,0),
$$
with all twelve letters positive. For odds $(x,y,s,t)$ in the same order let $h_i$ be the one-date rival exit probability of owner $i$, suppressing its arguments. Put $H_N=1$ or $h_u$ according as $N$ is passive or participating, and $H_L=1$ or $h_a$ according as $L$ is passive or participating. The four scaled proper stationary indifferences are
$$
\begin{split}
0&=-my-fs+ct+NH_Nyt-h_uR_uyst,\\
0&=-nx+es+dt-h_vR_vxst,\\
0&=hx+iy-jt+LH_Lxyt-h_aKxy,\\
0&=kx-ly+gs-h_bR_bxys .
\end{split}                                                     \tag{6}
$$
Hold $G,K,R_u,R_v,R_b$ positive and fixed, with the indicated signs for $G$, and let $N\to\infty$.

First take $L>0$ fixed. Define
$$ L_c=\frac{jlR_v}{gd}+\frac{jR_b}{g}. $$
If $L<L_c$, every sufficiently late table has an original sure opening. If $L>L_c$, define the following two scalar minima.

* For each $x>0$ put $s=nx/e$, $t=0$, and let $y=y(x)>0$ be the unique solution of $ly+R_b h_b xys=kx+gs$. In the following expression evaluate all hazards at these odds. More generally, for $\lambda\ge0$, put
$$
 P_\lambda=\min_{x>0}\frac{h/y+i/x+\lambda H_L(my+fs)/(H_N y)}{h_a}.
$$
The defining left side for $y$ is strictly increasing from zero to infinity. The function is smooth and $y=O(1/x)$ at infinity, since $h_b$ tends to one there. Hence the minimized continuous expression tends to infinity at both ends.
* Put $C_y=g/R_b$, $C_t=e/R_v$. At each $x>0$ take $y=C_y/x$, $t=C_t/x$ and let $h_a=1-[(1+x)(1+y)(1+t)]^{-1}$. Put
$$
 P_a=\min_{x>0}
 \frac{hx+(iC_y-jC_t+L H_L C_y C_t)/x}{C_y h_a}.
$$
This too tends to infinity at both ends: at zero $h_a\to1$ and $L C_y>j$.

If $K>\min(P_0,P_a)$, every sufficiently large $N$ has a proper full stationary equilibrium. It supplies a fixed original uniform-equilibrium payoff for arbitrary signed row levels and unrestricted behavioral deviations. If $K<\min(P_0,P_a)$, then for all sufficiently large $N$ there is neither a sure opening nor a proper nonblank stationary equilibrium. At positive own levels each such fixed table has a positive stationary regret gap. Thus away from the threshold equalities these tests decide stationary production, for arbitrary independent fixed values of the other five prices. $R_u$ and the implementation of $N$ do not affect either threshold when $L$ is fixed.

There is also a joint large-price version. Suppose $L\to\infty$, $L/N\to\lambda\in[0,K/m]$, and $KN>mL$ eventually. Then the same strict dichotomy holds with the **single** threshold $P_\lambda$. In particular $P_{K/m}>K$, because $H_L/h_a\ge1$, $H_N\le1$ and the positive baseline has a positive minimum. The strict obstruction persists for all ratios sufficiently close to $K/m$ from below: the positive baseline bounds $P_\lambda\ge P_0+m\lambda$. On the other side of that ratio the original sure pair already gives equilibrium. These obstructions concern stationary production only.

**Constructing the proper profiles.** For $K>P_\lambda$ choose a compact $x$ interval whose endpoints give opposite strict signs in the defining comparison. Substitute $t=T/N$ in (6). At the limit the second equation sets $s=nx/e$, the fourth sets $y=y(x)$, and the first sets $T=(my+fs)/(H_N y)>0$. These three positive solutions are continuous and have nonsingular triangular derivative in $(s,y,T)$, first using the second row, then the fourth and then the first. The remaining row tends to $xy[h/y+i/x+\lambda H_L T-K h_a]$. Compact implicit charts and its endpoint signs give an exact positive common zero for all sufficiently late tables, using parameters $1/N,L/N$. This applies also with fixed $L$ and $\lambda=0$.

For $K>P_a$ and fixed $L$ substitute $s=Nz$, divide the first, second and fourth equations by $N$ and retain the third. The second and fourth now give $t=C_t/x$, $y=C_y/x$ for positive $z$, and the first gives $z=yt/(f+R_u yt)>0$, because $h_u\to1$. The corresponding derivatives are nonsingular, first dividing the second and fourth equations also by $z$. The remaining comparison is exactly the one defining $P_a$. The same compact-interval argument continues a common zero. Every rival calendar absorbs geometrically at a proper full stationary row, which gives the signed stopping-law and uniform conclusions.

**Exhaustion.** The known sure tests leave only sole $b$ on $KN>mL$: sole $v$ is impossible since $G_{bv}<0$. With $C=j/L,E=d/R_v$, the candidate $x>0$ solves $c x^2+NC x=R_uCE$, so $x\le R_u E/N$. Its precise guard is $-kx^2+lC-gE+R_bCE\ge0$. This gives exactly the eventual conclusions for fixed $L\ne L_c$ and for diverging $L$. Every proper face is excluded by the all-four-identity theorem above. It remains to check the limits of full proper equilibria.

Take a convergent subsequence of all four hazards, denoting their limits by $q_i$. The bounded non-$N$ terms in the unscaled first comparison give $q_v q_b(1-q_a)=0$; the factor $H_N$ cannot vanish if $q_vq_b>0$. The entirely blank limit is impossible even when $L$ diverges. Indeed normalize the odds by their maximum and extract a nonnegative direction. The $v,b$ rows vanish to first order and the $u,a$ singleton rows are nonpositive in the limit, since either possibly unbounded term in its row is nonnegative and the negative grand or triple term is higher order. The first two equalities give $x=(es+dt)/n$, $y=(kx+gs)/l$ in the normalized direction. Along this cone the $u$ singleton row is strictly negative in $s$ and has positive $t$ coefficient $c-mkd/(nl)=\det G_{uvb}/(nl)>0$, by the positive diagonal cofactor of the $a$ axis. Its zero line is the positive $G^{-1}e_a$ ray. The $a$ singleton row is strictly positive on this line and on the $t=0$ ray. It is therefore strictly positive at every nonzero direction in the cone where the $u$ row is nonpositive, a contradiction.

If $q_a<1$, $q_v=0$, the unscaled $b$ row has strictly positive singleton terms for $u,a$ and no grand term. Its vanishing forces $q_u=q_a=0$ (the alternative that both are sure is excluded). The $v$ row now gives $q_b=0$, the impossible blank. If $q_a<1$, $q_b=0$, the unscaled $v$ row gives $q_u<1$ and $x=es/n$ in limiting odds. The case $q_v=1$ is excluded by the $b$ row: it receives a negative singleton from $v$ with positive probability, its other passive terms vanish and its grand term is nonpositive. If $x=s=0$ the $b$ row would force $y=0$ as well. Otherwise its exact limit gives $y=y(x)>0$. The first row then gives $Nt\to T=(my+fs)/(H_N y)$. The third gives the equality underlying $P_\lambda$, necessarily $K\ge P_\lambda$.

For $q_a=1$ the unscaled $v,b$ conditions become
$$
 e(1-q_u)(1-q_b)=R_vq_uq_b,\qquad
 g(1-q_u)(1-q_v)=R_bq_uq_v .
$$
If $0<q_u<1$, this gives the positive finite limiting odds $t=C_t/x$, $y=C_y/x$. The third equation then forces $K\ge P_a$ at fixed $L$; it is impossible at diverging $L$. If $q_u=1$, then $q_v=q_b=0$, and the third row divided by $x$ is bounded below by $h-jt/x-Ky>0$ eventually. In the remaining corner $q_u=0$ one has $q_v=q_b=1$. Here $x\to0$ while $y,s,t\to\infty$. The third equation divided by $t$ gives
$$
 (i-K h_a x)y/t+L H_L xy=j-hx/t.
$$
For fixed $L>L_c$ or diverging $L$, this bounds $xy$ and gives $\limsup R_bxy<g$. From the fourth row divided by $s$, $Y=y/s$ stays bounded and bounded away from zero. Hence $X=xs=xy/Y$ is bounded. By the second row divided by $t$, $V=s/t$ is also bounded. At diverging $L$ we have $xy\to0$, hence $X\to0$, contradicting $R_v X\ge d$ in the limit. At fixed $L$ take limits, obtaining
$$
 Y=g/(l+R_bX),\qquad R_vX=d+eV,\qquad iYV+LXY=j .
$$
Substitution gives $X=(d+ejl/(ig))/(R_v+eL/i-ejR_b/(ig))$. The inequality $L>L_c$ makes $R_vX<d$, again impossible. This exhausts the cube. A stationary regret gap for each fixed excluded table at positive own levels follows by compactness and the normalized homogeneous complementarity argument at blank from the [stationary exclusion proof](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md#a-finite-certificate-on-the-four-dimensional-cube).

### A stationary tail past both three-date schedules, and a tail past all three constructions

At the printed integer matrix, take passive $N$ and either implementation of $L$. Every proper period in the earlier date order $(uva),b,(uvb)$ requires $R_b\le C K$ for an absolute constant $C$ at **all** positive price sizes. To see this, use $S$ for the solo-$b$ probability and $(X,Y,W)=(x,y,w)S$ for the $u,v,a$ odds on the first date. Its mate indifferences force $x=1+2w$, $y=2-w$. The quiet $b$ has value $s=(5w-3)S/[(1+X)(1+Y)(1+W)]$ and requires $R_bxyw S^2\le5w-3$. Thus $3/5<w<2$ and $s\le7S$. On the last date its mate equations give $U=B$, $V=2B/(1-NB)$ and $s=2V-U$, where $(U,V,B)$ are the $u,v,b$ odds. Hence $U,B\le V\le s$. Write $D_\beta=(1+U)(1+V)(1+B)$ and $L_p=L$ or zero according as $L$ is passive or participating. The $a$ equality from the [two-triple period](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#an-exact-three-date-equilibrium-with-two-different-triple-dates) gives
$$
 Kxy S^2\left[1-\frac{1-S}{(1+X)(1+Y)D_\beta}\right]
 =(1+w)S+(1-S)(V-B+L_pUVB)/D_\beta\ \ge S .
$$
The bracket is at most $S+X+Y+U+V+B\le29S$, by the union bound on the corresponding blank probabilities. Consequently $KxyS^2\ge1/29$. The quiet bound gives $R_b\le 29 K(5w-3)/w<145K$. Also the earlier $(uv),a,b$ period on this matrix requires $K\le K_*(G)$, since the three zero rows fix its singleton masses and the pair-date independence fixes its joint mass.

Now let $R_u=R_v=1$, $L=10R_b$. Fix sufficiently large $K$, then take $N$ sufficiently large, depending on $K$.

* At $R_b=K^{5/4}$ the original game has an exact proper full stationary equilibrium, although both proper periods and all sure openings fail. Indeed $L>L_c$ and $P_0=O(R_b^{2/3})<K$ for large $K$. To see the bound, set $x=R_b^{-1/3}$ and $s=x/2$. The defining $y$ is at most $3x/4$, hence $h_b=O(x)$ and $y=(3x/2)/(2+R_b h_b x^2/2)$ is also bounded below by a positive multiple of $x$. Since $h_a\ge x/(1+x)$, the asserted estimate follows. The construction works for participating $N$ as well, with the same eventual failure of sure openings and the pair/solo period.
* At $R_b=K^4$ the same two periods, all sure openings and every stationary construction fail. At a hypothetical $P_0$ crossing one would need $x,y\ge1/K$ from the $a$ equation. The $b$ row gives $R_b h_b xy\le3$, whereas $h_b\ge1/(1+K)$, contradicting $R_b>3K^2(1+K)$ for large $K$. More explicitly the same inequalities follow from any $x$ with $(1/y+1/x)/h_a\le K$, so $P_0>K$. For $P_a$ we have $C_y=1/R_b$, $C_t=2$ and $h_a\ge1/2$: if $x<1$ then $t>2$, and if $x\ge1$ the $u$ hazard is at least $1/2$. Thus $iC_y-jC_t+L H_L C_y C_t\ge-4+10=6$ for either implementation of $L$. The second threshold is at least $2\sqrt6 R_b>K$. This yields a positive stationary regret gap at positive own levels for all sufficiently large $N$. Unrestricted original existence in this second regime remains open here.

## Exact three-identity test for every participating withdrawal

Return to the roles $(u,v,a,b)=(1,0,2,3)$, with constants $m=-G_{uv}$, $n=-G_{vu}$, $c=G_{ub}$, $d=G_{vb}$, $k=-G_{bu}$, $l=G_{bv}$, $h=G_{au}$, $i=G_{av}$, $j=-G_{ab}$ and $\alpha,\beta,D,W$ from the original triple. Here $N=-Z_u(uvb)>0$ is **participating**. Either implementation of $L$ is allowed; write $\ell=1$ for passive $L$ and zero otherwise. At every hard singleton magnitude, **for all six positive prices independently**, three first-quitter identities suffice exactly when $KN\le mL$ or the stationary triple guard (1) at the beginning of this note holds. The quantifier concerns full behavioral regret and prescribed survival tending to zero, with arbitrary signed own levels. The other fourteen supports already have their all-price decision from the all-four necessity theorem and the [passive-$N$ rank criterion](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md#a-three-identity-criterion-over-the-whole-two-passive-withdrawal-supports). Thus all sixteen six-entry W21 supports have a complete three-identity decision at every price. Four-player existence is still a separate question.

For the proof take a nearly absorbing vanishing-regret sequence on at most three identities on $KN>mL$. The rank exclusions leave only $uvb$. A *mark* will mean a row with a uniformly positive hazard of $v$. We first compress the sequence at any fixed $N>0$. On each fixed reach floor the conditional chance of any singleton $u,v,b$ is bounded below by the same $z_*>0$ as in the passive-$N$ proof, and all four Continue probabilities are bounded below by $\gamma>0$. The constants may depend on the fixed table. Conditional full regret, incidence of $a$ and perpetual survival vanish uniformly there. The $v,b$ forced offers are $o(1)$, and the $u$ forced offer is $-N q_vq_b+o(1)$.

On any suffix let $X,Y,Z$ denote the conditional singleton masses for $u,v,b$, and $J$ the conditional mass of $uvb$. Their assigned values are now
$$ U=-mY+cZ-NJ+o(1),\qquad V=-nX+dZ+o(1),\qquad B=-kX+lY+o(1). $$
Where $V=o(1)$, the bound $B\ge-o(1)$ implies $X=\alpha Z+o(1)$ and $Y\ge\beta Z-o(1)$. Consequently $U\le-Dz_*+o(1)$, so comparing with its own immediate Quit gives $q_vq_b\ge Dz_*/N-o(1)$. Choose a fixed $0<\theta<\min(1/2,Dz_*/(2N))$ and mark $q_v\ge\theta$. On each fixed reach floor $q_v=o(1)$ uniformly at nonmarks: any violating subsequence has $q_v$ bounded below and hence $V=o(1)$ by its small conditional full regret. At a mark $q_b$ is bounded below by the same product comparison; $q_u$ is also bounded below by $v$'s Wait comparison and its nonnegative successor, since otherwise $v$ would strictly gain from the positive singleton $b$. The positive proper chances of both actions imply $V,B=o(1)$ and $U=-N q_vq_b+o(1)$ there.

There are as many consecutive marks as desired at positive initial reach, for every fixed finite requested number. From any fixed reached start use the uniform $v$-singleton margin to select a future $v$-quit action with $o(1)$ loss and positive relative reach by telescoping the cap losses. Its assigned $V=o(1)$ gives $q_vq_b\ge Dz_*/N-o(1)$ at that very date. Start again after the marked date, using the Continue floor.

Between two marks the unmarked $u$ Quit offer is $o(1)$ because $q_v=o(1)$. On any suffix cut off at the following mark, its terminal continuation there is negative in the limit. The negative participating $uvb$ receipt can only lower its assigned value. Thus $mY\le cZ+o(1)$ for the intervening singleton masses, whereas $kX\le lY+o(1)$ and $V=-nX+dZ+o(1)$ as before. So $V\ge[dm/c-nl/k]Y-o(1)$ with a strictly positive coefficient. The first-half cap-loss argument in the passive-$N$ proof then removes $v$ and $u$ incidence in each such interval. The sole remaining limiting exit between marks is solo $b$ with a conditional probability $p$. Passing to a diagonal subsequence for the first mark, its next mark and so on produces a one-sided infinite chain, with all entries below well-defined by compactness on each finite prefix. If $p>0$ there is at least one unmarked date after the current mark and before the next. At the first such date $u$ can quit for $o(1)$.

At a mark write $z$ for the $b$ odds and $s=z+p$. The $v,b$ equalities again force $x=\alpha s$, $y=\beta s$ for the $u,v$ odds. Write $-Q=-N q_v q_b$ for $u$'s assigned value there and $-Q'$ for its value at the next mark. The $u$ Wait equality and the immediate offer are exactly
$$
 Q=\frac{N\beta sz}{(1+\beta s)(1+z)},\qquad
 (1-p)Q'=(N\beta z-D)s .                                    \tag{7}
$$
The additional guard from the first unmarked date is $(1-p)Q'\le cp$ whenever $p>0$. The terms come respectively from the subsequent solo-$b$ exit and next mark; the continuation of $v$ after the current mark is $dp$ and that of $b$ is zero. In particular $z\ge z_0=D/(N\beta)>0$, and every strictly positive $p$ forces $N\beta z\le D+c=m\beta$.

**Bounds on a mark.** Define its effective exit probabilities
$$ U=1-\frac{1-p}{(1+\beta s)(1+z)},\qquad H=1-\frac{1-p}{(1+\alpha s)(1+\beta s)(1+z)}=\frac{U+\alpha s}{1+\alpha s}. $$
Here the symbol $U$ refers to this probability, while $-Q$ is the native assigned payoff of the withdrawing owner. Let $t>0$ be the unique stationary $b$ odds. Put $r=1/[(1+\beta t)(1+t)]$, $U_*=1-r$, $H_*=(U_*+\alpha t)/(1+\alpha t)$, $z_0=D/(N\beta)=tU_*$ and $C=1+\beta+\beta z_0$. Equations (7) give the exact averaging identity
$$
 Q=U\frac{D}{1+\beta+\beta z}+(1-U)Q'.
$$
Indeed $[(1+\beta s)(1+z)-(1-p)]/s=1+\beta+\beta z$. Since $z\ge z_0>0$, the coefficient $1-U$ is uniformly below one for the fixed table, and $Q\le N$. Iteration gives $Q\le D/C$. In addition,
$$ Q\ge Q_*=N\beta t^2r=\frac{D}{1+\beta+\beta t}. $$
Otherwise the first identity in (7), which increases in $z,s$ separately, would force $z<t$ since $s\ge z$. The immediate value $D/(1+\beta+\beta z)$ in the averaging identity would then exceed $Q_*$. The deficit $Q_*-Q'$ would be at least $(Q_*-Q)/(1-U)$ on each subsequent mark, eventually contradicting positivity. In particular $s\ge t$, since $z\le s$ and $Q\ge Q_*$. We also have $U\ge U_*$, $H\ge H_*$: the identity $(1+z)/(1-p)\ge1+s$ follows from $s=z+p$.

The following bound on every mark will allow us to telescope the two continuation payoffs. In it $J=1$, $J_*=1$ for passive $L$, and $J=H$, $J_*=H_*$ for participating $L$:
$$
 (z-t)(s J-tJ_*)\le \frac{t J_* z}{U_*}(U-U_*).              \tag{8}
$$
When $z\le t$ the left side is nonpositive. For $z>t$ it suffices to prove the case $J=H$, because $H/H_*\ge1$. Write $B=\beta tr/C$. The upper bound $Q'\le D/C$ in (7) gives
$$
 s<t(1+B),\qquad z-t\le \beta t^2r^2/C.
$$
Indeed $(z-z_0)s\le(1-p)z_0/C$, $t-z_0=tr$ and $z_0=t^2r(1+\beta+\beta t)$. In particular $r(1+\beta s)\le1$, since $B\le t$. Also $s-z_0\le tr(1+\beta t/C)\le tr(1+\beta t)=t/(1+t)<1$.

Put $b_1=r(1+\beta s)$. On $z>t$ we have
$$
 U-U_*\ge\frac{r\beta(s-t)}{1+\beta s}>0,\qquad
 \frac{H}{H_*}\le\max\left(\frac{U}{U_*},\frac{s}{t}\right).
$$
The first bound follows from $1-U\le r(1+\beta t)/(1+\beta s)$. For the second, take the ratio of $U+\alpha s$ and $U_*+\alpha t$ and use $1+\alpha s\ge1+\alpha t$. To prove (8), divide its left side by its right side and split $sH-tH_*=(s-t)H+t(H-H_*)$. Using $(z-t)/(tz)\le\beta r^2/C$, $H\le1$, $U_*\le H_*$, the first summand is at most $b_1/C$. The second, by the displayed relative growth bound, is at most
$$ \frac1C\max\{\beta r^2t,\ b_1 U_*\}. $$
If the first alternative is larger, the sum is at most $(1+\beta)/C\le1$, since $b_1\le1$ and $r^2t\le1$. If the second is larger, $b_1(1+U_*)=r(2-r)(1+\beta s)\le1+\beta s\le C$. This proves (8) for every $N>0$.

**Telescope the two native values.** Let $A,A'$ be the actual $a$ payoffs at two successive marks. As in the passive-$N$ proof, its quiet guard and accounting give
$$
 \frac{(1-p)(A'-A)}s\ \ge\ \alpha\beta s [K H-LzJ]-W.
$$
The $u$ identities (7) give $ (1-p)(Q'-Q)/s=N\beta(zU-tU_*)$. Take the positive constant $\lambda=\alpha L tJ_*/(NU_*)$. If the stationary guard fails, $K H_*-LtJ_*>W/(\alpha\beta t)$. In the passive-$L$ case, expand $K H-Lz\ge K H_*-Lt-L(z-t)$. In the participating-$L$ case, expand $(K-Lz)H=(K-Lt)H-L(z-t)H\ge (K-Lt)H_*-L(z-t)H$, using $K-Lt>0$. In either case
$$
 \frac{(1-p)((A'+\lambda Q')-(A+\lambda Q))}{\alpha\beta s}
 \ge s(K H_*-LtJ_*)-\frac{W}{\alpha\beta}
   +L\left[-(z-t)(sJ-tJ_*)+\frac{tJ_*z}{U_*}(U-U_*)\right].
$$
The bracket is nonnegative by (8), and the first two terms have a fixed strictly positive lower bound since $s\ge t$. The bounded native combination $A+\lambda Q$ therefore increases by a fixed positive amount at every mark. This is impossible on the infinite chain. Conversely the passing guard supplies the exact original stationary triple, and $KN\le mL$ supplies the two sure mates and mixing $b$. The complete pair tests fail in both cases, so the positive decision has exact rank three.

Together the sixteen decisions can be stated without a rank assumption. On $KN\le mL$ every template has exact rank three. On $KN>mL$, twelve templates necessarily use all four identities in any nearly absorbing vanishing-regret sequence. The other four, precisely $(u,v,a,b)=(1,0,2,3)$, have rank three exactly when their stationary triple passes, with either implementation of each withdrawal. All rejected cases require four first-quitter identities if a solution exists. Signed own levels can also permit nonabsorbing solutions, which the rank definition treats separately.

## An original four-player return at quadratic grand prices

Keep $(u,v,a,b)=(1,0,2,3)$ and the constants of the preceding section. Also write $e_u=G_{ua}>0$, $f=-G_{va}>0$ and $g=G_{ba}>0$. First, without any further singleton condition, each of these four templates has an original sure opening whenever
$$
 R_b\ \ge\ C_G K^2,\qquad
 C_G=\frac{(dg/j)^2}{4n(dgi/j+fl)}.                           \tag{9}
$$
All other prices are arbitrary, and $C_G=1/8$ at the printed integer matrix. Indeed a failed two-sure opening gives $KN>mL$. If both sole-$v$ and sole-$b$ tests also fail, their elementary inequalities, as derived in the small-withdrawal proof above, give
$$
 0<\Delta=R_b-lR_v/d<gL/j,\quad x s=l/R_b,\quad K=i/x+Lz,\quad
 n x+ f s<d\Delta z/R_b
$$
at the sole-$v$ candidate. Hence $nR_bx^2-(dg/j)Kx+(dgi/j+fl)<0$. Its discriminant gives the strict reverse of (9).

Inside this bound we have the following original existence theorem. Suppose $c\ge m$ and $j>i$, including equality $c=m$ at the printed matrix. Consider **any sequence of prices** with
$$
 K\to\infty,\qquad N\to N_0>0,\qquad L/K\to\lambda>0,\qquad
 R_u/K\to w>0,\qquad R_b/K^2\to r>0 .                        \tag{10}
$$
Then all sufficiently late games have a uniform-equilibrium payoff, for **every unrestricted $R_v>0$**, either implementation of each withdrawal, arbitrary signed own levels and unrestricted behavioral deviations. Equivalently the conclusion is uniform when the four indicated ratios or prices range on positive compact sets. The proof either uses an original sure opening or constructs a proper stationary row with all four players active.

Suppose there is a failing subsequence. All sure openings fail there, so $\Delta/K$ stays bounded and $R_v/K^2\to dr/l$ by the preceding inequalities. Pass to a subsequence giving $\Delta/K\to\delta$. Put $x,y,s,t$ for the respective odds of $u,v,a,b$, and $h_i$ for the one-date rival exit probabilities. Put $H_N=1$ or $h_u$ and $H_L=1$ or $h_a$ according as the respective withdrawal is passive or participating. The four stationary fields are
$$
\begin{split}
 F_u&=-my+e_us+ct+NH_Nyt-R_u h_uyst,\\
 F_v&=-nx-fs+dt-R_vh_vxst,\\
 F_a&=hx+iy-jt+L H_Lxyt-K h_a xy,\\
 F_b&=-kx+ly+gs-R_b h_b xys .
\end{split}                                                     \tag{11}
$$

First suppose $c>m$, or $c=m$ with $N$ passive. Use fixed positive $b$ odds $t$ as the parameter, let $q=t/(1+t)$, and put $x=X/K$, $s=S/K$. At the limit the normalized $v,b$ equations give $y=t$ and $XS=l/(rq)$. Indeed they read $d t-(dr/l)XS\,tq=0$, $ly-rXS\,y[y/(1+y)]=0$ on positive variables. Their derivative in $(XS,y)$ is nonsingular. With $H_0=1-(1+t)^{-2}$ and $H_{N,0}=1$ or $H_0$, the $u$ row then sets
$$
 S=\frac{N_0 H_{N,0}+(c-m)/t}{w H_0},\qquad X=\frac{l}{rqS}.
$$
It is positive and simple. The remaining field $F_a/t$ tends to
$$
 i-j+X[\lambda H_{L,0}t-H_0],\qquad H_{L,0}=1\text{ or }H_0 .
$$
At sufficiently small fixed $t>0$ this is negative: $X=O(t)$ when $c>m$, while $X$ is bounded when $c=m$ and $N$ is passive. At sufficiently large fixed $t$ it is positive, since $X$ tends to the positive number $lw/(rN_0)$. The exact first three equations $F_v=F_b=F_u=0$ continue by compact implicit charts on the fixed interval between these endpoints; the parameters are $1/K$ and the converging scaled prices. The zero of the remaining comparison gives the original full row.

It remains to allow $c=m$ and participating $N$, with either $L$. Write $\epsilon=1/K$, $r_\epsilon=R_b/K^2$, $\delta_\epsilon=\Delta/K$, $w_\epsilon=R_u/K$ and $\lambda_\epsilon=L/K$. Parameterize the odds by
$$
 x=\epsilon P/t,\qquad s=\epsilon S,\qquad y=t+\epsilon Z/t,
 \qquad \eta=\epsilon/t^4 .
$$
The whole limiting interval needed here consists of two segments, $t=0$, $0\le\eta\le E$, and $\eta=0$, $0\le t\le T$, for positive finite $E,T$ to be chosen. Substitute $\epsilon=\eta t^4$ in the next equations and define $A_0=k/l-n/d>0$ by $D>0$, $B_0=f/d+g/l$. Three regular comparisons are $F_v/(dt)$, $(F_v/d-F_b/l)t/\epsilon$ and $F_u/t^3$. Written without vanishing denominators they are
$$
\begin{split}
0={}&1-(n/d)\eta t^2P-(f/d)\eta t^3S
  -[(r_\epsilon-\delta_\epsilon\epsilon)/l]PS(h_v/t),\\
0={}&-Z+A_0P-B_0 S t+
   (r_\epsilon PS/l)Z\left[h_b/t+\frac{1}{(1+x)(1+s)(1+y)(1+t)}\right]
   +(\delta_\epsilon/l)PSt h_v,\\
0={}&-m\eta Z+e_u\eta t S+
       (N-w_\epsilon S)(y/t)(h_u/t).
\end{split}                                                     \tag{12}
$$
All three equations extend smoothly to the two segments: $x=\eta t^3P$, $s=\eta t^4S$, $y/t=1+\eta t^2 Z$ and the numerators of every $h_i/t$ cancel one factor of $t$. The second equation uses $h_b-h_v=(y-t)/[(1+x)(1+s)(1+y)(1+t)]$.

On the segment $\eta=0$ the first equation gives $PS=l(1+t)/r$, the third gives $S=N_0/w$, and the second determines $Z$ with derivative $1/(1+t)>0$. On the segment $t=0$ the first gives $PS=l/r$, the second gives $Z=-A_0P$, and the third gives
$$
 \frac{wl}{rP}=N_0+\frac{m\eta A_0P}{2}.
$$
This has a unique simple positive solution, which tends to zero as $\eta\to\infty$. Both solutions agree at the common endpoint. The described successive solves give a nonsingular derivative with respect to $(P,S,Z)$ throughout the compact two-segment path. In particular a continuous exact positive solution $P,S$ with bounded $Z$ persists near the path by the implicit function theorem and compactness. Local uniqueness glues the solution graphs near the corner. For each small $\epsilon>0$, the parameter curve $(t,\epsilon/t^4)$ for $(\epsilon/E)^{1/4}\le t\le T$ lies uniformly near that compact path (the smaller of $t,\epsilon/t^4$ is at most $\epsilon^{1/5}$). The remaining actual odds are positive there, since $y/t=1+\eta t^2Z$ tends uniformly to one on this curve.

The normalized final comparison is
$$ F_a/t=h\eta t^2P+i(y/t)-j+P(y/t)[\lambda_\epsilon H_L-h_a/t]. $$
At $t=0$, $\eta=E$, its limit is $i-j+P(\lambda H_{L,0}-2)$, with $H_{L,0}=1$ or zero there. Choose finite $E$ large enough for a strictly negative value, using $j>i$. At $\eta=0$, $t=T$, the limit is
$$ i-j+\frac{lw(1+T)}{rN_0}[\lambda H_{L,0}-H_0/T], $$
with $H_{L,0}=1$ or $H_0$ there. It is strictly positive for a sufficiently large finite $T$. The intermediate value theorem on the true curve completes the construction of a positive proper original stationary row. As before the geometric rival survival gives the uniform payoff target for all unilateral stopping laws.

**An interior quadratic tail with no sure opening.** At printed W21 take
$$
 N=2,\quad L=K/2,\quad R_u=13K/90,\quad R_b=K^2/100,\quad
 R_v=2(R_b-2K/25).
$$
For all sufficiently large $K$, all four withdrawal implementations have a proper four-player original equilibrium by (10), while every sure opening and the $013$ stationary triple fail. Indeed $KN>mL$, and the sole-$v$ odds are $x=10/K$, $s=10/K$, $z=9/5$. Its failed-guard inequality is $20<144/5$ after multiplying by $K$. At sole $b$ let $C'=j/L=4/K$, $E'=d/R_v$. Its required positive odds $x_b$ satisfy $x_b^2+2C'x_b=R_u C'E'$. Thus $Kx_b$ tends to the positive root $X_b$ of $X_b^2+8X_b=520/9$, which is less than five. Multiplying its required gain by $K^2$ gives the limit $2X_b^2+32-100<0$. For the $013$ guard, at passive $N$ the stationary $b$ odds are $3/8$, and at participating $N$ they satisfy $t h_u(t)=3/8$ with $h_u=1-[(1+4t)(1+t)]^{-1}$, hence $t<1$. In either case $t/H_*<2$ because $H_*\ge t/(1+t)$ and $t<1$. The coefficient of $K$ contributed by $L=K/2$ on the right of the guard (1) is strictly below one in both implementations. Its remaining term is fixed, so the guard fails at large $K$. The all-price rank theorem therefore gives exact rank four. The inequalities are strict on a neighborhood of the four displayed limiting ratios and of $\Delta/K$.

The sufficient price conditions of the two earlier three-date theorems also miss this family: one bounds $K$ by $K_*(G)$ and the other requires $R_b=O_G(K)$. No assertion here excludes every actual period of those shapes. Other relative growth regimes, including intermediate $R_b$ and vanishing or diverging ratios among the four in (10), remain unresolved on these four supports.

### Two completely free prices throughout the quadratic band

Under the same singleton conditions $c\ge m$, $j>i$, choose $M_G>0$ large enough that
$$
 \frac{M_G^2}{1+M_G}(1-i/j)>f/d+gi/(lj).
$$
For $N$ and $R_b/K^2$ in arbitrary fixed compact positive intervals, and $K$ sufficiently large, **every $L>0$, every $R_v>0$ and every $R_u\ge M_G N$** have an original uniform-equilibrium payoff. The other two withdrawals can take either implementation. This strengthens (10), which asked for $L$ and $R_u$ each to be comparable to $K$. At fixed $G$ and fixed such compact price intervals, a possible counterexample in this quadratic band must have bounded $R_u$.

Pass to a subsequence on which all sure openings fail, writing $r_\epsilon=R_b/K^2\to r>0$, $N\to N_0>0$, and $\epsilon=1/K$. The sure inequalities in the proof of (9) show that $\lambda_\epsilon=L/K<N/m$ and that the sole-$v$ odds $x_s,s_s$ have both $Kx_s$ and $Ks_s$ bounded above and away from zero. Indeed, putting $X_s=Kx_s$, $S_s=Ks_s$, one has $X_s S_s=l/r_\epsilon$ and $n X_s+fS_s<(dg/j)(1-i/X_s)/r_\epsilon$. In particular $\lambda_\epsilon z_s=1-i/X_s$ stays bounded away from zero. The last own indifference of that opening gives $m=(N-(R_u/K)S_s)z_s$, bounding $R_u/K$ above. Take $\lambda_\epsilon\to\lambda\ge0$, $R_u/K\to w\ge0$. If both limits are positive, (10) applies.

If $\lambda=0$, the lower bound on $\lambda_\epsilon z_s$ implies $z_s\to\infty$, so $w>0$. At arbitrary fixed positive trial $T$ use
$$
 x=\epsilon X,\quad s=\epsilon S,\quad t=T/\lambda_\epsilon,
 \quad y=V/\lambda_\epsilon .
$$
Put $b_\epsilon=\Delta/L\in(0,g/j)$ and take a convergent subsequence. Impose the three comparisons $F_v/(dt)=0$, $(F_v/(dt)-F_b/(ly))/\lambda_\epsilon=0$ and $F_u/(yt)=0$. Their smooth limits give successively $XS=l/r$, $V=T$, $S=N_0/w$, all simple. In the second comparison the grand contribution from the difference of hazards is $(r_\epsilon/l)XS(h_b-h_v)/\lambda_\epsilon$, and
$$
 \frac{h_b-h_v}{\lambda_\epsilon}
 =\frac{V-T}{(1+x)(1+s)(\lambda_\epsilon+V)(\lambda_\epsilon+T)} .
$$
The remaining grand coefficient difference after division is $\epsilon b_\epsilon XS h_v/l$, and the singleton corrections have a factor $\epsilon$. The third comparison reads $-m/t+c/y+e_us/(yt)+N H_N-(R_u/K)S h_u=0$. All functions extend near positive compact intervals of $T$. At the selected limits the final comparison $F_a/t$ is $i-j+X(T-1)$, negative at $T=1$ and positive at sufficiently large $T$. Implicit continuation and the intermediate value theorem give the full proper row.

It remains to treat $w=0$, in which case $N_0>0$ and the sure-$v$ formulas force $\lambda>0$. Put $\mu=R_u/N\ge M_G$, $\nu=\mu/K\to0$. Along a subsequence $\mu\to M\in[M_G,\infty]$ and $\Delta/K\to\delta\in[0,g\lambda/j]$. Use inverse odds $p=1/y$, $q=1/t$ on this different scale:
$$
 x=\mu X/K^2,\quad s=S/\mu,\quad p=\nu P,\quad q=\nu Q,
$$
where $Q>0$ is now the trial parameter. Define
$$ V=F_v/(dt)=1-q(nx+fs)/d-(R_v/d)xs h_v,\qquad
 B=F_b/(ly)=1+p(-kx+gs)/l-(R_b/l)xs h_b. $$
The three regular equations $pqF_u/N=0$, $V=0$, $pq F_a/\nu=0$ successively give in the limit
$$ S=1,\qquad X=l/r,\qquad P=(iQ+\lambda l/r)/j . $$
Indeed the first has limit $1-S$, the second has limit $1-(r/l)XS$, and the third has limit $iQ-jP+\lambda X$. The relevant rival exit probabilities tend to one because $v,b$ are both near sure. The equations extend smoothly using $\epsilon,\nu,1/\mu$ as separately converging coefficients and have the indicated nonsingular triangular derivative.

For finite $M$ the remaining comparison $K(V-B)$ at these roots tends to
$$
 \left[\frac{M^2}{M+1}-f/d\right]Q
 -\left[\frac{M^2}{M+1}+g/l\right]P+\delta/r .                 \tag{13}
$$
In fact $h_b-h_v=(q-p)/[(1+x)(1+s)(1+p)(1+q)]$, the price difference contributes $(\Delta/K)XS h_v/l$, and $Kqs=SQ$, $Kps=SP$. The terms from $K qx,Kpx$ vanish since $\nu\to0$. For $M=\infty$ use $(K/\mu)(V-B)$: the same calculation gives $Q-P$. Substituting the affine positive $P$ above, (13) is strictly negative at $Q=0$, since $\delta\le g\lambda/j$ and $M>0$. Its slope is positive by the choice of $M_G$. The limiting comparison $Q-P$ has the same endpoint signs since $i<j$. Thus in both cases there are two strictly positive finite trial values with opposite signs. The compact implicit continuation of the three regular equations supplies a zero of the fourth between them. This completes the original equilibrium proof throughout the claimed band.

### Every pair of mate grand prices in a quadratic region

At the printed W21 matrix take **passive $N$ and participating $L$**, with the same roles $(u,v,a,b)=(1,0,2,3)$. There is an open neighborhood of
$$
 (N,L/K,R_b/K^2)=(10,8,2/25)
$$
such that, throughout this neighborhood and for all sufficiently large $K$, **every pair $(R_u,R_v)\in(0,\infty)^2$** has an original uniform-equilibrium payoff. The bound on $R_u$ in the preceding theorem is removed in this region. The new return uses two full dates followed by a proper $uv$ date, the same schedule as in the [certified fixed-price nonstationary example](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md), on a different W21 support and at a different singleton magnitude. The proof allows every signed choice of the four own singleton levels.

By the preceding result $R_u\ge3N$ is already covered: at the printed matrix $[9/4](1-i/j)=9/8>f/d+gi/(lj)=1$. It suffices by contradiction and subsequence selection to treat $K\to\infty$ with the three displayed ratios tending to their stated center and $R_u\to R\in[0,30]$. A failing sequence would miss every sure opening. Its sole-$v$ odds from the proof of (9) satisfy $Kx_s\to5$, $Ks_s\to5/2$ and $z_s\to1/10$, since $(R_u/K)Ks_s\to0$. Therefore the necessary failed guard $n Kx_s+f Ks_s<d(\Delta/K)z_s/(R_b/K^2)$ forces $\liminf\Delta/K\ge3$. The failed sole-$b$ guard gives $\limsup\Delta/K\le4$. Pass to $\Delta/K\to\delta\in[3,4]$.

Write $\epsilon=1/K$, $r_\epsilon=R_b/K^2\to r=2/25$ and $\lambda_\epsilon=L/K\to8$. The four odds on each of the first two dates $j=0,1$ are
$$
 (\epsilon X_j,y_j,\epsilon S_j,t_j).
$$
Let $q_{v,j}=y_j/(1+y_j)$ and $q_{b,j}=t_j/(1+t_j)$. The native forced values $U_j,V_j,A_j,B_j$ on these dates, in role order, are
$$
\begin{split}
 U_j&=\epsilon R_u q_{v,j}q_{b,j} S_j/(1+\epsilon S_j),\\
 V_j&=(R_v/K^2)X_jS_j q_{b,j}/D_j',\qquad
 B_j=r_\epsilon X_jS_j q_{v,j}/D_j',\\
 A_j&=\frac{X_j y_j(1-\lambda_\epsilon t_j)}
              {(1+\epsilon X_j)(1+y_j)(1+t_j)},\qquad
 D_j'=(1+\epsilon X_j)(1+\epsilon S_j).
\end{split}
$$
On the third date set $P=V_0/n$, $Y=U_0/(m\epsilon)$, and prescribe odds $(P,\epsilon Y,0,0)$. These are exactly both active indifferences there, with $U_2=V_2=0$. Its quiet prescribed values are
$$
 A_2=\frac{hP+i\epsilon Y+A_0}{(1+P)(1+\epsilon Y)},\qquad
 B_2=\frac{-kP+l\epsilon Y+B_0}{(1+P)(1+\epsilon Y)} .
$$
Its two waiting guards are $(1+P)(1+\epsilon Y)A_2\ge PY$ and $B_2\ge0$.

The other eight equations set each forced value to its passive receipt plus the rival blank probability times its next value. They are smooth in the eight odds variables and scaled prices at $\epsilon=0$. For example after division by each rival blank probability the $v,b,a$ rows at dates $j=0,1$ read
$$
\begin{split}
 (R_v/K^2)X_jS_j t_j+n\epsilon X_j+f\epsilon S_j-dt_j&=V_{j+1},\\
 r_\epsilon X_jS_j y_j+k\epsilon X_j-ly_j-g\epsilon S_j&=B_{j+1},\\
 (1-\lambda_\epsilon t_j)X_jy_j-h\epsilon X_j-iy_j+j_0t_j&=A_{j+1},
\end{split}
$$
with $j_0=-G_{ab}=2$ denoting the singleton magnitude. The $u$ row is $my_j-e_u\epsilon S_j-ct_j-Ny_jt_j+R_u\epsilon y_jS_jt_j=U_{j+1}$. The symbol $j$ in the remaining formulas indexes dates.

Here is an invertible successive solution of the limiting equations. Put $C_j=rX_jS_j/l$, locally using $C_j,X_j$ as variables. The two $u$ rows set $y_j=t_j/(1-10t_j)$. Thus the ratio of the two proper rival hazards on a full date is $q_{v,j}/q_{b,j}=(1+t_j)/(1-9t_j)$, strictly increasing on $0<t_j<1/10$. The last $v$ row sets $C_1=1$, and the last $b$ row then says $B_2=0$. Since $P=V_0/n$ and $B_0/V_0=(l/d)q_{v,0}/q_{b,0}$, this last condition sets $q_{v,0}/q_{b,0}=kd/(ln)=4$. The first $v$ row gives $C_0=1+q_{b,1}/t_0$. Substituting into the first $b$ row gives $q_{v,1}/q_{b,1}=y_0/t_0$. Each ratio uniquely determines its odds with nonzero derivative. The resulting values are
$$
 t_0=3/37,\quad y_0=3/7,\quad t_1=3/34,\quad y_1=3/4,
 \quad C_0=2,\quad P=3/10.
$$
In particular $1-8t_j>0$ at both dates. The positive linear changes from $X_j$ to $A_j$ are therefore invertible. Since $L$ is participating, the remaining two equations in these variables reduce to
$$
 D_j A_j=y_j-2t_j+A_{j+1},\qquad D_j=(1+y_j)(1+t_j),
 \qquad A_2=(P+A_0)/(1+P).
$$
The cyclic multiplier $1/[D_0D_1(1+P)]$ is strictly below one, so these rows are nonsingular. Their solution and the original variables are
$$
 A_0=773/1280,\quad A_1=2761/4144,\quad
 X_0=3865/624,\quad X_1=2761/480,\quad
 S_0=3120/773,\quad S_1=6000/2761.
$$
This gives a positive simple zero of the eight genuine phase equations. The implicit function theorem continues it at all sufficiently late prices.

It is important to check the third-date $b$ guard to one further order because its limiting assigned value is zero. On the exact solutions, substitute the last $v$ equation with $V_2=0$ into the last $b$ equation. This gives exactly
$$
 B_2=\epsilon X_1\left[k-\frac{R_b}{R_v}\frac{ny_1}{t_1}\right]
 -\epsilon S_1\left[g+\frac{R_b}{R_v}\frac{fy_1}{t_1}\right]
 +\left(\frac{dR_b}{R_v}-l\right)y_1 .
$$
Thus
$$
 \lim K B_2\ \ge\ (2-17/4)X_1-(1+17/4)S_1+3y_1/r
 =6668637/1767040>0
$$
using the limiting variables above and $\delta\ge3$. For the other quiet guard the limiting left minus right after clearing the denominator is $P+A_0-P R q_{v,0}q_{b,0}S_0/m$. Even at $R=30$ this is $85657/989440>0$. Every sufficiently late perturbed period therefore satisfies both actual guards. All scheduled odds are positive even when $R\downarrow0$ along the sequence, because each actual $R_u$ is positive. A rival exits with positive probability on every full row, so the local comparisons give the unrestricted terminal equilibrium and its fixed uniform payoff by geometric survival. This contradicts the proposed failure sequence and proves the neighborhood assertion.

The example still has a failed triple guard throughout a neighborhood when $K$ is large. In fact at $N=10$ its passive-$N$ stationary odds are $t=3/40$, and the $L=8K$ term of the participating-$L$ guard contributes only $3K/5$. Also $KN>mL$. Thus the solved tables in this region have exact rank four even as both grand prices vary over their entire positive quadrant.

The same complete positive $(R_u,R_v)$ quadrant is covered on the **passive $N$, passive $L$** support on an open neighborhood of $(N,L/K,R_b/K^2)=(7,4,1/20)$, again for all sufficiently large $K$ and at the printed singleton magnitude. Here only $a$'s equations change. Its actual forced value, at the limit, is $A_j=X_j y_j/D_j$, while its waiting receipt includes $\lambda X_j y_jt_j/D_j$. Thus the linear solve uses
$$
 (1-\lambda t_j)D_j A_j=y_j-2t_j+A_{j+1}.
$$
All mate and $b$ rows, the third-date guards and the argument for unrestricted $R_u,R_v$ remain valid. For completeness the exact limiting values are
$$
 (t_0,y_0,t_1,y_1,P)=(3/25,3/4,3/22,3,3/7),\qquad
 ((1-4t_0)D_0,(1-4t_1)D_1)=(637/625,250/121).
$$
Their product times $1+P$ exceeds one, giving a nonsingular positive cyclic solution. One obtains
$$
 A_0=1646/567,\quad A_1=495869/202500,\quad
 X_0=46088/6075,\quad X_1=45079/12150,\quad
 S_0=30375/5761,\quad S_1=243000/45079.
$$
The sole-$v$ limits are $Kx_s=7/3$, $Ks_s=60/7$ and $z_s=1/7$, so failed sure openings give $229/120\le\delta\le2$. Substitution in the same scaled $b$ guard yields the positive lower bound $499685092/30428325$. Using $R\le21$ gives the strictly positive pair-date $a$ numerator margin $105420437/91461636$. The coefficient of $K$ on the stationary triple's right side is now $4t/H_*=2635/2947<1$ at $t=3/28$. As $KN>mL$, exact rank four follows on this second open region as well. Both quadratic neighborhoods concern full two-dimensional price quadrants; they do not cover arbitrary triples of ratio limits.

## All competing price scales for a participating grand withdrawal

On $(u,v,a,b)=(1,0,2,3)$ take **participating $L$**, so $Z_a(I)=-L$, and either implementation of $N$. Suppose $j>i$ and $c\ge m$ at the hard W21 singleton matrix. For passive $N$ the restriction $c\ge m$ can be dropped. Use $M_G$ from the quadratic-band theorem. For **every fixed compact positive interval of $N$**, all sufficiently large $K$ yield an original uniform-equilibrium payoff for
$$
               R_u\ge M_G N,\qquad L,R_v,R_b>0
$$
with the three latter prices completely independent and unrestricted, and with **no upper bound** on $R_u$. In particular this result covers the intermediate values $K\ll R_b\ll K^2$ as well as both ends, and leaves only bounded $R_u$ at every fixed $N$ in the large-$K$ search on these two supports. Signed levels and unrestricted behavioral deviations are as before.

Suppose otherwise and take failing tables with $K\to\infty$, $N\to N_0>0$. Write $b_0=R_b/K$, $\mu=R_u/N$, $\nu=\mu/b_0$, and $\lambda_K=L/K$. Failed sure openings give
$$
 0<\Delta=R_b-lR_v/d<gL/j,\qquad 0<\lambda_K<N/m.
$$
At sole $v$ use its odds $x_s,s_s,z_s$. Then
$$
 x_s s_s=l/R_b,\quad
 K=i/x_s+Lz_s,\quad m=(N-R_u s_s)z_s,\quad
 n x_s+f s_s<d\Delta z_s/R_b<dgK/(jR_b).
$$
In particular $\mu<x_s R_b/l<dgK/(jnl)$ uniformly. If $b_0$ stays bounded, all grand prices are $O_G(K)$ (with $N$ in its given compact interval). The additional grand withdrawal $L$ is $O(K)$, the two possible placements of the bounded price $N$ satisfy their scale bounds, and the [large-triple theorem](ASTRA_ORDERED_DEBT__A_THREE_OR_FOUR_PLAYER_RETURN_AT_A_WITNESS_TWENTY_ONE_TRIPLE_PRICE.md) gives original equilibrium. Its other grand entries are allowed up to $\delta_G K^{3/2}$. We may therefore take $b_0\to\infty$. Also (9) bounds $b_0/K$ above. Pass to convergent $\lambda_K\to\lambda\ge0$, $\Delta/L\to d_L\in[0,g/j]$ and a limit for $\nu\in[0,\infty]$.

For all the remaining charts use the true odds
$$ x=(\mu/R_b)X,\qquad s=S/\mu. $$
Thus $R_b xs=XS$, $R_u s=N S$, and $Kx=\nu X$. First suppose the limit of $\nu$ is positive, possibly infinite. Then $\mu\to\infty$ but $\mu/R_b\to0$, even if $\nu$ diverges, by the bound $\mu=O(K)$. Set $t=T/\lambda_K$ and $y=V/\lambda_K$ with $T>0$ the trial parameter. Use the two normalized comparisons
$$
 E_v=F_v/(dt),\qquad (E_v-F_b/(ly))/\lambda_K .
$$
These equations extend regularly even when $\lambda=0$. In the divided difference, the grand terms are
$$ \frac{XS}{l}\frac{V-T}{(1+x)(1+s)(\lambda_K+V)(\lambda_K+T)}
          +\frac{(\Delta/L) XS h_v}{l b_0}.$$
Its linear terms have coefficients $x$ or $s$, over $dT$ or $lV$. In $E_v$ the leading grand term is $-(1-\Delta/R_b)XS h_v/l$. At the limit the two equations determine $V=T$ and $XS=l/q$, where $q=T/(\lambda+T)$ (equal to one for $\lambda=0$). Their derivative in $(V,XS)$ is nonsingular at all positive $T$. The $u$ comparison divided by $yt$ then determines
$$
 S=\frac{H_{N,0}+(c-m)\lambda/(N_0T)}{H_0},
 \qquad H_0=1-(1-q)^2,\qquad H_{N,0}=1\text{ or }H_0 .
$$
It is positive and simple on every compact interval $1\le T\le T_1$: if $N$ is passive and $c<m$, its numerator is at least $1-(m-c)/m>0$. This explains the weaker singleton hypothesis for that implementation.

The exact $a$ field on these charts has an important cancellation,
$$
 F_a/t=h x/t+i V/T-j+\nu X(V/T)h_a(T-1).                     \tag{14}
$$
It uses $L H_L= L h_a$ in the actual reward table. At $T=1$ the entire last term is identically zero, even when $\nu$ is unbounded; hence the limiting sign is the strict sign of $i-j$. Choose sufficiently large finite $T_1>1$. In the limiting controlled rows $X\to l$, $V/T=1$ and $h_a\to1$ as $T_1\to\infty$. Thus at this fixed endpoint (14) is strictly positive for all sufficiently late tables, also if $\nu$ diverges. The compact implicit continuation of the other three rows supplies an actual interior zero.

Finally take $\nu\to0$. The sure-$v$ odds satisfy $\mu s_s=l\nu/(Kx_s)\le l\nu/i\to0$; hence $z_s\to m/N_0$. Necessarily $\lambda>0$. Otherwise $Kx_s\to i$ by $1=i/(Kx_s)+\lambda_K z_s$, whereas the failed sure guard gives $fl/(Kx_s)<(dg/j)\lambda_K z_s\to0$. Along a further subsequence let $\mu\to M\in[M_G,\infty]$, $\Delta/K\to\delta\in[0,g\lambda/j]$. Keep the same $x,s$, and take inverse odds $p=1/y=\nu P$, $q'=1/t=\nu Q$. In the equations $pq' F_u/N=0$, $F_v/(dt)=0$, $pq' F_a/\nu=0$, the smooth limiting triangular solutions are now
$$ S=1,\qquad X=l,\qquad P=(iQ+\lambda l)/j. $$
Indeed $Kx=\nu X$, $Lx/\nu=\lambda_K X$ and all four rival exit probabilities occurring in those normalized equations tend to one. If $M<\infty$, the remaining comparison $b_0[F_v/(dt)-F_b/(ly)]$ tends to
$$
 [M^2/(1+M)-f/d]Q-[M^2/(1+M)+g/l]P+\delta .
$$
The grand difference is obtained from $h_b-h_v=(q'-p)/[(1+x)(1+s)(1+p)(1+q')]$, while $b_0q's=SQ$, $b_0ps=SP$. The singleton corrections involving $x$ vanish since $\mu^2/R_b=(\mu/K)\nu\to0$. For $M=\infty$ divide the comparison also by $\mu$, giving $Q-P$. In both cases the intercept after substituting $P$ is strictly negative and the slope is strictly positive by the choice of $M_G$ and $j>i$. The compact two-endpoint implicit argument gives an exact proper original row. This rules out every possible failure sequence in the theorem.

## Every grand price on an unbounded cone of nontrivial triple prices

At the printed W21 magnitude take $(u,v,a,b)=(1,0,2,3)$, **passive $N$ and participating $L$**. There is a neighborhood of $(10,11/2)$ in the positive $(N,L/K)$ plane and a constant $K_0$ such that
$$
 K\ge K_0,\quad (N,L/K)\text{ in that neighborhood},\qquad
 (R_u,R_v,R_b)\in(0,\infty)^3
$$
always give an original uniform-equilibrium payoff. Every one of these tables has exact absorbing rank four after shrinking the neighborhood and increasing $K_0$ if necessary. The three grand prices are independent, even when several tend to zero or infinity together. In particular no lower bound on $R_u$ and no restriction on $R_b/K^2$ are required. Besides the preceding stationary/sure alternatives, the proof uses a four-date cycle with three full dates. This is one of the sixteen exceptional six-position supports on a strict price subregion; other $N,L/K$ still require separate arguments.

Suppose along a sequence $K\to\infty$, $N\to10$, $L/K\to11/2$ that the original games fail. The all-competing-scales theorem permits reduction to $R_u\le3N$, so pass to $R_u\to R\in[0,30]$. Sure failure gives $0<\Delta=R_b-lR_v/d<gL/j$; here $d=2,l=g=1,j=2$. The dense large-$K$ theorem eliminates $R_b/K^{3/2}\to0$ since $L,R_u,R_v$ then satisfy their controlled grand bounds. Write
$$ b_0=R_b/K,\qquad r_K=b_0/K. $$
We may consequently take $b_0\ge c_1\sqrt K$ for a fixed $c_1>0$ along the sequence, so $b_0\to\infty$, $K/b_0^3\to0$. By (9), pass to $r_K\to r\in[0,1/8]$ and $\Delta/K\to\delta$. The failed sole-$v$ comparison, exactly as above but with $s_s$ multiplied by $b_0$, gives
$$
 Kx_s\to X_s=20/9,\qquad b_0 s_s\to1/X_s,qquad z_s\to1/10,
 \qquad \delta\ge5(r X_s+1/X_s).
$$
Indeed $Kx_s\ge i=1$, so $s_s\le1/b_0$ and $R_u s_s\to0$. These estimates also hold when $r=0$.

On the first two dates use odds $(X_j/K,y_j,S_j/b_0,t_j)$, $j=0,1$. The cyclic return will place either a single $uv$ date or a $uv$ date followed by one more full date before the next first date. In both cases the first two full dates have the same limiting controls as the preceding two-date calculation, with the triple price there now $11K/2$ and with $X_j S_j$ in place of $rX_j S_j$. Their common limits are
$$
 t_0=3/37,\ y_0=3/7,\ t_1=3/34,\ y_1=3/4,\quad
 P_0=V_0/n=3/10,\qquad B_0=kP_0,
$$
$$
 A_0=773/1280,\ A_1=2761/4144,\qquad
 X_0=3865/984,\ X_1=2761/840,\quad S_0=1968/3865,\ S_1=840/2761 .
$$
Here $U_j,V_j,A_j,B_j$ denote the original native phase payoffs. In particular $b_0 U_0\to u_0=R q_{v,0}q_{b,0}S_0$. The $v,b$ offers tend to $(d/l)X_j S_j q_{b,j}$ and $X_j S_j q_{v,j}$, and the $a$ offers tend to $X_j y_j(1-(11/2)t_j)/D_j$. Thus the positive simple root on the first two full dates follows from exactly the six hazard/product solves and the positive affine $a$ recursions already proved, provided their normalized third-date child has
$$
 U_2=V_2=0,\qquad
 A_2=(hP_0+A_0)/(1+P_0),\qquad B_2=(B_0-kP_0)/(1+P_0).
                                                               \tag{15}
$$
These last two expressions are identities before enforcing $B_0=kP_0$.

There is a common positive $b$ waiting margin on the $uv$ date in both returns. The exact last-$v$ and last-$b$ comparison from the preceding construction, now with $s_1=S_1/b_0$, gives
$$
 \lim b_0 B_2\ \ge r[(k-(l/d)n y_1/t_1)X_1+5X_s y_1]
       -(g+(l/d)f y_1/t_1)S_1+5y_1/X_s
 =\frac{3151}{3360}r+\frac{3987}{44176}>0 .                  \tag{16}
$$
The formula uses only $V_2=0$ on that actual date, $R_b/R_v\to l/d$ and the displayed lower bound for $\delta$. It does not assume a convergence rate for the hazards.

When $r>0$ and $u_0<m r(h+A_0/P_0)$ use just the previous $uv$ date. It has odds $P=V_0/n$, $U_0/m$. Its $a$ waiting guard tends, after clearing the pair denominator, to $hP_0+A_0-P_0u_0/(mr)>0$. Its $b$ guard follows from (16). Its two active native payoffs are zero, (15) holds in the limit, and the smooth simple-root continuation on the first two full dates is the one already proved.

In all the other cases insert the following **full date immediately after $uv$**. Use $Z,Y,S,T>0$ for its four new variables and prescribe odds
$$
               (r_K Z,\ Y/b_0,\ S/b_0,\ T/b_0).
$$
On the preceding $uv$ date the exact odds are $V_m/n$, $U_m/m$, where the subscript $m$ denotes the inserted full date's original forced values. This notation leaves the singleton coefficient $m=-G_{uv}$ unchanged. Its prescribed $a,b$ values are obtained by waiting as in the preceding construction.

At the limit write $z=rZ$. The inserted date's four exact indifferences, after multiplying the $u$ equation by the rival odds denominator and $b_0$, and the other three by their respective rival odds denominators, become
$$
 mY=e_u S+cT+u_0,\qquad
 (d/l)ZST=V_0-nz,\qquad ZY=A_0+hz,\qquad ZYS=B_0-kz .
                                                               \tag{17}
$$
For example its three products $K (r_K Z)(Y/b_0)$, $R_b(r_K Z)(S/b_0)(Y/b_0)$ and $R_b(r_K Z)(S/b_0)(T/b_0)$ are exactly $ZY$, $ZSY$ and $ZST$. The additional term from participating $L$ in the $a$ comparison has a factor $t=T/b_0$, and the $N$ term in the scaled $u$ comparison is $N YT/b_0$. Both disappear. The inserted $u$ offer is nonnegative and $O_R(b_0^{-3})$. Its other three assigned values, equivalently computed by waiting from the child, are
$$
 V_m=(V_0-nz)/(1+z),\qquad
 A_m=(A_0+hz)/(1+z),\qquad B_m=(B_0-kz)/(1+z).
$$
In particular the proper $u$ odds on the preceding pair tend to $P=(P_0-z)/(1+z)$. Combining the two successive $u$ chances exactly recovers (15) for all nearby $P_0,B_0,A_0,z$, since $(1+P)(1+z)=1+P_0$. Thus the limiting equations of the two earlier full dates really are the same as before. This cancellation allows the full date to modify the very small value $U_m$ without changing the limiting $a,b,v$ totals supplied to those two dates.

At that simple outer solution $B_0/V_0=k/n$, so (17) determines $T/Y=1/\beta$, $Y=hr+A_0/Z$ and $S=(B_0-krZ)/(A_0+hrZ)$. The remaining condition is
$$
 (m-c/\beta)(hr+A_0/Z)
       = e_u\frac{B_0-krZ}{A_0+hrZ}+u_0 .                    \tag{18}
$$
Its left minus right is positive for small $Z>0$ because $m-c/\beta>0$. If $r=0$ it is negative for all sufficiently large $Z$, even when $u_0=0$, since $e_u B_0/A_0>0$. If $r>0$, take the upper endpoint $Z=P_0/r$. Its limiting difference there equals $(m-c/\beta)r(h+A_0/P_0)-u_0<0$, since the original pair case failed and $m-c/\beta<m$. There is a positive simple root strictly before this endpoint: multiplication by $Z(A_0+hrZ)>0$ gives a polynomial of degree at most two, with opposite strict end signs. At that root $Y,S,T$ and $P$ are positive. The case $r=0$ directly gives a simple linear root after multiplication.

For precision in applying the implicit function theorem to the joint period, one can first introduce $V_m,A_m,B_m$ as three auxiliary variables. Determine them by the inserted date's waiting formulas before imposing equality with its forced offers. At the limit these formulas give the three fractions above; (15) then removes every inserted variable from the outer equations. Solve their previous nonsingular block first. With those values held fixed the last three equations of (17) determine $Y,S,T$ as functions of $Z$ on $0\le rZ<P_0$, and the remaining equation has the simple root (18). This is a nonsingular triangular solve of the full limiting system. The exact normalized indifferences extend smoothly to $1/b_0=0$ with $r_K$, $R_u$, $\Delta/K$ and $L/K$ convergent: after substitution, $1/K=r_K/b_0$ and $R_v/R_b=(d/l)[1-(\Delta/K)/b_0]$. In particular the exact pair odds involve $U_m$, whose explicit rational forced formula has a factor $b_0^{-3}$. Local implicit continuation yields proper positive odds solving every active comparison on the actual finite games, even if the limiting $R$ is zero.

On the $uv$ date the $a$ forced numerator now tends to zero since $K U_m=O(K/b_0^3)\to0$. The assigned limiting payoff from (15) is positive. Its other quiet guard holds strictly by (16). All three full dates and both designated movements on the pair date satisfy their actual indifferences by construction. Any unilateral replacement faces geometric rival absorption on repeated full dates. This proves the original fixed-target result and contradicts the proposed failure. For exact rank four, the stationary triple's $L$ coefficient is $(11/2)(3/40)=33/80<1$ at the central $N$, and $KN>mL$; the all-price three-identity criterion gives the strict rank exclusion in a neighborhood.

## All four remaining prices once the passive mate withdrawal exceeds a singleton threshold

Take the printed W21 singleton magnitudes, passive $N$ and participating $L$, still with $(u,v,a,b)=(1,0,2,3)$. For **any compact interval $I\subset(3,\infty)$** there is $K_I$ such that
$$
 N\in I,\quad K\ge K_I,\qquad L,R_u,R_v,R_b\in(0,\infty)
$$
independently always give an original uniform-equilibrium payoff. Thus the participating grand withdrawal can take every size together with the three positive grand prices. The minimum absorbing rank is the previously determined three or four according as the sure-pair or stationary-triple guard passes or both fail.

More generally fix a hard strict W21 singleton matrix with $j>i$. For $N>\max(0,m(\beta-1))$, let $t$ be the unique solution in $(0,m/N)$ of
$$ y=ct/(m-Nt),\qquad
 \frac{y/(1+y)}{t/(1+t)}=\beta .
$$
The ratio increases from $c/m<\beta$ to $1+N/m>\beta$. Set $P_0=\alpha t/(1+t)$. The same conclusion holds on every compact positive $N$ set with this strict threshold and
$$ i y-jt+hP_0/(1+P_0)>0.                                    \tag{19} $$
For the printed matrix $\beta=4$, $i=1$, $j=2$; $y/t>4$ at this root, so (19) follows throughout the stated $N$ interval.

To prove the assertion, take a hypothetical sequence of failures with $K\to\infty$ and $N$ convergent in the stated compact set. Use the all-competing-scales theorem to assume $R_u\le M_G N$, hence $R_u\to R\ge0$ on a subsequence. All sure openings fail. Put $b_0=R_b/K$, $r_K=b_0/K$, $\lambda_K=L/K$. As in the preceding proof take $b_0\ge c_1\sqrt K$, $r_K\to r\in[0,C_G]$, $\lambda_K\to\lambda\in[0,N_0/m]$, $\Delta/K\to\delta\in[0,g\lambda/j]$. Here $N_0$ is the limiting withdrawal; no positive lower bound on $\lambda$ or strict distance below $N_0/m$ is needed.

Use **one** initial main full date, of odds $(X/K,y,S/b_0,t)$ in role order. After it insert a possible solo-$b$ date, followed by a $uv$ pair and then either no further date or the full date with odds $(r_K Z,Y/b_0,S_m/b_0,T/b_0)$ already constructed in (17). Use $A_0,V_0,B_0$ for the native initial values of $a,v,b$. First give the solo date probability $\pi=0$. At the limit the main $u$ equation sets $y=ct/(m-N_0t)$ and its $v$ equation sets $XS=l$, since $R_v/R_b\to d/l$. Its $b$ equation gives $B_{\rm pair}=0$. In either return, (15) now enforces $B_0/V_0=k/n$. The main full offers have ratio $(l/d)q_v/q_b$, so this fixes $t$ at the unique simple root just displayed. In particular $P_0=V_0/n=\alpha q_b$. With $D_0=(1+y)(1+t)$ the remaining passive $a$ equation reads
$$ D_0 A_0=iy-jt+\frac{hP_0+A_0}{1+P_0}. $$
It has a unique positive simple solution by (19). The coordinate $X=A_0D_0/[y(1-\lambda t)]$ is finite and positive, even if $\lambda=N_0/m$, because $t<m/N_0$. Then $S=l/X$. All these solves have nonzero derivatives. The main $u$ value obeys $b_0U_0\to u_0=Rq_vq_bS$.

If $r>0$ and $u_0<m r(h+A_0/P_0)$, use just the pair after the solo date. Its $a$ quiet comparison has a strict positive limit. Otherwise use the inserted full date after the pair. Its limiting equations are exactly (17) and (18) with the present main values and the same positive $m-c/\beta$. Their earlier argument gives a positive simple root, with $0\le rZ<P_0$. The combined limiting $a,b,v$ totals are again exactly (15). The joint simple-root proof with three auxiliary waiting values therefore applies unchanged. In the latter case the $a$ quiet margin at the pair is strictly positive since $KU_m\to0$. These constructions control the pair's $a$ guard but can leave a negative small $b$ guard, which we now correct.

On the solo-$b$ date let $\pi=p/b_0$ with $p$ ranging from zero to some fixed finite $p_1$. Use the prescribed solo-date values
$$
 c\pi,qquad d\pi,qquad -j\pi+(1-\pi)A_{\rm pair},\qquad
 (1-\pi)B_{\rm pair}.
$$
They are the true conditional prescribed values, including at trial inputs where $b$ would prefer one of its two actions. All other exact indifferences are the same as before with these quantities replacing the main date's child. They have the same limiting simple root for every $p$ on this compact interval: the substitutions change the unscaled main equations by $O(1/b_0)$, and the inserted full date's scaled $u$ equation uses the following main-date forced value, which is independent of $\pi$ when computed from that row's odds. The compact implicit charts therefore yield a continuous family of exact solutions of those other indifferences, with the pair's strict $a$ margin and a positive limiting $A_{\rm pair}$. All statements remain true for arbitrarily large fixed finite $p_1$.

Along these solutions, eliminate $XS$ using the main full $v$ indifference with child $d\pi$. Its $b$ indifference gives exactly
$$
 \begin{split}
 (1-\pi)B_{\rm pair}={}&(X/K)[k-(R_b/R_v)ny/t]
 -(S/b_0)[g+(R_b/R_v)fy/t]\\
 &+(dR_b/R_v-l)y+(R_b/R_v)(y/t)d\pi .
 \end{split}                                                   \tag{20}
$$
After multiplication by $b_0$, the first three terms have a finite limit independent of $p$: use $r_K\to r$, $b_0(dR_b/R_v-l)\to l\delta$ and convergence of the selected main odds to the same solution for every $p$. The last term tends to $l(y/t)p$, of strictly positive slope. Consequently some fixed $p_1$ gives $B_{\rm pair}>0$ for all sufficiently late tables. If this margin is already nonnegative at $p=0$, take $p=0$. Otherwise continuity gives $p>0$ with $B_{\rm pair}=0$. The pair's $b$ quiet comparison now holds, and the inserted solo $b$ is obedient as well: at $p=0$ its value from waiting is nonnegative, while at an interior solution waiting and quitting both give zero. The solo-date quiet $u,v$ receive $c\pi,d\pi\ge0$ and their immediate offers are zero. Quiet $a$ receives $-j\pi+(1-\pi)A_{\rm pair}>0$ eventually and its forced offer against only $b$ is zero. All rows now obey the complete original comparisons. Rival geometric absorption after every unilateral replacement and compact payoff selection give the fixed signed uniform target.

This theorem covers the entire four-price positive orthant on the stated large-$K$, prescribed-$N$ range. It leaves moderate $K$, smaller $N$ and arbitrary higher completions unresolved.

## Every bounded passive withdrawal, including its zero limit

At the **printed W21 singleton magnitude**, $(u,v,a,b)=(1,0,2,3)$, passive $N$ and participating $L$, for each finite $N_{\max}>0$ there exists $K_{\max}(N_{\max})$ such that
$$
 0<N\le N_{\max},\quad K\ge K_{\max}(N_{\max}),\qquad
 L,R_u,R_v,R_b>0\text{ independently}
$$
give an original uniform-equilibrium payoff. This includes withdrawals tending to zero arbitrarily quickly as $K$ grows. A different four- or five-date period handles the small $N$ region. We use the [two solo dates](CODEX_PRICE_SIMPLEX__THREE_UNRESTRICTED_GRAND_PRICES_ON_A_WITNESS_TWENTY_ONE_RETURN.md) to obtain an interior scalar equation and combine them with the optional inserted full date (17).

First the all-competing-scales theorem for $R_u\ge M_G N$ is also uniform as $N\to0$ at the printed matrix. To verify this endpoint, keep its sure-failure bounds
$$ \mu=R_u/N=O_G(K),\qquad \lambda_K=L/K<N/m. $$
When $b_0=R_b/K$ stays bounded, all grand prices are still $O(K)$ and the dense theorem applies. Take $b_0\to\infty$ and set $\nu=\mu/b_0$, $x=(\mu/R_b)X$, $s=S/\mu$ as before. If $\nu$ has a positive or infinite limit, use the same two scaled $v,b$ comparisons parametrized by $T=\lambda_K t$ in (14). The $u$ equation divided by $Nyt$ has its singleton contribution $(c/V-m/T)\lambda_K/N$, whose ratio coefficient is bounded. Its term $e_us/(Nyt)=e_us(\lambda_K/N)\lambda_K/(VT)$ vanishes. The limiting $v,b$ rows give $V=T$, so the printed equality $c=m$ gives $S=1$ at $N\to0$, $q\to1$. The compact implicit continuation and the exact negative $a$ sign at $T=1$ work as before.

When $\nu\to0$, use inverse odds $p'=\nu\lambda_K P$, $q'=\nu\lambda_K Q$. The three regular equations $p'q'F_u/N=0$, $F_v/(dt)=0$, $p'q'F_a/(\nu\lambda_K)=0$ have simple triangular limits $S=1$, $X=l$, $jP=iQ+l$. Indeed $p'/N,q'/N=O(\nu)$, $Kx=\nu X$ and $Lx/(\nu\lambda_K)=X$. Write $M=\lim\mu\in[M_G,\infty]$ and $d_L=\lim\Delta/L\le g/j$ on subsequences. The exact divided $v,b$ difference, now multiplied by $b_0/\lambda_K$, has the same coefficients as (13) at finite $M$, with constant $d_L$ in place of $\delta/r$. This follows termwise: its grand price difference is $(\Delta/L)XS h_v/l$, the hazard difference contributes $[M^2/(1+M)](Q-P)$, the terms in $s$ give $-fQ/d-gP/l$, and $\mu x\to0$. For $M=\infty$ divide also by $\mu$ to obtain $Q-P$. Both affine comparisons have negative intercept and positive slope after inserting $P$. This proves the required small-$N$ continuation, without assuming any rate between $N$ and $1/K$.

On a remaining putative failing sequence take $K\to\infty$, $N\to N_0\in[0,N_{\max}]$, $R_u\le3N$, $R_u\to R$. If $N_0>3$ the preceding theorem applies. For $N_0\le3$ retain the previous notation $b_0\ge c_1\sqrt K$, bounded $r_K\to r$, and $\lambda_K\to\lambda\le N_0$ on a subsequence. The discarded small-$R_b$ case uses the same dense theorem even at $N_0=0$. Use the chronological dates

1. one full date with odds $(X/K,y,S/b_0,t)$,
2. solo $a$ with hazard $q$,
3. solo $b$ with hazard $p$,
4. the $uv$ pair,
5. the optional inserted full date (17) before the return to the first date.

The imposed native $u,v$ values on the $uv$ date are zero. Require $B_{\rm pair}=0$, so the solo $b$ is indifferent. Require $-2p+(1-p)A_{\rm pair}=0$, so the solo $a$ is indifferent and is obedient as a quiet rival of the solo $b$. On the solo $a$ date the four child values for the first full date are
$$ U_c=2q+p(1-q),\qquad V_c=-q+2p(1-q),\qquad A_c=0,\qquad B_c=q. $$
The quiet $a$ guard on the $uv$ date will again be strict.

Here are all limiting equations with the $u$ comparison of the first date temporarily left free. Put $w=t/(1+t)$. From (15), $B_{\rm pair}=0$ gives $B_0=2V_0$ at the first date, and hence $q_v=4w$, because its forced ratio is $B_0/V_0=q_v/(2w)$. Thus $0<w<1/4$, $t=w/(1-w)$ and $y=4w/(1-4w)$. The first-date $a$ equation gives
$$ A_0=2w+4w^2>0,\qquad
 X=\frac{A_0(1+y)(1+t)}{y(1-\lambda t)}>0. $$
Here $t<1/3$ and $\lambda\le3$. Its $v,b$ equations give $XS=1+V_c/(2t)=1+q/y$, equivalently $V_c=d_w q$, $d_w=2t/y$. Put $P_0=V_0=2w+(1-4w)q/2$. By (15) $A_{\rm pair}=(P_0+A_0)/(1+P_0)$, independently of how the $u$ hazard is split. The remaining proper solo comparisons become
$$
 p=(P_0+A_0)/(2+3P_0+A_0),\qquad q(1+d_w)=2p(1-q).
$$
For each fixed $w\in(0,1/4)$ there is a unique positive simple $q<1$. After substitution of the affine $P_0$, the polynomial
$$ q(1+d_w)(2+3P_0+A_0)-2(P_0+A_0)(1-q) $$
has positive quadratic coefficient, negative constant and positive value at one. Thus $q,p,X,S$ are positive analytic functions of $w$. The successive substitutions above are nonsingular: the pair $b$ comparison fixes the proper $v$ hazard at fixed $w$; the $a$ row fixes $X$; the two expensive rows fix the product $XS$ and the stated scalar relationship for $q$; and the two solo equalities fix $p$ and give the simple root just verified.

The free $u$ comparison is $y-t-N_0yt-U_c=0$. Since $U_c=q(5+d_w)/2$, its threshold in $N_0$ is
$$ N(w)=\frac{y-t-q(5+d_w)/2}{yt}.                           \tag{21} $$
At $w\downarrow0$, implicit differentiation of the preceding quadratic gives $q/w\to4$, so $N(w)\to-\infty$. At $w\uparrow1/4$, $d_w\to0$, $P_0\to1/2$, $A_0\to3/4$, $p\to5/17$ and $q\to10/27$. The exact identity $y-t-3yt=3t$ gives
$$ (N(w)-3)yt=3t-q(5+d_w)/2\ \longrightarrow\ 2/27>0. $$
Thus every $N_0\in[0,3]$ has a sign-changing interior root of (21). Its analyticity and nonconstant endpoint limits ensure there are arbitrarily close trial $w$ values with opposite strict signs at some such root.

At that root either $r>0$ and $u_0=R q_v w S<m r(h+A_0/P_0)$, or the inserted date (17) has a simple proper solution by (18). Each selection has strict margins persisting on an interval about the chosen root: in the second case use $m-c/\beta<m$ if $r>0$, and the strictly negative endpoint at sufficiently large $Z$ if $r=0$. The nonsingular controlled equations, including the optional inserted three auxiliary values, are precisely the successive solves just given followed by (17) and (18) when required. Their exact versions extend smoothly on a compact trial interval in $w$ just as in the one-main-date proof. Consequently for all sufficiently late original tables the true remaining $u$ comparison has opposite signs at the selected two trial endpoints and an interior zero. The $uv$ date's quiet $a$ guard has the same strict limit in either branch as before, while its $b$ guard is equality by construction. The solo-$a$ quiet offers are all zero and their prescribed values are positive, in particular $V_c=d_w q>0$. On the solo $b$ date its quiet mates receive $p,2p>0$; quiet $a$ has exactly zero value by its defining solo equation. The genuine paid profile and geometric rival absorption therefore give the original uniform-equilibrium payoff. This excludes the last possible bounded-$N$ failure sequence and proves the theorem.

## Simultaneously unbounded passive withdrawal and entrant reward

Keep the same printed singleton magnitude and six positions, including passive $N$ and participating $L$. Suppose $N,K\to\infty$ with $R_u=O(N^2)$. All sufficiently late games have an original uniform-equilibrium payoff in each of these two cases:

* $N^2/K\to0$, with $L,R_v,R_b$ arbitrary.
* $R_v/R_b$ is bounded away from zero, with $L$ arbitrary. In the part where $N^2/K$ is bounded away from zero one may more generally take $R_u=o(N^3)$.

In particular a failure sequence with $R_u=O(N^2)$ must, on a subsequence, have $N^2/K$, $R_b/(KN)$ and $L/(KN)$ bounded above and away from zero and $R_v/R_b\to0$. These are restrictions on a single six-position support. The remaining finite-price region and dense W21 remain open.

Suppose all original sure and stationary triple tests fail along a sequence. Put
$$
 \phi=N^2/K,\quad B=R_b/K,\quad \ell=L/(KN),\quad \rho=lR_v/(dR_b).
$$
Then $0<\ell<1/m$, $0<\rho<1$, and $(1-\rho)B<g\ell N/j$ by the sure tests. Also $\phi=O(1)$ by (1) and $\tau=(m-c/\beta)/N$. Take subsequences whenever necessary, using corresponding bars for limits. If $\phi\to0$ and $B/\sqrt K\to0$, the [dense large-triple theorem](ASTRA_ORDERED_DEBT__A_THREE_OR_FOUR_PLAYER_RETURN_AT_A_WITNESS_TWENTY_ONE_TRIPLE_PRICE.md) applies since $R_v,R_b,R_u,L=o(K^{3/2})$. Otherwise in this case take $B\ge c_1\sqrt K$, hence $B/N\to\infty$ and $\rho\to1$. When $\bar\phi>0$ and $B/N\to0$, (2) applies as $R_b,R_u=o(N^3)$. In its remaining cases take $B\ge c_1N$. In particular $B\to\infty$ in both constructions below.

Use one main full date, then solo $b$ with probability $p/N$, then one $uv$ pair. In the case $\bar\phi=0$ we may insert one more full date between the pair and the return. The main odds in role order are
$$
 (NX/K,\ Y/N,\ S/(NB),\ T/N).
$$
Write $U_0,V_0,A_0,B_0$ for its native forced values, $J=XS/l$, and let $\bar\rho>0$. Uniformly in bounded nearby controls with $X,Y,T>0$, the scaled forced values tend to
$$
 N V_0\to d\bar\rho JT,\qquad N B_0\to lJY,\qquad
 A_0\to A=XY(1-\bar\ell T).
$$
Also $U_0=O(R_u/(BN^3))$ with $NB U_0=(R_u/N^2)YST(1+o(1))$. The two pair odds are exactly the child values $V_c/n,U_c/m$. Write $P=d\bar\rho JT/n$ for the main scaled $u$ odds supplied by the pair and any inserted date together. Before the main equations are imposed, the pair's limiting scaled $b$ value is $lJY-kP$. Its $a$ value minus $A_0$, multiplied by $N$, tends to $(h-A)P$. These formulas for a direct pair follow from $NU_0\to0$; the inserted version is justified below.

The main indifferences have the following successive limiting solution, where $p\ge0$ is a bounded trial parameter:
$$
 \begin{split}
 mY&=c(T+p)+YT,\
 \bar\rho JT&=T+p-\bar\phi X/\alpha,\
 Y&=\beta(T+p),\
 A(\bar\phi X+Y+T+p+P)&=h(\bar\phi X+P)+iY-j(T+p).
 \end{split}                                                     \tag{22}
$$
For the third equation, the $b$ comparison equates $l(J-1)Y+k\bar\phi X$ to $lJY-kP$; substitute $P=\alpha(T+p)-\bar\phi X$. For the last equation use the main $a$ waiting comparison in the form
$$
 [(1+x)(1+y)(1+t)-1]A_0
   = hx+iy-jt+(1-p/N)(A_{\rm pair}-A_0)-(j+A_0)p/N
$$
with its actual unscaled main odds $x,y,t$. Multiply by $N$. The $u$ and $v$ children of the solo date are $cp/N,dp/N$, and both have zero value at the pair. All four equations follow by dividing out the rival blank products.

Set $T_0=m-c/\beta>0$. Equations (22) give the simple solution
$$
 T=T_0,\quad Y=\beta(T_0+p),\quad
 A=W/(1+\alpha+\beta),\quad X=A/[Y(1-\bar\ell T_0)],\quad
 J=(T_0+p-\bar\phi X/\alpha)/(\bar\rho T_0).
$$
Indeed $\bar\ell T_0\le T_0/m<1$. This solution is regular even at $J=0$ when $S=lJ/X$ is used as a signed variable for the implicit equations. The limiting scaled pair $b$ value is
$$ N B_{\rm pair}\to l\beta J[p+(1-\bar\rho)T_0].             \tag{23}$$

First let $\bar\phi>0$ and $\bar\rho>0$. Use the direct pair for every $p$, so the main and pair formulas above are ordinary rational functions. The potentially large coefficient in the main $a$ difference disappears on subtracting $A_0$ in the displayed exact waiting equation. All expanded fields extend smoothly in the convergent parameters $1/N,1/B,\phi,\rho,\ell,R_u/(BN^2)$; the last tends to zero since $B\ge c_1 N$ and $R_u=o(N^3)$. Also the pair's immediate $a$ numerator $K(V_0/n)(U_0/m)$ tends uniformly to zero on a bounded $p$ interval, by $K/N^2=1/\phi$. Its assigned value tends to $A>0$. The nonsingular solutions of (22) therefore continue on each fixed compact $p$ interval in the signed equations. Once $S$ is nonnegative all odds, including those of the pair, are nonnegative. Choose $p_1>0$ large enough to give $J(p_1)>0$, possible since $X$ decreases to zero. There the actual $S$ and pair $b$ value are positive by (23). Follow the exact solutions back towards zero. At a first $S=0$, the three forced native grands $U_0,V_0,B_0$ vanish exactly, the pair is blank, and its $b$ value is zero. This gives an obedient original profile, with $a$ indifferent on the main date and the pair's $a$ value positive. If $S$ stays positive throughout, use $p=0$ if the pair $b$ value is nonnegative there, and otherwise an intermediate $p$ where it vanishes. All active comparisons and the quiet tests hold. In particular the solo's quiet $u,v$ receive $cp/N,dp/N$ and quiet $a$ receives a quantity tending to $A>0$. At the possible endpoint $S=0$ the main $u,v,b$ odds remain proper and positive, which suffices for geometric absorption under every unilateral replacement.

It remains to justify the first case $\bar\phi=0$, $R_u=O(N^2)$, $\bar\rho=1$. At $p=0$ the limiting solution has $J=1$, $P=\alpha T_0>0$. Write $V=dT_0$, $D_b=kP$, and take $w=\lim NB U_0\ge0$ at those main controls. Put $\theta=\lim BN^2/K$, allowing infinity. If $\theta=\infty$, or $\theta>0$ and $wP/(m\theta)<A$, the direct pair is strictly safe for $a$ since $K(V_0/n)(U_0/m)\to wP/(m\theta)$. It stays safe for all $p$ in a sufficiently small interval around zero. Equations (22) then continue directly on that interval.

In the other cases $\theta<\infty$. Insert a full date at odds
$$
 ((BN/K) Z,\ Y_m/(NB),\ S_m/(NB),\ T_m/(NB)).
$$
First obtain its auxiliary $v,a,b$ values by waiting to the main date. Only its $u$ odds can contribute at order $1/N$, and $N$ times those odds tends to $\theta Z$. Consequently $NV_c\to dJT-n\theta Z$, $NB_c\to lJY-k\theta Z$, and $N(A_c-A_0)\to(h-A)\theta Z$. The pair's actual squared-order terms disappear and the total $u$ contribution to the main continuation equals $P$ as before, identically in nearby main and inserted controls. Its very small $v$ odds are the inserted forced $U_c/m=O(R_u/(N^3B^3))$. In particular $K (V_c/n)(U_c/m)=O(K/(N^2B^3))\to0$ by $B\ge c_1\sqrt K$.

With the main solution held fixed at $p=0$, divide the inserted four comparisons by their blank rival probabilities and multiply respectively by $NB,N,1,N$. Their limits are
$$
 mY_m=e_u S_m+cT_m+w,\qquad
 (d/l)ZS_mT_m=V-n\theta Z,\qquad
 ZY_m=A,\qquad ZY_m S_m=D_b-k\theta Z .
$$
For instance the $N$ withdrawal in the first row has coefficient $1/B$, and the $L$ withdrawal in the third has coefficient $\ell/B$. Since $D_b/V=k/n$, these give $T_m=Y_m/\beta$, $Y_m=A/Z$, $S_m=(D_b-k\theta Z)/A$. The remaining scalar is
$$ (m-c/\beta)A/Z=e_u(D_b-k\theta Z)/A+w. $$
For $\theta=0$ the right side is strictly positive, yielding one simple positive root. For $\theta>0$ the left side norm at $Z=P/\theta$ is strictly below $w$ by failure of the direct strict test; near zero the left side exceeds the right. The cleared quadratic has a simple root strictly between the endpoints. This gives positive inserted and pair controls. The rational expanded comparisons extend smoothly in $1/N,1/B,\phi,\ell,\rho,BN^2/K,R_u/N^2$ at this finite-$\theta$ limit. Subtracting $A_0$ in the auxiliary waiting formula before multiplying by $N$ gives the asserted first-order cancellation. The complete limiting derivative is block triangular by this cancellation, the successive main solve (22) and the simple scalar just obtained. Exact positive solutions exist also on a sufficiently small fixed interval $0\le p\le p_1$ by implicit continuation. In either branch (23) is strictly positive at its right endpoint. Choose the actual main and solo comparisons as in the direct-pair case. This proves the two assertions for the fixed signed target and unrestricted behavioral deviations.

Finally in the residual $\bar\phi>0$, $\rho\to0$ one has $B\ge c_1 N$ from (2), while $(1-\rho)B<g\ell N/j$ gives both $B=O(N)$ and a positive lower bound on $\ell$. Thus all three stated ratios really must be bounded on both sides. A remaining question is whether the small $R_v/R_b$ corner can be supplied by a stationary return when $R_u=O(N^2)$.

## The balanced corner with a smaller grand reward for the second mate

On this same printed support, **for every $C>0$ and all sufficiently large $K$, the four prices $N,L,R_v,R_b$ are unrestricted and $0<R_u\le C(1+N^2)$ suffices** for an original uniform-equilibrium payoff. On any sequence where $N\to\infty$ and $N^2/K$ stays bounded away from zero, $R_u=o(N^3)$ suffices, uniformly in the other three prices. This supplies the balanced missing corner of the previous result by a stationary equilibrium. A possible high-$K$ failure must have both $N\to\infty$ and $R_u/N^2\to\infty$ along a subsequence.

By the bounded-$N$ theorem and the preceding construction it remains to deal with
$$
 N\to\infty,\quad K/N^2\to k_0>0,\quad
 L/N^3\to\lambda>0,\quad R_b/N^3\to b>0,\quad
 R_v=o(N^3),\quad R_u=o(N^3).
$$
At any failure the sure tests give $\lambda\ge2b$; the participating-$L$ triple guard (1) gives $k_0\ge 8/63+3\lambda/4$. The latter follows by putting $\tau=3/(4N)$ in the exact failed inequality $K>L\tau+W/(\alpha\beta\tau H)$.

Use the rectangle (3)–(4) with $y$ between zero and $y_*=3/N$ and $0\le z\le2$. The derivative and endpoint arguments for the $u$ equation (3) remain valid since $R_u=o(N^3)$. The exact $v$ equation then supplies $x$. Its $b$ field remains strictly negative on $z=0$ for $y<y_*$ and strictly positive on $z=2$. At its low-$y$ zeros the scaled $a$ field is positive for sufficiently small $y$ for each actual table, as in (4). We prove that every zero on the top face $y=y_*$ has strictly negative $a$ field for all sufficiently late tables. This suffices by the same connected-zero-set argument, allowing multiple top zeros.

Put $s=4+2z$ and $T(z)=3/s$. On that face the actual functions $Nt,x/t$ converge with their first two derivatives uniformly on $[0,2]$ to $T(z),2-z$, respectively. Indeed (3) after multiplication by $N$ has limiting derivative $4+2z$ in $Nt$ and root $3/(4+2z)$, uniformly bounded and simple. Its grand correction has factor $R_u/N^3$. The $v$ equation divided by $t$ has limiting $x/t=2-z$ and derivative $n=1$; its grand correction has factor $R_v/N^3$. The rational normalized fields extend smoothly including the endpoint $x=0$. Substitution in (4) gives the limiting $b$ field
$$
 z\left[5-b(2-z)(s+2)27/s^2\right].
$$
At $z=0$ the exact $b$ field vanishes identically on this face. Thus its quotient by $z$ also converges uniformly to the bracket, by integration of its derivative. Any sequence of additional top zeros has a limit $z\in[0,2)$ satisfying
$$ b=b(z)=\frac{5s^2}{27(2-z)(s+2)}.                          \tag{24}$$
The exclusion of $z=2$ follows directly from the bracket.

For the same finite tables define on any closed subinterval of $[0,2)$
$$
 C_N(z)=\frac{h x+i y-jt}{N^2 h_a x y},\qquad
 C(z)=\frac{(4+z)s}{9(2-z)(7+z)}.
$$
The first function converges with its derivative to the second: $Ny=3$, $N h_a\to(7+z)T$ and $N(hx+iy-jt)\to(4+z)T$. The sign of the actual $a$ field there equals the sign of $C_N(z)+(L/N^3)(Nt)-K/N^2$. At zero this sign is strictly negative for every actual table by failure of the triple guard.

For every $0<z<2$, equation (24) gives the strict inequality
$$ C(z)-C(0)<2b(z)[3/4-T(z)].                                 \tag{25}$$
In fact the right side minus the left, multiplied first by $9(2-z)/s$ and then by $7s(s+2)(7+z)$, is $236z+250z^2+26z^3$. Since $C(0)=8/63$, $\lambda\ge2b$ and $k_0\ge C(0)+3\lambda/4$, the limiting $a$ sign is strictly negative at every positive limiting additional zero. If an additional root instead tends to zero, then (24) forces $b=20/81$. The limiting derivative of $C_N(z)+(L/N^3)Nt$ at zero is
$$
 C'(0)-3\lambda/8\le 62/441-5/27=-59/1323<0 .
$$
Uniform derivative convergence preserves strict decrease on a fixed small neighborhood. Its exact value at zero is strictly below $K/N^2$, even if its limiting value equals $k_0$. Thus these additional zeros also have strictly negative $a$ field. This proves the required top-face assertion by compactness, so the rectangle supplies a proper fully mixed stationary equilibrium of the original table. Geometric rival absorption applies to its target against all unilateral behavioral deviations.

The remaining high-$K$ question on this support permits $R_u/N^2$ diverging, with $N=O(\sqrt K)$ by the exact three-owner guard.

## Every grand price when the entrant reward dominates the square of the withdrawal

On the same printed support, let $K\to\infty$ and $N^2/K\to0$. Then **all sufficiently late games have an original uniform-equilibrium payoff for every $L,R_u,R_v,R_b>0$ independently**. Thus there exist positive constants $c_0,K_0$ such that $K\ge K_0$ and $0<N\le c_0\sqrt K$ suffice, with the four other prices unrestricted. The implication from the sequential statement follows by choosing a sequence with $K\ge j$ and $N/\sqrt K\le1/j$ if no such constants existed.

The bounded-$N$ theorem permits restriction to $N\to\infty$. Assume the sure tests fail, and keep $B=R_b/K,\phi=N^2/K,\ell=L/(KN)$. They give $R_u/N=O(K)$, $0<\ell<1/m$ and $0<\Delta<gL/j$. The dense large-triple theorem handles $B/\sqrt K\to0$ because $R_u,L=O(NK)=o(K^{3/2})$ and $R_v=O(R_b)$. Take $B\ge c_1\sqrt K$ on a remaining sequence. Thus $B/N\to\infty$ and $R_v/R_b\to d/l$.

### A rescaled last full date

First suppose $R_u=O(N^3)$. Put $v_2=R_u/N^2$, $\eta=\max(1,v_2)$ and $d_* =\lim1/\eta$. Then $\eta/B\to0$. In the main date of (22) one still has $NU_0\to0$ as $v_2/B\to0$, and therefore the same simple outer solution at $\bar\phi=0$ and $\bar\rho=1$. At $p=0$ now put
$$ w=\lim (NB/\eta)U_0,\qquad \theta=\lim BN^2/(K\eta). $$
Either $d_*>0$ or $w>0$, since $NB U_0=(1+o(1))v_2 YST$ with positive limiting controls. Use the same direct-pair test $wP/(m\theta)<A$ for positive $\theta$, including infinity. When the extra date is necessary its odds are now
$$
 ((BN/(K\eta))Z,\ \eta Y_m/(NB),\ S_m/(NB),\ \eta T_m/(NB)).
$$
The scaled $u,v,a,b$ comparisons with multipliers $NB/\eta,N,1,N$ have exactly the earlier limits except that the $u$ singleton $e_u S_m$ is replaced by $e_u d_* S_m$. Indeed the main $u$ child contributes $w$, the passive $N$ and participating $L$ corrections now have factors $\eta/B$ and $\ell\eta/B$, and the inserted $u$ grand in its own scaled comparison is $O(v_2\eta/B^2)=o(1)$. The three other product terms are unchanged. Its scaled $u$ odds are again $\theta Z/N$ to first order, so the pair and the inserted date give the same aggregate first-order $a,v,b$ continuations even before imposing the inserted indifferences. The remaining scalar is
$$ (m-c/\beta)A/Z=e_ud_*(D_b-k\theta Z)/A+w. $$
It has the same simple positive crossing since $d_*>0$ or $w>0$. This gives the previous triangular implicit continuation including small fixed $p$. The delicate quiet $a$ guard on the pair follows from
$$
 K(V_c/n)(U_c/m)=O\left(\frac{v_2\eta^2}{\phi B^3}\right)
                  =O(N/\sqrt K)=o(1).
$$
Here $V_c=O(1/N)$ and the inserted force $U_c=O(v_2\eta^2/(NB^3))$. All other comparisons, including the solo correction using (23), are exactly as before.

### A stationary return above the cubic grand scale

It remains to take $R_u/N^3\to\infty$. Set
$$
 \mu=R_u/N,\quad \nu=\mu/B,\quad \lambda=L/K\le N/m .
$$
Use $t$ for the $b$ odds, $h=t/(1+t)$, and choose $T=\lambda t$ between one and
$$ T_1=1+C(1+1/\nu+\sqrt{\lambda/\nu}), $$
for a fixed positive $C$ chosen below. Prescribe the other three odds
$$ x=(\nu/K)X,\qquad y=Yt,\qquad s=S/(\mu h). $$
Solve $E_v=F_v/(dt)=0$, $(1+t)(E_v-E_b)=0$ with $E_b=F_b/(ly)$, and $F_u/(Nyt)=0$, using the exact stationary fields (11). The following estimates are uniform over this entire interval, even when its endpoints tend to zero or infinity:
$$
 \frac{\nu}{Kh}\le O((1+\lambda)/B)=o(1),\qquad
 \frac1{\mu h^2}\le (1+\lambda)^2/\mu=o(1),\qquad
 (1+t)\Delta/R_b=O((\lambda+T_1)/B)=o(1).
$$
The first uses $\mu=O(K)$, the second uses $\mu/N^2\to\infty$, and the third uses $1/(\nu B)=1/\mu$, $\sqrt{\lambda/\nu}/B=\sqrt{\lambda/(B\mu)}$. Thus $x/h,s/h\to0$ on bounded control boxes. Also $1/(Nt)\le\lambda/N$ is bounded.

Here are the limiting equations, including their derivatives, in this varying chart. Since $R_bxs=XS/h$, the first has limit $1-XS/l$. The singleton corrections in the second have size $O((x+s)/h)$, and its grand mismatch is $O((1+t)\Delta/R_b)$. Its remaining term is $(XS/l)(1+t)(h_b-h_v)/h$, with the exact identity
$$ (1+t)(h_b-h_v)/h=(Y-1)/[(1+x)(1+s)(1+h(Y-1))]. $$
Consequently these two rows give $XS=l$, $Y=1$ simply, uniformly in $0\le h\le1$. The third comparison is exactly
$$ 1+(c/Y-m)/(Nt)+e_u s/(Nyt)-S h_u/h. $$
At $Y=1$ the singleton term vanishes by the printed equality $c=m$, and $h_u/h$ tends to $2-h$. The remaining singleton contribution vanishes by $s/t=o(1)$ and bounded $1/(Nt)$. Hence $S=1/(2-h)$ and $X=l(2-h)$ with nonsingular derivative. These limits are regular rational expressions on the compact $h$ interval: write $x=h(x/h),s=h(s/h)$ and $t/(1+Yt)=h/[1+h(Y-1)]$ to divide the hazard numerators by $h$. The other limiting coefficient $1/(Nt)$ ranges in a compact interval. Compact implicit charts with local uniqueness therefore glue to a continuous positive exact solution in $t$ on the full interval for every sufficiently late table.

Finally the original $a$ comparison divided by $t$ is
$$ h_a^{\rm sing}x/t+iY-j+\nu XY h_a(T-1), $$
where $h_a^{\rm sing}=G_{au}=1$ and $h_a$ is the rival exit probability. At $T=1$ it tends to $i-j<0$. At $T=T_1$ we have $h_a\ge h=T_1/(T_1+\lambda)$ and $XY\ge l/2$ for all sufficiently late tables. If $T_1\ge\lambda$ then $\nu h(T_1-1)\ge C/2$, while if $T_1<\lambda$ it is at least $C^2/2$. Choosing $C$ sufficiently large makes the true upper sign positive. An intermediate $t$ gives all four indifferences of a proper original stationary product. This finishes the unrestricted four-price theorem on $N^2/K\to0$.

In particular, by the balanced-corner result and the sure upper bound $R_u=O(NK)$, a high-$K$ counterexample sequence on this entire six-position support must have both $K/N^2$ and $R_u/N^3$ bounded above and away from zero on a subsequence. All singleton magnitudes in this last assertion are the fixed printed ones.

## The balanced two-date return and compact scaled prices

At the printed singleton magnitude, on the same passive-$N$, participating-$L$ support, any high-$K$ sequence without original uniform equilibria must have, after taking a subsequence,
$$
 K/N^2\to k_0>0,\qquad (L,R_u,R_v,R_b)/N^3\to(\lambda,u,v,b)\in(0,\infty)^4 .
$$
In particular none of the four grand magnitudes may be discarded in this residual limit. The result concerns possible escaping sequences; it does not establish existence throughout this compact scaled region or at bounded $K$.

The preceding theorem and the sure tests already force $N\to\infty$ with $K/N^2$ and $R_u/N^3$ bounded above and away from zero. When $R_b/N^3\to\infty$, the direct-pair part of (22) for $\bar\phi>0$ still works: $B/N\to\infty$, $R_u/(BN^2)\to0$, and $\rho\to1$ by $0<\Delta<gL/j$ and $L=O(KN)$. These are precisely the grand estimates in that proof. Thus $R_b=O(N^3)$ on a failure subsequence and $R_v=O(N^3)$. The failed sole-$b$ inequalities give $R_u\le C_G(L+N\sqrt{R_v})$, since the candidate satisfies $R_u=c x_b^2/(C'E')+Nx_b/E'$, $kx_b^2<gE'$, $C'=j/L$, $E'=d/R_v$. The non-$L$ term is $O(N^{5/2})$, so $L/N^3$ is bounded away from zero. The failed sole-$v$ equations give
$$ R_u<N/s_s=N R_b x_s/l,qquad x_s<d z_s/n\le dK/(nL), $$
using $\Delta<R_b$. Hence $R_b/N^3$ is bounded away from zero as well. Take limits $k_0,\lambda,u,b>0$, $v\ge0$. We give a two-date return that always works at $v=0$ and also covers a region of strictly positive $v$.

Use a main full date of odds $(X/N,Y/N,S/N^2,T/N)$ followed by a $uv$ date, then repeat. Write $P/N=V_0/n$, $Q/N=U_0/m$ for the two exact pair odds using the main native forced values. In the limit
$$ P=vXST/n,\qquad Q=uYST/m,\qquad A=XY(k_0-\lambda T),\qquad NB_0\to bXYS. $$
Use $T$ as a parameter. The limiting main $u,v,b$ waiting comparisons, after multiplication by $N$ and elimination of the child pair values, are
$$
 m(Y+Q)=cT+YT,\qquad n(X+P)=dT,\qquad k(X+P)=l(Y+Q).
$$
For the third identity the pair's scaled native $b$ value tends to $bXYS-kP+lQ$, which cancels the main force $bXYS$. Set $T_*=m-c/\beta=3/4$, $w=v m/(n uT_*)$. These three equations give the simple solution
$$ Y=\beta T_*,\quad S=\frac{m(T-T_*)}{uTT_*},\quad X=\frac{\alpha T}{1+w(T-T_*)},\quad
 Q=\beta(T-T_*),\quad P=\frac{\alpha T w(T-T_*)}{1+w(T-T_*)}.               \tag{26}
$$
In detail the last two comparisons first give $X+P=\alpha T$, $Y+Q=\beta T$. The first then fixes $Y=\beta T_*$, the second aggregate fixes $S$ through $Q$, and the first aggregate fixes $X$. These solves are nonsingular even at $T=T_*$. In nearby signed variables the exact rational comparisons therefore continue with their first derivatives on any fixed compact $T$ interval from $T_*$ to a positive right endpoint. At $T=T_*$ their exact solution has $S=0$, $X=\alpha T_*$, $Y=\beta T_*$, since it is the original stationary triple and a blank pair. By the strictly positive limiting derivative $S'=m/(uT^2)$, the true $S$ is positive at all greater trial values on the chosen interval. The variables $P,Q$ are then physically positive at the actual finite positive prices.

The remaining main $a$ field is its normalized wait-minus-force comparison multiplied by $N$. The pair's $a$ continuation minus the main $A_0$, multiplied by $N$, has limit $(h-A)P+(i-A)Q$. Hence the field tends to $T[W-(1+\alpha+\beta)A]$. At $T=T_*$ its actual sign is negative by failure of the exact quiet-$a$ stationary triple guard. At $T_1=k_0/\lambda>T_*$ the limiting $A$ vanishes, so its limiting sign is positive. Indeed $k_0/\lambda\ge m$ by the sure-mate test. Continuity on $[T_*,T_1]$ gives a genuine positive root with $A\to A_*=W/(1+\alpha+\beta)$ along every convergent subsequence of such roots.

The pair's quiet $b$ guard holds strictly at all interior trials for sufficiently late games. Its exact waiting numerator divided by $S/N$ has positive limiting value. To see this, the undivided scaled limit is
$$ bXYS-kP+lQ=\frac{\beta(T-T_*)}{1+w(T-T_*)}
       [l+(b\alpha m/u)(1-lv/(db))] . $$
The bracket is at least $l$ by the failed sure-$v$ bound $lv\le db$. Division by $S$ is regular even at $T=T_*$: each of the three exact numerators $NB_0,P,Q$ contains the actual factor $S$, and $S/(T-T_*)$ has strictly positive finite limit throughout the interval by (26). For quiet $a$ its assigned value tends to $A_*>0$ at any root, while its force tends to $k_0PQ$. When $v=0$, $P\to0$ throughout this interval, so this guard is strictly positive. The original proper dates, with geometric rival absorption, give a uniform equilibrium and exclude the last zero scaled-price limit.

More explicitly for $v>0$, it suffices that every nonnegative root $D=T-T_*$ on this interval of
$$
 (T_*+D)(k_0-\lambda T_*-\lambda D)=\frac{A_*}{\alpha\beta T_*}(1+wD)
$$
satisfy $T_*(k_0-\lambda T_*-\lambda D)>k_0 w D^2$. This is precisely the strict quiet-$a$ test $A_*>k_0PQ$ after substituting (26). It holds for all sufficiently small or sufficiently large fixed $v/u$ at each fixed $k_0,\lambda>0$ under the preceding limiting guard. For small ratios $P$ vanishes uniformly; for large ratios the root equation on the bounded interval gives $wD=O(1)$ and $Q=O(1/w)$, while $P$ stays bounded. This gives additional strictly positive scaled regions without resolving every balanced quadruple.

## Singleton magnitudes on the joint unbounded-withdrawal face

Now allow any hard W21 singleton magnitude in role order $(u,v,a,b)=(1,0,2,3)$, still with passive $N$ and participating $L$. Suppose $N\to\infty$ and $N^2/K\to0$. With **every one of $L,R_u,R_v,R_b>0$ independently arbitrary**, the original equilibrium exists on all sufficiently late tables under either strict singleton condition
$$ i<j,\qquad\text{or}\qquad m>c\ \text{ and }\ i>j . $$
These include the printed singleton matrix and the [benchmark singleton matrix](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md). Without either extra condition the same conclusion holds for $R_u=O(N^3)$, with $L,R_v,R_b$ still unrestricted. All these sequential assertions hold with the singleton magnitude fixed. The balanced two-date scalar test (26), including the $v=0$ conclusion when $k_0,\lambda,u,b>0$, also holds at **every** hard magnitude on this support.

For the moderate-$R_u$ statement the proofs of (22) and its $\eta$-rescaled insertion use only $T_*=m-c/\beta>0$, $W>0$ and the displayed strict singleton signs. These hold for every hard W21 magnitude here by the three-owner calculation at the beginning. The dense small-$B$ reduction and all sure bounds used there already allow those magnitudes. Likewise (26) and its pair guards use only these positive constants, including the exact $T=T_*$ starting triple and the singleton test $lv\le db$ from the failed sure comparison. The bound ensuring $T_1=k_0/\lambda>T_*$ is again $k_0/\lambda\ge m$. This proves the two assertions with no extra singleton comparison.

For $R_u/N^3\to\infty$ and $i<j$, use the same compact stationary $h=t/(1+t)$ chart as above. After solving $Y=1,XS=l$, the $u$ equation now gives
$$ S=[1+(c-m)/(Nt)]/(2-h) $$
at limiting values of the bounded coefficient $1/(Nt)$. This is uniformly positive since $1/(Nt)\le1/m$ and the numerator is at least $\min(1,c/m)>0$. All preceding error estimates, simple implicit solves, the strictly negative $a$ sign at $\lambda t=1$ and the strictly positive upper test persist, with the numerical lower bound on $X$ allowed to depend on $G$.

Consider instead $m>c$ and $i>j$, and put $D=m-c>0$, $a_g=R_u/(BN^2)=\nu/N$. If $a_g\to0$, take stationary odds $x=NX/K$, $s=S/B$, $t=T/N$, $y=Yt$. On positive compact boxes the $v,b$ fields divided by $dt,ly$ respectively have simple limiting equations $XST=l$, $Y=1$. Here $Nh_v\to T$, $Nh_b\to YT$, $Nx\to0$, $Ns\to0$. In $F_u/(Nyt)$ the grand term vanishes by $a_g\to0$ and the entrant singleton correction by $N/B\to0$. This field fixes $T=D$ simply after the first two solves. The last field $F_a/t$ has limit
$$ i-j+2TX(\bar\ell T-1),\qquad \bar\ell=\lim L/(KN)\le1/m . $$
Since $\bar\ell D<1$, it determines $X>0$ simply and gives an exact positive original stationary product by implicit continuation.

If $a_g$ tends to a positive or infinite limit, return to the $h$ chart, now for $t\in[T_-/N,2/\lambda]$ where $T_->D$ is fixed and sufficiently close to $D$. The three small coefficients there are uniformly controlled by $O(N/B)$, $O(N^2/\mu)$ and $O((\lambda+2)/B)$ respectively. The first and third vanish by $B\ge c_1\sqrt K\gg N$, the second by $R_u/N^3\to\infty$. Now $Nt\ge T_-$, so the limiting $S=[1-D/(Nt)]/(2-h)$ is bounded away from zero on that entire interval for each fixed $T_->D$. At the lower endpoint $h\to0$, $\nu h/a_g\to T_-$, $h_a/h\to2$, and the bracket $\bar\ell T_--1$ is strictly negative. When $a_g$ has a finite positive limit, taking $T_-$ sufficiently near $D$ makes $S$ arbitrarily small and $X=l/S$ arbitrarily large, so $iY-j+\nu XYh_a(\lambda t-1)+G_{au}x/t$ is strictly negative. For $a_g\to\infty$ its negative term already dominates. At $2/\lambda$ both $iY-j$ and the grand term are positive. The compact continuation and intermediate value argument give the claimed original four-player stationary row. These new magnitude regions leave the general W21 sign class open.

## A full date and a three-owner date at a balanced withdrawal

Keep the printed singleton magnitude and the five positive balanced limits $k_0,\lambda,u,v,b$ of the last section. Set $T=k_0/\lambda$. On a possible failure sequence one necessarily has
$$ T>1,\qquad (2b-v)(T-1)\ge u,\qquad 2b+4u\le\lambda+v.       \tag{27}$$
Put $q_*=[v+u/(T-1)]/(2b)\le1$. If
$$                            v<\lambda q_* ,                  \tag{28}$$
then the original uniform-equilibrium payoff exists for all sufficiently late tables. This includes every case $2b\le\lambda$ satisfying (27), even if $q_*=1$. Thus a high-$K$ residual here must in particular have $2b>\lambda$, $v\ge\lambda q_*$, and by (27) $v>4u$.

For (27), at the failed sole-$v$ candidate $x_s s_s=1/R_b$, $z_s=O(1/N)$, $x_s<2 z_s$ and $R_us_s<N$. So $Nx_s$ stays bounded on both sides, $Nz_s\to T$ by $K=1/x_s+L z_s$, and $1/(Nz_s)=1-(R_u/N)s_s$ forces $T>1$. Consequently $Nx_s\to u/[b(1-1/T)]$. Its failed own guard gives $Nx_s\le(2-v/b)T$, proving the middle bound. For the failed sole-$b$ candidate, put $C'=2/L$, $E'=2/R_v$. Its equation $x_b^2+NC'x_b=R_u C'E'$ gives $N^3 x_b^2\to4u/(\lambda v)$, while $2x_b^2-C'-E'+R_bC'E'<0$. Multiplication by $N^3$ gives the last bound. These computations also explain why both inequalities in (27) may be equalities in the limit.

Use a main full date followed by a $uva$ date and repeat. In the formulas below keep the printed singleton values $m=n=c=f=g=h=i=l=1$, $d=e_u=k=j=2$. Write $T_N=KN/L$. Main odds for $u,a,b$ are $X/N,S/N^2,T_N/N-Z/N^2$, respectively. On this date take the $v$ hazard itself as parameter $q\in(0,1]$. On the second date the $u,v,a$ odds are $X_1/N^2,y_1,S_1/N$ and $b$ is quiet. All main native values except $V_0$ are order one; $NV_0\to vXST$. On the second date $u,v$ have zero native forced offers.

First solve the active comparisons except for the main $v$ row, uniformly for $q$ in a compact positive interval ending at one if needed. The limiting main $u$ comparison gives $uST=T-1$, using its zero child and dividing by $q$. Its own prescribed value tends to $(T-1)q$. The second-date $u,v$ comparisons determine $y_1=(T-1)q$, $S_1=vXST$ successively, since in the $v$ equation the term $NX_1/N^2$ vanishes. The main $b$ value is $B_0=bXSq$. Its quiet continuation on the next date is $B_1=(y_1+B_0)/(1+y_1)$. Main $b$ indifference gives $B_0=q+(1-q)B_1$, hence $B_0=B_1=1$ and $X=1/(bSq)$. The $a$ limiting forced values are $A_0=\lambda XZ q$, $A_1=k_0X_1 y_1/(1+y_1)$. Since both waiting comparisons receive only the $v$ singleton at leading order, these two values must be $1$, uniquely and simply. In particular this determines positive $Z,X_1$. Every step has nonzero derivative in its solved variables, also at $q=1$.

These limits follow from the actual rational native fields with multipliers $N$ only on the $v$ comparisons. The participating $a$ offer on the main date uses the exact cancellation $K-L(T_N/N-Z/N^2)=(L/N^2)Z$. All expressions and control derivatives extend smoothly to $1/N=0$ using the hazard $q$ on the main date. The successive solves therefore continue on the chosen compact $q$ interval. For the remaining main $v$ wait-minus-force comparison, after division by its rival blank product and multiplication by $N$, the limit is
$$                  2T-X(1+vST). $$
It increases strictly with $q$ and vanishes at $q_*$. If $q_*<1$ choose two nearby proper endpoints of opposite sign. If $q_*=1$ the left endpoint below one has negative sign. At the right endpoint $q=1$ on the exact branch the other three main owners are indifferent, and the main $v$ continuation on a rival blank is zero since its child is the $uva$ date. If this sure opening fails, the exact remaining field is strictly positive, precisely the original failed sole-$v$ comparison at its own-level punishment. Otherwise the game already has an original equilibrium. In both situations requiring a crossing we obtain a physical proper exact root, with $q\to q_*$, and all active comparisons hold.

On the three-owner date the quiet $b$ value tends to one. Its forcing numerator divided by its rival odds denominator tends to $b X_1 S_1 y_1/(1+y_1)=bS_1/k_0$. At the root $bS_1=b vXST=vT/q_*$. Condition (28) gives the required strict margin. Repetition supplies geometric rival absorption and the original target for every unilateral behavioral deviation. The new calendar can supply a region outside the two-date test (26): for $k_0=10,\lambda=1,u=b=1/10,v=3/40$, one has $q_*=31/72<1$, $v<q_*$, while (26) has $w=1$ and its positive $D>1$ violates the earlier quiet-$a$ comparison.

For an arbitrary hard W21 singleton magnitude in the same role order, the same full/$uva$ word works at positive finite scaled limits whenever
$$
 q_* =\frac{l}{db}\left(v+\frac{nu}{T-m}\right),\qquad
                       i v<f\lambda q_* .
$$
On a failed sure-opening sequence $T>m$ and $q_*\le1$ are automatic. Indeed the sole-$v$ limits are now $Nz_s\to T$, $Nx_s\to lu/[b(1-m/T)]$ and its failed guard gives $n l u\le(db-lv)(T-m)$. In the main and tail indifferences allow the original singleton magnitudes: $uST=T-m$, the tail sets $y_1=(T-m)q/m$, $S_1=vXST/f$, and the two common $b$ values are $l$, hence $X=l/(bSq)$. The common $a$ values are $i$, which fixes $X_1 y_1/(1+y_1)=i/k_0$; the remaining main $v$ field is $dT-X(n+vST)$. Thus its root is the displayed $q_*$ with the same exact sure-endpoint argument at one. The quiet $b$ offer tends to $biS_1/k_0$ against its assigned $l$, giving exactly the strict comparison above. In particular $dbi\le f\lambda l$ suffices independently of $u,v$ at positive balanced limits. These region assertions do not require $m=c$ or either ordering of $i,j$.

### Consequence for the 44-entry table

At the printed singleton magnitude let a full W21 table, with arbitrary signed higher entries, restrict to the specified passive-$N$, participating-$L$ template on its six marked positions, with the indicated positive price magnitudes. Put $d$ equal to the largest absolute native entry among the other 38. For the constants $c_0,K_0>0$ of the quadratic-withdrawal theorem, every $K\ge K_0$ satisfies
$$
 \inf_\sigma\max_i\sup_{\tau_i}
       [U_i(\tau_i,\sigma_{-i})-U_i(\sigma)]
   \le 2\max\{d,(N-c_0\sqrt K)_+\}.
$$
Here $U$ is the original terminal expected payoff with its prescribed perpetual outcome. Indeed replace the 38 unmarked entries by zero and replace $N$ by $\min(N,c_0\sqrt K)$. The two modifications have disjoint supports and preserve all singleton and perpetual values. The resulting game has an original uniform-equilibrium payoff by the cited theorem, and its terminal regret infimum is zero. Every original behavior profile and every unilateral replacement change expected payoffs by at most the displayed maximum, proving the bound by the [truncation argument](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md). Thus a positive gap $\gamma$ at $d<\gamma/2$ would require $N\ge c_0\sqrt K+\gamma/2$ at large $K$, even with all 44 entries present. This last conclusion is quantitative; a nonzero numerical upper bound on regret does not give existence.
