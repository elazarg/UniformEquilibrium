# Scalar collapse of a W19 pair alternating with solitary player 1

Fix a positive price-line boundary $b=Z_0(02)$ in the [renewing W19 setting](ASTRA_PAIR_ENDPOINT__RENEWAL_AND_OPTIMAL_NEVER_ON_THE_FINITE_PRICE_BOUNDARY.md), with $j=Z_2(02)>0$ and $D=G_{20}-j>0$. Consider an endpoint equilibrium on an alternating calendar: on date A of cycle $n$, only 0 and 2 act, both properly; on its next date B only 1 acts, properly; then the next cycle begins. Assume positive reach to each finite cycle and optimal Never for all owners at the reached cuts, as on the [persistent endpoint branch](ASTRA_PAIR_ENDPOINT__FOUR_PASSIVE_CAPS_OR_A_FINITE_CRITICAL_PRICE.md). The statement uses an actual infinite sequence of conditional rows and their payoff recursions, or simultaneous finite-depth limits providing that same sequence. A calendar allowing extra active dates or simultaneous observer participation is outside this conclusion.

If $d=Z_1(02)\le0$, the three active hazards converge to constants for their respective phases. These two limiting rows repeated forever give a genuine terminal equilibrium at $b$, including the full tests of the quiet player 3. In particular, such a boundary belongs to a finite set computable by semialgebraic price conditions. No small-perturbation or nonsingularity hypothesis on the other higher rewards is required.

**The scalar recurrence.** Write $X_n,Y_n$ for the odds of 0 and 2 on A, $x_n=X_n/(1+X_n)$, $y_n=Y_n/(1+Y_n)$, and $s_n$ for the hazard of 1 on B. Put $B=b-G_{02}>0$, $p=G_{01}>0$, $L=-G_{21}>0$, $a=-G_{10}>0$, and $c=G_{12}>0$. Solitary proper 1 has immediate offer zero and an indifferent Wait, hence its value is zero on B and at the start of the next A. Discard the first cycle if needed. The passive value of 1 through A must also be zero; clearing denominators gives
$$
             -aX_n+cY_n+dX_nY_n=0,\qquad X_n=X(Y_n)=cY_n/(a-dY_n).
$$
The two core Quit offers at A give their values $b y_n,j x_n$. Equality to Wait there gives their B values $B Y_n,-D X_n$. These B values come from the next core offers via the solitary 1, so
$$
 BY_n=s_np+(1-s_n)b y_{n+1},\qquad
 -D X_n=-s_n L+(1-s_n)j x_{n+1}.
$$
The 0-END payoff on A and B is strictly below $p$: in the rival-only calendar an exit by 1 pays $p$, one by 2 pays $G_{02}<0$, and joint exit is impossible. A future 2 singleton has positive probability on both phases, including from its next proper hazard. Perpetual play, if present, pays zero. The second B equality also gives $L-DX_n>0$. Dividing the complementary forms of the two B equations yields
$$
 R_-(Y_n)=R_+(Y_{n+1}),\quad
 R_-(Y)=\frac{p-BY}{L-DX(Y)},\quad
 R_+(Y)=\frac{p-bY/(1+Y)}{L+jX(Y)/(1+X(Y))}.
$$

On the interval between any two attained odds the numerators and denominators stay positive; $X$ is strictly increasing there. Thus $R_+$ is strictly decreasing and $R_+(Y)<p/L$. At every attained $Y$, $R_-(Y)<p/L$ gives $BL>pD X(Y)/Y$. For $d\le0$, $X(Y)/Y=c/(a-dY)$ is nonincreasing and $0<X'(Y)\le X(Y)/Y$. Consequently the strict inequality holds also between any two attained values. It implies
$$
 D[BX(Y)+X'(Y)(p-BY)]\le DpX(Y)/Y<BL,
$$
which is precisely the strict sign $R_-'(Y)<0$. Hence ordering any two elements of the sequence orders their successors in the same direction. The odds sequence is monotone (including the constant case).

**The limiting actual equilibrium.** The odds $Y_n$ are bounded above by $p/B$ and $X_n$ by $L/D$. If $Y_n\to0$, the conditional probability of any subsequent exact-$02$ exit is at most $\sup_{r\ge n} y_r\to0$, by conditioning on 0's private stopping date and independence. This contradicts the uniform positive floor at every reached cut. Thus the two core hazards converge to positive proper values. The identity
$$
 s_n=\frac{DX_n+jx_{n+1}}{L+jx_{n+1}}
$$
gives convergence to $s_*>0$. The limit cannot be one: the B cut has the same pair floor and an immediate solitary exit by 1 with probability $s_n$ would leave probability at most $1-s_n$ for a later $02$. Thus all three limiting movers remain proper.

Restart at A of cycle $n$ and send $n$ to infinity. On each finite prefix the hazards converge to the repeated pair of limiting rows. All pure-deadline tests and assigned payoffs converge uniformly after truncation to many cycles: each owner faces a rival core with hazard bounded below on every sufficiently late A, hence the chance of reaching the cutoff under any own deviation decays geometrically. The original suffixes obey, including every quiet test at B and every test of 3. Therefore the periodic limit obeys in full and supplies an original uniform equilibrium by geometric rival absorption and row translation.

Finally the set of prices admitting a period-two equilibrium with this proper support and geometric rival absorption is semialgebraic over the fixed reward entries. Introduce the three hazards and two-phase continuation caps and assigned values, enforce the two Bellman recursions and action guards with the two phases cyclically identified. Uniform geometric absorption makes these the true infinite-horizon tests. Such prices have zero gap; hence their intersection with a right boundary having an open positive interval immediately to its left consists only of finite left endpoints of components, including isolated points. Outside this finite exceptional set, this entire all-END alternating architecture is excluded for $d\le0$. Higher passive rewards with $d>0$, or more general observer calendars, may not obey the monotonicity argument.

## No scalar tangency and an exact lower-price test

For $d\le0$ the limiting two-period solution above always has a simple scalar root. Thus loss of this solution on lowering $b$ must be witnessed by one of five genuinely failing quiet guards, not by a fold of the core indifference system.

Write $g=G_{02}$ and use an arbitrary positive nearby price $J$ in place of $b$. At a positive proper fixed point write $X=X(Y)$, $x=X/(1+X)$ and $y=Y/(1+Y)$. Solving the two equations for $s$, then dividing by $Y$, gives
$$
 \frac{-g+(J-g)Y}{p+(p-J)Y}
  =\frac{c}{a-dY}\,\frac{G_{20}+DX}{L+(L+j)X}.                 \tag{1}
$$
The first denominator is $(1+Y)(p-Jy)>0$ at the source by passive END. The $Y$ derivative of the left has numerator $J(p-g)>0$. Its $J$ derivative has numerator $Y(p-g)(1+Y)>0$. The first factor on the right is nonincreasing for $d\le0$, while the second strictly decreases with $X$ because its derivative has numerator $-j(L+G_{20})<0$. Thus the root is simple and continues uniquely nearby. The hazards $Y$, $X$ and
$$
             s=\frac{DX+jx}{L+jx}
$$
all strictly **increase** when $J$ decreases (differentiate this last formula on $DX<L$). In particular the original scalar recurrence cannot have derivative one at its fixed point: its fixed-point residual $R_--R_+$ differs from the difference of the two sides of (1) by a smooth nonzero factor there, obtained by the preceding eliminations with positive $Y,s,p-Jy,L-DX$.

One can test the lower continuation directly by using $Y$ just **above** its old value as the parameter. The price on it is
$$
               J(Y)=\frac{s p+gY}{y(Y+s)} .
$$
This is the unique value from $(J-g)Y=sp+(1-s)Jy$. The three movers satisfy their exact END/indifference equations. For player 1 at A the remaining guard is
$$
        cZ_1(01)+aZ_1(12)+Y[cZ_1(012)-d Z_1(12)]\le0.
$$
At B the guards for 0 and 2 respectively are
$$
 sZ_0(01)\le (J(Y)-g)Y,\qquad sZ_2(12)\le-DX.
$$
For player 3 let $P_A,H_A$ and $P_B,H_B$ be its passive one-date receipt and rival survival at the two rows. Set $w_A=(P_A+H_A P_B)/(1-H_A H_B)$ and $w_B=P_B+H_Bw_A$. Its two immediate Quit offers must be at most $w_A,w_B$, respectively. These are the five guards for this period-two prescription. All are rational in $Y$ with denominators nonzero and of known sign locally; they include every deadline by geometric rival absorption. For example, if $Z_0(01)\le p$ its B guard has strict slack, and if the B guard of 2 binds, it fails for every sufficiently small increase in $Y$: $Z_2(12)<0$ and $s/X=(G_{20}+DX)/(L+(L+j)X)$ strictly decreases.

Thus if $b$ borders the stipulated open gap below, at least one of the five guards is an equality at the old phase point and fails for all sufficiently small positive changes in $Y$. A guard polynomial identically zero in a neighborhood cannot witness this. Conversely the two-phase solution continues to all nearby lower prices if the five right-hand germ tests pass, even if one or several original guards are tied. The tests can be evaluated by the first nonzero coefficient of each cleared polynomial. This continuation conclusion concerns the given support, while another equilibrium support might still solve a price at which one of these guards fails.

## A single possible turning point when the passive pair reward is positive

For $d>0$ the same recurrence restricts nonperiodic behavior. On the physical interval $a-dY>0$ and $La-(Ld+Dc)Y>0$. The sign of $R_-'$ is the opposite of the sign of
$$
 N(Y)=BL a^2-pDca-2BLa dY+B d(Ld+Dc)Y^2.
$$
Indeed differentiate $(p-BY)(a-dY)/(La-(Ld+Dc)Y)$. The derivative of $N$ equals $-2Bd[La-(Ld+Dc)Y]<0$. Thus there is at most one turning point. The successor ordering given by $R_+(Y_{n+1})=R_-(Y_n)$ is increasing on the part with $N\ge0$ and decreasing on the part with $N\le0$. Here $R_+$ remains strictly decreasing on the hull of the attained odds by positivity and strict increase of $X$.

If the orbit eventually stays on the increasing part, it converges as above. If it eventually stays on the decreasing part, applying the order reversal twice makes both parity subsequences monotone and each has a limit. The limits furnish a four-date repeating calendar, possibly of smaller period. The denominators stay separated from zero: $1-s_n\ge\delta$ by the B-cut floor and $L-DX_n=(1-s_n)(L+jx_{n+1})\ge\delta L$. The bounds on $X_n$ also keep $a-dY_n$ away from zero. If one parity of $Y_n$ tends to zero, the relation $R_-(0)=p/L$ forces the other parity to zero since $R_+(Y)<p/L$ for all positive limiting $Y$; the earlier floor then gives a contradiction. All limiting core hazards are therefore positive, and both limiting solo-1 hazards are positive and below one. Geometric convergence of full stopping tests under restarts holds exactly as for two dates. Outside the finite left-component endpoints of the semialgebraic sets admitting these two- or four-date proper supports, a boundary represented by the alternating architecture must therefore visit both strict sides of the unique turning point infinitely often. This does not exclude such crossings.

## Two changes of support at a binding guard

Consider the proper two-phase equilibrium above, at price $b$. Write $R=Z_0(12)$ and $T=Z_0(012)$. Neither reward enters any original prescribed payoff or player 0 deadline. They do enter the following exact changes of support. Each formula constructs the whole repeated calendar.

Suppose first the B guard of 2 binds. Keep $X,s$ fixed and admit 2 with small probability $z>0$ at B. Owner 2 still has the same two Quit and Wait values at both dates because only its own hazards change when the other core and observer hazards stay fixed. In particular its continuation values are $jx$ at A and $-DX=sZ_2(12)$ at B. Write $e=Z_1(12)-c$. The B indifference of 1 requires its B and A values to be respectively $zZ_1(12)$ and $ez/(1-z)$. The A passive recursion of 1 therefore requires
$$
 Y(z)=\frac{-XG_{10}-zZ_1(12)+(1+X)e z/(1-z)}
 {c+Xd-(1+X)e z/(1-z)} .
$$
The initial denominator equals $-XG_{10}/Y>0$. Put $y=Y(z)/(1+Y(z))$. At A owner 0 mixes, with value $Jy$ and B continuation $(J-g)Y(z)$. The B passive recursion of 0 now fixes the price
$$
 J(z)=\frac{gY(z)+s(1-z)p+(1-s)zg+szR}{Y(z)-(1-s)(1-z)y}.
$$
Thus $J(0)=b$ and the derivative at zero is affine in $R$ with strictly positive coefficient $s/[Y(0)-(1-s)y(0)]$. With the other four quiet guards strict initially, all persist. A sufficiently negative $R$ therefore continues the equilibrium to every price in some interval immediately below $b$, holding that $R$ fixed during continuation.

Suppose instead the A guard of 1 binds. Keep $x,y$ fixed and admit 1 with small probability $t>0$ at A. Owner 1 still obtains zero at both dates, since both A actions give zero against the fixed core and 1 moves alone at B. Let $Q_i,A_i,H_i$ denote the A immediate Quit offer, the passive receipt from rivals' absorption and the probability of no rival exit. These use the new A hazards. Owner 2's A indifference with a passive B sets
$$
 s(t)=\frac{A_2-(1-H_2)Q_2}{H_2(Q_2-G_{21})}.
$$
Its denominator starts positive since $Q_2=jx>0$. For 0 set $A_0=(1-t)yg+t(1-y)p+tyR$ and $H_0=(1-t)(1-y)$. Its A indifference with passive B fixes
$$
 J(t)=\frac{(A_0+H_0s(t)p)/[1-H_0(1-s(t))]
               -t[(1-y)Z_0(01)+yT]}{y(1-t)} .
$$
Again $J(0)=b$. Its derivative has coefficients $1/[1-H_0(0)(1-s(0))]$ on $R$ and $-1$ on $T$. With the other four guards strict, either sufficiently negative $R$ or sufficiently positive $T$ (with the other held fixed) yields the lower-price continuation.

In both constructions proper rival hazards at A persist and bound all deviation tails geometrically. The quiet guards are precisely the remaining four inequalities comparing immediate Quit to the passive continuation at the relevant phase. Quiet 3's continuation is the two-phase passive Bellman solution. By continuity these inequalities persist when originally strict. With additional ties the same rational formulas permit a direct right-germ test of all four inequalities and of $J-b$. A negative price derivative suffices by continuity and the intermediate value theorem. The formulas are conditional on the source support and its ties; they impose no sign on the arbitrary hidden entries of W19.
