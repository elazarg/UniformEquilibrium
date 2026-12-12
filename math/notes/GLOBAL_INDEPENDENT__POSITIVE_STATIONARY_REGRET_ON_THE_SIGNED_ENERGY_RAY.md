# Positive stationary regret on the signed energy ray

Take the one-parameter $L=3$ family of the [signed quadratic theorem](FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md). For every fixed finite $\lambda\ge0$ and all signed own levels with $\max_i s_i>0$, the infimum of the maximum original terminal deviation gain over **all stationary profiles** is strictly positive. Thus stationary profiles cannot approximate a uniform equilibrium at arbitrarily small accuracy, even if the profile and its proposed target both vary with accuracy. The signed quadratic theorem nevertheless gives an original uniform payoff. The floor may depend on the completed table. This claim concerns the one-parameter ray, not the full independent four-price construction.

Write $q_i$ for the constant independent quit hazards, $S=1-\prod(1-q_i)$ for the one-stage exit probability, and $W=GX/S$ for the centered honest value when $S>0$. The positive-hazard limit comparisons when at least two players act are $W_i=Q_i$ for proper active owners and the usual weak inequalities on the cube faces. Here $Q_i$ is the immediate centered forced offer. Indeed the static profile's absorption and each unilateral deletion have geometric tails bounded uniformly on a neighborhood of any such product, so the honest value, immediate Quit, and literal Never are continuous. Immediate Quit and Never give the endpoint best replies against iid rival stages. These tests imply actual one-stage optimality at the limiting honest continuation. The source theorem excludes all sure products at any continuation. Below assume all active hazards are proper.

* With only one active owner $j$, some quiet crossed rival $i$ has singleton joining increment $d_{ji}=+h$ and passive singleton $-1$. Its immediate gain against the sole donor with hazard $q_j>0$ is $1-q_j+q_j h>0$, including $q_j=1$. Its payoff and immediate offer pass continuously to this limit even if rare rival clocks vanish. No continuity for the sole owner's deletion is required.
* With two active owners $i,j$, each faces only one rival. Its proper indifference requires $G_{ij}=d_{ji}q_j/(1-q_j)$ with $d_{ji}$ denoting the actual join here. If mates, positive passive and negative join contradict this; if crossed, one direction has negative passive and positive join.
* With four active owners, $Q_i\le0$ for every row. The baseline forced offers are the negatives of nonnegative crossed virtual weights; only row 1's forced offer is changed, downwards. Since $G^{-1}$ is entrywise positive, $X=SG^{-1}W\le0$. But $X_2=x_2>0$.
* On support 023 or 123, no active equation is changed by the price. Let $k$ be the owner without its mate, $p$ its cycle successor and $d$ its predecessor. Put $q_p=a,q_d=b,q_k=r$. Then $x_p=a(1-b)(1-hr)$ and $x_d=b(1-a)(1+hr)$. The active comparison for $k$ is
  $$
   -(1-S)(x_p+x_d)/S=(1-r)h(a-b),
  $$
  forcing $a<b$, hence $x_p<x_d$. But $Q_p=-r[1+h(1-b)]$ and $Q_d=-r[1-h(1-a)]$. The active $p,d$ equations give $3(x_d-x_p)/S=-rh(2-a-b)<0$, a contradiction.

It remains to exclude supports 012 and 013. Use $a=q_0,b=q_1,r=q_k$ with $k$ the unpaired outsider and write $\delta=d_{0k}\in\{-h,h\}$. Then
$$
 x_0=a(1-b)(1-\delta r),\quad x_1=b(1-a)(1+\delta r),
 \quad x_k=r(1+\delta a-\delta b),\qquad p=ab(1-r).
$$
The three forced offers are
$$
 Q_0=-r[1+\delta(1-b)],\quad Q_1=-r[1-\delta(1-a)]-3\lambda a(1-r),
 \quad Q_k=-(x_0+x_1)+(1-r)\delta(a-b).
$$
Substitute these in $SW_0=3x_1-x_k$, $SW_1=3(x_0-\lambda p)-x_k$ and $SW_k=-(x_0+x_1)+\lambda p$. Using $W=Q$ and dividing the three equations respectively by the positive $1-a,1-b,1-r$ gives
$$
\begin{aligned}
3b(1+\delta r)&=r[(1-b)(1-r)(1+\delta(1-b))-\delta],\\
3a(1-\delta r)&=r[(1-a)(1-r)(1-\delta(1-a))+\delta]
 -3\lambda a(1-r)[a+(1-a)r],\\
\lambda ab&=(1-a)(1-b)(x_0+x_1)+S\delta(a-b).
\end{aligned}
$$
The first two equations and $r(1-r)\le1/4$ imply
$\max(a,b)\le[(1+h)/4+h]/[3(1-h)]<.09$.
Thus the last equation gives
$\lambda ab\ge[(.91)^3(1-h)-h](a+b)>.75(a+b)$,
so $\lambda a>.75$. The second equation now forces
$\delta>(1-a)(1-r)(2.25-1.001)>1.13(1-r)$.
The first instead gives $\delta<1.001(1-r)$. This excludes the two remaining supports.

For clarity on quantifiers, if stationary maximal terminal regrets tended to zero, compactness of the original four probability coordinates would give a limiting product. A nonblank limit has been excluded above, including sure or sole limits; when at least two players remain active, testing the continuous values of immediate Quit and Never suffices even at a sure face. At the exact blank one owner can gain $\max s_i>0$ by quitting. Along nonblank products shrinking to blank the normalized hazard simplex directions would yield a nonzero homogeneous complementary vector of $G$ by the [full terminal regret bound](FIN4_ORIGINAL_SOURCE__FULL_TERMINAL_REGRET_SEPARATES_STATIONARY_HAZARDS_FROM_BLANK.md). Here $G$ is $R_0$: singleton supports have a negative crossed entry, each pair and triple principal block is invertible, and the full eigenvalues are $1,5,-3,-3$. Thus the infimum of stationary maximum terminal regret is positive. At each fixed stationary product and unilateral alternative, bounded convergence sends the long finite-horizon average payoff to the original terminal payoff with zero perpetual default. Hence uniform finite-horizon comparisons with errors tending to zero would contradict this stationary regret floor. Ordinary mathematics; no Lean check.

At all $s_i\le0$ the stationary all-Continue profile itself gives uniform payoff zero. A lower bound uniform over $\lambda$ is open and is not necessary for separation of strategies on each individual game.

## Stationary exclusion on the sixteen-mate ray and a relative neighborhood

In the four-price family's $L=16$ table first vary only $\lambda_{01}$, setting the other three coordinates to zero. In fact the stationary proof just given works for any mate singleton $L\ge3$ with this one perturbation. The full-support inverse remains strictly positive, as follows from eigenvalues $L-2,L+2,-L,-L$ and the inverse entry formulas in the signed quadratic theorem. On a triple excluding one volunteer the factor 3 in the active mate comparison becomes $L$ without changing its strict sign. On a triple containing both volunteers, both first left sides acquire factor $L$ and the last term on the second right side becomes $-L\lambda a(1-r)[a+(1-a)r]$. The last equation stays unchanged. Thus $a,b<.09$ and $\lambda a>.75$ exactly as above; $L\lambda a>2.25$ still gives the incompatible bounds. Singleton, proper-pair and sure exclusions are unchanged (the mate loss only grows at a sure rival). The matrix is $R_0$ because all principal blocks of orders two through four remain nonsingular (each triple determinant is $2L$) and every column has a negative entry.

For every fixed $\lambda_{01}\ge0$ and fixed own-level vector with positive maximum, let $g>0$ be the stationary terminal regret floor at this $L=16$ ray point. Changing any raw reward table by sup norm $d$ changes each terminal regret by at most $2d$, uniformly over both stationary profiles and complete replacements. Therefore choosing the other three nonnegative orthant prices independently below $g/(4L)$ still leaves regret at least $g/2$, since their raw sup-norm effect is at most $L$ times their maximum (they affect distinct coalitions). The signed-energy theorem proves a uniform payoff throughout that set. This gives a relatively open neighborhood within the orthant along the whole unbounded axis, using continuity also in $\lambda_{01}$; the radius may vary with the fixed axis point. No separation assertion for the entire four-price orthant is made.

The same reasoning applies at $L=32$ on the eight-price family's $\lambda_{0,01}$ axis. The other seven prices on the four marked coalitions perturb any raw receipt by at most $(L+1)$ times their maximum: each affected coalition has at most two directions, with absolute row coefficients at most $L$ and 1 in aggregate (for outsiders the aggregate is two). Thus independently prescribing all seven smaller than $g/[4(L+1)]$ at a fixed axis point retains positive stationary regret. The stationary-regret lower bound is stable for all nearby raw tables; the uniform-payoff existence statement on this relative eight-dimensional neighborhood specifically uses the signed-energy orthant theorem.
