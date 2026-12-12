# Recruiting an invader between two sure faces in W7

Use the printed W7 singleton matrix and player bits $(X,Y,Z,H)=(1,2,4,8)$. The joining increments are $K>0$ times the small strict direction in word 37002425 whose rows, in increasing nonempty rival-mask order, are
$$
 (1,-1,-1,-1,10,-1,-1),\quad(1,-3,1,-1,-1,1,-2),\quad
 (-1,1,-1,1,5,-4,-1),\quad(-1,1,1,1,1,-3,1).
$$
Write $P_i(T)$ for the centered passive receipt at each higher rival coalition, independently of the joining increment there. The centered singleton matrix in these roles is
$$
 G=\begin{pmatrix}0&-2&-1&3\\-1&0&-2&3\\1&1&0&-1\\-2&3&-1&0\end{pmatrix}.
$$
Own singleton levels are arbitrary signed numbers in every positive construction. The separate [obstruction to every sure owner](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#a-crossed-threshold-example-requiring-three-or-more-stationary-owners-at-large-scale) applies to each fixed passive table and sufficiently large $K$ on this direction. The arguments below supply a physical response on the same direction using at least one nonsure strategy whenever that obstruction applies.

## A grand-price tail from the failed sure comparison

Fix any $K>0$ and all fifteen higher passive prices other than $P_H(XYZ)$. All sufficiently large *positive* $P_H(XYZ)$ give an original uniform-equilibrium payoff. The threshold can depend on all data fixed before it. The other tail also gives an original uniform payoff at this printed matrix, since $G^{-1}e_H=(1,4,7,5)/3$ is strictly positive. The [negative grand-price construction](FIN4_POSITIVE_SWITCH__A_FOLDED_CHILD_CURVE_WITH_ONE_REMAINING_PASSIVE_PRICE.md#a-physical-four-proper-equilibrium-on-the-same-games) takes just the corresponding rank-one move for $H$ and permits arbitrary fixed transverse receipts. The two conclusions leave a bounded interval of the one price for each fixed $K$ and each fixed transverse table.

On the sure-$Z$ face $X$ strictly waits, and $Y,H$ mix at respective odds $R_2=1/3$, $w_Y=3$. The action gains of both mixers vanish. The divided sure-$Z$ gain, meaning the expected joining gain divided by the rival-blank probability, is $L_Z=-2K/3$. After a refusal, a hostile sure $H$ on the following date offers the refusing owner at most $-1+K$, so the sure opening suffices whenever $K\le3/5$. Also on the sure-$Y$ face $X,Z$ can mix at odds $1,1$ and $H$ may wait. Its wait comparison holds with equality. Here $L_Y=-K$. After a refused blank, forcing $Z,H$ sure gives $Y$ at most $P_Y(ZH)+K$. Thus $P_Y(ZH)\le-2K$ already gives the signed uniform payoff. In either strategy every unilateral replacement absorbs within two dates.

Consider $K>3/5$, $P_Y(ZH)>-2K$ and dispense with any game already admitting a sure opening. Hold $X$ quiet and vary $H$'s physical odds $w>3$. Denote $Y,Z$'s odds by $y,z$. For actual odds $q_j$ use the wait residual
$$
 F_i=\sum_{T\ne\varnothing}q_T Z_i(T)-
        \left(\sum_{T\ne\varnothing}q_T\right)
        \left(\sum_{T\ne\varnothing}q_T d_i(T)\right),
 \qquad q_T=\prod_{j\in T}q_j .
$$
The sums are over rival coalitions, $Z_i(T)$ denotes the centered native passive receipt including singleton entries, and $d_i$ here includes the factor $K$. The equation $F_Y=0$ is quadratic in $z$ alone, with positive constant $w(3+Kw)$ and negative leading coefficient $-K(1+w)(w-3)$. The equation $F_Z=0$ is quadratic in $y$ alone, with negative constant $w(-1-Kw)$ and positive leading coefficient $K(1+w)(4w-1)$. Their unique positive roots $z(w),y(w)$ are simple and continuous. The linear coefficient of the first quadratic at $w=3$ is $-2+3P_Y(ZH)+12K>0$. Its positive root therefore tends to infinity as $w\downarrow3$. The second root tends to a finite strictly positive $y(3)$.

Against the fixed sure-$Z$ opening's $Y,H$ odds $(1/3,3)$, if $F_Z(1/3,3)\le0$ the same product repeated after every blank already makes $Z$ willing to quit. Indeed two proper rival clocks supply the stationary continuation after $Z$'s refusal, and all other players face a sure rival. In the remaining case $F_Z(1/3,3)>0$, so the unique positive root is below $1/3$. At the $Z$-sure limit of the response curve the sign of the $H$ wait residual is strictly negative, since $d_H(Z)+y(3)d_H(YZ)=K(1-3y(3))>0$. Player $X$ instead strictly waits there, since it loses from joining every coalition containing $Z$. Strict signs at a sure limit are understood after division by the square of the product of the rival odds denominators. As $w\to\infty$ one gets the conditional sure-$H$ odds $(y,z)=(1/4,1)$ by dividing the simple quadratic equations by $w^2$; their two limiting polynomials have unique strictly positive roots. There $X$ strictly prefers joining, since its divided gain is $K[-1+10/4-1-1/4]=K/4$. Thus the two physical endpoints require opposite responses from the invading player on the very same native response curve.

If some material point on this curve has $F_H=0$ and $F_X\ge0$, a proper $YZH$ equilibrium already works for every grand price. Otherwise start at a finite $w>3$ with $F_X>0,F_H<0$ and move to the first boundary of the set where $F_X<0$. Up through that boundary $F_H$ stays strictly negative, since a zero would supply the preceding child. Continuity yields a compact interval with strictly negative $F_H$ throughout and opposite strict $F_X$ signs at its ends.

Set $P_H(XYZ)=1/t$ and the actual $X$ odds to $tu$. Write $F_H^0$ for the same row with the volunteer grand price temporarily zero. Its true field is $F_H^0+u yz$, including when the grand participation receipt moves to keep the joining increment fixed. At $t=0$ on the selected interval solve the three equations by the two existing response roots and $u=-F_H^0/(yz)>0$. The derivative in $(z,y,u)$ is triangular with nonzero diagonal: the two simple quadratic derivatives and $yz$. The implicit function theorem on the compact graph gives nearby continuously varying positive solutions at every sufficiently small $t>0$. One may use a common inverse-derivative contraction radius on the compact interval to patch local charts by uniqueness. The two endpoint $X$ signs remain opposite. An ordinary intermediate value gives $F_X=0$, so all four actual odds are strictly positive and finite. At least three proper rivals survive every deletion, making the genuine stationary terminal equilibrium a uniform payoff in original signed units. This construction retunes all four clocks; entry with just the outsider's clock changed is subject to the [fixed-child limitation](ASTRA_KERNEL_CLASS__WHEN_AN_INVADING_CLOCK_CAN_REPAIR_A_THREE_PLAYER_CHILD.md).

## An entire positive scale axis and thirteen independent price lines

Fix just the three child passive prices
$$
             (P_X(YH),P_Y(XH),P_H(XY))=(6,0,0).
$$
At **every** $K>0$ the original game has a uniform-equilibrium payoff for **every simultaneous assignment of the other thirteen passive receipts**, with no bounds and arbitrary signed own levels. Four of these are the observer $Z$'s full higher passive row. The other nine do not enter either source. This one-axis statement fixes a direction for the 28 native joining increments and uses the specified printed singleton matrix. It does not establish an entire joining word.

As above the strictly proper $Y,H$ responses on the sure-$Z$ face give divided gain $L_Z=-2K/3$. For every fixed higher rival coalition $T$ of $Z$, forcing exactly $T$ on the date after a refused blank caps the owner at $P_Z(T)+\max(0,d_Z(T))$. If any such cap is at most $L_Z$, the sure opening gives the signed uniform payoff. Consequently it suffices to check the *simultaneous* lower corner of the four prices on one obedient physical child. In the order $XY,XH,YH,XYH$ those four bounds divided by $K$ are $(-2/3,-17/3,-2/3,-2/3)$. All four coefficients in $F_Z$ are positive when the other three are proper.

Put $t=1/K$ and $(x,y,w)=t(a,b,c)$ for the actual odds of $X,Y,H$. Keep $Z$ quiet. Divide the three actual odds residuals by $t$ to obtain
$$
\begin{aligned}
R_X&=-2b+3c+6tbc-(b+c+tbc)(b-c+10tbc),\\
R_Y&=-a+3c-(a+c+tac)(a-c-tac),\\
R_H&=-2a+3b-(a+b+tab)(-a+b+tab).
\end{aligned}
$$
At the lower corner set $U=ab+ac+bc+tabc$. The observer's divided wait comparison is
$$
 B=a+b-c-\tfrac23 U-5ac-
         (a+b+c+tU)(-a+b+c+t[-ab+5ac-4bc]-t^2abc).
$$
These are actual polynomial extensions to $t=0$. A zero at that endpoint supplies limiting data for the interval certificate; only $t>0$ is used for physical play. The [exact checker](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) proves for every $0\le t\le2$ there is a strictly positive $(a,b,c)$ with $R=0$ and $B>1/20$. Run `python3 math/experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py`. When $K\ge1/2$ the promised child or the sure lower-bound alternative applies. For $0<K\le3/5$ the separate sure-$Z$ singleton punishment already works. These intervals overlap.

The checker starts at the closed interval $[0,2]$, and at each bisection retains both closed offspring. To accept an interval $[m-h,m+h]$, a floating-point Newton iteration only proposes a rational center $v$ and a rational matrix $M$. Let $U_v$ be the box of radius $r=2h$ around $v$. For each row $i$ it bounds the displacement of $u\mapsto u-MR(t,u)$ at $v$ by
$$
  |(MR(m,v))_i|+h\sup_{|s-m|\le h}|(M\partial_tR(s,v))_i|.
$$
It adds $r$ times the interval upper bound on row $i$ of $I-M\partial_u R$ in the absolute row-sum norm over the whole parameter-cell times $U_v$. Every resulting sum is strictly below $r$, and every Jacobian row norm is below $1/2$. Thus for each fixed real parameter on that closed cell the same box admits a contraction fixed point. The product derivative estimate makes $M$ invertible, so this is a true zero. The entire box is strictly positive and the observer comparison stays strictly positive throughout it. Only directed dyadic interval arithmetic and rational comparisons certify cells, with a subdivision failure causing the checker to stop. Edges of adjacent cells need no compatible root selection. The equilibrium is selected after the individual actual table is fixed.

Compactness of this finite cover with strict margins also gives **an open neighborhood in the twelve singleton entries, all 28 joining directions and three specified child prices**, taken before the choice of the entire positive $K$ axis and the thirteen free prices. The sure-$Z$ matching odds, its divided gain and its pure-coalition caps vary continuously at the given strict signs. The overlap at the small-$K$ end persists by applying the singleton-punishment bound at $K=1/2$ with strict slack. The printed region therefore includes independent perturbations of the four row ratios. It still allows no uniform payoff target shared by different games.

There is also a genuinely independent observer row scale. Keep the other three row scales $K$ as above and multiply the seven increments of $Z$ by any additional $0<\lambda\le6/5$. The rival products on the sure-$Z$ face and all three child equations stay fixed. Both $L_Z$ and all four observer lower bounds are multiplied by $\lambda$. Thus the normalized lower-corner comparison is exactly
$$
 (1-\lambda)(a+b-c)+\lambda B .
$$
The strengthened certificate checks $a+b-c>1/20$, $B>1/20$ and $(6B-(a+b-c))/5>1/100$ on a cover of **1,070 closed cells**. Linearity gives strict positivity throughout $0\le\lambda\le6/5$. The original hostile-singleton punishment now covers $K\le3/(5\lambda)$, which reaches at least $1/2$ on the indicated interval. In particular the observer's relative scale may approach zero with no positive lower bound, or depend arbitrarily on $K$ within that range. For a joint open-data version use $0<\lambda\le7/6$, for which the small-scale overlap is strict uniformly. The four $X$-row directions at coalitions containing $Z$ can in fact have any negative magnitudes. The two $Y$ directions at $XZ,XZH$ and the two $H$ directions at $XZ,XYZ$ are unused and may have arbitrary signs and magnitudes. These eight freedoms do not affect the interval or punishment proof. In row $Z$ the four directions against $X,XY,XH,XYH$ may individually be decreased, because they enter neither the sure-face gain nor the child equations; decreasing one only raises the observer gain at its corresponding lower corner. The negative directions can therefore be arbitrarily negative, while $d_Z(XH)$ can also be taken below its indicated positive value.

## All-zero higher passive prices at a finite middle scale

At $K=8$ fix all sixteen centered higher passive prices at zero. Here the three child prices in the preceding all-scale theorem are $(0,0,0)$ instead of $(6,0,0)$. At signed own levels all one the table excludes every sure opener even with arbitrary refusal continuations. It also excludes every single or pair stationary owner support. The [same checker](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) uses each owner's literal Never/passive floor as the empty increment in its separate sure-face comparison, then checks pure responses, all two-mixer squares and the full three-rival equations. Every solo has a hostile rival with positive joining increment; the only sign-compatible pair $Y,Z$ has odds $(1/8,1/12)$, where $X$ wants to quit. On the $w>3$ response curve above, $F_Z(1/3,w)>0$ and $F_Y(1,w)>0$ for every $w>3$ at these data. Hence $y<1/3$ and $z>1$. It follows that
$$
 F_H=3y-z-8(y+z+yz)(y+z-3yz)<0
$$
throughout that curve. Retaining all three of those incumbents with $X$ quiet consequently cannot give a child equilibrium *on that response curve*.

There are nevertheless two different native stationary equilibria. A rational contraction box of radius $10^{-6}$ around odds $(1.11359079,0.21631883,0.32694880,0.22026979)$ gives a fully proper one. A second box of radius $10^{-7}$ around $X,Y,H$ odds $(0.045167136,0.026756716,0.019399607)$ gives an equilibrium with $Z$ quiet and exactly these three owners proper. Both row-norm bounds are below $1/10$ and both center corrections are below one fiftieth of the radius. For the second box the $Z$ wait margin remains above $0.0019$ even at the simultaneous four-price lower corner $(-16/3,-136/3,-16/3,-16/3)$. Thus the proper triple and the sure-$Z$ alternatives together solve the entire thirteen-passive-price family at $K=8$ with these three original zero child prices, including every finite $P_H(XYZ)$. This conclusion and the two positive solutions at the printed table allow arbitrary signed own levels. The sure exclusions above were checked at own levels one.

## Fourteen free prices and two unbounded independent scales

For this section change only the direction $d_Z(X)$ from $-1$ to $-23/8$, keeping its sign. Here and below write the directional $d$ before multiplying by $K$. Use scales $K$ in rows $X,Y,H$ and any $\lambda K$ in row $Z$, where $K,\lambda>0$ are independent and unbounded. Fix $P_X(YH)=6$ and $P_Y(XH)=0$. All fourteen remaining passive prices are free, including the newly released $P_H(XY)$. The [checker](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) also verifies that the changed direction still has a simultaneous all-sure obstruction for large common scales and fixed passive prices. With the larger magnitude $|d_Z(X)|=3$ a different sure-$X$ square already works, so the strict choice $23/8$ matters to this comparison.

The sure-$Z$ product and four lower-corner arguments persist. On the sure-$H$ face let $u$ be $X$'s odds. Rows $Y,Z$ select respective outsider odds $z=(1+u)/(1-2u)$ and $v=(1+5u)/(4+u)$ for $Z,Y$. The $X$ equation gives $1+26u-104u^2=0$, so take $u=(26+\sqrt{1092})/208$. All three odds are strictly positive and finite. Its divided $H$ gain before the factor $K$ is
$$
 L=-u+v+uv+z+uz-3vz+uvz>-151/500.
$$
A punitive sole $X$ after a refused blank gives $H$ at most $G_{HX}=-2$ because $d_H(X)<0$. This covers $K\le1/2$ with strict slack. A second punishment forces $X$ at date two and lets $Y$ quit independently with probability one half on that date. The two rival outcomes $X,XY$ give $H$ opposite equal increments $-K,+K$, so both its actions have expected centered payoff $(-2+P_H(XY))/2$. This covers $p=tP_H(XY)\le2L+2t$, with $t=1/K$. These responses and punishments are independent of $\lambda$.

For $0<t\le2$ put the proper $X,Y,H$ odds at $t(cA,cB,c)$. Use $0<c\le1/4$, $s=tc$ and solve the $Y,X$ equations for $A,B$ respectively:
$$
 c(1-s^2)A^2+(1-2sc)A-(3+c)=0,\qquad
 c(1+s)(1+10s)B^2+(2-6s+9sc)B-(3+c)=0 .
$$
The rationalized positive roots extend at $c=0$ to $A=3,B=3/2$. The required $H$-price function is
$$
 p(c)=\frac{2A-3B+c(A+B+sAB)(-A+B+sAB)}{cAB}.
$$
It tends to $+\infty$ as $c\downarrow0$. At $c=1/4$ it is strictly less than $2t-151/250<2t+2L$. Every price missing the mixed-punishment cutoff is consequently attained.

At the four $Z$-price floors the normalized observer comparison divided by $c$ equals
$$
 A+B-1+\lambda c\left[-\tfrac23 V-5A-
      (A+B+1+sV)(-\tfrac{23}{8}A+B+1+s[-AB+5A-4B]-s^2AB)\right],\qquad
 V=AB+A+B+sAB.
$$
Both the constant and the square bracket exceed one on the full closed rectangle $(t,c)\in[0,2]\times[0,1/4]$. The checker evaluates the stable quadratic roots $2(3+c)/(l+\sqrt{l^2+4k(3+c)})$ given positive linear coefficient $l$ and nonnegative quadratic coefficient $k$. It certifies both inequalities on 248 closed rectangles, and the displayed strict endpoint price inequality on the boundary meeting $c=1/4$. Thus every value of $\lambda$ works. It is unnecessary to select a bounding observer scale before choosing the $K$ interval. All quiet comparisons arise on the actual game with its real passive prices, by using the lower-corner guard or a sure-$Z$ fallback.

## Fifteen free prices and independently unbounded observer scale

At the printed W7 matrix change three joining directions from the first section:
$$
                 d_Z(X)=-5,\quad d_Y(XH)=-1/4,\quad d_H(XZ)=11/8 .
$$
All other directions retain their original values. Scale the three rows $X,Y,H$ by any $K>0$, and scale $Z$ by any $\lambda K>0$ independently. Fix **only $P_X(YH)=0$**. Then every simultaneous assignment of the other **fifteen** higher passive prices gives an original uniform-equilibrium payoff. All signed own levels are arbitrary. The [checker](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) verifies the arithmetic below and verifies that even at this very direction all sure openings fail along sufficiently large common scales for each fixed passive table. In particular, the proof needs a nonsure producer on some of its games.

**Three sure-opening comparisons.** Sure $Z$ has the same two proper rival responses and the same four normalized lower bounds, now multiplied by $\lambda K$. Sure $Y$ still permits $X,Z$ at odds $1,1$ and $H$ quiet. Its divided gain is $-K$. Forcing $XH$ after a refused blank caps its centered payoff by $P_Y(XH)$ since $d_Y(XH)<0$. We may therefore suppose $q=tP_Y(XH)>-1$.

On sure $H$ let $u$ be $X$'s odds. The $Z,Y$ indifferences give $v=(1+5u)/(4+u)$ for $Y$ and $z=(1+u/4)/(1-2u)$ for $Z$. The $X$ equality $-1+10v-z-vz=0$ gives $4+119u-398u^2=0$. Its positive root $(119+\sqrt{20529})/796$ lies in $(0,1/2)$. Thus a three-proper Nash response on that face gives divided owner gain $KL$ with
$$
       L=-u+v+uv+z+\tfrac{11}{8}uz-3vz+uvz\in(-9/100,0).
$$
If $K\le21$, forcing the hostile $X$ after a blank caps $H$ at $-2<KL$. For any $K$, forcing $X$ with independent $Y$ hazard one half on the following date again caps $H$ at $(-2+P_H(XY))/2$. It remains to cover $t=1/K<1/21$, $q>-1$ and $p=tP_H(XY)>2L+2t$. Neither $p$ nor $q$ is bounded above.

**A price curve uniform in $q$.** Keep $Z$ quiet and use odds $t(a,b,c)$ for $X,Y,H$. For each fixed $0<c\le1$ solve $F_Y=F_X=0$, respectively, by
$$
\begin{aligned}
 0&=-a+3c+qac-(a+c+tac)(a-c-\tfrac14 tac),\\
 0&=-2b+3c-(b+c+tbc)(b-c+10tbc).
\end{aligned}
$$
Each polynomial has positive constant $3c+c^2$ and strictly negative quadratic coefficient in its response variable. Hence each positive root is unique, simple and continuous. As $c\downarrow0$ at any fixed finite $q$, the root ratios $A=a/c$ and $B=b/c$ approach $3$ and $3/2$, respectively. The first polynomial evaluated at $a=c$ gives $2c+qc^2+(2c+tc^2)tc^2/4>0$, so $A>1$. The second at $b=3c/2$ is strictly negative, so $0<B<3/2$. At $c=1,b=1$ the second polynomial has value $1-20t-10t^2>0$. Thus there is a first $c_*>0$ with $b(c_*)=1$, and $c_*<1$ for all the required $t$.

The value of $p$ enforcing the native $H$ indifference along this segment is
$$
 p(c)=\frac{2a-3b+(a+b+tab)(-a+b+tab)}{ab}
     =\frac2b+2tb+\frac{b-3}{a}
                      -\frac{1-t^2b^2}{b}a .
$$
It tends to $+\infty$ as $c\downarrow0$. At $c_*$, where $b=1$, the arithmetic-geometric-mean inequality gives
$$
       p(c_*)\le2+2t-2\sqrt{2(1-t^2)}<2t-4/5< 2t+2L .
$$
This endpoint bound holds for every $a>0$ and hence for every prior choice of $q$. An intermediate value supplies all prices that escaped the sure-$H$ punishment.

**The observer can wait independently of its row scale.** Put $s=tc$, $V=AB+A+B+sAB$. At the four simultaneous sure-$Z$ price floors the observer comparison divided by $tc$ in native odds units is
$$
 A+B-1+\lambda c\left[-\tfrac23 V-5A-
       (A+B+1+sV)(-5A+B+1+s[-AB+5A-4B]-s^2AB)\right].
$$
The constant is positive. Let $T=1/21$ and $k=5-5T$. Since $0\le s\le T$, the square bracket is bounded below by
$$
 (A+B+1)(kA-B-1)-5A-\tfrac23[(1+T)AB+A+B].
$$
Here $kA-B-1>0$ follows from $A\ge1$, $B\le3/2$. The last expression is increasing in $A$ on this entire range: its derivative is $2kA+(k-1)(B+1)-5-\tfrac23[(1+T)B+1]>0$. At $A=1$ the expression is concave in $B$ and exceeds $1/5$ at both endpoints $0,3/2$. Thus the physical observer comparison is positive for every $\lambda>0$, regardless of the fifteen chosen prices above their four individual lower bounds. A price at or below one of those four bounds was covered by sure $Z$. The true proper three-owner profile on the final branch supplies a fixed original uniform payoff against all behavioral replacements.

The sure-$Y$ square at the displayed center has an indifferent quiet $H$. If an open-data family is desired, decrease $d_H(XYZ)$ from $1$ to $199/200$. This makes that wait strict, and replaces the above $L$ by $L-uvz/200>-2/21$, preserving the small-scale overlap and the price-endpoint bound. All other sure-$H$ rival and child equations are unchanged. The strict inequalities giving the root ratios, endpoint bound and observer comparison persist for small perturbations: the $a,b$ bounds follow from the signs of the same test polynomials at fixed multiples of $c$, with a little slack by continuity (the first can use $a=(1+\eta)c$ and the second $b=(3/2+\eta)c$ for sufficiently small $\eta>0$). The bound in $A$ is uniform all the way to infinity through its strictly positive quadratic leading term. The endpoint estimate uniform in $a>0$ follows by the same arithmetic-geometric-mean inequality with perturbed coefficients of $a,1/a$. These margins allow a neighborhood of the singleton and direction entries at this second calibration before all $K$, $\lambda$ and all fifteen free passive prices. The fixed $P_X(YH)$ can also range in a neighborhood of zero using the slack in its $b=1$ endpoint comparison.

## All sixteen passive prices and two unbounded joining scales

At the **same three-change joining direction** $d_Z(X)=-5$, $d_Y(XH)=-1/4$, $d_H(XZ)=11/8$ and the same printed W7 singleton matrix, **all sixteen higher passive prices may be prescribed independently and arbitrarily**. The result holds for every $K>0$, every independent scale $\lambda K>0$ on row $Z$, and arbitrary signed singleton levels. The data fixed in this assertion are the singleton comparisons and the two within-group joining directions. The whole strict sign word remains open when its joining magnitudes vary arbitrarily. The same direction has genuinely all-sure-obstructed games for sufficiently large $K$ at $\lambda=1$ and fixed passive receipts, as checked above.

The three sure-opening alternatives in the preceding section have the same responses, gains and punishments when $P_X(YH)$ varies. In particular the only remaining case has $0<t<1/21$, $q=tP_Y(XH)>-1$ and $p=tP_H(XY)>2t+2L$. Put $r=tP_X(YH)$, now an arbitrary real number. The equations defining $a,b$ for given $c$ are
$$
\begin{aligned}
 0&=-a+3c+qac-(a+c+tac)(a-c-\tfrac14tac),\\
 0&=-2b+3c+rbc-(b+c+tbc)(b-c+10tbc).
\end{aligned}
$$
For $0<c\le2$ their constants are positive and their leading quadratic coefficients strictly negative. Each therefore has a unique positive root. The roots extend continuously after division by $c$ to $A=a/c=3$, $B=b/c=3/2$ at $c=0$ for each fixed $p,q,r,t$. The limits can be seen by the simple-root equations after writing $a=cA,b=cB$. No uniform bounds on these free prices are needed here. At $a=c$ the first polynomial is strictly positive since $2c+qc^2>0$ throughout $0<c\le2$. Thus $a>c$, and $a(2)>2$.

Stop at the first occurrence of one of $a=2$, $b=1$ or $b=2a/3$. All three inequalities $a<2$, $b<1$ and $b<2a/3$ hold near zero, and the first event occurs by $c=2$. Throughout the stopped segment $A\ge1$ and $0<B\le2A/3$. The actual function $p(c)$ is the same as in the fifteen-price section and tends to $+\infty$ at zero. Its endpoint lies below the sure-$H$ cutoff in each of the three cases:
$$
\begin{array}{c|c}
\text{event}&p(c)\text{ or an upper bound}\\ \hline
 a=2 &(b-3)/2+2tb+2t^2b\ \le\ 2t-1+2t^2\\
 b=1 &2+2t-2\sqrt{2(1-t^2)}\\
 b=2a/3 &-5/6+2tb+(3/2)t^2b^2\ \le\ 2t-5/6+(3/2)t^2 .
\end{array}
$$
All three upper bounds are smaller than $2t-4/5$, hence smaller than $2t+2L$. Continuity gives the desired actual $H$ price somewhere on this segment, simultaneously with both incumbent indifferences. The rule permits either order of the first two cutoffs as well as ties with the third one.

It remains to ensure $Z$ is obedient along the *entire* stopped segment at its four lower price bounds. The constant $A+B-1$ in the normalized observer comparison is strictly positive at every material point since $a>c$. It may approach zero as the free prices diverge. A uniform positive bound in this constant is unnecessary at the printed table. In the square bracket of that comparison, use $S=2/21$ and $k=5-5S$. The same lower bound just derived is
$$
       (A+B+1)(kA-B-1)-5A-\tfrac23[(1+S)AB+A+B].
$$
Here $kA-B-1>0$. The expression is concave in $B$ for each $A$, so it suffices to evaluate at $B=mA$, $m=0,2/3$. It equals $Q A^2+J A-1$ with
$$
 Q=(1+m)(k-m)-\tfrac23(1+S)m,\qquad
 J=k-m-(1+m)-5-\tfrac23(1+m).
$$
For these two endpoints the pairs $(Q+J-1,2Q+J)$ are $(29/21,145/21)$ and $(193/189,215/27)$, and each $Q$ is positive. The square bracket thus exceeds one everywhere on the segment. Hence every $\lambda>0$ works. Arbitrary choices below any of the observer price floors use the corresponding two-date sure-$Z$ punishment. All sixteen prices have now been accounted for, without a finite-interval search.

There is also an open-data version after making the sure-$Y$ wait and the observer's singleton floor uniformly strict. Take $d_H(XYZ)=199/200$ as above and, for example, $G_{ZX}=51/50$ instead of $1$; the latter changes only the favorable constant of $Z$'s child comparison. Use $c_{\max}=201/100$, $a_*=1001/500$, $b_*=1$, and stop at $a=a_*$, $b=b_*$ or $b=(67/100)a$. At $c_{\max}$ the first residual is strictly positive at $a_*$ even at $q=-1$ and $t=0$, and the $t$-dependent correction there is favorable since $a_*<c_{\max}$. Along the segment $A\ge99/100$: test $a=(99/100)c$ and bound its first three terms divided by $c$ below by $3-99/100-(99/100)c_{\max}>0$; the product subtracted there is negative. The observer singleton constant is now strictly positive even at $B=0$. With $S=1/10$, $m=0,67/100$ the same two endpoint quadratics exceed $4/5$ and are strictly increasing throughout $A\ge99/100$. On the $a=a_*$ and $b=(67/100)a$ ends the respective coefficients of $1/b$ in the price bound are $2-a_*<0$ and $2-3(67/100)<0$. All three upper bounds remain strictly below $2t-4/5$. These strict margins persist under small variations of the singleton comparisons and joining directions, including toward $b\downarrow0$ or arbitrarily large $A$. The sure-$H$ contact used for the lower bound is simple and strictly proper, and the sure-$Y$ remaining row is now strict. Since the $q,r$ terms are only the two free own-row prices, the same comparisons are uniform over all $q$ above its slightly perturbed sure-$Y$ cutoff and all finite $r$. This supplies an open family before any choice of the sixteen prices or the two independent positive scales. The [arithmetic replay](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) checks the strict constants and the all-sure obstruction at the perturbed direction. The example $51/50$ is a concrete singleton shift for the positive producer; the central all-price conclusion needs no change from the printed W7 matrix.

One may instead retain the **exact printed singleton matrix as the center of an open neighborhood**. Take $d_H(XYZ)=199/200$ and $d_Y(XZ)=101/100$. The latter direction changes only the sure-$Y$ owner's divided gain in this proof, raising it by $1/100$; its rival responses, the sure-$H$ responses and all three child equations stay fixed. For $q>-99/100$ evaluate the first child equation divided by $c$ at $A=1001/1000$ for $c\le2$, using $T=1/21$. A lower bound is $3-A-2(99/100)A-2(A+1+2TA)(A-1)=19241/1500000>0$. Thus $A>1001/1000$ independently of both free finite prices, and $a(2)>2.002$. Stop at $a=2.001$, $b=1$ or $b=(67/100)a$. All three price endpoint estimates retain their strict slack, as do the singleton and quadratic observer comparisons. This version supplies the open-data assertion around the printed singleton matrix with the two indicated changes in joining direction. The exact common all-sure obstruction check still passes there.

## Four arbitrary row scales and all sixteen passive receipts

Retain the printed W7 singleton matrix and word 37002425. Starting from the three-change direction of the preceding section, set additionally
$$
 d_Y(H)=-11/10,\qquad d_Y(XZ)=15/8,\qquad d_H(XYZ)=199/200 .
$$
Multiply the four joining rows $X,Y,Z,H$ by arbitrary positive factors $\alpha K,\beta K,\lambda K,K$, respectively. Each factor is prescribed independently. All sixteen higher passive receipts and all four signed own levels can be prescribed independently at the same time. Every resulting original game has a uniform-equilibrium payoff. The [exact checker](../experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py) verifies the following arithmetic and verifies the all-sure obstruction on large common-scale rays through this direction with fixed passive prices.

On sure $Z$ the same $Y,H$ indifferences and strict $X$ wait hold. The four price floors are $\lambda K$ times $(-2/3,-17/3,-2/3,-2/3)$. On sure $Y$ the same $X,Z$ odds $(1,1)$ give a strict wait for $H$ because the four entries in its conditional joining sum now total $-1/200$. The divided owner gain is $\beta K(1-3+15/8)=-\beta K/8$. If sure $Y$ with the $XH$ punishment fails, $q=P_Y(XH)/K>-\beta/8$.

On sure $H$ the three proper rival odds are
$$
 u=(583+\sqrt{419489})/3980,\qquad v=(1+5u)/(4+u),\qquad
 z=(11/10+u/4)/(1-2u).
$$
Indeed $Y,Z$ give $z,v$, respectively, and $X$'s equality gives $10+583u-1990u^2=0$. Each equality is homogeneous in its own joining row. The divided owner gain is $KL$, with
$$
 -9/100<L=-u+v+uv+z+\tfrac{11}{8}uz-3vz+\tfrac{199}{200}uvz<0 .
$$
The same hostile-singleton and mixed $X,XY$ punishments cover $K\le21$ and $p=P_H(XY)/K\le 2t+2L$, respectively, where $t=1/K$.

In the remaining case $0<t<1/21$ put $r=P_X(YH)/K$, with no bound. For each $0<c\le2$ give $X,Y,H$ odds $t(a,b,c)$. Select $a,b$ from
$$
\begin{aligned}
0 &= -a+3c+qac-\beta(a+c+tac)(a-\tfrac{11}{10}c-\tfrac14tac),\\
0 &= -2b+3c+rbc-\alpha(b+c+tbc)(b-c+10tbc).
\end{aligned}
$$
The constant terms are strictly positive and the quadratic leading coefficients are strictly negative for every $\alpha,\beta>0$. Thus both positive roots are simple and continuous. For each finite choice of the data their ratios $A=a/c,B=b/c$ again tend to $3,3/2$ at zero. At $a=A_0c$, $A_0=1001/1000$, the first polynomial divided by $c$ is bounded below by
$$
      3-A_0+\beta c\left[(1+A_0)(11/10-A_0)-A_0/8\right].
$$
Here $3-A_0>0$ and the bracket exceeds $7/100$. Consequently $A>A_0$ and $a(2)>2.002$ for all choices of $\beta$ and $q$ satisfying the sure-$Y$ bound. This is where the two independent $Y$-row ratios enter: its negative increment against $H$ keeps the child response above $c$, while its positive increment against $XZ$ keeps the sure-owner price floor sufficiently high even when $\beta$ diverges.

Stop at $a=2.001$, $b=1$ or $b=(67/100)a$, whichever occurs first. The start ratios, endpoint existence, $H$-price equation and all three strict endpoint bounds proved above apply unchanged. The constant $A+B-1$ is uniformly positive; the quadratic observer lower bound for $S=1/10$, $0\le B\le(67/100)A$, $A\ge99/100$ applies as before. The intermediate-value selection therefore works at every given $p$, with no bound on $r$, and the selected proper child obeys the quiet-$Z$ comparison at every $\lambda>0$. This proves the assertion for all four row scales simultaneously.

The same assertion holds on a neighborhood of the printed singleton entries and normalized joining directions, chosen before all row scales and prices. In the child comparison at $A=A_0$, the singleton coefficient and the $\beta c$ coefficient have separate strict margins; all $t$ terms used in the latter bound have favorable strict coefficient signs. Simplicity of the sure-$H$ root, the strict sure-$Y,Z$ quiet comparisons and the homogeneous rival equalities give the same three sure-face constructions continuously. For the mixed punishment of $H$, choose $Y$'s hazard so the perturbed opposite $X,XY$ joining gains cancel. This hazard and the resulting affine price cutoff vary continuously. The strict endpoint estimates in the preceding section persist, including the negative coefficients of $1/b$ at $a=2.001$ and $b=.67a$. The perturbed observer's singleton part is positive for $A\ge A_0$ and $B\ge0$ with positive coefficient on $A,B$. The observer quadratic lower bound has positive leading term and strict margins for all $A\ge A_0$ throughout this cone, as in the preceding open-data calculation. The coefficient of a potentially higher degree term contributed by $sV$ is discarded only against a uniformly negative joining polynomial, which persists since the $AB$ terms there have favorable strict signs. No compactness in $\alpha,\beta,\lambda$, or the three child prices, is used.

At the fixed center the 60 real terminal payoff coordinates split as four own levels, twelve centered singleton comparisons, sixteen higher passive receipts and 28 strict joining increments. Fixing the twelve singleton comparisons and the 24 within-row ratios leaves 24 arbitrary coordinates, including four row factors restricted only by positivity. The open version allows independent small changes in all 36 of the former coordinates. In addition, $d_X(Z)$ may have any negative magnitude, $d_Z(X)$ may decrease arbitrarily, and $d_Y(XZ)$ may increase arbitrarily from $15/8$, independently in the directional units: the first enters only a favorable sure-$Z$ wait, the second improves the observer field and the third improves the sure-$Y$ cutoff. The other signs of the word and the restrictions on the remaining ratios still matter.

## An entire within-row joining magnitude at two independently prescribed scales

At the six-change center of the preceding section, release the direction $d_Z(X)=-h$ for **every $h>0$**. Multiply the $X,Y,H$ rows by any common $K>0$ and the observer row by any independent $k_Z>0$. At zero higher passive prices and the printed W7 singletons, every resulting table has an original signed uniform payoff. Moreover all sixteen passive prices, the centered singleton comparisons and the remaining normalized directions can be perturbed on a neighborhood chosen before the three independently unbounded parameters. The separate theorem above allows all sixteen prices and four row factors at its prescribed within-row directions. The present argument reaches a different part of this word: the companion [single-ratio benchmark](../experiments/FIN4_W7_ONE_OBSERVER_DIRECTION.py) at $h=1$, $K=128$, $k_Z=16000$ admits neither a sure opener nor a stationary equilibrium with any quiet player at own levels one, by the [independent exact endpoint exclusion](FIN4_ORIGINAL_SOURCE__ONE_JOINING_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS.md).

For odds $s x_i$ define $x_T=\prod_{j\in T}x_j$ and
$$
 S_i(x,s)=\sum_{\emptyset\ne T\subseteq-i}s^{|T|-1}x_T,\qquad
 J_i(x,s)=\sum_{\emptyset\ne T\subseteq-i}d_i(T)s^{|T|-1}x_T .
$$
Here $d$ is directional before row scaling, including $d_Z(X)=-h$. With zero higher prices the actual wait residual divided by $s$ is $(Gx)_i-k_i s S_iJ_i$, where $k_i$ is the row factor. The following two uses of this formula have different odds normalizations.

For $t=1/K\le1/21$, use $Z$ quiet and scale the other odds by $s=t$, with $x_X=a,x_Y=b,x_H=c$. Solve $F_i=(Gx)_i-S_iJ_i=0$ on $X,Y,H$. The [exact interval checker](../experiments/FIN4_W7_ONE_OBSERVER_DIRECTION.py) covers $0\le t\le1/21$ in five closed intervals. Each has a positive root box on which, with $e=K/k_Z$,
$$
 a+b-c>0,\qquad J_Z\big|_{h=11/10}<0,\qquad
 \tfrac23(a+b-c)-S_Z J_Z\big|_{h=0}>0.
$$
Since $J_Z$ decreases by $ha$ from its value at zero, the actual quiet inequality $e(a+b-c)-S_ZJ_Z\ge0$ follows for every $h\ge11/10$ at every $e>0$, or every $e\ge2/3$ at every $h\ge0$. In particular no bound on the more negative observer increment is needed on this child.

For the remaining rectangle take $s=1/k_Z=et$ on all four actual odds. The equations divided by $s$ are
$$
 (Gx)_i-eS_i(x,et)J_i(x,et)=0\quad(i=X,Y,H),\qquad
 (Gx)_Z-S_Z(x,et)J_Z(x,et)=0 .
$$
All four extend polynomially to $e=0$ and $t=0$. The checker covers the entire box $0\le h\le11/10$, $0\le e\le2/3$, $0\le t\le1/21$ in **1,152 closed parameter cells**. Each supplies four strictly positive scaled odds and an invertible state Jacobian at a true zero. At actual positive parameters this gives a fully proper stationary payoff. At $K\le21$, the three-proper rival response to sure $H$ and its second-date hostile $X$ cap from the preceding section apply unchanged: no conditional rival equation on sure $H$ sees $d_Z(X)$. This covers the whole remaining positive scale range.

Run `python3 math/experiments/FIN4_W7_ONE_OBSERVER_DIRECTION.py`. For each accepted parameter box and proposed state box, a dyadic rational matrix $M$ preconditions the exact polynomial system. On fully proper cells the preconditioned residual at the proposed center is bounded by its value at the parameter midpoint plus the sum of the parameter half-widths times the corresponding interval derivative bounds. On triple cells direct interval evaluation suffices. The maximum absolute row sum of $I-MD_xF$ on the whole product is strictly below $3/4$, row by row, and each displacement bound plus that row sum times the box radius is strictly smaller than its radius. This proves both the contraction and the fixed-point property on a strictly positive box and implies invertibility of $M$. Recursive splits cover both closed offspring, and the existence proof needs no identification of roots across cells. The strict finite cover persists under the joint small changes asserted above. Higher passive data add terms $P_i(T)s^{|T|-1}x_T$ to the divided equations; these are continuous across the compactified parameters. For the triple observer exterior the passive sum replaces $a+b-c$ in both strict guards, and the coefficient $-a$ of $h$ in $J_Z$ is unchanged. The sure-$H$ slack persists independently of $h$. Each game selects its own fixed original payoff after these choices.

At $e=0$ the fully proper system has a familiar rank-one limit. Here $G^{-1}e_Z=(1,1,1,1)$, and its scaled solution is $x=G^{-1}e_Z/[3(2-h)]$ when $h<2$. The finite cover is needed away from this limit. Related large-price and divergent-row shell arguments appear in [Finite rival tests at a single joining price](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md) and [The joining-matrix degree at large scale](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md). The proof here connects two physical supports over every finite $K,k_Z,h$ of this calibrated family.

The small fully proper solution on the benchmark does not arise by pushing the previously found quiet-$Z$ profile locally into its adverse side. At $K=128,k_Z=16000$ that triple has exactly one observer contact $h_*\in(1.0007,1.0008)$, since its own equations are independent of $h$ and its observer field is strictly increasing in $h$. For the divided residual at $s=1/K$, let $J$ be its full Jacobian in the scaled odds, and $J_0$ its $XYH$ principal block. The exact checker encloses the Schur derivative $\det(J)/\det(J_0)$ on the box at $(h_*,x_Z=0)$ between $-68$ and $-67$. This is the derivative of the reduced $Z$ field after readjusting all three incumbent odds to their indifferences. Its zero branch has $x_Z>0$ locally on the already obedient side $h>h_*$. Raising only the centered passive price $P_X(YZ)$ to 20000, along with its matched participating receipt, leaves the entire boundary triple unchanged and reverses this derivative to $(19,20)$. The local fully proper continuation then enters the opposite side. These strict comparisons exhibit the dependence of a local recruitment decision on a single transverse price that the original three-player child never sees.

### Every value of this ratio on each arbitrary passive fiber at large observer scale

At the same six-change calibrated direction and printed $G$, **prescribe all sixteen real higher passive prices, arbitrary independent positive factors on $X,Y,H$, and every signed own level**. There is a finite observer-factor threshold after which every $h>0$ works simultaneously. The threshold can depend on all the previously prescribed data and is independent of $h$; $k_Z$ can be chosen after them. The proof reaches the benchmark above and permits arbitrary passive prices outside its perturbation neighborhood.

The sure-$H$ and sure-$Y$ alternatives in the four-row-scale proof and all three incumbent equations are independent of $h,k_Z$. If those alternatives fail, take the actual proper $XYH$ child from its stopped segment. Its construction depends only on the incumbents, with $A=a/c>1001/1000$, $m=B/A\in[0,67/100]$ and $s=tc\le 1/10$. Before subtracting the term $h$ at singleton $X$, the observer's directional joining sum divided by $X$'s odds is
$$
 m+1/A+s(5-B-4m)-s^2B .
$$
As $A>1$ one has $B\ge m$. The display is bounded by $1+m+s(5-5m)\le 3/2+m/2\le 367/200<19/10$. Consequently at every $h\ge19/10$ the observer's joining sum is strictly negative, uniformly in $h$ at these fixed child odds. Its passive sum is finite. The native wait guard at this one child therefore holds throughout the half-line once $k_Z$ is sufficiently large.

For $0\le h\le19/10$, the small four-proper root at the boundary $1/k_Z=0$ gives the complementary interval, with no information from the child about the passive prices. More generally let $G$ be invertible with $v=G^{-1}e_Z>0$, and scale only row $Z$'s joining increments while holding the other three rows and all passive prices fixed. Set $\epsilon=1/k_Z$ and scale all four odds by $\epsilon$. The divided fields at zero become the three rows $(Gx)_i$ for $i\ne Z$ and
$$
 (Gx)_Z-(\sum_{j\ne Z}x_j)(\sum_{j\ne Z}d_Z(j)x_j)
$$
for $Z$. If $c_h=(\sum_{j\ne Z}v_j)(\sum_{j\ne Z}d_Z(j)v_j)>0$, their strictly positive solution is $x=v/c_h$. The state derivative is $G-e_Z\nabla B(x)^T$ for this homogeneous quadratic $B$. Its determinant is $\det G[1-\nabla B(x)^T v]=-\det G$, since $B(v)=c_h$. Thus every compact interval of directions with $c_h>0$ admits positive solutions at all sufficiently small positive $\epsilon$, by the implicit function theorem and a finite cover of that interval. No higher passive price, even in the observer's own row, affects this limiting derivative. At the printed matrix $v$ is all ones and $c_h=3(2-h)$ is bounded away from zero over the required interval. Taking the larger of the two thresholds proves the full ratio assertion on the arbitrary transverse fiber.

This also supplies a direct conditional criterion on general actual data. On a word with negative $d_Z(X)=-h$, put $H_{\rm near}=\sum_{j\ne Z,X}d_Z(j)v_j/v_X$. Take any fixed proper stationary child with $Z$ omitted, and write $H_{\rm child}$ for its unscaled directional joining sum at $h=0$ divided by $X$'s positive odds. If $H_{\rm near}>\max(0,H_{\rm child})$, then all sufficiently large positive observer scales work for every $h>0$ at once. One can instead use different $h$-independent sure openings when they apply. The fully proper part is the single-column specialization of existing large-scale stationary arguments. The strict overlap with the *same original child's* threshold and its uniformity over the whole varying ratio are what permit these two support choices to cover every $h$.
