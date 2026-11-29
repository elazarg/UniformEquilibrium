# A W21 equilibrium at every value of three independent grand rewards

On the passive-$N$, passive-$L$ W21 template in role order $(u,v,a,b)=(1,0,2,3)$, a proper three-date equilibrium can use all four players while making all three grand prices $R_u,R_v,R_b$ entirely irrelevant. A single specified period works for every $(R_u,R_v,R_b)\in\mathbb R^3$. There are open sets of the other three prices $(K,N,L)$ with this property at both the printed W21 singleton matrix and the [six-price benchmark's singleton matrix](CODEX_PRICE_SIMPLEX__AN_EQUILIBRIUM_AT_THE_SIX_PRICE_NONSTATIONARY_W21_GAME.md). Every positive grand-price triple in each of these sets has exact minimum first-quitter rank four. One explicit printed table in the set fails every original sure-opening test.

The four named singletons have arbitrary own levels. Use zero-centered nonempty exit receipts in the construction. Name the positive off-diagonal magnitudes by writing the singleton matrix in the role order as
\[
 G=\begin{pmatrix}
 0&-m&e&c\\
 -n&0&-f&d\\
 h&i&0&-j\\
 -k&l&g&0
 \end{pmatrix}.
\]
Use the higher receipts $Z_u(vb)=N$, $Z_a(uvb)=L$, $Z_a(uva)=K$, and the three grand entries $R_u,R_v,R_b$. Other higher receipts vanish in this template. The complete [three-first-quitter test](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md) determines the rank lower bound below.

## An exact three-date test

Take $p,q\in(0,1)$ and $z>0$. The chronological schedule consists of a joint $uvb$ date with odds $(x,y,z)$ in that order, then a solo $a$ date of hazard $q$, then a solo $b$ date of hazard $p$. It repeats. Put
\[
 W=jp/(1-p),\quad U=cp(1-q)+eq,\quad V=dp(1-q)-fq,\quad B=gq,
\]
\[
 x=(dz+V)/n,\qquad y=(kx-B)/l,\qquad E=(1+x)(1+y)(1+z).
\]
Suppose $V\ge0$, $x,y>0$. Set
\[
 N=\frac{my-cz-U}{yz},\qquad
 L=\frac{WE-hx-iy+jz}{xyz},\qquad
 K_{\max}=\frac{WE}{xy}.
\]
Whenever $N,L>0$ and $0<K\le K_{\max}$ the stated period is a genuine original equilibrium throughout the whole three-grand-price space.

In fact the entrance values at the joint, solo-$a$ and solo-$b$ dates, respectively, are
\[
 (0,0,W,0),\qquad (U,V,0,B),\qquad(cp,dp,0,0).
\]
At the $b$ date its own continuation vanishes. Quiet $a$ gets $-jp+(1-p)W=0$, and the two mates get $cp,dp$. At the $a$ date its own continuation is zero. Quiet $u,v,b$ get $U,V,B$, which weakly exceed their zero immediate offers. At the joint date the immediate offers of $u,v,b$ vanish. The three passive comparisons, multiplied by the corresponding rival blank-odds denominators, are $-my+cz+Nyz+U=0$, $-nx+dz+V=0$, and $-kx+ly+B=0$. Quiet $a$ receives $(hx+iy-jz+Lxyz)/E=W$. Its forced offer is $Kxy/E$. These are all the action comparisons on the period. No unilateral change of the $u,v,b$ clocks can produce a grand exit since each of those three owners always faces at most two active opponents. On each period each owner faces a positive rival exit probability even after an arbitrary private replacement. Consequently survival decays geometrically and the Bellman comparisons give all behavioral caps at all sufficiently long horizons with the fixed original payoff target, for any signed own levels.

For the positive grand orthant put $\alpha=d/n$, $\beta=k\alpha/l$, $D=m\beta-c$ and $W_G=h\alpha+i\beta-j$. On the hard branch these last two constants are positive. Write $t=D/(\beta N)$ and $H=1-[(1+\alpha t)(1+\beta t)(1+t)]^{-1}$. If, in addition,
\[
 K>K_{\min}=\max\left\{\frac{mL}{N},\ \frac{W_G}{\alpha\beta t H}+\frac{tL}{H}\right\},
\]
the complete three-first-quitter test excludes all named omissions, including asymptotic omission of a clock. Thus the proper period realizes the minimum rank four.

## Two open three-price sets

The following data are exact. The printed matrix is the one with magnitudes $(m,n,c,d,e,f,k,l,g,h,i,j)=(1,1,1,2,2,1,2,1,1,1,1,2)$. The benchmark matrix uses $(8,5,3,4,8,1,4,1,5,9,9,1)$.

| Matrix | $(p,q,z)$ | $(x,y,W)$ | $(N,L,K)$ | Bounds for $K_{\min},K_{\max}$ |
| --- | --- | --- | --- | --- |
| Printed | $(1/8,1/9,1/11)$ | $(29/99,47/99,2/7)$ | $(55/47,6378/9541,4)$ | $K_{\min}<2$, $K_{\max}=448512/104951>4$ |
| Benchmark | $(2/3,3/7,4/3)$ | $(9/7,3,2)$ | $(27/7,19/18,10)$ | $K_{\min}<193/20$, $K_{\max}=896/81>10$ |

For example substitution in the second term of the maximum gives $2413580651419/1847372540310$ and $6224830572166063/648411131223072$, respectively. Both exceed their respective $mL/N$. The quiet margin $V$ is positive in both examples. Holding $q$ fixed, direct differentiation of the displayed map gives
\[
 \det\frac{\partial(N,L)}{\partial(p,z)}
 =-\frac{1141930114160}{87315143},\qquad
 \frac{106851}{1960}
\]
respectively. Thus the implicit function theorem realizes all nearby $N,L$ at both matrices, independently of the three grand prices. The strictly interior $K$ and all strict margins persist. The same argument allows nearby singleton magnitudes in the hard W21 branch.

At the first example choose additionally
\[
 (R_u,R_v,R_b)=(3013/19082,\ 1/20,\ 1/6).
\]
As $KN>mL$, the only candidate original sure openings are the [sole-$v$ and sole-$b$ tests](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#all-sure-openings-on-the-residual-template). At sole $v$ the other three odds in $u,a,b$ order are $1,6,9541/2126$. The required waiting comparison for the sure owner has signed numerator $n+6f+(R_vl/R_b-d)(9541/2126)=-13377/21260<0$. For sole $b$, put $C=j/L$, $D'=d/R_v=40$. The unique positive $X$ solves $cX^2+NCX=R_u C D'$ and lies below three by substitution. Its required numerator is $kX^2-lC-gD'+R_b C D'<-22+17C/3<0$. This exclusion is strict on a full neighborhood within the template. The grand-independent period supplies original equilibrium there as well.

## Which original higher receipts the period examines

For its existence assertion, the same period uses at most 26 of the 44 original higher entries. At the joint date it uses the four recipients' receipts on $uv,ub,vb,uvb$, and the seven joining receipts of $a$ on coalitions containing $a$. At a solo $a$ date there are three further possible forced pair receipts, one for each of its three opponents. At the solo $b$ date every tested entry has already been counted. Therefore the other 18 entries are separately unrestricted at any fixed successful parameters. All seven joining receipts of the quiet $a$ can also be lowered from their template values, and each of the three additional joining receipts against solo $a$ can be lowered, with the assigned law and all comparisons still valid. This extension proves original existence on these larger fibers. The minimum-rank statement uses the full three-first-quitter exclusion on the original six-price template.

## Positive triple participation at every hard W21 magnitude

For every hard $G$ there is a compact interval $[K_1,K_2]\subset(0,\infty)$ of positive length such that all sufficiently small $N,L>0$ admit the three-date period throughout this interval, with all three grand prices arbitrary. At $L< K_1N/(2m)$ the period has exact minimum rank four throughout the positive grand orthant. Its $uvb$ date has a strictly positive probability of a joint triple exit. The [earlier positive-axis construction](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#a-three-date-equilibrium-on-the-six-entry-frontier) already gives existence at low $K$ with all five other price magnitudes free, using only $uv$ at the joint date. The assertion here adds an actual three-owner date throughout the hard singleton class. The next section exhibits a four-date strategy above that earlier price threshold.

Normalize $G^{-1}e_a$ to $(X,Y,\gamma,1)$ with positive coordinates. Write $H_G=hX+iY-j>0$. At $N=L=0$ use a scalar $s$ and put $q=\gamma s$, $z=s-p(1-\gamma s)$, $x=Xs$, $y=Ys$. The three active comparisons on the joint date vanish by the three zero rows of the positive axis. Set $C(s)=(1+Xs)(1+Ys)$. The remaining equality $WE=hXs+iYs-jz$ is exactly
\[
 (1-\gamma s)(X+Y+XYs)p+
 C(s)(1+\gamma)\frac{p}{1-p}=H_G/j.
\]
At every $0\le s\le1/(1+\gamma)$ this equation has a unique continuous root $0<p(s)<1$, with strictly positive derivative of the left side in $p$. Then $z<0$ at $s=0$ and $z>0$ at $s=1/(1+\gamma)$. At any adjacent zero approached by values $z>0$, the formula $V=nXs-dz$ gives $V>0$. Choose a neighboring $s$ with $V,z>0$ and fix it.

For nonzero $N,L$ maintain $z=s-p(1-q)$, $x=(ds-fq)/n$, $y=(kx-gq)/l$ as $q,p$ vary. The remaining two equations are
\[
 my-cs-eq-Nyz=0,\qquad WE-hx-iy+jz-Lxyz=0.
\]
At zero prices the first has derivative $m(-kf/n-g)/l-e<0$ in $q$ and zero derivative in $p$. The second has positive derivative in $p$ by the preceding scalar equation. This yields true proper local solutions by the implicit function theorem. Take a compact positive $K$ interval strictly below the anchor's $K_{\max}$ and shrink the $N,L$ neighborhood. For the lower rank bound, $t=D/(\beta N)\to\infty$, $H\to1$, the first summand in the triple test tends to zero, and $tL/H=(m-c/\beta)L/(NH)$. Thus $L<K_1 N/(2m)$ makes both parts of $K_{\min}$ strictly smaller than $K_1$ uniformly as $N\downarrow0$.

## A fourth date above the positive-axis price threshold

One can insert a proper solo-$v$ date between the $uvb$ and solo-$a$ dates. Give it hazard $r$ and set $q=dp/(f+dp)$ so that $v$'s value immediately after this new date is exactly zero. Put $U'=cp(1-q)+eq$ and $B'=gq$. The child of the joint date now has values
\[
 (U,0,A,B)=((1-r)U'-mr,\ 0,\ ir,\ (1-r)B'+lr).
\]
Every quiet guard on the solo-$v$ date holds provided $U\ge0$. The zero offer of $b$ against the solo $v$ is dominated by $B$, and $a$ receives $ir$. The origins of the other dates' equalities are unchanged. Put
\[
 x=dz/n,\quad y=(kx-B)/l,\quad
 N=(my-cz-U)/(yz),\quad L=(WE-hx-iy+jz-A)/(xyz).
\]
The bound $K\le WE/(xy)$ still suffices. The same argument gives a common physical strategy for all three real grand prices and the previous positive-orthant rank test.

At the benchmark singleton magnitude choose
\[
 p=4/5,\quad q=16/21,\quad r=9/20,\quad z=1.
\]
This gives $(x,y)=(4/5,55/84)$, $W=4$, $U=1/15$, $B=1069/420$, and
\[
 N=912/275,\qquad L=807/55,\qquad K=45 .
\]
One finds $K_{\min}=29241690018080656361/764583337344023296<39$ and $K_{\max}=2502/55>45$. At fixed $r$, the determinant of $(N,L)$ in $(p,z)$, with the indicated dependence $q=dp/(f+dp)$, equals $-690338756/166375$. Thus the full positive octant has exact rank four on a neighborhood of these three prices and of the benchmark singleton magnitude.

For comparison, the positive axis of this $G$ is $(195/272,215/272,113/272,1)$ in role order. Denote its first three coordinates by $X,Y,\gamma$ and set $D_a=hX+iY$, $\rho=j/D_a$. The earlier joint-pair opening has threshold $K_*=D_a/P$, where the unique positive $P$ solves
\[
 P\big[\gamma+1+\rho(X+Y+\gamma+1+P)/(1-\rho)\big]-XY=0 .
\]
At $P=D_a/41$ its increasing left side is $-1600575/126438656<0$. Hence $K_*<41<45$, strictly beyond that construction's coverage.

Even here the full positive grand octant contains points without any original sure opening. Set $(R_u,R_v,R_b)=(23/1650,1/20,1/4)$. The sole-$v$ odds are $(1,4,660/269)$ in $u,a,b$ order. Its required numerator is $-87/269$. For sole $b$, $C=j/L$ and $D'=d/R_v=80$. At $X=1$ the left side of $cX^2+NCX-R_uCD'=0$ is $38131/12105>0$, bounding its positive root below one. The sure-$b$ required numerator is then less than $k-lC-gD'+R_bCD'=-318527/807<0$. The comparison $KN>mL$ disposes of the remaining sure openings.
