# A period-two equilibrium on two crossed W9 pairs

On every hard W9 singleton matrix, there are full-dimensional open sets of original games with all 28 centered nonsingleton participating rewards strictly positive and an exact equilibrium which alternates pair $01$ with pair $23$. Every stationary profile has regret bounded below, and every physical sure opening fails there. Every sufficiently accurate profile assigns positive mass bounded away from zero to each singleton first exit and contains recurring dates where at least two players mix properly. Its payoff lies a positive distance inside the four-dimensional exit hull. Another physical calendar on the same table has four positive debts with strict harmonic inequality, and all-Continue is the unique Nash opening on its entire positive payoff-to-cap box. The direct two-date producer can more generally allow 24 higher rewards to take arbitrary independent values and test only one inequality for each waiting player's three joining rewards. It does not cover arbitrary values of the eight higher entries in its active equations.

For [every strictly signed direction of the four passive pair rewards](#all-strictly-signed-crossed-pair-directions), a second result gives an exact stationary or two-date equilibrium once the common price multiplier is sufficiently large. It permits arbitrary fixed values of all sixteen triple entries, eight remaining passive pair entries and all four grand entries, assuming the four scheduled participation awards are nonnegative and the eight other participating pair awards are strictly negative. The threshold is direction-specific. These are statements in ordinary mathematics. The arbitrary-magnitude nonstationarity, physical-box and four-identity starting construction is the [positive physical price theorem](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md#all-four-singleton-exits-at-every-hard-w9-and-w11-magnitude). The [other matched W9 calendar](ASTRA_STAGGERED_CLOCKS__TWO_PASSIVE_PAIR_PRICES_AND_SEPARATE_MATE_DATES.md) uses positive mates together followed by separated owners. Here each simultaneously active pair sees one another's singleton negatively, and all four owners mix on one of two dates. No public randomization is used. On these crossed phases, the [arbitrary-passive matched producer](../exports/CROSSED_MATCHING_UNIFORM_EQUILIBRIUM.md) already treats every choice of the four passive prices when all four joining increments on their own phase are positive and all twelve quiet joining awards are nonpositive. Its normalized inverse argument supplies an active solution there without a price scale. The present large-price proof allows arbitrary participating awards for the two frequent movers, establishes regularity in its stated cone, and has an overlapping open family with all twelve quiet awards strictly positive.

## The original period and a raw finite test

Write $G$ in the printed W9 labels. The positive reciprocal singleton pairs are $03$ and $12$; all crossed singleton entries are negative. In particular both $01$ and $23$ are mutually negative. Center awards on finite exits at their owner's own singleton reward. The four own levels can have arbitrary signs in the positive construction. The additional examples with a stationary gap assume at least one positive own level.

Repeat the two dates $01,23$ in this order. Each listed player $i$ has positive finite odds $x_i$ and hazard $q_i=x_i/(1+x_i)$ on its date. Everyone else waits. For each $i$, write $j$ for its simultaneous partner and $k,l$ for the other pair. Write $J_i=Z_i(ij)$, $B_i=Z_i(kl)$, and $h_i=J_i-G_{ij}$. At its active date an indifferent owner receives $q_jJ_i$ by Quit. The continuation at its quiet date must then equal $x_j h_i$ by Wait at its active date. At the quiet date, comparing this value first with its Wait recursion and then with its true immediate Quit offer gives the following four equations and four inequalities:
\[
 \begin{aligned}
 0={}&G_{ik}x_k+G_{il}x_l+B_i x_k x_l
       +q_jJ_i-(1+x_k)(1+x_l)x_j h_i,\\
 Z_i(ik)x_k+Z_i(il)x_l+Z_i(ikl)x_kx_l
    &\le (1+x_k)(1+x_l)x_j h_i .                         \tag{1}
 \end{aligned}
\]
These are sufficient, and necessary for this proper alternating support. The Bellman equalities and comparisons verify every finite deadline and Never by iteration, because after deletion of any one clock the remaining players absorb geometrically over a period. The same geometric bound, uniform in the deviating strategy, transfers the fixed terminal payoff to all sufficiently long finite horizons. Every participant receives its signed own level as a constant under every replacement. The full-target declaration inspected is [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean), theorem named in the companion notebook.

Only the eight numbers $J_i,B_i$ influence the four equations. The four quiet inequalities concern disjoint sets of three additional awards. The remaining 24 of the 44 centered higher entries are arbitrary. For fixed feasible odds each inequality is a half-space with positive coefficients in its three entries.

## A regular family at every magnitude

One may prescribe any finite four $J_i$ with
\[
       (h_0h_3,\ J_0J_3)\ne(0,0).                            \tag{2}
\]
In particular every strictly positive choice works; $J_1,J_2$ are unrestricted in sign and magnitude. The construction here alone needs just the W9 singleton signs. It produces an open family of four passive pair prices with an exact solution to the four equalities, which is an original equilibrium whenever the four specified quiet inequalities hold. For every such root the open strict half-spaces for the twelve quiet entries are nonempty.

Choose $X=Y=T>0$ large enough that $(1+T)^4 h_0h_3\ne J_0J_3$. With a large scalar $A$ use odds
\[
 (x_0,x_1,x_2,x_3)=(a/A,\ X,\ Y,\ b/A),
\]
where the actual values $a,b,X,Y$ will vary near $(1,1,T,T)$ (in the order $a,b,X,Y$). Put $B_i=A d_i$ with
\[
 \begin{aligned}
 d_1&=-G_{12},& d_2&=-G_{21},\\
 d_0&=-G_{02}+\frac{X(1+Y)h_0-q(X)J_0}{Y},&
 d_3&=-G_{31}+\frac{Y(1+X)h_3-q(Y)J_3}{X},
 \end{aligned}
\]
using $X=Y=T$ in these four fixed coefficients and $q(t)=t/(1+t)$. As $A\to\infty$ the first equations of (1) become, in row order $1,2,0,3$,
\[
 \begin{aligned}
 0&=Y(G_{12}+d_1 b),&
 0&=X(G_{21}+d_2 a),\\
 0&=(G_{02}+d_0 b)Y+q(X)J_0-(1+Y)Xh_0,&
 0&=(G_{31}+d_3 a)X+q(Y)J_3-(1+X)Yh_3 .
 \end{aligned}                                             \tag{3}
\]
The specified center solves (3). Its first two rows have nonzero derivatives $Yd_1,Xd_2$ in $b,a$ and zero derivatives in $X,Y$. At fixed $a=b=1$ the remaining two-by-two Jacobian has determinant
\[
 [(1+X)(1+Y)-1]\left[
 h_0h_3-\frac{J_0J_3}{(1+X)^2(1+Y)^2}\right].            \tag{4}
\]
Indeed its diagonal terms are $J_0/(1+X)^2-(1+Y)h_0$ and $J_3/(1+Y)^2-(1+X)h_3$. The off-diagonal terms are $(X/Y)(h_0-J_0/(1+X))$ and $(Y/X)(h_3-J_3/(1+Y))$ by the two equations at the root. The determinant is nonzero by choice of $T$. The finite equations are rational and regular also as functions of $1/A$ near zero. The implicit function theorem yields an exact positive solution at every sufficiently large fixed $A$, persisting under small simultaneous changes in all four $d_i$, all four $J_i$, and the singleton magnitudes. One may equivalently use one fixed neighborhood of the scaled $d_i$ for all sufficiently large $A$ by working near $1/A=0$. All remaining quiet prices can be chosen from (1). This part asserts neither nonstationarity on all such inputs nor positive participating entries where the selected $h_i$ are negative.

## Keeping every behavioral obstruction and making participation strictly positive

Start with $J_i=0$ for all four owners and zero centered participating awards throughout the table. Now $h_0=-G_{01}>0$, $h_3=-G_{32}>0$ and the determinant (4) is positive. The passive coefficients satisfy
\[
 d_0=-G_{02}-(1+T)G_{01}>0,\qquad
 d_1=-G_{12}<0,\qquad
 d_2=-G_{21}<0,\qquad
 d_3=-G_{31}-(1+T)G_{32}>0 .
\]
These are exactly the signs of the original W9 [four-identity construction](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md#all-four-singleton-exits-at-every-hard-w9-and-w11-magnitude) on the two adverse pairs. At pair $23$ the outsider signs are $d_0>0>d_1$, and at $01$ they are $d_3>0>d_2$. Use the full weight $w=G^{-\mathsf T}\mathbf1\gg0$ from that proof. Choosing $T$ sufficiently large makes both $w_0d_0+w_1d_1$ and $w_3d_3+w_2d_2$ strictly positive, as required. Keep these four coefficients fixed. Choose the remaining adverse pair entries on $02,13$ and the small entries at the two other pairs exactly as in the fixed-magnitude construction. Its proof only requires the prescribed signs and the two strict weighted coefficients at the already fixed pairs. The remaining magnitudes can be chosen afterwards. This yields a single unscaled zero-participation completion with the full nonstationarity and deletion certificates.

Apply the passive scale multiplying each passive award at $S$ by $A^{|S|-1}$. Along this one-parameter family $B_i=A d_i$ as required in (3); the unrelated pair and triple entries do not affect (1). On the zero-participation games each quiet inequality is strict, because its left side vanishes and $x_j(-G_{ij})>0$ at all four quiet dates. Take one sufficiently large fixed $A$ so the exact periodic profile, the physical positive box property, and the hull-interior comparison all apply simultaneously. The stationary and collision gaps, absence of any physical sure opening, four-singleton and interior conclusions all hold as in the companion paper.

At this fixed table every active Jacobian remains nonsingular and every quiet comparison is strict, so a full reward neighborhood retains an exact proper period of this same form. Shrink this neighborhood so that the stationary and sure-face gaps, the compulsory actual collision bound, the strict-harmonic physical box and the four-identity deletion signs still hold. Increasing **all 28** centered nonsingleton participating rewards by a sufficiently small strictly positive amount stays inside it. Each can then vary independently in a smaller open set while remaining strictly positive. The pure grand outcome there pays strictly more than the own singleton to each of its four participants. The period-two verification gives the equilibrium directly throughout this open set, even though the zero-participation existence argument no longer applies. At its first date the two active owners obtain positive centered payoff because their pair reward and partner's hazard are positive. The two quiet owners obtain $x_jh_i>0$ by the same positive pair rewards and negative singleton comparisons. Thus this explicit equilibrium target itself lies in the strictly positive orthant as well as inside the exit hull. It has a different continuation from the charged physical source at which every nonblank Nash opening fails. The higher rewards on a general W9 table may violate the four guard inequalities or the four equalities for every such alternating row. No whole sign class result follows here.

## A full cone of four independent passive prices

For prescribed $h_0,h_3>0$, the preceding existence region contains the following explicit cone without fixing reference odds. Take any $d_1,d_2<0$ and set
\[
 b=-G_{12}/d_1,\qquad a=-G_{21}/d_2,\qquad
 C=G_{02}+d_0 b,\qquad D=G_{31}+d_3 a.
\]
Suppose
\[
 C>0,\qquad D>0,\qquad CD>G_{01}G_{32}.                    \tag{5}
\]
Then the passive rewards $B_i=A d_i$ have proper solutions to the four exact period equations at every sufficiently large $A$. As before $J_1,J_2$ may be prescribed arbitrarily and (1) is the remaining original-game waiting test. For example strictly negative values for all twelve tested quiet joining rewards ensure those tests for large $A$ whenever $h_1,h_2\ge0$. If $h_1$ or $h_2$ is negative, the corresponding quiet value is $O(1/A)$, whereas fixed strictly negative joining rewards on all three outcomes give a strictly negative offer bounded away from zero because the large positive mate odds stay away from zero. The same fixed negative choice therefore works at large $A$ for **all** fixed $J_1,J_2$. The twenty-four unused higher entries can have any values even varying with $A$.

Indeed the first two rows of (3) force the indicated positive $a,b$. The next two rows can be written
\[
 Y=f_0(X)=\frac{X[h_0-J_0/(1+X)]}{C-Xh_0},\qquad
 X=f_3(Y)=\frac{Y[h_3-J_3/(1+Y)]}{D-Yh_3}.
\]
On $0<X<C/h_0$ the first map increases continuously from zero to infinity. The numerator has strictly positive derivative $h_0-J_0/(1+X)^2$ since $h_0>0$ and $h_0-J_0=-G_{01}>0$. Its denominator decreases to zero. The same facts hold for $f_3$ on $0<Y<D/h_3$. The derivative of $f_3\circ f_0$ at zero is $G_{01}G_{32}/(CD)<1$. At the first $X$ with $f_0(X)=D/h_3$ this composition diverges from the left. Thus it has a strictly positive fixed point in the proper open range.

At every such root put $U=(1+X)(1+Y)>1$. Multiplying the two solved equations gives the exact identity
\[
 CD-G_{01}G_{32}=(U-1)(h_0h_3-J_0J_3/U).
\]
Under (5) it follows that $h_0h_3-J_0J_3/U^2>0$, including either sign of $J_0J_3$. Formula (4) and the nonzero derivatives in $a,b$ therefore give a regular root. This proves persistence on the actual large-scale tables and on finite reward neighborhoods. For $J_0,J_3\ge0$ one also has $J_0J_3<h_0h_3$, so (5) is necessary as well as sufficient for this limiting regime with all four scaled odds positive and finite. Indeed $C,D$ are positive by the positive numerators and the last identity makes their product strictly exceed $G_{01}G_{32}$. Other hazard regimes and other calendars remain possible outside (5).

One can decide the waiting tests from only four additional fixed entries on the strict interior of this cone. With $(X,Y)$ a positive root just obtained, it suffices that
\[
 \begin{aligned}
 q(Y)Z_0(02)&<Xh_0, &q(X)Z_3(13)&<Yh_3,\\
 Z_1(12)&<0, & Z_2(12)&<0 .                                \tag{6}
 \end{aligned}
\]
The other eight tested quiet entries can be any fixed finite numbers, or even vary by $o(A)$ independently. In each phase just one opponent of a quiet owner has positive limiting odds; the other has odds $O(1/A)$. Thus all eight omitted terms in the original offers vanish, including the joint terms. The limiting Wait values for quiet owners $0,3$ are $Xh_0,Yh_3$, while those of $1,2$ vanish. This gives strict guards for every sufficiently large $A$. The result permits arbitrary fixed values of **32** higher entries in total; the required price scale may depend on the eight that remain in the finite guards. The remaining 24 do not enter even at a fixed $A$. For a purely raw version of (6), one may require $Z_0(02),Z_3(13)\le0$ instead of its first line, since $h_0,h_3>0$. The four cone comparisons and these four simple waiting comparisons then require no odds as inputs.

## A stationary return on the opposite side with forty free rewards

Fix any hard W9 singleton matrix, with the same labels. Let the four marked **passive** awards at opposite crossed pairs be $B_i=A d_i$, $A\to\infty$, with $d_1,d_2<0$. Keep all other 40 centered nonsingleton awards arbitrary and fixed. The scalars $a=-G_{21}/d_2$, $b=-G_{12}/d_1$, $C=G_{02}+d_0b$, $D=G_{31}+d_3a$ use no participating rewards. If
\[
 C\le0\quad\hbox{or}\quad D\le0\quad\hbox{or}\quad CD<G_{01}G_{32},       \tag{7}
\]
then every sufficiently large $A$ admits an exact **full-support stationary** original equilibrium with each of its four hazards bounded above and below by positive constants times $1/A$. All participating rewards and all quiet joining awards are unrestricted in this theorem. When $C,D>0$ and $CD>G_{01}G_{32}$ the preceding different construction uses extra original joining comparisons. Its examples with a positive stationary gap scale additional higher entries, so do not assert a stationary obstruction on the latter four-price rays with the other 40 fixed. Compare the [stationary exterior on the two positive mate pairs](../exports/EIGHT_SIGNED_REWARDS_ON_MATCHED_PAIRS_AND_JOINING_TRIPLES.md), which prices a different partition.

Let $\mathcal F_i(q)=P_i(q)-(1-H_i(q))Q_i(q)$, where $P_i$ is the unconditional passive receipt on a nonempty rival exit, $H_i$ rival survival and $Q_i$ the forced Quit offer. On positive proper stationary hazards the exact conditions are $\mathcal F=0$. All four sets of rival clocks then absorb geometrically. On a fixed bounded box of positive $x$, the field $A\mathcal F(x/A)$ tends uniformly to
\[
 F_i(x)=(Gx)_i+
 \begin{cases}
 d_i x_2x_3,&i=0,1,\\
 d_i x_0x_1,&i=2,3 .
 \end{cases}                                                       \tag{8}
\]
The marked awards are passive and cannot enter a forced Quit offer in their own row. Each fixed participating offer is $O(1/A)$ after excluding the zero centered own singleton. The factor $1-H_i$ is also $O(1/A)$. This proves the convergence directly from the product probabilities. The same estimate holds uniformly when the unmarked awards range in a fixed bounded set.

We prove that (8) has odd topological degree modulo two on a bounded open set with closure in the positive orthant. First take $d_0=d_3=0$. Write $K=G^{-1}\gg0$, $r=-d_1>0$ and $s=-d_2>0$. For a positive zero set $\alpha=x_2x_3$, $\beta=x_0x_1$ and $y=s\beta/(r\alpha)$. The four linear equations give $x=r\alpha\,v(y)$ with
\[
 v(y)=K(e_1+y e_2)\gg0 .
\]
The two product equations then give
\[
 \alpha=\frac{1}{r^2v_2(y)v_3(y)},\qquad
 \frac rs=\frac{v_0(y)v_1(y)}{y v_2(y)v_3(y)} .
\]
This rational function on $y>0$ decreases from infinity to zero in the sense of its two endpoint limits, without any assumption of monotonicity between them. It has only finitely many critical values since it is rational and nonconstant. Start at any regular positive ratio $r/s$. The scalar equation has an odd number of roots because every crossing is transverse and the endpoint signs are opposite. Each gives a nonsingular zero of (8). Indeed adjoin the variables $\alpha,\beta$ and their two product equations. Eliminating those variables recovers the four original equations with nonsingularity equivalent by elementary block elimination. Instead solve for $x$ by the invertible $G$ equations, use the invertible coordinates $(\alpha,y)$ at a positive point, and solve its first product equation for the positive $\alpha$ with nonzero derivative. The last equation then has nonzero derivative by regularity. This proves an odd number of regular positive zeros at the chosen starting table.

To continue the degree, first move the negative $d_1,d_2$ to their desired values while keeping $d_0=d_3=0$, then multiply the desired $d_0,d_3$ by a parameter increasing from zero to one. No point on this compact path has $C,D>0$ and $CD=G_{01}G_{32}$. On the first segment $C,D$ are negative. On the second segment, if the target has either coefficient nonpositive the same coefficient is nonpositive throughout; otherwise both increase, and once they are both positive their product never exceeds the target product.

Positive zeros of (8) on this path remain in a common compact subset of the positive orthant. To check the finite boundary, if any $x_i=0$, the positive mate of $i$ has both its positive singleton term and its quadratic term zero. Its other singleton terms are negative unless every positive coordinate belongs to that mate alone. A vector with just that one positive coordinate cannot solve $F=0$ by a nonzero entry in its column. This excludes every nonzero boundary zero, including zeros at which some of the other coordinates both vanish. Positive zeros approaching the origin are impossible because $G$ is invertible and the quadratic coefficients remain bounded.

For the boundary at infinity, rows 1 and 2 at any positive zero give
\[
 \begin{aligned}
 (G_{12}+d_1 x_3)x_2&=(-G_{10})x_0+(-G_{13})x_3,\\
 (G_{21}+d_2 x_0)x_1&=(-G_{20})x_0+(-G_{23})x_3 .
 \end{aligned}
\]
In particular $0<x_0<a$, $0<x_3<b$, uniformly bounded on the path. If one of $x_1,x_2$ diverges, rows 0 and 3 force the other to diverge at a comparable rate: their coefficients $-G_{01},-G_{32}$ are fixed and strictly positive, the terms $G_{02}+d_0 x_3$, $G_{31}+d_3 x_0$ are bounded, and the remaining terms $G_{03}x_3,G_{30}x_0$ are bounded. Taking a subsequence at the limiting path point, the last displayed equations force $x_0\to a$, $x_3\to b$. Rows 0 and 3 then give
\[
 (-G_{01})\lim x_1/x_2=C,\qquad (-G_{32})\lim x_2/x_1=D .
\]
Both are strictly positive, and their product forces precisely the excluded equality $CD=G_{01}G_{32}$.

Choose a common positive box containing every positive zero along this path in its interior. The field stays nonzero on its boundary for the entire homotopy. Its mod-two degree at the target therefore remains one. Uniform convergence of $A\mathcal F(x/A)$ on that box preserves the same degree and supplies an actual zero for every sufficiently large $A$. This is the stated stationary return for unrestricted signed own singleton levels. The equality surface with $C,D>0$ is not included in either open-cone conclusion.

## The critical passive surface

On the remaining surface $C,D>0$, $CD=G_{01}G_{32}$, write $g=-G_{01}>0$, $f=-G_{32}>0$ and $k=C/g=f/D$. Suppose $J_0,J_3\ge0$ and
\[
 Z_0(02)<k h_0,\qquad k Z_3(13)<h_3,\qquad
 Z_1(12)<0,\qquad Z_2(12)<0 .                              \tag{9}
\]
All 32 higher entries outside the eight active prices and the four displayed guards may be any fixed finite numbers. Then every sufficiently large $A$ has an exact stationary or period-two original equilibrium. There is no nondegeneracy assumption on the critical scalar. In particular, at every hard W9 magnitude the elementary raw conditions $J_0,J_3\ge0$, $Z_0(02),Z_3(13)\le0$ and $Z_1(12),Z_2(12)<0$ with $d_1,d_2<0$ now suffice for **every** pair of real values $d_0,d_3$ by the three complementary results above.

Use the same coefficient homotopy as for (8), ending at the critical values. For this paragraph denote by $(U,X,Y,V)$ the four scaled **odds** in row order $0,1,2,3$, so the actual odds are these numbers divided by $A$. Write $x=(U,X,Y,V)$ and $M=\max_i x_i$. Multiply each alternating equality (1) by $A$. Its exact left side is (8) plus
\[
 E_i=-\frac{J_i x_j^2}{A+x_j}
      -h_i x_j\left(\frac{x_k+x_l}{A}+\frac{x_kx_l}{A^2}\right).       \tag{10}
\]
In particular $E_i=o(x_j)$ uniformly whenever $M/A\to0$, where the estimate means an upper bound on absolute value by $o(1)x_j$ also at $x_j=0$.

There is a fixed $\delta>0$ such that for every large $A$ these equations have odd degree modulo two on
\[
 x_i>0,\qquad \delta<M<A^{2/3}.
\]
Here the root count is for the *active equalities*, before imposing the four quiet inequalities. Near zero, uniformly on the coefficient path, invertibility of $G$ and the uniform quadratic error exclude all nonzero roots in a fixed small ball. For bounded $M\ge\delta$, nonzero limiting roots on a coordinate face are impossible by the finite-boundary argument above. For unbounded $M\le A^{2/3}$ rows 1 and 2 have
\[
 \begin{aligned}
 (G_{12}+d_1 V)Y&=(-G_{10}+o(1))U+(-G_{13})V,\\
 (G_{21}+d_2 U)X&=(-G_{20})U+(-G_{23}+o(1))V.
 \end{aligned}
\]
If $U=V=0$, the same two equations force $X=Y=0$. Otherwise $X,Y>0$ and $U<a,V<b$, with $a,b$ varying continuously on the path. In rows 0 and 3 the small relative errors in (10) preserve comparability of divergent $X,Y$, just as in (8). Hence $U\to a$, $V\to b$ at the limiting path point, and taking the ratio in those low rows again forces the unique critical parameter at the end of the path, with $X/Y\to k$. This also excludes all coordinate faces in the unbounded regime. The two high rows moreover give $(V-b)Y=O(1)$ and $(U-a)X=O(1)$.

To exclude the outer boundary $M=A^{2/3}$, denote by $C_s,D_s$ the actual coefficients at the moving parameter. Add $D_s/g$ times row 0 to row 3. The $X$ terms cancel and the bounded low-stock errors just proved give
\[
 0=(D_s C_s/g-f)Y+O(1)+(D_s/g)E_0+E_3 .
\]
On any putative escaping subsequence the homotopy approaches its final parameter and $C_s,D_s$ are positive with $C_sD_s\le gf$. Because $J_0,J_3\ge0$ and $h_0,h_3>0$, each of $E_0,E_3$ is at most $-c_1XY/A$ there for a fixed $c_1>0$. This dominates the bounded terms at $M=A^{2/3}$. Thus all boundary faces are free of zeros throughout the homotopy for every sufficiently large $A$. At the regular anchor it has no unbounded zeros with $M\le A^{2/3}$ even along $A\to\infty$, since the anchor has negative $C,D$. Uniform convergence on the bounded anchor box and its odd mod-two degree therefore give odd degree on the entire expanding region. Homotopy invariance proves the assertion at the critical target.

The positive roots of the limiting field (8) at that target form a finite set. Indeed set $t=x_0x_1/(x_2x_3)$ and $v(t)=-G^{-1}(d_0,d_1,td_2,td_3)^{\mathsf T}$. Each solution corresponds to $t>0$ with $v(t)\gg0$ and $v_0(t)v_1(t)-t v_2(t)v_3(t)=0$, and then $x=v(t)/(v_2(t)v_3(t))$. This polynomial has degree at most three. If it were identically zero and there were a positive root, the set $t>0$ with $v(t)\gg0$ would be a nonempty open interval, since the four coordinates are affine. At either endpoint its physical $x$ must become unbounded. Otherwise a subsequence would limit to a nonzero positive solution by the finite-boundary and origin exclusions. Its ratio would give a positive finite endpoint still in the open interval, impossible. Yet at either infinity the unique escaping ratio is $ak/b$, since $U\to a,V\to b$ and $X/Y\to k$ for roots of (8) by its preceding boundary analysis. The two distinct interval endpoints cannot both equal $ak/b$. This proves finiteness, including possible multiple roots.

Now take a fixed bounded positive box whose interior contains all these roots and whose closure lies in the region $M>\delta$ (the origin cutoff can be decreased if necessary, since the root set is finite). If there are no such roots its local degree is zero on any small bounded positive region without roots. If the limiting degree modulo two on the bounded box is nonzero, its stationary perturbation already gives a genuine original stationary equilibrium with no quiet comparisons. If the degree is zero, the actual alternating degree on the bounded box is also zero for sufficiently large $A$. By additivity its odd degree on the expanding region forces an actual positive alternating root outside the bounded box. Every sequence of such roots has $M\to\infty$ as $A\to\infty$, since a bounded subsequence would converge to a positive limiting root and hence eventually lie in the box. Thus $U\to a,V\to b,X/Y\to k$, $X,Y\to\infty$ and $M/A\to0$.

At such roots divide each actual quiet comparison by $Y/A$. Owner 0's quiet value tends after division to $k h_0$, while its forced offer tends to $Z_0(02)$. For owner 3 the corresponding value is $h_3$ and the offer $kZ_3(13)$. Both frequent owners have quiet assigned value tending to zero after division, and their forced offers tend to $Z_1(12)$ and $kZ_2(12)$ respectively. Every other quiet offer term vanishes under the same division because $U,V$ are bounded and $X,Y$ diverge while $M/A\to0$. The strict inequalities (9) verify the actual guards. Repetition gives the original proper period-two equilibrium by (1). The proof establishes actual original equilibria on each sufficiently late table rather than an equilibrium of the limiting quadratic field alone.

## All strictly signed crossed-pair directions

There is a raywise conclusion with **every** sign pattern of the four passive prices. Retain the printed W9 signs, the hard magnitude hypothesis, and the scheduled crossed pairs $01,23$. Prescribe $J_i\ge0$ for all four owners. Suppose each of the eight other pair awards to a participating owner is strictly negative. All sixteen triple awards, all eight unpriced passive pair entries and all four grand entries can be chosen arbitrarily before taking the price scale large. Equivalently, among the 44 higher entries four are the prices $B_i=A d_i$, four are the scheduled $J_i$, eight have the displayed strict negative signs and **the other 28 entries are unrestricted**. Then for every $d\in(\mathbb R\setminus\{0\})^4$, every sufficiently large $A$ admits a stationary or a two-date exact original equilibrium. The threshold may depend on the direction and on all the fixed entries. The argument does not give a common exterior threshold as some normalized slopes approach zero. The raw four-guard conditions for the actual chosen orientation remain sharper on each individual returning branch.

If $d_2,d_3>0$, let owners 0 and 1 quit surely and let the others wait. Each of the two participants prefers its nonnegative pair reward to its negative partner singleton. Each quiet owner obtains a positive diverging passive reward by Wait, while its fixed joining offer is bounded. The sure two-owner equilibrium is physical under every unilateral replacement. The same argument with the pairs reversed handles $d_0,d_1>0$. Otherwise each scheduled pair has a member with negative slope. If one positive-mate pair ($12$ or $03$) consists of two such owners, use them as the frequent owners in the preceding degree and period constructions, relabeling the two phases if necessary. Their own positive singleton comparisons against one another and strictly negative slopes are exactly the already treated orientation. The eight strict raw pair caps imply all four quiet guard inequalities on every regular or critical alternating branch.

In the remaining case each scheduled pair has just one negative slope and just one positive slope. The two negative-slope owners cannot be positive mates. Therefore they see each other's singleton negatively, as do the two positive-slope owners. Relabel within the two scheduled phases so that the positive-slope owners are $1,2$ and the negative-slope owners are $0,3$. The positive singleton mate pairs in this display are now $02,13$. Thus $d_1,d_2>0>d_0,d_3$ and $G_{12},G_{21}<0$. The same definitions $a=-G_{21}/d_2$, $b=-G_{12}/d_1$ make both strictly positive. The four limiting equations (3), their two nonzero pivots in $b,a$, the determinant (4), and the scalar proof of the interior cone (5) did not require the signs of $G_{12},G_{21}$ beyond these properties. The quiet guard proof likewise applies to these new labels.

We detail the changes needed for the stationary degree and its continuation through equality. Begin with the negative slopes $d_0,d_3$ and $d_1=d_2=0$. The positive odd-degree anchor follows exactly as above by using the positive inverse columns 0 and 3 in place of 1 and 2. First vary the two negative slopes through negative values with the positive slopes still zero, to permit a regular starting ratio. With those negative slopes fixed at the targets, set the positive slopes equal to $t d_1,t d_2$ for $0\le t\le1$. At $t>0$ the two rare limits would be $a/t,b/t$, and
\[
 C_t=G_{02}+d_0 b/t,\qquad D_t=G_{31}+d_3 a/t
\]
increase from negative infinity toward $C,D$. Subject to (7) the path never reaches a positive pair with $C_tD_t=G_{01}G_{32}$. At a critical target this equality occurs just at the endpoint. The strict interior $C,D>0,\ CD>G_{01}G_{32}$ has already been handled by its direct period equations.

In both the limiting stationary field and the genuine scaled period equations (10) with $M\le A^{2/3}$, finite nonzero boundary and origin contacts remain excluded. A missing positive mate still kills both the positive singleton term and the quadratic term in its mate's equation because the positive mates lie in distinct scheduled phases. Consider unbounded nonnegative roots, normalizing by $M=\max x_i$ and extracting a convergent normalized vector and parameter. Since the slopes for rows 0 and 3 are bounded away from zero along the whole path, their two equations give $x_2x_3,x_0x_1=O(M)$. The errors (10), if present, are $o(M)$. At most one normalized component in each phase can be positive.

There must also be one positive normalized component in **each** phase. If the only one were 1, row 0 would have the negative term $G_{01}x_1$ of order $M$ and its quadratic term has negative sign too. The other terms are $o(M)$. Dominance by 2 alone is excluded by row 3. If instead only 0 were comparable to $M$, its own row forces $x_2x_3=o(M)$ since all its singleton terms are $o(M)$ and its slope is bounded away from zero. Then row 1 cannot balance $G_{10}x_0$ of order $M$. Dominance by 3 alone is excluded by the same argument interchanging the phases. This reasoning applies on the anchor segment as well as the increasing positive slopes.

Let $i,k$ be the two positive normalized owners in different phases. Both other coordinates are bounded by the product bounds. Dividing the two frequent owners' equations by the opposite frequent coordinate gives $G_{ik}+d_i x_l\to0$, $G_{ki}+d_k x_j\to0$, where $j,l$ are their respective rare partners and the slopes here are the moving coefficients. Both singleton entries are nonzero, so both limiting slopes must be nonzero and opposite in sign to their respective singleton. A positive mate pair would require two negative slopes. Neither positive mate pair $02,13$ has this property. The negative pair $03$ would require two positive slopes but both are negative. Thus the only possible frequent owners are $1,2$, at a parameter $t>0$. Necessarily $x_0\to a/t$, $x_3\to b/t$. The two other rows then force exactly $C_t,D_t>0$ and $C_tD_t=G_{01}G_{32}$ as before. This proves compact trapping for the stationary result (7), with no condition on any of the other forty rewards in this orientation either.

At a critical endpoint the two frequent equations give $(V-b/t)Y=O(1)$ and $(U-a/t)X=O(1)$, since the rare coordinates are bounded. Since $t$ tends to one along any unbounded sequence, division by either moving positive slope is bounded. Combining the low rows on the cutoff $M=A^{2/3}$ yields the same nonpositive coefficient of $Y$, bounded rail terms, and the negative term of magnitude at least a constant times $XY/A$ from (10). Thus the expanding degree, the uniqueness of any escaping ratio, the polynomial argument for finiteness of the bounded stationary roots and the four strict quiet comparisons all apply on the new orientation. In particular, on this critical complementary branch it suffices to assume the two rare owners' scheduled awards are nonnegative, the four actual quiet comparisons (9) hold, and every other entry is fixed. Combining the cases proves the claimed four-price result for every strictly signed ray. No conclusion for arbitrary completions of W9 is implied.

## Two increasing passive receipts with unrestricted off-phase rewards

There is a separate large-price conclusion on the positive side that needs no off-phase joining guards. Fix either of the two scheduled pairs \(j,k\) on W9, with \(G_{jk},G_{kj}<0\). Let both outsiders' passive rewards at this pair tend to positive infinity, at arbitrary relative speeds. The only hypothesis on the two participating awards \(J_j=Z_j(jk),J_k=Z_k(jk)\) is
\[
 (J_j-G_{jk})(J_k-G_{kj})\ge0
\]
where equality includes either owner's indifference. Every other higher reward may be any fixed finite number. Rewards on coalitions containing both outside owners may even vary arbitrarily, since none is reached under any unilateral deviation from the constructed profile.

If both participating awards are at least their corresponding rival singleton receipts, have both owners quit with probability one. Each prefers joining to refusing alone, and each outsider's certain passive receipt eventually exceeds its fixed participating triple offer. Otherwise both participating awards are at most their rival singleton receipts. Give \(k\) the stationary hazard \(q_k=G_{jk}/J_j\) and \(j\) the hazard \(q_j=G_{kj}/J_k\). Both denominators are strictly negative and both probabilities lie in \((0,1]\). The forced offer of \(j\) is \(q_k J_j=G_{jk}\); its Wait receipt at continuation \(G_{jk}\) is also \(G_{jk}\). The symmetric identity holds for \(k\). Each outsider \(i\) receives
\[
 \frac{q_j(1-q_k)G_{ij}+q_k(1-q_j)G_{ik}
                  +q_jq_k Z_i(jk)}{q_j+q_k-q_jq_k},
\]
which tends to positive infinity. Its immediate forced offer, a probability average of its own singleton, two fixed participant-pair rewards and one participant-triple reward, stays bounded. Thus both outsiders prefer waiting for all sufficiently large prices. After any unilateral replacement at least one of the two active owners retains a fixed positive hazard, giving uniform geometric absorption and an original uniform equilibrium. Individual equality in the product condition with the other difference of either sign fits one of these two cases.

In particular on any strictly positive ray of all four crossed passive rewards, every other higher reward is unrestricted except for the two simultaneous sign tests just described: the only tables left by this particular stationary construction have *both* scheduled pairs strictly straddling their two respective singleton comparisons. This conclusion works at every hard W9 magnitude and independently of the other two prices' behavior.

Part of that straddling case has an automatic strict product inequality. Call a participant weak here if \(J_i<G_{ij}\) against its scheduled partner. Suppose the two weak owners, one from each scheduled pair, see one another's singleton **negatively**. Relabel them as frequent \(1,2\), and their two partners as \(0,3\). Then \(h_0,h_3>0\) although \(J_0,J_3\) may themselves be negative. The positive mates are now \(02,13\). On a strictly positive four-price direction set \(a=-G_{21}/d_2>0,\ b=-G_{12}/d_1>0\) as in the other orientation. At a hard magnitude take \(x\gg0\) with \(Gx\gg0\). Row 0 gives \(G_{02}x_2>(-G_{01})x_1\), and row 3 gives \(G_{31}x_1>(-G_{32})x_2\). Multiplication yields
\[
 (G_{02}+d_0b)(G_{31}+d_3a)>G_{02}G_{31}>G_{01}G_{32}.
\]
Both factors are positive. The interior period proof (3)–(6) therefore applies on **every positive direction in this straddling case**, without any further price-ratio or joining-price-magnitude restriction. The four quiet guards (6) suffice; for example, it is enough that \(Z_0(02),Z_3(13)\le0\) and \(Z_1(12),Z_2(12)<0\) in these labels. The other 32 fixed entries can be arbitrary. The case in which the two weak owners are positive mates, and failure of the four actual waiting tests, remain separate.
