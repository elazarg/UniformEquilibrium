# A stationary test inside the balanced W21 price region

Use the printed W21 singleton matrix in role order $(u,v,a,b)=(1,0,2,3)$ with magnitude tuple $(m,n,c,d,e,f,k_b,l,g,h,i,j)=(1,1,1,2,2,1,2,1,1,1,1,2)$. Use passive $N$ and participating $L$ on the [six-price template](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md). Take $N\to\infty$ and
\[
 K/N^2\to k>0,\qquad (L,R_u,R_v,R_b)/N^3\to(\lambda,u,v,b)\in(0,\infty)^4 .
\]
The symbols $u,v,b$ denote price coefficients in the equations below. There is a proper original stationary equilibrium for all sufficiently late games whenever
\[
             u,v,b\le 1/10,\qquad k-\lambda/2\ge3 .
\]
The more general sufficient test below is semialgebraic in all five limit coefficients. The simple rectangular bounds already include a point where the two [balanced dynamic returns](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#the-balanced-two-date-return-and-compact-scaled-prices), all sure openings, and every three-first-quitter approximation fail.

## The scalar cut

For $0<t<3/4$ and $0\le z\le2$, set $r=t^3$. Solve for $X\ge0$ and $Y>0$ by
\[
 X+v r z(X+z+1)X=2-z,\qquad
 (1-t)Y+u r z(Y+z+1)Y=1+2z.
\]
Each left side increases strictly on its positive half-axis, with derivative at least $1$ or $1-t$, respectively. This gives unique smooth roots, including $X=0$ at $z=2$. Define
\[
 B(t,z)=-2X+Y+z-brz(X+Y+z)XY,\qquad
 A(t,z)=X+Y-2-(k-\lambda t)t^2(X+Y+1)XY .
\]
It suffices to have some $0<t_h<3/4$ for which $A(t_h,z)<0$ at every $z$ with $B(t_h,z)=0$. This is a quantified polynomial test on the five limiting prices, since $X,Y$ are specified by their two polynomial equations and signs.

Indeed, take stationary odds $N^{-1}(tX,tY,tz,t)$. The exact $v,u$ indifference equations, divided by $t/N$ after clearing the respective rival blank probabilities, converge in first derivatives on the compact parameter rectangle to the two displayed equations. This follows from $N h_i\to t\sum_{j\ne i} w_j$ at bounded $w=(X,Y,z,1)$, where $h_i$ is the rival exit probability. The passive marked pair contributes $tY$ to the $u$ field, while its grand contributes $-u r z(Y+z+1)Y$. The $v$ grand contributes $-v r z(X+z+1)X$. The regular roots therefore continue to the exact $u,v$ rows uniformly on any closed positive $t$ interval ending at $t_h$. The exact $v$ equation has right side $2-z$ and strictly positive $X$ coefficient, so these continued roots are physical up to the $X=0$ face at $z=2$. In the remaining two comparisons the uniform limits are exactly $B,A$, including the participating negative grand $-L$ of the entrant.

At $z=0$ the limiting roots are $X=2$, $Y=1/(1-t)$, so $B<0$. At $z=2$, $B=Y+2>0$. As $t\downarrow0$ the fields give $X=2-z$, $Y=1+2z$, $B=5z-3$. At this unique $B$ zero, $A=1+z>0$. Choose $0<t_l<t_h$ giving the strict positive $A$ sign at every low-slice $B$ zero. By compact convergence all these face signs and the top negative sign remain valid on the actual payoff tables for all sufficiently large $N$. In the closed $[t_l,t_h]\times[0,2]$ rectangle the exact $u,v$ solutions can be selected semialgebraically: they are the unique roots near the compact graphs of the indicated rational quadratic branches. The continued $B=0$ set has finitely many compact connected components. Its section degrees sum to one on every $t$ slice, since the left and right signs are opposite. Isolating the components and using compactness and homotopy invariance makes each component's section degree constant, so one component meets both horizontal slices. The actual $a$ comparison has a zero on it by the opposite strict signs. Thus all four proper odds are positive at an actual stationary product satisfying the original indifferences. Repeating that product gives geometric rival absorption even after any single replacement, and therefore the original signed fixed-target uniform payoff.

## A box and a rank-four calibration

Take $t_h=1/2$ and $u,v,b\le1/10$. Over $0\le z\le2$ one has $X\le2-z$ and $Y\le2(1+2z)\le10$. If $z\ge1$ then $X\le1$ and $X+Y+z\le13$, so the coefficient $1-brz(X+Y+z)X$ of $Y$ in the $b$ comparison is at least $27/40$. The $u$ equality gives $Y\ge3/(1/2+26/80)=40/11$. This makes $B\ge-2+1+(27/40)(40/11)>0$. Thus every top $B$ zero has $z<1$. There $Y\le6$, and the two equations show
\[
 X\ge 1/(1+4/80)=20/21,qquad
 Y\ge 1/(1/2+8/80)=5/3 .
\]
Hence $(k-\lambda/2)t_h^2XY\ge25/21>1$, giving the required negative $A$. The proof works under perturbations of the five scaled coefficients at every strict test.

Choose in particular
\[
 (k,\lambda,u,v,b)=(6,1/10,1/200,9/100,2/25).
\]
At these positive limits the original two-sure comparison fails since $k>\lambda$. The stationary triple fails since $k>8/63+3\lambda/4$. Thus the complete [three-identity theorem](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#exact-three-identity-test-for-every-participating-withdrawal) assigns rank four. For the remaining sure tests, in any strictly positive scaled limit with $k>\lambda$ the failed sole-$v$ and sole-$b$ inequalities respectively have strict signs when
\[
 u<(2b-v)(k/\lambda-1),\qquad b+2u<v/2+\lambda/2 .
\]
For the first, write $N x_s\to u/[b(1-\lambda/k)]$, $N z_s\to k/\lambda$, $N s_s\to0$ at the sole-$v$ candidate, by its exact equations. More directly $x_s s_s=1/R_b$, $K=1/x_s+Lz_s$, $1=(N-R_u s_s)z_s$ give $x_s\ge R_u/(NR_b)\gtrsim N^{-1}$, so the remaining limits follow. Its signed comparison times $N$ has the sign of $u-(2b-v)(k/\lambda-1)$. At sole $b$ the positive root of $x_b^2+NCx_b=R_u C E$ with $C=2/L,E=2/R_v$ satisfies $N^3 x_b^2\to4u/(\lambda v)$. Multiplying $2x_b^2-C-E+R_bCE$ by $N^3\lambda v/4$ gives $b+2u-v/2-\lambda/2$. Both strict failure inequalities hold at the displayed numbers.

For the [full and $uv$ dates of (26)](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#the-balanced-two-date-return-and-compact-scaled-prices) one has $w=v/(3u/4)=24$. The unique nonnegative root $D$ of $(3/4+D)(6-3/40-D/10)=(2/21)(1+24D)$ exceeds one, since the left-minus-right concave quadratic is positive at zero and one. Its quiet-$a$ inequality would need $(3/4)(6-3/40-D/10)>6(24)D^2$, which strictly fails. At the full and $uva$ return, the limiting quiet-$b$ requirement is $v\le\lambda q$, where $q=(v+u/(k/\lambda-1))/(2b)$. Here $q<1$ and $v>\lambda q$. Both dynamic price tests therefore fail with strict slack at this stationary example. This comparison concerns the two stated constructions; the stationary product does not determine whether different nonstationary periods also work.

## A finite stationary test with an entirely arbitrary entrant row

Fix any hard W21 singleton magnitude in the same role order. Write its four rows in that order as
\[
 (0,-m,e,c),\quad(-n,0,-f,d),\quad(h,i,0,-j),\quad(-\kappa,l,g,0)
\]
with all named constants strictly positive. Set $\alpha=d/n$, $\beta=\kappa\alpha/l$, $T=m-c/\beta$, $Z=d/f$, and $Y_b=(c+eZ)/(m-T)$. Hardness gives $T>0$ and the positive $a$ column of $G^{-1}$ by the [singleton cofactor theorem](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#a-positive-axis-throughout-all-six-entry-sign-chambers). Use the following actual higher rewards:

* All eleven entries of $a$ are arbitrary real numbers.
* Set $Z_u(vb)=N>0$, $Z_u(I)=R_u\ge0$, and all other higher entries of $u$ to zero.
* In row $v$, among higher exits containing $a$, take every passive receipt nonpositive and every joining receipt nonnegative, independently and without magnitude bounds. All other higher entries of $v$ vanish.
* In row $b$, among higher exits containing $a$, take every passive receipt nonnegative and every joining receipt nonpositive except for the grand, which can be any real number at most $R_b$ with $R_b\ge0$. All other higher entries of $b$ vanish.

Put $C=\kappa f/n+le/(m-T)+g$. A sufficient finite-price condition is
\[
 (T/N)^3\left[
   \frac{l}{m-T} R_u (Y_b+Z+1)Y_b
   +R_b(Y_b+\max(\alpha,Z))\alpha Y_b
 \right]<C.                                                    \tag{1}
\]
Every such original game has a proper stationary equilibrium on either $uvb$ or all four owners. This gives both $L$ placements of the original six-price family at **every** $K,L,N,R_v>0$ whenever (1) holds, and also allows the whole entrant row independently. On the printed matrix the test becomes $1840R_u+880R_b<(704/27)N^3$.

For the proof use actual odds $(wX,wY,wz,w)$ with $w=t/N$, $0<t\le T$, $0\le z\le Z$. Write $H_i$ for the probability that some rival quits on one date. Multiply each stationary waiting comparison by the reciprocal of its rival blank probability and divide by $w$. In this normalization its passive terms use the corresponding products of rival odds and its forced terms enter with factor $-H_i$. In particular the $v$ equality has the form
\[
 nX+D(X,z,t)=d-fz .
\]
Here $D$ is nonnegative, vanishes at $z=0$, and is nondecreasing in both $X$ and $z$. Indeed each of the adverse passive entries contributes a positive multiple of a monomial of the rival odds; each adverse joining entry contributes such a monomial times the nondecreasing $H_v$. All contain the factor $z$. At fixed $t$, there is therefore a unique endpoint $0<Z(t)\le Z$ determined by $D(0,Z(t),t)=d-fZ(t)$. It is continuous in $t$. For $0\le z\le Z(t)$ the equality gives a unique continuous $0\le X\le\alpha-fz/n$, positive except at $Z(t)$. The exact $u$ equality likewise determines the unique positive $Y$ by
\[
 (m-t)Y+R_u w^2 H_uYz=c+ez.                                   \tag{2}
\]
It gives $Y\le Y_b$ everywhere because $t\le T<m$.

The actual normalized $b$ field satisfies
\[
 B\ge-\kappa X+lY+gz-R_bw^2H_bXYz .
\]
At $z=0$ it equals $-\kappa\alpha+lc/(m-t)$, negative for $t<T$ and zero at $T$. At $z=Z(t)$ it is positive since $X=0$ and the other $b$ additions are favorable. On the $t=T$ face substitute (2) and $X\le\alpha-fz/n$. The constant terms cancel, and $H_u\le w(Y+z+1)$, $H_b\le w(X+Y+z)$ by the union bound on the three physical hazards. Here $X+z\le\max(\alpha,Z)$ by the affine bound on $X$. Thus $B/z$ for $z>0$ is at least $C$ minus the left side of (1). The unique zero on this face is the stationary child triple $(w\alpha,w\beta,0,w)$.

At $t\downarrow0$, for each fixed game all higher terms divided by $w$ vanish uniformly over the bounded controls, and $Z(t)\to Z$. The normalized $B$ on this face becomes the linear function $-\kappa(d-fz)/n+l(c+ez)/m+gz$ with a unique zero strictly inside $(0,Z)$. The resulting vector $(X,Y,z,1)$ is exactly the positive $G^{-1}e_a$ direction normalized at $b$. Consequently the normalized comparison of $a$ is strictly positive there, for every fixed choice of its eleven higher entries. Take a positive low slice with the same strict sign at every $B$ zero. If $a$ passes at the final child triple, that triple suffices. Otherwise choose $t_h<T$ sufficiently close to $T$ that $a$ is strictly negative at every zero on the high slice. Compactness gives this because the final face has the sole child zero. Rescale $z$ by $Z(t)$ and apply the section-degree argument of the scalar cut to the exact physical $B$ between these two slices. The connected component meeting both faces contains an actual zero of $a$'s field. Its four odds are positive and finite. Each of the two conclusions has at least three active owners, so the exact stationary comparisons apply to every stopping strategy and give the original uniform payoff for signed own levels.

### A second finite bound with three optional favorable receipts

The same conclusion holds under the alternative inequality
\[
 (T/N)^2\,[l\beta R_u+\alpha(c+eZ)R_b]\le le.                 \tag{3}
\]
Under (3) the three additional entries $Z_u(ab)\ge0$, $Z_u(ua)\le0$ and $Z_u(uab)\le0$ may be set independently without magnitude bounds. At the printed magnitude this gives $4R_u+10R_b\le (32/9)N^2$, including arbitrarily small positive $N$.

Indeed the right side of (2) now gains a nonnegative term of the form $p(z,t)+q(z,t)H_u$, with $p,q$ independent of $Y$ and vanishing at $z=0$. Divide the equality by $Y$. For fixed $w,z$ the function $H_u=1-c_1/(1+wY)$ with $0<c_1\le1$ has $H_u/Y$ nonincreasing for $Y>0$, since $Y H_u'-H_u=c_1(1+2wY)/(1+wY)^2-1\le0$. The divided right side decreases strictly from infinity to zero, while the divided left side is nondecreasing and bounded below by $m-t>0$. This still gives a unique continuous finite solution. It is uniformly bounded for each fixed table on this compact parameter set, and as $t\downarrow0$ the three new terms vanish uniformly since each has a higher passive monomial or the extra factor $H_u$ for a joining monomial.

At $t=T$ one now has $Y\ge (c+ez)/(m-T+R_u w^2z)$ from $H_u\le1$. The coefficient $l-R_bw^2\alpha z$ is strictly positive by (3), because $c>0$. Consequently
\[
 B\ge -\kappa(\alpha-fz/n)+gz+
       (l-R_bw^2\alpha z)\frac{c+ez}{m-T+R_u w^2z}.
\]
Subtract $lc/(m-T)=\kappa\alpha$ from the last term. Its difference has numerator
$z[le-w^2l\beta R_u-w^2R_b\alpha(c+ez)]$, over $m-T+R_u w^2z$, and hence is nonnegative by (3). The additional strictly positive $(\kappa f/n+g)z$ again gives the unique endpoint zero. The preceding argument applies to the full entrant row and all seven adverse $v$ coordinates and the stated favorable $b$ coordinates. Conditions (1) and (3) specify sufficient strata in the original payoff table. General dense W21 remains open.

## A participating withdrawal at every finite price scale

Keep the same hard singleton magnitudes, arbitrary entrant row and sign ranges for $v,b$. Replace the positive passive $Z_u(vb)$ by the negative joining receipt $Z_u(uvb)=-N$ with $N>0$. In row $u$ also allow a grand $P\le R_u$ for $R_u\ge0$, with all its remaining higher entries zero. Its grand can thus be arbitrarily negative. Use the constants from the preceding section. Define the positive number $W$ by
\[
              NW^2/[2(1+W)]=T .
\]
A sufficient condition on the two upper bounds is
\[
 R_u W Z\le N/2,\qquad
 R_b W^2\alpha Y_b\min\{1, W[Y_b+\max(\alpha,Z)]\}<C.        \tag{4}
\]
Every such game has a stationary equilibrium on $uvb$ or on all four owners. In particular the finite-price argument reaches all four $N,L$ placements at the indicated fixed role order. It leaves $K,L,R_v$ unrestricted on each positive six-position template, and works for arbitrary signed values of all eleven entrant entries simultaneously. At large $N$, positive constants depending only on $G$ suffice in $R_u,R_b\le c_G N^{3/2}$. At $0<N\le1$ the bounds $R_u,R_b\le c'_G N^2$ suffice. These follow from the positive solution of the defining quadratic for $W$.

Write the four odds as $(wX,wY,wz,w)$ again. Prescribe $s\in[0,T]$ and $z\in[0,Z]$, and set $Y=(c+ez)/(m-s)>0$. For the $u$ comparison the probability of a rival exit is
\[
 H_u(w)=1-[(1+wY)(1+wz)(1+w)]^{-1}.
\]
Choose $w\in[0,W]$ as the unique solution of
\[
                      wH_u(w)(N-Pwz)=s .
\]
For positive $w$ the left side increases strictly throughout this interval. Its derivative is $(N-2Pwz)H_u+w(N-Pwz)H_u'$, positive by (4), also when $P$ is negative. Its upper value is at least $NW^2/[2(1+W)]=T$ because $H_u(W)\ge W/(1+W)$. Thus $w$ is continuous in $(s,z)$, positive for $s>0$, and zero for $s=0$. After multiplying the native field by the inverse rival blank probability and dividing by $w$, the $u$ equality is $c+ez-mY+wH_u(N-Pwz)Y=0$, exactly enforced by this choice.

The normalized $v$ equality is still $nX+D(X,z,w)=d-fz$, with nonnegative $D$ nondecreasing in $X$ for fixed $(z,w)$. If $D(0,z,w)>d-fz$, put $X=0$ at that trial; otherwise take the unique nonnegative root. This gives a continuous function. At every trial with $X=0$ the actual normalized $b$ field is strictly positive, since its only potentially unfavorable higher term contains $X$. Every $B$ zero therefore has an actual $v$ indifference with $X>0$. On the $z=0$ side again $X=\alpha$ and $B=-\kappa\alpha+lc/(m-s)$. At $z=Z$ one has $X=0$ and $B>0$. For $s=T$ at $X>0$, use $X\le\alpha-fz/n$ and the exact $Y=(c+ez)/(m-T)$ in the lower bound on $B$. The result is
\[
 B/z\ge C-R_bW^2\alpha Y_b\min\{1,W[Y_b+\max(\alpha,Z)]\}>0
\]
for $z>0$. Thus its only top zero is the physical $z=0$ child triple. At $s=0$ normalize the fields by continuous extension in $w$; the adverse higher terms vanish uniformly as $w\to0$. The unique low-face $B$ zero is the same strictly positive $G^{-1}e_a$ direction. Every fixed entrant row gives strictly positive normalized field there. If it passes at the top child, use that stationary row. Otherwise take closely adjacent strict low and high slices and continue the genuine $B$ zeros between them as before. This gives all four stationary comparisons at positive finite odds, with the same signed uniform conclusion.

## Twenty-one one-sided receipts and the whole entrant row

For the same hard singleton magnitude fix either implementation of a single withdrawal $N>0$ in row $u$. All other higher entries involving only $u,v,b$, in those three rows, vanish. Now the 21 higher entries in those rows at coalitions containing $a$ obey the following conditions:

* In $v$ take all passive entries nonpositive and all joining entries nonnegative, including the grand $V>0$.
* In $u,b$ take all passive entries nonnegative and all joining entries nonpositive, except that their grand entries can take any real values with respective upper bounds $U,B\ge0$.

Again all eleven higher entries of $a$ are independently arbitrary. With $Y_*=Y_b+1$, $M=\max(1,Y_*)$, $D_0=2\kappa/l$, impose
\[
 \frac{B}{V}<
   \min\!\left\{\frac{l}{2dM},\frac{\kappa}{nY_*M}\right\},
 \qquad
 \frac{U}{V}<\frac{c}{2dD_0\max(1,D_0)}.                    \tag{5}
\]
There is an original stationary equilibrium on $uvb$ or all four owners. The 21 one-sided positions, the entrant's 11 free positions and $N$ give 33 varying coordinates among the 44. There is no absolute scale restriction at all. For each fixed admissible choice of the 33 higher entries in the **three nonentrant rows**, the same disjunction holds under all sufficiently small perturbations of those 33 entries, uniformly over the entire entrant row. In particular this also gives open sets of dense original payoff tables.

Use the three independent parameters $(w,z,Y)$, giving odds $(wX,wY,wz,w)$ as before. Let $0\le z\le Z+1$, $0\le Y\le Y_*$, and bound $0\le w\le W_1$ with $W_1$ chosen below. Project $X$ onto its unique positive $v$ root or zero as in the preceding proof, continuously in these parameters. On the positive branch
\[
       X\le\alpha-fz/n,qquad
       nX+Vw^2 H_v Xz\le d-fz .
\]
All higher entries of $v$ used here involve $a$, so $X=\alpha$ when $z=0$. Write $B_0,E$ for the actual $b,u$ comparisons multiplied by the inverse rival blank probabilities and divided by $w$, extended continuously to zero. With $\Theta=1$ for passive $N$ and $\Theta=H_u$ for participating $N$, the favorable signs give
\[
 B_0\ge-\kappa X+lY+gz-Bw^2H_bXYz,\qquad
 E\ge c+ez+(Nw\Theta-m)Y-Uw^2H_uYz .                        \tag{6}
\]
These formulas omit only terms of nonnegative sign. At any $B_0$ zero with $w>0$, one has $X>0$: on the projected zero branch $B_0\ge lY+gz>0$ since that branch can occur only for $z>0$.

The hazard bounds $H_b/H_v\le M$ and $H_u/H_v\le\max(1,Y/X)$ follow by retaining the common two rivals and comparing the replaced rival odds. For odds multiplied by $p\ge1$ the corresponding one-rival hazard is at most multiplied by $p$, and including any common independent hazards preserves the inequality. In particular $Bw^2H_bXYz\le d(B/V)MY$, so $B_0=0$ implies $Y/X\le D_0$ by (5) and (6). At such a zero also
\[
 Uw^2H_uYz\le d(U/V)D_0\max(1,D_0)<c/2 .
\]
Take $W_1$ so large that $N W_1^2/(1+W_1)>m$. Then $E>0$ at every $B_0$ zero on $w=W_1$ by (6), since $\Theta\ge w/(1+w)$.

At $Y=Y_*$ the $v$ grand can pay the entire $b$ grand in (6): $B H_bY<(\kappa/n)VH_v$ by (5). Substituting the $v$ upper bound gives $B_0\ge -\kappa\alpha+lY_*+(g+\kappa f/n)z>0$ at every positive $X$, and the projected part also has $B_0>0$. At $Y=0$ one has $E\ge c>0$. At $z=Z+1$ one has $X=0$ and $B_0>0$. At $z=0$ all the marked higher entries of the three rows vanish except for the original withdrawal, and
\[
 B_0=-\kappa\alpha+lY,\qquad E=c-mY+Nw\Theta Y .
\]
Their simultaneous zero is the unique child triple $Y=\beta$, $Nw\Theta=T$ at a strictly interior $w$. It is simple in $(Y,w)$ even for participating $N$, because $wH_u(w)$ increases strictly.

On the bottom $w=0$ all higher terms vanish. The two affine equations $B_0=E=0$ have the unique normalized positive $G^{-1}e_a$ solution, interior in $(z,Y)$, with nonzero determinant since eliminating $Y=(c+ez)/m$ gives a strictly increasing affine $B_0$ with slope $\kappa f/n+le/m+g$. The joint zero set in the prism is compact semialgebraic and has finitely many components. Its component containing that bottom point must reach the unique boundary point on $z=0$. Indeed, if it missed that point it would have positive distance from every lateral face and from $w=W_1$. Isolate it by a relative open neighborhood disjoint from the other components. Its two-dimensional section degree in $(z,Y)$ is nonzero at $w=0$, by the simple zero, and zero at $W_1$, contradicting homotopy invariance. The two displayed boundary points consequently lie in the same connected set of genuine nonentrant comparisons.

At the bottom the normalized $a$ field is strictly positive. At the other endpoint $a$ may be kept quiet if its comparison passes. Otherwise it crosses zero on the component, and the boundary enumeration makes the crossing a physical four-owner proper stationary row. This proves the assertion for any fixed finite entrant row and for both placements of $N$.

For the stated perturbation conclusion, on the compact prism the normalized native fields after clearing blanks have continuous control derivatives and depend continuously on all nonentrant entries. The $v$ equation before projection has derivative in $X$ at least $n$ when expressed as $nX+D-d+fz=0$. Extend the trial interval in $X$ to $[0,\alpha+1]$, on whose upper face its sign is strictly positive. Small perturbations preserve a positive derivative and that sign, giving the unique projected $X$ continuously. At the original zero set $X>0$ everywhere, including bottom and child; compactness keeps it positive at all joint zeros for small perturbations. On $z=0$ the simple child persists by the implicit function theorem, uniquely near its old value, and compactness excludes any other joint zero on that boundary. The other lateral faces and the top $w=W_1$ remain free of simultaneous zeros by strict separation. The bottom equations are unchanged by any higher perturbation. The same degree and endpoint alternative therefore work throughout one open neighborhood in the 33 nonentrant entries, chosen without using any entrant receipt. No game with the other eleven nonentrant entries arbitrarily prescribed is asserted by this neighborhood statement. On the positive six-price templates the condition $B/V<l/(2dM)$ in particular implies $R_b<lR_v/d$, whose failed-sure reverse inequality already occurs in the sparse tests; the scope of (5) is the dense recipient-row extension. The finite regimes (1), (3), and (4) instead permit $R_v$ arbitrarily small.
