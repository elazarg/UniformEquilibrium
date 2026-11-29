# Successive full dates at a large passive W21 triple price

Fix the [benchmark W21 singleton matrix and notation](CODEX_PRICE_SIMPLEX__THREE_UNRESTRICTED_GRAND_PRICES_ON_A_WITNESS_TWENTY_ONE_RETURN.md) in role order $(u,v,a,b)=(1,0,2,3)$, with passive $N$ and passive $L$. For every fixed $0<\epsilon<1/2$ and $C>0$, the following tables have an original uniform-equilibrium payoff for all sufficiently large $K$:
\[
 0<R_u\le C K^{1/2-\epsilon},\qquad R_b,R_v>0
\]
independently, together with either of the following conditions.

- $N$ is in a neighborhood of 24 and $L>0$ is arbitrary.
- $N$ is in a neighborhood of 33 and $0<L/K\le5/2$.

The latter includes the ratio $17400/8800$ of the finite benchmark. Every table in this second range has exact minimum absorbing rank four at sufficiently large $K$. The proof permits arbitrary signed own levels. The singleton comparisons $j=1<i=9$ place this matrix outside the $j>i$ hypotheses of the [earlier competing-scale theorem](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#all-competing-price-scales-for-a-participating-grand-withdrawal). We use its main full date, quiet pair and solo correction. Successive additional full dates permit unbounded $R_u$ in the stated range.

## A small-odds row with a large passive triple receipt

Write $\lambda_K=L/K$, $\alpha=d/n=4/5$, $\beta=k\alpha/l=16/5$, and normalize the positive $G^{-1}e_a$ column as $(X_*,Y_*,z_*,1)=(195/272,215/272,113/272,1)$. At any failed sure opening $0<\Delta=R_b-lR_v/d<gL/j$ and $R_b\le C_G K^2$ by the [sure comparisons](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#an-original-four-player-return-at-quadratic-grand-prices). Also $KN>mL$. At any failure of the stationary triple test, with $\tau=(m-c/\beta)/N$ and $H=1-[(1+\alpha\tau)(1+\beta\tau)(1+\tau)]^{-1}$, one has $\lambda_K<H/\tau$. At $N=24$ this bound is $158193024/68669993<5/2$. By shrinking the neighborhood of 24, and by the separate hypothesis at 33, we may assume $0\le\lambda_K\le5/2<1+X_*+Y_*=341/136$.

On any failing sequence $K\to\infty$ pass to $N\to N_0$, $\lambda_K\to\lambda$ and further subsequences as needed. We must have $R_b/K^{3/2}$ bounded below by a positive constant along such a sequence. To see this, suppose $R_b=o(K^{3/2})$. Then also $R_v=o(K^{3/2})$ by the sure comparisons. Take stationary odds $K^{-1/2}t(s,y,z,1)$. After division by $t/\sqrt K$ and the appropriate rival blank probability, the four actual waiting comparisons converge with their first derivatives on compact positive boxes to
\[
 (G(s,y,z,1)^\top)_i\quad(i\ne a),\qquad
 (G(s,y,z,1)^\top)_a-t^2 s y(s+y+1-\lambda) .
\]
These limits follow from the stationary expansion in [the large-triple theorem](ASTRA_ORDERED_DEBT__A_THREE_OR_FOUR_PLAYER_RETURN_AT_A_WITNESS_TWENTY_ONE_TRIPLE_PRICE.md#the-stationary-comparisons). The passive $L$ term contributes exactly $\lambda_K t^2sy$. The $u,v,b$ zero comparisons determine $s=X_*,y=Y_*,z=z_*$ simply. Their Jacobian in these variables is nonsingular, since a vector annihilated by those three rows with $b$ coordinate zero would be a multiple of $G^{-1}e_a$, whose $b$ coordinate is positive. The remaining field has a positive simple root in $t$ by $1+X_*+Y_*>\lambda$ and the positive axis value. The implicit function theorem on the original parameters produces a proper full stationary row.

Thus put $b_0=R_b/K\ge c_1\sqrt K$, $r_K=b_0/K\to r\in[0,C_G]$, $\Delta/K\to\delta$, and $d_0=R_u/b_0=O(K^{-\epsilon})$. The constants may depend on the chosen failure sequence. All three independently positive grand prices and other native prices at each actual table are finite.

## The main full date

Use a full date with odds $(X/K,y,S/b_0,t)$, then a possible solo $b$ of probability $p/b_0$, then a $uv$ pair. Between that pair and the next main date we will insert finitely many additional full dates. For now the limiting effect is that of the pair with proper $u$ odds $P_0=V_0/n$ and vanishing $v$ odds; $V_0,A_0,B_0$ denote the main date's prescribed values for $v,a,b$. At the pair the limiting $a,b$ values are
\[
 A_{\rm pair}=(hP_0+A_0)/(1+P_0),\qquad
 B_{\rm pair}=(B_0-kP_0)/(1+P_0).
\]
These identities will follow before imposing the extra full dates' indifference conditions. The mate values at the pair are zero.

The main comparisons in $u,v,b$ respectively set $y=ct/(m-N_0t)$, $XS=l$ and $B_{\rm pair}=0$. Its forced offers in $v,b$ have ratio $B_0/V_0=(l/d)q_v/q_b$ with $q_v=y/(1+y)$, $q_b=t/(1+t)$. Consequently $q_v/q_b=\beta$, with simple solution $q_b=(m-c/\beta)/(N_0+m-c)$, $q_v=\beta q_b$. The root is interior at both centers since $N_0>m(\beta-1)$ there. Also $P_0=\alpha q_b$. For passive $L$ the forced offer in $a$ has limit $A_0=Xy/D_t$ where $D_t=(1+y)(1+t)$, and its waiting equality reads
\[
 [(1-\lambda t)D_t-1/(1+P_0)]A_0
   =iy-jt+hP_0/(1+P_0).
\]
The maximum upper bound on $\lambda$ for a positive left coefficient is $[1-1/(D_t(1+P_0))]/t$. It is $5967/2233>5/2$ and $46035/14744>5/2$ at $N=24,33$ respectively. The right side is strictly positive at both centers by $iy>jt$. Thus this equation gives $A_0,X,S$ positively and simply on the chosen neighborhoods. Also the actual main $u$ forced value $U_0$, divided by $d_0$, tends to $q_v q_b S>0$. All these successive equations have nonsingular derivatives.

## A finite number of additional full dates

Insert dates in backward order, nearest the next main date first. At the start the scale of its $u$ child value is $\sigma=d_0$. The actual child value divided by $\sigma$ has a smooth expression with strictly positive finite limit $w_*$. For the main date this is $q_vq_bS/(1+S/b_0)$. For a newly inserted date the formula is given below. Pass to convergent limits of the finitely many scaled coefficients and choose the number of dates in this limiting construction.

If the child itself is served directly by the pair, the actual pair odds are exactly $V_c/n,U_c/m$, computed from the child's values. In the following selection the preceding inserted dates all have vanishing hazards in the limit. Thus at the child, $(V_c,A_c,B_c)\to(V_0,A_0,B_0)$, as shown below. Its pair is strictly safe for quiet $a$ if $\lim K U_c<m(h+A_0/P_0)$. This includes $K\sigma\to0$. In this case stop the insertion. Otherwise set
\[
 \eta=\max(\sigma,1/b_0),\qquad
 \theta=\lim\frac1{K\eta},\quad d_*=\lim\frac1{b_0\eta},\quad
 w=\lim U_c/\eta .
\]
These limits exist on a subsequence, with $0\le\theta\le C_G$ since $\eta\ge1/b_0$. Either $w>0$ or $d_*=1$, as $U_c/\sigma\to w_*>0$. Try a new full date of odds
\[
 ( Z/(K\eta),\ \eta Y,\ S_m/b_0,\ \eta T).
\]
All its scaled controls will have positive finite limits. Its exact $u$ forced value has scale $\sigma'=d_0\eta^2$ with ratio
\[
 \frac{Y S_m T}{(1+\eta Y)(1+S_m/b_0)(1+\eta T)} .
\]
Its $v,a,b$ values may be introduced as auxiliary variables determined by the respective waiting formulas, then equated to their forced offers. Since $\eta\to0$, their waiting limits are $(V_0-n\theta Z,A_0+h\theta Z,B_0-k\theta Z)/(1+\theta Z)$ componentwise. In particular they are preserved when $\theta=0$. If $\theta>0$, this is the final inserted date because $K\sigma'=O(d_0/K)\to0$. The next pair then has limiting $u$ odds $(P_0-\theta Z)/(1+\theta Z)$, and its union with the inserted $u$ hazard has exactly combined limiting odds $P_0$. Thus the two displayed main child formulas apply identically in all these cases, for nearby $V_0,A_0,B_0$ as well as at their root.

On holding the main solution and the previously inserted equations fixed, the limiting genuine comparisons on the new full date are
\[
 mY=e d_* S_m+cT+w,\qquad
 (d/l)ZS_mT=V_0-n\theta Z,\qquad
 ZY=A_0+h\theta Z,\qquad ZYS_m=B_0-k\theta Z .
\]
Indeed $Kxy=ZY$, $R_bxay=Z S_mY$, and $R_bxat=ZS_mT$ exactly in these odds (here $a$ denotes the inserted $a$ odds). The passive $L$ contribution in $a$ is $\lambda_K ZY\eta T=o(1)$. The two marked terms in the $u$ comparison divided by $\eta$ are of orders $O(N\eta)$ and $O(d_0\eta)$. All the normalized exact fields are smooth functions of their bounded scaled coefficients near the limit.

Since $B_0/V_0=k/n$, division gives $T/Y=1/\beta$. The three product comparisons determine $Y=h\theta+A_0/Z$, $S_m=(B_0-k\theta Z)/(A_0+h\theta Z)$ and $T=Y/\beta$ simply. The remaining equation is
\[
 (m-c/\beta)(h\theta+A_0/Z)
 = e d_* (B_0-k\theta Z)/(A_0+h\theta Z)+w .
\]
For $\theta=0$ its right side is strictly positive, and the left side runs strictly from infinity to zero. For $\theta>0$ the failed direct-pair test means $w/\theta\ge m(h+A_0/P_0)$. At $Z=P_0/\theta$ the right side is $w$, strictly greater than the left side since $m-c/\beta<m$. At small positive $Z$ the difference is positive. After multiplication by $Z(A_0+h\theta Z)$ the difference is a polynomial of degree at most two, so some crossing is simple. In both cases this gives positive proper scaled controls and $\theta Z<P_0$.

Continue with $\sigma'$ as the new child scale. Each insertion with $\sigma\ge1/b_0$ replaces $\sigma$ by $d_0\sigma^2$, yielding successive powers $d_0^3,d_0^7,\ldots$ until a direct-pair stop or the other branch occurs. Since $d_0=O(K^{-\epsilon})$, after a bounded number depending on $\epsilon$ these powers are $o(1/K)$. An insertion with $\sigma<1/b_0$ instead gives $K\sigma'=K d_0/b_0^2=O(d_0)\to0$. This proves finite termination with a strict quiet-$a$ pair margin. Every intermediate $\theta$ was zero except possibly on the final new date.

The original variables can now be solved simultaneously. Use the auxiliary waiting values at each insertion, in backward order, before equating them to its forced offers. Their limiting values propagate unchanged up to the last insertion, whose $u$ contribution telescopes exactly with the pair as above. This leaves the nonsingular main system independent of all inserted controls. In backward order each inserted system is then nonsingular by the scalar crossing and its three reversible product equations. Its coefficient $w$ only involves the earlier solved child. These are finitely many implicit equations. The actual pair receives the exact odds $V_c/n,U_c/m$ at its final child, positive for every positive finite $R_u$. Thus the ordinary implicit function theorem, with the converging normalized prices treated as parameters, gives a physical positive root on all sufficiently late tables. The limiting $a$ margin depends only on the strict direct-pair test at stopping, so persists.

Finally the main $v$ comparison has child $d p/b_0$. Eliminating its product from its $b$ comparison gives the [solo-$b$ correction (20)](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#all-four-remaining-prices-once-the-passive-mate-withdrawal-exceeds-a-singleton-threshold). In particular $b_0(1-p/b_0) B_{\rm pair}$ tends, for fixed bounded $p$, to a finite constant plus $l(y/t)p$. The constant is independent of $p$. The same nonsingular limiting solves apply uniformly on each fixed compact $p$ interval since the added solo perturbation only changes the unscaled main child by $O(p/b_0)$. If $B_{\rm pair}\ge0$ at $p=0$, use the blank. Otherwise increase $p$ along these solutions to the first zero, reached before a fixed finite endpoint by the strictly positive slope. This simultaneously pays quiet $b$ on the pair and makes its own solo date obedient. The solo date's other quiet values are $cp/b_0$, $dp/b_0$ and $-jp/b_0+(1-p/b_0)A_{\rm pair}$, all at least their zero immediate offers for large $K$. On every cycle the proper main date supplies geometric absorption even after any one clock is replaced. These local comparisons give original terminal and sufficiently long finite-horizon equilibrium at the same signed target.

At $N=33$, $H/\tau=187481712/68873527>5/2$ and $N/m>5/2$. Thus for large $K$ in the second stated region both $KN>mL$ and failure of the stationary triple guard are uniform. The complete W21 [three-identity criterion](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md#the-three-identity-criterion-over-the-whole-two-passive-withdrawal-supports) gives exact rank four. The first region retains the original rank alternatives.

## Uniform control at the square-root rate

In both regions of the theorem the bound on $R_u$ can be replaced by
\[
 R_u\le c_2\sqrt K
\]
for some fixed $c_2>0$. Furthermore, in the subregion $R_b\le r_2 K^2$ one can instead require $R_u\le c_3 R_b/K$, for fixed $r_2,c_3>0$. In both statements $R_v$ is an arbitrary positive real number. The second bound can exceed any fixed multiple of $\sqrt K$. The required number of full dates is finite for each game and may grow with its prices.

Use the compact sets of limiting $N,\lambda$ from the preceding proof, shrinking the two $N$ neighborhoods once if necessary. The stationary simple-root argument is uniform on these compact sets. In particular some fixed $c_1>0$ permits restriction to $b_0=R_b/K\ge c_1\sqrt K$ for the new bounds. To see uniformity, failure at arbitrarily small ratios $R_b/K^{3/2}$ would give the preceding convergent subsequence and the same simple stationary root. The new bounds ensure $R_u=o(K^{3/2})$ there. All sure comparisons continue to apply.

First suppose both $r_K=b_0/K$ and $d_0=R_u/b_0$ are bounded by sufficiently small positive constants to be chosen. Write $a_0=1/b_0$. Use a small fixed box of the four main controls around their positive simple limiting solution. Its boundary has positive residual margin. The main forced $V,A,B$ are in a compact positive neighborhood in which $m-(cl/d)V/B>0$, since at the limiting root $(l/d)V/B=1/\beta$. The normalized initial $u$ value satisfies $\ell d_0\le U_0\le H_1d_0$ with positive fixed constants.

With any actual positive child value $(U,V,A,B)$ in this neighborhood, insert a full date using the preceding odds but choose $\eta=\max(U,a_0)$ afresh. In the normalized equations put $w=U/\eta$ and $d_*=a_0/\eta$, whose maximum is one. With $\theta=1/(K\eta)$, $\eta$ and $a_0$ set to zero in the normalized equations, the solution is
\[
 S_m=B/A,\quad T/Y=(l/d)V/B,\quad
 Y=\frac{e d_* S_m+w}{m-(cl/d)V/B},\quad Z=A/Y.
\]
All four controls are bounded above and away from zero, and the solve is simple, uniformly over this compact parameter set. The original normalized comparisons are smooth perturbations with $\theta\le r_K$ and $\eta\le H_1 d_0+a_0$ as long as the child $u$ values decrease above $a_0$. The coefficients $d_0\eta$, $N\eta$, $\lambda_K\eta$ and $\Delta/R_b$ in the comparison fields are then small. Uniform implicit continuation yields an actual continuously selected positive full step, also across the continuous change in $\max(U,a_0)$. The construction concerns a single date with its input fixed. Its bounds are independent of the eventual number of dates. For some $0<a\le1\le b$ and $D>0$ it gives
\[
 a d_0\eta^2\le U'\le b d_0\eta^2,\qquad
 \|(V',A',B')-(V,A,B)\|\le D(\eta+\theta).
\]
The first bound uses the exact forced product. For the second, each singleton waiting contribution is $O(\eta+\theta)$, the blank probability changes by the same amount, and the passive $L$ receipt contributes at most a fixed multiple of $\lambda_K ZY\eta T$. These constants can all be fixed on a slightly larger compact neighborhood of the main input values.

Here is a common number of insertions for every trial main vector in the box. Let $n\ge0$ be the least integer with
\[
 b^{-1}(bH_1 d_0^2)^{2^n}\le d_0 a_0.
\]
Choose the upper bound on $d_0$ so small that $bH_1d_0^2<1/2$ and $(bH_1d_0^2)^2\le a\ell d_0^2$. Until the first index $h$ with $U_h\le a_0$, iterating the two bounds for $d_0U$ gives
\[
 a^{-1}(a\ell d_0^2)^{2^j}\le d_0 U_j\le
 b^{-1}(bH_1d_0^2)^{2^j}.
\]
They hold at $h$ also, since the preceding steps had $\eta=U$. Therefore $h\le n$. The upper bound's expression at $h+1$ is no greater than the lower expression at $h$, giving $n\le h+1$. Use $n+1$ full dates. There are at most two with $\eta=a_0$, and at the final child $U_{n+1}\le b d_0 a_0^2$. Above $a_0$ the successive $U_j$ decrease by a factor of at least two. Their sum is at most $2H_1d_0$, and the corresponding $1/(K U_j)$ sum to at most $2r_K$ by the reverse geometric bound. Thus on the whole list
\[
 \sum_j(\eta_j+\theta_j)\le 2H_1d_0+2a_0+4r_K.
\]
These bounds also justify the compact input requirement inductively. Before the first possible departure all the same partial sums are bounded by this expression, including after the first index below $a_0$, which has at most two steps left. Choose $d_0,r_K$ small enough and $K$ large enough to keep the total drift inside the selected neighborhood. Decreasing $d_0$ also ensures $b d_0 a_0^2<a_0$ on the terminal steps.

Attach the $uv$ pair to this final child by the exact two odds $V_{n+1}/n_v,U_{n+1}/m$, where $n_v=-G_{vu}$ denotes the earlier singleton magnitude $n$. Its quiet $a$ guard holds strictly on the whole box, since $KU_{n+1}\le b d_0/c_1^2$ can be made sufficiently small, while $V_{n+1},A_{n+1}$ stay positive. Its two quiet prescribed values differ from the unperturbed main-child formulas by $O(d_0+r_K)+o(1)$ uniformly. This estimate uses the total drift above and the continuity of the waiting payoffs on compact sets.

The solo correction can be set continuously even before solving the main equations. Write $D_{\rm raw}$ for the first three terms on the right of (20) of the cited four-price paper and $s_c=(R_b/R_v)(y/t)d>0$. At each main trial take
\[
 p=\max(0,-b_0D_{\rm raw}/s_c).
\]
This is continuous and bounded throughout the box since $b_0(dR_b/R_v-l)$ is bounded by the sure comparisons. Use the exact waiting values on this solo date for the main equations. Each inserted date and the pair were solved given the main trial; their controls are continuous in it and the integer $n$ is common to the entire box. Consequently the four actual main residuals are continuous and uniformly within $O(d_0+r_K)+o(1)$ of the original simple-root limiting field. More explicitly use the same unscaled normalized $u,v,b,a$ equations as in the main-date proof, with prices $N,\lambda_K$ converging along the sequence. The $u$ forced grand term there is $O(d_0)$; the other payoff errors follow from the drift and $p/b_0=o(1)$. For small enough fixed bounds on $d_0,r_K$ the degree on the box boundary is preserved, giving an actual root. At it (20) makes $B_{\rm pair}\ge0$, with equality whenever $p>0$, so both $b$ tests are genuine. Compactness of the set of potential limiting main solutions allows common constants by a finite cover of such boxes.

This proves the $R_u\le c_3R_b/K$ assertion when $r_K\le r_2$. For the global square-root bound, $R_u\le c_2\sqrt K$ implies $d_0\le c_2/c_1$, sufficiently small on $r_K\le r_2$. On $r_K>r_2$ it gives $d_0=O(K^{-1/2})$. The earlier bounded-number proof only used a power decay of $d_0$ after the stationary reduction, and thus applies on this complementary range. All local comparisons and the rank statements have the same original payoff interpretation as above.

## Three wholly unrestricted grands below a passive-triple price ratio

There is a further stationary region at this same benchmark singleton matrix. Let $N$ range in any fixed compact positive interval and write $t_0=(m-c)/N=5/N$, $H_0(t)=1-(1+t)^{-2}$. Fix $\delta_0>0$. Uniformly for all sufficiently large $K$,
\[
 0<L/K\le H_0(t_0)/t_0-\delta_0,\qquad
               R_u,R_v,R_b>0
\]
always gives an original uniform-equilibrium payoff, with the three grand prices independent and unbounded. The proof uses an original sure opening or a proper full stationary row. For $N=33$ the upper endpoint before the fixed margin is $2343/1444$, and at $N=24$ it is $1272/841$. This result allows $L/K\downarrow0$ arbitrarily quickly. The two singletons $m>c$ and $i>j$ are used to get the stationary crossing; the earlier split-date constructions persist at larger $L/K$.

Suppose a failed sequence exists. Pass to $N\to N_0>0$, $\lambda_K=L/K\to\lambda$. The previous small-odds stationary reduction applies because $H_0(t)/t=(2+t)/(1+t)^2<2<341/136$. In this argument the sure-$v$ comparison gives $R_u=O(K)$ even without assuming any prior bound on that grand. In fact its positive odds $x_s,a_s,z_s$ satisfy $x_s a_s=l/R_b$, $R_u a_s<N$, and $n x_s< dgK/(j R_b)$, as in the [all-competing-scales proof](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#all-competing-price-scales-for-a-participating-grand-withdrawal). Thus again $b_0=R_b/K\ge c_1\sqrt K$, $R_v/R_b\to d/l$, and $\Delta/L$ is bounded. Put $\kappa=R_u/b_0$.

If $\kappa\to0$, use stationary odds $(X/K,y,S/b_0,t)$. The $v,b$ limiting comparisons give $y=t$ and $XS=l/[t/(1+t)]$ by a simple solve at any finite positive $t$. The $u$ equality then fixes $t=t_0$ with nonzero derivative. The true $a$ field divided by $t$ has limit $i-j+X[\lambda t-H_0(t)]$. At $t_0$ its root $X$ is positive and simple by the strict bound on $\lambda$. All stationarity equations therefore continue at proper odds.

If $\kappa$ has a positive or infinite limit, put $\omega=\max(1,\kappa)$ and choose
\[
 x=(\omega/K)X,\qquad a=S/(\omega b_0),\qquad y=Yt.
\]
Here $x,a$ are the odds of $u,a$, and $\omega/K\to0$ by the sure bound. Let $\hat\kappa=\lim\kappa/\omega>0$. Write $F_u,F_v,F_a,F_b$ for the [four stationary original waiting fields (11)](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#an-original-four-player-return-at-quadratic-grand-prices), using both passive placements. Use $E_v=F_v/(dt)$ and $E_b=F_b/(ly)$. On $t$ between a fixed $t_->(m-c)/N_0$ and $2/\lambda_K$, solve
\[
 E_v=0,\qquad t(E_v-E_b)=0,\qquad F_u/(yt)=0 .
\]
In terms of $w=1/t$ and $T=\lambda_K t$ these normalized functions extend smoothly to the compact rectangle $0\le w\le1/t_-$, $0\le T\le2$. In particular, writing $h_i$ for the probability of at least one rival exit, one has
\[
 t(h_b-h_v)=\frac{Y-1}{(1+x)(1+a)(w+Y)(w+1)} .
\]
The additional price-difference term in the divided comparison is $(XS/l)(\Delta/L)T h_v/b_0$. Its singleton corrections have a factor $x$ or $a$. The limiting simple solution of the three equations is therefore
\[
 Y=1,\quad XS=l(1+w),\quad
 S=\frac{N_0-(m-c)w}{\hat\kappa H_0(1/w)} ,
\]
with $H_0(1/w)=1-w^2/(1+w)^2$ also at $w=0$. These quantities are positive over the rectangle. Nonsingular implicit continuation and compactness give the true controls continuously over the whole required interval, even if its endpoint $2/\lambda_K$ diverges.

The remaining comparison is exactly
\[
 F_a/t=hx/t+iY-j+\omega X Y(T-h_a).
\]
At a fixed $t_-$ just above $(m-c)/N_0$, the limiting bracket $T-h_a=\lambda t_--H_0(t_-)$ is strictly negative. If $\omega$ has a finite positive limit, selecting $t_-$ sufficiently near that endpoint makes $S$ arbitrarily small and $X$ arbitrarily large, so the whole expression is negative. If $\omega\to\infty$, the strict negative bracket alone suffices. At $t=2/\lambda_K$ the bracket is at least one, and $iY-j$ is strictly positive eventually since $Y\to1$ uniformly. The two tests are correctly ordered since $\lambda (m-c)/N_0<H_0((m-c)/N_0)<1$. The intermediate value theorem gives a positive stationary product with all four exact original comparisons. A rival still exits geometrically after any unilateral replacement, giving the signed uniform target. This finishes the three-grand result.

## Four independent remaining prices for all sufficiently small passive withdrawals

At the benchmark singleton magnitude, for every $N_{\max}<3+2\sqrt6$ there exists $K_0$ such that
\[
 K\ge K_0,\qquad 0<N\le N_{\max},\qquad L,R_u,R_v,R_b>0
\]
give an original uniform-equilibrium payoff with both withdrawals passive. All four other prices are independent. The statement includes $N\downarrow0$ at any rate with increasing $K$.

More generally, on the same W21 role assignment and passive template, take any hard singleton matrix with $m>c$ and $i>j$. Normalize $G^{-1}e_a=(X_*,Y_*,z_*,1)$ up to a positive factor. The assertion holds for every
\[
 N_{\max}<\min\{c+\sqrt{mc},\ m(1+X_*+Y_*)\}.
\]
The proof of the preceding stationary crossing uses the first two displayed singleton inequalities and the bound $\lambda<1+X_*+Y_*$ in its small-odds reduction. On a failed sure sequence $0<L/(KN)<1/m$, so the second condition gives the latter strict bound uniformly. The reduction at $R_b=o(K^{3/2})$ applies with all normalized prices in compact sets even if $N\to0$, since the failed sure inequalities give $R_u=O(NK)$ and $R_v=O(R_b)$. The inverse-axis simple root is independent of $N$.

On a subsequence with $N\to N_0>0$, a failed sure test would give $\lambda_K=L/K<N/m$. The inequality $N/m<H_0((m-c)/N)/((m-c)/N)$ is equivalent to $N<c+\sqrt{mc}$, as is seen by squaring $N/(N+m-c)<\sqrt{c/m}$. Thus the strict limiting bound in the preceding proof holds. The same stationary crossing covers all four price choices.

It remains to test $N\to0$. Put $b_0=R_b/K\ge c_1\sqrt K$, $a_*=m-c>0$, $\ell=L/(KN)\to\bar\ell\in[0,1/m]$, and $\mu=R_u/(N b_0)$. For the full stationary row use
\[
 t=T/N,\quad y=Yt,\quad x=\omega X/K,\quad
 a=S/(\omega b_0),\qquad \omega=\max(1,\mu).
\]
The sure bound gives $\mu=O(K/b_0)$, so $x,a\to0$ for bounded positive scaled controls. Use the same two normalized $v,b$ comparisons $E_v,t(E_v-E_b)$. For $T$ bounded below by a fixed positive number and $\ell T\le2$, their simple limits give $Y=1$, $XS=l$. Indeed $1/t=N/T\to0$ uniformly, and the price difference in the divided comparison has the vanishing coefficient $(\Delta/L)(\ell T)/b_0$. This is regular even when $\ell\to0$. The actual normalized $u$ comparison $F_u/(Nyt)$ has limiting expression
\[
 1-a_*/T-(\lim\mu/\omega)S
\]
after those two solves. The $e a/(Nyt)$ term vanishes uniformly on such intervals. The $a$ comparison divided by $t$ is $hx/t+iY-j+\omega XY(\ell T-h_a)$.

If $\mu\to0$, the $u$ comparison gives the simple root $T=a_*$. The $a$ comparison gives $X=(i-j)/(1-\bar\ell a_*)>0$, since $\bar\ell a_*\le1-c/m<1$. This gives a simple full row. Otherwise $\lim\mu/\omega>0$ along a subsequence. The three comparisons in $v,b,u$ now give $S=(1-a_*/T)/(\lim\mu/\omega)$ simply and positively on $T\in[T_-,2/\ell]$ for a fixed $T_->a_*$. The implicit continuation is uniform using $1/T$ and $\ell T$ in bounded intervals, exactly as for $1/t$ and $\lambda_K t$ above. At $T_-$ sufficiently near $a_*$ the $a$ bracket is strictly negative, since $\bar\ell a_*<1$ and $h_a\to1$. Its negative contribution dominates $i-j$ as $S$ becomes small and $X=l/S$ large, also for $\omega\to\infty$. At the upper test the bracket is positive and $Y\to1$. Hence some true full row pays all four owners. At the benchmark the two upper bounds for $N_{\max}$ are $3+2\sqrt6$ and $8(341/136)$, of which the first is smaller.
