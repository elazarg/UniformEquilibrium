# Two passive pair prices and separate dates for the other mates

Fix a strict matched four-player singleton matrix on its hard branch. Two
mates act at a common date. The other mates act at separate subsequent
dates, one of which can be divided into an increasing number of dates.
There is a proper solution of all four contacts throughout the entire
nonpositive quadrant of independently specified passive rewards for
seeing the first pair, and a region extending into positive prices.
The pair's own joining rewards can be arbitrary above their mate
singletons. Under the joining comparisons below,
31 of the 44 higher rewards are unrestricted even at each fixed price,
including every reward for joining the owner of the divided dates there.
The construction with endogenous entry allows both other owners to decide
whether to join the pair. Once any one of four marked payoffs is
sufficiently large in its indicated direction, their fourteen higher
participating rewards may take any real values simultaneously. Every
passive higher reward may also decrease and eight more participating
rewards may increase without bound. A rational example requires a
simultaneous exit in every sufficiently accurate profile. These are
ordinary mathematical proofs awaiting independent review. W9 with
arbitrary higher rewards remains open.

## Four contacts on three parts of a cycle

Write the players as two matched pairs $a,b$ and $j,h$. Center every
nonempty reward in row $i$ at its original own singleton $s_i$ and
denote it by $Z_i(T)$. The hollow singleton matrix $G$ has positive
entries at mates, negative entries at crossed positions, and inverse
$D$ strictly positive entrywise. Write $g_i$ for each mate entry.
At date A, owners $a,b$ independently stop with proper probabilities
$p,q$. Next only $j$ stops with total conditional probability $u$.
Finally only $h$ stops with conditional probability $v$. Repeat from A.
No player uses a signal besides the date and survival. The rules for the
two latter owners are independent private attempts at different dates.
Put $p_a=p,p_b=q$, let $m$ denote the mate involution, and set
$M_i=Z_i(ab)$ for $i=a,b$, $T_i=Z_i(ab)$ for $i=j,h$.
Use $H=(1-p)(1-q)$ and, for $i=j,h$, let
$$
 P_i=p(1-q)G_{ia}+q(1-p)G_{ib}+pqT_i,qquad
 Q_i=p(1-q)Z_i(ia)+q(1-p)Z_i(ib)+pq Z_i(iab).
$$

For $i=a,b$ put $z=p_{m(i)}$ and
$$
 U_i=M_i z,quad W_i=vG_{ih}+(1-v)U_i,quad
 F_i=z(g_i-M_i)+(1-z)[uG_{ij}+(1-u)W_i].
$$
For $j,h$ the other two contacts are
$$
 F_j=P_j+g_jv/(1-v),qquad F_h=P_h+Hug_h .
$$

Suppose all four $F_i$ vanish, $M_i\ge g_i$ for both $i=a,b$, and
$$
 Q_j\le -g_jv/(1-v),\qquad Q_h\le0,\qquad
 Z_j(jh)\le0,\qquad vZ_i(ih)\le W_i\quad (i=a,b).                 \tag{1}
$$
The A values are $(U_a,U_b,-g_jv/(1-v),0)$. The $a,b$ contacts price
their two actions there. During the entire $j$ segment their waiting
values lie between $uG_{ij}+(1-u)W_i=z(M_i-g_i)/(1-z)\ge0$ and $W_i$.
The latter is strictly positive since the former is nonnegative, $u>0$
and $G_{ij}<0$. Owner $j$ has value zero through its own segment,
including the start of the $h$ date, by the displayed A value for $j$.
Owner $h$ has value zero at its own date and at the ensuing A date.
On the $j$ segment it receives $g_h$ times the conditional chance of a
remaining $j$ stop. These are exactly the passive A recursions giving
$F_j,F_h$. The only quiet comparisons outside the $j$ segment are
precisely (1).

For the $j$ segment use $n$ equal hazards $1-(1-u)^{1/n}$. These
preserve all stated values and all comparisons at A and at the $h$ atom.
Every quiet owner there has nonnegative assigned value and a forced Quit
offer at most $L[1-(1-u)^{1/n}]$, for a bound $L$ on the three positive
joining rewards at $j$. For a deterministic alternative deadline the
difference from the prescribed initial payoff is the discounted sum
(by rival survival) of the advantages of waiting on previous dates and
that of stopping at the chosen date. All previous Wait advantages are
nonpositive, also inside the $j$ segment, where Wait is prescribed for
each quiet tester. Each active tester is indifferent. The full gain
is therefore at most $L[1-(1-u)^{1/n}]$. Never also has no positive
gain, since each tester faces a proper rival on every tour and its
rival survival tends geometrically to zero. Mixtures of deadlines add
no gain. Original row translations are exact because every replacement
still faces an almost surely finite rival. The A target plus $s$ is the
same for all $n$. For each fixed $n$, geometric rival survival also
makes the finite-average approximation uniform over deviations as the
horizon increases. This proves the fixed-target assertion. If
$M_a>g_a,M_b>g_b$ and $Z_h(jh)\le g_h$, a sufficiently fine finite
subdivision is already exact, since the two strict positive minima
price their joining rewards and the remaining $h$ value covers its
own joining offer. If $Z_h(jh)>g_h$, the last positive $j$ subdate
always gives $h$ a strictly profitable stop in this particular finite
calendar.

## The largest allowable rewards for joining the last owner

Still assume $M_a\ge g_a,M_b\ge g_b$, so $W_a,W_b>0$. Holding the
contact solution fixed, there is an exact optimal way to subdivide the
$h$ part. Write $J=Z_j(jh)\le0$ and $\ell=g_j/(g_j-J)$. Among all finite
subdivisions of $h$ with total attempt $v$, the last three comparisons
in (1) can be replaced by the following sharp inequalities:
$$
 Z_i(ih)\le G_{ih}+\frac{W_i/v-G_{ih}}{\ell}
 \qquad(i=a,b).                                                \tag{3}
$$
In particular as the cost $-J$ increases the two allowed upper bounds
diverge at the very same contact solution. This permits both rewards for
joining $h$ to grow independently when its mate's joining reward is
sufficiently negative.

Indeed suppose $x$ is the chance $h$ has already stopped since the
beginning of its part, and $y$ its unconditional mass on the tested
date relative to the beginning of that part. The pure stop on that
date pays $xG_{ih}+yZ_i(ih)$ there. At the last positive date
$x=v-y$ and the mate $j$, assigned zero, must have
$g_j(v-y)+Jy\le0$. Hence $y\ge\ell v$. For $i=a,b$ with
$Z_i(ih)>G_{ih}$ the last test requires (3); for the other values
(3) holds already because $W_i>0>G_{ih}$. If $J>0$ even the first
positive $h$ date would give $j$ a gain.

If $J=0$ use one date. For $J<0$ take $n$ consecutive dates, giving
the first unconditional mass $v(1-\ell)^{n-1}$ and date $k\ge2$ mass
$v\ell(1-\ell)^{n-k}$. Divide each mass by the remaining individual
survival to implement it. At dates $k\ge2$ the mate's offer is exactly
zero. At such a date the offer to $i=a,b$ is
$$
 v(1-\ell)^{n-k}[(1-\ell)G_{ih}+\ell Z_i(ih)]\le W_i
$$
by (3) and positivity of $W_i$. On the first date its offer tends to
zero with $n$, and the mate's is nonpositive. Thus a sufficiently
large finite $n$ implements (3) exactly on this part. The owner $h$
remains indifferent throughout, since there are no rivals on its dates
and its ensuing A value is zero. The other parts, including their three
prescribed opportunities of acting, have the same values.

## Every finite price in a quadrant

Set $A_i=-G_{ia}$, $B_i=-G_{ib}$ for $i=j,h$. Suppose $M_a\ge g_a$,
$M_b\ge g_b$, and
$$
 T_h\le A_h B_h/g_h,\qquad
 T_j < (A_j B_h+B_j A_h)/g_h.                                \tag{2}
$$
All four contacts have a proper solution. Either member of the second
pair may play the role of $h$. Thus all nonpositive passive prices
are included, independently of magnitude and of the participant prices.

Use odds $x=p/(1-p),y=q/(1-q)$ on the rectangle
$0\le x\le X=g_h/A_h$, $0\le y\le Y=g_h/B_h$. Set
$$
 u=\min(1,(A_hx+B_hy-T_hxy)/g_h),\qquad v=-P_j/(g_j-P_j).
$$
The unclipped numerator for $u$ is positive except at the origin:
if $T_h>0$ then $B_h-T_hx\ge0$ and $A_hx>0$ for $x>0$.
At $x=X$ or $y=Y$ it reaches or exceeds $g_h$. Also $P_j<0$
except at zero, since $-P_j$ has the sign of
$A_jx+B_jy-T_jxy$, and $A_j/y+B_j/x\ge A_j/Y+B_j/X>T_j$
when both odds are positive. Hence $0<v<1$ off zero, and $v=0$ there
at zero. Use these hazards in $F_a,F_b$, continuously over the rectangle.
At $u=1$ both coordinates of this pair are strictly negative:
$F_i=z(g_i-M_i)+(1-z)G_{ij}<0$. On the axis $x>0,y=0$ one has
$F_a=uG_{aj}+(1-u)v G_{ah}<0$. On $y>0,x=0$ one has $F_b<0$.

For completeness extend by taking $x,y$ to be the positive parts of
real arguments $w_a,w_b$, clipped above at $X,Y$ respectively, and put
$N(w)=F(x,y)+w_-$, with $w_-$ the vector of negative parts
$\min(w_i,0)$. The degree on a large square is zero. On any side with
a large positive argument the clipped point has $u=1$ and both
components of $N$ are negative. On a side with a large negative
argument that component of $N$ is negative by boundedness of $F$.
Thus translating the target from zero along the positive diagonal
through sufficiently large targets leaves the boundary free of
preimages and eventually leaves the entire image. Any zero other than
the origin must have both arguments strictly positive by the axis
inequalities and $N=w_-$ when $x=y=0$. It must have both odds
strictly below their upper ends and $u<1$, so both eliminated
equations hold exactly there.

The local index at the origin is $-1$. Indeed the differential of $F$
in $(x,y)$ on the positive quadrant, after eliminating $(u,v)$, is
the Schur complement
$$
 S=G_{AB,AB}-G_{AB,JH}G_{JH,JH}^{-1}G_{JH,AB},
 \qquad AB=(a,b),\quad JH=(j,h).
$$
This follows either by differentiation or by solving the linear $j,h$
contacts for the two solo hazards. The diagonal of $S$ is strictly
negative since $G_{JH,JH}^{-1}$ has two positive crossed-position
entries and both cross-group blocks of $G$ are strictly negative.
The inverse of $S$ is the strictly positive $AB$ principal block of
$D$. Thus $\det S<0$ by the formula for either diagonal inverse entry
in dimension two. The homogeneous normal map $w\mapsto S w_++w_-$
has no zero on the unit circle. With just one positive entry its own
component is strictly negative; with both positive entries $S$ is
invertible; with none the map is the identity. The quadratic remainder
does not affect the local degree. A small strictly positive target has
only the preimage $S^{-1}z>0$, because the one-coordinate pieces again
have a negative component and the all-nonpositive piece does as well
or equals zero. Its index is $\operatorname{sgn}\det S=-1$.
Excision and additivity now force a nonzero zero elsewhere.

This gives a finite raw equilibrium test with no clock input. The
nonzero roots on the rectangle form a compact set separated from the
axes and the clipping boundary by the proof. One may require (1) at a
root, by finite semialgebraic feasibility, or determine joining
allowances before any joining rewards are given. For example compute
$\min p(1-q),\min q(1-p)>0$ over that compact set. This allows either of
the two singleton joining prices of each quiet A observer to be
arbitrarily prescribed when the other is sufficiently negative
(at its fixed triple price). The last two $a,b$ joining allowances
$\min W_i/v$ are strictly positive. The quantities minimized use
only the singleton matrix and the four prices $M_a,M_b,T_j,T_h$.

## A uniform bound when one of the four prices is large

The following uniform statement does not require finding a calendar
first. For each fixed $G$ there are constants $0<c<C$, $K_0$ and
$\delta>0$ depending only on $G$. Write
$$
 K=\max(M_a,M_b,-T_j,-T_h),\qquad
 \theta=(M_a,M_b,-T_j,-T_h)/K .
$$
Assume $K\ge K_0$, $M_i\ge g_i$ and $T_j,T_h\le\delta K$.
Then the four contact equations have a solution with every one of
$p,q,u,v$ in $[c/K,C/K]$. This permits the two participants and both
passive entries to vary independently within the displayed bounds.

For the proof use coordinates $x=(Kp,Kq,Ku,Kv)$ in that order.
Uniformly on fixed compact positive boxes,
$$
 K F(x/K)=Gx-B_\theta(x)+O(1/K),
$$
where
$$
 (B_\theta)_i=\theta_i x_{m(i)}(x_{m(i)}+x_j+x_h)\ (i=a,b),\qquad
 (B_\theta)_i=\theta_i x_a x_b\ (i=j,h).
$$
In the $a,b$ contacts this is the expansion of
$-M_i z[1-(1-z)(1-u)(1-v)]$. In the last two contacts the only large
term is $T_i pq$. No reward away from the four displayed parameters
or the twelve singletons enters the error bound.

Let $\theta^+$ denote the positive part. One component is one and all
components lie in $[0,1]$. Normalize the columns of $D$ by their
coordinate sums and choose $\gamma>0$ smaller than half the smallest
normalized entry. On the closed slice $U$ of the unit simplex with
every coordinate at least $\gamma$, $DB_{\theta^+}(y)$ is strictly
positive and its normalization has every coordinate above $2\gamma$.
Its coordinate sum is bounded uniformly above and below by positive
constants, by compactness over all $y,\theta^+$. Homogeneity of degree
two gives positive radii $r<R$ so its norm at $r y$ is less than
$r/2$ and at $R y$ exceeds $2R$. On the resulting compact shell set
$V=D[Gx-K F(x/K)]$. Uniform approximation makes $V$ strictly positive
with normalized image in $U$, keeping the strict endpoint inequalities,
first choosing $\delta$ small and then $K_0$ large. Apply Brouwer to
$$
 (y,t)\longmapsto
 (V/\|V\|_1,\operatorname{clip}_{[r,R]}(2t-\|V\|_1)),\quad x=ty.
$$
The radius is interior at a fixed point, so $ty=V$ and $F(x/K)=0$.
Take $c=r\gamma,C=R$, enlarging $K_0$ to have $C/K_0<1/2$.

In (1) one may accordingly check the $Q$ inequalities over the
rectangle $p,q\in[c/K,C/K]$, using $Q_j\le-2g_j C/K$ and $Q_h\le0$.
The four vertex comparisons suffice by bilinearity. The $a,b$ tests
follow from $Z_i(ih)\le(-G_{ij})c/C$, since $W_i\ge-uG_{ij}/(1-u)$.
Keep $Z_j(jh)\le0$. These are sufficient raw inequalities. Only the four
price entries, the six entries in $Q_j,Q_h$, and the three joins on the
$h$ date occur. Each of the other 31 higher entries can change by any
amount at the fixed table without any retuning of $p,q,u,v$. The
subdivision of the $j$ dates may depend on the changed entries.

## A calibration with compulsory collision

Take $g_i=3$ and all crossed singleton comparisons $-1$. Fix
$M_a=M_b=4$, $T_j=T_h=-K$. The leading contact system is
$Gx=(e_j+e_h)x_ax_b$. It has the positive solution
$(5/2,5/2,15/4,15/4)$. Indeed $G^{-1}(e_j+e_h)=(2/5,2/5,3/5,3/5)$.
The derivative is invertible: after applying $G^{-1}$ the Jacobian is
identity minus a rank-one map whose one nonzero eigenvalue is two,
by homogeneity at the positive solution. The contact map scaled by $K$
extends smoothly to $1/K=0$ there, so the implicit function theorem
gives the displayed limiting scaled hazards on actual contacts.

Set $Z_j(ja)=1,Z_j(jb)=-7,Z_h(ha)=-2,Z_h(hb)=1$, with both A triple
joining rewards zero. Then $KQ_j\to-15<-45/4$, and $KQ_h\to-5/2<0$.
Give $j$ zero for joining $h$. Give $a,b$ zero for joining either $j$
or $h$, and give $h$ four for joining $j$. All the tests above hold
for every sufficiently large $K$. Along this family the $h$ observer
strictly gains on the last positive $j$ subdate of every finite
subdivision; the complete behavioral gain still vanishes with the mesh.

With own levels one, every sufficiently accurate original calendar on
this example has a fixed positive probability of simultaneous first quit
on one physical date (the constants may depend on the table). In fact,
each possible solo actor has a crossed owner whose joining payoff is
strictly above its negative singleton receipt and nonnegative, precluding
every repeated solo hazard. Both crossed observers of $h$ receive zero
for joining it. The matched-class collision criterion therefore applies.
[Matched-class collision criterion](ASTRA_RENEWABLE_PATH__FOUR_REQUIRED_SOLO_DATES_ON_THE_MATCHED_CLASS.md)

The 31 free entries can make stationary hazards on this same price scale
impossible. Set the passive $Z_j(abh)=K^4$, all the remaining free
entries zero, and keep the specified joins above. If each stationary
hazard lies between fixed positive multiples of $1/K$, the passive
one-stage receipt of $j$ is bounded below by a positive multiple of
$K$ for all large $K$. The $-K$ pair term and singleton terms are
$O(1/K)$. Its forced Quit payoff is bounded, while its rival stopping
probability is $O(1/K)$. Hence a proper stationary $j$ cannot be
indifferent. This comparison concerns comparable-scale stationary
hazards. Equilibrium by some other stationary scale is not excluded.

There is also a finite rational calibration independent of the exterior.
At $M_a=M_b=147/47$, $T_j=-7/5$, $T_h=-1/2$ use $p=q=1/3$,
$u=3/8$, $v=1/6$. Give both quiet observers a joining reward of one
at A when both mates act, keeping the other displayed joining entries.
Then $P_j=-3/5$, $P_h=-1/2$, $Q_j=-11/9$, $Q_h=-1/9$.
The $a,b$ values at A, immediately after A and at the start of $h$
are respectively $49/47,3/47,33/47$. The native A target is
$(49/47,49/47,-3/5,0)$. With own levels one the original target is
$(96/47,96/47,2/5,1)$. Both outsiders strictly prefer joining to
waiting at a hypothetical *sure* $ab$, and the solo and collision
checks above are the same. The finite contacts and all quiet tests
are direct rational comparisons.

At this rational calibration one can exclude every nonempty pure
equilibrium opening. Use the indicated rewards above. Set the free
$Z_b(abj)=Z_a(abh)=1$, $Z_j(ajh)=Z_j(bjh)=-1$ and grand rewards
$Z_h(I)=Z_j(I)=1$, $Z_a(I)=-1$. Set all still unspecified entries
to zero. Every singleton is invaded by a crossed observer. At $ab$
either outsider joins; at $aj,bh$ respectively $b,a$ join; at $ah,bj$
respectively $h,j$ withdraw. At $jh$ the owner $j$ withdraws.
At $abj,abh$ respectively $h,j$ join; at the other two triples $j$
withdraws. At the grand coalition $a$ withdraws. A withdrawal in
each listed case leaves another sure quitter and so is independent of
any continuation after a blank.

## Both outsiders can independently choose to join the pair

There is an exterior on which **all fourteen higher participating rewards
of $j,h$ are arbitrary at each fixed table of the other rewards**. In
particular their two grand rewards, every reward for joining each other,
and every reward for joining one or both of $a,b$ may change sign or
size simultaneously. On the same exterior, twenty-four further entries
may change without bound in specified directions. This construction
prices the two outsiders' actual responses.

Fix any hard W9 matrix and fix $M_i>g_i$ for $i=a,b$. Assume first
$Z_i(id)=0$ for $i=a,b$, $d=j,h$; a neighborhood of these four zeros
also works. Fix arbitrary finite values for all the other higher rewards
apart from the fourteen participating slots and the two passive entries
$T_j,T_h$. For every sufficiently large $K$, independently choose
$T_d=-K\lambda_d$, $0\le\lambda_d\le1$, $\max_d\lambda_d=1$.
The game has an original uniform-equilibrium payoff **for every** choice
of the fourteen unspecified rewards, with $K_0$ independent of them
and of $\lambda$. All original own levels are free. The proof allows
the hazards to become very small when the participating rewards grow.

Use phase A for $a,b$ and potential entry by both outsiders. At A assign
hazards $p,q,t_j u,t_h v$, with $0\le t_j,t_h\le1$. Write
$u_1=(1-t_j)u$, $v_1=(1-t_h)v$. These are conditional hazards to be
used later in the period. Within A write $P_i,H_i,Q_i$ for each owner's
unconditional passive exit receipt, rival survival and forced Quit
offer. The two alternatives below use different physical dates.

**If either outsider gets a nonpositive reward for joining the other,**
call that recipient $j$, interchanging the two labels when necessary.
After A schedule first $j$ alone at total hazard $u_1$, then $h$ alone
at hazard $v_1$, and repeat. For the conditional native A values put
$$
 L_j=-g_jv_1/(1-v_1),\qquad U_j=\max(Q_j,L_j),\qquad
 U_h=\max(Q_h,0).
$$
Use the two contact equations
$$
 \begin{split}
 F_j&=P_j-L_j-[1-H_j(1-v_1)](U_j-L_j)=0,\\
 F_h&=P_h+H_h u_1g_h-[1-H_h(1-u_1)]U_h=0 .
 \end{split}                                                   \tag{4}
$$
The A share $t_j$ maximizes $t(Q_j-L_j)$ over $[0,1]$ and $t_h$
maximizes $tQ_h$. These are conditions to be solved, not presumptions
about signs. Equation (4) for $j$ is exactly its passive recursion
$P_j+H_j[v_1g_j+(1-v_1)U_j]=U_j$. The child of its own solo slot is
nonnegative, and equals zero if $u_1>0$; its A offer is at most $U_j$,
with equality if $t_j>0$. At the $h$ slot its own forced offer
$v_1Z_j(jh)$ is nonpositive. The $h$ recursion in (4) is likewise
its passive recursion at A. Its A Quit offer is capped and binds when
it acts there. Its own solo child $U_h$ is nonnegative, and is zero
if $v_1>0$. Its values on the $j$ segment are nonnegative since $g_h>0$.
Subdivide that segment to cap any gain of $h$ by the largest hazard
times the positive part of its fixed reward for joining $j$, as above.

**If both rewards for joining the mate are positive**, after A put
both outsiders on one shared date B with hazards $u_1,v_1$, then repeat.
For $i=j,h$ let $w$ be its mate's B hazard. At B its passive receipt
is $P_i^B=g_i w$, survival is $H_i^B=1-w$ and a forced Quit pays
$Q_i^B=wZ_i(jh)\ge0$. The two offers measured from B are
$$
 D_i^B=Q_i^B,\qquad D_i^A=P_i^B+H_i^B Q_i,\qquad
 V_i=\max(D_i^B,D_i^A).
$$
Use
$$
 F_i=P_i^B+H_i^B P_i-(1-H_i^BH_i)V_i=0,\qquad
 t_i\in\arg\max_{0\le t\le1}t(D_i^A-D_i^B).                  \tag{5}
$$
In particular $V_i\ge0$ for every trial including when its A joining
offers are arbitrarily negative. The A value is $P_i+H_iV_i$.
Equation (5) identifies the passive B value with $V_i$; $Q_i^B$ is
capped there with equality if the owner acts at B. The $D_i^A$ comparison
divided by $H_i^B>0$ is the corresponding A comparison, also binding
when the owner acts at A. No subdivision is needed for this alternative.

In both alternatives let $P_i^*,H_i^*$ be the passive receipt and
rival survival over the part from just after A up to the next A.
For both $a,b$ use
$$
 F_i=P_i+H_i(P_i^*+H_i^*Q_i)-Q_i=0.                         \tag{6}
$$
This imposes indifference at A. It remains to produce simultaneous
solutions, enforce both allocation choices, and check their quiet dates.

Put $x=K(p,q,u,v)=s y$, where $y$ is in the previous simplex slice
with every coordinate at least $\gamma$. On $0<s\le R$, where $R$ is
fixed and $K>2R$, the four residuals satisfy
$$
 Gx-KF(x/K)=x_ax_b(\lambda_j e_j+\lambda_h e_h)+E+O_R(s^2/K).
                                                                    \tag{7}
$$
The error bound is independent of the fourteen arbitrary entries,
$t_j,t_h$ and $\lambda$. In the first alternative $E$ has only the
$j,h$ entries $K[1-H_j(1-v_1)](U_j-L_j)$ and
$K[1-H_h(1-u_1)]U_h$. In the second they are $K(1-H_i^BH_i)V_i$.
Each is nonnegative **exactly**, however large any joining reward is.
To check the error in (7), each owner incurs at most four rival attempts
over its full tour, with total $O(s/K)$. Its linear passive contributions
are the singleton terms $(Gx)_i/K$, including the hazards split across
different dates. In (4) use $-L_j=g_j v_1+O((s/K)^2)$.
The terms from bounded higher passive entries, probability corrections
in singletons, and the fixed active $a,b$ offers times rival absorption
are all $O((s/K)^2)$ before scaling. The distinguished passive $ab$
probability is $pq$ times survival of the third A rival, with an extra
B survival factor in (5). Its correction after scaling is at most
$O(s^3/K)$. This proves (7), including arbitrarily small positive $s$.

Choose $R$ so the coordinate sum of
$D[x_ax_b(\lambda_j e_j+\lambda_h e_h)]$ at $s=R$ exceeds $2R$
uniformly on the slice. Set $V=D[Gx-KF(x/K)]$. The nonnegative vector
in (7) before the error has norm at least $\gamma^2s^2$ and its
normalized image under $D$ has every entry greater than $2\gamma$.
For all sufficiently large $K$, $V$ is positive, normalizes into the
slice, and has norm greater than $R$ on the outer shell, uniformly
over the fourteen prices. On the other hand at each fixed full table
$E=O(s^2)$ as $s\downarrow0$, uniformly over shares and directions:
each forced Quit offer at A or B is $O(s/K)$ with a finite
table-dependent constant, and rival absorption is $O(s/K)$. There is
therefore a positive inner radius $r$ with $\|V\|_1<r$ at $s=r$.
This radius may depend on all fourteen participating prices.

On the product of the simplex slice, $[r,R]$ and the two unit intervals
for the shares, use the preceding angular and radial updates together
with $t_i\mapsto\operatorname{clip}_{[0,1]}(t_i+d_i)$, where
$(d_j,d_h)=(Q_j-L_j,Q_h)$ in (4) and $d_i=D_i^A-D_i^B$ in (5).
A Brouwer fixed point prices both shares simultaneously and solves all
four residual equations at an interior radius. Thus $a,b$ have proper
positive A hazards, and all positive hazards elsewhere are proper.

Finally the waiting value just after A for each $i=a,b$ is
$(Q_i-P_i)/H_i$ by (6). The difference in the numerator is
$$
 (M_i-g_i)p_{m(i)}+
 \sum_{d=j,h}(Z_i(id)-G_{id})q_d^A+O_R((s/K)^2).
$$
All coefficients are strictly positive when the four specified
crossed entries vanish. The leading mate term is at least
$\min_{i=a,b}(M_i-g_i)\gamma s/K$. In the shared B alternative the
quiet forced offer is at most $O_R((s/K)^2)$ because both crossed
pair offers vanish. In the staggered alternative it is zero on either
solo slot. Its waiting value stays positive across the $j$ segment
since any earlier $j$ singleton would have been strictly adverse.
Thus all comparisons hold. They also hold for a sufficiently small
neighborhood of zero in the four crossed joining entries, since each
such changed offer costs at most twice their maximum absolute change
times $s/K$ and the mate term has a strict linear margin. Increase
$K_0$ if necessary, still independently of the fourteen prices.
The geometric rival-survival and pure-time arguments above give
unrestricted terminal Nash in the shared alternative, or arbitrarily
small terminal regret with a common A target in the subdivided one.
All signed row translations and the original uniform conclusion follow.

**Independent one-sided changes in every passive entry and eight more
participating entries.** Start with any fixed reference table satisfying
the conditions on $G$, $M_a,M_b$, and the four crossed pair offers of
$a,b$. The fourteen joining rewards of $j,h$ may again be arbitrarily
selected. Lower any or all of the sixteen native passive higher rewards
by any nonnegative amounts. Raise any or all of the eight rewards
$Z_i(T)$ for $i=a,b$ and $ab\subseteq T$ by any nonnegative amounts.
If at least one of the following four changes is sufficiently large,
the resulting original game has a uniform-equilibrium payoff:
the reduction in $Z_j(ab)$ or $Z_h(ab)$ or the increase in $Z_a(ab)$
or $Z_b(ab)$. The common threshold depends only on the reference table
outside the fourteen free positions. All other changes in the stated
directions are independent and may be larger than the chosen change.

To prove this take $K$ to be the size of any one qualifying change.
Use the same two alternative rosters according to the actual $jh$
participating signs. The reference expansions in (7) now have no
distinguished $x_a x_b$ term before applying the reward changes; all
reference passive entries and scheduled owners' entries are fixed.
Every passive decrease lowers the corresponding unconditional passive
tour receipt with a nonnegative probability coefficient. It alters none
of the forced Quit offers or the share comparisons: the only passive
receipt in $D_i^A$ before A in (5) is a fixed mate singleton. Raising
one of the eight scheduled owners' entries increases only its A Quit
offer; its mate is absent on every other date. In $Gx-KF$ this gives an
additional nonnegative component with coefficient $K(1-H_iH_i^*)$.
Consequently all twenty-four changes add a vector with nonnegative
coordinates to the cone estimate. Each addition is $O(s^2)$ at the
inner boundary for that fixed table; passive higher rewards require at
least two rival stops, and the newly raised forced Quit offers require
at least one rival stop and carry a second rival-stopping factor.

At either marked passive decrease the additional component is at least
$K^2p q/4\ge\gamma^2s^2/4$ after allowing the two possible rival
survival factors of at least one half. At either marked increase
$i=a,b$, write $z=p_{m(i)}$. Its component is at least
$K^2(1-H_iH_i^*)z(1-q_j^A)(1-q_h^A)\ge K^2z^2/4$.
These lower bounds give the outer-radius and normalized-cone estimates
uniformly over all thirty-eight coordinates. On a produced root the
scheduled owners' quiet values $(Q_i-P_i)/H_i$ at the end of A only
increase relative to the reference expression at those same hazards,
while their quiet Quit offers are unchanged. Their subsequent quiet
comparisons follow exactly as before.

Thus the only six higher positions outside these two-sided or one-sided
variations are the two scheduled owners' four crossed pair joins and
their two triple rewards for joining the other matched pair. When one
outsider has nonpositive reward for joining its mate, the staggered
construction permits these last two triple rewards also to increase
arbitrarily: their occurrences at A improve the same A Quit offers and
the outsiders never act together elsewhere. Particular changes in
other directions may have equilibria by different criteria. The
[one-row stationary exterior](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md)
also applies in parts of the high joining reward range. There is no
dominance requirement when outsiders join $a,b$ at A; the reference
payoffs for those outcomes may be very negative. Extending the
passive-price proof to freely responding scheduled owners would require
a replacement for $x_ax_b$ when they cease to share a date.

The original semantic endpoints inspected were
`sSup_range_quittingTerminalPayoff_update_eq_pureTime` in
[BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
The selected-root argument leaves open the choice of the two dated
owners and of the set of players who respond to a joint date when the
joining inequalities fail on an arbitrary W9 completion.
