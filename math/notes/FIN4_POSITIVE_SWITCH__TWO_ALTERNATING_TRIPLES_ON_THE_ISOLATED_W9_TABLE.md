# Two alternating triples on the isolated W9 table

On the [isolated W9 table](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md#an-isolated-negative-response-curve-in-the-fourth-quadrant), use its native singleton matrix and joining increments. Give the recipient $B$ the centered passive receipt $M=Z_B(HC)\ge10^{11}$. Choose $P=Z_C(HB)\in[-7000-1/4,-7000+1/4]$ and $Q=Z_C(AB)\in[4000-1/4,4000+1/4]$ independently, and give $Z_C(HAB)$ **any real value**. Matching participant receipts move with these prices so the joining gains remain fixed. The specified other receipts are those in the linked table. Then a period-two behavioral profile is an original uniform equilibrium for arbitrary signed own singleton levels.

In particular set $M=10^{20},P=-7000,Q=4000$ and own singleton levels one. The [positive-price exclusion](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md#a-positive-price-tail-with-no-stationary-equilibrium) gives strictly positive full stationary regret infimum for every sufficiently positive $Z_C(HAB)$ in these very games. Their sure openings and alternating disjoint-pair equilibria are excluded. For each of these same values the following two proper triple dates work. The [triple followed by a block of solo dates](#every-observer-passive-price-on-the-same-isolated-table) covers all four observer passive prices simultaneously, including pair prices outside this rectangle.

## Physical odds and the six equations

At date I the active players are $H,B,C$, with odds $h,b,c$. At date II they are $A,B,C$, with odds $a,v,w$. Use probability $x/(1+x)$ at odds $x$, and repeat the two dates with independent private randomization. For a row $i$, let $D_i$ be the polynomial in its rival odds whose coefficient at a nonempty coalition $S$ is $d_i(S)$. Since the centered own singleton is zero, the comparison between waiting with next value $U$ and quitting is exactly the rival blank probability times $U-D_i$. Proper mixing therefore requires $U=D_i$. The current value of a proper mixer equals its expected quit offer. Write $q_H,q_A$ for these centered offers in their respective active phases (these two lower-case quantities denote rewards). Direct evaluation gives
$$
 q_H=\frac{bc}{(1+b)(1+c)},\qquad q_A=\frac{999w+vw}{(1+v)(1+w)} .
$$
The two volunteer conditions use their actual passive values on the intervening quiet dates:
$$
\begin{split}
b+c+bc&=\frac{3a-v-w-1000a(v+w)+q_H}{(1+a)(1+v)(1+w)},\\
v+1000w+vw&=\frac{3h-b-c+1000hb+q_A}{(1+h)(1+b)(1+c)}.
\end{split}
$$
Both $B$ and $C$ act at both dates. Equating their required next values to their actual quit offers on the other date gives four further conditions:
$$
\begin{split}
 h+c+hc &=\frac{4w+aw}{(1+a)(1+w)},\qquad
 a+w+aw=\frac{4c+(M+1)hc}{(1+h)(1+c)},\\
 a/10+v+av/10&=\frac{999h+4b+(P+1000)hb}{(1+h)(1+b)},\\
 1000h+b+1000hb&=\frac{-9a/10+4v+(Q+1/10)av}{(1+a)(1+v)}.
\end{split}
$$
The additional quiet guards on dates II and I respectively are
$$
 q_H\ge-3a+v+w+a(v+w)+vw+avw,\qquad
 q_A\ge-10h+b+1000c+hb+40hc+bc+10hbc .
$$
The $M+1$ term matters even for very small positive $c$. The construction scales $c$ inversely with this large passive receipt, retaining its finite contribution to $B$'s own quit offer.

## Existence at specified prices

Put $t=1/M$, and use coordinates $(1000h,Mc/1000,a,b,1000v,1000w)$. The [standalone checker](../experiments/FIN4_W9_TWO_TRIPLES_ON_THE_ISOLATED_CHILD.py) encloses these six coordinates in the radius-$1/1000$ maximum-norm cube centered at
$$
 (2.51555049654356, 1.34729441374972, 3.37414618543977, 
 0.19006710282461, 1.25772114727917, 1.49438709907808).
$$
The displayed finite decimals are exact. In these coordinates $(M+1)c=(1+t)(Mc)$, so each equation extends smoothly to the closed interval $0\le t\le10^{-11}$. Take the six differences above, with the first $B$ residual multiplied by 1000. Call them $F$, with signs in checker order. For the map $x\mapsto x-LF(x)$ the checker proposes a floating inverse of the central $x$-Jacobian at $t=0,P=-7000,Q=4000$, then interprets every entry of $L$ as its exact dyadic value. Interval differentiation and outward-rounded rational arithmetic bound the derivative norm by $0.320$ and the image radius by $0.665/1000$, simultaneously for the entire three-parameter box. This proves a contraction into the displayed cube. The derivative bound implies $L$ is nonsingular, so its fixed point solves all six original equations. All six scaled odds are strictly positive, and at finite $M$ the small physical odds $c$ is also strictly positive. The two quiet margins exceed $10.10$ and $1.32$. Reproduce with `python3 math/experiments/FIN4_W9_TWO_TRIPLES_ON_THE_ISOLATED_CHILD.py` from the repository root.

Every rival deletion leaves geometric absorption per two dates. At each phase the true passive Bellman identity holds, with equality of the forced quit offer precisely where required. Iterating the comparison bounds each deterministic deadline and Never by its prescribed value. Mixed private stopping laws average these same offers. The two-date target is the phase-I payoff, with centered values $q_H$, $v+1000w+vw$, $a+w+aw$, and $a/10+v+av/10$ in order $H,A,B,C$. Restore the signed own singleton in each row on nonempty outcomes. Uniform convergence from terminal rewards to finite average payoffs follows from the geometric tail against all unilateral replacements in each fixed game. This gives one target for all accuracies.

Even an owner deviating alone cannot create both $H$ and $A$ among the rivals of $B$ or $C$. Thus, for each of $i=B,C$, the four raw receipts at $HA$, $HAi$, $HAj$, $HABC$, with $j$ the other member of $BC$, may be replaced independently by arbitrary signed values. This gives eight independent raw coordinates, including both entries of the former $Z_C(HAB)$ shift. The stationary and sure exclusions cited above concern their specified native versions. The equilibrium proof itself tolerates all eight replacements.

## Every observer passive price on the same isolated table

Keep the [native singleton table and joins](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md#an-isolated-negative-response-curve-in-the-fourth-quadrant) for now. **All four observer passive prices** $Z_C(HA),Z_C(HB),Z_C(AB),Z_C(HAB)$ can be chosen independently in the entire real line. For every such choice the original game has a uniform-equilibrium payoff. The value of $Z_B(HC)$ can also be arbitrary. In particular this covers the entire three-price stationary obstruction at $Z_B(HC)=10^{20}$ and $Z_C(HA)=0$, including its positive tail. This proof is analytic and uses a different physical schedule from the two triples above.

Play one proper $ABC$ date with odds $a,b,c$, then a block in which only $H$ acts. Its probability of waiting through that whole block will be $1/(1+h)$. Repeat these two phases. Write $Q=Z_C(AB)$. The three actual quit offers on the triple date, in centered units, are
$$
 Q_A=\frac{(999+b)c}{(1+b)(1+c)},\qquad
 Q_B=\frac{(4+a)c}{(1+a)(1+c)},\qquad
 Q_C=\frac{-9a/10+4b+(Q+1/10)ab}{(1+a)(1+b)}.
$$
The respective increments on the triple date have odds polynomials
$$
 D_A=b+1000c+bc,\qquad D_B=a+c+ac,\qquad D_C=a/10+b+ab/10 .
$$
For each of $A,B,C$, waiting through a solo-$H$ block that precedes the next triple pays $(G_{iH}h+Q_i)/(1+h)$. Thus the three contacts at the triple require $(1+h)D_i=G_{iH}h+Q_i$.

Let $s=b+c$, $u=c/s$, and work on $0<s\le s_* =11/4000$, $0\le u\le1$. Set $c=su$, $b=s(1-u)$ and
$$
 a=\frac{s}{3-1000s},\qquad h=\frac{D_A-Q_A}{3-D_A}.
$$
The first identity makes $H$'s passive numerator on the triple exactly $3a-s-1000as=0$. Thus its payoff after waiting is zero when it has zero continuation on the following block. Its actual join polynomial on the triple is
$$
 D_H=-3a+s+as+bc(1+a)=-999as+bc(1+a)<0.
$$
Indeed $bc(1+a)/(as)\le s(1+a)/(4a)=(3-999s)/4\le3/4$. This is strict even near the small-$s$ limit. The second identity gives $A$'s required contact. Its denominator is positive since $D_A\le1000s+s^2/4<3$. For its numerator, $Q_A\le(999+b)c$ gives $D_A-Q_A\ge b+c=s>0$. In particular all of $a,h$ are positive.

It remains to solve $B$ and $C$ together. Write
$$
 F(s,u)=(1+h)D_B+h-Q_B,\qquad R(s,u)=Q_C-h-(1+h)D_C .
$$
On the edge $u=0$ we have $Q_B=0$, hence $F>0$. On $s=s_*$ one has $a=4s$ and $Q_B<4c\le4s$ for $c>0$, so $F>0$ there as well. On the opposite edge $u=1$ one has $b=0$, hence $Q_C=-9a/[10(1+a)]<0$ and $R<0$ independently of $Q$.

As $s\downarrow0$ the ratios $a/s,h/s$ both tend uniformly to $1/3$ in $u$, and all functions after division by $s$ extend smoothly to that edge for each fixed finite $Q$. The limiting functions are
$$
 F(s,u)/s\ \longrightarrow\ 2/3-3u,\qquad
 R(s,u)/s\ \longrightarrow\ 3(1-u)-2/3 .
$$
In particular for some $\delta>0$ the slice $s=\delta$ has a unique simple zero of $F$ near $u=2/9$ with negative derivative and $R>0$. This follows also by uniform convergence of the $u$-derivatives. The size of $\delta$ may depend on $Q$. Assume that $F,R$ never vanish together. For $\delta\le s\le s_*$ consider the one-dimensional degree of $u\mapsto F(s,u)$ on the open set of $u\in(0,1)$ where $R(s,u)>0$. This degree is constant. Indeed the contributing zeros lie in a compact set away from $u=0,1$ and from $R=0$: use $F>0$ at $u=0$, $R<0$ at $u=1$, and the supposed absence of joint zeros. Local excision on a neighborhood of each compact slice and ordinary homotopy invariance give constancy, without regularity assumptions at intermediate zeros. At $\delta$ the degree is $-1$ and at $s_*$ it is zero. This contradiction gives a simultaneous root. The three exclusion edges and the strictly identified small slice put it at $0<u<1$ with $s>0$. Thus the three triple hazards and $h$ are finite and strictly positive.

At this root all three $D_i$ are positive, and $Q_A,Q_B$ are positive by their formulas. Also $Q_C=h+(1+h)D_C>0$, whatever the original value of $Q$. Choose an integer $N$ and use the same solo-$H$ odds $\omega=(1+h)^{1/N}-1$ on each of $N$ consecutive dates. These $N$ independent trials have the required total survival $(1+\omega)^{-N}=(1+h)^{-1}$. Playing $H$'s proper solo action always earns zero immediately. Waiting also earns zero on every solo date, since $H$'s current passive value at the following triple date is zero. For another player $i$, the value of continuing at any point in the block equals $G_{iH}+(Q_i-G_{iH})(1+\omega)^{-k}$ with $0\le k\le N$ trials remaining. This lies between $Q_i$ and $D_i$. Thus every successor value is at least $\min(Q_i,D_i)>0$. Choose $N$ sufficiently large that $\omega\max(0,d_i(H))\le\min(Q_i,D_i)$ for each of the three players. These are their actual wait comparisons at every individual solo date, including the last. The number of dates is selected after the game and the root, and stays fixed for all requested accuracies at that game.

Every unilateral replacement leaves positive rival absorption probability per cycle. The same Bellman and geometric argument as above establishes the actual fixed target, equal to the original signed own singleton vector plus $(0,Q_A,Q_B,Q_C)$ at the triple entrance. This is an original uniform payoff throughout the full price ranges asserted.

The following raw-coordinate freedoms hold simultaneously. Each of $i=A,B,C$ faces only subsets of the other two triple players, or $H$ alone. For each such recipient the six raw terminal receipts where $H$ and at least one of those two rivals are present can be set independently, whether or not $i$ itself joins. This leaves eighteen raw entries wholly unexposed, including $Z_B(HC)$ and its matched participant. In addition the three raw pair participations $r_i(iH)$ can be chosen arbitrarily before selecting $N$, since they affect only the idle comparison on the subdivided solo dates. The price $Q$ for $C$ facing $AB$ is unrestricted at fixed joining gain on $AB$. The other three observer higher passive prices are included in the eighteen unexposed entries. This result keeps the singleton matrix and other specified coordinates fixed; it does not free an entire arbitrary recipient row or a complete strict joining word.

## Two negative volunteer prices at every hard W9 singleton matrix

Use any hard W9 singleton matrix in the labels with reciprocal favorites $HA,BC$. Thus $p=G_{HA}$ and $q=G_{AH}$ are positive, all four comparisons between these two pairs in either direction are negative, and $G$ admits a vector with strictly positive singleton welfare. Write $\alpha_j=-G_{Hj}>0,\ \beta_j=-G_{Aj}>0$ for $j=B,C$. Use the actual centered finite-participation receipts $J_i(j)=G_{ij}+d_i(j)$. Impose the following strict comparisons:

- $d_H(A)<0$ and $d_H(j)+\alpha_j d_H(A)/p<0$ for $j=B,C$. In particular all three negative singleton joining gains in row $H$ suffice.
- $J_A(B),J_A(C)>0$.
- $d_B(A),d_B(C),d_C(A),d_C(B)>0$.

Fix the remaining joining data and the three passive entries $Z_H(BC),Z_H(ABC),Z_A(BC)$. There is a finite $K_0$ for which *every independently chosen* pair
$$
 Z_H(AB)=-K_B,\qquad Z_H(AC)=-K_C,\qquad K_B,K_C\ge K_0
$$
gives an original uniform payoff. All **eleven other higher passive entries** may be assigned arbitrarily after the cutoff and after $K_B,K_C$. The cutoff is uniform over them. They are all eight higher passive receipts of $B,C$ and the three in $A$ containing $H$. The eighteen unexposed raw entries and three joins against solo $H$ described above can also follow the cutoff. In particular the only exposed joining gains in row $C$ are at $A,B,AB$. The two singleton gains here are positive; its gain on $AB$ may have either sign and can precede the cutoff. None of these hypotheses restricts the original signed own levels.

The singleton part of this proof uses the Schur matrix $S$ of the $(H,A)$ block in $G$ on the $(B,C)$ leaves. Explicitly
$$
 S_{ij}=G_{ij}+G_{iA}\alpha_j/p+G_{iH}\beta_j/q.
$$
Its diagonal is negative. Both off-diagonals are positive by applying $Gx\gg0$ with $x>0$ and eliminating the lower bounds on the two core coordinates in the two leaf inequalities. Its determinant is $\det G/(-pq)<0$ on the hard branch. Equivalently one can use the [hard reciprocal-core reduction](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md). These give the requisite degree at the blank end for every choice of hard singleton magnitudes in this column.

Use the same triple $ABC$, then split solo $H$. For each $u\in[0,1]$ let $b=(1-u)s,c=us$ and put
$$
 L(s,u)=p-[K_B(1-u)+K_Cu]s+Z_H(ABC)u(1-u)s^2 .
$$
Its first positive zero $s_0(u)$ is continuous, and at most $2p/\min(K_B,K_C)$ for all sufficiently large cutoffs. Indeed it decreases strictly up to this bound and changes sign by the time $s=2p/[K_B(1-u)+K_Cu]$. On $s=\tau s_0(u)$ for $0<\tau<1$ put
$$
 a=\frac{\alpha_B b+\alpha_C c-Z_H(BC)bc}{L(s,u)},\qquad
 h=\frac{D_A-Q_A}{q-D_A}.
$$
Here and below $D_i$ is the actual joining polynomial against the other two triple players and $Q_i$ the actual immediate centered quit offer against them. The choices make $H$'s passive value zero and give the true $A$ contact. Independently of all eleven free prices, uniformly for this strip, $a>0$, $a\ge c_0s$ for some $c_0>0$, and $h>0$ with $h/s$ bounded. In fact $Q_A$ is strictly positive for small $s$ by its two strict first-order participation coefficients, and
$$
 D_A-Q_A=\beta_B b+\beta_C c+O(s^2),\qquad q-D_A=q+O(s).
$$
The errors use only the fixed $A$ data. The three joining polynomials $D_A,D_B,D_C$ are positive. For instance $D_B=a[d_B(A)+c\,d_B(AC)]+c\,d_B(C)$ has its coefficient of $a$ uniformly positive at small $s$, even when $a$ grows without bound. The identical bound in $C$ uses its fixed $d_C(AB)$. All three split-date guards can therefore be met once the contacts hold, since at a $B$ or $C$ contact $Q_i=(1+h)D_i-G_{iH}h>0$.

For $H$'s idle guard, $L\le p$ and the numerator for $a$ is $\alpha_B b+\alpha_C c+O(s^2)$. The strict linear comparisons of row $H$ imply, for some $\epsilon>0$,
$$
 d_H(A)a+d_H(B)b+d_H(C)c\le-\epsilon(a+s)
$$
at all sufficiently small $s$. To see this, reserve a small negative multiple of $a$, then use the lower bound $a\ge(\alpha_B b+\alpha_C c-O(s^2))/p$ in the remainder. The higher joining monomials have size $O(as+s^2)$ with fixed coefficients. This proves $D_H<0$ uniformly up to the unbounded-$a$ end without requiring signs on those four higher gains.

The two residuals to be solved are
$$
 F=(1+h)D_B-G_{BH}h-Q_B,\qquad R=Q_C+G_{CH}h-(1+h)D_C .
$$
On $u=0$, the expression for $F$ reduces to
$$
 \frac{a}{1+a}[d_B(A)a-G_{BA}]+h[d_B(A)a-G_{BH}]>0.
$$
On $u=1$, $R$ reduces to
$$
 \frac{a}{1+a}[G_{CA}-d_C(A)a]+h[G_{CH}-d_C(A)a]<0.
$$
In particular the finite $d_C(A)$ term on this latter face has its actual sign. As $\tau$ tends to one, $a$ tends to infinity uniformly in $u$ for the fixed two volunteer prices, since the numerator has a positive minimum there and $L$ tends uniformly to zero. The bound $D_B\ge a\,d_B(A)/2$ now yields $F>0$ on a common top edge $\tau_*<1$. The quit offer $Q_B$ is an expectation of the fixed table's finitely many rewards and hence bounded even when its pair price is enormous. **This top edge is chosen after the free prices.** The ability to take arbitrarily large $a$ for the already fixed $K_B,K_C$ is what lets the lower cutoff on these prices precede the other eleven.

At the blank end the limits of $a/s,h/s$ are respectively $(\alpha_B(1-u)+\alpha_C u)/p$ and $(\beta_B(1-u)+\beta_C u)/q$. The leading terms of $F/s,R/s$ consequently are
$$
 -S_{BB}(1-u)-S_{BC}u,\qquad S_{CB}(1-u)+S_{CC}u .
$$
At the unique zero of the first, its derivative is negative and the second is positive by $\det S<0$. All the normalized expressions extend smoothly to $\tau=0$ for each fixed finite table. The same degree on the open $R>0$ part of a small-to-top strip therefore yields three strictly positive triple odds with $F=R=0$. Splitting solo $H$ and restoring signed original payoffs follows as in the preceding section. The [conditional mixed-cycle/solo-mesh theorem](../../UniformEquilibrium/Quitting/Cycles/MixedCycleUniformPayoff.lean) supplies a checked consumer for data fulfilling its physical hypotheses; the existence arguments and original-data comparisons in this section are ordinary mathematics.
