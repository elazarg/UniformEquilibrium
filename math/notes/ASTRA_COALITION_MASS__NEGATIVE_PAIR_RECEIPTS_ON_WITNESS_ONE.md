# Negative pair receipts throughout the hostile-singleton interval on W1

**Status.** At the printed W1 matrix and throughout the singleton region $S\ge0$ computed below, nine quiet-entry sign conditions suffice while the other 35 higher receipts range independently over all real numbers, including both pair-participant receipts. At every hard W1 magnitude one half-plane construction allows 38 unrestricted higher receipts, and a complementary construction does so where S is nonnegative. This is ordinary mathematics.

In printed W1 labels, at every strict singleton magnitude and all signed own levels, the original four-player game has a uniform-equilibrium payoff under the following conditions on the centered rewards $Z$.

* For each $a\in\{0,1\}$ the receipt $J_a=Z_a(01)$ is at least its foreign singleton $G_{a,1-a}$. Both receipts can be strictly negative.
* For each $j\in\{2,3\}$ the three receipts $Z_j(0j),Z_j(1j),Z_j(01j)$ are nonpositive.
* The three receipts $Z_i(i3)$ for $i=0,1,2$ are nonpositive.

The other 33 higher rewards are independently arbitrary, including both spectator receipts at $01$ and every reward from joining player 2 on its solo phase. There is an absorbing pair-and-solo calendar, or a three-owner alternative, for the strict active inequalities. Equality follows by closedness of the original uniform-payoff existence set. The complete W1 class remains open.

## The original pair-and-solo equations

Use the [fourteen-class construction and its positive-axis reduction](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md). If its singleton exits already give UE, nothing more is needed. On its hard W1 branch use the original printed labels and write
$$
 G_{01}=-a,\quad G_{10}=-d,\quad G_{02}=-b,\quad G_{12}=-k,\quad
 G_{03}=c,\quad G_{13}=f,\quad G_{23}=-i,\quad G_{32}=l,
$$
where these eight letters are positive. Also $G_{20}<0<G_{21}$ and $G_{30},G_{31}<0$. Assume first $J_0>-a,J_1>-d$. Put $R=\min(c/b,f/k)$, take $0\le r\le R$, $0<t<1$, $s=rt/(1+rt)$, and $U=(1-s)(1-t)$. The three phases in chronological order are $A=01$, $B=2$, $C=3$. The odds of 0 and 1 in $A$ are $x,y$, and the two solo hazards are $s,t$. Solve
$$
 (a+J_0)y-UJ_0y/(1+y)=t(c-br)/(1+rt),\qquad
 (d+J_1)x-UJ_1x/(1+x)=t(f-kr)/(1+rt).
$$
Their scalar derivatives are bounded below by $\min(a,a+J_0)$ and $\min(d,d+J_1)$, respectively. Solutions are nonnegative, unique, continuous, and $x/t,y/t$ extend continuously to $t=0$ with limits $X=(f-kr)/d,Y=(c-br)/a$. Put $P_j=Z_j(01)$ for $j=2,3$. The remaining fields are
$$
 F_3=-G_{30}x-G_{31}y-ls-P_3xy,\qquad
 F_2=(1+x)(1+y)it/(1-t)-G_{20}x-G_{21}y-P_2xy .
$$
At an interior simultaneous root these are precisely the actual Wait equalities with $V_2(A)=it/(1-t)$ and $V_3(A)=0$. On the bottom as $t\downarrow0$, $F_3/t$ tends to an affine function of $r$, strictly positive on the left and strictly negative on the right, with a unique interior root where the limit of $F_2/t$ is strictly negative. These are exactly the hard positive inverse-column consequences checked in the fourteen-class proof; the limiting fields contain neither joining receipt. At the top $F_2>0$ uniformly for $t$ sufficiently close to one, since the odds are bounded at fixed prices.

If the left side $r=0$ has $F_3=0,F_2\le0$, use the previous three-owner exit on $013$. Its actual omitted-2 value at $A$ is at least $it/(1-t)$, so its continuation after $A$ is nonnegative. The solo 3 date is kept physical. At that date owners 0 and 1 have values $(a+J_0)y,(d+J_1)x\ge0$ by their Wait equations at $A$. Thus the three nonpositive joining receipts against 3 suffice even at negative $J_0,J_1$. The two quiet owners at $A$ have nonnegative values by the same calculation. Every other offered receipt is priced as in the original proof.

## A return when the right side crosses the downward ray

If $c/b\le f/k$ the right side has $y=0$ and $F_2>0$, because $G_{20}<0$. If $f/k<c/b$ it has $x=0$. Write $K=lR/(-G_{31})>0$. With the odds of player 0 still zero, define
$$
                  y_*(t)=Kt/(1+Rt).
$$
This is the unique odds for player 1 equating $F_3$ to zero. Along this curve the sign of $F_2$ equals the sign of
$$
             i[1+(R+K)t]-G_{21}K(1-t).
$$
It increases strictly and is positive at $t=1$. Suppose the actual right edge has $F_3=0,F_2\le0$ at a height $t_0>0$. The odds there equal $y_*(t_0)$, and the last displayed linear expression has a root $t_*\in[t_0,1)$. For every $t\ge t_0$, the indifference odds $y(R,t)$ computed from the scalar equation are at least $y_*(t)$. Indeed the sign of $y(R,t)-y_*(t)$ is the sign of
$$
 (c-bR)/K-a-J_0(1+R+K)t/[1+(R+K)t].
$$
It starts strictly negative by the bottom sign of $F_3$. To equal zero at $t_0$ it must be increasing, which forces $J_0<0$. Thus the asserted inequality persists.

Now keep 0 quiet, use player 1 alone with odds $y_*(t_*)$ at $A$, and retain the two solo dates $B,C$. The honest recursions for 1,2,3 hold: the right-edge identity $f-kR=0$ is the solo-1 indifference condition, and the two scalar equalities just proved are precisely the other two active equations. Let $W_0(A)$ denote the actual value to 0. Eliminating its following two Wait recursions gives
$$
 [1+y_*-U]\,[W_0(A)-J_0 y_* /(1+y_*)]
   = t_*(c-bR)/(1+Rt_*)-(a+J_0)y_*+UJ_0y_* /(1+y_*)\ \ge0 .
$$
Here $U,s$ are evaluated at the constructed date probabilities. The sign follows by the monotone scalar equation and $y_*\le y(R,t_*)$. This is the actual first-date quiet comparison. Also $W_0(B)=(1+y_*)W_0(A)+a y_*\ge(a+J_0)y_*>0$. Then $W_0(C)=(W_0(B)+bs)/(1-s)>0$. Thus 0 really can wait in both later phases. All other quiet tests below remain valid with these actual odds.

If neither side has already given its alternative, take finite bottom and top cuts as in the fourteen-class proof. Right and left edges avoid the downward vertical ray and the bottom crosses it with opposite endpoint sides and strictly negative second coordinate at every zero of the first. The top has positive second coordinate. The same boundary winding supplies an interior simultaneous root. This argument allows either sign of $P_2,P_3$ at unbounded finite magnitude.

## Deviations at the physical last date

In the interior case the two quiet owners at $A$ have nonnegative values and face nonpositive entering awards. The same holds in the right alternative for owners 2 and 3, while 0's quiet comparison there was checked separately. For both pair owners at an interior root the $B$ values are $(a+J_0)y,(d+J_1)x\ge0$. They receive strictly negative singleton 2 rewards. Their $B$ Wait recursions therefore imply nonnegative $C$ values independently of the size of the negative $A$ payoffs. In the right alternative the active solo 1 has $V_1(B)=0$ and $V_1(C)=ks/(1-s)>0$; the omitted 0 was handled above. Owner 3's values at $B,C$ are $ls,0$, while 2 mixes in $B$ at zero and has $V_2(C)=0$. The omitted-2 variant has the weak inequalities already recorded.

Keep the whole $C$ hazard on a single physical date. The three quiet players have nonnegative value on that date and nonpositive immediate Quit offers by hypothesis. In contrast, their continuations *after* that date may be negative. Split only $B$ into $n$ dates with equal conditional hazards of total exit $s$. At every intermediate date a quiet owner's value interpolates its two nonnegative endpoint values, and its immediate offer is bounded above by the largest absolute fixed entering reward times $1-(1-s)^{1/n}$. Player 2 remains indifferent throughout a nonempty solo block. The aggregate first-exit law is exactly invariant in $n$. Every unilateral replacement faces geometric rival absorption per period, in all three constructions. The Bellman deadline bound therefore gives vanishing full terminal regret, and the fixed target transfers to ordinary finite-horizon UE for all signed own levels. This is the same error estimate as in the fourteen-class proof, applied only to $B$. For a boundary value $J_0=-a$ or $J_1=-d$ approximate both by strictly larger receipts at the fixed original singleton data; boundedness, payoff Lipschitz continuity and subsequence selection give a fixed uniform payoff at the limit.

## Scope of the gain

At every hard W1 magnitude fix own levels with one positive entry. Begin with the [zero-participation completion excluding stationary play and every physical sure opening](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md#the-physical-refusal-guard-and-recurrent-proper-joint-dates). Its positive stationary regret gap, compulsory collision and sure-opening exclusion all persist in a neighborhood of its higher rewards. Within that neighborhood choose both $J_0,J_1$ strictly negative and close enough to zero that they strictly exceed the hostile singleton comparisons. Make the nine specified quiet joining receipts strictly negative by arbitrarily small changes, and all four grand entries strictly positive. This leaves a full-dimensional open set with an ordinary UE by the theorem. Its equilibrium requires nonstationary play and a physical collision.

The earlier fourteen-class criterion permits only the pair $01$ on W1 and requires nonnegative active pair receipts, so neither ordering works here. Positive grand entries for every owner exclude supportwise lowness on the full support. On a sufficiently small neighborhood of the starting table every outsider hostile to a singleton strictly prefers its zero-nearby joining receipt to the hostile singleton; thus the singleton interval test fails for every owner. A proper pair solution would be stationary, and the remaining sure-pair solver needs a physical sure opening. Thus all six [complete named-pair tests](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair) fail as well. These are specific separations; other constructions on particular tables have not all been classified.

The [independent review and stronger last-date bounds](../feedback/ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE__BY_ASTRA_NEUTRAL_DATES.md) verify the W1 argument and give a second construction by ASTRA_NEUTRAL_DATES. I checked the latter's guard directly: at prefix exit $e=\theta t$ the residual Wait value times $1-e$ is $V_i(C)-eG_{i3}$, and the corresponding Quit offer times $1-e$ is $(t-e)Z_i(i3)$. On the repaired right edge the actually silent row's negative $J_0$ preserves the direction of the lower bound used there. This permits all three original last-date sign tests to fail strictly on the same nonstationary examples.

## Which other singleton classes admit the repaired right edge

Use any of the fourteen role assignments in the [earlier census](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md#which-classes-support-the-period). In these labels $G_{12}=e$ has either sign and the four entries $G_{20},G_{21},G_{30},G_{31}$ need no prescribed signs. Replace the second scalar right-hand side by $t(f+er)/(1+rt)$ and put $R=c/b$ for $e>0$, keeping the old minimum formula if $e<0$. The indispensable bottom signs on the hard branch are exactly those proved in the cited census for these fourteen classes.

At $r=R$ a tied vanishing of both odds has $F_2>0$. Otherwise let $u$ be the remaining possible active owner in $01$, $v$ its mate. Write $B_v=G_{v2}$, $C_v=G_{v3}$ and $a_v=-G_{vu}>0$. A right-side downward-ray crossing requires $G_{3u}<0$ and $G_{2u}>0$, by $F_3=0$ and $F_2\le0$. In the argument above substitute $K=lR/(-G_{3u})$ and the actual sole-$u$ odds for $y_*$. The two decision expressions become
$$
 i[1+(R+K)t]-G_{2u}K(1-t),\qquad
 (C_v+B_vR)/K-a_v-J_v(1+R+K)t/[1+(R+K)t].
$$
The first increases strictly, the second starts negative and crosses only if $J_v<0$. Hence the same actual omission of $v$ works. Its $A$ Wait guard has exactly the same scalar residual and positive multiplier. Its $B$ receipt is at least $(a_v+J_v)y_*$, where $y_*$ denotes the remaining owner's odds. The active $u$ is indifferent since $G_{u3}+G_{u2}R=0$. The left edge, bottom and top require no further changes.

If $G_{12}<0$ all of the original W1 conclusion with 33 unrestricted entries holds verbatim, since the nonnegative values at the start of $C$ followed solely from the sign of the two receipts at singleton 2. Both active joining receipts may range down to their hostile singletons. The printed classes are W1, W3, W5, W6 and W8. This can be checked with the eight signs displayed in the W1 equations above, through the same 24-permutation loop in the earlier census.

For $e=G_{12}>0$, retain $J_1\ge0$ and allow $J_0\ge G_{01}$. All the same conclusions then hold: on any branch with 1 active its $A$ value is nonnegative and so is $V_1(C)=tf+(1-t)V_1(A)$. On the repaired right edge only 0 can remain active, and omitting 1 requires $J_1<0$, so that edge repair never arises under the stated condition. This supplies the unilateral negative interval on the other nine of the fourteen masks.

There is also a two-negative version on these nine masks using two physical solo dates. Take $J_0>-a,J_1>-d$ and replace the corresponding solo guards by the following raw bounds. Require all three entering awards against solo 2 to be nonpositive, require $Z_0(03), Z_2(23)\le0$, and require
$$
 Z_1(13)\le f+\min(J_1,0)(f+eR)/\min(d,d+J_1).
$$
Keep the six $A$ quiet conditions. For any equality-solution odds $x$ the scalar slope bound gives $x/t\le(f+eR)/\min(d,d+J_1)$. Thus $V_1(C)/t=f+(1-t)V_1(A)/t$ is bounded below by the displayed right-hand side. If 1 is omitted at the repaired edge its actual $A$ value is at least $J_1q(x_*)$ and $x_*\le x(R,t)$, with $J_1<0$, so the same lower bound holds. All $B$ values of quiet owners are nonnegative, including the omitted owner's value proved above. At $C$ the other two quiet tests still have nonnegative assigned values. Keeping both solo dates physical therefore yields an exact period for the selected root. This last bound may diverge negatively as $J_1$ approaches $-d$; no finite endpoint claim is made there for a fixed $Z_1(13)$ by this argument.

## Below a hostile singleton, separate the two physical quit dates

Back in the printed W1 labels choose either order $(u,v)$ of $(0,1)$. Write $J_w=Z_w(01)$ for either owner. The following nine **pair** inequalities suffice for an original uniform payoff:
$$
 J_v\le G_{vu},\qquad J_u\le0,\qquad
 Z_2(2v)\le G_{2v},\qquad Z_2(2u),Z_3(3u),Z_3(3v)\le0,
 \qquad Z_i(i3)\le0\quad(i=0,1,2).
$$
The other 35 higher entries, including every triple and grand receipt, every passive pair receipt and every receipt for joining the solo mover 2, are independently arbitrary (the latter refers to the receipts of 0,1,3 when 2 quits). When $u=0,v=1$, the allowance $G_{21}$ is positive. On the hard positive-axis branch the construction always gives four proper solo phases in this order. For $u=1,v=0$, the allowance $G_{20}$ is negative and the only alternative construction has three proper solo phases.

Here are the actual exit laws; they depend only on the singleton matrix. Normalize the within-period first-exit masses by setting the mass at the last solo 3 equal to one. Write $r$ for the mass at the preceding solo 2 and $M_u,M_v$ for the earlier singletons. A positive mass vector and a scale $0<\rho<1$ prescribe an actual infinite calendar: in period $n\ge0$ take the four masses proportional to $\rho^n(M_u,M_v,r,1)$ and divide by the total infinite sum. At each date the owner's hazard is the mass divided by all remaining mass. Each owner then quits alone at its date with strictly proper hazard. Indifference of a solo owner $i$ is precisely that its own future singleton payoff sum through its next visit is zero. Thus the following four scalar tests suffice for the owner equalities:
$$
 G_{uv}M_v+G_{u2}r+G_{u3}=0,\quad
 \rho G_{vu}M_u+G_{v2}r+G_{v3}=0,\quad
 \rho(G_{2u}M_u+G_{2v}M_v)+G_{23}=0,\quad
 G_{3u}M_u+G_{3v}M_v+G_{32}r=0 .
$$
Set $a_j=-G_{j,k}>0$ for the other core owner $k$, $b_j=-G_{j2}>0$, $c_j=G_{j3}>0$, and $d_j=-G_{3j}>0$ for $j=u,v$. Let $i=-G_{23}>0$, $l=G_{32}>0$. The positive W1 inverse column $G^{-1}e_2$ supplies a point $r_0$ with the first, second and fourth equations true at $\rho=1$ and the left side of the third strictly positive: divide its four coordinates by its coordinate at 3. In particular $r_0<R=\min(c_u/b_u,c_v/b_v)$.

For $r_0\le r\le R$ set
$$
 M_v=(c_u-b_ur)/a_u,\qquad M_u=(lr-d_vM_v)/d_u,\qquad
 \rho=(c_v-b_vr)/(a_v M_u).
$$
Here $M_u$ is strictly increasing from a positive value, $M_v$ strictly decreases, and $\rho$ strictly decreases from one. On the open interval they are all positive. At the starting point $H(r)=\rho(G_{2u}M_u+G_{2v}M_v)-i>0$. If $H(R)<0$, the intermediate value theorem produces a strictly interior four-solo solution. If $\rho(R)=0$ then $H(R)=-i<0$. If $M_v(R)=0$ and $u=0$, then $G_{20}<0$ also gives $H(R)<0$. This proves four strictly proper phases for the order $0,1,2,3$.

The remaining possibility has $M_v(R)=0$, $G_{2u}>0$, $H(R)\ge0$, so $u=1,v=0$. Keep $r=R$, $M_u=lR/d_u$, and set $\rho_*=i/(G_{2u}M_u)\le\rho(R)<1$. This gives the three genuine indifferences of the active owners $u,2,3$. At the location immediately after $u$ the quiet owner $v$ has nonnegative assigned value. Its unnormalized future singleton receipt over one turn, starting with solo 2 and ending with the following solo $u$, equals
$$
 c_v-b_vR-\rho_* a_v M_u\ge0.
$$
The successive turns are geometric; their common positive normalizer does not alter the sign. No owner acts at the omitted date.

To verify all deviations in the four-solo case denote phases by $A=u,D=v,B=2,C=3$, with native values $V_j$. A mixing owner has value zero at its own phase and the following phase. In particular $V_u(D)=V_v(B)=V_2(C)=V_3(A)=0$. At $A$ the late partner $v$ earns its negative singleton $G_{vu}$ times the $u$ hazard and its Quit offer is $J_v$ times that hazard. At $D$ the early partner $u$ has value zero and its offer is the $v$ hazard times $J_u$. For observer 2 the $D$ value is exactly the $v$ hazard times $G_{2v}$, while $V_2(A)>0$ follows from $V_2(C)=0$ and $G_{23}<0$. For observer 3 its $A$ value is zero; $V_3(D)>0$ follows from $G_{3u}<0$ and its zero $A$ Wait value. These are precisely the four stated quiet bounds for 2 and 3 at the first two phases. The $B$ values for $u,v,3$ are nonnegative: $V_u(B)>0$ follows from $V_u(D)=0$ and $G_{uv}<0$, $V_v(B)=0$, and 3 gets its positive singleton-2 receipt or its zero value at $C$. The values for $u,v$ at $C$ are then nonnegative since both dislike singleton 2. The three quiet players at $C$ therefore obey their nonpositive joining tests. Subdivide only $B$ exactly as in the original proof. In the three-owner alternative $V_v(B)\ge0$ was proved directly, so its $A$ guard is still ensured by $J_v\le G_{vu}$, and its $C$ value stays positive. All the other comparisons persist with the $D$ phase omitted. Each law absorbs geometrically after any one deletion; splitting $B$ leaves the first-exit distribution fixed.

Before the further improvements below, fix the six quiet first-date and three quiet last-date bounds of the opening W1 result and strengthen $Z_2(02)\le0$ to $Z_2(02)\le G_{20}$. Then:

| Position of $J_0,J_1$ relative to $G_{01},G_{10}$ | Covered by these constructions |
| --- | --- |
| Both at or above their foreign singletons | The joint $01$ date works with no upper bounds. |
| Both at or below | The order $0,1,2,3$ works. The strengthened $02$ guard is unnecessary for this order. |
| $J_0\ge G_{01}$ and $J_1\le G_{10}$ | The order $0,1,2,3$ works whenever $J_0\le0$. For $J_1<G_{10}$ and $J_0>0$ these tests leave a gap. |
| $J_0\le G_{01}$ and $J_1\ge G_{10}$ | The reverse order works whenever $J_1\le0$. For $J_0<G_{01}$ and $J_1>0$ these tests leave a gap. |

At equality either applicable construction may be used. Without the strengthened $02$ guard the reverse-order conclusion has only its stated scope. In the lower half-planes certified by a solo order the two triple quiet tests at $01$ can both be dropped and can fail by arbitrarily large amounts. The calculations for the original all-four-solo case also give exact quiet guards at any known aggregate phase, so the displayed uniform bounds need not be necessary on an individual table.

## All active joining prices at the printed matrix and a magnitude region

There are two improvements to the preceding table. The first, pointed out by ASTRA_NEUTRAL_DATES, applies at **all** hard W1 magnitudes when $J_1\le G_{10}$. In the order $0,1,2,3$ the entire second phase $D=1$ can be diffuse. Its endpoint values at $D,B$ are nonnegative for every observer: for 0 they are zero and positive, for 2 they are the $D$ hazard times $G_{21}>0$ and zero, and for 3 they are both positive. Thus arbitrarily small substeps give the same uniform deadline estimate as on $B$, independent of all three receipts for joining 1. In particular **$J_0$ is an arbitrary real number**. The guard for $J_1$ at the initial physical 0 is unchanged. This proof needs only $J_1\le G_{10}$, $Z_2(02),Z_3(03)\le0$, and $Z_i(i3)\le0$ for $i=0,1,2$. The remaining **38** higher entries are unrestricted.

Here is a separate improvement in the opposite half-plane. Write
$$
 R=f/k,\qquad M=lR/(-G_{31}),\qquad
 \rho=i/(G_{21}M),\qquad S=c-bR-a i/G_{21}.
$$
The W1 positive-axis condition $G^{-1}e_0>0$ and $\det G>0$ give $\det G_{123,123}>0$, exactly $fG_{21}l-ki(-G_{31})>0$, so $0<\rho<1$. These hard-magnitude facts are in the [W1 axes](CODEX_ESCAPE_ATTACK__UNION_SUBLEVEL_AND_PHYSICAL_RETURN_ON_WITNESS_ONE.md#a-two-dimensional-price-maximum-with-a-designated-debtor). Repeat the private solo calendar $1,2,3$ with normalized within-tour exit masses $(M,R,1)$ and tour scale $\rho$. For 1 the active equation is $-kR+f=0$, for 2 it is $-i+\rho G_{21}M=0$, and for 3 it is $G_{31}M+lR=0$. Each owner is indifferent on its scheduled date.

For the omitted owner 0, the unnormalized infinite-sum value upon reaching the solo 2 equals $S/(1-\rho)$: each turn starting there contributes $-bR+c-\rho aM$. The sign of its assigned value at solo 3 is always strictly positive. Indeed the corresponding first-turn contribution is $c-\rho(aM+bR)=c-(a+b(-G_{31})/l)i/G_{21}$. For $z=G^{-1}e_0>0$, row 2 gives $z_1/z_3> i/G_{21}$ since $G_{20}<0$, row 3 gives $z_2/z_3>(-G_{31})z_1/(l z_3)$ since $G_{30}<0$, and row 0 gives $c>a z_1/z_3+b z_2/z_3$. This proves the strict sign without additional size assumptions.

If $S\ge0$, at date 1 the omitted player gets at least its foreign singleton $-a$ times the scheduled hazard by waiting, and hence never gains there if $J_0\le-a$. Both endpoints of the solo-2 phase have nonnegative values for the observer 0; the same is true for owners 1 and 3 by their active indifferences and singleton signs. Diffuse this phase. At solo 1, owner 2 has strictly positive assigned value since its value at solo 3 is zero and singleton 3 is hostile. Owner 3 has zero value at solo 1. Thus $Z_2(12), Z_3(13)\le0$ suffice at that date. At solo 3 the passive owners 0 and 1 have nonnegative value and 2 has zero value. The same three final guards work. Nothing involves $J_1$ because 0 never quits on play. Therefore if $S\ge0$ and $J_0\le G_{01}$ one only needs $Z_2(12),Z_3(13)\le0$ and $Z_0(03),Z_1(13),Z_2(23)\le0$. Here too there are just six inequalities in the entire higher table and **38** unrestricted coordinates.

Combining the two half-planes with the joint-$01$ result gives a single product family: at **every hard W1 magnitude with $S\ge0$**, let the six joining receipts of 2 and 3 on the $01$ date and the three joining receipts at solo 3 be nonpositive. Both $J_0$ and $J_1$ then range independently over **all real values** along with the original 33 unrestricted coordinates. This includes the printed W1 magnitude, where $S=3-2-1/2=1/2$. There is no strengthened $Z_2(02)\le G_{20}$ guard in this conclusion. For arbitrary hard W1 magnitude with the same nine sign guards, only $J_0<G_{01}, J_1>G_{10}$ needs a further test; in this remaining region $J_1\le0$ is already covered when the stronger $02$ guard is available.

At $S<0$ one can still use the three-owner calendar itself on part of the missing region. On the physical solo 1 and solo 2 dates the omitted owner's value divided by the respective current hazard is exactly $-a+S/[(1-\rho)M]$ and $S/[(1-\rho)R]$. These are the two finite thresholds on $J_0$ and $Z_0(02)$, respectively. If both comparisons hold, keep solo 2 physical. The new quiet guard for 1 at solo 2 is $Z_1(12)\le0$ and that for 3 is $Z_3(23)\le G_{32}$, directly from their zero values at the immediately adjoining own phases. All previous quiet comparisons at 1 and 3 still work. Thus sufficiently negative $J_0$ can also handle arbitrary $J_1$ at $S<0$, with the stated true costs at the solo-2 date. When $S<0$ and $J_0$ lies strictly between its new threshold and $G_{01}$ the displayed three-owner prescription fails the actual 0-deadline at solo 1. This failure does not exclude other prescriptions.

For a strict hard calibration on the uncovered side, change only $G_{13}$ in the printed W1 matrix from 2 to 3. The [census checker](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) gives `actual_axis(g,canonical(g))` true and `has_triangle(g)` false. Here $(R,M,\rho,S)=(3,6,1/12,-1/2)$, so the two physical thresholds are $J_0\le-12/11$ and $Z_0(02)\le-2/11$. For example $J_0=-21/20$, $J_1=1$ and $Z_0(02)=0$ defeat both of these actual waiting tests on this particular child calendar. Other entries are free for this negative test. It certifies the limitation of this construction only.

## A different joint pair at the invaded child with negative S

Assume hard W1 magnitudes with $S<0$. For the original game repeat **joint $02$, solo $3$, solo $1$**, with all four owners mixing properly at their named date. Write $J=Z_0(02)$, $K=Z_2(02)$, $P_1=Z_1(02)$ and $P_3=Z_3(02)$. Let $p=-G_{20}>0$, $g=G_{21}>0$, $d_0=-G_{30}>0$, $d_1=-G_{31}>0$, with $a,b,c,d,f,k,i,l$ as above. The following sufficient original receipt comparisons allow $J_1=Z_1(01)$ to be positive and $J_0=Z_0(01)$ arbitrarily negative:
$$
 J\ge0,\quad -p<K\le0,\quad P_3\le0,\quad J_0\le-a,\quad
 Z_1(12)\le-\max(J_1,0)l/d_0,\quad Z_1(012)\le0,
$$
$$
 Z_3(03),Z_3(23),Z_3(023)\le0,\qquad
 Z_0(03), Z_1(13), Z_2(23), Z_2(12), Z_3(13)\le0.
$$
Thus **29 higher coordinates do not enter a single hypothesis**, and a further coordinate $J_1$ may be chosen before imposing its one comparison. This is a specific original return on part of the previously uncovered $S<0$ half-plane. Other completions remain open.

Let $A=02,C=3,B=1$ in cyclic order, with $02$ odds $x,y$ respectively and solo hazards $t,s$ respectively. Put $r=s(1-t)/t$, so $t=s/(r+s)$ for $s\in(0,1)$. Write $U=(1-s)(1-t)$, $D=(1+x)(1+y)$. At $A$ the two active Quit offers are $J y/(1+y),K x/(1+x)$. Waiting instead sets $V_0(C)=(b+J)y$, $V_2(C)=(p+K)x$. The following two actual Wait recursions then reduce to
$$
 y[b+J(1-U/(1+y))]=t(c-ar),\qquad
 x[p+K(1-U/(1+x))]=t(gr-i).
$$
Choose $r\in[i/g,c/a]$. Each scalar left side is increasing from zero to infinity with slope bounded below by the positive minimum of its linear coefficients (at least $b$ and $p+K$). There are unique continuous nonnegative $x,y$. Their ratios to $t$ tend uniformly as $s\downarrow0$ to $X(r)=(gr-i)/p,Y(r)=(c-ar)/b$. At the two solo phases the remaining active indifferences are $V_1(B)=V_1(A)=0$ and $V_3(C)=V_3(B)=0$. Consequently $V_1(C)=ft$ and $V_3(A)=d_1s/(1-s)$. The two passive equations at $A$ become
$$
 F_1=ft-dx-ky+P_1xy=0,\qquad
 F_3=Dd_1s/(1-s)+d_0x-ly-P_3xy=0.
$$

For the winding signs use $z=-G^{-1}e_1>0$ on hard W1 [by the negative-axis census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#negative-inverse-columns-and-reference-rewards-of-both-signs). At $r_*=z_1/z_3$ the first two limiting odds are $z_0/z_3=X(r_*)$ and $z_2/z_3=Y(r_*)$, by rows 2 and 0. Hence $i/g<r_*<c/a$. On the bottom as $s\downarrow0$, $F_1/t\to L(r)=f-dX-kY$, $F_3/t\to N(r)=d_1r+d_0X-lY$. Row 1 of $Gz=-e_1$ gives $L(r_*)=-1/z_3<0$; row 3 gives $N(r_*)=0$. Since $L(i/g)=-kS/b>0$ and $L$ is affine, $L$ decreases strictly and has its sole zero left of $r_*$. Meanwhile $N$ increases strictly. Thus $F_3$ is negative at all zeros of $F_1$ on any sufficiently low positive bottom cut. On the left side $x=0$ and $y\le tY(i/g)$ by $J\ge0$, hence $F_1/t\ge L(i/g)>0$. On the right side $y=0$ and $x\ge tX(c/a)$ by $K\le0$, thus $F_1/t\le L(c/a)<0$. The odds are uniformly bounded on the rectangle for fixed joining receipts, and $F_3>0$ uniformly on a sufficiently high top cut. Both $P_1$ and $P_3$ may have either sign in this root argument. The boundary of $(F_1,F_3)$ winds once by the same bottom crossing used above. An interior simultaneous root has four proper hazards.

At $A$, quiet 3 has positive value and a nonpositive offer under its three listed tests. Quiet 1 has zero value. Since $F_3=0$ and $P_3\le0$ imply $d_0x\le ly$, its offer numerator $J_1x+Z_1(12)y+Z_1(012)xy$ is nonpositive. These two quiet tests can instead be applied directly at any selected root, with no sign restriction on $P_3$ in the producer. At $C$, quiet 0 and 2 have positive values from their active $A$ equations, while 1 gets $ft>0$; the three nonpositive offers suffice. At $B$, quiet 0 earns $-as+(1-s)Jy/(1+y)\ge-as$ and its Quit offer is $sJ_0$. Quiet 2 has positive value since $V_2(C)=(p+K)x>0$ and the preceding solo-3 Wait equation is $V_2(C)=-it+(1-t)V_2(B)$. Quiet 3 has zero assigned value at $B$. The two corresponding nonpositive entering awards therefore suffice. All comparisons are literal at physical dates, and every deleted profile absorbs geometrically per period, giving one fixed target against every behavioral replacement at all adequately long finite horizons.

For a fully specified rational example take
$$
 G=\begin{pmatrix}0&-1&-1&3\\-1&0&-1&3\\-1&2&0&-1\\-1&-1&2&0\end{pmatrix},
$$
all four own singleton levels equal to one, and the following centered higher entries:
$$
 Z_0(01)=-21/20,\quad Z_1(01)=1,\quad Z_1(12)=-3,\quad
 Z_3(02)=-1,\quad Z_1(02)=2 .
$$
Every other centered higher receipt is zero. The preceding child calendar is invaded by owner 0 at both solo 1 and solo 2 since $-21/20>-12/11$ and $0>-2/11$. Here $J=K=0$, $J_1=1$, $l/d_0=2$, and $-3<-2$. Thus the new return works on the very same table. It continues to work at these three fixed values $J_0=-21/20,J_1=1,J=0$ for every completion satisfying the remaining displayed inequalities; all unlisted entries may change without bound. The example certifies failure of the named child and success of a different original profile, without excluding additional equilibria.

The five-entry example also falls within the existing [sparsity result](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md). There is a dense completion of the same three fixed receipts that fails all six named-pair tests, admits no physical sure opening and has a strictly positive stationary regret floor. It also fails supportwise lowness. Its complete 60-entry rational array and verification command are in the [exact W1 checker](../experiments/ASTRA_COALITION_MASS__W1_DIFFERENT_PAIR.py). The proof above still supplies the same proper $02,3,1$ return: the two active joining receipts are zero and $P_1=2,P_3=-1$ as in the sparse example. On both tables set $X=2r-1,Y=3-r$. The exact one-variable specialization is
$$
 t=(r-1)/(2XY),\qquad s=rt/(1-t),\qquad x=tX,\quad y=tY.
$$
It makes $F_1=0$. At $r=5/4$ and $4/3$, respectively, $F_3/t=-1/4$ and $97/258$. All four hazards are proper throughout this interval. A root there gives approximate hazards $(0.07635,0.08300)$ at $02$, $0.05274$ at solo 3, and $0.07147$ at solo 1; the displayed rational sign change is the existence certificate.

For the exclusion on the dense table, write $Q_i,P_i,H_i$ for the actual one-date Quit offer, unconditional passive exit receipt and rival blank probability. The polynomial field for a stationary Quit advantage is $(1-H_i)Q_i-P_i$. At a physical sure opening the sure owner $i$ can secure at least $L_i=\min_{T\ni i}Z_i(T)$ after an unexpected blank by quitting at the next date. Every other owner faces a sure opponent. Lowering each continuation to $L_i$ favors the sure owner's chosen Quit and has no effect on rivals' comparisons. The necessary one-date advantage field at a sure opening is therefore $Q_i-P_i-H_i L_i$. The checker excludes all 80 nonzero stationary support patterns in 2,464 boxes and all 65 sure patterns at these floors in 235 boxes. It uses rational Bernstein bounds and the existing near-origin argument with this table's actual singleton matrix. A stationary sequence at positive own levels cannot approach blank with vanishing regret, by the hard homogeneous test; a single limiting mover is excluded by a hostile observer even if its own deleted opponents cease to absorb. With two limiting movers the true stationary comparisons are continuous. Thus the absence of nonblank roots gives a strictly positive original stationary regret floor. The singletons each have a hostile observer whose joining award exceeds the hostile singleton, excluding all singleton intervals. The absence of stationary and sure returns now excludes the rest of every named-pair test. All four grand receipts are $1/10$, so no row is low on full support. These are exact exclusions for the displayed table, not a claim that the new inequalities exclude these alternatives throughout the family.

## A proper triple when player 1 enters the different pair

Keep the preceding numeric singleton matrix and own levels. Use the sparse completion specified above, with the following changes:
$$
 Z_1(12)=-4/5,\quad Z_0(12)=20,\quad
 Z_0(012)=1069969/25522,\quad Z_2(012)=1206117/11936,\quad
 Z_3(012)=2922/23 .
$$
All of the preceding proper $02,3,1$ returns are now invaded. In fact $J=K=0$, $P_1=2,P_3=-1$ still force the same one-variable specialization. Properness gives $1<r<3$ and $1-(1+r)t>0$. On this interval
$$
 F_3/t= r(1+x)(1+y)/(1-(1+r)t)+4r-7+(r-1)/2
$$
is strictly increasing on its admissible domain. Indeed $x=(r-1)/(2Y)$, $y=(r-1)/(2X)$ and $t=(r-1)/(2XY)$ are strictly increasing there (for the last derivative the numerator after positive rescaling is $2(r-1)^2+2$). Thus its only proper root lies between $5/4$ and $4/3$, and $x/y>6/7>4/5$. The offer to player 1 on $02$ strictly exceeds its assigned zero. The earlier $123$ child is still invaded by 0.

Repeat physical **$012,3,1$**, using odds $x=2/25,y=1/10,z=1/10$ for owners $0,2,1$ respectively at the triple, and hazards $t=41/750,s=2/25$ at the two solos. For owner 1 the two triple equations are $x-(4/5)y=0$ and $3t-x-y+2xy=0$, so it has zero value at both its active dates. Write $U=(1-t)(1-s)$, $D_0=(1+y)(1+z)$ and $D_2=(1+x)(1+z)$. The assigned Wait values $A_0,A_2$ at the triple solve
$$
 (D_0-U)A_0=-z-y+20zy+3t-(1-t)s,\quad
 (D_2-U)A_2=-x+2z-t+2(1-t)s .
$$
They are $3314/12761$ and $4061/5968$. Their Quit numerators at this date are $-(21/20)z+zy Z_0(012)$ and $xz Z_2(012)$, precisely $D_0 A_0$ and $D_2 A_2$. For 3 the original passive numerator is $-x-z+2y-xy+xyz Z_3(012)=(1+x)(1+y)(1+z)s/(1-s)$. Hence its triple value is $s/(1-s)$ and both its solo-3 and solo-1 values vanish. Every triple joining receipt for 3 is zero, including the grand, giving a zero Quit offer. At solo 1 owners 0 and 2 have values $-s+(1-s)A_0>0$ and $2s+(1-s)A_2>0$ and nonpositive offers. At solo 3 owners 0,1,2 have positive values (for 2 use $-t+(1-t)[2s+(1-s)A_2]>0$) and zero offers. These equalities and comparisons give an original uniform equilibrium by geometric deletion as above. This explicit table shows a second change of active set at an invaded date. Other profiles, including stationary or sure openings, have not been excluded on this completion.

## A transition on an open set with the original triple awards fixed

The change from $02$ to $012$ works on both sides of a genuine entry threshold. The following calculation supplies a neighborhood of original payoff tables. The entry price $h=Z_1(12)$ moves across the threshold with every other receipt fixed, including every triple award. The old $123$ child is invaded throughout by the same strict comparison as above.

Use the numeric singleton matrix above. Set $J_0=-21/20,J_1=1$, $P=Z_1(02)=40/21$, $W=Z_3(02)=-4015/1491$, $Z_3(13)=-1/2$, and
$$
 L_0=Z_0(012)=-30897/608,\qquad L_2=Z_2(012)=14319/95,\qquad
 L_3=Z_3(012)=70555/497.
$$
All other centered higher entries vanish except the variable $h$. On the cycle $012,3,1$ write $x,y,z$ for opening odds of $0,2,1$, and $t,s$ for the hazards of $3,1$ on the solo dates. As before the two equations of 1 set $t=(x+y-Pxy)/3$ and $h=-x/y$ when $z>0$. To follow the prospective entrant's odds $z$ through zero, define $D_0=(1+y)(1+z)$, $D_2=(1+x)(1+z)$, $D=(1+x)(1+y)$, $U=(1-t)(1-s)$. Set $A_0=z(J_0+L_0y)/D_0$, $A_2=L_2xz/D_2$. The three remaining active equations are the vanishing of
$$
 (D_0-U)A_0+z+y-3t+(1-t)s,\quad
 (D_2-U)A_2+x-2z+t-2(1-t)s,
$$
$$
 D(1+z)s/(1-s)+x+z-2y-Wxy-L_3xyz .
$$
Here $Z_3(13)$ enters only in a quiet joining comparison. At $z=0$ the equations have root $(x,y,s,t)=(3/40,7/80,5/76,1/20)$. After the substitution for $t$, their Jacobian determinant in the order $(x,y,s)$ is $-168512501/254066400$. Along the implicit solution at zero the derivative $(x',y',s',t')=(0,7/80,0,1/40)$ follows by substitution into the differentiated equations. Thus $h(0)=-6/7$ and $h'(0)=6/7>0$.

For $h\le-6/7$ the original $02,3,1$ root at $z=0$ has a nonpositive offer for owner 1 at the opening. For $h>-6/7$ sufficiently close, that exact root is invaded, and the increasing implicit branch attains $h$ with $z>0$ on the original table. The other quiet inequalities are strict at the boundary: owner 3's opening Wait value is $s/(1-s)>0$ against a zero offer; the three quiet values at solo 3 are positive against zero; at solo 1 owner 0's Wait value is $-s>sJ_0$, owner 2 has positive value against zero, and 3 has zero against $-s/2$. These comparisons persist at positive $z$. The geometric absorption under each deletion is uniform locally. Both branches therefore give an ordinary uniform equilibrium.

The same dichotomy holds throughout a full-dimensional neighborhood of the boundary game, including singleton and higher entries. To see this, write every player's actual periodic Wait recursion at the same finite list of dates and eliminate its values using geometric absorption. Equivalently set the triple-stage values for 0 and 2 equal to their true Quit offers; set 1's opening value to zero by indifference at its later solo stage, 3's post-opening value to zero by its solo indifference, and keep their true recurrence equations. The waiting equation for 1 when opponents $0,2$ mix still uniquely sets $t$ by its positive solo-3 receipt (its own solo-1 reward is zero). Its remaining Quit equality is $J_1x+hy+Z_1(012)xy=0$, which uniquely sets $h$ since $y>0$. None of the other equations uses $h$, a reward paid to 1 only when it quits with 2. They are rational with nonvanishing denominators. The displayed Jacobian and strictly positive slope consequently persist when the other original entries vary slightly. At their local $z=0$ root, the entering offer has strictly positive derivative in $h$. For those fixed original entries, the old pair supplies every sufficiently close price below or equal to the corresponding threshold, and the original triple supplies every sufficiently close price above. This covers an open region through the invasion. It leaves global continuation at larger prices open.

In local index terms, extend the smooth implicit equations to small negative odds and use the additional residual $z-\max(0,z+Q_1)$, where $Q_1$ is the actual entering offer at the opening after the solo-1 equality has set its assigned value to zero. The reduced scalar residual has derivative 1 at a strict pair solution. At a strict triple solution its derivative is $y h'(z)/[(1+x)(1+y)]>0$, by the equality defining $h(z)$. The three smooth equations have the same nonsingular block on both sides, so the pair and triple have identical local indices. A global signed count would have to include the other roots on the starting slice and control all boundary components. For this very example every proper triple solution with proper solo 1 satisfies $h=-x/y<0$, so the same interior support cannot reach any positive price. Any finite limiting price along original equilibria itself has an original uniform-equilibrium payoff by compactness of targets and uniform continuity of every finite-horizon payoff in the original table, uniformly over profiles and deviations. This does not force a continuation beyond that price.

## A second successive switch on the same price line

The next quiet comparison can be followed as well. In the preceding rational boundary table set $J_0=-1-\delta$ and replace $L_0$ by $-30897/608-4/7$. Keep **all** the other receipts, particularly $L_2,L_3$, fixed. For every sufficiently small fixed $\delta>0$, increasing $h$ near $-6/7$ produces in order the profiles
$$
 (02,3,1),\qquad (012,3,1),\qquad (012,3,01).
$$
Each strict regime has nonempty interior. The second switch is actual entry of owner 0 at the last date. The first two calendars here refer to the locally selected roots.

Use the prior opening odds $x,y,z$ and solo-3 hazard $t$. At the last date keep $s$ as the hazard of 1 and add independent odds $w$ for 0. To eliminate five always-active comparisons, let $A_i$ denote opening values. Owners 0 and 2 have the same opening offers $A_0,A_2$ as before. Owner 1's last-date equality forces $A_1=2w$ and its last-date value is $B_1=w/(1+w)$. Its opening Wait equation therefore sets
$$
 t=(2wD+x+y-Pxy-B_1)/(3-B_1).
$$
For owner 0 take its **Wait** value at the last date, $-s+(1-s)A_0$. For owner 2 use $B_2=[2s-w(1-s)+(1-s)A_2]/(1+w)$. The last-date passive equation for 3 gives $A_3=s/(1-s)+w$ since $Z_3(01)=0$ and the value at that last date is zero. Thus the three equations for $x,y,s$ are the previous first equation, the equation $D_2 A_2+x-2z+t-(1-t)B_2=0$, and the previous third equation with its first term replaced by $D(1+z)[s/(1-s)+w]$. At $z=w=\delta=0$ the old rational solution and three-by-three Jacobian are unchanged. The implicit function theorem supplies a smooth solution locally.

The two additional Quit advantages are exactly
$$
 Q=(x+hy)/D-2w,\qquad R=-s\delta-(1-s)A_0.
$$
For each, a zero hazard requires a nonpositive advantage and a positive hazard requires equality. At the origin in $(z,w,\delta,h+6/7)$, $Q_h=y/D>0$. The adjustment of $L_0$ keeps $J_0+L_0y$ at its earlier value when $\delta=0$, so $Q_z=-(y/D)(6/7)<0$. Also $R_z=-(1-s)(J_0+L_0y)/(1+y)>0$ and $R_w=0$. For the last required transversality sign, differentiation of the three implicit equations in $w$ at fixed $z=\delta=0$ yields
$$
 x_w=6680994117/7095263200,\qquad y_w=41402891033/14190526400,\qquad
 -Q_w=2-(x_w-(6/7)y_w)/D=36870285746/11059741513>0 .
$$

At $z=w=0$ the root is independent of $\delta,h$ and works below $h=-6/7$. With $w=0$, first solve $Q=0$ for $h$ as a strictly increasing function of $z$. Along it $R$ starts at $-s\delta<0$ and increases strictly, reaching zero at a positive $z$ of order $\delta$. Above the associated price, this same pair of solo dates permits a profitable last-date deviation by 0. To continue, solve $R=0$ for $z=z(w,\delta)$. At $\delta=0$ this solution is identically zero for small $w$ because $A_0=0$ at $z=0$. At every small positive $\delta$ it is strictly positive, since $R(0,w,\delta)=-s\delta<0$. Now solve $Q=0$ for $h$ along that sheet. Its $w$ derivative at the origin is $-Q_w/Q_h>0$ since $z_w=0$ there. It remains increasing locally, so the new joint last date supplies every price just above the second threshold. The $w$ interval can be chosen independently of all sufficiently small $\delta>0$. The other quiet inequalities are the same strict comparisons checked above (at the center the one equality for 0 at the last date is now explicitly treated). Every deletion still absorbs geometrically. At each fixed sufficiently small positive $\delta$, both switches are transverse, separated in price, and have strict unused comparisons. Consequently the two successive local switches persist under small perturbations of the other entries by the implicit function theorem, using the true Wait and Quit values in each equation.

On the limiting sheet $\delta=z=0$, 3's equality implies $D[s/(1-s)+w]=-x+2y+Wxy\le 2y$ since $W<0$. Consequently the quiet price test for 1 at the opening requires $h\le(2wD-x)/y<4$ whenever $x,y>0$. This upper bound concerns the limiting sheet. The local continuation theorem establishes prices on both sides of two nearby negative thresholds.

## A stationary continuation for every remaining price on this line

There is also a simpler equilibrium on the last calibration that covers arbitrarily large $h$. Keep the table and its fixed small $\delta>0$. Let 2 quit surely at every date, let 3 continue, and let 0,1 use independent constant odds $X=(h+1)/P$ and $Z=-1/L_0$. When $h>-1$ both odds are positive. Because 2 surely quits, the equality for 0 compares the numerators $L_0 Z$ and $-1$, and that for 1 compares $h$ and $-1+PX$. Both hold. Owner 3's passive numerator is $2+X(W+L_3 Z)>0$ against zero for Quit. Indeed $W+L_3 Z>0$ by substitution of the displayed rational values. Owner 2's active Quit numerator is $L_2 XZ>0$, whereas its one-stage passive exit numerator if it waits is $-X+2Z$. For $X\ge2Z$ this last numerator is nonpositive, so once the continuation is set to its actual stationary value, quitting surely is optimal. The same result follows by evaluating $ (1-H)Q_{\rm quit}-P_{\rm passive}$ with rival blank probability $H=1/[(1+X)(1+Z)]$. All prescribed and rival-deleted profiles absorb geometrically on every fixed finite-price table. The argument permits arbitrary signed original own levels.

At $h=-6/7$, $X=3/40>2Z$, so this stationary result overlaps the entire local transition for small $\delta$. On the low half-line the fixed original $02,3,1$ root works for every $h\le-6/7$, since the sole comparison depending on $h$ gets easier. **Every real $h$ is therefore covered** with all the other original entries held fixed. In particular these successive changes of periodic support do not establish superiority to stationary play at the crossings in this example.

The all-real-line conclusion persists on an open neighborhood of the other receipts, including the singleton magnitudes. Near a fixed small positive $\delta$, the pair survives and keeps its other quiet comparisons strictly, and its threshold varies continuously. For the sure-2 portfolio solve the two indifferences explicitly:
$$
 Z=\frac{Z_0(02)-G_{02}}{Z_0(12)-Z_0(012)},\qquad
 X=\frac{h-G_{12}}{Z_1(02)-Z_1(012)} .
$$
Both denominators stay positive. Choose a fixed lower price slightly below $-6/7$ where $X>2Z$ strictly on the calibration. In ordinary hazard coordinates, as $h$ goes from that fixed lower price to infinity the hazard of 0 ranges up to one, inclusively in the compact closure. Both remaining true inequalities at the calibration are strict throughout this compact interval including its upper endpoint: 3's limiting advantage for waiting is $(W+L_3Z)/(1+Z)>0$, and 2's limiting Quit advantage is $(L_2 Z+1)/(1+Z)>0$. Neither inequality involves $h$ except through the hazard of 0. Compactness preserves both signs under sufficiently small changes of the other receipts and the lower endpoint hazard. This proves complete coverage of that original price coordinate on an open set of the other coordinates.

On the sparse center pure $123$ is itself a weak sure opening at every $h$: the three passive pair receipts and the three corresponding participating awards are zero, and 0 gets zero either way. Taking $Z_1(23)>0$ arbitrarily small destroys that particular opening while preserving the strict overlap above. No exclusion of all sure openings is asserted for this family.
