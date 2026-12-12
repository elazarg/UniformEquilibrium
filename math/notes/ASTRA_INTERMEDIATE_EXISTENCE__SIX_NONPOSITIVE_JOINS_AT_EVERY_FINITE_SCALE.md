# Six nonpositive joins at every finite scale in W1

**Ordinary proof for review.** In the odds-ten word of the [two-boundary construction](CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR.md#a-residual-w1-word-where-the-construction-needs-four-proper-actors-or-a-different-mechanism), change the calibration below. All six spectator joins of the [eight-price theorem](ASTRA_FINITE_RETURN__EIGHT_PASSIVE_PRICES_AND_TWO_PARTICIPATION_PRICES.md) can then vary independently over the entire closed nonpositive orthant, including all zero. All ten free monetary coordinates of that theorem remain free. In particular the negative joins require no largeness hypothesis. A subfamily excludes all near-sure openings and all two-owner limiting sources even for arbitrarily small strictly negative reserved joins. The construction uses fixed other joins and a specially chosen observer row. The original odds-ten table and general W1 magnitudes remain open for this all-scale argument.

## Finite data and quantifiers

Four players use independent behavioral draws along the unique live history. A nonempty exit set terminates play, and live pay is zero. Center receipts for owner $j$ at its own singleton level, writing $P_j(S)$ for the passive receipt at nonempty rival set $S$ and $d_j(S)$ for the increment from joining $S$. The W1 foreign singletons are the off-diagonal entries of
$$
\begin{pmatrix}
0&-1&-1&3\\
-1&0&-1&2\\
-1&2&0&-1\\
-1&-1&2&0
\end{pmatrix}.
$$
All terminating decimals below are exact. The fixed data are as follows.

* Set $d_0(3)=3$. For $H=1,2,12$ set $d_0(H)=-10$, $d_0(3H)=10$, $P_0(3H)=6-P_0(H)$, taking $P_0(12)=0$.
* In spectator rows $h=1,2$ use $d_h(0)=1$, $d_h(03)=-1.1$ and respectively
$$
 (d_h(3),P_h(03),d_h(k))=(1.8,4.08,-5),\ (1,2.9,-10),
$$
where $k$ is the opposite spectator. For each of $D=0k,3k,03k$, choose **any** $d_h(D)\le0$ and **any** real $P_h(D)$ independently.
* Set $d_3(0)=-1$, $d_3(1)=d_3(2)=30$, $d_3(01)=d_3(02)=-1$, $P_3(01)=27.5$, $P_3(02)=0$. Both passive and participating receipts against each of $12,012$ are arbitrary and independent.

For all such data and arbitrary signed own levels there is an original uniform-equilibrium payoff against unrestricted unilateral behavioral deviations. The stationary branch uses all four owners with positive proper odds.

## Proof

Write $t,y,a,b$ for the odds of $0,3,1,2$. For owner $j$ let $W_j,N_j,J_j$ sum the nonempty rival odds monomials weighted respectively by $1,P_j,d_j$. The stationary indifference field is $F_j=N_j-W_jJ_j$. A sure spectator $h$ has a rival response at $(t,y)=(30,1)$ with $k$ waiting. Indeed 0 and 3 are indifferent by $-10+10y=30-t=0$, while $k$ weakly loses from joining every rival set containing $h$. The divided sure budgets are $L_h=d_h(3)-3$, namely $-1.2,-2$. If a free spectator passive price is at most its budget, have precisely those donors quit for certain after a refused blank. The refusal continuation cannot exceed the price since joining loses weakly. The opening Quit advantage is therefore nonnegative after multiplying by the rival blank denominator. This gives the bounded two-date signed payoff, even at equality.

Otherwise every free spectator price exceeds the corresponding budget. Fix $y=1$ throughout. For $q=a+b+ab$, row 0 has $N_0=3+6q$, $W_0=1+2q$, $J_0=3$, giving indifference identically. Neither the spectator equations nor the two remaining endpoint comparisons need any implicit limit.

Put $W=1+2t$, $V=2+2t$, $J_h^*=d_h(3)-.1t$. The field in spectator row $h$ is quadratic in the other spectator odds $z$ ($b$ for 1 and $a$ for 2). Write $C_h=-d_h(k)-t d_h(0k)-d_h(3k)-t d_h(03k)$. Direct expansion gives
$$
 F_h=B_h(t)+z\big[P_h(k)+tP_h(0k)+P_h(3k)+tP_h(03k)
       -VJ_h^*+WC_h\big]+z^2VC_h,
$$
$$
 B_1=.2-.42t+.2t^2,\qquad B_2=-2+.2t^2 .
$$
The roots $l,r$ of $B_1$ satisfy $.72<l<.74$ and $1.36<r<1.38$. Throughout $[l,r]$, $B_2<0$. The linear coefficient for 1 exceeds
$$
 -1+3.8W-1.8V=4t-.8>0,
$$
and that for 2 exceeds $2+8W-V=8+14t>0$. Here the free passive weights total $W$, and $C_1\ge5,C_2\ge10$. Thus $F_1=F_2=0$ uniquely determine continuous nonnegative $b(t),a(t)$ respectively, with $a>0$ everywhere and $b>0$ except at the two ends where $b=0$. At $r$, $a\le2/(8+14r)<.075$.

At both ends row 3 sees no terms involving 2, so its four arbitrary entries disappear exactly. The remaining field is
$$
 F_3=t(t-1)+[-1+t(2t-1.5)]a-(1+t)(30-t)a^2 .
$$
It is strictly negative at $l$ and strictly positive at $r$, since at $r$ the linear coefficient is positive and $1.36(.36)>2.38(30)(.075)^2$. By continuity an interior zero exists for each finite assignment. Every actor there has strictly positive finite odds.

Against stationary rivals, waiting forever in centered units returns $N_j/W_j$, equal to the immediate Quit offer $(N_j+J_j)/(1+W_j)$ by $F_j=0$. Both actions preserve this same value at every blank history. Under even an arbitrary unilateral change the rival survival tail is geometric. Bellman iteration therefore gives this value against every behavioral replacement, and the average finite-horizon payoffs converge uniformly over replacements by the same tail. Restoring own levels gives a single original target fixed before the accuracy. The sure case has the simpler two-date bound.

## Why a sure owner does not already work

Take own levels one, all six free spectator passives nonnegative, all six spectator joins strictly negative, and $d_3(12)=d_3(012)=-1$. Both associated passive receipts remain arbitrary. For this exclusion take $d_1(02)=d_2(01)=-\delta$ with $0<\delta\le1$, allowing all six joins simultaneously as small in magnitude as desired.

On each sure spectator face the opposite spectator strictly waits, and the two remaining response signs $y-1,30-t$ force the unique proper response above, including checking strict signs at the pure ends. The budget is below the centered Never floor $-1$. In particular the [accidental sure response at the stationary pair](CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR.md#a-residual-w1-word-where-the-construction-needs-four-proper-actors-or-a-different-mechanism) is absent because pair odds $(1,1)$ differ from the response $(30,1)$. Sure 3 forces 0 sure, then 3 strictly prefers refusing. Sure 0 forces 3 to wait. The spectators either give a pure asymmetric response, defeating 0 by a negative join, or both use odds $1/\delta$, making 0's budget $-10(2/\delta+1/\delta^2)<-1$ below its Never floor. By subsequence compactness at each fixed table, rival best replies and the sure owner's refusal comparison against Never persist in the limit of vanishing regret with an opening hazard tending to one. All such limits are excluded.

The [complete named-pair criterion](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair) also excludes vanishing-regret, nearly absorbing calendars with limiting first participation confined to any two owners. Pairs $01,02,12,13,23$ have opposite singleton and join signs in rows $1,2,2,3,2$ respectively. Pair $03$ at odds one fails both quiet tests since $B_1(1),B_2(1)<0$. Solos $0,1,3$ have hostile positive-join invaders $1,3,2$. Solo 2 needs odds at least $1/5$ by row 1 but at most $2/30$ by row 3. Positive own levels force near-absorption by late deadlines. No corresponding triple exclusion is claimed.

The semantic sources inspected were `quittingUniformEquilibriumPayoffConjecture` (`UniformEquilibrium/Quitting/Conjecture/Basic.lean`) and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`). No Lean check was run. A next question is whether the identity in row 0 can be replaced by a varying root while preserving the endpoint signs.

## A single open neighborhood before all sixteen free coordinates

The exact identity in row 0 can be removed. There is a neighborhood of the unreserved centered data, including all twelve foreign singletons, chosen **before** all six nonpositive joins and all ten free monetary coordinates, on which the same existence conclusion holds. The same exclusions hold on the subfamily above for hard strict matrices in that neighborhood. This uses a two-dimensional crossing.

Allow $y$ in a small closed interval about one. At nearby data the two sure-spectator responses have continuous positive odds given by the ratios $-d_0(h)/d_0(3h)$ and $-d_3(h)/d_3(0h)$ for $y,t$. Their budgets are continuous, still strictly below $-1$. The low-price exit is unchanged using those actual budgets. Above the budgets put $W=y+t+yt,V=1+W$ in the spectator proof and replace $J_h^*$ by $yd_h(3)+td_h(0)+ytd_h(03)$. The new $C_h$ has the same lower bound $-d_h(k)$ by signs, with $y$ factors on sets containing 3. The free passive weights still sum to $W$. The lower estimates for the linear coefficients obtained by substituting the actual budgets for these prices and $-d_h(k)$ for $C_h$ are continuous in only the prior data, $t$ and $y$.

The two simple roots $l(y),r(y)$ of the new constant term in row 1 persist continuously in the original open brackets and the row 2 constant term stays negative between them. Both linear lower bounds remain strictly positive throughout, by compactness. At $r(y)$ the ratio of minus the second constant term to its linear lower bound stays below $.075$, by the strict original estimate. Throughout the strip both nonnegative roots $a,b$ remain bounded by one by the same ratio bounds, after shrinking the neighborhood. They depend continuously on $y,t$ at each finite assignment. At each curved end $b=0$, so the row 3 signs persist by compactness over $0\le a\le1$ on the left and $0\le a\le.075$ on the right. No bound on its four free coordinates enters this comparison.

In the base data with $a,b$ held fixed, at $y=1$ the derivative of $F_0$ in $y$ is
$$
 3+7(a+b)+6ab-3(1+q)-(1+2q)(3+10q)\le-3.
$$
Since $F_0(1,a,b)=0$ for all $a,b$, choose a fixed sufficiently small positive width about one so that the signs on the lower and upper $y$ ends are strictly positive and strictly negative respectively, uniformly over $[0,1]^2$ in $a,b$. They persist on a fixed open neighborhood of the base data. Parametrize $t=(1-v)l(y)+vr(y)$, $0\le v\le1$. Substituting the actual spectator roots gives two continuous fields on the $(y,v)$ rectangle. Add $(F_0,-F_3)$ to the coordinates and project back to the rectangle. Brouwer gives a fixed point, necessarily interior by the strict signs. This proves existence.

In the exclusion subfamily the sure-0 proper response still has both spectator odds bounded below by $1/2$ uniformly in $0<\delta\le1$. Its budget thus stays strictly below the nearby passive floor. All other face and named-pair exclusions use the same strict signs and separated finite bounds as before. In particular the two spectator budgets stay below every passive receipt for each of those owners by the original strict margin after shrinking the neighborhood. No gap uniform across all free coordinates is asserted.

The next issue is coverage at the actual odds-ten coefficients, which need not lie in this neighborhood.

## At every hard W1 and W15 singleton magnitude

For **each** such singleton matrix there is an open set of the other unreserved data in this same role word on which the full sixteen-coordinate assertion and the indicated exclusions hold. The neighborhood may depend on the singleton matrix. In [printed labels](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) use $(o,i,n,p)=(0,3,1,2)$ for W1 and $(1,3,0,2)$ for W15, in place of $0,3,1,2$ above. The core players $i,n,p$ all dislike $o$. Each likes its successor on the cycle $i,p,n,i$ and dislikes its predecessor. Only $g=P_o(i)>0$ matters among observer singleton signs.

For the observer put $d_o(i)=g$, $P_o(np)=0$, and for $H=n,p,np$ set
$$
 d_o(H)=-R,\quad d_o(iH)=R,\quad P_o(iH)=2g-P_o(H).
$$
Then $F_o=0$ identically at $y=1$. Choose $R$ arbitrarily large so the derivative in $y$ is negative there for every $a,b\ge0$. Indeed it is
$$
 g+\sum_{H=n,p,np} P_o(iH) z_H-g(1+q)-(1+2q)(g+Rq)
$$
with $z_n=a,z_p=b,q=a+b+ab$. Also choose $R$ larger than the absolute values of all passive receipts of $o$ and larger than one.

Set $d_i(o)=P_i(o)$, $d_i(oh)=-1$, $P_i(oh)=0$, $d_i(h)=R_h>0$ for each spectator $h$, choosing $R_h$ below. The four free entries against $np,onp$ in row $i$ retain their entire domain. For spectator $h$ put
$$
 d_h(i)=u_h>0,\quad d_h(o)=1,\quad d_h(io)=-1-c_h,\quad
 d_h(k)=-D_h
$$
where $c_h,D_h>0$. The same six spectator joins and their six passive receipts remain free. Write $m=P_n(i)>0$ and choose
$$
 u_n=m/2,\quad c_n=m/4,\quad u_p=1,\quad 0<c_p<1/8 .
$$
Choose $P_h(io)$ to give the constant terms in the two spectator equations at $y=1$ as follows:
$$
 B_n=2c_n(1-2.1t+t^2),\qquad B_p=P_p(i)-1+2c_pt^2.
$$
Indeed subtracting $(1+2t)(u_h-c_ht)$ from $P_h(i)+t(P_h(o)+P_h(io))$ gives constant $P_h(i)-u_h$, linear coefficient $P_h(o)+P_h(io)-2u_h+c_h$ and quadratic coefficient $2c_h$. Only the linear coefficient needs to be set. Thus $l,r$ are unchanged and $B_p<0$ throughout, since $P_p(i)<0$ and $2c_pr^2<1.38^2/4<1$.

Select $R_h$ so large that $L_h=u_h-c_hR_h$ is below $-1$ and every fixed passive receipt of $h$. The latter include all foreign singletons and $P_h(io)$. This is the actual sure budget at odds $(t,y)=(R_h,1)$. Take each $D_h$ sufficiently large that on $[l,r]$ the linear lower estimate
$$
 P_h(k)+WL_h-V(u_h-c_ht)+WD_h
$$
is positive and exceeds $|B_h|$. Also take $D_p$ large enough that the bound on $a$ at both ends is as small as necessary for the signs of $F_i$. Indeed at $b=0,a=0$ the latter field is $tP_i(o)(1-t)$, strictly negative and positive at the two ends respectively. At $b=0$ it is continuous in $a$ and uses neither the free entries nor $R_p$. The bound $|B_p|$ divided by the displayed lower estimate tends uniformly to zero. The order of choices can be $R_n,D_n,R_p,D_p$, requiring also
$$
 \frac{P_i(p)}{R_p}<\frac{-P_n(p)}{D_n}.
$$
This completes all nonfree choices. They give exactly the strict estimates required in the preceding rectangle proof and consequently its open neighborhood.

For the same exclusions take all six reserved spectator joins strictly negative with $d_n(op)=d_p(on)=-\delta$, $0<\delta\le1$, and the six passives nonnegative. Keep $d_i(np)=d_i(onp)=-1$, the two passives in row $i$ free, and own levels one. The sure spectator responses are unique at $(R_h,1)$, and their budgets lose against Never. Sure $o$ has the same pure asymmetric or mixed responses with the latter budget $-R(2/\delta+1/\delta^2)$. Sure $i$ forces $o$ and loses. The same mismatched pair signs and hostile solo invaders apply. The displayed strict inequality excludes the remaining solo $p$, and $B_n(1),B_p(1)<0$ exclude pair $oi$. These comparisons persist locally for the hard strict classes by the preceding proof.

This all-magnitude statement concerns an open set of other higher data for each singleton matrix. It still leaves the original odds-ten coefficients open. A useful next question is how far the two endpoint signs can be maintained when the observer root varies substantially with both spectator odds.
