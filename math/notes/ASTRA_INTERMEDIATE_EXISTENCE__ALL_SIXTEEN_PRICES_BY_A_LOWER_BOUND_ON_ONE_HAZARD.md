# All sixteen passive prices by a lower bound on one hazard

**Ordinary proof awaiting review.** At every hard W1 and W15 singleton magnitude there is a nonempty open set of joining increments in the role word of printed W1 word 153551907, chosen **before all sixteen higher passive receipts and all signed own levels**, giving an original uniform-equilibrium payoff for every assignment. Unlike the [six-spectator-join result](ASTRA_INTERMEDIATE_EXISTENCE__SIX_NONPOSITIVE_JOINS_AT_EVERY_FINITE_SCALE.md) this leaves no monetary restriction at fixed joins. The joining set is sufficient, and does not exhaust the word. On a strict subfamily every near-sure opening and every limiting two-owner source fails.

## The test

Players $o,i,n,p$ have arbitrary signed own levels $s_j$, arbitrary nonempty exit rewards, and independent private behavior at a single live state with zero running reward. Center by subtracting $s_j$ at each exit. Write $P_j(S)$ for the centered passive receipt on nonempty rival set $S$, $G_{jh}=P_j(h)$ and $d_j(S)$ for the increment from joining. Use [printed roles](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) $(o,i,n,p)=(0,3,1,2)$ for W1 and $(1,3,0,2)$ for W15. The core players $i,p,n$ dislike $o$, favor their successor in the cycle $i,p,n,i$, and dislike their predecessor. The observer $o$ likes $i$. The positive joins in each row are precisely
$$
 o:\ i,in,ip,inp;\qquad i:\ n,p;\qquad n:\ o,i;\qquad p:\ o,i .
$$
Every other join is negative.

First compute two budgets by the following sure-face responses, using odds. With $n$ sure, $p$ waits strictly, and $i,o$ are indifferent at respective odds
$$
 Y=-d_o(n)/d_o(in),\qquad T=-d_i(n)/d_i(on).
$$
With $o$ sure, $i$ waits strictly, and $n,p$ are indifferent at respective odds $A=-d_p(o)/d_p(on), B=-d_n(o)/d_n(op)$. Put
$$
 L_n=Yd_n(i)+Td_n(o)+YT d_n(io),\qquad
 L_o=A d_o(n)+B d_o(p)+AB d_o(np).
$$
Use any fixed $y>0$ meeting the following **prior** tests. At odds $y,t,b$ of $i,o,p$ put
$$
 W=y+t+b+yt+yb+tb+ytb,\qquad
 J_n=yd_n(i)+td_n(o)+bd_n(p)+yt d_n(io)+yb d_n(ip)+tb d_n(op)+ytb d_n(iop).
$$
Require strict positivity of
$$
 yG_{ni}+tG_{no}+bG_{np}+(yt+yb+tb+ytb)L_n-WJ_n
 \tag{1}
$$
for $t,b\ge0$, **including the compactified boundary** after division by $(1+t)^2(1+b)^2$. Require also strict positivity of
$$
 yG_{oi}+bG_{op}+yb(L_o-d_o(ip))
 -(y+b+yb)(yd_o(i)+bd_o(p)+yb d_o(ip))
 \tag{2}
$$
for $b\ge0$, including infinity after division by $(1+b)^2$. Equivalently these are polynomial strict inequalities on closed probability boxes, so the test is open. Positive coefficients including the leading corner suffice.

## Proof

If any higher passive receipt in row $n$ is at most $L_n$, use its sure response and prescribe exactly that rival set for certain after a refused blank. All such joins are negative. Similarly use sure $o$ if $P_o(ip)\le L_o-d_o(ip)$. In either case the targeted owner's best payoff in the second row is at most the budget. The first-row Quit advantage equals the rival blank probability times the budget minus that continuation in parentheses. All rival deviations face certain first-row absorption. The profile pays a fixed signed target with at most two dates even under replacement.

Otherwise at product probabilities $q$ write $H_j$ for rival blank probability, $N_j$ for the centered passive contribution from nonempty rivals and $J_j^{\rm prob}$ for their mean joining increment. Use the continuous field
$$
 E_j=H_jN_j-(1-H_j)J_j^{\rm prob}.
$$
For proper rivals its sign is the sign of the passive odds sum minus the sum of nonempty rival monomials times the joining odds sum. Indeed the latter polynomial is $E_j/H_j^2$. The positive lower bounds (1),(2) therefore give strict positive $E_n$ on the entire face with $q_i=y/(1+y)$ and strict positive $E_o$ there whenever $q_n=0$. The positive normalization factors omitted at the compactified boundaries are $(1+y)^{-2}$ in both formulas. Only the five already screened prices enter.

Apply Brouwer to $q\mapsto\operatorname{proj}(q-E(q))$ on the product cube with $q_i\ge y/(1+y)$ and all other coordinates unrestricted. A fixed point on the new lower face would force $q_n=0$, then $q_o=0$. Against $i$ alone, $G_{pi}<0<d_p(i)$ forces $E_p<0$, hence $q_p=1$. But facing $p$ sure, $E_i=-d_i(p)<0$, contradicting the lower endpoint. The fixed point therefore obeys the ordinary stationary comparisons with $i$ active. It cannot have only $i$ acting because of $p$'s same strict invasion.

Every player now faces positive rival absorption, so waiting forever gives $N_j/(1-H_j)$ and quitting gives $N_j+J_j^{\rm prob}$. The fixed-point conditions prescribe the better offer and allow mixing only at equality. This applies also to sure actors. The better offer is the continuation cap by the one-row recursion and geometric rival absorption under every unilateral behavioral change. Restoring own levels gives the original terminal payoff, with the geometric tails ensuring convergence of finite-horizon averages uniformly over deviations. Thus the same target works at every accuracy.

## A strict table beyond sure and two-owner coverage

Use the printed W1 singleton matrix
$$
 \begin{pmatrix}0&-1&-1&3\\-1&0&-1&2\\-1&2&0&-1\\-1&-1&2&0\end{pmatrix}.
$$
Set all unspecified joins to $-1$ and override the following.
$$
\begin{array}{c|l}
 o & i:1,\ in:1,\ ip:1,\ inp:1,\ p:-30\\
 i & n:3,\ on:-10,\ p:30\\
 n & o:1,\ i:1,\ io:-11,\ p:-10,\ op:-4\\
 p & o:1,\ i:1,\ io:-1/10
\end{array}
$$
Use $y=1$. Here $(Y,T)=(1,3/10)$, $(A,B)=(1,1/4)$, $L_n=-2$, $L_o=-35/4$. In (1) the joining sum is $1-10t-11b-5tb$ and $W=1+2t+2b+2tb$. The constant is one, and the linear coefficients are five and six. The mixed coefficient is $-4-2+5+20+22=41$, all higher coefficients positive including $t^2b^2$. In (2) the joining sum is $1-29b$, giving polynomial $2+(65/4)b+58b^2$. Thus all prices work.

To see the separation take all own levels one, all higher passive prices zero. A sure $n$ forces $p$ out, and the opposing thresholds $y-1,3-10t$ force the unique mixed response above. A sure $p$ similarly forces $n$ out and has the unique response with $i,o$ odds $30,30$, giving budget $30+30-900/10=-30$. Both budgets lose against the passive Never floor $-1$. Sure $o$ forces $i$ out and leaves either one of the two pure asymmetric replies, defeating $o$ by a negative join, or the mixed reply above, again below the Never floor. Sure $i$ forces $o$ in, so $i$ strictly loses by joining. Compactness of the first-row comparisons and the same passive floors exclude even limiting sure openings at vanishing regret.

By the [named-pair criterion](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair), no nearly absorbing vanishing-regret sequence can be concentrated on two first participants. Indeed pairs $on,op,np,ni,pi$ have a sign mismatch respectively in rows $n,p,p,i,p$. Pair $oi$ requires $i,o$ odds $3,1$, where $p$'s field in odds is $-4-7(3+1-.3)<0$. Solos $o,n,i$ are invaded respectively by $n,i,p$, and solo $p$ needs odds at least $1/10$ and at most $2/30$. All inequalities are strict and persist locally. Positive own levels force near-absorption at vanishing regret. This comparison does not exclude larger stationary supports.

## Every singleton magnitude

For arbitrary W1 or W15 data as above use $y=1$ and the same table of joins with the following parameter choices. Write $u=G_{ni}/2$, $g=G_{oi}/2$. Replace $d_n(i)$ by $u$, $d_o(i)$ by $g$. Choose $C>0$ large and put $d_n(io)=-1-C$, $d_i(on)=-3C/(u+2)$. Then $L_n=-2$. Replace $d_n(p)$ by $-D$ for large $D>0$. In (1) now $J_n=u-Ct-(D+1)b-5tb$. The constant is $u$ and increasing $C,D$ makes all other coefficients strictly positive. Replace $d_o(p)$ by $-Z$ with $Z$ large. Then $L_o=-5/4-Z/4$ and (2) has constant $g$, linear coefficient $G_{op}-5/4-Z/4-1-2g+Z-1$ and quadratic coefficient $2(Z-1)$. Both are positive for large $Z$. Every choice precedes all sixteen higher passive receipts. There is no claim that every joining vector in this word passes.

The semantic declarations inspected were `quittingUniformEquilibriumPayoffConjecture` (`UniformEquilibrium/Quitting/Conjecture/Basic.lean`) and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`). No Lean check was run. A next question is whether an alternative order of forced responses removes the crossing assumptions on the two displayed polynomials.

## All positive common scales, even with two independent rows

For **every** hard W1 or W15 singleton matrix one can choose a nonempty open set of directions in this role word before **all** of the following data. Multiply the joining increments of $o,n$ by any common $K>0$, and multiply each of rows $i,p$ by its own arbitrary independent positive factor. Give all sixteen higher passive prices and all four signed own levels arbitrary finite values. Every resulting game has an original uniform-equilibrium payoff. The joining increments are differences, so changing a passive price at fixed increments changes its paired participating receipt too. This still leaves restrictions on relative joining magnitudes.

Use the same budgets $L_o,L_n$ in base units. Sure-face rival responses are unchanged by the three factors, and the budgets become $K L_o,K L_n$. Write $B_0=-G_{np}>0$, $K_0=B_0/3$, $g=G_{oi}/2>0$, $u=G_{ni}/2>0$. Choose large constants $Z,D$ and use
$$
 d_o(i)=g,\qquad d_o(H)=-Z,\qquad d_o(iH)=1
 \quad(H=n,p,np).
$$
Use $d_n(o)=d_p(o)=1$, $d_n(op)=d_p(on)=-Z$, giving $L_o=-2-1/Z$ at mixed odds $1/Z,1/Z$. Set $d_n(i)=u$, $d_n(io)=-2$, $d_n(p)=-D$, $d_n(ip)=-1$. Choose positive $d_i(n)$ and negative $d_i(on)$ with
$$
 T=-d_i(n)/d_i(on)=(uZ+2)/(2Z-1).
$$
Then $Y=Z$ and $L_n=-2$. Take all remaining joins with any strict magnitudes in the word.

For $K\le K_0$, after a refused sure-$n$ blank use $p$ alone for certain. Its passive payoff $-B_0$ bounds the refusing owner's reward because $d_n(p)<0$, and is strictly below $KL_n$. For larger $K$, first exit by the corresponding sure response whenever
$$
 P_o(H)\le K L_o\quad(H=np),\qquad
 P_o(iH)\le K(L_o-1)\quad(H=n,p,np),\qquad
 P_n(ip)\le K L_n
$$
for any one displayed price. The same two-date proof applies.

Otherwise set the artificial lower odds of $i$ to $y=1/K$. This time force $o$ quiet **first**. Let $a,b$ denote odds of $n,p$ and $q=a+b+ab$. The nonempty rival sum for $o$ is $y+(1+y)q$, its actual joining sum $g-(KZ-1)q$. After using all four price floors the passive numerator is bounded below by
$$
 yG_{oi}+G_{on}a+G_{op}b+KL_o ab+(L_o-1)q .
$$
Subtracting the product of the two sums gives constant $yg$, coefficients of $a,b$ equal to
$$
 G_{oh}+L_o-1-(1+y)g+Z-y\qquad(h=n,p),
$$
and coefficient of $ab$ equal to
$$
 KL_o+L_o-1-(1+y)g+Z-y+2(1+y)(KZ-1).
$$
The remaining coefficients are positive multiples of $(1+y)(KZ-1)$. Choose $Z$ large enough that all these nonconstant coefficients are strictly positive throughout $K\ge K_0$. This is possible since $y\le1/K_0$, $L_o$ stays bounded, and $L_o+2Z$ is positive for large $Z$. The leading $a^2b^2$ term handles joint certainty and the pure square terms handle either individual certainty.

With $o$ quiet the $n$ field is bounded below in odds by
$$
 yG_{ni}+(G_{np}+L_n)b-[y+(1+y)b][u-(KD+1)b].
$$
Its constant is $yu$ and its linear coefficient $G_{np}+L_n-(1+y)u+D+y$ is strictly positive for large $D$. The leading coefficient is positive. Thus $n$ waits, $p$ is sure and $i$ strictly joins, giving the same contradiction at the clamp. The argument does not use the actual positive scales of $i,p$.

These are open conditions on base joining data. Indeed in both polynomial comparisons normalize the constant by dividing by $y$, leave linear coefficients unchanged and divide every coefficient of total degree at least two by $K$. With actual budgets and actual floors $K(L_o-d_o(iH))$, the corresponding coefficients extend continuously to $y=0$ on $[0,1/K_0]$ in nearby directions. At the displayed data the normalized mixed coefficient there is $L_o+2Z>0$, and the remaining normalized leading coefficients are positive. Thus one neighborhood suffices by compactness. The strict small-scale budget margin persists as well.

### Explicit all-scale instance and comparison

At printed W1 take $g=u=1$ in the construction, by choosing $d_o(i)=1$ instead of $G_{oi}/2$ (only $0<g<G_{oi}$ is used, with constant $y(G_{oi}-g)$). Take $Z=D=10$, $d_i(n)=12$, $d_i(on)=-19$, $d_i(p)=30$, $d_p(i)=1$, $d_p(io)=-1/4$, and remaining unspecified joins $-1$. For this table take $K_0=.45$ instead of $1/3$, still with strict small-scale margin since $-2(.45)>-1$. Then $y\le20/9$, the observer linear coefficients are $4.9-2y>0$, and the mixed coefficient is positive by its displayed formula. The spectator linear coefficient is six.

At all three scales one, own levels one and all higher passives zero, the sure budgets of $o,n,p$ are $-2.1,-2,-35$, the last using $(y,t)=(10,30)$. The unique mixed responses, pure-face exclusions and passive floors work as in the earlier example. The stationary $oi$ pair at $(y,t)=(3,1)$ fails row $p$ with field $-4-7(3+1-3/4)$. The same mismatched pair signs and solo bounds still hold. Thus the all-scale region also contains an open set beyond all sure and two-owner constructions.

There is real overlap with the [large-scale joining-degree theorem](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md). For the first printed example above the singleton joining matrix $D$ in printed order satisfies $D^T(1,1,2,2)^T=(1,3,20,4)^T$. For this all-scale instance it satisfies $D^T(1,1,2,2)^T=(1,12,40,4)^T$. In each case some coordinate of $Dx$ is positive for every nonnegative nonzero $x$, giving degree zero for $-D$ by the positive-target argument in that theorem. It therefore supplies large common multiples of these very directions **after fixing the passive prices**. The [all-residual ray theorem](CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md) also gives a direction before the singleton data in every word, with a cutoff after the fixed prices. The present assertion chooses directions after the singleton data, covers all positive scales with the stated independence, and allows **all** passive receipts after any finite scale choice. The [two-observer W1 plane](UNRESTRICTED_ENDGAME__TWO_OBSERVER_JOINING_PRICES_ON_THE_WHOLE_FINITE_PLANE.md) already allows all sixteen prices before or after its two tariffs, under different signs. Its cyclic core rows require positive joins against the observer and the printed chronology uses $d_1(3)\le0$. Here $d_3(0)<0$ and $d_1(3)>0$. The solo exclusion above concerns only one-owner sources and does not itself exclude a three-solo cycle. No exhaustive exclusion of earlier sufficient theorems is claimed.

## Four independent factors in a different W15 word

This section changes the joining signs. It does not remove the common factor of the preceding word. At **each** hard W15 singleton matrix there is a nonempty open set of joining directions in printed word **101516340** chosen before **four arbitrary independent positive row factors**, all sixteen higher passive receipts and signed own levels. The conclusion is an original uniform-equilibrium payoff for every such assignment. Use $(o,i,n,p)=(1,3,0,2)$ as before. Both $g=G_{oi}$ and $G_{op}$ are positive, while $G_{on}<0$. The positive joins are precisely
$$
 o:\ in,ip,inp;\qquad i:\ o,n,p;\qquad n:\ i;\qquad p:\ o,i .
$$
In the cube convention these have positive rival bitmasks $\{8\},\{9,12,13\},\{2,8\},\{1,2,4\}$ in printed row order. Substitution into the [sure baseline](../experiments/FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND.py) gives zero matches. The no-sure example below also directly rules out a universal sure producer.

Write $d$ for base joins, $k$ for the row $n$ factor, $s$ for the row $o$ factor. On the sure-$n$ face $p$ waits and $i,o$ have the same response odds $Y,T$ as above. On the sure-$o$ face $n$ waits, and players $i,p$ mix at respective odds $U=-d_p(o)/d_p(io)$ and $V=-d_i(o)/d_i(op)$. Use
$$
 L_n=Yd_n(i)+Td_n(o)+YT d_n(io),\qquad
 L_o=U d_o(i)+V d_o(p)+UVd_o(ip).
$$
These ratios and base budgets are independent of the factors. The actual budgets are $kL_n,sL_o$.

Use the following strict test with $k_0>0$. Suppose $k_0L_n>G_{np}$ and $L_n<0$. For $k\le k_0$, sure $n$ with punishment by $p$ alone pays. Otherwise exit by sure $n$ if any higher price of $n$ is at most $kL_n$, or sure $o$ if $P_o(ip)\le s(L_o-d_o(ip))$. This leaves only the complementary price ranges. Clamp $i$ at odds $y=1/k$ and use the same stationary fixed point as before.

* Require all coefficients of (1) with actual $k d_n$ and $kL_n$ to be strictly positive for $0<y\le1/k_0$. Divide the constant by $y$, leave the two linear coefficients unchanged and divide every coefficient of degree two or more by $k$, requiring strict positivity also at $y=0$. These expressions extend continuously there. In the linear coefficients the $k$ terms always have a factor $y$. This forces $n$ quiet.
* Write $A=-d_o(i)>0$, $Z=-d_o(p)>0$, $H=d_o(ip)>0$. Require
$$
 Z-Hy>0,\qquad L_o-H+Z-Hy+(1+y)A>0
 \qquad(0\le y\le1/k_0).
$$
With $n$ quiet the $o$ field is bounded below in odds by
$$
 yg+sAy^2+b\big[G_{op}+sy(L_o-H+Z-Hy+(1+y)A)\big]
      +b^2s(1+y)(Z-Hy).
$$
This forces $o$ quiet **at every** $s>0$, using the extra favorable singleton. Then $p$ is sure, contradicting the lower endpoint for $i$ exactly as before.

To meet the tests at arbitrary W15 magnitudes take $k_0=1$, $u=G_{ni}/2>0$, $l=-G_{np}/2>0$. Set $d_n(i)=u$, and take $d_n(o)=d_n(p)=d_n(op)=-D$ with $D$ large, all remaining $n$ joins $-1$. Set $d_o(n)=-1,d_o(in)=1$, so $Y=1$, and prescribe $T=(u+l)/(D+1)$ via the two joins in row $i$. Thus $L_n=-l$. The joining sum in (1) is
$$
 u-(kD+1)(t+b+tb).
$$
The passive lower numerator is $2uy+G_{no}t+G_{np}b-kl(yt+yb+tb+ytb)$. The normalized constant is $u$, and linear coefficients are $G_{nh}-l+D+y-(1+y)u$ for $h=o,p$. The normalized mixed coefficient is $-(1+y)l-(1+y)uy+(2+3y)(D+y)$, and all other normalized coefficients are positive multiples of $(1+y)(D+y)$. Large $D$ suffices. Independently set $A=H=1,Z=4,U=1,V=1/10$ via the remaining joins. Then $L_o=-1.3$, and both displayed inequalities hold on $[0,1]$. All unused joins have their stated signs. Compactness of these strict tests gives the open set.

### A printed witness with no near-sure or two-owner source

Use the printed W15 singleton matrix
$$
 \begin{pmatrix}0&-1&-1&2\\-1&0&1&1\\2&-1&0&-1\\-1&-1&2&0\end{pmatrix}.
$$
Take the following overrides, all other joins $-1$:
$$
\begin{array}{c|l}
 o & n:-4,\ p:-4,\ in:1,\ ip:1,\ inp:1\\
 i & o:1,\ n:20,\ p:60,\ on:-80,\ op:-30\\
 n & i:1,\ o:-20,\ p:-20,\ io:-1/4,\ ip:-1/4,\ iop:-1/4\\
 p & o:1,\ i:1
\end{array}
$$
Then $(Y,T)=(4,1/4)$ and $(U,V)=(1,1/30)$, so $L_n=-5/4,L_o=-11/10$. Take $k_0=3/4$. The small-scale comparison is $-15/16>-1$. In (1) the join sum is $1-(20k+1/4)(t+b)-(k+1/4)tb$. The normalized linear coefficients are $16.75-.75y$ and the mixed one is
$$
 -(1+y)(5/4+y)+(1+y)(40+y/2)+1+y/4,
$$
all positive on $[0,4/3]$, with strictly positive normalized constant and higher coefficients. The observer tests give $4-y>0$ and $2.9>0$.

For the exclusions set the factors and own levels to one and all higher passive receipts to zero. All owners have passive floors $-1$ including perpetual waiting. Sure $n$ has the unique opposing-threshold response above. Sure $o$ has the two pure asymmetric responses defeating $o$, or the stated mixed response. Sure $p$ forces $n$ out, with opposing thresholds on $i,o$ forcing respective odds $4,2$ and giving budget $4+2-8=-2$.

For sure $i$, a sure $o$ or $p$ makes $n$ wait. Whenever $n$ waits, the opposing $o,p$ thresholds force both odds one, but $n$ would gain $1-(1+1+1)/4>0$ by joining. Sure $n$ would force sure $o$, hence is impossible too. Thus $n$ is proper positive and all odds $a,t,b$ of $n,o,p$ are finite. Its tie requires $t+b+tb=4$. If $p$ were active then $1-a-t-at\ge0$, so $t\le1$, and the non-sure $o$ requires $-1+a+b+ab\le0$, so $b\le1$. This contradicts the tie. Thus $b=0,t=4,a=1$, giving budget $4+20-320=-296$. All sure cases therefore fail with strict margin, also in the near-sure limit by the first-row and passive-floor argument.

For the named-pair test, $oi,op,ip,in,np$ have opposite singleton and joining signs in rows $o,o,p,i,p$. Pair $on$ needs $n,o$ odds $1/4,1/20$ respectively. In row $i$ the passive numerator is negative and the joining sum is $1/20+20/4-80/80>0$. Solos $o,i,n$ have hostile positive-join invaders $p,p,i$, while solo $p$ needs odds at least $1/20$ in row $n$ and at most $2/60$ in row $i$. This checks the claimed strict separation at the displayed point without excluding three-owner mechanisms.

## A barrier to every strict quiet order, and a return across it

Keep the printed W15 joins at unit scale in the preceding witness except set $d_n(p)=d_n(ip)=-1/100$. For the obstruction set $P_n(ip)=-1$, all other higher passive receipts zero and own levels one. All near-sure and two-owner exclusions persist. The changed joins stay negative and the passive floors are unchanged. With $i$ sure the modified tie is $t+.04 b+tb=4$, still impossible for $t,b\le1$, and $n$ still invades at $t=b=1$. The solo-$p$ lower bound increases to 100, and the only sign-compatible pair $on$ still fails in row $i$.

Here the tested method chooses **any** actor at any positive proper lower odds, forces a second actor strictly quiet throughout that face, a third strictly quiet after that restriction, and the remaining actor strictly sure so that the clamped actor strictly prefers joining it. All 24 orders fail on this table.

* On this table the last pair must have both mutual joins positive. Indeed only $i,p$ like joining a solo $o$, but $o$ strictly prefers waiting against each of them alone at every positive hazard. Only $ip,in$ qualify, excluding a clamp at $o$.
* Clamp $i$ at odds $y$. To finish with sure $n$ would require $p$ quiet against $i$ alone, impossible. To finish with sure $p$ requires $n$ quiet with $o$ absent and $p$ at odds one. But its odds field there is $-1-2y^2+.01(1+2y)(1+y)<0$ for all $y$.
* Clamp $p$ at odds $b$. To finish with sure $i$ requires $n$ strictly quiet against $p$ alone, so $b>100$, but $o$ strictly quiet against $i$ sure requires $b<1$.
* Clamp $n$ at odds $a$. To finish with sure $i$, the first quiet actor cannot be $o$, who would join the sure pair $ip$ regardless of $n$. For $p$ strictly quiet against sure $i$ with $o$ absent we need $a>1$, while for $o$ strictly quiet against sure $i$ with $p$ absent we need $a<1$.

### Four screened budgets and three proper actors

Nevertheless **all sixteen higher passive prices** work at these modified joins and the printed singleton matrix. Own levels may again be signed. In fact the two altered joins can be any strictly negative numbers. The sure budgets of $o,n,p,i$ remain respectively $-1.1,-1.25,-2,-296$ at the displayed mixed responses. Use exact-coalition punishment after refusal whenever the passive receipt plus the positive part of its join is at most the corresponding budget. Otherwise in particular
$$
 X=P_o(in)>-2.1,\qquad Z=P_i(on)>-296.
$$
All passive receipts of $n,p$, including singletons, strictly exceed their own budgets.

Keep $p$ quiet. For every $a>1$ (odds of $n$) choose positive $i,o$ odds $y,t$ from the stationary indifferences
$$
 -a+y+Xay-(a+y+ay)(-4a+(a-1)y)=0,
$$
$$
 -a-t+Zat-(a+t+at)(20a-(80a-1)t)=0.
$$
The first quadratic has positive constant and negative leading coefficient. The second has negative constant and positive leading coefficient. Thus each has a unique simple positive root varying continuously in $a$. In the first equation the joining sum equals the conditional passive mean, which is strictly above $-2.1$. Thus $(a-1)y>4a-2.1$. The joining sum for the quiet $p$ is
$$
 t+y-a-at-ay-ty-aty\le -a-(a-1)y<-2 .
$$
This is below its conditional passive mean, so $p$ always obeys.

As $a\downarrow1$, $y\to\infty$. The positive second root extends to $a=1$ with $t(1)<4$, since the second polynomial there at $t=4$ is $2659+4Z>0$. The joining sum for $n$ is $y-20t-yt/4$, tending to positive infinity, above its bounded conditional passive mean. As $a\to\infty$, the first two equations equate their respective joining sums to bounded conditional means. Hence $y\to4$ and $t\to1/4$. The joining sum of $n$ now tends to $-1.25$, strictly below every one of its passive receipts. Continuity gives an interior point with $n$ indifferent too. The three proper actors and the quiet guard give the original signed uniform payoff by the stationary argument. This proves existence on the barrier table without weakening the strict obstruction to the ordered test.

### A direction test before even the W15 singleton magnitudes

In fact **the same modified directions, including arbitrary negative $d_n(p),d_n(ip)$, can be fixed before every hard W15 singleton matrix, every independent positive joining row factor, all sixteen higher passive receipts and all signed own levels**. Here is a sufficient test on directions alone which also contains a nonempty open set. Keep the signs of 101516340. The following notation refers to joining increments only:
$$
 C=d_o(in),\quad r=-d_o(i)/C,\quad B=-d_o(n),\quad
 h=-d_i(o)/d_i(on),\quad t_*=-d_n(i)/d_n(io).
$$
Let $L_o$ be the mixed sure-$o$ budget from the four-factor proof. Define $L_p$ by the sure-$p$ response with $n$ quiet and $i,o$ at respective odds $Y_p=-d_o(p)/d_o(ip)$ and $T_p=-d_i(p)/d_i(op)$, so
$$
 L_p=Y_p d_p(i)+T_p d_p(o)+Y_pT_p d_p(io).
$$
Put $D=-d_p(n)$, $u=-d_p(in)$, $v=-d_p(on)$, $e=d_p(o)$, $f=d_p(i)$. Require
$$
 r>h,\qquad Br+L_o-Cr/(1+r)\ge0,\qquad B\ge C/(1+r)^2,\qquad
 vr\ge e,\qquad ur\ge f,
$$
$$
 Dr+\frac{u}{C}(Br+L_o-Cr/(1+r))\ge\max(e,f)-L_p .
 \tag{3}
$$
All tests are invariant under independent positive row factors. In the modified direction $r=1$, $h=1/80$, $B=4$, $C=D=u=v=e=f=1$, and the last comparison is $3.4>3$. To enter the strict interior increase $u,v$ slightly. No condition uses the magnitude of either altered join.

For the proof use actual scaled joins in these formulas. Exit immediately by sure $o$ or sure $p$ if any rival coalition caps that owner at its budget by the exact-coalition punishment. Otherwise all passive receipts of $p$ exceed $L_p-\max(e,f)$. Also $G_{on}>L_o$, $P_o(in)>L_o-C$ and $G_{oi}>0$. We may assume $L_o<0$ since $G_{on}<0$.

We will also use the sure-$n$ response $(Y,T)$ above with $p$ quiet, and the sure-$i$ response $(a,t)=(r,t_*)$ with $p$ quiet. The latter makes $o,n$ indifferent and $p$ strictly prefers waiting because $f-ur\le0$ and both remaining joins against $io,ino$ are negative. On either sure face, if the owner's stationary field against its prescribed rivals is nonpositive, use stationary repetition of those rivals as the refusal punishment. Indeed, writing $N,W,J$ for that owner's passive sum, nonempty sum and joining sum in odds, $N-WJ\le0$ implies both $N/W\le J$ and $(N+J)/(1+W)\le J$. These two offers bound all replacements by the geometric stopping argument. The owner's sure budget is exactly $J$. Thus assume both stationary fields are strictly positive there.

For every $a>r$ let $p$ wait and solve the two indifference equations
$$
 aG_{on}+yG_{oi}+ayP_o(in)=(a+y+ay)(-Ba+C(a-r)y),
$$
$$
 aG_{in}+tG_{io}+atP_i(on)=(a+t+at)(ad_i(n)+d_i(on)(a-h)t).
$$
As before the residuals left minus right have constant and leading signs $(+,-)$ and $(-,+)$ respectively. The first constant is $a(G_{on}+Ba)>0$ and the second is negative by $G_{in}<0$. Thus the positive roots are continuous and simple. The first joining sum exceeds $L_o-Ca/(1+a)$ by weighting its three passive receipts, since $ay/(a+y+ay)<a/(1+a)$. Hence
$$
 C(a-r)y>Ba+L_o-Ca/(1+a).
$$
The right side is nondecreasing for $a\ge r$. The joining sum for $p$ is at most $-Da+(e-va)t+(f-ua)y\le-Da-u(a-r)y$, which by (3) lies below the passive floor. This pays $p$ throughout the branch.

At $a=r$ the first equation has no nonnegative finite solution because its joining sum would be $-Br\le L_o-Cr/(1+r)$, strictly below the conditional passive mean. Thus $y\to\infty$ as $a\downarrow r$. The second positive root extends to $r$, where $t(r)<t_*$ by the stationary field test for sure $i$. Consequently $J_n=yd_n(i)+td_n(o)+yt d_n(io)$ tends to positive infinity. At $a\to\infty$ bounded conditional means again imply $(y,t)\to(Y,T)$, and the stationary test for sure $n$ gives the opposite strict sign of the field there. This proves the crossing and the original payoff. All inequalities apply before scaling and require only the indicated signs of the singleton data. This leaves other joining ratios open.
