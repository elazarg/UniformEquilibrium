# An equilibrium at the six-price nonstationary W21 game

The fixed six-price W21 game that excludes all stationary prescriptions, every sure opening, and both earlier three-date constructions has a proper three-date uniform equilibrium. All four players mix on the first two dates. Only $u,v$ mix on the third. The construction persists on a full-dimensional open neighborhood of the original payoffs. This is an ordinary mathematical proof with an exact rational certificate. It settles this fixed table and a neighborhood within the six-price support, leaving unrestricted W21 open. [Original game and exclusions](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md)

## The original game and its period

In the order $(u,v,a,b)=(1,0,2,3)$, the centered foreign singletons are
$$
 G=\begin{pmatrix}
 0&-8&8&3\\
 -5&0&-1&4\\
 9&9&0&-1\\
 -4&1&5&0
 \end{pmatrix}.
$$
The six nonzero centered higher rewards are $Z_a(uva)=8800$, $Z_u(vb)=33$, $Z_a(uvb)=17400$, and $(Z_u(I),Z_v(I),Z_b(I))=(10000,6880000,1756000)$. At the benchmark the original own singleton levels are all one. The profile below works with every choice of signed own levels for this same centered table. In the displayed order the equilibrium probabilities lie within $10^{-10}$ of the following box center, with ten coordinates given as integers divided by $10^{20}$.

| Phase | $u$ | $v$ | $a$ | $b$ |
| --- | ---: | ---: | ---: | ---: |
| First | 2472373251676812391 | 6855230802623280394 | 28708348695943305 | 1478080663810037196 |
| Second | 224782204385818886 | 96030732831943127077 | 25516159556725015 | 20740403781892010691 |
| Third | 12614706937675601794 | 36348003097646044 | fixed zero | fixed zero |

Write $H_t,P_t,Q_t$ for the vectors of rival blank probabilities, unconditional nonblank receipts when waiting, and immediate forced-Quit offers at phase $t$. For player $i$, sample the three rivals independently according to that row's hazards to obtain a coalition $D$. Then $H_{t,i}=\Pr(D=\varnothing)$, $P_{t,i}=\mathbb E[Z_i(D)]$ with the empty receipt set to zero, and $Q_{t,i}=\mathbb E[Z_i(D\cup\{i\})]$. Use phase indices $0,1,2$ cyclically and entrywise products. Put
$$
 V_0=Q_0,\quad V_1=Q_1,\quad W_2=P_2+H_2 V_0,\quad
 V_2=(Q_{2,u},Q_{2,v},W_{2,a},W_{2,b}).
$$
The ten fields $F$ are the four coordinates of $V_0-P_0-H_0V_1$, the four of $V_1-P_1-H_1V_2$, and the $u,v$ coordinates of $Q_2-W_2$. They express true continuation indifference at every scheduled position. The other two inequalities are $(W_2-Q_2)_{a,b}\ge0$. They test the genuine ability of the quiet players to join $u,v$ on the third date. In particular the offer to $a$ includes its price 8800 on the triple $uva$.

The three dates have distinct probability variables. Each stage term is affine in each of its variables separately, and each term in every product above uses any given phase at most once. All ten fields and both guard margins are therefore multiaffine on the ten-dimensional box, also when the reward coefficients are perturbed.

## Exact existence and stability

Let $c$ be the rational center above and $r=10^{-10}$. Form $B=DF(c)^{-1}$ with exact rational elimination. On each of the $2^{10}$ vertices of $c+[-r,r]^{10}$ the attached calculation proves, componentwise,
$$
 |x-BF(x)-c|<r/50000,\qquad (W_2-Q_2)_{a,b}>6/25.
$$
The derivative columns are evaluated exactly by incrementing a single input to the polynomial by one. The checker verifies the identity matrix on the reduced left block, the two strict guard bounds, and all ten image bounds at every vertex. Run the following command at the repository root. [Standard-library rational checker](../experiments/CODEX_PRICE_SIMPLEX__W21_THREE_DATE_BROUWER_BOX.py)

```sh
python3 math/experiments/CODEX_PRICE_SIMPLEX__W21_THREE_DATE_BROUWER_BOX.py
```

Multiaffine interpolation makes every interior value a convex combination of the vertex values. Thus $x\mapsto x-BF(x)$ takes the box into itself, and both quiet comparisons hold throughout. Brouwer supplies a fixed point and invertibility of $B$ gives $F=0$. In fact this root is unique in the displayed box. Each partial derivative of each image coordinate is interpolated from differences at opposite ends of parallel box edges, divided by $2r$. Its absolute value is below $1/50000$. The image map is a contraction in the maximum norm, with constant at most $1/5000$. The box is inside the open probability cube. Even keeping this same $B$ and box, the finitely many strict vertex bounds for mapping into its interior and for positive waiting margins persist when all rewards vary slightly, producing the asserted open neighborhood.

On the actual infinite calendar repeat these three independent rows. Every prescribed action maximizes the one-step payoff against the displayed next-phase value, including both unused Quit actions. After deleting any player's clock at least one rival has positive quitting probability on the first and second dates of every period. The chance that all rivals survive $n$ periods therefore decays geometrically, uniformly over replacements by the deleted player. Iterating the one-step comparisons proves that $V_0$ is the actual native payoff and each coordinate is its unrestricted best-response payoff. Finite average-horizon expected payoffs converge uniformly over such replacements by the same geometric tail. Restoring the four own levels adds each recipient's constant at every eventual exit for both its assigned strategy and its deviations. In particular $\mathbf1+V_0$ is the original uniform-equilibrium target at the benchmark. All four players have strictly positive first-exit incidence on this solution. A lower bound on the number of participants in other equilibria requires a separate exclusion proof.

## Every real grand reward in the second recipient's row

Vary $R_v=Z_v(I)$ over the whole real line while retaining the five other prices and the singleton data. Every resulting original game has a uniform-equilibrium payoff. In the absorbing first-quitter rank classification its exact minimum is four for $R_v>0$ and three for $R_v\le0$. This whole-line conclusion also holds on a neighborhood of the five fixed positive prices and the twelve foreign singleton comparisons within this six-position template. All own singleton levels may be prescribed independently. The proof bridges two genuine sure openings with a continuous family of the three-date equilibria above.

On the middle part use as parameter $s\in[.78,1]$ the hazard of $v$ at the second phase. Replace that free hazard in the ten variables by $y_5=R_v/10^7$, leaving the other nine coordinates as before. At fixed $s$, use exactly the same ten equations $F(y,s)=0$ and quiet comparisons. They are multiaffine in all eleven variables together. In particular the reward $R_v$ appears linearly in an offer, and no stage product multiplies two rewards. The attached rational verification establishes a continuous solution $y(s)$, with all nine probability coordinates strictly between zero and one and both quiet guards strict. At its left endpoint $0<R_v(.78)<6{,}680{,}000$. At its right endpoint the second-phase $v$ is sure; the active equation still holds there. All other scheduled probabilities are proper. It is unnecessary to prove monotonicity of $R_v(s)$.

The verification divides the parameter range into the 220 closed intervals $[k/1000,(k+1)/1000]$ for $780\le k<1000$. In each interval it obtains two rational endpoint approximations $e_-,e_+$, a rectangular box with midpoint $m$ and positive coordinate radii $r_j$, and a single rounded rational inverse matrix $B$. The two endpoint approximations lie in the central half-box. At all $2^{10}$ vertices $y$ and at each endpoint $s_\pm$ it verifies
$$
 |(y-BF(y,s_\pm))_j-(e_\pm)_j|<r_j/20
 \quad(1\le j\le10),\qquad (W_2-Q_2)_{a,b}>0.
$$
All hazards and the price coordinate are represented on an integer grid of denominator $10^{16}$, and both the residuals and the verification inequalities are evaluated by exact integer arithmetic. The Newton approximations used to select comparison boxes have no independent role in the proof. [Continuation checker](../experiments/CODEX_PRICE_SIMPLEX__W21_GRAND_PRICE_CONTINUATION.py)

```sh
python3 math/experiments/CODEX_PRICE_SIMPLEX__W21_GRAND_PRICE_CONTINUATION.py
```

At fixed $s$ multiaffinity sends the full box strictly into itself and keeps the guard margins positive. In the maximum norm weighted by the radii, each of the ten column derivatives in an image coordinate is at most $1/20$ by subtracting the endpoint-specific bounds on parallel edges. These derivative bounds extend to the interior and all $s$ by interpolation. The map is a contraction with constant at most $1/2$, uniformly on this interval. In particular $B$ is nonsingular: $B D_yF=I-D_y(y-BF)$ is invertible at the center by the norm bound. The unique fixed point therefore solves the actual field and varies continuously in $s$. At a shared endpoint it lies within the preceding coordinate radii divided by twenty of the common approximation $e_+ = e'_-$. The checker verifies that this smaller rectangle is within the next slab's box. Uniqueness on the next box glues the roots, even though its preconditioner can differ. Strict validity of the original nine probabilities and the claimed left-end bound are also tested by the checker. The same Bellman and absorption verification applies at every point of the path.

For every $0<R_v\le6{,}680{,}000$ use the existing sole-$b$ opening. Set $C=1/17400$, $E=4/R_v$. Let $X$ be the positive root of $3X^2+33CX=10000CE$. The sure margin has the sign of $4X^2-C-5E+1756000CE$. Both $X$ and this last expression increase in $E$, because $1756000C>5$. At $R_v=6{,}680{,}000$ the quadratic residual at $X=1/10000$ is $-180863/1452900000000$ and the margin evaluated there is $2029/363225000000>0$. This proves the strict sure guard on the lower positive range. At every $R_v\le0$ the pure first-date coalition $uab$ is a Nash opening. Every participant would receive zero in native units upon refusing, and outsider $v$ would receive $R_v$ by joining and zero by waiting. [Original sole-owner tests](../revisit/FIVE_NONSINGLETON_REWARDS_AND_THE_SIX_ENTRY_FRONTIER.md#all-sure-openings-on-the-residual-template)

At $s=1$ the second phase itself is a sure-$v$ opening. The continuation price on a sole-$v$ refusal and rival blank is the next phase's $V_{2,v}=0$, since $u$ alone can join $v$ there and $Z_v(uv)=0$. A diffuse hostile rival can hold $v$'s native punishment at most at zero for every $R_v$. Keeping this first-date product, increasing the grand price of the sure owner only increases its joining advantage. All three rival comparisons remain exact. Thus the sure opening covers every $R_v\ge R_v(1)$. The continuous price path between the two endpoints covers the interval between the lower and upper constructions. Signed original payoffs follow for the sole-sure openings by the original punishment comparison and for the proper periods by the geometric deletion bound.

For every positive $R_v$, the independently reviewed three-identity criterion depends on $K,N,L,G$ and not on this grand reward. Its benchmark inequalities are strict, $KN>8L$ and the admissible triple's maximum $K$ is below $6502$. Thus four identities are necessary on the whole positive line, and the producers just proved make that minimum attainable. For $R_v\le0$ all singleton tests and all proper pair tests still fail because pair participating receipts are zero and the singleton comparisons strictly signed with a hostile recipient in each column. Every pair other than $uv$ contains a player who prefers the mate's favorable singleton to the pair; $a$ strictly invades the sure pair $uv$. The complete pair result therefore gives a lower bound of three there, attained by $uab$. [Reviewed rank necessity](ASTRA_ORDERED_DEBT__A_SIX_PRICE_WITNESS_TWENTY_ONE_TABLE_WITH_NO_STATIONARY_RETURN.md#a-three-identity-criterion-over-the-whole-two-passive-withdrawal-supports) · [Original pair classification](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair)

Finally, small changes in the five other prices and in $G$ preserve all the strict bounds at the finitely many vertices, with the same boxes, preconditioners and reference endpoints. The inequalities showing that the lower opening covers $R_v\le6{,}680{,}000$ are strict, including the positive coefficient of $E$, so the same monotonicity argument applies to the perturbed sole-$b$ formula. The nonempty lower overlap persists. At the upper endpoint the three-date second-phase opening continues to have $V_{2,v}=0$ everywhere on this sparse template. The high-price and nonpositive-price verifications therefore persist on that whole neighborhood. Strict rank conditions are unchanged there. This classifies the line through one open set of the other five prices, not every positive six-price W21 game.

## The two independently free grand rewards and the unresolved bounded region

Now free $r=R_u$ as well as $R_v$, fixing $G,K,N,L,R_b$ at the displayed benchmark values. If either grand reward is nonpositive, original UE has exact absorbing rank three: use $uab$ for $R_v\le0$, or $vab$ for $R_u\le0$. The opposite outsider's passive payoff on that triple is zero in both cases, and all pair exclusions still apply. If $r,R_v>0$, any absorbing equilibrium sequence needs all four identities by the same three-identity criterion. Exact rank four is attained throughout the complement of the following explicit bounded open region in that quadrant, and on the earlier band through $r=10{,}000$ inside it.

Write $R=1756000$, $C=1/17400$, $K=8800$, $L=17400$. For $r>0$ use the unique $Y=Y(r)$ with $0<Y<\min(33/r,K/(9R))$ satisfying $(K-9RY)(33-rY)=8L$, and set
$$
 A(r)=4R-\frac{L(5+RY^2)}{Y(K-9RY)}.
$$
For the other boundary let $B(r)$ be the unique $v>0$ such that, at $E=4/v$ and the positive solution $X$ of $3X^2+33CX=rCE$, one has $4X^2-C+(RC-5)E=0$. Both boundary functions are real algebraic. Equivalently eliminate $E$ with $(4rC+3(RC-5))X^2+33C(RC-5)X-r C^2=0$. A single real algebraic number $r_*$ in $(88{,}000,89{,}000)$ satisfies $A(r_*)=B(r_*)$. **Every original game on the entire real $(r,R_v)$ plane passes a sure opening exactly outside**
$$
 0<r<r_*,\qquad B(r)<R_v<A(r). \tag{4}
$$
In particular every $R_v\in\mathbb R$ is now decided for every $r\ge r_*$, as well as every $r\le0$. The region (4) identifies exactly where the remaining dynamic problem can occur. Inside it the checked three-date line supplies further original solutions, without a claim for all of (4).

To verify the two boundaries, the earlier exhaustive positive-price tests leave only sole $b,v$, since $KN>8L$. At sole $v$ the odds of $u,a,b$ are $1/(RY),Y,(K-9RY)/L$. Its own guard is exactly $R_v\ge A(r)$. At sole $b$, $X$ and the margin increase strictly with $E$ at fixed $r$ and the margin tends from $-C$ to positive infinity as $E$ ranges from zero to infinity. This gives exactly $R_v\le B(r)$. The equality cases of both tests are included. $B$ is continuous and strictly increasing in $r$, with $B(0)=4(R-5/C)=6676000$ by continuous extension and $B(r)\to\infty$.

For uniqueness of the crossing, $Y$ decreases strictly from $Y(0)=(K-8L/33)/(9R)$ to zero. The derivative of $(5+RY^2)/(Y(K-9RY))$ has the sign of $RKY^2+90RY-5K$, whose unique positive zero $Y_*$ is greater than $27/100000$ and less than $Y(0)$. Thus $A$ first increases and then decreases strictly to minus infinity. The initial increasing part ends before $r=10000$, since at $Y=27/100000$ the corresponding $r=(33-8L/(K-9RY))/Y$ equals $961700000/113323<10000$. On that first part $A\ge A(0)=389242475/56>6800000$, whereas $B\le B(10000)<6800000$. For the last inequality take $E=4/6800000$: the sole-$b$ quadratic at $X=1/6000$ has positive residual $121/1972000000$, and its margin at this upper bound is $-4157/4437000000$. After that initial part $A$ decreases while $B$ increases, proving the single crossing and (4).

For the stated integer bracket one can check the following signs with the same two univariate quadratics. Each number in the last two columns is the floor of the corresponding positive root times $10^{10}$, verifiable by substitution at adjacent integers.

| $r$ | Test $R_v$ | $\lfloor10^{10}X\rfloor$ | $\lfloor10^{10}Y\rfloor$ |
| ---: | ---: | ---: | ---: |
| 88000 | 6927000 | 7199553 | 1367381 |
| 89000 | 6928000 | 7252121 | 1357529 |

On the first pair of rational intervals both sure-owner margins are strictly negative, so $A(88000)>B(88000)$. On the second they are both strictly positive, so $A(89000)<B(89000)$. A uniform vertical bound on (4) follows from $Y(K-9RY)\le K^2/(36R)$, which gives $A(r)\le4R-180RL/K^2=841310575/121<6953000$. Thus potential failures on the full two-price plane also satisfy $6676000<R_v<6953000$. These numerical bounds concern the displayed four other prices, while the algebraic boundary tests give their own analogues at neighboring data.

## The whole second grand-price line for every first grand up to 5000

Keep the four benchmark prices $K,N,L,R_b$ and its singleton matrix. Every game with $0\le R_u\le5000$ and **arbitrary real** $R_v$ has an original uniform-equilibrium payoff. On the positive quadrant its exact minimum absorbing rank is four; on the two axes or with a nonpositive grand the earlier exact rank-three conclusion applies. This answers an entire strip of the bounded region (4). The theorem also holds on a neighborhood of the four fixed prices and the singleton magnitude within the sparse template.

It suffices to obtain a physical equilibrium throughout the closed rectangle $0\le R_u\le5000$, $6{,}675{,}000\le R_v\le6{,}953{,}000$, since the sure tests above cover the complement of (4). Use a full date of proper odds $(x,y,s,t)$, then a solo $b$ date of probability $p$, then a pair date of odds $(P,Q,0,0)$, then repeat. The solo date can be blank. Write $A,B,U,V$ for the full date's genuine forced receipts in the respective rows $a,b,u,v$. The pair has $P=V/5$, $Q=U/8$, so the two mates are indifferent and their assigned values zero. Its assigned values for the outsiders when waiting are
\[
 D=(1+P)(1+Q),\qquad A_1=[9(P+Q)+A]/D,\qquad B_1=(-4P+Q+B)/D .
\]
Thus at the solo date the two mates' child values for the full date are $3p,4p$, and $a$'s is $A_s=(1-p)A_1-p$. The assigned $b$ value there is $(1-p)B_1$ and the solo comparison requires $B_1=0$ if $p>0$. At the pair the genuine quiet gains are $A_1-8800PQ/D$ and $B_1$.

Prescribe controls $y,S,p$ and set $s=S/10000$. The full date's two mate comparisons determine the other two odds exactly:
\[
 t=\frac{8y-8s-3p}{3+33y-R_uys},\qquad
 x=\frac{4t-s+4p}{5+R_vst}.
\]
The remaining two full waiting fields after clearing the rival blank probabilities are
\[
 f_a=9(x+y)-t+17400xyt+A_s-8800xy,\qquad
 f_b=-4x+y+5s+(1-p)B_1-1756000xys .
\]
In particular no native $b$ grand has been omitted from its full comparison. All quantities are continuous on the control and price ranges used below.

Use the control prism
\[
 13/10\le y\le 43/20,\qquad
 114/100\le S\le19/10,\qquad 0\le p\le1/1250 .
\]
The [integer interval certificate](../experiments/CODEX_PRICE_SIMPLEX__W21_LOW_FIRST_GRAND_PRISM.cpp) proves the following six strict sign conditions **uniformly on the entire price rectangle**:

1. $f_a<0$ on the low $S$ face and $f_a>0$ on the high $S$ face.
2. $f_b<0$ on the low $y$ face and $f_b>0$ on the high $y$ face.
3. Whenever $f_a=f_b=0$, the two values $A_1-8800PQ/D$ and $A_s$ are strictly positive. At every such simultaneous zero on the high $p$ face, $B_1>0$.

For clarity the checker uses $r=R_u/1000$, $v=R_v/10^6$, $p_s=1000p$, the integer denominator $10^{10}$ for outward rounding, and no floating point. Its leading factors $P=20vxSt/[(1+x)(1+s)(1+t)]$, $Q=rySt/[80(1+y)(1+s)(1+t)]$ and $A=8800xy/[(1+x)(1+y)(1+t)]$ are the actual forced values divided by the indicated singleton losses for the mates, and the actual offer of $a$. It evaluates $B-4P$ by factoring out $xS/[(1+x)(1+s)]$ from
\[
 175.6\,xyS/[(1+x)(1+y)(1+s)]
 -80v\,xSt/[(1+x)(1+s)(1+t)] .
\]
Writing $H=3+33y-r y S/10$ and $d_0=8s+3p$, the remaining factor is
\[
 \frac{y[526.8-640v+(7199.6-640v)y-17.56r yS]
       +d_0[80v(1+y)-175.6y]}{(1+y)(H+8y-d_0)} .
\]
These terminating decimals are exact rationals. The other factored term is $y-175.6xyS$. Multiplying its coefficient $1-175.6xS$ by $5+100vSt$ gives $5+(100v-702.4)St+175.6S(s-4p)$. The checker verifies positive denominators and positive $x,t$. A cell away from $f_a=f_b=0$ can discharge either of the last implications by a strict sign for one field. Every accepted cell has its strict sign from integer arithmetic, and the two closed children of every split cover their parent. Compile and run at the repository root:

```sh
g++ -O2 -std=c++17 -fsanitize=undefined math/experiments/CODEX_PRICE_SIMPLEX__W21_LOW_FIRST_GRAND_PRISM.cpp -o /tmp/w21_low_first_grand
/tmp/w21_low_first_grand
```

For each pair of prices, map the prism into itself by coordinatewise projection of $(y-f_b,S-f_a,p-B_1)$. Every fixed point has $y,S$ interior by the four face signs. Thus $f_a=f_b=0$, and the last strict implication excludes $p=1/1250$. At $p=0$ it gives $B_1\ge0$ by projection, and at $p>0$ it gives $B_1=0$. Consequently $b$ both passes when quiet at the pair and can mix when prescribed at its solo date. The guard on $A_s$ guarantees $a$ prefers to wait there, and the other two solo waiting values are nonnegative. At $R_u=0$ the pair's $Q$ is zero; its quiet $v$ still attains the same value by construction. At all positive parameters both pair odds are positive. The proper full date guarantees geometric rival absorption for the profile and every unilateral behavioral replacement, giving the original signed uniform payoff.

All strict signs are stable on the compact parameter and control rectangle. For nearby singleton data take $P=V/(-G_{vu})$, $Q=U/(-G_{uv})$ and eliminate the main mate indifferences with the perturbed coefficients. The two eliminated denominators are uniformly positive. All subsequent comparisons retain their finite strict margins on the same faces and off the simultaneous-zero set by compactness. The two sure boundaries used outside the certificate also remain inside its $R_v$ endpoints, uniformly over $0\le R_u\le5000$, since $B(0)=6{,}676{,}000$ and the strict upper estimate following (4) is below $6{,}953{,}000$. This gives the stated robustness within the six-price table. No rank assertion for arbitrary additional higher entries is needed.

## How the rank changes at a zero grand

Keep the four fixed benchmark prices and suppose $6{,}676{,}000<R_v<A(0)$. At $R_u=0$ the sure $vab$ triple gives absorbing rank three. As $r=R_u\downarrow0$, the four-owner solutions from the preceding section stay physically distinct from that triple. More generally, along **every** sequence of nearly absorbing original calendars with full regret $o(r^2)$, the first-exit incidence of **each of the four players** is bounded below uniformly. The bound may depend on $R_v$. All three members $v,a,b$ already have such an incidence floor for every vanishing-regret sequence at the limiting table itself. The two required accuracy limits are different.

First, no materially reached date on the varying games can have $q_v,q_a,q_b\to1$. If this happened, $q_u\to0$: a positive limit for $q_u$ would give $a$ a strictly positive waiting receipt $Lq_u$ and zero limiting offer, while $a$ quits with probability approaching one. Write
\[
 x=q_u,\quad y=1-q_v,\quad s=1-q_a,\quad t=1-q_b,\quad
 h=\max(x,y,s,t).
\]
For each owner its conditional regret at the date is still $o(r^2)$. Its Quit offer and the result of waiting one date and following its assigned continuation give a two-action comparison. The regret bounds $q_i$ times the positive wait advantage and $(1-q_i)$ times the positive Quit advantage. Continuations are bounded on this fixed finite-price sequence. Owner $u$'s immediate offer is $r(1-y)(1-s)(1-t)$; waiting yields $Ns+O(h^2)$ including the rival blank. Since $u$ is almost quiet, $h\gtrsim r$. For each of $v,b,a$ the wait-minus-Quit advantages, respectively, are
\[
 ds-ft-R_vx+O(h^2),\qquad ls+gy-R_bx+O(h^2),\qquad
 Lx+it-jy+O(h^2).
\]
Here $(d,f,l,g,i,j)=(4,1,1,5,9,1)$. Each high owner's rival blank probability is $O(h^2)$, so these first orders apply at arbitrary physical successor values. Divide $(x,y,s,t)$ by $h$ and pass to a limit $(X,Y,S,T)$ of maximum component one. The three high owners' Quit probabilities give
\[
 R_vX\ge dS-fT,\qquad R_bX\ge lS+gY,\qquad jY\ge LX+iT .
\]
It follows that $X>0$ and $Y>0$: if $X=0$ the last two inequalities kill all four variables, while $Y=0$ would now contradict $L X>0$. The actual Wait probability of $v$ is therefore at least a positive multiple of $h$. Its opposite one-step comparison at error $o(r^2)=o(h^2)$ gives equality $R_vX=dS-fT$. Combining with the other two inequalities gives
\[
 R_bX\ge (lR_v/d+gL/j)X+(lf/d+gi/j)T .
\]
This contradicts $R_v>d(R_b-gL/j)/l=6{,}676{,}000$. The argument also excludes this triple corner on every materially reached restart of a sequence of such inputs.

Next apply the [absent-coalition transport](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#transporting-an-absent-original-coalition-even-when-all-four-owners-act) at the limiting table with receiver $u$ and rival coalition $vab$. There is no singleton-$u$ solution by the pair criterion. Nor can $u$ be sure at any opening: if $v$ is below sure its waiting singleton from a sure $u$ is strictly negative unless $a$ or $b$ is sure, whereas joining guarantees zero. If $a$ is sure and $b$ is below sure, and $v$ is below sure too, waiting against the singleton $a$ pays $u$ a strictly positive amount, while its offer is zero. If $b$ is sure and $a$ is below sure, waiting pays $u$ a strictly positive conditional mixture of $c$ and $N$. If $a,b$ are both sure and $u$ acts, $v$ strictly wants to join for $R_v$ and then $a$ prefers waiting for $L$. Finally if both mates are sure, any positive $a$ would force $b$ sure by $R_b>0$, at which $a$ prefers waiting. With $a=0$ their comparisons require $q_b\le m/(m+N)$ and $q_b\ge K/(K+L)$, inconsistent with $KN>mL$. This exhausts the possibilities for sure $u$.

If prescribed exact $vab$ had vanishing probability on a vanishing-regret limiting-table sequence, its prescribed law would therefore transport to any fixed positive $R_u$ with all the same low regrets. In particular omitting any of $v,a,b$ would make that exact coalition vanish, and would transport the same omission to a strictly positive grand. This contradicts the four-identity theorem at that table. Hence $v,a,b$ individually have the claimed materiality at the limiting table and on the approaching positive-price games, since their vanishing-regret sequences also have vanishing regret at the limit.

Finally suppose $u$'s incidence vanished along the varying near-equilibria. The same calendars give vanishing regret and vanishing $u$ incidence at the limiting game, including on any fixed positive survival floor. At any material date a subsequence approaching a sure head would have $u$ quiet there. The only feasible sure head in the child $vab$ that is compatible with the original $u$ at this limiting table is the pure $vab$ triple. Indeed with $v$ sure the positive singleton receipts of $a$ and $b$ from $v$ force each of them to wait unless the other is sure. If both wait, $u$ can stop to avoid $G_{uv}<0$. With $b$ sure and $v$ below sure, the positive singleton receipt $d$ forces $v$ quiet unless $a$ is sure; if $v$ is quiet, $a$ strictly wants to join against the singleton $b$, and then $b$ wants to wait for $a$. If $a,b$ are sure with $v$ below sure, $b$ also strictly gains by waiting for the positive-probability singleton $a$. With $a$ sure and neither other owner sure, $v$ strictly wants to join to avoid its negative singleton receipt from $a$. Thus a potential sure row on this sequence must approach the triple corner, which the first part has excluded.

The no-sure step here gives the uniform Continue margin used in the [three-owner positive-recipient argument](ASTRA_TRIPLE_RAY__THREE_FIRST_QUITTERS_ON_THE_SIX_ENTRY_W21_FRONTIER.md#original-table-and-stationary-triple). More explicitly, if there were no common margin for all fixed material restart floors, one could select a sequence of conditional calendars with the same near-absorption and vanishing $u$ incidence, with regret still $o(r^2)$, and an initial hazard tending to one. The diagonal selection is possible by taking the original errors arbitrarily small relative to each selected fixed floor before changing that floor. The preceding classification and corner test preclude such a sequence. All pair tests fail also at the limiting price. Consequently on every materially reached suffix both $v$ and $a$ have first incidence bounded below, and before half of either such incidence can be lost at a survival cut, its singleton has probability bounded below by the three Continue margins. Owner $b$ thus has strictly positive assigned value on each such suffix: its singleton receipts from $v,a$ are positive, its passive $va$ receipt is zero, and all its own joining receipts in $vab$ vanish. Its immediate offer is $o(1)$ on these cuts since only $u$'s presence could pay its grand. The full cap-loss sum forces its own first incidence to vanish before each fixed survival cut. The remaining tail has at most that cut's survival, contradicting the already established incidence of $b$. This rules out asymptotic omission of $u$. No bound uniform in the accuracy-to-price ratio is asserted for profiles whose regret is only $O(r)$; playing the limiting triple has precisely that order of error.

## Connecting the full second-price lines between 5000 and 11000

At the four fixed benchmark prices and its singleton matrix, **every $R_u\le11000$ and every real $R_v$ has an original uniform-equilibrium payoff**. For $R_u,R_v>0$ its exact absorbing rank is four. For either grand nonpositive its exact rank is three. The new case $5000\le R_u\le11000$ uses two full dates per period. The conclusion on this strip persists for nearby singleton magnitudes and four fixed prices within the six-price template, with arbitrary signed own levels.

Order each period as the main full date, pair $uv$, then the other full date. Denote their odds by $(x,1/\theta,s,t)$, $(P,Q,0,0)$ and $(x_1,y_1,s_1,t_1)$. At $\theta=0$ the main $v$ is sure. For a full date $(x,y,s,t)$ write $U,V,A,B$ for the four actual forced offers. Their numerators are $R_uyst,R_vxst,Kxy,R_bxys$, each divided by the product of the three rivals' $1+\text{odds}$. Values across $\theta=0$ are evaluated by continuity. Subscript one indicates the offers at the other full date. Control $s,x,t_1,s_1$. The two mate comparisons at the main date, where their child values are zero, determine $t$ and the grand price itself:
\[
 t=\frac{8-8s\theta}{33-R_us+3\theta},
 \qquad R_v=\frac{4t-s-5x}{xst}.
\]
At the other full date the child mate values are $U,V$, so the mate odds must be
\[
 y_1=\frac{8s_1+3t_1+U}{8-33t_1+R_us_1t_1},
 \qquad x_1=\frac{V+4t_1-s_1}{5+R_vs_1t_1}.
\]
Set $P=V_1/5$, $Q=U_1/8$. With $D=(1+P)(1+Q)$ the pair's quiet waiting values are $A_p=[9(P+Q)+A_1]/D$, $B_p=(-4P+Q+B_1)/D$. Its quiet margins are $A_p-KPQ/D$ and $B_p$. The four remaining full-row waiting-minus-quitting fields, divided by rival blank probabilities and multiplied by $\theta$ when needed at the main row, are
\[
 \begin{split}
  &9(1+\theta x)-\theta t+Lxt+\theta A_p-Kx,\
  &1+\theta(5s-4x+B_p)-R_bxs,\\[-5pt]
  &9(x_1+y_1)-t_1+Lx_1y_1t_1+A-Kx_1y_1,\
  &-4x_1+y_1+5s_1+B-R_bx_1y_1s_1 .
 \end{split}
\]
Each zero with positive finite remaining odds and nonnegative quiet margins gives exact original behavioral optimality by the geometric rival tail from the other full date.

Use $r=R_u/1000$, $v=R_v/10^6$ and scaled controls $z=(10^4s,10^4x,100t_1,10^4s_1)$. A rational interval verification produces a continuous function $z(r,\theta)$ on the closed rectangle $[5,11]\times[0,8/25]$, solving these four fields. The five eliminated odds and the price are positive, and both original quiet margins are strict. At $\theta=8/25$ the price is less than $6{,}678{,}000$ for $r\in[5,10]$ and less than $6{,}685{,}000$ for $r\in[10,11]$. For comparison $B(5000)>6{,}678{,}000$ and $B(10000)>6{,}685{,}000$ in the notation of (4). At these two test prices the sole-$b$ positive quadratic root $X$ is bounded below respectively by $805033/10^{10}$ and $1470942/10^{10}$; substitution already gives a strictly positive sure margin at each lower bound. Monotonicity of $B$ now covers the lower endpoint for the whole strip.

Here are the finite checks giving the continuous function. Let $F$ be the four fields above and $p=(r,\theta)$. On each of the $60\times80$ base rectangles of widths $1/10,1/250$, select a bilinear guide $c(p)$ from rational nodal approximations; neighboring rectangles use the very same node values. The tube has fixed radii $d=(.002,.02,.001,.002)$. Verification recursively halves parameter intervals, retaining the restriction of the original guide to all children. Denote the center of a child by $p_0$. With some rounded rational matrix $M$ for that child, the checker encloses
\[
 M F(c(p_0),p_0)
 + \sum_{j=1}^2 (p_j-p_{0,j})M\,\partial_{p_j}[F(c(p),p)].
\]
The center term and the two derivatives evaluate on their respective center and full boxes. The enclosure bounds $MF(c(p),p)$ by the mean value theorem along the parameter segment. The derivatives of each guide coordinate use the convex hull of the two parallel-edge slopes. A separate interval differentiation over the full tube bounds the weighted absolute row sums $l_i=\sum_j\sup|(I-MD_zF)_{ij}|d_j$. Every accepted child verifies $l_i\le .8d_i$ and $|[MF(c(p),p)]_i|+l_i<d_i$ for every $i$, along with all required signs and positive denominators. Thus $z\mapsto z-MF(z,p)$ contracts each tube into itself. The derivative estimate implies $M$ is nonsingular, and the unique zero there is continuous in $p$. Neighboring children agree by uniqueness in their identical tube at the boundary, even when their local preconditioners differ. On the upper $\theta$ edge the same proof runs on the smaller tube of radii $(.0001,.0008,.0002,.0002)$ about the same guide. Its unique root therefore coincides with the previous one. The checker bounds $v$ there using both parameter derivatives along the guide and control derivatives on the smaller tube. All rounding in these certificates is outward on denominator $10^{10}$. Floating-point calculations select rational guide nodes and candidate preconditioners. [Continuation checker](../experiments/CODEX_PRICE_SIMPLEX__W21_MIDDLE_GRAND_CONTINUATION.cpp) · [Integer interval operations](../experiments/CODEX_PRICE_SIMPLEX__W21_FIXED_INTERVAL.hpp)

```sh
g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined math/experiments/CODEX_PRICE_SIMPLEX__W21_MIDDLE_GRAND_CONTINUATION.cpp -o /tmp/w21_middle_grand
/tmp/w21_middle_grand
```

The run verifies 82,801 main cells and 423 lower-price endpoint cells. At $\theta=0$ the main date is a sole-sure-$v$ opening whose refusal uses the next pair's native $v$ value zero. The diffuse hostile rival also supplies a native punishment at most zero when the grand price is raised. Hence the high-price half-line is covered from this same opening onward. At fixed $r$, continuity of $v$ connects the high and low price endpoints. This yields every real $R_v$ with the earlier nonpositive and sure tests. Compactness and all finite strict contraction, probability, guard and overlap bounds give the asserted neighborhood within the sparse support. For the established rank conclusions one uses the strict three-identity exclusions in the positive quadrant and the two-identity exclusions on the other sign sectors. The interval calculation is for fixed four benchmark prices. The outstanding portion of (4) has $11000<R_u<r_*$.

## Independent perturbations of all original receipts on the difficult strip

The last construction covers a neighborhood in the **complete centered payoff space** over an unbounded two-price set. There is one open neighborhood of the benchmark's other 42 higher receipts and twelve foreign singletons such that every table there, with
\[
 5000\le R_u\le11000,\qquad R_v\ge6{,}600{,}000 ,
\]
has an original UE at any signed own levels. All 38 originally zero higher receipts can vary independently in either direction. In particular one may also change the raw own singleton payoffs by small independent amounts while keeping the other raw rewards fixed, provided the resulting centered data stay in this neighborhood and price set. On each compact positive $R_v$ subinterval of this set one can choose the neighborhood small enough to retain exact absorbing rank four.

Here the sparse expressions eliminate six equations from the ten **original** active comparisons. Retain the four controls $z$, and reinstate as unknowns $t,R_v,y_1,x_1,P,Q$. For prescribed $r,\theta$ these six equations form a block triangular Jacobian in the listed variables at every point of the certified graph. Indeed on the unperturbed table the forced pair offers of $u,v$ vanish identically at every $P,Q$. For the main $u,v$ equations the pivots after clearing positive factors are $33-R_us+3\theta$ and $xst$. At the other full date they are $8-33t_1+R_us_1t_1$ and $5+R_vs_1t_1$. The remaining two pair comparisons have slopes $5,8$ in $P,Q$ when taken in the order $v,u$. All are nonzero, including at $\theta=0$; the main $u,a,b$ fields there have been multiplied by $\theta$ before clearing their $1/\theta$ variable. Equivalently use the main probability $1/(1+\theta)$ throughout the original equations. All rescalings of these probability equations have strictly positive finite factors at zero. The reduced four-variable derivative is nonsingular by the contraction bound on $I-MD_zF$. Block elimination now gives a nonsingular full ten-variable derivative, with bounded inverse on the compact graph.

For general nearby centered payoffs form the ten stage comparisons directly from coalition probabilities and native rewards as in the opening section. They depend smoothly on the perturbed data, including all originally zero entries. The implicit function theorem gives a nearby continuous solution on the whole compact parameter rectangle: the local branches given by nonsingularity coincide near each base point. Equivalently one can choose a common tubular neighborhood of the graph with unique nearby roots by compactness; failure of local uniqueness on every shrinking tube would give two convergent root subsequences at one base point, contradicting the local theorem. All scheduled proper odds, strict quiet margins, and strict lower-end price overlaps persist. At $\theta=0$ the main $v$ is still sure and each of the other three players is proper there.

For the high half-line keep this perturbed sure opening fixed as $R_v$ increases. Its three opponents face zero rival-blank probability. Only $v$'s own immediate joining advantage changes, and it increases. A sole-sure refusal after everybody waits can be punished at most at the current pair-phase native $v$ value $q_u^{\rm pair}J_{vu}$, where $J_{vu}=Z_v(uv)$. If $J_{vu}\ge0$, the lone diffuse hostile $u$ holds $v$ to at most zero in the limit. If $J_{vu}<0$, let $u$ quit surely at the first punishment date. Since $G_{vu}<J_{vu}$ throughout the small neighborhood, $v$'s best payoff then equals $J_{vu}\le q_u^{\rm pair}J_{vu}$. Neither punishment involves the grand coalition. These actual comparisons extend the high sure opening with a fixed assigned payoff target at each raised price.

At the low end, the baseline sole-$b$ rivals satisfy $Lxy=1$, $R_vxs=4$, and $R_uys=3+33y$. Eliminating $y=C/x$ and $s=E/x$ gives the simple positive root of $3x^2+33Cx-R_uCE=0$. The three opponent equations thus have a nonsingular derivative in their proper odds. The actual sure-$b$ owner's guard is strict throughout the compact set between $6{,}600{,}000$ and the continuous lower endpoint of the certified branch, with a uniform surrounding price margin by the strict bounds on $B$. These three equations and the guard persist after arbitrary small changes of the complete payoff table; diffuse hostile $u$ continues to supply native punishment at most zero for $b$. If the branch endpoint were below $6{,}600{,}000$, its own coverage would suffice there. Together with the continuous three-date price path this proves the asserted neighborhood. On a compact $R_v$ subinterval the unperturbed tables are disjoint from the closed set of games admitting nearly absorbing vanishing-regret calendars on at most three named owners, by the preceding strict rank exclusion. Compactness preserves that exclusion under sufficiently small perturbations. [Closedness of named absorbing supports](CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED.md)
