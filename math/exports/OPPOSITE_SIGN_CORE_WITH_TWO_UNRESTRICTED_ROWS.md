# Opposite singleton comparisons with two unrestricted payoff rows

For four-player quitting games, two interior face tests on the given rewards of two players produce a stationary exact terminal Nash equilibrium with those two players properly mixing. Its payoff is a uniform-equilibrium payoff for every completion of the other thirty finite reward entries. At every strict W1 magnitude the tests admit open families of controlled rows, with an open subfamily of full games excluding every sure opening. Unrestricted W1 is open. The conclusion here is ordinary mathematics.

## Raw test and stationary construction

Let the game have four players, finite signed payoffs on each nonempty first-exit coalition, independent behavioral strategies and zero payoff on perpetual play. Write the native payoff on finite exits as $Z_i(S)=r_i(S)-r_i(\{i\})$ and $G_{ij}=Z_i(\{j\})$. At stationary hazards write $H_i$ for the probability all rivals continue, $P_i$ for the unconditioned native payoff from a nonempty rival set when waiting, and $Q_i$ for the forced-Quit payoff. Put $F_i=P_i-(1-H_i)Q_i$. When at least one rival has positive hazard the best responses compare $Q_i$ and $P_i/(1-H_i)$, since a pure deadline yields a convex combination of them and independent private deadlines exhaust unilateral behavioral deviations. The stationary requirements are $F_i=0$ at proper mixing, $F_i\ge0$ at zero and $F_i\le0$ at one.

Choose two players $A,B$, with $g_i=G_{im}\ne0$ for each $i$ and its mate $m$. Write $F_i(s,z)$ at mate hazard $s$ and outsider vector $z\in[0,1]^2$. Suppose there are $0<a<b<1$ and signs $e_i\in\{-1,1\}$ such that throughout the square
$$
 e_i F_i(a,z)>0,\qquad e_i F_i(b,z)<0\quad(i=A,B).
$$
Then **every completion of the other two rows** has an original uniform equilibrium with both core hazards strictly between $a$ and $b$. On $[a,b]^2\times[0,1]^2$ add $e_B F_B$ to coordinate $A$ and $e_A F_A$ to coordinate $B$, subtract each outsider's own $F_i$ from its coordinate, and project back to the box. At a Brouwer fixed point the first two coordinates are interior by the inward inequalities, giving both contacts. Projection gives both outsiders' actual stationary comparisons. Every deletion leaves at least one hazard above $a$, so survival past date $k$ under any replacement is at most $(1-a)^k$. In particular restoring the signed own levels is legitimate, and the finite-horizon average payoff converges to the terminal payoff uniformly over all unilateral replacements. The stationary payoff is one fixed target.

For any fixed singleton data with these two nonzero comparisons the inequalities hold on a nonempty open set. Whenever the mate quits let the passive receipt be $g_i$ and the participating receipt be $2g_i$, for every subset of the two outsiders. With the mate absent give every nonempty outsider exit the participating receipt $L_i=-\operatorname{sgn}(g_i)N$. The passive receipts without the mate are the two fixed singleton values and one arbitrary fixed pair value. Let $v$ be the probability of a nonempty outsider set and $P_0$ its unconditional passive contribution, so $|P_0|\le Mv$ for some fixed $M$. Then
$$
 P_i=sg_i+(1-s)P_0,\quad Q_i=2g_i s+(1-s)L_i v,
 \quad 1-H_i=s+(1-s)v .
$$
At $s=1/4$, the constant part of $F_i$ is $s(1-2s)g_i$. The remainder equals
$$
 (1-s)\{P_0+v[-2g_i s-L_i(s+(1-s)v)]\}.
$$
For sufficiently large $N$ this remainder has the weak sign of $g_i$, uniformly in $z$. At $s=1$ one gets $F_i=-g_i$. Compactness gives a common $b<1$ sufficiently close to one. All four face inequalities have strict margins, persisting under arbitrary small changes in the two core rows. This proof also works for any fixed number of outsiders with $P_0$ defined on their full product.

### A completion excluding every sure opening

Take opposite signs $g_A>0>g_B$. W1 permits $A=0,B=3$ at every magnitude. Let the outsiders be $X,Y$. Whenever any core quits, prescribe the one-step gain for $X$ from joining as $+1$ when $Y$ waits and $-1$ when $Y$ quits. Prescribe the gain for $Y$ as $-1$ when $X$ waits and $+1$ when $X$ quits. Impose $X$'s negative and $Y$'s positive comparison at a sure opposing outsider also when both cores wait. In each row the toggling pairs are disjoint and each of these pairs contains a free participating receipt, so these assignments preserve all singleton data. Hold both outsider rows fixed as $N$ grows.

If either core is sure the outsiders face matching pennies and both have hazard $1/2$. A sure $B$ would force $A$ also to be sure since $F_A(1,z)=-g_A<0$ with a sure mate; $B$ would then strictly prefer waiting. A sure $A$ forces $B$ to wait since $F_B(1,z)>0$. At this forced opening $A$'s Quit payoff is $3L_A/4$. Its refusal gets $P_0(1/2,1/2)$ plus at least $L_A/4$, since after a blank it can quit at the very next date and every participating receipt is at least $L_A$. For sufficiently large $N$ refusal is strictly better.

If $X$ is sure then $Y$ strictly joins, after which $X$ strictly prefers waiting. If $Y$ is sure, $X$ must wait. Since a rival is sure the two core tests are the affine expressions
$$
 F_i(s)=(1-s)(G_{iY}-L_i)-s g_i.
$$
At the endpoints they have opposite signs, with opposite orientations between the two rows. Consequently the two-player game has no pure or one-mixer equilibrium, and its sole Nash profile has both mate hazards $s=(G_{iY}-L_i)/(G_{iY}-L_i+g_i)$. Both approach one as $N$ increases. Write $H$ for the probability both cores wait. On any nonempty core exit refusal gains $Y$ exactly one. After a blank $Y$ can quit on the next date for at least $m_Y=\min_{T\ni Y}Z_Y(T)$ in place of its prescribed native solo payoff zero. Its refusal gain is at least $1-H+H m_Y>0$ for all sufficiently large $N$. This rules out every sure opening for every refusal continuation. At each fixed sufficiently large $N$ the exclusion survives small perturbations: the next-date lower bounds are continuous minima of finitely many receipts, and a limiting sequence of candidate sure openings has a subsequence with the same sure owner and convergent hazards. At the limit all rivals obey their exact opening tests, and the sure owner's refusal comparison with the stated next-date guarantee must hold, contrary to the strict exclusions just proved.


## Exact test on the printed W1 table

Use the off-diagonal singleton rows in printed order
$$
(-1,-1,3),\quad(-1,-1,2),\quad(-1,2,-1),\quad(-1,-1,2).
$$
Set all own singleton levels to one. Set $(A,B,X,Y)=(0,3,2,1)$, $N=100$, using the preceding prescription for both core rows, and set their passive two-outsider receipt to zero. For each outsider set every higher passive receipt to zero, and use its prescribed matching-pennies difference for every nonempty rival set. This specifies all sixty finite payoffs.

Here $g_A=3,g_B=-1$. One may take $a=1/4$ and $b=999/1000$. At the first face $M=2$ suffices in the remainder estimate, and $N/4>2+2|g_i|/4$. At fixed $z$ one has $|\partial_s P_i|\le6$, $|\partial_s Q_i|\le106$, $|Q_i|\le100$, hence $|\partial_s F_i|\le212$. The upper face retains each sign at one. In the sure-$A$ refusal calculation $P_0(1/2,1/2)=-1/2$ and $L_A=-100$. At sure $Y$, the two mate hazards are $33/34$ and $101/102$, and $m_Y\ge-4$. Both stated refusal inequalities are strict.

This same input also fails every singleton and every proper stationary two-player prescription. For the singleton prescriptions with movers $0,1,2,3$ use respectively observers $2,3,1,2$. Each has a negative passive singleton and nonnegative participating pair receipt. For a proper pair $i,j$ stationary indifference requires $q_j Z_i(ij)=G_{ij}$ in both rows. For pairs 02 and 23 row 2 has zero participating reward. For 13 row 3 has positive joining reward and negative singleton. For 12 row 2 would require $q_1=2$. On pair 03 the two hazards are one half. Waiting row 2 has $P_2=-1/2$, $1-H_2=3/4$, $Q_2=P_2+3/4$, giving $F_2<0$. On pair 01 the hazards must be $q_0=1/2,q_1=1/100$. Waiting row 3 has $F_3=(1/2)(1/100)[-100(1/2+1/200)]<0$ by the displayed core formulas with mate hazard $1/2$. The sure-opening argument includes every mixed response at every sure face, not only its vertices.

The reciprocal endpoint theorem requires a volunteer with $F_i(0,z)\le0$ and its mate with $F_m(1,z)\ge0$ for all outsider rows. For volunteer $A$ the first inequality fails with one sure outsider because $G_{Aj}-L_A>0$; for volunteer $B$ the second fails because $F_A(1,z)=-3$. No other role assignment can pass on this table: the earlier construction would give a sure opening or stationary approximations having a fixed sure player, whereas any limit of those approximations must satisfy the same necessary first-date tests above, including the next-date Quit guarantee after refusal. The attached negative-pair criterion needs both owners of its mutually negative pair to receive nonnegative joining payoffs. Both candidate pairs 01 and 02 give player 0 a negative joining payoff. The dominated-row stationary criterion fixes singleton rows with positive reciprocal mates; printed W1 has no mutually positive pair. These comparisons concern named existence criteria. No claim is made to decide the union of all UE producers.

## Lean handoff

The new input is a positive lower floor on both core hazards and separately chosen orientations for the swapped residuals, with four raw polynomial inequalities on the outsider square and the explicit W1 family above. Prove the constrained cube fixed point first, obtaining the original **unswapped** clipped fixed point with the two strict interior hazard bounds. For Lean's Quit-minus-Wait displacement the paper's $F_i$ has the opposite sign. There is no auxiliary class-degree assumption or sign condition on the other rows.

Reuse `stationaryEndpointCertificate_of_nonzero_clippedMap_fixed` for the Bellman payoff and endpoint Nash conditions. Its file also shows how positive hazard for each of two distinct players implies strict absorption under all rival deletions, giving exact terminal Nash and fixed uniform payoff. The checked source-shaped producer `exists_guardedCrossed_stationaryTerminalNash_uniformPayoff_of_sourceGuards` requires two **positive** reciprocal comparisons and a crossed matrix degree different from one; the W1 pair here has opposite signs. The weak raw witness results `exists_stationary_uniformPayoff_witnesses_of_weakHalfRaw` and `exists_stationary_uniformPayoff_witnesses_of_strictRawUnit_nonnegativeInverse` require an entrywise nonnegative inverse, whereas the explicit matrix above satisfies $G(-9,-7,-8,-5)^T=7e_1$. It is invertible (its determinant is seven), so its inverse column 1 is strictly negative. The implementation overlap is the stationary endpoint decoder and its contracting consumer. [GuardedCrossedResponseStrategic.lean](../../UniformEquilibrium/Quitting/Stationary/GuardedCrossedResponseStrategic.lean) · [GuardedCrossedResponseWeakBoundaryWitnesses.lean](../../UniformEquilibrium/Quitting/Stationary/GuardedCrossedResponseWeakBoundaryWitnesses.lean) · [EndpointCompiler.lean](../../UniformEquilibrium/Quitting/Stationary/EndpointCompiler.lean)

Only independent private behavioral randomization is used. Before absorption the public history consists of the unique all-Continue word of its length. Thus a deviator has its arbitrary law on deadlines and Never, and the same deletion bound applies to every such law. The payoff and calendar are fixed before the requested accuracy. At a live date actions and observation are simultaneous; none of the sure-refusal comparisons grant advance observation of an opponent's coin. The raw box produces all strategic inputs directly from the original table.
