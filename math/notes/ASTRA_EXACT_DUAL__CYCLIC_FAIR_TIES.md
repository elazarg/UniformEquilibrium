# Three dates on an unbounded family with no stationary approximation

For the strict class with canonical masks $(2,4,3,1)$, consider the native singleton matrix

$$G=\begin{pmatrix}0&D&-1&-1\\-1&0&D&-1\\1&1&0&-D\\D&-1&-1&0\end{pmatrix}.$$

At each nonempty first coalition $S$, pay the average of the singleton columns in $S$. This specifies deterministic rewards. No public lottery is used during play. Four independent clocks choose natural dates or Never, and any player may replace its entire private clock.

For every $D\ge3$ and every choice of signed own singleton levels, repeating the three supports $\{0\},\{2,3\},\{1\}$ with suitable proper hazards gives an exact terminal Nash equilibrium and its fixed uniform-equilibrium payoff. At own levels one, the stationary regret infimum is strictly positive at each table. No stage Nash opening with a sure quitter exists at any continuation. The [exact interval checker](../experiments/ASTRA_EXACT_DUAL__CYCLIC_FAIR_TIES.py) uses only the Python standard library. This is an internal ordinary-mathematics result, awaiting independent review. Arbitrary higher rewards on this strict singleton class remain open.

## Exact private strategy

Use the three dates $A,B,C$ in this order. Player 0 uses hazard $x$ at $A$, players 2 and 3 use hazards $y,z$ at $B$, and player 1 uses hazard $w$ at $C$. Write $A_i,B_i,C_i$ for the three conditional native payoffs, and $c=(1-y)(1-z)$. In the full recurrence, $A_i=xG_{i0}+(1-x)B_i$ and $C_i=wG_{i1}+(1-w)A_i$. At $B$ the probabilities of crediting singleton 2 or 3 are $y(1-z/2)$ and $z(1-y/2)$. The remaining probability is $c$.

The two solo movers are indifferent exactly when $A_0=B_0=0$ and $C_1=A_1=0$. Their $B$ recurrences reduce to

$$c(1+Dw)=1,\qquad t:=\frac{x}{1-x}=Dy-z-(D-1)yz/2.$$

The two movers at $B$ have Quit offers $B_2=-Dz/2$ and $B_3=-y/2$. Their Wait offers agree precisely when

$$C_2=\frac{Dz}{2(1-z)},\qquad C_3=\frac{y}{2(1-y)}.$$

These equations give all the active comparisons. They also give the complete payoff recursion in the four coordinates. For clarity the quiet comparisons are as follows, with the left side always the prescribed payoff.

| Date | Quiet owner | Required comparison |
| --- | --- | --- |
| $A$ | 1 | $0\ge-x/2$ |
| $A$ | 2 | $A_2\ge x/2$ |
| $A$ | 3 | $A_3\ge Dx/2$ |
| $B$ | 0 | $0\ge-(y+z)/2+yz/3$ |
| $B$ | 1 | $t\ge(Dy-z)/2-(D-1)yz/6$ |
| $C$ | 0 | $Dw\ge Dw/2$ |
| $C$ | 2 | $C_2\ge w/2$ |
| $C$ | 3 | $C_3\ge-w/2$ |

Every owner faces positive rival absorption each period. Iterating the verified one-stage bounds through $n$ periods leaves a bounded payoff difference times a geometrically vanishing rival-survival probability. This verifies every private unilateral stopping law, including Never. A signed row shift adds the same constant to every prescribed and deviating terminal payoff because these plays all absorb almost surely. At any accuracy the probability of absorption after a sufficiently late fixed cutoff is uniformly small even after deleting one clock. The finite-horizon expected averages therefore converge uniformly over deviations to the terminal comparisons, and the one fixed target is the payoff of this calendar. For example, at $D=3$ the hazards are approximately $(.443612,.388167,.264517,.407420)$ in the order $x,y,z,w$.

At the same singletons, 28 of the 44 higher entries can change arbitrarily and 12 more can be decreased independently from their fair-tie values. Only the four entries of the prescribed pair $23$ are fixed. The twelve upper bounds apply to the quiet owners' joining rewards. For these comparisons, row 0 uses $01,02,03,023$; row 1 uses $01,12,13,123$; row 2 uses $02,12$; and row 3 uses $03,13$. Decreases affect only quiet Quit offers. The remaining ten pair entries, fourteen triple entries and all four grand entries occur in neither prescriptions nor unilateral gains. The full fair-tie hypothesis below applies to the stationary exclusions.

## Verification on the whole unbounded parameter interval

Let $s=1/D$, $Y=(1-y)/s$, $Z=z/s$ and $T=st$. Then $y=1-sY$, $z=sZ$ and

$$T=y-sz-(1-s)yz/2,\quad x=T/(T+s),\quad w=1/[Y(1-z)]-s.$$

The scaled payoffs are regular at $s=0$. Compute

$$A_2=x-(1-x)Z/2,\quad sA_3=x-s(1-x)y/2,\quad C_2=w+(1-w)A_2,\quad sC_3=-sw+(1-w)sA_3.$$

The two residuals are $C_2-Z/[2(1-z)]$ and $sC_3-y/(2Y)$. At $s=0$ they have the root $(Y,Z)=(3/2,2)$. The checker covers $[0,1/3]$ by 323 rational slabs. Each slab has a rational center for $(Y,Z)$, a radius and an invertible rational matrix $L$. For each fixed $s$ in that slab and residual vector $f$, interval differentiation verifies that $v\mapsto v-Lf(s,v)$ sends the closed two-coordinate box around the center strictly inside itself. This uses the residual at the center and the derivative enclosure on the entire box by the mean value theorem. Brouwer gives a zero there. Separate strict interval inequalities verify proper hazards at $s>0$ and every nonsyntactic quiet guard in the table. In particular $A_2-x/2=(T-sZ)/(2(T+s))$ stays positive up to $s=1/3$. No continuity of the selected zero between slabs is needed.

Run `python3 math/experiments/ASTRA_EXACT_DUAL__CYCLIC_FAIR_TIES.py`. Newton iterates only suggest dyadic centers and inverse matrices. The actual acceptance tests use integer interval endpoints with denominator $2^{50}$, including a determinant test on each proposed matrix. All subintervals are closed and subdivision replaces a slab by both halves.

## Why this table looked adverse

Let $p(i)=i+1$ modulo four. Except for row 2, $i$ strongly favors $p(i)$ and dislikes both other rivals. Row 2 reverses these signs. When a nonempty rival set $B$ is present, joining changes the cell payoff by $-G_i(B)/(|B|+1)$, where $G_i(B)$ is the average of the singleton rewards in $B$. Since $D>2$, the sign of this gain is determined by whether $p(i)$ is present. Row 2 wants to copy its donor's presence and the other three want to do the opposite. At a sure opening, propagate these forced pure responses backwards around the cycle from the sure donor. In the first three new owners at least one is forced to quit, since at most one of the four rules copies. Thus when testing the starting owner there is still a sure rival. The three negations make the return inconsistent. This excludes every sure opening independently of the continuation.

For a stationary row $q$ with at least two active hazards, let $H_i=\prod_{j\ne i}(1-q_j)$. The stationary Never offer is $P_i/(1-H_i)$, with $P_i$ the one-stage passive exit value, and the immediate offer is $Q_i$. Their difference multiplied by $1-H_i$ is

$$F_i=\sum_{j\ne i}G_{ij}q_j\,\mathbb E\left[\frac{1}{1+K_{ij}}-\frac{1-H_i}{2+K_{ij}}\right],$$

where $K_{ij}$ counts current quitters among the two owners other than $i,j$. All the coefficients in brackets are positive and decrease with $K_{ij}$. If $q_j$ is largest among the three rivals its coefficient is also largest, by coupling the respective sums of the other two Bernoulli variables. With all four hazards proper, take a maximal coordinate $q_j$ and $i=p^{-1}(j)$. The exceptional contribution strictly dominates the other two, contradicting the required $F_i=0$. If a coordinate is zero instead, its predecessor sees only common-sign active rivals. Assuming at least two active owners ensures it sees some positive rival probability. If the exceptional sign is positive the predecessor must surely quit, and if negative the predecessor must wait. A sure owner follows within two steps because just one exceptional sign is negative. The sure-opening contradiction applies.

At a nonblank solo stationary profile, a negative recipient of the sole donor $j$ obtains $G_{ij}$ when waiting and $q_jG_{ij}/2>G_{ij}$ by immediate quitting. All four columns have a negative recipient. At blank the unit own levels allow an immediate gain of one. For a sequence of stationary profiles with vanishing regret, pass to a limiting row. With at least two positive limiting hazards, the prescribed values and the relevant immediate and Never comparisons converge, giving the excluded stationary equilibrium. With a sole positive limiting hazard the same negative-recipient inequality persists. If all nonblank hazards tend to zero, normalize them by their sum and take a limiting distribution $v$. Native prescriptions tend to $Gv$ and immediate native offers tend to zero. With unit own levels this forces $Gv\ge0$. The case $v_i=1$ contradicts the negative recipient of column $i$. Otherwise each positive $v_i$ has a positive rival hazard and its native Never offer tends to $(Gv)_i/(1-v_i)$, forcing $(Gv)_i=0$. Every principal determinant of size at least two is nonzero: pair determinants are nonzero, triple determinants have absolute value $D^2+1$, and $\det G=D(D-2)[1+(D+1)^2]$. No positive support of size at least two can therefore have zero active rows. This proves the stationary gap at the fixed table. The same homogeneous exclusion and the acyclic graph of opposite-sign singleton pairs also exclude the continuous singleton paths in the [four-player path classification](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md).

There is a further restriction on arbitrary exact absorbing calendars at every positively reached date. Flip native row 2, so all four singleton preferences now have the positive exceptional sign. Every exit vector sums to $D-2$. The sum of the four flipped forced-Quit offers is multiaffine in the hazards. At a nonempty pure set $S$ of size $k$ it equals $D-2$ minus

$$\frac{(D+1)\,|\{i\notin S:p(i)\in S\}|/k-(4-k)}{k+1}.$$

This correction is nonnegative for $D\ge3$: for a singleton or triple there is one entering edge, and for a pair there are one or two. At blank the sum is zero. Hence on any proper row the sum of the four flipped offers is strictly less than $D-2$. The four flipped prescribed payoffs sum to $D-2$, and flipped row 2's payoff is at most its flipped immediate offer. At least one of owners 0, 1 and 3 strictly prefers to wait there. This statement concerns every positively reached conditional equilibrium date, with no time-homogeneity assumption. The three-date construction rotates the waiting players.

## Deterministic and random selectors in another strict class

In canonical class $(2,5,8,5)$, suppose every tie selects some participant's singleton payoff vector deterministically. Only player 2 dislikes singleton 0, and only player 0 dislikes singleton 2. Whichever of those players wins their pair tie quits on date one. Its rival quits on the next date if reached. The second core player cannot steal the date-one tie. Every other entrant would get either the prescribed donor or its less desirable own singleton. If the donor withdraws, it gets either its hostile rival's singleton or its own by joining. This is an exact pure equilibrium for every selector and all own singleton levels.

Alternatively let ties choose winners by any lottery supported on their members. If admitting either outsider to $02$ does not increase either core player's winning probability, both core players can quit on date one. Each prefers its pair lottery to the other core's singleton, and each outsider weakly loses by shifting either favorable core outcome to its own. This includes regular random choice rules. No coherent priority implementation is needed in either argument.

Even a single nonregular mixture defeats pure-coalition coverage on a hard member of this class. Use the census singleton matrix in canonical labels

$$\begin{pmatrix}0&3&-1&-2\\2&0&1&-3\\-1&-2&0&3\\1&-3&3&0\end{pmatrix}.$$

In increasing nonempty binary mask order take the winning labels $0,1,0,2,*,1,0,3,0,3,1,2,2,1,0$, where $*$ is the fair mixture of labels 0 and 2. At each of the fifteen pure first coalitions in this same order, a player who strictly gains by toggling membership is respectively $2,3,0,0,1,1,0,0,2,0,1,2,1,1,0$. Every toggle leaves a nonempty set. With unit own levels blank forever also fails. The table nevertheless has an exact one-date mixed opening. Owner 1 quits for sure, owner 2 waits, and owners 0 and 3 quit independently with probabilities $3/7$ and $3/8$. On survival have owner 3 quit for sure next. Owners 0 and 3 are indifferent, since their gains from joining reduce to $-3+8(3/8)=0$ and $3-7(3/7)=0$. The gain for 2 is $(3/8)(-5+6(3/7))<0$. The native prescription of 1 is $-6/56$. If it waits, its first-date passive contribution is $12/56$ and its rival survival probability is $20/56$. On survival both its later Quit and its Never return $-3$ since the pair $13$ selects 3. The bound $12/56-60/56<-6/56$ verifies its entire replacement menu. This same profile works if the single mixed tie is assigned any probability of selecting 0.

The semantic declarations inspected were `sSup_range_quittingTerminalPayoff_update_eq_pureTime` ([BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)) and `finFourCounterexampleStep_no_uniformEquilibriumPayoff` ([FinFourCounterexampleSemidecision.lean](../../Research/Quitting/FinFourCounterexampleSemidecision.lean)). No Lean check is claimed. The [strict census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) gives the two sign classes. Independent review should check especially the signed rescaling of the quiet inequalities and the exact interval representation. The class question still requires arbitrary recipient rewards at every nonempty coalition.
