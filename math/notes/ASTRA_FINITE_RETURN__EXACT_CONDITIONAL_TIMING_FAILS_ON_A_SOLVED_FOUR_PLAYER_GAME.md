# Exact conditional timing fails on a solved four-player game

**Ordinary proof awaiting independent review.** For every fixed $0<\beta<1$ the infimum of one-period regret W over finite calendars with absorption $b\ge\beta$ and exact best dates conditional on quitting is **strictly positive** on the table below. The unrestricted infimum is zero. This tests the [proposed restriction](ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md#research-decision-and-further-test). It does not give an obstruction to uniform equilibrium.

## Game and scope

Own singleton levels are all one. At a nonempty quitting set S, row i receives one plus the sum of $G_{ij}$ over S if outside S, one **minus** that sum if inside. Use
$$
 G=\begin{pmatrix}
 0&-2&-5&4\\
 -6&0&-4&6\\
 1&3&0&-5\\
 1&-6/5&4&0
 \end{pmatrix}.
$$
The [nonmatching pair export](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#a-separating-nonmatching-proportional-family) applies with $g=6/5$ in $(1,89/68)$ and all factors one. It proves UE with independent behavioral deviations, no exact terminal Nash, no sure opening and positive regret gap at each bounded period. Every row has a negative donor, whose arbitrarily small constant hazard caps that owner's centered payoff arbitrarily close to zero from above. Conversely personal hazard one half guarantees zero centered by cancellation. Thus normality holds. $G(84,142,23,100)^T=(1,4,10,28/5)^T>0$. R0 follows from the box test below. The [one-period equivalence](ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md#one-calendar-with-a-renewal-value) therefore gives unrestricted infimum zero.

Use centered units throughout a calendar, paying the centered conditional mean v of the first nonempty exit on all-Wait. Each player independently draws a date or Wait. Exact conditional timing means every positively weighted date maximizes that player's unconditional test payoff among pure dates against those same opponents. Wait is excluded from this maximization. W is the largest excess over v across all players and pure dates **including** Wait. Suppose along some sequence of arbitrary lengths $b\ge\beta$ and $W\to0$ with exact timing.

## Suffix equations and the sign restriction

Write $q_i$ for the date hazard conditional on own survival, $H_i=\prod_{j\ne i}(1-q_j)$, $B=Gq$, $m=\sum q_i$ and $r$ for joint survival up to but excluding this date. After certain own quitting set later own hazards zero. For each player let w be the assigned conditional value, with tail v and initial v. Let D be the best pure dated test starting at this date, without Wait. Primes denote the following date. Componentwise
$$
 C_i=B_i+H_iw'_i,\quad Q_i=-B_i,\quad
 w_i=q_i Q_i+(1-q_i)C_i,\quad
 D_i=\max(-B_i,B_i+H_iD'_i).
$$
At the last date $D_i=-B_i$. The passive numerator and Quit offer follow by additivity. At every reached date $q_i>0$ implies $D_i=-B_i$ by exact timing, since all later dated alternatives share the earlier passive payoff and the same strictly positive rival reach. Thus
$$
 D_i\le0\ \Longrightarrow\ B_i\ge0,
 \qquad H_iD'_i\le D_i-B_i\le2D_i
$$
at nonfinal dates for the second inequality. In particular a nonpositive D stays nonpositive while rival survival is positive. A strictly negative D grows in absolute value by a factor at least two at each such step.

Fix $c>0$ and work on the initial prefix $r\ge c$. All little-oh statements for now are for fixed c. Conditional regret at any such date is at most $W/c$ by changing play only on reaching it. The half-hazard test at the start gives $v_i+W\ge\lambda_i v_i$ with $0\le\lambda_i\le1/2$, since every current expected exit contribution cancels and only all-Wait contributes. Thus $v_i\ge-2W$. The same test gives $w_i\ge-2W-W/c$ on the prefix. At **any** suffix its best response including Wait is at least $-2W$ by that test.

Uniformly on the prefix all $q_i\le1-\delta$ for a game-dependent $\delta>0$ independent of c, eventually for each fixed c. Otherwise take limiting nearly optimal conditional rows with maximum hazard tending to one. Each player facing a sure rival compares $-B_i$ with $B_i$, since rival survival tends to zero. A sole sure player can continue and secure at least $B_i-o(1)$ by the half-hazard test. Hence the limiting row satisfies the box test $B_i\le0$ on active coordinates and $B_i\ge0$ on nonsure ones, impossible below. Compactness gives the same separation for all rows with sufficiently small conditional regret and sufficiently small W.

Consequently $(Q_i-C_i)^+=o(1)$ uniformly on the prefix by comparison with immediate Quit, since $1-q_i\ge\delta$. Hence $w_i\le C_i+o(1)q_i$. In summing over any subinterval I of the prefix we obtain
$$
 \sum_I B_i\ge w_i(\mathrm{start})-w_i(\mathrm{after})-o(1)\sum_I m.
 \tag{1}
$$
Indeed $B_i=C_i-w_i'+(1-H_i)w_i'$ and $1-H_i\le m$. The successor after the prefix still has reach at least $c\delta^4$ or is the default, so its value has the same asymptotic lower bound.

Let $E=\sum_{i:q_i>0} B_i^+$. By exact timing each summand equals $(-D_i)^+$ on active dates. Since negative D doubles in magnitude up to the end of the prefix, $\sum E\le8M$ there, for M a uniform absolute bound on centered receipts. **No pointwise bound tending to zero on all active comparisons is used here.**

## Row algebra and bounded exposure

Here are the needed row tests from the export. When $B_i\le0$ on the support of a nonnegative q, only singletons, $01,013$ and the empty support are possible. Indeed strictly positive left multipliers $(190,34g+58,68g+186,340)$ and $(37,34,50)$ on the full and 123 principal matrices respectively give strictly positive products in every column. On each other excluded support a row is positive on every other active column. For the box test, singletons have negative outsiders. On 01 both owners must be sure, violating row 3. On 013, $q_1\ge2q_3$, so 3 is proper and $q_0=gq_1$ by indifference. Then 1 is proper so $q_0=q_3$, impossible. This excludes every nonzero box solution and by rescaling proves R0.

Put $V=(1,1,0,1)$ and $U=(1,10,14,0)$. There are constants $a>0,K<\infty$ such that on the prefix
$$
 VB\le-am+KE\quad(D_3>0),\qquad
 UB\le-am+KE\quad(D_3\le0).
 \tag{2}
$$
To check these bounds normalize $m=1$ and pass to limits along a fixed exact support with $E\to0$. Every row active before taking limits has nonpositive limiting B. In the first case a limiting solo 3 is impossible. Positive $q_3$ implies $B_3<0$ and hence positive $q_1$, contradicting limiting $B_1=6$. On the remaining singletons $VG$ has entries $-5,-2-g,-5$. On 01 and 013 the row $(V-\tfrac{11}8 e_0-\tfrac{19}{24}e_1)G$ has entries $-1/4,3/4-g,-1/4$ on columns 0,1,3, so $VB\le-1/4$. In the second case $B_3\ge0$. On supports in 013, $(U+43e_3)G$ has entries $-3,40-43g,-6$ on these columns, and on solo 2 one has $UB=-45$. This proves strict margins for all limits. Boundedness on the simplex supplies K away from small E, for instance choosing $a=1/8$.

The two cases of (2) occur in this order with at most one switch. On each portion sum (1) with the corresponding nonnegative weights and compare with (2). Endpoint values are bounded by M, total E by $8M$, and the $o(1)$ terms can be absorbed into $a/2$. This yields $\sum m\le C_*$ throughout the prefix, with a constant **independent of c** for all sufficiently late calendars depending on c. Since $-\log(1-q_i)\le q_i/\delta$, survival even just after the prefix is at least $\exp(-C_*/\delta)$. Fix c smaller than this number. The prefix must then comprise the whole calendar.

## Closing the contradiction

By (1) with identical start and end v, $G\sum q\ge-o(1)$ coordinatewise. Along a subsequence $z=\lim\sum q$ exists, with $\sum z_i\ge\beta$. Every coordinate is positive. Indeed $z_3=0$ forces all zero by rows 0 and 1. If $z_1=0$, rows 1 and 2 give $z_0\le z_3$ and $z_0\ge5z_3$. If $z_0=0$, rows 3,0,2 give $z_2\ge0.3z_1$, $z_3\ge0.5z_1+1.25z_2$, $z_3\le0.6z_1$, impossible. Finally $(U+43e_3)G$ excludes $z_2=0$.

Thus every total personal dated mass $x_i\ge1-\exp(-\sum q_i)$ stays positive uniformly. All supported dates give the same unconditional payoff by exact timing. This payoff is at least $v_i-W/x_i$ by averaging with Wait. At a supported date any better suffix plan improves the corresponding pure deadline by its conditional gain times rival reach, which is uniformly bounded below. The resulting plan still gives at most $v_i+W$. Thus at **every** active date $Q_i\ge w_i-o(1)$ and $Q_i\ge-o(1)$ uniformly. Now $\sum E=o(1)$: for each owner stop the doubling estimate at its last active date, where $(-D_i)^+=o(1)$.

There must be a date with $q_3>0$ and $D_3\le0$. Otherwise the first bound of (2) works everywhere, since the same proof only requires $q_3>0\Rightarrow B_3<0$. This contradicts (1) over the full calendar. At the first such date t one has $w_3(t)\le Q_3(t)+o(1)\le o(1)$ and $B_3\ge0$ from t onward. The identity $w_3=C_3+q_3(Q_3-C_3)$ with $Q_3\ge w_3-o(1)$ and $1-q_3\ge\delta$ gives $w_3\ge C_3-o(1)q_3$ there, also when inactive. Iterating to the end and using uniform rival reach and $v_3\ge-o(1)$ shows
$$
 \sum_{s\ge t} B_3(s)=o(1).
$$

To force the needed ordering, use the first date u with $q_3>0,D_3\le0$ **and** $B_2<0$. Such a date exists by the same first bound of (2) if absent: along a limiting solo 3, $B_2/m\to-5$ so the extra condition is automatic. From u onward the preceding sum bound holds. Up through u we have $D_2>0$ since $D_2(u)\ge-B_2(u)>0$ and nonpositive values cannot recover. Thus every active 2 up through u has $B_2<0$, forcing $q_3>0$.

It follows that $\sum q_2=o(1)$, a contradiction. In detail, normalize each nonzero row by m. For dates through u, whenever normalized E tends to zero, normalized $q_2$ tends to zero: otherwise a limiting support containing 2 can only be solo 2. But actual 3 is then active, with normalized $B_3\to4$, impossible. For later dates use normalized $E+B_3$ instead, again excluding solo 2. For any $\epsilon>0$, rows with $q_2\ge\epsilon m$ therefore cost at least a fixed positive multiple of m in the indicated errors by compactness. These errors sum to $o(1)$, and all other rows contribute at most $\epsilon C_*$. This proves the contradiction.

The remaining question is whether an approximation requirement on supported dates strictly weaker than exact timing still permits a useful finite optimization. No Lean checks ran.
