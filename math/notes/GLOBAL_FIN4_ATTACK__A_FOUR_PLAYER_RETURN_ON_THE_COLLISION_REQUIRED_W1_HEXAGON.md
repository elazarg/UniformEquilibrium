# A four-player return on the collision-required W1 hexagon

There is a nonempty open set at the printed hard W1 matrix, in strict word `0x49c9ae7`, where a three-date cycle gives an exact terminal equilibrium, every sufficiently accurate original profile needs a simultaneous first exit on a material date, stationary regret has a positive floor, and all sufficiently accurate first-date hazards stay bounded away from one. Every sufficiently accurate profile gives each of the four players a probability bounded away from zero of belonging to the first quitter coalition. The last three exclusions hold at unit original own levels. The cycle itself gives a uniform payoff under any signed translation.

## A center excluding stationary and sure openings

Use the child linear-passive rows and printed singleton matrix from [the W1 hexagon construction](GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY.md), giving children zero whenever participating. At all nonsingleton child exits give observer 0 centered passive reward $3$. Set its pair participating receipts $J_{01}=J_{02}=-4$, $J_{03}=18/7$, and each of its other four joining differences to $-1$. All seven observer increments are strictly negative.

For any first-date limiting sure child, the observer strictly waits. With the observer absent and one child sure, the rival who likes the sure child's singleton strictly waits, since it also likes the two-rival pair. Its silence makes the adverse recipient join surely, at which point the original sure child strictly wants to withdraw. Every comparison uses a certain rival and therefore applies to arbitrary tails in a vanishing-regret sequence. A limiting sure observer forces all three children to join by the word's strict signs and then strictly prefers withdrawing. Thus there are no limiting sure openings.

In a stationary candidate with positive observer and proper hazards all child Wait comparisons require $(Gx)_i\ge0$, where $x_0=q_0/(1-2q_0/3)$ and $x_i=q_i$ for the children. The hostile $-x_0$ term requires all favorable donors to act, so all children mix at common hazard $x_0=p$ by their three indifference equations. At these equal hazards the observer's passive contribution is strictly positive, since its singleton-row sum is one and the higher passive rewards are three. Its Quit offer is lower than this passive contribution by its strict negative increments on every nonempty child exit. It therefore strictly prefers Never, a contradiction. When the observer is quiet, two active children include a recipient who strictly likes its mate; if three are active their passive linear comparisons sum to $\sum_iq_i>0$ over the three children. Both cases violate an active comparison. The solo and blank limits of arbitrarily accurate stationary profiles are excluded as in the cited hexagon construction: a nonzero solo attracts a hostile child, and the all-vanishing case needs a nonzero homogeneous complementarity vector for the printed $G$, which is $R_0$. This proves positive stationary and opening gaps at the center.

## A proper joint phase and two solo phases

Prescribe, repeatedly, phase $A$ with hazard $y$ of player 0 and $p$ of player 3, phase $B$ with hazard $b$ of player 1, and phase $C$ with hazard $c$ of player 2. All unlisted hazards are zero. The following receipts are in centered units. For small $y>0$ set $J_{30}=y^2$, and leave the child passive entries fixed. Three indifference equations for children are
$$
\frac{c}{1-c}=-y+2p-4yp/3,\qquad
0=-y-p+(2/3)yp+2b(1-y)(1-p),
$$
$$
 \frac{(1+J_{30})y}{1-y}
 =-b+(1-b)\big[2c+(1-c)J_{30}y\big].                       \tag{1}
$$
Indeed child 1 has zero value at $B,C$, so its value at $A$ equals $c/(1-c)$, its passive contribution against 03 there. Child 2 has zero value at $C,A$, and its $B$ value is $2b$. Child 3 has value $J_{30}y$ at $A$. Its first-action Wait equality there gives its $B$ value $(1+J_{30})y/(1-y)$; the following two Wait recursions give the right side of the last equation.

At $y=0$ there is the physical solution $p=b=c=1/2$. The homogeneous derivative equations in the unknowns are $4dc=2dp$, $db=2dp$, $dc=2db$, so the implicit-function theorem gives proper hazards for all small positive $y$. Differentiating along that branch gives $4c'=2p'-5/3$, $b'-2p'=7/6$, $c'-2b'=1$, hence
$$
(p',b',c')=(-15/14,-41/42,-20/21).
$$
The observer's Never value $W$ at $A$ has one-tour recursion $W=3p+(1-p)[-b+(1-b)(-c+(1-c)W)]$. With $H=(1-p)(1-b)(1-c)$ this is $W=4p/(1-H)-1$. Set
$$
 J_{03}=W/p=4/(1-H)-1/p.
$$
This choice makes the observer indifferent at $A$. It tends to $18/7$ and has derivative $-18/49$ at zero, since $H'=3/4$. The same derivative holds with $J_{30}$ held fixed at zero since its variation $y^2$ has zero first derivative. Thus at each sufficiently small positive center the four active equations have invertible Jacobian in $(p,b,c,y)$ when all table entries are treated as inputs. This follows by solving (1) locally with $y$ and $J_{30}$ independent, then using the nonzero partial derivative in $y$ of the required $J_{03}$. Both properties persist by continuity.

Give $J_{31}=y/2$, $J_{20}=J_{23}=J_{10}=y^2$ and $Z_2(023)=-4y$; leave $J_{12}=0$ for now. Other unspecified child participations remain zero. These changes do not alter (1). The observer's values at $B,C$ tend to $-3/7,1/7$ and exceed its offers $-4b,-4c$. Child 3's $B$ value exceeds $(y/2)b$ and its $C$ value tends to one, exceeding its zero offer there. Child 1's $A$ value tends to one while its offer tends to zero. Child 2's $A$ value equals zero, while its offer is
$$
 y^2[y(1-p)+(1-y)p]-4y^2p<0
$$
for small $y>0$. Its $B$ value $2b$ exceeds its zero offer. Child 1's $C$ value and offer both vanish. This verifies every quiet comparison.

At these tables all six pair protections of the [collisionless W1 characterization](GLOBAL_FIN4_ATTACK__WHEN_EVERY_COLLISIONLESS_W1_CALENDAR_MUST_USE_THE_CHILD_CYCLE.md) hold, whereas $J_{31}>0$ violates its necessary first-phase guard. Thus $\inf(e+C)>0$, with $C$ total first-exit collision probability and $e$ original terminal regret at own levels one. For each fixed such $y$ change $J_{12}$ to a sufficiently small strictly negative number. Regret at each profile changes by at most twice the sup-norm reward change, so the positive lower bound for $e+C$ persists even when this one protection no longer holds. This last change affects only the previously indifferent quiet comparison of child 1 at $C$, making it strict. All strict word signs and both gaps inherited from the center persist by choosing $y$ sufficiently small first. The nonsingular active equations and the strict quiet comparisons now continue the cycle through a full open neighborhood of its reward table. The total-to-one-date inequality transfers the strict collision floor to a material date on every sufficiently accurate profile.

For clarity the signed target from phase $A$ is
$$
 s+\big(W,\ c/(1-c),\ 0,\ J_{30}y\big)
$$
at the constructed centers. The local neighborhoods use the actual stationary-in-phase payoff vector at their continued roots. Every phase in which an owner puts positive weight on Wait satisfies its exact Wait Bellman equation; every used Quit action has the same value, and unused Quit actions do not improve it. Each unilateral deletion leaves positive rival absorption in one period. The geometric tail both verifies every behavioral deviation by iteration and gives a uniform finite-horizon error tending to zero for this fixed profile, at any signed own levels.

The $03,1,2$ phase schedule itself is present in the [earlier finite-return construction](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#one-finite-03-return-without-a-large-passive-price). Its raw hypotheses require $J_{31}\le0$ and $J_{23}\le-HJ_{20}$ for a positive $H$, both strictly violated here. The new comparison is a physical four-player producer in a hard hexagon region where every vanishing-collision calendar is excluded and stationary or sure openings cannot supply an equilibrium. It gives no whole-word conclusion.

## All four owners are necessary on the same open set

Write $D_i$ for the unconditional probability that owner $i$ belongs to the first quitter coalition. First work at the limiting center preceding the three-date perturbation, with unit own levels. For each child $k$, choose the child $i$ whose only favorable donor is $k$. Its centered participation always pays zero. Every nonempty passive receipt without $k$ is strictly negative: the possible rival sets are the outsider, the adverse child donor, and both, with receipts $-1,-1,-4/3$. Perpetual survival pays $-1$ in centered units. Thus along a sequence with $e+D_k\to0$, immediate Quit for zero implies both that Never vanishes and that some rival quits strictly before $i$ with probability tending to zero. Indeed the sole exceptional outcomes involving $k$ have vanishing probability and all receipts are bounded.

Fix $\eta>0$. At every date with reach at least $\eta$, pasting gives conditional regret at most $e/\eta$. The uniform opening exclusion forces $q_i\le1-\gamma$ at all these dates for some fixed $\gamma>0$ eventually. By independence, the probability there that $i$ ties an exiting rival is at most $(1-\gamma)/\gamma$ times the probability that a rival exits without $i$ there. Thus total such tie probability vanishes up to reach $\eta$, and the remaining tail carries mass at most $\eta$. Sending $\eta$ to zero, the first coalition concentrates on singleton $i$. Yet a child hostile to $i$ could immediately quit for zero while earning $-1+o(1)$ under obedience. This contradiction proves $\inf(e+D_k)>0$ at the limiting center, separately for each of the three children. The three gaps persist through all sufficiently small payoff changes by the uniform Lipschitz regret bound. One can therefore fix $y>0$ small enough that all three survive the three-date construction.

For the outsider work first at that fixed $y$, still with $J_{12}=0$. In fact let $D_{0,\mathrm{joint}}$ denote the probability that 0 belongs to a nonsingleton first coalition. Suppose $e+D_{0,\mathrm{joint}}\to0$. The compulsory collision gives a sequence of dates with unconditional collision probabilities bounded away from zero. Those dates have reach bounded below, and the no-sure exclusion at conditional restarts gives a uniform positive lower bound on the reach of their next dates. At a material date the limiting product has at least two active children and the outsider hazard tends to zero, since the probability that 0 joins any active child vanishes. At its next date the probability that 0 and 3 both act tends to zero by the same bound and positive reach. Each child can quit then for centered payoff at least $-o(1)$: all its participating receipts are nonnegative except for child 2's receipt at $023$, which requires both 0 and 3 as rivals. This argument allows an appreciable solo outsider hazard on the next date.

On the material date put $h_i$ for the limiting probability of a rival exit. If exactly two children are active, the one who likes its active child rival has passive numerator $P_i=2h_i$. If three are active, the sum of the three passive numerators equals the sum of the child hazards by the unchanged linear passive rows. Thus some active $i$ has $P_i\ge\frac13\sum_{j=1}^3q_j\ge h_i/3$. In either case $h_i>0$, whereas the immediate Quit offer of that child is at most $h_i\max(y/2,y^2)<h_i/3$. Waiting first and quitting on the next date after a blank yields at least $P_i-o(1)$. This strictly improves upon its first-action Quit at positive limiting probability, contradicting vanishing conditional regret (copy the prescribed waiting branch and replace the positive-probability Quit branch). Hence $\inf(e+D_{0,\mathrm{joint}})>0$ at this protected table. This gap, like the three child gaps, persists through the subsequent small negative change in $J_{12}$ and on a full open neighborhood.

After taking minima of the finitely many constants, every sufficiently accurate profile has all four $D_i$ bounded below. Each of the four **singleton** first-exit probabilities is also bounded below. Indeed choose a reach cutoff $\eta$ smaller than half the common participation lower bound. Before that cutoff every player has all three rival hazards at most $1-\gamma$, so the probability of its singleton exit is at least $\gamma^3$ times the probability of its participation on each date. The discarded tail carries mass at most $\eta$. These are unconditional probabilities over the whole calendar. A joint first exit involving the outsider is compulsory as well, without requiring all four to act at a common date.

## An eleven-entry test and an unbounded pair of remaining prices

Fix the printed singleton matrix and the word. The return also gives a direct test without small perturbation hypotheses on the listed higher prices. Write $P_1=Z_1(03)$ and $P_2=Z_2(03)$. Given the four receipts $P_1,P_2,J_{03},J_{30}$ at the exact pair $03$, test for a root $(p,b,c,y)\in(0,1)^4$ of
$$
\begin{aligned}
 c/(1-c)&=-y(1-p)+2p(1-y)+P_1yp,\\
 0&=-y(1-p)-p(1-y)+P_2yp+2b(1-y)(1-p),\\
 (1+J_{30})y/(1-y)&=-b+(1-b)[2c+(1-c)J_{30}y],\\
 J_{03}&=4/[1-(1-p)(1-b)(1-c)]-1/p.
\end{aligned}
$$
These are the four active equalities just proved; denominators are strictly positive. Require $J_{30}\ge0$ and $V^C_0=-c+(1-c)J_{03}p\ge0$. On the joint date require
$$
\begin{aligned}
 J_{10}y(1-p)+J_{13}p(1-y)+Z_1(013)yp &\le c/(1-c),\\
 J_{20}y(1-p)+J_{23}p(1-y)+Z_2(023)yp &\le 0 .
\end{aligned}
$$
If $bJ_{31}\le(1+J_{30})y/(1-y)$, these eleven entries suffice, leaving the other 33 free within the word. No equality or nonsingularity assumption on the four active prices is needed beyond existence of the tested root. To see the unused guards, child 2 at $B$ has value $2b>bJ_{21}$ by the word. The observer has $V^B_0=-b+(1-b)V^C_0\ge-b>bJ_{01}$. At $C$, each quiet player has nonnegative value at both endpoints: player 1 has zero then $c/(1-c)$, player 3 has $2c+(1-c)J_{30}y$ then $J_{30}y$, and player 0 has $V^C_0$ then $J_{03}p=(V^C_0+c)/(1-c)>0$. Subdivide phase $C$ into arbitrarily fine steps of first-exit mass, keeping its total hazard. Unnormalized assigned values interpolate between nonnegative endpoints; since each table is finite, the immediate Quit excess at every small step tends uniformly to zero independently of the values of the three $C$ joining awards. The prescribed target is unchanged, and the earlier Wait indifferences and geometric deletion tail bound each entire unilateral stopping law. The horizon threshold may depend on the finite subdivision and on the assigned table.

For a larger region include the singleton price $J_{01}$ and also allow subdivision of $B$. For the same root and $A,C$ guards, the following is the exact additional criterion for subdivisions of $B$:
$$
 (3-J_{03})J_{31}
 \ \le\ (1+J_{30})(-J_{01})\,\frac{y(1-p)}{p(1-y)}.              \tag{2}
$$
Indeed the word gives $J_{03}<3$ and $J_{01}<-1$. The observer's phase-$B$ value from its indifference at $A$ is $V^B_0=(J_{03}-3)p/(1-p)<0$. Child 3's value is $V^B_3=(1+J_{30})y/(1-y)>0$. A first step spending fraction $\alpha$ of the original $B$ mass must satisfy
$$
 \alpha b J_{01}\le V^B_0,\qquad \alpha b J_{31}\le V^B_3,\qquad 0<\alpha\le1.
$$
The first inequality keeps $\alpha$ bounded away from zero, even along arbitrarily accurate subdivisions. Its lower bound is at most one since $V^B_0\ge-b$. Child 2 imposes no further condition as $J_{21}<2$. Thus a limiting first step exists precisely when (2) holds. Conversely spend the chosen fraction $\alpha$ of the remaining mass at each successive step. After normalizing by the phase reach, each quiet guard is affine in progress; it holds at zero by the first-step inequalities and at the end by nonnegative next values. Truncate the geometric mesh with a final step, at vanishing cost. This leaves the same calendar target and covers all signed own levels with 32 higher entries free.

For every sufficiently small fixed $y>0$ in the construction above, fix the four active prices and six quiet $A$ receipts there. Independently vary the pair $J_{31},J_{01}$ subject only to the word and (2), and vary the 32 remaining receipts within the word without bounds. The right side grows strictly linearly in $-J_{01}$, so this includes arbitrarily large $J_{31}>0$ on an unbounded region where the three-child solo criterion fails. The near-center inverse Jacobian and strict $A$ tests also allow all ten fixed prices to vary in a neighborhood. This unbounded coverage is a sufficiency statement. The behavioral lower bounds of the preceding sections were proved near the calibrated table and are not asserted throughout this larger region.

## A second return when the price of joining 1 is unbounded

There is also an open family where $J_{31}$ can be arbitrarily large with every other receipt fixed, including bounded $-J_{01}$. This uses a different calendar and a different region of the remaining prices. Alternate $A=03$ and $B=02$, with player 1 always waiting. Use proper hazards $(p,u)$ for players $(3,0)$ at $A$ and $(q,v)$ for $(2,0)$ at $B$. Denote the two rival blank probabilities against a waiting child by $H_A=(1-p)(1-u)$ and $H_B=(1-q)(1-v)$.

The two indifferences of player 0 are $pJ_{03}=3p+(1-p)qJ_{02}$ and $qJ_{02}=-q+(1-q)pJ_{03}$. Throughout $J_{02}<-1$, $J_{03}<3(J_{02}+1)$ they have a unique proper solution: put $A_0=(3-J_{03})/(-J_{02})$, $B_0=(-J_{02}-1)/(-J_{03})$. Then $A_0B_0<1$, $p=(1-A_0B_0)/(1+A_0)$ and $q=A_0p/(1-p)$. The last fraction is less than one since $p<(1+A_0)^{-1}$.

At a proper incumbent solution, child 2's values at $B,A$ are $J_{20}v,(1+J_{20})v/(1-v)$; child 3's at $A,B$ are $J_{30}u,(1+J_{30})u/(1-u)$. These follow by comparing Wait and Quit at their own mixing dates. Their other Wait recursions give two equations for $u,v$:
$$
\begin{aligned}
 (1+J_{20})v/(1-v)&=-u(1-p)-p(1-u)+Z_2(03)up+H_AJ_{20}v,\\
 (1+J_{30})u/(1-u)&=-v(1-q)+2q(1-v)+Z_3(02)vq+H_BJ_{30}u .
\end{aligned}
$$
For the quiet comparisons of child $i$ at a date, subtract the truthful Wait value from the immediate Quit offer. The result is its expected joining increment on nonblank rival outcomes minus the blank probability times its next continuation value. Child 2 needs this quantity nonpositive at $A$, child 3 at $B$, and child 1 at both dates. The latter player's two continuation values are obtained from the unique linear two-date Wait recursion using its passive receipts. These four inequalities and four equalities suffice at arbitrary signed levels by geometric rival absorption. The resulting native target at $A$ is $(pJ_{03},V_1^A,(1+J_{20})v/(1-v),J_{30}u)$.

For a rational interior example use
$$
 p=1/10,\quad q=1/2,\quad u=1/8,\quad v=1/2,\qquad
 J_{03}=-30/11,\quad J_{02}=-14/11,\quad J_{20}=4,\quad J_{30}=1,
 \qquad Z_2(03)=290,\quad Z_3(02)=1/56.
$$
Set $d_2(3)=d_2(03)=1$, $J_{32}=-10$, $d_3(02)=1$. Child 1 receives $100$ passively at both $02$ and $03$. Give it increments $1$ at $0,2,02,03$ and $-1$ at $3$. Every assigned increment has the required strict sign. Direct substitution gives $V^A_2=5,V^B_2=2,V^A_3=1/8,V^B_3=2/7$. Child 2's expected joining increment at $A$ is $5(9/80)+7/80+1/80=53/80$, less than $2H_A=126/80$. At $B$ the joining increment for child 3 is $(2-12+1)/4<0$, while its next value is positive. Child 1's passive contributions on nonblank exits are $21/16$ and $49/2$. These are positive, so its two Wait values are at least those values individually, and $V_1^A\ge21/16+H_A(49/2)>4$. Therefore $H_A V_1^B>1$ and $H_B V_1^A>1$, exceeding both expected joining increments. All quiet guards are strict.

The rational conditions persist on an open set of the seventeen inspected higher entries. In the two displayed child equations take left side minus right side. At the given point the derivative row in $(u,v)$ of the first is $(-132/5,337/20)$, and that of the second is $(463/196,87/56)$. Their determinant is negative. Together with the explicit proper solution for $p,q$, this gives continued active indifferences throughout a neighborhood. The seventeen entries are two in row 0 ($J_{02},J_{03}$), four in row 2 ($J_{20},J_{23},Z_2(03),Z_2(023)$), four in row 3 ($J_{30},J_{32},Z_3(02),Z_3(023)$), and seven in row 1 ($J_{10},J_{12},J_{13},Z_1(02),Z_1(03),Z_1(012),Z_1(013)$). The remaining 27 entries are unrestricted within the word, including $J_{31}$ and $J_{01}$. Thus at the exact displayed inputs one may keep $J_{01}=-2$ for the entire unbounded $J_{31}>0$ family. Here $J_{10}=J_{12}=J_{23}=0$ and the other required hostile-child prices are nonnegative. The all-orders characterization above therefore makes a collision compulsory at each of these finite prices at unit own levels. The lower bound can depend on that price. This new family does not meet the earlier benchmark's all-four-identity requirement: child 1 waits throughout.
