# Two joining prices on separate dates

Ordinary mathematical proof, pending independent review. A player can select both its total quitting probability and how it splits across two dates so as to accept two separately priced opportunities to join. On an explicit open set of four follower joining rewards, an exact two-date equilibrium exists whenever the larger of the two pivot prices is sufficiently positive. The other price can take any real value. Twenty-seven additional higher rewards can take arbitrary real values after the threshold and the prices have been fixed. The W1 and W4 singleton classes still have unrestricted completions outside this result.

## Game data

Write the four players as $h,j,k,o$, and center all exit rewards at each recipient's own singleton level. Write $Z_i(S)$ for these rewards, $G_{ia}=Z_i(a)$, and $J_{ia}=Z_i(ia)$ for distinct $i,a$. Suppose there are $r,t>0$ with
$$
G_{jh}+tG_{jk}=G_{kh}+rG_{kj}=0,\qquad G_{jk}G_{kj}\ne0,
$$
$$
D=rG_{hj}+tG_{hk}>0,\qquad E=G_{oh}+rG_{oj}+tG_{ok}>0.
$$
The follower guards are
$$
tJ_{jk}<\min(-J_{jh},J_{jh}-G_{jh}),\qquad
rJ_{kj}<\min(-J_{kh},J_{kh}-G_{kh}).                  \tag{1}
$$
These open conditions are nonempty for every such singleton matrix. Choose $J_{jh}=J_{kh}=0$, then take $J_{jk},J_{kj}$ sufficiently negative.

Put $L=J_{hj}$ and $K=J_{hk}$. Besides the two prices, fix these fifteen potentially used higher rewards:

| Recipient | Entries to fix |
| --- | --- |
| $j$ | $J_{jh},J_{jk},Z_j(hk),Z_j(hjk)$ |
| $k$ | $J_{kh},J_{kj},Z_k(hj),Z_k(hjk)$ |
| $o$ | $J_{oh},J_{oj},J_{ok},Z_o(hj),Z_o(hk),Z_o(ohj),Z_o(ohk)$ |

There is a finite threshold depending only on these fifteen rewards and $G$ such that every $\max(L,K)$ above it gives an exact periodic terminal Nash profile and a fixed original uniform-equilibrium payoff. All other nonsingleton entries are free. Each date uses independent private behavioral randomization. The bounds cover complete unilateral replacements.

## Placing the followers

On date $A$ only $h,j$ may quit, and on date $B$ only $h,k$ may quit. Repeat the two dates from $A$. The pivot's probabilities are $a=\theta x$ and $b=(1-\theta)x$ respectively, for $0\le\theta\le1$. The probabilities of $j,k$ at their dates are $u,v$. For player $i$ at phase $d$, denote the unconditional passive payoff on rival exits by $P_i^d$, the probability of rival survival by $H_i^d$, and the payoff from quitting now by $Q_i^d$. Take $P=0$ on a blank in computing this expectation.

Impose the two exact equations
$$
P_j^A+H_j^A P_j^B=(1-H_j^A H_j^B)Q_j^A,\qquad
P_k^B+H_k^B P_k^A=(1-H_k^B H_k^A)Q_k^B.                 \tag{2}
$$
The left sides minus the right sides are polynomials in $a,b,u,v$. At the origin their linear parts are $(a+b)G_{jh}+vG_{jk}$ and $(a+b)G_{kh}+uG_{kj}$. The implicit function theorem in $(v,u)$ yields smooth solutions near $a=b=0$ with
$$
u=rx+O(x^2),\qquad v=tx+O(x^2)
$$
uniformly in $\theta$. These functions are independent of both pivot prices. Both probabilities are strictly between zero and one for small $x>0$.

Equation (2) gives the assigned and through-wait value $Q_j^A=aJ_{jh}$ at $A$, with value $P_j^B+H_j^B Q_j^A$ at $B$. In particular both actions at $A$ are indifferent. The quiet-date Wait-minus-Quit advantage at $B$, divided by $x$, is
$$
-\theta G_{jh}+(2\theta-1)J_{jh}-tJ_{jk}+O(x).
$$
Indeed its passive linear part is $(1-\theta)G_{jh}+tG_{jk}$ and its immediate offer has linear part $(1-\theta)J_{jh}+tJ_{jk}$. The through-tail adds $\theta J_{jh}$. At $\theta=0,1$ the stated margin is strictly positive by (1), hence it stays strictly positive throughout for small $x$. Exchanging $j,k$, $A,B$, and $\theta,1-\theta$ proves the other quiet comparison. For the permanently waiting outsider the value from either phase tends uniformly to $E/(1+r+t)>0$, by the geometric two-date renewal formula. Its immediate offers are $O(x)$ on both dates.

## Choosing a best date for the pivot

Against these followers the pivot's payoff from stopping at $A$ of the first period, stopping at $B$ of that period, and waiting forever are respectively
$$
F_A=uL,\qquad F_B=uG_{hj}+(1-u)vK,\qquad
W=\frac{uG_{hj}+(1-u)vG_{hk}}{u+(1-u)v}.
$$
Here $W\to U=D/(r+t)>0$ uniformly as $x\downarrow0$. Write $M=\max(L,K)>0$ and $x=\rho/M$. Choose fixed $0<\rho_-<\rho_+$ with $2\rho_-\max(r,t)<U/2$ and $\rho_+\min(r,t)/2>2U$. For all sufficiently large $M$, $d=\max(F_A,F_B)-W$ is strictly negative on $\rho=\rho_-$ and strictly positive on $\rho=\rho_+$, for every $\theta$. The lower face uses the upper bound $M$ on each price. The upper face uses the one price attaining $M$. These estimates are uniform even if the smaller price tends to minus infinity faster than $M$.

On the rectangle of $(\rho,\theta)$ consider the continuous self-map
$$
(\rho,\theta)\longmapsto
\big(\operatorname{clip}_{[\rho_-,\rho_+]}(\rho-d),
     \operatorname{clip}_{[0,1]}(\theta+F_A-F_B)\big).
$$
At any Brouwer fixed point the first coordinate lies in the interior and $\max(F_A,F_B)=W$. At $\theta=0$ the used date $B$ maximizes the offer, at $\theta=1$ the used date $A$ maximizes it, and in the interior both do. Every future deterministic deadline at phase $e$ after $n$ full periods offers $W+[(1-u)(1-v)]^n(F_e-W)$. The prescribed independent clock thus uses only best deadlines, and Never has the same value.

For each follower and for the outsider, the two phase comparisons similarly bound every deterministic deadline by iterating Wait. Every unilateral deviation faces a recurring positive rival hazard, so the terminal remainder vanishes even on permanent refusal. Mixtures of deadlines give all behavioral replacements from the live history. The original own-singleton translation adds the same constant to each player's prescription and every replacement, by almost sure rival absorption. The geometric bound on absorption time is uniform over that player's replacements, so finite-horizon average payoffs converge uniformly to terminal payoffs. The exact profile gives the original uniform target at its own payoff. The only higher rewards that can occur under one replacement are precisely among the seventeen displayed entries including the prices.

At this same fixed threshold the seven displayed outsider entries also have independent unbounded directions. Increase either passive pair reward and decrease any of the five participating rewards. The prescribed strategies of the other three players and their comparisons are unchanged. For the outsider both phasewise Wait values increase weakly, by the geometric renewal formula, while the immediate offers decrease weakly. This permits simultaneous variation in 34 of the 42 coordinates other than the two prices, with 27 of the 34 free in both directions.

One can also drop two of the four endpoint guards on a strict price sector. For $r L-t K\ge\delta M$ with any fixed $\delta>0$, set $\theta=1$ and solve $F_A=W$ by the same radial intermediate-value argument using $L\ge c M$ for a constant $c>0$ whenever $M>0$. Here if $L=M$ take $c=1$; if $K=M$ the sector inequality gives $L\ge(t+\delta)M/r$. At that root $F_A>F_B$ for all large $M$: for $K\ge0$ the difference is $x(rL-tK)+O(x+x^2 M)$; for $K<0$ the other offer is at most $O(x)$. Thus only the follower comparisons at $\theta=1$ are needed. The reflected sector $tK-rL\ge\delta M$ needs only those at $\theta=0$. The rectangular fixed point covers the intervening prices under the full (1).

## The hard singleton branches and a stationary test

The hypotheses on $G$ hold on every hard W4 matrix with $(h,j,k,o)=(0,1,3,2)$ and every hard W1 matrix with $(h,j,k,o)=(1,2,3,0)$, in the census witness labels. In both cases the pivot inverse column is strictly negative and the positive-target complementarity degree is one; the sole possible positive triple over that pivot is the indicated one. For W1 the proper pivot triples with another pair $0,2$ or $0,3$ contain respectively a nonpivot row $0$ or $3$ with both singleton comparisons negative. For W4 the corresponding excluded triples are $012$ (pivot row negative) and $023$ (row 2 negative). Singletons and pairs cannot meet the positive target because columns have a negative outsider and off-diagonal entries are strict. Supports omitting the pivot would give homogeneous complementarity. Therefore the indicated triple gives an actual solution. Its outside slack is strict: equality would give a solution to $Gx=e_h$ despite that column of the inverse being negative. Divide by its positive pivot coordinate to obtain $D,E,r,t$. [Singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Reciprocal-chain responder continuation](CODEX_CENSUS_AUDIT__GLOBAL_RECIPROCAL_CHAIN_RESPONDER_CONTINUATION.md)

At the W4 integer witness take $K=-L>0$, and keep all other pivot entries zero. For example the guards allow $J_{10}=J_{30}=0$ and $J_{13}=J_{31}=-10$; all other nonpivot entries may be fixed at zero. The construction yields proper nonstationary profiles with positive total hazard tending to zero as $K\to\infty$. There is **no** sequence of nonblank exact stationary profiles with total hazard tending to zero at these same tables. This last conclusion only concerns the small-hazard stationary route.

Indeed, normalize any such stationary hazards by their sum and pass to a limit. For the three nonpivot rows the stationary Wait-minus-Quit polynomial has linear part $Gq$ and uniformly quadratic remainder. Its limiting rows are nonnegative and vanish on positive mass. If the limiting pivot mass is zero this gives homogeneous complementarity on $123$. There is a negative outsider in every child singleton column, a positive pair cannot have both its internal rows zero, and row 3 sees both child rivals negatively. Thus scale instead to pivot mass one. For the remaining masses $z_1,z_2,z_3$ the three rows are $-2-z_2+3z_3$, $-1+3z_1-z_3$, $3-2z_1-z_2$. The first two force $z_3,z_1>0$. Their respective active equations (rows 3 and 1), and then row 2 if active, give precisely $(3/2,0,2/3)$ or $(8/11,17/11,13/11)$. The pivot's stationary Wait payoff has limiting sign equal to that of $-z_1-2z_2+3z_3$, positive in the first case and negative in the second. Its immediate offer is exactly $K(1-q_2)(q_3-q_1)$, with the opposite sign in each case. The pivot is active and proper, contradicting indifference.

This example tests cancellation when the two joining prices appear on a single date. It does not exclude finite-amplitude stationary equilibria or certify separation from every previously known sufficient criterion. The source declaration for the full sign-class reduction is `finFourUniformPayoff_iff_strictClasses` in [FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean). The semantic endpoint is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). The three-player declaration `QuittingThreePlayerStrategyClass.of_card_le_three` in [StationaryOrSmallHazardAllSigns.lean](../../UniformEquilibrium/Quitting/Classification/ThreePlayer/StationaryOrSmallHazardAllSigns.lean) concerns the deletion itself. The choices in (2) and the pivot fixed point above give a separate explicit physical response in these original four-player tables.

## Why fixing the pivot calendar does not select the construction

Fix any finite higher rewards and a triple as in the theorem, with no joining guards. Give $h$ any repeating private distribution of mass $s$ over any finite number of dates per period, and probability $1-s$ of skipping that period. For every sufficiently small $s$ there is an exact three-follower response under which the pivot gains
$$
\frac{D}{(r+t)(1+r+t)}+O(s)
$$
from Never. The error bound and the required smallness are uniform in the period length and in the distribution within the period.

Here $o$ remains quiet. Let $j,k$ have one-period stopping masses $s y_j,s y_k$ with arbitrary conditional distributions $p_i$ on the period. For either follower denote by $A_i$ its passive exit contribution from waiting a whole period, $H_i$ the one-period rival survival, and $F_i(d)$ its total payoff from the first-period pure deadline $d$. We have $F_i(d)=O(s)$ uniformly because its own singleton pays zero. The probability that two rivals have finite period draws is $O(s^2)$, regardless of their positions. Hence the two coordinates of
$$
f_i=[A_i-(1-H_i)\max_d F_i(d)]/s
$$
equal $(G_{jh}+y_kG_{jk},G_{kh}+y_jG_{kj})+O(s)$ uniformly for $(y_j,y_k)$ in a fixed small closed rectangle about $(r,t)$. Put $C=G_{\{j,k\},\{j,k\}}$. Map the two mass coordinates to $y-C^{-1}f$, which lies within $O(s)$ of $(r,t)$ and thus inside the rectangle. Map each distribution to the simplex of distributions on its maximizing deadlines. This product correspondence has nonempty convex compact values and closed graph on a compact convex domain; a Kakutani fixed point gives $f=0$ and both selected followers supported on best dates. At that point $y=(r,t)+O(s)$. A deadline following $n$ full periods has value $A_i/(1-H_i)+H_i^n[F_i(d)-A_i/(1-H_i)]$. Thus each of these two followers is obedient against every replacement; for $o$ the Never value tends to $E/(1+r+t)>0$ while all first-period offers are $O(s)$, so $o$ is obedient too. The pivot's Never and prescribed payoffs converge with uniform $O(s)$ errors to $D/(r+t)$ and $D/(1+r+t)$, respectively, by the same one-period singleton expansion. The translated original gains are identical because the recurring followers provide rival absorption. This proves existence of one unfavorable response for every such fixed calendar. The endogenous timing and price argument above instead selects a response acceptable to all four.

The remaining selection question is whether a follower who strictly prefers the other date when (1) fails can move between dates while retaining an obedient pivot at these two opposite prices.
