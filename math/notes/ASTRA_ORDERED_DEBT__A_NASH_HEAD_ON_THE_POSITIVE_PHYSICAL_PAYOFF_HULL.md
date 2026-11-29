# A Nash head on the positive physical payoff hull

A finite raw sufficient condition for an original four-player uniform-equilibrium payoff is that every strictly positive point of the convex hull of the fifteen centered exit vectors admits a nonblank one-date Nash row at that continuation. The row may depend on the point. The criterion applies to the prescribed payoff of a positive full-regret minimizer. A reciprocal pair gives a two-polynomial test, and the numerical example on printed W2 passes it although every sure opening and the stationary row on that pair fail. Its fourth row excludes every full-support proper Nash head at zero continuation. This is ordinary mathematics and leaves arbitrary completions of W2, W3 and W12 open.

## The assigned payoff at a positive minimum

Write $Z_i(S)=r_i(S)-r_i(i)$ for the native rewards on nonempty exits and give perpetual play native payoff zero. Let $\mathcal H=\operatorname{conv}\{Z(S):S\ne\varnothing\}$. For an absorbing independent calendar let $u$ be its assigned native payoff, $b$ its complete native unilateral caps including Never, and $d=b-u$. Take the compact closure of these actual pairs; every assigned coordinate vector still belongs to $\mathcal H$. In the [one-head repair and harmonic theorem](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md) under hypothetical positive native absorbing gap, every minimizer of the maximum debt with all weights positive has $d_i>0$, $u_i>0$ for each $i$ and is strongly Pareto efficient in debt. For completeness the signed original case reduces to positive native absorbing gap by the same-table single-pivot normalization and absorbing native translation in the [positive-minimum pair theorem](../exports/UNIFORM_EQUILIBRIUM_FROM_A_PAIR_AT_THE_POSITIVE_MINIMUM.md). All minimizing pairs here may be limits of physical calendars. An equilibrium in the original game means one target at all accuracies with unrestricted unilateral deviations. [Review of the minimum](../feedback/ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY__BY_ASTRA_FOUR_COLUMNS.md) · [Terminal payoff selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

For a product head $q$ write $H_i=\prod_{j\ne i}(1-q_j)$, $P_i$ for its unconditional passive absorption contribution when $i$ waits, and $Q_i$ for its forced Quit value. Suppose that $q$ is Nash at the **prescribed** continuation $u$. The prescribed prefixed value $u'_i$ then equals $\max(Q_i,P_i+H_i u_i)$ and the complete cap $b'_i$ equals $\max(Q_i,P_i+H_i b_i)$. Both formulas are the limits along the same original approximants with this fixed product head prepended. Thus

$$ 0\le d'_i\le H_i d_i. $$

At a nonblank row at least three rival survival factors are strictly below one. This contradicts strong Pareto efficiency. In particular a failing table must have a strictly positive $u\in\mathcal H$ at which blank is the unique Nash row. This proves the stated sufficient condition, even for a selector that changes supports or uses sure rows on parts of the hull. Earlier positive-minimum results ascertain strictly positive coordinates at a minimum on a different carrier with a bound from passive rewards. Here positivity is supplied at the full-debt minimum, so the test uses the physical absorbing hull; intersecting it with the passive-coordinate box would need a further argument. No zero-continuation Nash seed or triple sign condition is required. The cap splice itself is the known assigned-payoff comparison; the present application combines it with the positive harmonic minimum. [Assigned-payoff splice](CODEX_TARSKI_PREMIUM__DEBT_SUBLEVEL_POTENTIAL_MINIMUM_STOPPED_TEST.md) · [Earlier support selector](CODEX_CLASS_STRUCTURE__SELECTING_TWO_PLAYER_SUBGAMES.md)

## A reciprocal pair test

Fix distinct $a,b$ and write $G_{ij}=Z_i(j)$ and $L_{ij}=Z_i(ij)-G_{ij}$ for the singleton joining increment. Assume $L_{ab},L_{ba}>0$. For each quiet owner $k$ let $C_k=Z_k(abk)-Z_k(ab)$. For $u\gg0$ use positive odds $x_a=u_b/L_{ba}$ and $x_b=u_a/L_{ab}$, with all other odds zero. The active players are then indifferent. The two quiet players prefer waiting exactly when

$$L_{ka}x_a+L_{kb}x_b+C_kx_ax_b\le u_k.$$

If both comparisons hold on every strictly positive $u\in\mathcal H$, the original game has a uniform-equilibrium payoff. More generally it suffices that every such point admits some pair with positive reciprocal increments and both comparisons. The same $u$ is used for every comparison. These are finite real-algebraic reward tests, using the convex weights of the physical hull. Each is valid also when the underlying singleton comparisons $G_{ab},G_{ba}$ have other signs.

For a convenient sufficient box test let $B_a=\max(0,\max_S Z_b(S))/L_{ba}$ and $B_b=\max(0,\max_S Z_a(S))/L_{ab}$. For each $k$ require $L_{ka},L_{kb}\le0$ and $L_{ka}B_a+L_{kb}B_b+C_k B_a B_b\le0$. Multiaffinity gives the inequalities on the full rectangle of odds, including positive outsider joins on the pure pair compensated by their singleton increments. All untested entries can vary subject to the maxima used in the box or the sharper physical hull test above.

## A W2 example with every sure opening excluded

Use all own levels one and the printed W2 centered singleton matrix

$$G=\begin{pmatrix}0&-2&-1&4\\-1&0&-2&3\\-1&2&0&-1\\-3&4&-1&0\end{pmatrix}.$$

Write $a=1$, $b=3$, $l=0$, $m=2$. These four letters are player names. For each player let $P_i(T)=Z_i(T)$ on nonempty rival sets and set all passive nonsingleton entries to zero except $P_l(ab)=-200$. For each nonempty rival set $T$ the following rules specify $h_i(T)=Z_i(T+i)-P_i(T)$ and thus all remaining rewards.

* For $a$, put $h_a(b)=h_a(l)=1$, $h_a(bl)=-14$, and $h_a(T)=1$ whenever $m\in T$.
* For $b$, put $h_b(a)=1$, $h_b(l)=-100$, $h_b(al)=-10$, and $h_b(T)=0$ whenever $m\in T$.
* For $l$, put $h_l(a)=h_l(b)=-10$, $h_l(ab)=1$, and $h_l(T)=0$ whenever $m\in T$.
* For $m$, put $h_m(T)=-1$ on every nonempty rival set.

Here $L_{ab}=L_{ba}=1$, the maximum native reward of $a$ is four and that of $b$ is five. Against their pair the quiet polynomial for $l$ is $-10x_a-10x_b+x_ax_b\le0$ throughout $[0,5]\times[0,4]$. For $m$ the polynomial is $-x_a-x_b-x_ax_b$. The criterion therefore proves a uniform-equilibrium payoff. Since $h_m(T)<0$ on all nonempty sets, its quit advantage at continuation zero is strictly negative against any positive proper odds of its rivals. Consequently a proper full-support zero root, required by the earlier positive-minimum pair criterion, is impossible.

No product opening with a sure quitter is an equilibrium for any physical continuation. In testing a sure player's refusal, $a$ and $b$ can guarantee native payoffs at least $-2$ and $-3$ respectively from every tail: the passive native rewards are bounded below by these values, and Never in the original game gives centered $-1$ on perpetual play. If $m$ is sure, $a$ strictly joins since $h_a(T)=1$ whenever $m\in T$. Then $m$ strictly prefers Wait. If another player is sure, $m$ strictly waits by its joining increments. It remains to examine the other three players with $m$ quiet.

If $l$ is sure, $b$ strictly waits both with and without $a$, then $a$ strictly joins, and $l$ strictly prefers waiting against $a$. If $a$ is sure, the mutual best responses of $b,l$ require $q_b=10/11$ and $q_l=1/11$. Specifically $l$ prefers joining when $b$ joins and waiting when $b$ waits, whereas $b$ prefers joining when $l$ waits and waiting when $l$ joins. The probabilities of $b$ alone, $l$ alone, both and neither are $(100,1,10,10)/121$. In the nonempty rival outcomes the unconditional Quit-minus-Wait contribution for $a$ is $(100+1-140)/121=-39/121$. On the blank rival outcome its withdrawal continuation contributes at least $-20/121$ to Wait, so it strictly prefers refusal. If $b$ is sure the corresponding rival probabilities for $a$ alone, $l$ alone, both and neither are $(140,1,10,14)/165$ from $q_a=10/11$, $q_l=1/15$. The nonempty Quit-minus-Wait contribution for $b$ is $(140-100-100)/165=-60/165$, while the withdrawal continuation contributes at least $-42/165$. This disposes of every sure opening.

The proper stationary reciprocal pair also fails. Its two indifferences force $q_a=4/5,q_b=3/4$ by the perpetual-wait comparisons. Probabilities of $a,b,ab$ and no absorption on a row are $(4,3,12,1)/20$. For the quiet owner $l$ put $P=(-8+12-2400)/20=-599/5$. Its assigned stationary payoff is $P/(19/20)$. Its immediate-Quit payoff is $P+(-40-30+12)/20=P-29/10$. The assigned payoff minus this offer is $P/19+29/10<0$. This calculation addresses the reciprocal pair; other proper stationary supports are not classified. The strict comparisons in the two quiet guards at positive odds, the zero-root obstruction in row $m$, and the sure-opening exclusions have slack in the indicated reward choices.

At a failing completion the remaining source condition is explicit: one actual positive Pareto-minimizing assigned payoff in the absorbing hull must defeat every simultaneously eligible pair and every other nonblank head, regardless of whether the directional-score supremum is below one. The theorem gives no contradiction from singleton signs alone when all these rows are invaded there.

## A physical payoff where blank is the sole Nash head on a solved W2 table

The physical hull condition can fail even with positive reciprocal core increments and no sure opening on any continuation. Keep the same W2 singletons, own levels, labels and increment notation. On this second table put $P_a(bl)=P_a(lm)=P_b(lm)=30$ and all other passive nonsingleton entries zero. Use the following increments.

* $h_a(b)=h_a(l)=1$, $h_a(bl)=-30$, and $h_a(T)=2$ whenever $m\in T$.
* $h_b(a)=1$, $h_b(l)=-100$, $h_b(al)=-10$, and $h_b(T)=0$ whenever $m\in T$.
* $h_l(a)=h_l(b)=-1$, $h_l(ab)=10$, $h_l(m)=-1$, and $h_l(T)=0$ on the remaining sets containing $m$.
* $h_m(T)=-1$ for every nonempty rival set.

Any physical refusal continuation pays $a$ at least zero in centered units if it quits immediately, since all its participating entries are nonnegative. Player $b$ can guarantee at least $-3$ by waiting as before. The same arguments exclude sure $m$ and sure $l$: with $m$ sure, $a$ joins and $m$ would withdraw; when $l$ is sure, $m$ and $b$ wait, $a$ joins and $l$ withdraws. When either core owner is sure, $m$ waits. If $a$ is sure, the other two owners have the unique mixed response $q_b=q_l=1/11$. In units of $1/121$, the probabilities of $b$ alone, $l$ alone, both and neither are $10,10,1,100$. Player $a$'s nonempty-rival Quit-minus-Wait contribution is $(10+10-30)/121<0$, and refusal is worth at least zero at a blank. If $b$ is sure these probabilities in the order $a,l,al,\varnothing$ are $(30,10,1,300)/341$, from $q_a=1/11$ and $q_l=1/31$. For $b$ the nonempty contribution is $(30-1000-10)/341$, below the guaranteed blank contribution of $-900/341$ to Wait. Thus every sure opening fails.

In coordinate order $0,1,2,3$, the positive vector $u=(1,3/2,1/2,2)$ is the average of the two singleton columns $a,b$. It is realized by independent finite clocks: let $b$ stop surely on the middle of three ordered dates, $a$ choose first or last equiprobably, and put the other two later. At this particular continuation the sure exclusions just proved apply because its continuation coordinates for $a,b$ exceed their refusal floors. Since $h_m(T)<0$ everywhere and $u_m>0$, $m$ strictly waits at every possible row. Write the finite odds of $a,b,l$ as $x_a,x_b,z$. Their scaled Quit-minus-Wait advantages are $F_i-u_i$, where

$$F_a=x_b+z-30x_bz,\qquad F_b=x_a-100z-10x_az,\qquad F_l=10x_ax_b-x_a-x_b.$$

Without both core owners, $F_l\le0$ and no solitary core can mix against its own positive continuation. With both active and $l$ quiet, $x_a=2$, $x_b=3/2$ and $F_l>1$. With all three active, $F_b=2$ gives $z<1/10$ and $x_a\ge2$. Then $F_a=3/2$ gives $x_b\ge7/5$, so $F_l\ge 123/5>1$. This leaves exactly blank at the physical $u$.

Nevertheless the original table has an exact stationary equilibrium. Set $q_l=q_m=1/2$, $q_a=q_b=0$. Each active owner has native value $-1$ and immediate Quit also pays $-1$: its mate singleton and their joint pay $-1,-2$. For $a$ the passive value is $(-1-2+30)/3=9$ and the immediate offer is $(0+0+32)/4=8$. For $b$ the passive value is $(-3-1+30)/3=26/3$ and the immediate offer is $(-103-1+30)/4<0$. Rival absorption is geometric after deleting any player. Thus this stationary calendar is exact against all unilateral replacements and delivers an original uniform-equilibrium payoff. In particular the branch with an actual positive $u$ admitting only blank can return an equilibrium through a pair with negative native values, even where every sure opening fails. No assertion places that positive $u$ at a positive global minimum.

## Two proper stationary rows on the first table

The first W2 example admits two different original full-support stationary equilibria, even though the stationary reciprocal pair fails. Here is a rational root certificate. For $x$ the four positive stationary odds, set $x^T=\prod_{j\in T}x_j$ and use sums over all nonempty rival sets $T\subseteq I-i$. Put

$$A_i(x)=\Big(\sum_T x^T\Big)\Big(\sum_T h_i(T)x^T\Big)-\sum_T P_i(T)x^T.$$

A full-support zero makes immediate Quit and perpetual waiting equal for each player: the respective offers are $\sum_T (P_i(T)+h_i(T))x^T/(1+\sum_T x^T)$ and $\sum_T P_i(T)x^T/\sum_T x^T$. Stationarity and certain absorption by rivals then give an original equilibrium. Take the following two vectors divided by $10^{12}$, in the ordinary order $0,1,2,3$:

$$ (830076606,72152569898,290527448897,435775338993),\qquad
(1877138925,1284196245,117178051,706247713). $$

For either center $c$ let $D=A'(c)^{-1}$. Exact rational expansion gives $\|D\|_\infty<3$ at the first center and $<13$ at the second; each has $\|DA(c)\|_\infty<10^{-12}$. The largest sum of absolute coefficients among the sixty-four second partials of the four $A_i$ is $880$. The computations can be reproduced by expanding $A_i$ as the sum of terms $h_i(S)x^{S}x^T$ for all ordered nonempty rival sets $S,T$, subtracting each $P_i(T)x^T$, differentiating monomials and performing rational matrix elimination at the two centers. Throughout each radius $10^{-9}$ cube the Hessian entries are bounded by $880$, since these disjoint cubes lie inside the unit positive cube. The local Lipschitz constant of $x\mapsto x-DA(x)$ is therefore at most $16\cdot13\cdot880\cdot10^{-9}<1/2$ in the maximum norm. The center errors make each cube invariant, so each contains a distinct strictly positive zero. This certificate classifies no other stationary supports.

## A positive W2 payoff with only blank when three first-quitter identities are necessary

A third table separates the hull criterion from *all* two-identity returns at once. Start with the second table, retaining its singleton matrix, signed levels and every unmentioned entry in the passive-payoff and increment coordinates. Make the following replacements:

$$\begin{gathered}
 h_l(a)=h_l(b)=-1/4,\quad h_l(m)=0,\quad h_m(b)=-1/4,\\
 h_a(bl)=-60,\quad h_b(l)=-300,\\
 P_a(bl)=60,\quad P_a(lm)=18,\quad P_l(am)=9/4,\quad P_m(al)=-10.
\end{gathered}$$

In particular $h_l(ab)=10$, $h_b(al)=-10$, $P_b(lm)=30$, and all of $a$'s participating rewards remain nonnegative. The same positive vector $u=(1,3/2,1/2,2)$ is physically realized by the two disjoint singleton dates. At any possible head there $m$ strictly waits because all its nonempty increments are negative. With $m$ quiet the three scaled polynomials become

$$F_a=x_b+z-60x_bz,\quad F_b=x_a-300z-10x_az,\quad F_l=10x_ax_b-(x_a+x_b)/4.$$

If either core is missing, $l$ cannot mix and there is no solitary proper mixer. If both mix and $l$ is quiet, $x_a=2,x_b=3/2$ gives $F_l>1$. If all three mix, $F_b=2$ forces $z<1/10$, $x_a\ge2$, and $F_a=3/2$ forces $x_b\ge7/5$. On that rectangle $F_l>1$. This rules out all nonblank proper rows.

To exclude all sure openings, the reductions for sure $m$ and sure $l$ continue to apply. With $m$ sure, $a$ strictly joins, so $m$ refuses. With another owner sure, $m$ strictly waits. A sure $l$ makes $b$ wait and $a$ join, so $l$ prefers waiting. A sure $a$ now faces the unique mixed response $q_b=1/41$, $q_l=1/11$. In units of $1/451$, the probabilities of $b$ alone, $l$ alone, both and neither are $10,40,1,400$. The nonempty Quit-minus-Wait contribution of $a$ is $(10+40-60)/451<0$, and it can still guarantee zero on a blank. With $b$ sure the unique mixed response is $q_a=1/41$, $q_l=1/61$, with corresponding numerators $60,40,1,2400$ over $2501$. Player $b$ obtains a nonempty advantage of $(60-12000-10)/2501$, below its blank continuation guarantee $-7200/2501$. This also completes the sure-row exclusion at the particular positive $u$.

For each possible sole mover $j$ and head hazard $0\le h\le1$ there is a rival $i$ with $hZ_i(ij)>G_{ij}$. For $j=l,m$ use $i=a$, whose joint reward is zero in both cases and whose passive singleton is negative. For $j=a$, observer $l$ improves for $h<8/9$ and $b$ for $h>4/5$. For $j=b$, observer $m$ improves for $h<4/5$ and $a$ for $h>3/4$. By compactness the sole-owner margin $\Delta$ is strictly positive. All six proper stationary two-owner choices fail:

* On $ab$ the forced hazards are $q_a=4/5$, $q_b=3/4$. The passive value of $l$ is $4/19$. Its immediate gain in addition to the unnormalized one-row passive contribution $1/5$ is $10(12/20)-(1/4)(7/20)=473/80$. Thus $l$ strictly invades.
* On $lm$ the equation for $l$ requires $q_m=1$. On $bm$ the equation for $b$ likewise requires $q_m=1$.
* On $al$ or $am$ the pertinent joint payoff to $a$ is zero despite its negative mate singleton. On $bl$ the equation for $l$ would require $q_b=4/(4-1/4)>1$.

All reciprocal comparisons are nonzero. With the positive original own levels, absence of sure openings at punishment and strict $\Delta$, [two possible first quitters force stationarity](../exports/TWO_POSSIBLE_FIRST_QUITTERS_FORCE_STATIONARITY.md) now implies that every sufficiently accurate original profile has a game-dependent positive lower bound on the third largest solitary first-exit probability.

Exactly three identities suffice. Set $q_l=q_a=q_m=1/2$ and $q_b=0$. For any active owner $i$, the odds of its two active rivals are one. The sum of its three joining increments equals its perpetual waiting payoff: for $l,a,m$ these equalities respectively read

$$-1/4=(-2-1+9/4)/3,\qquad 5=(-1-2+18)/3,\qquad -3=(2-1-10)/3.$$

These are the stationary indifferences by the odds formula above. For $b$ the passive value is $30/7$ and the sum of its seven joining increments is $1-300-10=-309$, so it strictly waits. Every unilateral replacement faces certain geometric rival absorption. This gives an exact original stationary equilibrium with native target $(-1/4,5,-3,30/7)$. The earlier countertest with two possible first quitters and this three-identity table use the same strict singleton matrix and the same physical positive $u$ with only blank.
