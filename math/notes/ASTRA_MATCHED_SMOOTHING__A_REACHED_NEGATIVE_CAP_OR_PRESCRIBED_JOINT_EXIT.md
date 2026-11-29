# A reached negative cap or prescribed joint exit near a W9 low axis

Use native zero own singletons and zero perpetual payoff, four independent private clocks, and bounded rewards $|Z_i|\le M$. For an actual absorbing finite-support calendar let $s_t$ be prescribed survival to date $t$, $J$ the total prescribed probability of a nonsingleton first exit, and
$$
 N=\sup_{i,t:s_t>0} s_t[-b_i(t)]_+,
$$
where $b_i(t)$ is the full conditional cap on the original suffix. It includes immediate quitting and Never. No vacant dates are inserted in computing $N$.

## Spreading and reordering the attempts

At each date with conditional hazards $q_i$, run four consecutive independent diffuse solo bands in a fixed player order, giving owner $j$ the interval of total exposure $-\log(1-q_j)$ at unit rate. Omit zero intervals. A sure trial occupies infinite exposure and hence ends the finite-exposure chronology. Its later same-date competitors can differ in prescribed outcome only on an original collision. Every completed block has exactly the original survival, by multiplication. Total exposure is infinite since the original calendar absorbs. Couple the original Bernoulli attempts to success in the respective bands, sampling even hidden attempts independently. The first successful block agrees, and the first owner agrees with the original coalition whenever it was a singleton. Thus the assigned payoffs differ by at most $2MJ$.

For a deterministic deadline in the spread chronology at finite exposure $R'\le R$, choose the original block $t$ in which it falls. At a common boundary either adjacent nonempty block can be used with the corresponding endpoint convention. One has $s_t\ge e^{-R}$. Before this block a waiting deviator sees the same passive payoff except on earlier rival collisions, of probability at most $e^R J$: indeed on every earlier date $v$, conditional rival collision probability is bounded by conditional full collision probability, and $s_v\ge e^{-R}$. The probability of all rivals surviving all preceding blocks is identical.

In block $t$ let $C_t$ denote conditional full collision probability. Then $C_t\le e^R J$ and, with largest hazard $q_j$, the sum of the other hazards is at most $3\sqrt{C_t}$ (the two largest alone collide with probability at least the square of the second). The following comparisons are conditional on reaching the block against rivals. If the tester is $j$, any in-band stop has payoff at most $3M\sqrt{C_t}$, since only the other trials can yield a nonzero reward. This is at most $b_j(t)+e^R N+3M\sqrt{C_t}$. For a tester $i\ne j$, ignore the other rival attempts in the block with error at most $6M\sqrt{C_t}$. Its in-band offer is then at most $\max(0,q_jG_{ij})$, including when $q_j=1$. Its **original** action waiting one row and responding optimally afterwards offered at least
$$
 W=q_jG_{ij}+(1-q_j)b_i(t+1)
$$
up to error $6M\sqrt{C_t}$. This comparison also covers an off-prescription suffix after sure custom play whenever needed: if $s_{t+1}=0$, either $q_j=1$ and its coefficient vanishes, or the choice of a largest hazard already makes $q_j=1$. When multiple players are sure the crude collision error suffices. One has
$$
 (1-q_j)[-b_i(t+1)]_+\le N/s_t+3M\sqrt{C_t}
$$
because $(1-q_j)-s_{t+1}/s_t\le\sum_{l\ne j}q_l$. Therefore both zero and $q_jG_{ij}$ are bounded above by $b_i(t)+e^R N+9M\sqrt{C_t}$. An original replacement can wait through the earlier blocks and take the conditional cap at $t$. Combining the estimates bounds **every** spread deadline through $R$ by the original initial full cap plus
$$
 e^R N+2Me^R J+15M\sqrt{e^R J}.
$$
The estimate uses no lower bound on rival survival after the tested block.

## Limiting full caps

Suppose $J+N\to0$ along a sequence whose original payoff and cap vectors converge to $(u,b)$. In total-exposure time the four spread rates sum to one. On bounded intervals their integrals are equi-Lipschitz. Take a common locally uniform subsequential limit of primitives, whose derivatives are nonnegative rates summing to one almost everywhere. Prescribed and unilateral finite-deadline offers converge to the corresponding diffuse offers: each passive integral uses an exponential of an integrated total or rival rate times a linear combination of rates. The exponentials converge uniformly on compact intervals and bounded rates converge weakly there by primitive convergence. The prescribed tail probability is $e^{-R}$, so the limit's assigned vector is exactly $u$. Every finite-deadline offer in the limit is at most $b_i$, by the preceding bound at fixed $R$ before passing to larger exposures. Never is the limit of the finite tests: on eventual rival exit they eventually coincide, and on perpetual rival survival both the lone singleton and perpetual payoff are zero. Thus the limit has true caps at most $b$ even without uniform initial rival-tail decay. Arbitrary private tests are mixtures of deadlines. This conclusion gives domination of the original limiting caps; equality is needed only for originally obedient players, where it follows from the preserved assigned payoff.

## Consequence at the excluded W9 orientation

Use the notation and hypotheses of the [matched-face orientation theorem](ASTRA_MATCHED_LOW_SET__TWO_OBEDIENT_OUTSIDERS_AT_A_CAP_CROSSING.md#an-excluded-orientation-on-every-hard-matched-face). Fix an excluded orientation $y\ge Y$ and weights $w_k=1$, $w_h\downarrow0$. Suppose the selected exceptional low minima have the single positive-cap label $h$ and take actual four-finite approximants converging to their annotations with error tending to zero. Finite supports may be used by approximation of individual finite clock laws. If $J+N$ could tend to zero along a subsequence, spread as above and pass to the limiting sole-$k$ low axis. The assigned vector is unchanged. Both observers are exactly obedient with cap zero. Owner $h$ is obedient since its original debt tends to zero. Debtor $k$ has cap at most zero and hence exactly zero by diffuse immediate quitting. Its debt equals the axis low minimum by the weighted axis comparison. This is exactly the diffuse endpoint excluded by the strict constant-ray comparison in the cited proof: observer rigidity puts all rates on the neutral cone, gives $u_h>0$, and the obedient positive-$h$ prefix must end on the $h$-neutral constant ray or last forever.

Consequently $\liminf(J+N)>0$ along every such sequence of actual approximations. The two possibilities have distinct meanings. A positive $J$ gives prescribed joint exit mass, possibly spread over dates. If $N$ is bounded below, some reached date has a negative conditional full cap for some player, with a strictly positive lower bound on reach times its magnitude. Its immediate forced-Quit offer is also negative; since a lone quitter receives zero, a rival subset of positive conditional probability earns it a negative joining reward at that original date. This is a unilateral test, and the owner's prescribed clock may put zero mass there. No repeatable descent or class-wide equilibrium follows.

## The negative cap belongs to an obedient observer

In the axis consequence one may replace $N$ by $N_O=\sup_{i\in\{a,b\},t}s_t[-b_i(t)]_+$. Suppose $J+N_O\to0$. The deadline estimate applies row by row using only the tested player's caps. Thus in a subsequential spread limit both observers are exactly obedient at zero cap and payoff. Their chronology already forces the observer-neutral cone at almost all finite exposure times, without any debtor cap comparison.

No row with survival bounded below can then retain a hazard bounded below. Otherwise take a subsequence on which $s_t\ge r>0$ and a fixed largest owner $j$ has $q_j\ge\gamma>0$. Its original block starts by exposure $-\log r$, and every other hazard in that block tends to zero because $C_t\le J/r$. The start of $j$'s own spread interval differs from the block start by $o(1)$; pass to a convergent subsequence of these starts. The whole interval has length at least $-\log(1-\gamma)$ (infinite for a sure owner). Every compact subinterval strictly inside the resulting positive length has limiting rate exactly $e_j$, by convergence of the primitives. No such rate is observer-neutral: if $j$ is a debtor both observer singleton drifts are negative, and if $j$ is an observer its mate receives a positive singleton. This is a contradiction. Now an immediate original Quit earns at least minus $M$ times the sum of rival hazards, so the negative cap of every owner tends to zero uniformly on cuts with $s_t\ge r$. The remaining cuts contribute at most $Mr$ to $N$. Let $r\downarrow0$ to recover $N\to0$, contradicting the excluded orientation.

## A crossed rival on the same negative stopping test

Suppose now $J\to0$ but on some subsequence $s_{t_0}[-b_i(t_0)]_+\ge\nu>0$ for the same observer $i$. Stop the forward scan at the first row $v$ where $s_v[-b_i(v)]_+<\nu/2$, counting absorption as zero. Finite support guarantees such an end. At each preceding row $t$ in this scan, reach is at least $\nu/(2M)$ and the conditional cap is at most $-\nu/2$. The immediate Quit offer requires a rival hazard at least $r_*=\nu/(6M)$. Take $j$ to be the greatest rival hazard there. Every other individual hazard, including $i$'s, is at most $C_t/r_*$, by independent pair collision. Since $C_t\le 2MJ/\nu$, the conditional probability of some other clock acting tends to zero uniformly along the scan.

Write $P_i$ for the passive receipt at this row when $i$ waits, and $H_i$ for rival survival. The true cap is at least $P_i+H_i b_i(t+1)$. Also $|P_i-q_jG_{ij}|\le 6MC_t/r_*$ by coupling to the single rival. Since $s_tH_i-s_{t+1}=s_tq_iH_i$, telescoping the Wait lower bounds gives
$$
 \nu/2\le\sum_{t=t_0}^{v-1} s_t(-q_j G_{ij})+7MJ/r_*.
$$
Indeed the untruncated terminal term $-s_v b_i(v)$ is bounded above by $\nu/2$, and $\sum s_tC_t\le J$. Thus for sufficiently small $J$ some row in this actual scan has $G_{ij}<0$, making its dominant rival $j$ one of the two crossed debtors. On that very row the immediate Quit offer differs from $q_j Z_i(ij)$ by $o(1)$ uniformly. Therefore $q_j Z_i(ij)\le-\nu/2+o(1)$. Along a subsequence one can fix both labels. The prescribed singleton first exit by $j$ and the tested pair exit on replacing $i$'s decision there by Quit both have probability bounded below, with prior prescribed survival included: each is at least $(\nu/(2M))r_*-o(1)$ when the tester copies the prefix. The actual observer's conditional debt vanishes along this sequence, since the initial observer debt bounds it times $s_t$; and $q_i=o(1)$. Thus it obeys by waiting at this row in the limit. Its negative pair payoff is tested, not prescribed.

The scan takes a bounded number of dates independent of the calendar length, since survival falls by a factor at most $1-r_*$ per scanned row and every scanned row has reach at least $\nu/(2M)$. This does not date the start of the scan. The two complementary face applications may choose different crossed pairs: one directed edge from each face does not by itself give both directions of the same pair. A single adverse joining reward does not provide a return or an equilibrium.

## Every materially reached suffix remains on the low axis

This removes the need to reproduce the initial pinned payoffs when comparing the original source with deletion of an entire prefix. Write $d_l$ for initial debt, $u_l(t),b_l(t)$ for conditional payoff and cap, and $s_t$ for prescribed survival. For either observer $l$, its conditional root cap is at least both the immediate Quit offer $Q_l(t)$ and the offer from waiting and optimizing in the next suffix. Splitting its prescribed mixture into those branches gives
$$
 \sum_t s_t q_l(t)\big(b_l(t)-Q_l(t)\big)\le d_l.
$$
This follows by telescoping the nonnegative action losses and inherited debts. Since a solitary quit pays zero, $\sum_t s_t q_l(t)|Q_l(t)|\le MJ$: against the actual rivals, multiplying by the owner's actual quit probability charges only joint first exits containing that owner.

At a cut let $c=\min(s_t u_a(t),s_t u_b(t))>0$. Follow until the first cut where at least one remaining assigned payoff falls below $c/2$; such a cut exists on a finite-support absorbing calendar, taking the post-absorption quantities as zero. On every row scanned both full conditional caps are at least $c/2$. Hence the total reached quit probability of either observer $l$ on these rows is at most $2(d_l+MJ)/c$. If $i$ is the observer whose remaining payoff falls, only its mate singleton and joint exits can make a positive prescribed contribution to the fall; own singleton pays zero and both debtor singletons pay negatively. Thus
$$
 c/2\le MJ+2M(\max(d_a,d_b)+MJ)/c .
$$
This is uniform in the cut. Also $s_t(b_l(t)-u_l(t))\le d_l$ by copying the entire prefix. Consequently along any profiles with $d_a,d_b,J\to0$ one has $\sup_t s_t[\min(b_a(t),b_b(t))]_+\to0$. No atom bound or spread-calendar comparison is used here.

Take now the actual sole-$k$ low-axis minimizing sequence above, with $b_k\to0$, $u_k\to-m$ and negligible prescribed joint mass; $m>0$ denotes its sole low minimum. For every sequence of cuts with $s_t$ bounded below, all three nondebtor suffix debts vanish in the limit. The bound just proved makes their limiting state satisfy the observer low constraint as well. Hence every such suffix has limiting debtor debt at least $m$. Equivalently the liminf inequality holds uniformly on cuts of reach at least any fixed $\eta>0$, by compactness of the conditional physical carrier.

There is a chronological price consequence without referring to the later best reply. Let $H$ be rival-only survival up to the cut, $s$ its prescribed joint survival, $U$ the unconditional prefix contribution to the prescribed payoff of $k$, and $V$ its unconditional passive prefix contribution when $k$ always waits. At each limiting materially reached cut, $u_k=U+s u_k^{\rm tail}$ and $b_k\ge V+H b_k^{\rm tail}$. Inserting $d_k^{\rm tail}\ge m$ gives
$$
 (s/H)V-U\le (1-s)m.
$$
On the original finite calendars put $z=s/H=\Pr(T_k\ge t)$. If the first rival date is $R<t$ with coalition $C$, subtracting the prescribed payoff from $zV$ gives exactly the negative expected value of
$$
 Z_k(C)\mathbf1_{\{R<T_k<t\}}
   + Z_k(C+k)\mathbf1_{\{R=T_k<t\}} .
$$
Here the first term refers to the owner's private planned date after an actual rival exit, and ties in the second term are prescribed. The linear bound holds in the limit at every cut of nonvanishing reach, not merely the previous negative-cap mark. The argument gives no lower estimate on these prefix losses that would violate the price for all W9 completions.

## A strict physical repair by increasing a solitary observer hazard

Use the same sole-$k$ low minimum of cost $m$, reached in the vanishing-$J$ branch with initial observer caps and payoffs zero, initial debtor cap $b_k=0$, and positive cap of its obedient mate $h$. Consider any materially reached date on actual approximants with a sole positive limiting hazard $0<q<1$ of an observer $l$; call the other observer $r$. Extract the row, pre-date and post-date value/cap pairs on one subsequence. Since survival through the row is positive the three outsider suffix debts vanish. Since $l$ mixes and its immediate Quit earns zero, $l$ has cap and assigned payoff zero before and after the row. Write $v_i,c_i$ for the post-date assigned values and caps. For $e\in\{h,r\}$ put $J_e=Z_e(el)$ and let $J_k=Z_k(kl)$.

The entire earlier prefix may now be discarded. Prepend only the date of $l$ over this specified post-date suffix, replacing $q$ by any $p\in[0,1]$. The new profile remains on the sole-$k$ low axis exactly when both of the following outsider guards hold:
$$
 (1-p)v_e+p(G_{el}-J_e)\ge0\qquad(e=h,r).
$$
Indeed $l$ is indifferent throughout and has root cap and assigned payoff zero, which alone suffices for the low condition. The other two outsiders wait, and their displayed Wait-minus-Quit comparisons use their true suffix caps $c_e=v_e$. At $p=1$ only the mover can see its tail under deviation, and its zero cap suffices. The fourth player's actual debt is
$$
 D(p)=\max\{p(J_k-G_{kl})-(1-p)v_k,\ (1-p)(c_k-v_k)\}.
$$
Thus $D(p)\ge m$ throughout the entire closed feasible interval at every such reached row. A candidate violating this inequality physically improves the global low minimum **without reproducing any earlier observer payoff pins**. The tail's own debtor debt is at least $m$ by the all-reached-cuts theorem. In particular if $J_h\le G_{hl}$ and $J_r\le G_{rl}$, then $p=1$ is feasible and $J_k-G_{kl}\ge m$. These last inequalities need no assumption about the length of the discarded prefix.

There is a direct strict improvement at an opening whose strict prefix has vanishing private exposure, provided its limiting pre-date pair equals the minimizing root pair. More generally the argument only requires that pre-date pair itself have the stated minimizing debt and cap pattern. The equality of pairs is an assumption here: even a nearly vacant previous date can introduce a zero quitting option when dropping it would expose a negative cap. At this opening $l$ is an observer and $r$ has root payoff zero, so $v_r=-qG_{rl}/(1-q)<0$. The guard for $r$ remains valid when $p$ increases slightly. If it originally binds, then $J_r=0$ and its Wait-minus-Quit slope is $G_{rl}-v_r>0$. If it is strict, continuity suffices. If $h$'s guard is also strict, increasing $p$ slightly preserves all three outsider obediences. When $J_k<0$, the immediate offer $qJ_k$ is strictly below the root debtor cap zero, and remains below the Wait offer for small changes. Thus $D(p)=(1-p)(c_k-v_k)$ there, strictly decreasing since $c_k-v_k\ge m>0$. This contradicts global minimality. Positive $J_k$ is already impossible at such an opening. Consequently either $J_k=0$ or the obedient mate has a genuine joining tie $qJ_h=b_h>0$ at that same row. This does not assert that the mate actually joins; it is the guard preventing the strict physical repair. Nor does vanishing prescribed joint mass alone place the minimizing pair at a solitary observer opening.

## Two consecutive physical dates in the negative-cap excursion

The earlier positive mate singleton and the subsequent crossed singleton can be located on **consecutive calendar dates**, without requiring a first atom in an abstract limit. Stay on the exceptional axis branch with $J\to0$ and use the original finite-support approximants. On a subsequence there is a fixed observer $i$ and a cut $t_0$ with $s_{t_0}[-b_i(t_0)]_+\ge\nu>0$. Write $l$ for its observer mate and $D_t=-s_tu_i(t)$. Then $D_{t_0}\ge\nu$ while $D$ at the initial date tends to zero. For any cut with $D_t\ge\nu/2$, the inherited debt comparison gives
$$
 -s_t b_i(t)\ge D_t-d_i^{\rm root}\ge\nu/2-o(1).
$$
Consequently $s_t$ is bounded below there and some rival hazard is bounded below, uniformly in the date. Conditional collision probability is at most $J/s_t$, so every other hazard vanishes uniformly on these rows. Any consecutive sequence of them has bounded length, since survival decreases by a fixed fraction per row.

Take the last cut $u<t_0$ with $D_u<\nu/2$. There are a bounded number of rows from $u$ through $t_0-1$: all after the first have $D_t\ge\nu/2$. The unnormalized increase of $D$ over this interval is precisely the prescribed revenue of $i$ on its exits. Since it exceeds $\nu/2$, a positive amount must be paid by singleton $l$ after subtracting at most $MJ$ in joint receipts. Thus some date $w$ of the interval has prescribed first-exit singleton $l$ of mass bounded below. Its limiting sole positive hazard is that of $l$. The earlier signed scan from $t_0$ reaches, within bounded time, a row with dominant crossed debtor and with all preceding scanned rows satisfying $-s_tb_i(t)\ge\nu/2$. In particular all rows from $w+1$ through that crossed row have material reach, strictly negative cap for $i$ with a uniform margin, and a rival hazard bounded below. After fixing the finite relative indices on a subsequence, every such row has exactly one positive limiting hazard, which is either $l$ or a crossed debtor. Consequently the **first** crossed debtor after $w$ has $l$ as the sole mover on its immediately preceding date. There is no intervening vacant date. Both prescribed singleton first exits have unconditional probability bounded below.

Let the crossed debtor be $j$. The $l$ hazard on the first date is proper because the second is materially reached. Its limiting full cap and payoff on both sides of the first row are zero: an obedient proper lone mover earns zero by quitting, and must also be indifferent to waiting through that row. Thus on the second row $l$ has exactly zero cap and payoff while $i$ has strictly negative cap and payoff. The second row's hazard $q_j$ is proper too, since the waiting observer $l$ would receive $G_{lj}<0$ at a sure singleton $j$. Its next assigned payoff and cap are $-q_jG_{lj}/(1-q_j)>0$. In particular the second row genuinely preserves positive reach. At that row an immediate Quit of $i$ has limiting offer $q_j Z_i(ij)<0$. These two actual singletons and the negative tested pair concern one pair of consecutive dates at one material excursion. They do not imply that $i$ joins or that the earlier portion of the calendar can be discarded without raising the cost above its minimum.

## A singleton-dependent upper bound on a diffuse precursor

At the same excluded-orientation axis source consider an actual diffuse initial interval of normalized joint exposure $t$, followed by arbitrary physical continuation. Assume vanishing prescribed joint mass in the limiting chronology, as above. The following bounds only rely on finite-deadline tests strictly inside the interval. The two observers have nonnegative payoffs there because they obey; at least one is zero at every cut by the all-reached-cuts result. Neither can become positive starting from their two zero values: on a positive component of one, it stays quiet, the other's zero drift forces both debtors quiet, and only the zero observer acts. In chronological time the positive one's equation would be $c'=c-G_{ab}$ (with the appropriate mate coefficient), which cannot start a positive component at zero. Thus throughout this interval both observers remain at zero.

Recall $p=1/T_k$, $L=L_k$, $y_*=P_h/(P_h+L_h)$, $U=-L+(L+P_k)y_*>0$, $C=U/[1-(1-y_*)p]$ and $m\le C-U$. Put
$$
 \theta_0=\frac{L-(C-U)}{L+U},\quad
 C_0=\frac{L}{1-p}\big(\theta_0^{-(1-p)}-1\big),\quad
 r_*=1-(1-y_*)p .
$$
The [strict orientation comparison](ASTRA_MATCHED_LOW_SET__TWO_OBEDIENT_OUTSIDERS_AT_A_CAP_CROSSING.md#an-excluded-orientation-on-every-hard-matched-face) gives $0<\theta_*<\theta_0<1$ and $C_0<C$. While the obedient mate $h$ has positive payoff it must be quiet, forcing the initial direction $r^k/T_k$. If its payoff hits zero it cannot depart positively again (on a positive component it solves $c'=c-P_h$). Its zero-payoff phase then has constant normalized control $y_*$. The singleton affine price $w=\mathbf1^\top G^{-1}$ gives $w_hu_h+w_ku_k=1$ at every interior cut. The constant $y_*$ calendar has $u_h=u_a=u_b=0$, hence $U=1/w_k$. Since $h$ starts positive and $u_k=-m$, on the first phase $u_k'=u_k+L$, giving $u_k=(L-m)e^s-L$ at elapsed exposure $s$. It reaches $U$ precisely at exposure $s_0=-\log\theta$ with $\theta=(L-m)/(L+U)\ge\theta_0$. It follows that the initial $r^k$ phase has length at most $-\log\theta_0$, including when the diffuse interval ends before the hit.

If a further $y_*$ segment of length $s$ is present, test debtor $k$ by waiting throughout both portions and quitting before the first subsequent atom. For deadlines strictly inside the second portion the offer is the negative passive integral on the first and the positive one on the second. Its upper bound is the root cap zero. Taking the limit from inside gives
$$
 C(1-e^{-r_*s})\le\frac{L}{1-p}(\theta^{-(1-p)}-1)\le C_0 .
$$
Thus the entire initial diffuse exposure is at most $-\log\theta_0-\log(1-C_0/C)/r_*$. The bound depends only on singleton magnitudes; no nonnegative cap is presumed immediately after the interval ends. It concerns a represented diffuse precursor and does not postulate a first atom for every compact limit.
