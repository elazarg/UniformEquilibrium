# Every supporting W19 minimum on the 0–2 face has a joint opening

Suppose strict canonical W19 fails. On the compact native four-finite payoff/cap carrier $K$, impose exact obedience of 1 and 3 and minimize $\lambda_0 d_0+\lambda_2 d_2$ for any positive prices $\lambda_0,\lambda_2$. Call the minimum $L>0$. Every minimizing law limit has a jointly active incoming date: on actual approximants the previous private exposure vanishes and the unconditional probability of simultaneous first exit there is bounded below. No derivative of the radial value is assumed. The result covers all physical minimizers of a linear support price, without convexifying the carrier. At the special openings where neither obedient observer acts, the two debtor rewards obey an explicit strict price test.

## Positivity and the strict cost of a solo clock

Every minimizer is strongly Pareto efficient, since both allowed debts have positive prices. It is therefore a radial minimizer for its exact debt support by [one-head proportional repair](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md). Its payoffs are nonnegative by pricing a head at $u+t(b-u)$ for $0<t<1$ and excluding a nonblank reduction of every positive debt. When exactly one debtor is positive this is a sole-axis minimum: all four payoffs there are strictly positive by the [sole-0 theorem](ASTRA_INCOMING_POLES__A_JOINT_INITIAL_DATE_AT_THE_ZERO_AND_THREE_DEBT_FACES.md) and the [sole-2 theorem](ASTRA_RESELECTION__INCOMING_JOINT_ROW_AT_THE_SOLE_DEBT_MINIMUM.md).

If both debts are positive, the two obedient outsider caps are strictly positive. Any nonempty zero subset of observers $\{1,3\}$ admits a zero-cap solo donor with every other zero receiving a nonnegative singleton, since $G_{13},G_{31}>0$. A small diffuse pulse of that donor preserves outsider obedience, leaves positive caps positive, and scales both positive debts down, impossible. The debtor caps are positive since their payoffs are nonnegative. A small solo-$j$ head now induces debts $(1-t)d_i+t b_j\mathbf1_{i=j}$ for $j=0,2$, since the unchanged positive caps strictly prefer waiting at a small head. It preserves outsider obedience. Hence $\lambda_j b_j\ge L$ for both debtors; in particular $b_j\ge L/\lambda_j>d_j$ when both debts are positive. This proves strict positivity of all four assigned payoffs at every minimizer.

In fact at **every** minimizer
$$
                        \lambda_j b_j>L\qquad (j=0,2).             \tag{1}
$$
Suppose equality held. Increase the total mass of a diffuse solo-$j$ pulse until the first rival cap reaches zero. There is a negative singleton in each donor column, and all starting caps are positive, so the first hit occurs at a pulse mass strictly between zero and one. Up to and including that hit every rival cap is $(1-t)b_i+tG_{ij}$, since preemption pays at most the maximum of zero and this waiting value in the diffuse limit. The mover retains cap $b_j$ and scales its assigned payoff by $1-t$. The linear cost stays exactly $(1-t)L+t\lambda_j b_j=L$, and both outsiders still obey. The hit would be another global minimizer on this face with a zero cap, contradicting positivity. This uses a physical diffuse prefix and remains valid when the zero belongs to the other debtor. The payoff margins and both margins in (1) are uniform on the compact minimizing fiber at fixed prices.

## Small initial exposure cannot persist

Take finite-support approximants to a minimizing pair. Normalize a fixed reward bound to $M\ge1$. For a prefix cut write $p_i$ for the private probability of stopping before it, $P=\sum_i p_i$, and $\alpha=\prod_i(1-p_i)$. For all $P\le\delta$ with small fixed $\delta$, the conditional suffix payoffs differ from the original ones by at most $2MP$. Thus all are uniformly positive. Every early deadline has offer at most $MP$ because the own singleton pays zero, whereas waiting to the cut and copying the positive suffix has an offer bounded away from zero. In particular all full caps come from waiting through. Their difference from the respective suffix caps is $O(MP)$ uniformly.

For clarity the needed toll inequality on these calendars is
$$
 d_i^{\rm root}\ge\alpha d_i^{\rm tail}+p_i(b_i^{\rm root}-O(MP)).
$$
Indeed the assigned early part, conditioned on owner $i$'s early flag, is an average of early deadline offers bounded by $MP$. On its late flag the law is exactly the conditional suffix for $i$; its full shortfall relative to the cap is at least the rival survival probability times the suffix debt, by waiting through and optimizing there. Averaging gives the displayed inequality. The same copying comparison alone always gives $d_i^{\rm root}\ge\alpha d_i^{\rm tail}$. Consequently the two outsiders have vanishing early mass on such cuts, and their suffix debts vanish in the limit.

If $P$ had a positive limit on a sequence of such cuts, extract the suffix pair, which belongs to the same face and has weighted debt at least $L$. Sum the toll on the debtors and use $1-\alpha\le P$. In the limit their early masses sum to $P$, and each coefficient $\lambda_i b_i^{\rm root}$ exceeds $L$ by the uniform margin (1). Choose $\delta$ small enough that the toll error times either price is smaller than half that margin. The resulting lower bound exceeds $\alpha L+PL\ge L$, impossible. Thus the strict prefix of the first date whose inclusive private exposure reaches $\delta$ has vanishing mass. The positive margin against early tests shows the pre-date limiting payoff/cap pair is the initial minimizing pair itself.

## Why the opening must be joint

Extract limiting hazards on this date. At least one is positive. A sole positive hazard of an obedient owner cannot occur: its immediate Quit offer would tend to zero while its full cap stays positive, creating positive regret. A sole debtor $j$ with hazard $q>0$ would have $q<1$ since its positive assigned payoff precludes sure solo quitting. On the surviving suffix the observers still obey. Its debt at the other debtor $k$ satisfies $d_k^{\rm root}\ge(1-q)d_k^{\rm tail}$. The moving debtor has $b_j^{\rm tail}=b_j^{\rm root}>0$ because skipping the row can attain that cap and immediate solo Quit pays zero, and
$$
 d_j^{\rm root}=(1-q)d_j^{\rm tail}+q b_j^{\rm root}.
$$
Thus the actual suffix has weighted cost at most $(L-q\lambda_j b_j^{\rm root})/(1-q)<L$, by (1), a contradiction. This deletes the entire row; even a negative post-row cap of a rival creates no extra early test on the suffix. Two positive hazards imply positive simultaneous first-exit probability on the original approximants. Compactness gives a uniform positive lower bound for this threshold date at fixed prices, since otherwise a countersequence would give a limiting row with at most one positive hazard.

Whenever an obedient observer participates, its positive cap must be attained by its immediate Quit offer. Therefore some nonsingleton coalition actually occurring on the row pays a positive participating reward to that observer. Suppose instead that only 0 and 2 act, with limiting hazards $q_0,q_2>0$, and write $J_i=Z_i(\{0,2\})$. Its immediate offer for debtor $i$ is $Q_i=q_kJ_i$ with $k$ the other debtor. Its local regret at tail caps is at least $q_i(b_i-Q_i)$, where $b_i$ denotes its **root** cap. Add the inherited debt scaled by $\alpha=(1-q_0)(1-q_2)$. When $\alpha>0$ the actual suffix belongs to the same face so its weighted debt is at least $L$. When $\alpha=0$ no inherited term is needed. Thus
$$
 \lambda_0J_0+\lambda_2J_2
 \ \ge L+\frac{\sum_{i=0,2}q_i(\lambda_i b_i-L)}{q_0q_2}>L .
$$
In particular if the two-debtor pair reward fails this price test, an obedient observer must participate in the actual joint opening.

The scalar support value $L$ is concave and continuous in the two prices as an infimum of uniformly bounded linear functions on this compact face. Approaching strictly positive limiting prices preserves minimizers under subsequence extraction; this includes a price with several distinct minimizing laws or debt allocations. All states in such a fiber obey the same incoming-row conclusion. Neither this selection nor the [bridge through a compulsory 0–2 row](ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS.md) identifies their actual incoming dates. A joint mixed row on one supporting calendar can still have a different post-row law and different incentives from those on another. The argument does not settle arbitrary W19 higher rewards.
