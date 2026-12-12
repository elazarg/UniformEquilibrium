# Four passive rewards of the same volunteer in a bounded box

Fix a hard singleton matrix, all signed own levels, all 28 strict joining increments, and the three other players' twelve higher passive rewards. An original uniform-equilibrium payoff exists outside one bounded box in the four remaining passive rewards of the volunteer in 48 residual words in each of W4 and W7, 384 in W9, and 96 in W10. The four rewards may vary simultaneously with arbitrary relative rates. More precisely the open region left by two explicit strategies is a bounded simplex, possibly empty. Its defining constants are independent of all four coordinates. The strategies give one original signed target for each game they solve, against full behavioral deviations.

Use the volunteer $A$, refuser $D$, and leaves $B,C$ of the [positive-tail proper-child theorem](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md#a-positive-tail-from-a-fully-proper-three-player-child). Choose any of the fully proper stationary children furnished there, with finite positive odds $x_B,x_C,x_D$ when $A$ waits. The choice depends only on the other three players' tables. Suppose also that the two leaves' response game on the sure-$A$ face admits a strictly proper Nash product. The refuser waits on this face since all its joining gains are negative. In the subcubes counted below, both leaves' strict gains change sign as the other leaf changes action. Each leaf's indifference determines the other's strictly proper probability. Call the two odds $b,c$. These depend only on four leaf increments in the presence of $A$.

For $T\subseteq\{B,C,D\}$ write $x_T=\prod_{j\in T}x_j$. Let $\mathcal T=\{BC,BD,CD,BCD\}$, $S=\sum_{T\ne\varnothing}x_T$, and set
$$
 L=b\,d_A(B)+c\,d_A(C)+bc\,d_A(BC),\qquad
 \ell_T=L-\max(0,d_A(T)),\quad
 H=S\sum_{T\ne\varnothing}d_A(T)x_T-\sum_{j=B,C,D}G_{Aj}x_j .
$$
The coordinates $Z_T=r_A(T)-r_A(A)$ are independent for $T\in\mathcal T$. The corresponding participant receipt changes with $Z_T$ to keep $d_A(T)=r_A(T+A)-r_A(T)$ fixed.

* At the sure-$A$ opening use the chosen leaf product. Conditional on all rivals initially waiting, after a refusal of $A$ prescribe every member of a chosen nonempty coalition $T$ of its rivals to quit on the second date. The best payoff from either action then is $r_A(A)+Z_T+\max(0,d_A(T))$, with $Z_{\{j\}}=G_{Aj}$ for a singleton. The sure opener's mean joining gain against the nonblank first-date outcomes, divided by the blank probability, equals $L$. It follows that $Z_T\le\ell_T$ suffices. Any one of the seven nonempty rival coalitions can be selected. Rival deviations on date one face the sure opener, so the Nash conditions of the chosen leaf product and the strict refusal by $D$ handle them. Honest play ends immediately, and every unilateral replacement ends within two dates. [General positive-blank punishment argument](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md)
* At the selected proper child keep $A$ quiet. Its exact wait-minus-quit inequality is $\sum_{T\in\mathcal T}x_T Z_T\ge H$. Every coefficient is strictly positive. Every single deletion leaves a proper rival, so the stationary comparisons give a signed uniform payoff by geometric absorption. [Three-player construction](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md#a-positive-tail-from-a-fully-proper-three-player-child)

Thus if some singleton obeys $G_{Aj}\le\ell_{\{j\}}$, the sure opening works for all four prices. The hostile-clock completion of that opening also works when $L\ge0$ since $A$ has a hostile singleton donor. Otherwise every failure must satisfy simultaneously
$$
  Z_T>\ell_T\quad(T\in\mathcal T),\qquad
  \sum_{T\in\mathcal T} x_T Z_T < H.
$$
The selected strategies cover all four-dimensional price space whenever $\sum_Tx_T\ell_T\ge H$, including equality. If that inequality fails, subject to the preceding sure-opening exceptions, setting all four prices a sufficiently small distance above their lower endpoints misses both specified inequalities. The open simplex is bounded in each coordinate by
$$
 Z_U<\frac{H-\sum_{T\ne U}x_T\ell_T}{x_U}.
$$
All sums in this last display and the corner test are over $\mathcal T$. The [one-price low-exterior theorem](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md) provides a further bound $Z_{BC}>P_{\rm low}$ on failure; its threshold depends on $G,d_A(BC)$ and row $D$ but on none of the four volunteer passive prices. One may replace $\ell_{BC}$ by $\max(\ell_{BC},P_{\rm low})$ in the box and corner tests when using all three strategies. Pointwise sharpness here concerns the displayed guards of the selected strategies. It makes no necessity claim about a game possessing a uniform payoff.

## Why the corner test does not settle a whole sign word

For every one of the counted patterns the candidate simplex can have interior even after using the stated low-exterior threshold. Hold the three child rows fixed. The leaf odds $b,c$ on the sure-$A$ face stay fixed. Choose $d_A(BC)$ sufficiently negative to make $L$ below zero and below every $G_{Aj}$, keeping the other volunteer signs as prescribed. Fix all the volunteer increments except $d_A(D)$ and let this last positive increment grow. The four lower bounds and the stated $P_{\rm low}$ remain fixed. A fixed volunteer passive vector strictly above these bounds can be used throughout. Each fully proper child is independent of $d_A(D)$, and its required $H$ now grows with slope $Sx_D>0$.

In fact this construction defeats the volunteer wait guard at every fully proper $BCD$ child at once. As in the cited child proof, the refuser equation uniquely selects the leaf radius $a(t)>0$ for every leaf proportion $t\in[0,1]$. The leaf whose doubleton has the required sign uniquely selects the refuser odds $y(t)>0$ for $0\le t<1$, tending to zero at 1. The other leaf's residual has strict opposite nonzero signs at 0 and 1. Hence its zeros form a compact subset of $(0,1)$; all fully proper children are exactly the selected profiles over these zeros. The continuous $Sx_D$ has a strictly positive minimum there and all other terms are bounded. The child guard consequently fails everywhere on that set for sufficiently large $d_A(D)$. This example concerns the specified strategies and leaves other equilibrium constructions open.

## Exact counts

The [census](../experiments/FIN4_FOUR_VOLUNTEER_PRICES.py) intersects the negative-leaf-pair core subcube with the proper-child signs and two leaf sign reversals conditional on $A$, filters the complete baseline and deduplicates all ordered cores within the printed singleton labelings. Run `python3 math/experiments/FIN4_FOUR_VOLUNTEER_PRICES.py` from the repository root.

| Singleton class | Ordered $(A,D)$ | Distinct residual words | Example in printed labels |
|---|---|---:|---:|
| W4 | $(0,3)$ | 48 | 153422602 |
| W7 | $(1,3)$ | 48 | 101589777 |
| W9 | $(0,3),(3,0),(1,2),(2,1)$ | 96 each, 384 total | 157745481, 4363495, 100802441, 12849658 |
| W10 | $(2,1)$ | 96 | 12849658 |

These are conditional payoff regions in residual words. The stationary child and the two-date sure strategy are ordinary mathematical arguments. The enumeration is an exact finite Python check.
