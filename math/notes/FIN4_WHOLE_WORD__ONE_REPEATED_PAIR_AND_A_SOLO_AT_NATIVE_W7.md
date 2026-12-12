# One repeated pair and a solo solve the native W7 four-price family

Repeat three dates in the original W7 game. Players $A,D$ mix on each of the first two dates. Player $B$ alone mixes on the third. Player $C$ always waits. This yields a signed uniform-equilibrium payoff with **all four higher passive prices of $A$ and all four of $D$ arbitrary together**. In fact 14 of the 16 higher passive coordinates, or 31 of the 44 independent raw higher receipts, can be arbitrary at the reference values of the remaining coordinates. The observer's native price is $Z_C(AD)=-35$. This includes both $Z_A(BD)=55$ and $Z_A(BD)=2$ at the [W7 table where all stationary and all sure-opening profiles have a positive regret gap](FIN4_WHOLE_WORD__A_W7_INTERIOR_TABLE_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md). Any signed own levels are allowed for the positive construction. The two exclusions use the stated games with own levels one.

Take the role order $(B,A,D,C)=(0,1,2,3)$. The benchmark joining word is 237198881 in these roles and 241050385 in the printed W7 indexing, related by $(0,1,3,2)$. The source game, all original receipts and their centering convention are in the linked note. The previous [modified-observer four-price family](FIN4_ORIGINAL_SOURCE__ALL_FOUR_VOLUNTEER_PRICES_VIA_A_PERIOD_TWO_SWITCH.md) uses a proper three-player stationary child, a sure opening and a switched two-date profile; it covers four volunteer prices at $Z_C(AD)\ge120$. The earlier [two-date native profile](FIN4_POSITIVE_SWITCH__A_TWO_DATE_EQUILIBRIUM_INSIDE_THE_W7_FOUR_PRICE_BOX.md) permits 27 unrestricted higher receipts. The [three-date construction across fourteen other singleton classes](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) uses one pair and two solo dates. Here the same pair acts twice and the remaining date has one active player.

## The actual hazards and comparison equations

Denote the $A,D$ probabilities at dates I and II by $(p,u),(p',u')$. Write $q$ for $B$'s probability at III. Payoffs below are centered at the recipient's own singleton. When proper $A$ faces only $D$ its forced Quit offer is 5 times the rival's hazard; proper $D$ facing $A$ receives $-17$ times that hazard. If an owner faces a single rival with hazard $h$, singleton comparison $G$ and joining increment $d$, exact indifference gives the next value $dh/(1-h)$. Consequently the four required equations at the two paired dates are
$$
 5u'=2u/(1-u),\qquad -17p'=-20p/(1-p),
$$
$$
 -q+5u(1-q)=2u'/(1-u'),\qquad
 -2q-17p(1-q)=-20p'/(1-p').
$$
The last two left sides are the truthful waiting values at III, including the return to I.

Use $p$ as parameter. The first, second and fourth equations imply
$$
 p'=\frac{20p}{17(1-p)},\qquad
 q=\frac{p(111+629p)}{(17-37p)(2-17p)}.
$$
For $B$ to mix on its solo date, its forced value and the value on returning to I must both be zero. Its unconditional passive contribution at a paired date is $P_B(t,h)=-2t+3h+2th$. Substituting the two first-date indifferences in its contact equation gives
$$
 P_B(p,u)+(1-p)(1-u)P_B(p',u')=[(357+348p)u-370p]/85=0 .
$$
Thus $u=370p/(357+348p)$ and $u'=740p/(1785-110p)$. On substituting these rational functions, the remaining date-II $A$ equation after multiplication by $1-u'$ has residual
$$
 \frac{259p(106488p^3-334338p^2+1452157p-18207)}
 {3(17p-2)(22p-357)(37p-17)(116p+119)} .
$$
Its denominator is nonzero throughout $[12574,12575]/10^6$. All five hazards are strictly proper on that interval. The [exact checker](../experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py) verifies opposite signs at the two rational endpoints for the cubic by outward-rounded integer intervals. The intermediate value theorem selects one root. The approximate probabilities in date order are $(0.01257416,0.01287424)$, $(0.01498151,0.00521686)$ and $0.05062403$.

The seven quiet comparisons are $B,C$ at I and II and $A,D,C$ at III. At the selected root the candidate values for $(B,A,D)$ are
$$
 (0,5u,-17p),\qquad(P_B(p',u'),5u',-17p'),\qquad
 (0,-q+5u(1-q),-2q-17p(1-q)).
$$
For $C$ at date $t$, write $N_t$ for its unconditional centered passive contribution and $H_t$ for its rival-blank probability. Its waiting value is
$$
 (N_t+H_t N_{t+1}+H_t H_{t+1}N_{t+2})/(1-H_tH_{t+1}H_{t+2}).
$$
The checker evaluates the raw one-stage Quit offer in every quiet row, as well as its continue value from these formulas, and verifies that each of the seven differences exceeds $1/100$ over the entire bracket. For $B$'s two quiet guards the continuation value formulas are used only at a scalar root. The strict enclosure on the larger bracket is a sufficient check.

Every single deviation leaves at least one proper rival in each three-date block. Iterating Bellman comparisons and a uniform geometric survival bound therefore controls every behavioral replacement, including never quitting. The terminal target is the vector of the date-I values shifted by the signed own singleton levels. For this game the difference between terminal and long finite average payoffs is uniformly $O(1/n)$ because the expected time to absorption is bounded under every single replacement. The same physical profile and fixed target work at every sufficiently long horizon for each accuracy.

## Which rewards and signs the construction reaches

Under unilateral replacement by $i$, a possible nonempty exit is a subset of $AD+i$ or $B+i$. Every such coalition is attainable at one of these dates. In actual bit masks the four reachable higher-reward lists are

| Recipient | Reachable masks with at least two members |
|---|---|
| $B$ | 3, 5, 6, 7 |
| $A$ | 3, 6 |
| $D$ | 5, 6 |
| $C$ | 6, 9, 10, 12, 14 |

The other 31 raw higher entries can be set arbitrarily after selecting the hazards. In centered passive-and-increment coordinates the only two reachable higher passive entries are $Z_B(AD)$ and $Z_C(AD)$. Thus all 14 others may be varied simultaneously at fixed joining increments. This includes both $Z_A(BD)$ and its matched participant receipt as well as every higher price involving $C$ in any of the three active owners' rows. The exact fixed-receipt construction leaves 17 of 28 joining signs free. It intersects 50,768 baseline-residual words among the $2^{17}=131,072$ possible sign completions in these fixed roles. These are intersections of a payoff family, not whole-word closures. The [checker](../experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py) performs the complete baseline test and verifies the lists. Run `python3 math/experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py`.

The same argument persists on an open neighborhood in the 12 centered singleton comparisons and 13 reachable higher receipts, followed by the 31 independent arbitrary raw higher receipts and arbitrary signed own levels. For either paired owner let $J$ be its centered joining reward at $AD$, $d$ the increment over its mate's singleton, $G_B$ its outsider singleton comparison, and $h,h'$ the two hazards of its mate. Its two contact equations become
$$
 h'=\frac{d}{J}\frac{h}{1-h},\qquad
 qG_B+(1-q)Jh=\frac{d h'}{1-h'} .
$$
In row $D$ these solve smoothly for $p'$ and then $q$ as functions of $p$: the source denominators include $J=-17$ and $G_B-Jp=-2+17p$, both bounded away from zero throughout the fixed interval. In row $A$ the selected quadratic root and its $u'$ continue since the two roots are separated and the selected one is strictly proper throughout the interval. The $B$ functional still has opposite endpoint signs. The seven strict bounds persist on a common neighborhood by compactness. No uniqueness of its scalar root is required. The unreachable entries never enter these neighborhood estimates.

## One-sided guards increase the payoff family to 5,774,280 residual word intersections

At fixed singletons, the five active contacts use only three higher raw receipts: $A,D$'s participation rewards at $AD$ and $B$'s passive receipt there. The other ten reachable higher receipts appear only in quiet guards. This gives a further construction in which 37 of 44 higher raw entries can be chosen freely, before selecting four one-sided entries to meet the seven quiet guards. The three equality entries can stay fixed at the displayed source or vary in the neighborhood just described.

On date III, the conditions for $A,D$ are, respectively,
$$
 d_A(B)\le (1-q)5u/q,\qquad
 d_D(B)\le -(1-q)17p/q .
$$
These upper bounds have strict opposite signs. For $B$'s two quiet dates $t$ denote the probabilities of the three nonblank rival coalitions by $m_t(T)$, $T=A,D,AD$, and their blank probability by $H_t$. Its condition is
$$
 \sum_T m_t(T)d_B(T)\le H_t V_B^{t+1}.
$$
All six coefficients are positive and both continuation values are independent of these three increments. Choose two of these participation receipts arbitrarily and then choose the one remaining participation receipt sufficiently low to meet both inequalities. Any of the three may be the last choice.

For $C$, choose the joining increments against $A,D,AD,B$ arbitrarily. Increasing $Z_C(AD)$ while preserving its joining increment at $AD$ increases its future waiting value at every phase by a positive multiple of that increase: reaching one of the paired dates and seeing both members stop always has positive probability. At each quiet comparison the extra current passive and Quit contributions cancel. The rival-blank probability is positive on every date, so all three quiet margins eventually become positive for every fixed choice of the four increments. In raw coordinates one may instead choose the four reached participation receipts of $C$ first and raise its single reached passive receipt; the continuing values still strictly increase and the immediate Quit offers then stay fixed. All other passive and participant entries of $C$ are unreachable. Thus 31 unreachable plus 2 reachable $B$ entries and 4 reachable $C$ entries are unrestricted in advance. Seven scalar conditions remain: three fixed equality entries and four one-sided choices, made after the free ones.

In particular every joining word with
$$
 d_A(D)>0,\qquad d_D(A)<0,\qquad d_D(B)<0,\qquad
 \min(d_B(A),d_B(D),d_B(AD))<0
$$
has an original-data equilibrium subfamily at the printed singleton matrix. Use the first two joining increments of the calibrated contacts, a sufficiently negative $d_D(B)$, a sufficiently small positive or any negative $d_A(B)$ as its prescribed sign requires, and choose a prescribed negative $B$ entry last. The $C$ argument with its joining increments chosen first retains all of their prescribed signs. The exact count before filtering is $7\cdot 2^{22}=29,360,128$. The [checker](../experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py) gives 5,774,280 distinct residual words at these fixed roles, including the previous 50,768. The seven disjoint contributions in lexicographic order of the three $B$ signs are 646,240, 576,670, 642,448, 572,614, 1,178,424, 995,552 and 1,162,332. These counts certify the availability of a payoff region in each word, conditional on the required magnitudes and prices. The W7 whole-word score consequently stays unchanged.

## Checked benchmark and exact free-coordinate family

The experimental Lean module [NativeW7RepeatedPair](../../Experiments/Quitting/NativeW7RepeatedPair.lean) derives the period-three Bellman cycle in `GameTheory.NativeW7RepeatedPair.nashBellmanCycle_of_contact` and compiles it to the original fixed game-semantic uniform payoff in `GameTheory.NativeW7RepeatedPair.exists_repeatedPairSolo_uniformPayoff`. The specialization is `GameTheory.NativeW7RepeatedPair.benchmark_has_uniformPayoff`. This checked family allows the 31 unreachable raw higher receipts and arbitrary signed own singleton levels. The broader one-sided construction, the open neighborhood, the joining-word counts and the obstructions are ordinary mathematics. The named target passed a silent single-threaded build. Separate axiom queries for the three named declarations listed only `propext`, `Classical.choice` and `Quot.sound`.
