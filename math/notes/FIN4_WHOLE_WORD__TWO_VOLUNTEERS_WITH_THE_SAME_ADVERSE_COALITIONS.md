# Two volunteers with the same adverse coalitions

In each hard singleton class, 173,208 strict words outside the 212,901,168-word baseline admit the following comparison. It gives an original signed uniform-equilibrium payoff on a positive fraction of each word at every singleton matrix and every choice of the higher passive receipts. None of the 173,208 words belongs to the 79,872-word three-ratio family or the six-word 197577 orbit. The chart computation below measures the stated inequality and its overlap across eligible pairs.

## The comparison

Choose players $i,j$. Require that every nonempty rival set omitting the mate has a positive joining increment in each volunteer's row. For each of the four physical coalitions $S$ containing both, the quantities $d_i(S-i)$ and $d_j(S-j)$ have the same sign. Let $N$ be the subset with negative sign, $P$ the subset with positive sign. Consider $1\le |N|\le3$. Define $r_S=|d_i(S-i)|/|d_j(S-j)|$.

If $\max_{S\in N}r_S\le\min_{S\in P}r_S$, choose $\lambda$ between the two sides. At all four shared corners $d_i(S-i)\ge\lambda d_j(S-j)$. Prescribe $i$ sure and any Nash product of the three rivals on its face. If $j$ quits with positive probability, its expected joining increment is nonnegative. By independence, this expectation uses the very same outsider product as $i$ faces conditional on $j$ quitting. The pointwise inequality therefore gives nonnegative conditional mean for $i$. If $j$ waits, every nonempty comparison for $i$ is positive. Empty rival outcomes contribute zero under the hostile-clock refusal bound. Thus the prescribed product gives a fixed original uniform payoff. If $\max_{S\in P}r_S\le\min_{S\in N}r_S$, apply the same argument with the owners interchanged. Either inequality includes its weak boundary. [Original signed refusal and uniform-horizon argument](CODEX_ROOT__A_SWITCH_BETWEEN_A_SQUARE_AND_A_SURE_FACE.md#the-two-thresholds)

The four ratios use eight independent magnitude coordinates in the ledger chart. They are iid and atomless. Exactly $2/\binom{4}{|N|}$ of the orderings separate the two sets. For one or three adverse corners this is $1/2$, and for two it is $1/3$.

## Disjoint counts

The second column counts words in one hard singleton class. A tuple with two entries indicates **two disjoint volunteer pairs**, each evaluated on its own pair of recipient rows. In those cases the two ratio predicates use disjoint sets of magnitude coordinates and are independent. The third column gives the exact chart fraction of their union.

| Adverse counts of eligible pairs | Residual words | Chart fraction |
| --- | ---: | ---: |
| 1 | 66,804 | $1/2$ |
| 2 | 81,048 | $1/3$ |
| 3 | 25,332 | $1/2$ |
| 1 and 2 | 6 | $2/3$ |
| 1 and 3 | 6 | $3/4$ |
| 2 and 2 | 6 | $5/9$ |
| 2 and 3 | 6 | $2/3$ |

There are 66,816 words having at least one eligible pair with a single adverse corner. No word has two eligible pairs of that particular type. Every listed word admits a simultaneous failure of all the ratio predicates by the displayed fractions. All 173,208 admit a sure opening at equal joining magnitudes since equal ratios satisfy both weak orders. Among them 131,964 pass the existing universal large-scale degree test in every hard singleton column. Its sufficiently large common scale may depend on the fixed direction, singleton matrix and higher passive table. [Direction theorem](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md)

## A small-scale conclusion without constraints on the outsider rows

On **16,704** of the residual words there is an eligible pair whose only adverse physical coalition is the pair itself. For every such word, every fixed hard singleton table and every direction, all sufficiently small common row factors yield a uniform payoff, uniformly over the choice of higher passive receipts. Of the 16,704 words, 7,728 also pass the universal large-scale degree test.

To see this, prescribe both volunteers sure and examine the two outsiders' binary game. Its pure-action response edges are strict. If it has any pure equilibrium at which an outsider quits, both volunteers gain by joining and the opening works at all scales. If it has several equilibria, it has two distinct pure equilibria, so at least one has a nonempty outsider coalition. Indeed an interior equilibrium of a strict binary two-player game requires both players' best actions to switch with the rival's action. Their response cycle then gives either two pure equilibria or none, with exactly one solution of the two linear indifferences in either case. A game with a dominant action for one player has a unique pure equilibrium. It remains to consider a unique outsider equilibrium $z_*$. If both volunteers are willing to quit there, the result again holds at all scales. Otherwise select $j$ strictly preferring withdrawal and call its mate $i$.

Now prescribe only $i$ sure and use any three-rival Nash product. At any such product where $j$ waits surely, all $i$'s nonempty comparisons are favorable, yielding the all-scale sure opening with the hostile clock. Player $j$ cannot quit surely, since this would force $z_*$ for the outsiders and $j$ strictly prefers waiting there. Thus $j$ mixes properly whenever the prior branches do not apply. Its indifference requires both outsiders to wait together with positive probability: its only adverse coalition is $i$ alone. Since $j$ can also wait, the three-rival product has positive blank probability $p$.

Set $L=\sum_{T\ne\varnothing}\Pr(T)d_i(T)/p$ under that product and choose a hostile rival $k$ with $G_{ik}<0$. When the first date is blank let $k$ quit surely at date two. Then $i$'s best centered reward conditional on that blank is $G_{ik}+K_i\max(0,d_i(k))$ where $K_i$ multiplies its joining row. Its nonblank gain from the prescribed sure action divided by $p$ is $K_i L$. Hence the fixed product gives an original uniform payoff whenever $K_i[\max(0,d_i(k))-L]\le-G_{ik}$. This includes a positive interval and places no restriction on the other three row factors. The row scalings preserve all rival Nash conditions. The statement applies to the twelve-word orbit where the outsiders play matching pennies at the two-volunteer endpoint and also to the other outsider orientations counted here. [Example and signed finite-horizon details](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#an-all-scale-comparison-and-a-bounded-scale-interval-in-twelve-words)

## All four double-pair orbits have completions requiring a nonsure opening

The 24 double-pair words form four orbits with representatives 61845503, 61582335, 61845494 and 61582326 in table order. Despite two independent positive constructions, each admits an integer joining direction on which every sure opening fails at large common scales, for each fixed singleton table and fixed higher passive receipts. The exact four-face check uses the same scaled-increment refusal theorem as the sparse adverse-corner family. All 24 are disjoint from the earlier obstruction union of 3,658,687, since they pass the old rival/owner, hexagon and ratio screens and admit a sure opening at equal magnitudes. They are also disjoint from all 1,404 words checked in the sparse adverse-corner families. Together with the 1,116 additional words in that calculation they give **3,659,827** distinct sure-opening obstructions per column, leaving **51,874,461** of the 55,534,288 baseline-residual words outside this obstruction union. This leaves the whole-word UE count unchanged. [Previous 1,116-word addition and proof of the obstruction](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md)

Run `python3 math/experiments/FIN4_VOLUNTEER_RATIO_ORDERS.py` from the repository root. The [checker](../experiments/FIN4_VOLUNTEER_RATIO_ORDERS.py) constructs the sign families from all six volunteer pairs, removes every baseline event, checks both earlier ratio families, all multiplicities and the four new obstruction directions. These game-level results and counts are ordinary mathematics and exact computation.

## A physical solo on two of the obstructed W14 directions

In W14 in the displayed labeling of words 61845494 and 61582326, take volunteer 0 as a sole donor. Player 1 has $G_{10}<0$ and $D_{10}<0$. Players 2 and 3 have $G_{i0}>0$ and $D_{i0}>0$. For any directions in either word, whenever
$$
 \frac{|G_{10}|}{|D_{10}|}\le \min\left(\frac{G_{20}}{D_{20}},\frac{G_{30}}{D_{30}}\right),
$$
a uniform payoff exists at every common positive scale and every choice of all higher passive receipts. Indeed let $w$ be any point in that interval and use actual solo odds $w/K$. Each quiet comparison is $G_{i0}\ge wD_{i0}$. A finite hostile-clock completion protects the owner and yields its original singleton reward vector as the fixed target. The same proof can instead test the analogous interval at donor 1. [Signed solo proof](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#the-additional-alternative)

At the printed W14 singleton calibration, the actual obstructing direction of 61845494 has the full interval $[1/1310720,1/241664]$. The direction of 61582326 has $[1/5668864,1/352256]$. Thus each indicated ray admits a nonsure solo completion under arbitrary passive rewards at every positive scale, including the large-scale games on which every sure opening fails. These intervals concern the stated directions and do not close the two whole words.
