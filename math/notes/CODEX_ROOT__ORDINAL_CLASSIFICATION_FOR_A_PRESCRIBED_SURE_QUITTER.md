# Ordinal classification for a prescribed sure quitter

Fix a hard four-player singleton table, a strict word of the 28 joining comparisons, and one designated sure quitter $h$. Every completion in this word admits an opening with $h$ sure, using a hostile clock after a sole-quitter refusal when necessary, exactly under the following finite condition. Consider the cube of actions of the three rivals when $h$ quits. Call a corner safe when $h$ weakly prefers joining to receiving the passive payoff there. Include the corner with no rival quitter as safe. Retain the three rivals' twelve directed edges.

* All eight corners are safe; or
* there is a safe pure sink of the rival cube, a safe closed square of the rival cube, or two directed squares sharing an edge whose union is safe and closed in the rival cube.

For the sufficient direction use a mixed Nash equilibrium of the entire rival cube, a pure sink, a mixed Nash equilibrium in the closed square, or the common-edge threshold comparison, respectively. The only missing physical comparison concerns a blank after $h$ refuses. The hostile-rival clock bounds its original refusal payoff there by its own singleton plus an error tending to zero. Thus a fixed target is obtained for any signed own levels. All four sufficient conditions are instances of the existing sink, closed-face and fan results. The converse supplies a completion at the fixed singleton data where no opening with $h$ sure works even with arbitrary behavior after a blank. The construction can depend on $h$.

## All safe supports inside the cube

Choose an adverse corner and flip binary coordinates so that it is $111$. All cube coordinates in the remaining calculation refer to these labels. An independent product avoiding every adverse corner has at least one coordinate fixed at zero. If it is a rival Nash equilibrium, then it is either pure or has two mixers, since exactly one mixer would face a strict edge. Therefore the only mixed supports to test are the at most three full square faces opposite $111$ that consist entirely of safe corners.

Let $e_k(S)$ be the nonzero gain to rival $k$ for action 1 instead of 0 given that the other rivals with action 1 are precisely $S$. Write $s_k(S)$ for its sign. For fixed rival $k$ at zero let $i,j$ be the other rivals. On this face a two-mixer equilibrium requires both $s_i(0)=-s_i(j)$ and $s_j(0)=-s_j(i)$, writing $0$ here for the empty set. Indifference of $j$ gives the odds of $i$ acting, $|e_j(0)/e_j(i)|$, and similarly with $i,j$ interchanged. Put $r_{ki}=|e_k(i)/e_k(0)|$ and $t_{kj}=r_{ki}/r_{ji}$. Three positive ratios are free and $t_{jk}=1/t_{kj}$: each $r$ occurs in just one unordered pair's ratio. Dividing by the probability that both mixers choose zero and by $|e_k(0)|$, the gain to $k$ from switching has sign equal to the sign of
$$
 s_k(0)+s_k(i)t_{kj}+s_k(j)t_{ki}
 + e_k(ij)\, |e_j(0)e_i(0)|/|e_k(0)e_j(i)e_i(j)|.
$$
The last magnitude is independent of the three ratios and of all other faces' tests. If $s_k(ij)>0$, take that magnitude large. If $s_k(ij)<0$, a strictly positive sum of the first three terms suffices, by taking that magnitude small.

The exact exhaustion below either supplies a safe pure sink, safe closed square or safe closed fan, or gives three ratios making those first three terms strictly positive on every face with a negative final term that admits the two mixers. The five rational choices $1/100,1/2,1,2,100$ per ratio suffice. Each finite comparison multiplies by positive integer denominators before testing. Thus on the last branch one can choose a single rival payoff cube for which every equilibrium assigns positive probability to an adverse corner. The twelve differences on that cube are independently realizable: their physical toggle endpoints are disjoint within each recipient row, and their passive endpoint can be kept fixed whenever it is a singleton.

| Cases with the chosen corner adverse | Safe pure | Additional safe square | Additional safe fan | Adverse mass forced |
|---|---:|---:|---:|---:|
| Other seven safe | 2,855 | 96 | 12 | 1,133 |
| All 128 choices for other seven | 205,432 | 768 | 24 | 318,064 |

The counts enumerate oriented three-cubes with a distinguished excluded corner and specified safety mask, including masks that do not arise from a particular choice of the physical no-rival corner. They do not count four-player joining words.

## Turning forced adverse mass into a physical refusal

The rival equilibrium set on the sure face is compact. Its total adverse-corner probability thus has a strictly positive minimum. Keep the entire rival rows and the designated owner's passive receipts fixed. At each adverse physical coalition set the owner's gain from joining to $-T$, and keep its other receipts fixed. No adverse coalition is the physical empty set. This preserves the strict word and singleton table. If $h$ opens by quitting surely, its payoff tends to minus infinity uniformly over all rival equilibria. The deviation which waits forever has payoff bounded below by the minimum of zero and the owner's passive receipts. For sufficiently large finite $T$ every sure-$h$ opening fails. The same completed game excludes sequences of vanishing regret with $h$'s first hazard tending to one: compactness gives a rival equilibrium at the limit, and the preceding strict margin persists. In particular a uniform lower bound on first-date regret can be chosen for this class of profiles when assessed in terminal payoffs.

A failure of this criterion for all four designated owners supplies four possibly different completions. Whether some sure owner can always be selected as a function of all the magnitudes is a distinct question. On the terminal hexagon a separate construction excludes all four owners on one completion.

Reproduce the exact finite classification with `python3 math/experiments/FIN4_SURE_FACE_ADVERSE_CORNER.py`. [Classifier](../experiments/FIN4_SURE_FACE_ADVERSE_CORNER.py) · [Common-edge selection and punishment](ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE.md) · [Simultaneous hexagon exclusion](CODEX_ROOT__SURE_OPENING_OBSTRUCTIONS_ON_THE_TERMINAL_HEXAGON.md)
