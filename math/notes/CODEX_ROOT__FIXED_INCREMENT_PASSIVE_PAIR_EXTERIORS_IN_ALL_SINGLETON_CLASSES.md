# Fixed-increment passive pair exteriors in all singleton classes

At every hard singleton magnitude in every W class, one or two specified passive pair receipts have a negative exterior yielding an original stationary uniform payoff. Each receipt may move together with the corresponding participating triple receipt, preserving the joining word exactly. A whole outsider row remains unrestricted throughout, and eleven classes admit two unrestricted rows. The 21 choices appear below. None of these assertions bounds all completions or closes a whole word.

## Independent prices and the shell proof

Fix a strict hard singleton matrix $G$ and any signed own levels. Hardness here uses the established necessary $R_0$ and nonzero local degree of $x\mapsto\min(x,Gx)$ at blank. Failure of the requisite singleton conditions already gives an original uniform payoff for arbitrary completions, though this argument need not then produce a stationary profile. Fix a set $I$ of controlled rows. Use native rewards $Z_i(S)=r_i(S)-r_i(i)$ and increments $d_i(T)=Z_i(T+i)-Z_i(T)$ at nonempty rival coalitions. In each controlled row choose **arbitrary finite baselines** for its four higher passive receipts and seven joining increments. Mark one or more entries $(i,T)$ with $i\in I$, $i\notin T$ and $|T|=2$.

Assume every probability vector $x$ for which $(Gx)_i\ge0$ for all $i\in I$ contains at least one marked pair $T$ in its support. There is a finite $K$ depending only on the fixed singleton matrix, controlled baselines and marks with the following property. All marked passive prices must be at least $K$ below their respective baselines. Every other controlled higher passive price may decrease independently without bound. All seven joining increments of each controlled player may increase independently without bound, including increments belonging to marked prices. Every outsider's eleven higher receipts are independently unrestricted in both directions, with no effect on $K$. Thus in particular the entire original joining word can be kept fixed, by keeping all increments at their original values. At two marks, the theorem requires **both** negative price changes, without a ratio constraint. At one mark it requires only that one change. A possibly nonstationary counterexample at hard singleton magnitudes would have to avoid every such exterior on its actual table of higher receipts.

Indeed let $q$ be the hazards, $H_i$ the probability all rivals wait and $\mu_i(T)$ their product mass at $T$. The repeated-game wait-minus-quit residual in native units is
$$
 E_i=P_i-(1-H_i)Q_i=\sum_{T\ne\emptyset}\mu_i(T)\big[H_i Z_i(T)-(1-H_i)d_i(T)\big].
$$
Both allowed chart directions decrease $E_i$ globally. A marked passive change by $-K$ decreases $E_i$ by $K H_i\mu_i(T)$ even if the actual participating receipt falls by the same unbounded amount. This is the distinction from an independent lower bound on participating rewards. The rest uses the prior shell-degree method with the displayed coefficient.

At the fixed controlled baselines $E_i(q)=(Gq)_i+O(\|q\|^2)$ on a cube around zero. On the sphere $q=\delta x$ with $x\ge0$ and $\max_j x_j=1$, either some baseline controlled residual is negative, or some marked support product $\prod_{j\in T}x_j$ is bounded below by a positive constant. This follows for all sufficiently small fixed $\delta>0$ by the support test, compactness and the expansion just given. Choose $\delta<1/2$. In the latter case $H_i\mu_i(T)$ has a common positive lower bound on that fixed shell. Since baseline residuals are bounded there, each sufficiently negative marked passive price enforces a negative controlled residual somewhere in the vector, uniformly over all other permitted changes. Choose the radius small enough also that every positive solo vector $q=p e_j$ with $p\le\delta$ has a strictly negative controlled baseline residual. The support condition gives some controlled $i$ with $G_{ij}<0$ for each singleton $j$, so this is possible, and the allowed changes preserve the bound.

For each completed table extend its polynomial $E$ to $[-\delta,\delta]^4$. The map $N(q)=\min(q,E(q))$ has local degree at blank equal to the nonzero singleton degree: for this fixed finite table the quadratic remainder is dominated on a sufficiently small sphere by the homogeneous $R_0$ lower bound. On the boundary of the full box a negative coordinate, or the established nonnegative-shell test, gives some negative component of $N$. The boundary misses the nonnegative diagonal ray, so the degree of $N$ on the box at zero vanishes by moving the target far up this ray. Excision gives another zero, which is a nonnegative complementary profile satisfying $E\ge0$ and $q_iE_i=0$. It cannot be solo by the separate uniform solo test, and every hazard is less than one. At least two players are active, hence every unilateral replacement faces geometric absorption. For each player, its immediate forced offer and the payoff from Never are the endpoints for all deadlines; the stationary comparison makes every prescribed action optimal. Uniform truncation of the geometric tail gives a fixed target for all sufficiently long finite horizons, also after restoring arbitrary signed own levels.

The shell degree and support tests are established methods. Here their coefficient in the passive/independent-increment chart gives fixed-word directions with both paired receipts tending to minus infinity, including when the uncontrolled rows and all other favorable chart changes vary independently. This enlarges the displayed one-sided price ranges and does not separate from the prior exact residual test itself. [Prior joint-exit and free-row method](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#forcing-a-specified-joint-exit-using-the-two-controlled-rows) · [Shell degree and sparse support test](CODEX_ROOT__SPARSE_LARGE_COALITION_REWARDS.md) · [Original signed stationary consumer](../../UniformEquilibrium/Quitting/Stationary/EndpointCompiler.lean)

## Sign-uniform choices

In the printed labels $i@jk$ marks recipient $i$'s passive reward at the pair $jk$. Selecting the labels uses only the signs of the singleton comparisons, so the same entries work for **every hard singleton magnitude** in that column. The thresholds can vary with the actual magnitudes. A dash means that the sign-only support calculation found no qualifying two-controlled-row list; it makes no impossibility claim at special magnitudes or for other strategies.

| W | Unrestricted row | Mark or marks | Two unrestricted rows | Mark |
|---:|---:|---|---|---|
| 1 | 0 | 1@23 | 1,3 | 0@13 |
| 2 | 1 | 0@13 | 1,3 | 0@13 |
| 3 | 1 | 0@13 | 1,3 | 0@13 |
| 4 | 0 | 1@03 | 0,1 | 2@01 |
| 5 | 0 | 2@13 | 1,3 | 0@13 |
| 6 | 0 | 1@23 | — | — |
| 7 | 1 | 0@13 | — | — |
| 8 | 1 | 0@13, 0@23 | — | — |
| 9 | 0 | 1@02 | 0,1 | 2@01 |
| 10 | 1 | 0@13 | 1,3 | 0@13 |
| 11 | 2 | 0@12 | 2,3 | 0@23 |
| 12 | 2 | 0@23 | 2,3 | 0@23 |
| 13 | 2 | 0@23 | 2,3 | 0@23 |
| 14 | 2 | 0@23 | 2,3 | 0@23 |
| 15 | 1 | 0@23 | — | — |
| 16 | 1 | 2@03 | — | — |
| 17 | 3 | 1@03 | — | — |
| 18 | 1 | 0@23 | — | — |
| 19 | 1 | 0@13, 0@23 | — | — |
| 20 | 0 | 1@02, 1@03 | — | — |
| 21 | 3 | 1@03, 0@13 | — | — |

For a proposed nonempty support $S$ and controlled recipient $i$, a nonnegative singleton expectation is impossible by signs if $S\ne\{i\}$ and $S$ contains no positive donor to $i$. Conversely, if every controlled row has a positive donor in $S$ or $S=\{i\}$, some choice of singleton magnitudes makes a uniform distribution on $S$ satisfy the controlled weak inequalities: enlarge its positive entries row by row. We use this latter test only as an outer approximation at hard magnitudes. Enumerate all fifteen nonempty $S$, the choices of two or three controlled owners, and pair lists hitting the remaining supports, requiring a controlled recipient outside each marked pair. Minimize the number of marked pairs, then break ties lexicographically by the free rows and marks. Reproduce the table with `python3 math/experiments/FIN4_PASSIVE_PAIR_SHELLS.py`. At W1 with free row 0, all three child hazards must occur in an admissible direction; hence any child may be marked at its complementary core pair. This holds on either side of the product-of-increments comparison in the terminal hexagon, with no cap on the marked child's receipt for joining a singleton. [Exact sign enumeration](../experiments/FIN4_PASSIVE_PAIR_SHELLS.py) · [Printed W labels](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

## Two tails on the same one-dimensional fiber

At every hard magnitude in the three rows below, hold all transverse higher coordinates fixed at arbitrary finite values. Add the same real parameter to the marked passive reward and the corresponding participating reward. For all sufficiently large absolute values of the parameter the original game has a proper stationary uniform equilibrium. The threshold can depend on every transverse coordinate. The table uses the printed player labels.

| Class | Payer | Two donors | Sign-compatible nonnegative singleton supports (bitmasks) |
|---|---:|---|---|
| W1 | 1 | 2,3 | 14,15 |
| W4 | 0 | 1,3 | 11,15 |
| W11 | 2 | 1,3 | 14,15 |

The negative tail follows from the small-shell test above with all four rows controlled. The indicated payer has a strictly negative inverse column throughout its hard class. For a positive parameter K put q=x/K. The rescaled stationary field K E(x/K) converges locally in first derivatives to Gx+e_i x_j x_k. Indeed the added passive and participating receipts enter with the same sign through H_i times the exact-rival-pair probability, where H_i tends to one in this scaling. With z=−G⁻¹e_i strictly positive, x=z/(z_j z_k) is a positive zero. The matrix determinant lemma gives its derivative determinant divided by det G equal to 1−2=−1. The simple zero persists for large finite K, with every clock strictly between zero and one, giving the original signed stationary payoff by the proper stationary compiler.

Among the five classes with a forced negative inverse column, W3 and W12 do not pass this one-pair negative-shell test uniformly. At their printed hard matrices, equal positive weights on players 1,3 in W3 or 2,3 in W12 already make every singleton row nonnegative. Each support contains its class's negative-column payer and hence cannot contain two donors distinct from that payer. This calculation leaves other exterior producers available. [Negative-column signs](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) [Independent W1 derivation](GLOBAL_FIN4_ATTACK__A_BOUNDED_CORE_PRICE_RANGE_AT_EVERY_HARD_W1_MAGNITUDE.md)
