# Four ordered rival-exit prices inside one singleton sign class

Ordinary mathematics. A hypothetical failure in strict W19 gives an interior maximum of positive four-finite minimax regret over a four-dimensional cube of price variations. All interior tables retain the original singleton signs. Each player's price detects every first rival exit, including a lone rival. Consequently every mark-neutral maximizing reply at a minimizing law has quantitatively positive early and late mark transport on that same law. This removes the invisible interval in the [collision-price alternative](ASTRA_ORDERED_PRICE__ONE_SIDED_RETIMING_AT_W19_GLOBAL_MINIMA.md).

## The price cube

Write native rewards as $Z$, with zero own singletons and zero live and perpetual rewards. Start with any strict matrix $G$ having at least one positive and one negative off-diagonal in each row. For every owner $i$ choose $0<\theta_i<1$ and positive numbers $h_i(S)$ for all nonempty subsets of its three rivals. Impose only $h_i(\{j\})=|G_{ij}|$. At $p\in[-1,1]^4$ add $p_i h_i(S)$ to the passive reward on $S$, and $p_i\theta_i h_i(S)$ to its joining reward on $S\cup\{i\}$. Every interior table retains the same strict signs.

Let $F$ be the infimum of the largest full native terminal debt over independent, individually almost-surely finite clocks. It is Lipschitz in this finite table since a change of at most $e$ in every entry changes every prescribed or deviating payoff by at most $e$. On interior tables the [absorbing and four-finite comparison](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md) shows an original signed failure implies $F>0$ at the starting native table. Conversely $F=0$ gives all positive accuracies in the original signed game: an individually finite rival survives as an absorbing guarantee under each replacement, so the row translation shifts prescriptions and all responses by the same amount. Use the terminal target extraction in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

Every boundary point has $F=0$, corners included. Hold all other prices fixed and take one wall coordinate strictly beyond its wall. That row becomes entirely positive at the upper wall or entirely negative at the lower wall, off the diagonal. Every other row still has a weak blocker, since an originally negative entry stays nonpositive throughout its interval. If all remaining off-diagonals are made strict by an arbitrarily small perturbation retaining a weak blocker in one of those other rows, the resulting sign pattern violates the normal-core blocker or the positive-entry necessity in the [strict sign census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). Thus every signed translation has zero unrestricted regret, including a translation by a singleton column belonging to a player with a weak blocker. The [singleton-column identity and single-owner four-finite completion](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md) give zero four-finite regret. Take the small strict perturbation and then the outward displacement to zero using Lipschitz continuity. This argument uses only the one retained weak blocker even at a corner. Compactness now gives a positive interior global maximum $m$ whenever $F(0)>0$.

## What the maximizing prices measure

On four-finite approximants write $N_i$ for the first rival date and $S_i$ for its exact nonempty coalition. Set $c_n=\mathbb E[h_i(S_i)\mathbf1_{N_i=n}]$ and $L(t)=\sum_{n<t}c_n+\theta_i c_t$, with no Never atom. This is the pure deadline price coefficient. For any $a<b$ including Never as the later endpoint,
$$
 L(b)-L(a)=(1-\theta_i)c_a+\sum_{a<n<b}c_n+\theta_i c_b
 \ \ge k_i\Pr(a\le N_i\le b),\qquad
 k_i=\min(\theta_i,1-\theta_i)\min_S h_i(S)>0.
$$
If $V(t)$ is the original monetary offer at the selected interior price and all its row entries have absolute value at most $M_i$, the same ordered endpoints obey
$$
 |V(b)-V(a)|\le 2M_i\Pr(a\le N_i\le b)
 \le (2M_i/k_i)|L(b)-L(a)|.
$$
Before the interval both deadlines pay the same passive reward. After it both stop alone. If $b$ is Never the second event has probability zero. In particular after extracting a Hausdorff-convergent subsequence of compact marked pure-offer sets, its limit is the graph of a $(2M_i/k_i)$-Lipschitz function on a compact subset of the mark line. Equal marks have equal monetary offers even when physical dates escape to infinity. The same bound for a specified coalition $S$ holds with $\Pr(a\le N_i\le b,S_i=S)$ bounded by $|L(b)-L(a)|/[\min(\theta_i,1-\theta_i)h_i(S)]$. The minimizing table and its reward bound may depend on all the chosen weights.

Every minimizing annotation at the positive maximum has debt $m$ for all four owners by [one-head repair](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md). For any one owner let $D$ be its prescribed clock and let $B$ be a privately drawn maximizing replacement, realized on the same rival calendars with mean shortfall tending to zero. Then
$$
 \liminf\mathbb E|L(B)-L(D)|\ge k_i m/(2M_i).
$$
If its mean mark equals that of $D$ in the limit, both expected positive and negative parts have lower limit at least $k_i m/(4M_i)$. Privately using $\min(D,B)$ or $\max(D,B)$ therefore moves the mark by at least that amount in each respective direction. Both monetary gains have nonnegative lower limit (the loss on affected draws is at most the mean cap shortfall of $B$), and they sum to $m$ in the limit. At least one direction gains at least $m/2$ on a subsequence, with the [original-cap rival overshoot](ASTRA_COMMON_MARK__FULL_RESPONSES_AT_EVERY_GLOBAL_MINIMIZER.md) on that physical interpolation. The same argument applies to each row admitting neutrality. The one-coordinate extremum alternative remains valid by holding the other three interior prices fixed: if no optimizing law admits neutrality for that row, two compact types have oppositely separated marks. This conclusion does not select one minimizing law neutral for all rows.

An arbitrarily large weight on a selected rival coalition is allowed and the cube still has a solved boundary. Its size cannot be sent to infinity in the last lower bound while treating the selected reward bound or law as fixed. No upper bound on a rival's full-response cost follows from the monetary/mark graph of the changed player. Controlling that cost, or coupling opposite types at the same extremum, remains necessary for a whole-class proof.
