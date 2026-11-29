# Ordered pulses lower the extremal singleton benchmark on an asymmetric matching

Consider any strict matching singleton matrix $G$ on the possible-counterexample branch, so $B=G^{-1}$ is entrywise positive. Allow every higher reward arbitrary. For suitable positive debt units $c_i$ there is a unique maximizing singleton race for the height $\min_i d_i/c_i$ in the [four-debtor simplex](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md). There is a four-date graft of strictly smaller height if some two-way singleton comparison fails the normalized reciprocity test below. A physical joint date supplies a separate pair-reward test on the reciprocal boundary. The reduction is strict at fixed input data. It lowers a family of physical debts and does not claim that iterating the improvement reaches zero.

## An exposed singleton race

Put $w^\top=\mathbf1^\top B$ and $V=B\operatorname{diag}(1/w_i)$. Its columns are strictly positive probability vectors. On the compact convex hull of its columns apply Brouwer to
$$p\longmapsto V\,(p_i(1-p_i))_i /\sum_j p_j(1-p_j).$$
The hull is strictly inside the simplex, so the denominator never vanishes. At any fixed point $p^*$ all components are positive and
$$ (Gp^*)_i=\frac{p_i^*(1-p_i^*)}{w_i\sum_j p_j^*(1-p_j^*)}. $$
Define $b_i^*=(Gp^*)_i/(1-p_i^*)$ and $c_i=p_i^*b_i^*$. For any other simplex seed $p=Bz/(\mathbf1^\top Bz)$ in the four-debtor proof the geometric-race state satisfies $u_i=(Gp)_i$, $b_i=u_i/(1-p_i)$ and $d_i=p_i b_i$. Write $D=\min_i d_i/c_i$. Since $w^\top u=1$,
$$
 1\ \ge\ D\sum_i w_i c_i(1/p_i-1)
 \ \ge\ D\Big[(\sum_i\sqrt{w_i c_i})^2-\sum_iw_ic_i\Big]=D .
$$
The last identity follows by substituting $p^*$, where $D=1$ and $p_i^*$ is proportional to $\sqrt{w_i c_i}$. Equality requires $p=p^*$ by the equality case of Cauchy–Schwarz. Thus the entire singleton family has maximum one and a unique maximizing state. In particular the harmonic inequality alone in the four-debtor theorem cannot force any simultaneous exit: even with an arbitrary preassigned $c>0$, the degree argument on the empty stack gives a seed with equal positive scaled debts, and at that seed $\sum d_i/b_i=\sum p_i=1$ with limiting simultaneous-exit probability zero.

## The physical perturbation

Near $p^*$, arrange four independent attempts in a short batch before the seed race. Owner $i$ attempts with total probability $s p_i+s^2 y_i$, where $y_i$ are bounded constants with sum zero to be chosen. Write $\theta_{ij}$ for the conditional probability that $i$'s attempt precedes $j$'s, and $\lambda_{ij}$ for their tie probability. Pure orders and designated ties suffice. Denote $J_{ij}=Z_i(\{i,j\})$. All seed caps and payoffs are strictly positive in a neighborhood, so for small $s$ every true cap waits on every batch date. Consequently the output debt, with $C$ the probability of no attempt and $H_i$ that of no rival attempt, is
$$
 d'_i=C d_i+(s p_i+s^2 y_i)H_i b_i
 +s^2 \sum_{j\ne i}p_i p_j
 \big[\theta_{ij}G_{ij}+\lambda_{ij}(G_{ij}-J_{ij})\big]+O(s^3).
$$
This is the difference of the passive and prescribed one-batch returns. When only $i,j$ attempt, deleting $i$ changes its payoff by $G_{ij}$ if it precedes $j$, by $G_{ij}-J_{ij}$ on a tie, and by zero if $j$ precedes it. All other changes to the within-batch passive difference require at least three attempts and are uniformly $O(s^3)$. The upper error constant may depend on the finite table.

The linear terms cancel separately since $d_i=p_i b_i$. At $p=p^*$ divide each quadratic coefficient by $b_i^*$ and sum. With $\sigma_2=\sum_{i<j}p_i^*p_j^*$ the result is
$$
 E=-\sigma_2+\sum_{i<j}p_i^*p_j^*\left[
 \theta_{ij}\frac{G_{ij}}{b_i^*}+\theta_{ji}\frac{G_{ji}}{b_j^*}
 +\lambda_{ij}\left(\frac{G_{ij}-J_{ij}}{b_i^*}
                         +\frac{G_{ji}-J_{ji}}{b_j^*}\right)\right].
$$
Changing $y_i$ adjusts the individual divided coefficients by exactly $y_i$. Thus if $E<0$ choose the $y_i$ so that all four divided coefficients equal $E/4$. In a fixed neighborhood of $p^*$ all four output debts then decrease by at least a common positive multiple of $s^2$.

For a pure ordering of the four separate attempts, $\lambda_{ij}=0$. The mean of $E$ over the 24 orders is zero, since $\sum_{i,j}p_i^* p_j^* G_{ij}/b_i^*=\sum_i p_i^*(1-p_i^*)=2\sigma_2$. If any pair has
$$ G_{ij}/b_i^*\ne G_{ji}/b_j^*, $$
two orders differing by an adjacent swap of that pair have different scores. Some physical solo order therefore has $E<0$ for every choice of higher rewards. If all these ratios agree pairwise, all orders instead have $E=0$. Write $g_{ij}=G_{ij}/b_i^*=G_{ji}/b_j^*$. Tying just one pair, keeping their block before or after the other two owners, gives $E<0$ whenever
$$ J_{ij}/b_i^*+J_{ji}/b_j^*>g_{ij}. $$
This follows because its contribution changes from $g_{ij}$ to $2g_{ij}-J_{ij}/b_i^*-J_{ji}/b_j^*$. Both tests use raw table values.

To retain the boundary of the simplex, multiply the four attempt probabilities by a continuous cutoff supported in a small neighborhood of $p^*$ and equal to one on a smaller neighborhood. Elsewhere the empty batch leaves the input unchanged. In the transition region the original height stays uniformly below one by uniqueness and compactness, and the physical update is $O(s)$ uniformly. In the inner neighborhood its height drops by order $s^2$, even when different owners attain its minimum. Hence the entire continuous family has height strictly below one for sufficiently small fixed $s$, and preserves exact face obedience. These private pulses can equivalently be imposed as chronological constrained-head floors, retaining the same initial simplex parameters as annotations: at a root near blank every head owner strictly prefers Wait and uses precisely its floor. Any sequence of other selected roots that stays nonblank as $s$ vanishes contracts the positive input minimum by a fixed factor in the unrestricted Nash-head bound. For the physical family alone, directly prescribing the displayed pulses suffices.

For the symmetric calibration $G_{i,m(i)}=3$ and crossed $G_{ij}=-1$, take $p_i^*=1/4$, $b_i^*=1/3$, $c_i=1/12$. The tie test on a crossed pair becomes $J_{ij}+J_{ji}>-1$. If all higher rewards vanish this passes, and one short physical collision batch already puts the full family strictly below the singleton height. The table itself also admits pure grand quitting. At a later saddle of the infimum over histories the relation $d_i=p_i b_i$ and the singleton identity $w^\top u=1$ need not persist; the second-order formula does not justify repeated strict improvement there.
