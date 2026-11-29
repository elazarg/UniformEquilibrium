# Common terminal-law displacements at every global minimizer

Ordinary mathematics, pending independent review. At a differentiability point of the native global maximum-regret value with positive value, every globally minimizing law admits one cap-attaining response per owner whose terminal-law displacement is independent of the chosen minimizing law. The responses are unilateral counterfactuals at each owner's own original opponents. This gives a common response signature at arbitrarily close generic W19 counterexamples if a counterexample exists. At a separated extremal price, a crossover between the two kinds of optimal clocks has a strict physical cost. The two conclusions concern different possible price points.

## The tangent comparison at one specified minimizer

Work in the compact closure of four-individually-finite physical profiles, keeping the prescribed exit probabilities and for each owner the compact hull of all its unilateral terminal laws, including Never as a possible replacement. All rivals are finite, so these laws are probability vectors on the fifteen nonempty coalitions; the same is true in the closure. Keep the compact raw pure-deadline generating sets as well if a pure endpoint is needed. The price-independent annotation set is compact by subsequence extraction. Each point is approximated by actual independent clocks, and each point of an exposed hull face is approximated by private mixtures of pure deadlines on the same sequence. This construction uses no simultaneous switch. Write $F(Z)$ for the minimum of the largest full debt on these annotations, where $Z_i(i)=0$ are the own singleton normalizations. It is Lipschitz because each prescribed or deviating law is a probability distribution.

At fixed strict W19 singletons the four-finite and absorbing closed carriers agree. At a positive global minimizing pair all four debts equal $m=F(Z)>0$; the caps $b_i$ are strictly positive, and $c_i=m/b_i$ satisfy $\sum_i c_i\le1$. These are the [one-head repair and harmonic bounds](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md). Each payoff $u_i=b_i-m$ is strictly positive as there is more than one strictly positive $c_i$. The conclusions below also apply to other strict classes with the same hypotheses.

Fix any globally minimizing annotation. Let $K_i$ be the set of differences between its $i$-maximizing unilateral terminal laws and its prescribed terminal law, projected to the reward coordinates being varied. This is a compact convex set. For a price direction $z=(z_i)$, the fixed annotation's vector of debt changes at $Z+tz$, $t\downarrow0$, is $t v+o(t)$ with $v_i=\max_{x\in K_i}x\cdot z_i$. Indeed a point on the old exposed face realizes the lower bound, and maximizing points at the new prices have old-price maximizing cluster points.

Put $v_*=\max_i v_i$. Prepend a private independent row with hazards
$$
 q_i=t(v_*-v_i)/b_i .
$$
For small $t$ these are valid probabilities. At the new price every full Wait offer is $b_i+O(t)$ and every immediate Quit offer is $O(t)$, by the native singleton normalization and finiteness of the table. The true cap selects Wait. If $\alpha=\prod_i(1-q_i)$ and $W_i,Q_i$ are the true Wait and Quit offers at this head, the exact new debt is $\alpha d_i+q_i(W_i-Q_i)$, with $d_i=m+tv_i+o(t)$ at the supplied tail. Therefore every output coordinate is
$$
 m+t\Psi(v)+o(t),\qquad
 \Psi(v)=\sum_i c_i v_i+(1-\sum_i c_i)v_* .              \tag{1}
$$
The row can be prepended to the same four-finite approximants; the perturbation is evaluated on those same laws. In particular the upper right directional derivative of the *global value* is at most this quantity, separately at each globally minimizing annotation. No differentiation of a Nash selection or of an infinite profile is involved.

## Common optimal marks at a differentiable table

Suppose $F$ is differentiable in all price coordinates under consideration, with gradient $g$. Then for every direction $z$ one has $g\cdot z\le\Psi(v)$. The right side is the support function of the compact convex set
$$
 \{ (\lambda_i x_i)_i : x_i\in K_i,\quad \lambda_i\ge c_i,\quad
                          \sum_i\lambda_i=1\}.
$$
Convexity follows by using the weighted barycenter in each individual $K_i$. The support formula allocates the surplus $1-\sum_i c_i$ to a row where $v_i$ is largest. Separation therefore gives a representation $g_i=\lambda_i x_i$ with the displayed conditions, at **each** chosen global minimizer.

If all non-own-singleton coordinates of all four players may vary, then $Z_i\cdot x_i=m$ because the corresponding replacement attains its cap. Consequently
$$
 \lambda_i=(g_i\cdot Z_i)/m>0,\qquad x_i=g_i/\lambda_i .          \tag{2}
$$
Both are determined by the table and its gradient, not by the minimizing clocks. For each owner the omitted coordinate at its own singleton is recovered from the zero total mass of a law difference. Thus (2) specifies a single full signed measure for each owner. Every globally minimizing baseline $\mu$ has a limiting optimal replacement law exactly $\mu+x_i$. In particular a negative component of $x_i$ is a common positive lower bound in magnitude for that prescribed coalition at **every** minimizer. These equalities hold for the limiting annotated measures; exact attainment by a single actual behavioral law is not required.

Rademacher's theorem applies in the full finite-dimensional native coordinates. A strict W19 counterexample has a positive four-finite gap on an open neighborhood, so it can be perturbed arbitrarily little to such a differentiability point with the same strict singleton signs. Choosing a nearby table in this argument may change the singleton magnitudes. When the singleton matrix is held exactly fixed and only joint rewards vary, (1) still applies, now with the projected joint marks. Differentiability in those variables gives $g_i=\lambda_i x_i$, with the same strictly positive lower bound on $\lambda_i$; the formula identifying the individual multiplier from $Z_i\cdot x_i$ need not hold after projection. A zero row gradient then gives a maximizing reply preserving **every** projected joint mark at each minimizing law. A nonzero row gradient aligns some maximizing reply's joint displacement on its specified positive ray at each minimizing law.

For the [two W19 prices](ASTRA_GLOBAL_PRICE__COINCIDENT_OWNERS_ZERO_AND_ONE_AT_FOUR_DEBTOR_MINIMA.md), both in row 1, this gives $g=\lambda_1 x$ with
$$
 m/b_1\le\lambda_1\le1-\sum_{j\ne1}m/b_j .
$$
Here $x$ is the vector of the changes in the two disjoint priced event masses for one private maximizing reply. A differentiable zero gradient yields simultaneous neutrality in both marks on every minimizing law, in contrast to convex combinations across different laws allowed at a nonsmooth maximum. A global price maximum in the bounded positive-price component is not necessarily a differentiability point. The [reward-cube extremal certificate](CODEX_HILBERT__EXTREMAL_REWARD_TABLE_VARIATIONAL_TEST.md) concerns normals at a constrained maximum and generally takes combinations across distinct limiting baselines. Equations (1)–(2) use a smooth table and retain every individual baseline.

## A fixed original best reply at a different owner along the entire cap segment

At any positive global minimum, without a differentiability assumption, choose a maximizing replacement $A$ for owner 1 on its annotated law. On compatible approximants mix it privately into 1's own law with weight $t\in[0,1]$. Keep the rivals fixed. If necessary implement a late finite reply in place of Never after truncating the original opponents far enough; each other owner still has two unchanged finite rivals, controlling the change in its full payoff menu. More explicitly, first couple any truncated rival tails with error tending to zero uniformly over one-player replacements, then append the finite reply after their latest time. For each rival $j$ retain, for its pure deadlines, both endpoint monetary gains in a common compact set of pairs. This retains the affine gain of every fixed reply throughout the mixture segment and all their limiting suprema. The original cap $b_1$ is constant and $d_1(t)=(1-t)m$. Let $E(t)$ be the maximum of the three other debts. It is a supremum of affine functions of $t$, with $E(0)=m$. For $t>0$, $E(t)>m$ by all-minima balance and original minimality.

For small $t$ all caps are still positive and an additional solo-1 row of hazard
$$
 q=(E(t)-(1-t)m)/(b_1+E(t)-(1-t)m)
$$
has true Wait optimal for every player. The other three debts scale by $1-q$ and the new debt of 1 becomes $(1-q)E(t)$. Thus $m\le(1-q)E(t)$ gives
$$
 E(t)\ge m+t\,m^2/(b_1-m).                               \tag{3}
$$
The right derivative of $E$ at zero is the largest slope of an affine pure-deadline gain **already attaining intercept $m$** in the retained compact sets. This follows by extracting optimizing pairs as $t\downarrow0$. Thus a fixed rival label $j$ and one limiting sequence of its pure deadlines have gain at least the right side of (3) at every $0\le t\le1$ on that same segment. They were maximizing already at the original source. The fixed response here is a limiting sequence when the original annotation is only in the closure. The [previous cap-segment argument](CODEX_SPINOZA__CAP_SEGMENT_UNIFORM_GAP_AND_SECOND_RESPONSE.md) selected a response at the terminal end of a segment and paid a continuity cost near that end. The global minimizer supplies the stronger initial cap equality and the excess $m^2/u_1$. In particular the neutral-mark reply at an extremal price preserves the marked probability throughout its own private interpolation while triggering this quantified cost elsewhere.

## A physical barrier between opposite kinds of global minimizers

At a scalar maximizing W19 price suppose the separated alternative of the [price theorem](ASTRA_GLOBAL_PRICE__COINCIDENT_OWNERS_ZERO_AND_ONE_AT_FOUR_DEBTOR_MINIMA.md) holds, so no global minimizer admits a cap reply preserving the co-participation probability of 0 and 1. Minimize the maximum of the four debts on the compact marked annotations which **do** admit such a reply, and denote the result by $N$. The constraint is closed by compactness of the optimizing face. It is nonempty, as prescribing a cap reply for 1 makes its own mark neutral; this can be done in the closure with the other clocks four-finite and the same finite completion argument. Thus $N>m$.

Choose arbitrary realizing sequences for two opposite-type minimizing annotations. Use their own original calendar labels in a common copy of the natural-number dates at each index. More generally any two representations on a common calendar are admissible if they retain the original endpoint monetary and mark annotations. For each subset $S$ of the four owners form the actual hybrid taking precisely those marginals from the second sequence and the others from the first. These are private independent four-finite prescriptions, without a common lottery. Extract one subsequence on which all sixteen vertex maxima converge.

Along each of the 32 cube edges privately interpolate the single changing owner's whole clock. All four full debts are convex on this edge: its owner's cap is constant, and for another owner each pure gain over its prescription is affine in the changed law. The maximum on the edge is bounded above by the larger endpoint maximum. There is also a continuous path of *limiting marked annotations* on every such edge. Indeed the distance in total variation between the two interpolations on that edge is bounded by the difference of their scalar parameters, uniformly in the sequence. Coupling gives uniform Lipschitz bounds on monetary payoffs and marked probabilities, including for every pure or mixed reply, and hence on the Hausdorff distance of their payoff-mark hulls. Extract uniformly convergent curves by compactness and equicontinuity on these finitely many edges. Their endpoints agree with the sixteen corresponding vertex annotations by using a common subsequence.

For each of the 24 orders of switching the owners the four edges form one continuous path from negative to positive sign. Along this path the possible displacements of maximizing replies form nonempty compact intervals with closed graph. If none contained zero, the path would split into the disjoint open sets where the entire interval is negative or positive. Therefore some point admits a neutral reply and has maximum debt at least $N$. The edge bound now forces one of the **three intermediate hybrid vertices of that order** to have maximum at least $N$; both original endpoints have maximum $m<N$. This holds for every order on the same subsequence. The four cyclic permutations of any fixed owner order have disjoint intermediate subset labels, so at least four distinct subset labels carry this excess. Distinct labels need not be distinct laws if some marginals coincide. The argument gives a real monetary barrier for uncoordinated private switches of opposite-type extrema. It does not show that a switch order with cost below $N$ exists, or identify a connected family inside the true minimum set.

The downstream fixed-target statement is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). No Lean check was run.
