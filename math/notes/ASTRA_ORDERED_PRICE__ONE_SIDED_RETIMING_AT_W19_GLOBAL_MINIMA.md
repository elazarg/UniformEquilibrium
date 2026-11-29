# One-sided retiming at W19 global price extrema

Ordinary mathematics, pending independent review. W19 admits a bounded two-price exterior for **ordered** first-exit marks. At a scalar price maximum, opposite optimizing types produce private truncation and postponement moves. Each improves owner 1 by a positive uniform amount on its own minimizing law and forces a quantitative deterioration for an originally maximizing rival reply. The neutral alternative instead supplies two compensated retimings on a *single* minimizing law, or a physical interval carrying a profitable timing change with vanishing exposure to the priced rival collision.

## Exterior for the rival event

Use canonical W19 in native units. Let $C$ be the event that the earliest rival stopping date for owner 1 is shared by 0 and at least one of 2 and 3. Add $P$ to owner 1's payoff on passive exits $02,03,023$ and independently add $R$ to its payoff on participating exits $012,013,0123$. All original entries can otherwise be arbitrary.

If the given table fails, both complementarity axes $\pm e_1$ have isolated solutions $y^\pm$ of nonzero local degree, with $y_0>0$, $y_1>0$ and $y_2+y_3>0$. Indeed the child $023$ has a strictly negative row combination, and the possible nonzero supports at these axes contain 1 and two rivals. The support $123$ is excluded by active row 3. The [specific supplier proof](ASTRA_GLOBAL_PRICE__COINCIDENT_OWNERS_ZERO_AND_ONE_AT_FOUR_DEBTOR_MINIMA.md) and the [one-joining-payoff theorem](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md) include possibly degenerate inactive slacks.

For a stationary row of hazards $q$ put $H_i=\prod_{j\ne i}(1-q_j)$. The stationary field is the unconditional passive contribution on Wait minus $(1-H_i)$ times its immediate Quit offer. Its unpriced part near zero is $Gq+O(\|q\|^2)$. The increment in row 1 is exactly
$$
 q_0(q_2+q_3-q_2q_3)[P-(1-H_1)R].
$$
In particular the joining increment bears the rival exit probability, whereas the passive one does not. Set $K=\max(|P|,\sqrt{|R|})$ along any sequence escaping to infinity. After passing to a subsequence $P/K\to a$, $R/K^2\to b$, with $\max(|a|,|b|)=1$. At $q=x/K$ the field multiplied by $K$ converges uniformly on compact sets to $Gx-H(x)e_1$, where
$$
 H(x)=x_0(x_2+x_3)[-a+b(x_0+x_2+x_3)].
$$
Choose $\sigma=\operatorname{sgn}(b)$ if $b\ne0$ and $\sigma=\operatorname{sgn}(-a)$ otherwise. On the corresponding axis vector $y=y^\sigma$ the equation $\sigma H(ry)/r=1$ has a simple positive solution: the polynomial in $r$ has positive leading coefficient and zero constant term before subtracting one, and is linear or quadratic with only one positive root. Near that solution $x\mapsto x/|H(x)|$ is a local homeomorphism, preserving directions and with nonzero radial derivative. Composing the axis minimum map with it gives $\min(x,Gx-H(x)e_1)/|H(x)|$ on a small isolating neighborhood. Its degree is nonzero, so the actual similarly scaled stationary minimum map has a zero there for all large indices. At least three hazards are positive and all are below one. Rival survival therefore vanishes geometrically even after any one player's replacement. The stationary minimum conditions give full terminal equilibrium via the pure-deadline comparisons. Four-finite approximation and signed row restoration are as in the specific supplier proof. This contradicts any sequence of failing prices escaping to infinity; it treats arbitrary relative rates of $P,R$.

## A monotone price and source-attached retimings

Fix $0<\theta<1$ and take $(P,R)=(s,\theta s)$. On four-finite clocks, before deleting any competitor draw set
$$
 c_n=\Pr(T_0=n)\Pr(\min(T_2,T_3)=n),\qquad
 L(t)=\sum_{n<t}c_n+\theta c_t .
$$
Here $c_{\mathrm{Never}}=0$, and $L(\mathrm{Never})=\sum_n c_n$. A pure deadline $t$ has priced increment $sL(t)$; the prescribed increment averages this over owner 1's independent clock $D$. The function $L$ takes values in $[0,1]$ and is nondecreasing. For distinct ordered endpoints $a<b$, including $b=\mathrm{Never}$,
$$
 L(b)-L(a)=(1-\theta)c_a+\sum_{a<n<b}c_n+\theta c_b.       \tag{1}
$$
At the earlier [reached sure-1 law](ASTRA_MARKED_PRICE__A_FULL_CAP_CONSTANT_ON_A_JOINT_REWARD_BOX.md), when its visible hypotheses hold, a maximizing reply waits past all priced atoms (use the native blank tail). Its increase of $L$ is at least $(1-\theta)$ times the prescribed participating mark because every earlier tie becomes passive and additional rival marks can be recovered. This comparison does not assert that this law globally minimizes all four debts.

The positive four-debt minimax component containing a hypothetical failing price is bounded by the exterior above. Let $m>0$ be its maximum, attained in its interior. The [global price theorem](ASTRA_GLOBAL_PRICE__COINCIDENT_OWNERS_ZERO_AND_ONE_AT_FOUR_DEBTOR_MINIMA.md) applies verbatim with raw mark $L$. It uses the common compact closure of prescribed payoffs and marks, pure reply payoff/mark sets and the three other debts, and the four-way balance of every minimizer. There is either a mark-neutral maximizing replacement at a global minimizer or two separated compact types of global minima. In the latter case all maximizing replies at each negative-type law have $L\le\mu-\eta$, where $\mu=\mathbb E L(D)$, and all at each positive-type law have $L\ge\mu+\eta$, for a uniform $\eta>0$. Here and below statements about law limits use actual four-finite realizing sequences.

On a negative-type law take a pure maximizing deadline limit $t_*$ and privately replace $D$ by $\min(D,t_*)$, implemented on the same approximants. The new mark is at most $\mu-\eta$ in the limit. Its payoff cannot fall: affected draws switch to a maximizing deadline. There is also a uniform strictly positive gain. By compactness of the raw optimizing annotations, on the negative family every pure point of mark at least $\mu-\eta/2$ has monetary shortfall at least some $\kappa>0$ below cap. Otherwise a limiting point would maximize and violate the mark gap. The limiting law of the prescribed payoff/mark pair gives mass at least $\eta/2$ to this high-mark region, by its mean $\mu$ and the unit mark bound. These draws come strictly after the maximizing time by monotonicity and their strict mark separation. Thus the limiting gain is at least $\kappa\eta/2$. Equivalently one can first use slightly smaller closed gaps on finite approximants, where an approximately optimal deadline can lose at most its cap error on any changed draw. The positive-type version uses $\max(D,t_*)$, a low-mark region and the reverse inequalities. Again its limiting gain is bounded below uniformly, and the mark goes up by at least $\eta$. These moves are bona fide one-sided private clock changes; they do not rely on comparing absolute date labels of different minimizing laws.

For any such move of positive limiting gain $a$, mix it privately with the original clock with weight $t$. A fixed originally cap-attaining rival deadline limit then has gain at least
$$
 m+t\,am/u_1\qquad(0\le t\le1),
$$
where $u_1=b_1-m>0$ is the original minimizing prescribed payoff. Indeed the changed owner's cap stays fixed and its debt becomes $m-ta$; the same solo equalizing prefix and affine-gain compactification as in the [source-attached response proof](ASTRA_COMMON_MARK__FULL_RESPONSES_AT_EVERY_GLOBAL_MINIMIZER.md) give the formula with $a$ in place of $m$. It controls the whole segment for each specific retiming. The rival label need not match between types.

## The neutral branch and an unpriced band

At a neutral global-minimizing annotation take a maximizing clock $B$ with limiting $\mathbb E L(B)=\mathbb E L(D)$. It may be implemented as a private mixture of at most two asymptotically cap-attaining pure deadlines, with cap shortfalls tending uniformly to zero on the two support points. Sample $D$ and $B$ independently for owner 1 and use either $\min(D,B)$ or $\max(D,B)$. The two own payoff gains are nonnegative in the limit because $B$ attains the cap on its support. Their sum is $m$: each pair of min and max dates merely reorders the two sampled dates. Their mark changes are opposite with equal magnitude
$$
 T=\tfrac12\lim\mathbb E|L(B)-L(D)|
$$
along a common compact subsequence. At least one of these one-sided moves gains at least $m/2$ and incurs the rival overshoot just proved. If $T>0$, this happens alongside opposite, exactly compensated, mark changes on the same rival calendars. No claim of a table-uniform lower bound on $T$ is required.

If $T=0$, the gain still produces a physical band. On the same approximants, the pure monetary gain of $B$ over $D$ has mean tending to $m$ and is uniformly bounded by $2M$ for a reward bound $M$ at the selected fixed price. Hence a set of draws of probability bounded below has gain at least $m/2$. The absolute mark difference tends to zero in expectation. Choose actual draws $d_n,b_n$ in this profitable set with $|L(b_n)-L(d_n)|\to0$. They are distinct. On a subsequence their order is fixed, with the order allowing Never as the larger endpoint. By (1), total rival collision mass $\sum c_t$ on the *closed* interval between them tends to zero. Yet the probability of a first rival exit on that interval is at least $m/(4M)$. Outside that event both deadlines have the same payoff: an earlier rival exit pays the same passive reward, and a later exit leaves both finite deadlines stopping alone for native zero. With a Never endpoint, four-finite rivals absorb almost surely. Thus conditional monetary differences are bounded by $2M$ times the stated event probability. In particular at least one of the two disjoint kinds, a lone 0 or a nonempty subset of $23$ without 0, accounts for asymptotically at least $m/(8M)$ along a subsequence. Passive pair $23$ and joining rewards can be arbitrary. Their effects need not have the singleton signs.

Tilting a Lipschitz positive price maximum by a small linear function does not force differentiability there: even a sharp cusp stays pinned under small tilts. Smooth-table common response displacements do not imply a neutral response at such a maximum. The ordered plane supplies a specific directional handoff or an unpriced profitable band; it does not prove that either configuration violates W19 incentives. The arbitrary-completion case remains open.

The target extraction is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). No Lean check was run.
