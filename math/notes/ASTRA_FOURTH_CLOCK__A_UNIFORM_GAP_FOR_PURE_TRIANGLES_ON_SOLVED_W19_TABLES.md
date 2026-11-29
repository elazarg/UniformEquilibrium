# Optimizing the fourth clock cannot suffice on pure W19 triangles

For every specified strict W19 singleton matrix there is an open set of higher-reward completions with two properties. There is an exact equilibrium with two sure and two mixing players at the initial date. Yet over **all** deterministic finite triangle clocks for $0,1,2$ and **every** private fourth clock, the largest native full terminal regret is bounded away from zero, uniformly over calendar length and absolute dates. The lower bound persists under small amounts of triangle randomization. In particular a selector restricted to the pure-triangle outputs of the [eighteen-revision alternative](ASTRA_PRESCRIBED_ATOM__EIGHTEEN_TRIANGLE_REVISIONS_WITH_A_FIXED_FOURTH_CLOCK.md) cannot solve the class by optimizing player 3 alone.

## Fourth-player cap and a completion

Write $S$ for a subset of $\{0,1,2\}$, $a_j=\mathbf1_{j\in S}$ and $I=\mathbf1_{a_0\ne a_1}$. Keep native own singletons zero. At every coalition $\{3\}\cup S$ define
$$
 Z_0=G_{03}-I,\qquad Z_1=G_{13}+I,\qquad Z_2=G_{23}+a_2 .
$$
Give 3 reward $K$ at every such exit with $S\ne\varnothing$ and zero at $\{3\}$. On coalitions not containing 3 retain every prescribed singleton, and set all still free entries to zero. Choose $K$ with
$$
 K-\max(0,\max_{\varnothing\ne S\subseteq\{0,1,2\}} Z_3(S))\ge\delta>0 .
$$
Let $M>0$ bound all absolute rewards at this table.

For any three finite deterministic triangle clocks let $t$ be their earliest date and $S$ their nonempty earliest cohort. Player 3's pure deadline before $t$ earns zero, at $t$ earns $K$, and after $t$ (including Never) earns $Z_3(S)$. An empty preemption menu at $t=0$ causes no difficulty. Thus its cap is $K$ and a prescribed fourth law with $p=\Pr(T_3=t)$ has debt at least $\delta(1-p)$. When $T_3=t$, exactly one of 0 and 1 wants to toggle its membership at date $t$ and gains one unit. The applicable player and its replacement are fixed by $S$, independently of the fourth draw. A member uses $t+1$ and a nonmember uses $t$. The sure fourth absorbs at $t$ on the conditioning event. Outside it the monetary loss is at most $2M$. Therefore
$$
 \max_i d_i\ \ge\ \max\{\delta(1-p),\ p-2M(1-p)\}
 \ \ge\ c=\frac{\delta}{\delta+1+2M}.
$$
This argument tests on the original full calendar, without an omitted finite deadline or a retained-minimum assumption. The [finite Nash omitted-clock comparison](CODEX_SPINOZA__FINITE_COMPONENT_OMITTED_CLOCK_MINIMUM_CHORD_HANDOFF.md) instead tracks a response on an all-opponents-Never cylinder. Here three prescribed finite clocks are fixed and the fourth's entire response menu has the three displayed outcomes.

For arbitrary independent triangle clocks, select any three finite dates $t_i$ and put $v=1-\prod_{i=0}^2\Pr(T_i=t_i)$. Couple the triangle clocks to these constants. The probability of a difference is $v$ on prescription and at most $v$ after any one-player replacement using the same replacement in the two profiles. Each prescribed payoff and full cap consequently differs by at most $2Mv$. The original maximum debt is at least $c-4Mv$. Thus an accurate profile cannot place nearly all of each triangle clock on one finite date, even with unrestricted fourth-player timing. This estimate alone does not classify profiles with one mixed triangle clock.

## Actual atom repair with the full fourth cap

On the initial date let 2 and 3 quit surely. Let 0 and 1 quit independently with probabilities $x,y$ and otherwise stop at a later finite date. Player 2 gains exactly one by keeping Quit over Wait. Player 3 gets its table maximum $K$ and waiting gives at most $K-\delta$ since 2 quits surely. No later response can escape the sure rival, including for 3. For the two other players the complete deviation menus coincide with toggling this initial decision. Writing $z=x+y-2xy$ for the mismatch probability yields exactly
$$
 d_0=z-\min(y,1-y),\qquad
 d_1=\max(x,1-x)-z,\qquad
 d_0+d_1=|x-1/2|+|y-1/2|.
$$
Installing $x=y=1/2$ independently gives zero full debt. The four prescribed clocks can be individually finite. Every replacement faces a sure rival on the initial date, so the equilibrium transfers to arbitrary original own levels by the native row translation and supplies a fixed uniform payoff target.

For nearby higher tables, keeping the same two sure players, the $2\times2$ game of 0 and 1 still has strict opposite best replies across each player's two pure possibilities. Each player's indifference equation has a unique interior root in the other's mixing probability. Take these two independent roots. The sure players' quitting margins remain strictly positive by continuity, giving a full exact equilibrium as before. At fixed singletons a table perturbation of size $h$ changes the maximum regret of any prescribed profile by at most $2h$. Hence the pure-triangle gap persists on this open neighborhood when $2h<c$. The construction solves the exhibited completions; arbitrary W19 higher rewards may fail these sure-player margins or support a different mixed equilibrium.
