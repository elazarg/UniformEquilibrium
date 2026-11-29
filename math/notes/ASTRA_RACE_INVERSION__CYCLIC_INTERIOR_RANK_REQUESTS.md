# Inverting cyclic rank requests on a common exponential race

In the four-player native absorbing rank hull, label owners cyclically. At a fixed resolution $N$, recipient $i$ copies its successor's rank $r$ with fixed weight $a_{ir}\ge0$ and chooses Never with the remaining weight. Write $a_i=\sum_r a_{ir}$. The inverse criterion below takes these coefficients **as inputs**. It assumes $0<a_i<1$ and that every positively weighted rank satisfies $1<r<N$. The sufficient race construction itself also works with endpoint ranks whenever the selected nominal quantiles are strictly between zero and one. This is an ordinary mathematical result about a restricted family of dual tests. [Native rank hull and other certificates](CODEX_ROOT__INTERLACED_ORDER_TESTS_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md)

## An absorbing prior with one training observation

Choose rates $z_i>0$ with sum one. For each owner $j$, put its $r$th training label at the quantile $u_{jr}$ of the exponential distribution of rate $z_j$, with $(r-1)/N\le u_{jr}\le r/N$. Take all quantiles in $(0,1)$ and place the unused labels at bin interiors. The quantiles are in nondecreasing order. Adjacent labels at their common bin boundary may coincide, as may labels of different owners. For validation, choose an independent uniform shift $V_j$ in $(0,1)$ for each owner and place its $r$th validation label at quantile $(r-1+V_j)/N$. All clocks are finite. A uniformly chosen validation label has the exact exponential law, and the four chosen labels are independent. The fixed training order and the random merged order define a prior on finitely many admissible weak orders.

To check interlacing, at a cumulative probability $w$ strictly between consecutive multiples of $1/N$, either grid's cumulative count is the floor or ceiling of $Nw$. At $w=m/N$, the validation count is $m$ and the training count lies between $m-1$ and $m+1$. These statements also apply on the intervals between simultaneous dates. Validation ties with training or another owner's validation have probability zero.

Normalize each row's total weight including Never to one. The tested probability of winning before any rival is
$$
 \phi_i((1-z_i)/z_{i+1}),\qquad
 \phi_i(s)=\sum_r a_{ir}(1-u_{i+1,r})^s.
$$
The identity of the earliest rival, conditional on its winning, has probabilities $z_j/(1-z_i)$ for $j\ne i$. Indeed its type is independent of its arrival time, of $i$'s validation clock, and of the tested deadline drawn from the fixed training ranks and Never. Consequently the prescription and all weighted replacements have the same distribution of first coalitions exactly when the four displayed win probabilities equal $z_i$. These are four rowwise equalities for the normalized weighted tests. The tests at individual ranks need not be separately obedient. No ties occur in either physical outcome. Thus one prior zeros all 56 weighted coordinates for **every** original table. When weights depend on training, this deduction applies if the four equations hold with the weights evaluated at the actual induced observation. The inverse procedure below assumes static cyclic weights.

## An exact test from the two endpoints of the allowable bins

For fixed quantiles, $\phi_i$ decreases continuously from $a_i$ to zero. Define
$$
 f_i(x)=\frac{1-x}{\phi_i^{-1}(x)},\qquad 0<x<a_i.
$$
It increases strictly from zero to infinity. In fact, at $x=\phi_i(s)$, the derivative of $(1-\phi_i(s))/s$ has numerator $\phi_i(s)-s\phi_i'(s)-1<0$, since $(1+t)e^{-t}\le1$ and $a_i<1$. The endpoint limits use $a_i<1$ and positivity of every selected logarithmic quantile $-\log(1-u_{i+1,r})$. Thus each rate equation is equivalent to $z_{i+1}=f_i(z_i)$, with cyclic indices. Choosing any weighted quantile later weakly increases $f_i$ pointwise because it decreases $\phi_i$ and its inverse.

First fix rows 0, 1, 2. There is exactly one list $z$ satisfying their equations and normalization. To see this, vary $z_3$ from zero to infinity, obtain $z_2,z_1,z_0$ successively through the three inverse maps, and solve $\sum_i z_i=1$. The sum is continuous and strictly increasing from zero to infinity. Compute the remaining discrepancy
$$
 D=f_3^{-1}(z_0)-z_3.
$$
It is continuous in every selected quantile, by continuity and strict monotonicity of the inverse maps and the normalization equation. Its zero is exactly the remaining rate equation, including the required inequality $z_3<a_3$.

Moving any quantile later weakly decreases $D$. For row 3 this follows directly from its inverse map. For a change in row $i<3$, consider the new normalized chain. If $z_0$ increased, the unchanged chain up to $i$, the weakly larger modified map and the unchanged subsequent maps would make *all* rates increase. This contradicts normalization. If $z_3$ decreased, reversing the maps backward gives the symmetric contradiction because the modified inverse map is weakly smaller. Therefore $z_0$ cannot increase and $z_3$ cannot decrease.

Evaluate $D_{\rm early}$ with **all** positively weighted quantiles at $(r-1)/N$ and $D_{\rm late}$ with all at $r/N$. An admissible positive exponential race as above exists if and only if
$$
 D_{\rm early}\ge0\ge D_{\rm late}.
$$
Necessity is monotonicity. For sufficiency move all chosen quantiles from their early endpoints to their late endpoints along a common linear interpolation, and use continuity. The single-successor permutation ensures no donor's quantile placements are independently prescribed by two different rows. The test uses two one-dimensional monotone normalization equations and one-dimensional inversions of known strictly monotone functions. A failure of the endpoint test excludes precisely this family of private races with deterministic training quantiles and exact cancellation. Mixtures over different training observations and other absorbing calendars remain available.

## A cyclic rule passing at every resolution

For an explicit example fix the rates $(24,16,3,7)/50$ and copying probabilities $(27,44,34,45)/50$. Let
$$
 v_i=1-(z_i/a_i)^{z_{i+1}/(1-z_i)}.
$$
At resolution $N$ the specified tester copies successor rank $\lceil Nv_i\rceil$ with probability $a_i$ and otherwise chooses Never. Every $v_i$ is strictly between zero and one. The race construction at $u_{i+1,\lceil Nv_i\rceil}=v_i$ gives a simultaneous certificate for this rule even for $N=1$. This example chooses a tester from a race. The two-endpoint test above addresses the converse for independently specified weights and interior ranks.

For comparison, the limiting early-copy coefficients $x_i=a_i(1-v_i)$ lie respectively in $(.502,.503)$, $(.804,.806)$, $(.473,.475)$, and $(.318,.320)$. These rational interval comparisons follow by raising the defining rational powers to their positive integer denominators. Their cycle product $\prod_i x_i/(1-x_i)$ exceeds one. Thus the disjoint first-and-second-owner balance criterion fails for all sufficiently large $N$. The simultaneous-head residual criterion also fails there. In fact $v_3>.64>a_0$, so no feasible head count of owner 0 reaches the rank requested by row 3. Its test head mass is then zero, forcing the head count of owner 3 to be at most one. Working backward around the cycle and using $v_i>0$ gives all four head counts at most one. With zero test probabilities at that head the limiting tail early coefficients are still $x_i$. None of these comparisons uses any entry of the original payoff table.
