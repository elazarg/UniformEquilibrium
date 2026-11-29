# A third clock, a tie, or a reciprocal timing response on the W19 triangle

At any positive globally minimizing W19 four-finite annotation there is one simultaneous selection of four private cap replies with the following alternative. Either two players' changed timing intervals meet at a tie or straddle an unchanged rival's first clock with positive probability, or some pair on the directed singleton triangle $01,12,20$ increases the other's original best-response gain in **both** directions. In the second alternative strict interlacing of their before and after clocks before absorption has positive probability. All four prescribed and four replacement clocks belong to the same approximating physical calendars. The selection uses full-response gains. A terminal equilibrium for the whole class remains open.

## Selecting the four replies

Write $m>0$ for the globally minimal largest debt at a fixed native strict W19 table bounded by $M$. At the specified minimizing annotation all debts equal $m$, the caps $b_i$ exceed $m$, and $c_i=m/b_i$ satisfy $\sum c_i\le1$. These are the [one-head repair and harmonic inequalities](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md). Approximate this annotation by four finite-support clocks $D_i$ on each calendar, truncating finite tails by coupling if necessary. On a given calendar reserve a vacant date beyond all original supports. Every original pure cap test is represented by the finite dates up to and including this vacant date. Every still later test, including Never, is equivalent to the vacant date for any comparison with at most one *other* clock replaced: two unchanged rival clocks are surely finite by the original last date.

Take $t=t_n\downarrow0$ slowly enough that errors of the original payoffs and caps are $o(t)$. Define the finite menu $A_i$ of pure tests within $100Mt$ of player $i$'s actual cap. For $B_j$ and $C_i$ privately chosen on the same calendar let $K^i_{ji}(B_j,C_i)$, for $j\ne i$, be the rectangular difference of player $i$'s payoff, evaluated with both replacements minus the two single replacements plus the original. It is bilinear in the two replacement distributions (the original laws are fixed and each distribution has mass one). Put $a_i(B_i)=U_i(B_i,D_{-i})-U_i(D)$.

Choose any nonnegative $\eta_i$ summing to one and any $B_i\in\Delta A_i$. Switch each independent clock with probability $t\eta_i$ to $B_i$. Up to an error $O(Mt^2)$, uniformly over pure tests and choices, terms with at least two switches can be discarded in the first-order expansion. For a fixed receiver test, subtract its prescribed payoff after the changes. The slope equals $-\eta_i a_i(B_i)+\sum_{j\ne i}\eta_j K^i_{ji}(B_j,C_i)$. Gains change by at most $4Mt$ by coupling, so every maximizing test originally has shortfall at most $8Mt$. Its first-order terms are represented in the finite menu, including the vacant-date equivalence above. The resulting true debt of $i$ is therefore at most $m+t v_i+o(t)$ with
$$
 v_i=-\eta_i a_i(B_i)+\max_{C_i\in A_i}\sum_{j\ne i}\eta_j K^i_{ji}(B_j,C_i).
$$
This upper bound drops the original shortfall of the maximizing test. The uniform error does not require that every outgoing offer in $A_i$ sustain the new cap.

Prepend the independent row of hazards $t(v_*-v_i)/b_i$, $v_*=\max_i v_i$. All slopes are bounded uniformly. At this new row Wait strictly attains every true cap because original caps are bounded away from zero and the Quit offers tend uniformly to zero. The exact head-debt formula and expansion in [the common-mark proof](ASTRA_COMMON_MARK__FULL_RESPONSES_AT_EVERY_GLOBAL_MINIMIZER.md) now bound every actual output debt above by $m+t\Psi(v)+o(t)$ with
$$
 \Psi(v)=\max_{\lambda_i\ge c_i,\ \sum\lambda_i=1}\sum_i\lambda_i v_i.
$$
Here the input debts only have the displayed upper bounds; their coefficients in the exact formula are nonnegative. Global minimality implies $\Psi(v)\ge-o(1)$, uniformly for every choice of mover.

The mover simplex consists of all distributions on labelled pure pairs $(j,B_j)$, equivalently the $\eta_j$ and conditional distributions used above. The tester chooses a distribution on labelled pure pairs $(i,C_i)$ with marginal $\lambda_i\ge c_i$. These compact convex polytopes have a bilinear payoff, whose maximum for a fixed mover is precisely $\Psi(v)$. Finite minimax thus gives a *single* tester distribution $\lambda_i\rho_i$ at each calendar that guarantees at least $-o(1)$ against every mover. All marginals are positive. Choosing a pure mover label $i$ with conditional law $\rho_i$ gives, for each $i$ simultaneously,
$$
 \sum_{j\ne i}\lambda_j K^j_{ij}(\rho_i,\rho_j)
 \ge \lambda_i m-o(1).                                      \tag{1}
$$
Indeed the shortfall of $\rho_i$ is at most $100Mt$. All private clocks can be drawn independently: the minimax pairing only proves the inequalities and does not prescribe a public randomization. Extract limits of the multipliers, the finitely many cross gains and the timing statistics below. Each selected replacement attains its original full cap in the limit.

## Where a cross gain can come from

For pair $i,j$ draw the four deadlines $D_i,\rho_i,D_j,\rho_j$ and let $r$ be the earliest of the other two original clocks. Write $[a_i,b'_i]$ for the sorted pair of own before and after dates, and $s_i$ for $+1$ on postponement or $-1$ on acceleration; a degenerate interval contributes zero. Use the analogous notation for $j$. For nondegenerate intervals let $l=\max(a_i,a_j)$ and $h=\min(b'_i,b'_j)$. The contact event counted here requires $l\le h$ and $r\ge l$, and additionally either $r\le h$ or some endpoint of $i$ equals some endpoint of $j$. Thus the contact can be an unchanged clock in their joint interval, or a same-date tie between original or replacement clocks at this interaction.

The rectangular difference vanishes pointwise if $r<l$ or the intervals are strictly disjoint: some player's change then has no effect on the difference between the other player's two options. Off the contact event, a remaining interaction has $r>h$ and four distinct endpoints. In every corner of the rectangle an owner of the pair stops before $r$. The only possible winners are the two singleton players. For receiver $j$ its payoff at each corner equals $G_{ji}\mathbf1_{i\text{ first}}$. For receiver $i$ it equals $G_{ij}\mathbf1_{j\text{ first}}$. The signed difference for the first indicator is
$s_i s_j$ on $a_i<a_j<b'_i<b'_j$, its negative on $a_j<a_i<b'_j<b'_i$, and zero on nesting. Denote the expectation of this quantity restricted to the clean region by $z_{ij}$, taking $i<j$. The complementary indicator has opposite difference. Consequently, in the limit, for contact probability $p_{ij}$,
$$
 |K^j_{ij}-G_{ji}z_{ij}|\le4M p_{ij},\qquad
 |K^i_{ji}+G_{ij}z_{ij}|\le4M p_{ij}.                       \tag{2}
$$
These statements concern actual before and after dates at each finite index, so that the limiting probability of contact is well defined by extraction even when dates escape.

## Cancellation of the three spokes

In W19 the undirected spokes $03,13,23$ have equal signs in the two directions; the triangle edges $01,12,20$ have opposite signs. Choose positive $w_i$ satisfying $w_iG_{ji}=w_jG_{ij}$ on the spokes by starting at vertex $3$ and setting the three other weights. Multiply (1) by $\lambda_i w_i$ and sum. The lower bound in the limit is $m\sum_i w_i\lambda_i^2\ge A=m\min_i w_i/4$. In the clean contribution from (2) every spoke cancels exactly. Each triangle pair contributes
$$
 \lambda_i\lambda_j(w_iG_{ji}-w_jG_{ij})z_{ij}.
$$
Let $W=\max_i w_i$, $g=\min_{i,j\text{ adjacent on triangle}}|G_{ji}|$, $z_0=A/(2WM)$ and $\delta=\min(A/(8WM),g z_0/(8M))$. If any contact has limiting probability at least $\delta$, the first alternative holds. Otherwise the total error in the weighted sum is at most $4MW\delta$ using $\sum_{i<j}\lambda_i\lambda_j\le1/2$. The clean triangle contributions consequently sum to at least $A/2$. Some triangle pair has $(w_iG_{ji}-w_jG_{ij})z_{ij}\ge A$, and hence $|z_{ij}|\ge z_0$. Opposite signs on this edge imply that **both** clean cross gains are positive and at least $g z_0$. By (2) the *true* cross gains in both directions are at least $g z_0/2$ for these same replies in the limit.

Thus a configuration supported only by clean interactions on the three spokes is excluded. A crossing on the opposite-sign triangle has the required sign to reinforce both responses. The argument also permits contacts involving an unchanged third clock or simultaneous stops with arbitrary higher rewards. Neither surviving case alone yields a physical return or an equilibrium.

## A bounded sequence of actual improvements for the triangle pair

Fix the opposite-sign pair $i,j$ found above on the common subsequence. Keep the other two clocks prescribed throughout. On each finite calendar write $u_l(X,Y)$ for the actual payoff to $l$ on replacing $D_i,D_j$ by independent $X,Y$. All other clocks stay fixed. Start at the physical double replacement $(\rho_i,\rho_j)$. Set $\alpha=|G_{ji}|/(|G_{ij}|+|G_{ji}|)$, $\beta=1-\alpha$, and $e=\min(\alpha,\beta)>0$. Thus $\alpha G_{ij}=-\beta G_{ji}$. At a visited corner $(X,Y)$ define $p(X,Y)$ by the same contact event as above, drawing $D_i,X,D_j,Y$ independently with the same two unchanged rivals. Formula (2) holds pointwise in calendar index for these mixed replacements, so
$$
 |\alpha K^i(X,Y)-\beta K^j(X,Y)|\le4M p(X,Y).
$$
Here both rectangular differences use $(D_i,D_j)$ as their base even at later steps. No assertion about unvisited corners is required.

Stop on a visited contact probability at least $em/(32M)$. Otherwise, if one of the pair has full debt greater than $m/2$, replace its clock by an actual pure best response to the other three current clocks. An optimum exists among finite deadlines up to the last date of the two fixed finite-support rival clocks plus one. Any later deadline is equivalent. This gives another actual corner, with a strict monetary gain greater than $m/2$ for the switching owner. If neither member has that much debt, stop.

For the step count use the scalar
$$
 P(X,Y)=\alpha[u_i(X,Y)-u_i(D_i,Y)]
        +\beta[u_j(D_i,Y)-u_j(D_i,D_j)].
$$
It lies between $-2M$ and $2M$. On a change of $X$ its increase is exactly $\alpha$ times player $i$'s monetary improvement. On changing $Y$ its increase differs from $\beta$ times player $j$'s improvement by the difference of the two visited corners' values of $\alpha K^i-\beta K^j$. Thus every step between two below-threshold corners increases $P$ by more than $em/4$. Within at most $\lceil16M/(em)\rceil+1$ changes the algorithm reaches a contact or both debts are at most $m/2$. On the latter branch a fixed $\epsilon>0$ depending on this table and pair forces an outsider debt at least $m+\epsilon$. Indeed the closed subset of the compact four-finite payoff/cap carrier with both pair debts at most $m/2$, when nonempty, has minimum largest debt strictly above $m$ by four-way balance of all global minimizers. A pair member cannot realize that largest debt.

This path uses actual unrestricted best responses on each new calendar. Its two prescribed endpoints are full private profiles, and the contact statistics compare each visited corner against the original minimizing approximant. The final outsider test may have been suboptimal at the original source. That prevents a conclusion of renewed descent at a global minimum.
