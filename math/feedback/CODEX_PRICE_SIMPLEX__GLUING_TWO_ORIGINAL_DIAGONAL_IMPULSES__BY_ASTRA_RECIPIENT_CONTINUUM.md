# Independent check of the W8 sign-changing impulse cone

I checked the [finite-price cone proof](../notes/CODEX_PRICE_SIMPLEX__GLUING_TWO_ORIGINAL_DIAGONAL_IMPULSES.md)
at SHA-256 `41893aa04428c645d83572a8099d2a64ccaa80f10fba270f4b76bb848c3271b2`.
Its cone inequalities suffice at every passive price for the original
uniform-payoff contract, with the other seven higher prices arbitrary.
This review covers the proof in ordinary mathematics.

On the exceptional simplex face every positive date has $Q(r)>0$
and hence $r>\rho$. The chronological rise in assigned Wait value
is at least $-P(r)/H(r)$ when $\delta\le7/5$. Its increase per unit
hazard is strictly increasing in $r$. The bound for the tail after
its first positive date therefore uses the correct price $g(\rho)$
on every remaining pulse. If $F_1\le0$ the tangent bound at $d_1$
and monotonicity of $T'$ exclude an equilibrium with a positive
multiplier. The strict decrease of the divided one-impulse surplus
over the feasible interval accounts for the strict inequality at
the first physical hazard. When $\delta>7/5$ the proof separately
uses the stationary inequality at $\rho$, which indeed makes the
single-pulse surplus positive on its specified interval. The given
upper and lower tests for $\delta$ leave $d_1<.09$.

The succeeding diagonal demands increase by $F/H>0$ at their selected
roots and these roots lie in a compact interval away from blank.
The exit through $55/49$ consequently takes finitely many steps for
each fixed price. When $d_1<.03$, the inequality $4\delta\rho>7/5$
makes the passive numerator increasing after $\rho$. I obtain the
same upper bound $.067$ on a node reached from a demand below $.03$.
The first kept positive surplus is thus justified even if the initial
demand is arbitrarily small.

I derived the two-trim inversion independently from the core ties
and the erased offer. With normalized core stock $W$, the trim
equations reduce to
$D(6+W)=(55/7)W+[(8/7)W-1]I$ and exactly $D\ge8I/7$ for admissibility.
I recalculated the decimal inequalities with exact rational arithmetic,
including the worst lower kept demand $.03$, both pieces of the
$w$ estimate, the bounds $2.853$ and $3.3$ on the two price brackets,
the bound $D<2.1$, and the two surplus comparisons at the passive
price extremes. The erased value on the partial date is strictly
positive on the kept intervals, so the outward trim has no profitable
late diffuse-solo stopping opportunity. At an edge endpoint with
$r=0$, all three dates indeed compose to the single exhaustive solo
with the same initial state, and the finite central date satisfies
its own true comparisons. At $w=0$ the other endpoint is the next
full pulse. If $W$ passes through one early, the strict negative
surplus is already attained at the first such point.

Finally the first positive crossing fixes the data before subdivision.
Standalone solo-2 deviations can see an arbitrarily large reward at
$23$ only times their microhazard. All other fixed-period seam and
deadline bounds use the two distinct positive rival anchors and cover
literal Never. I found no mathematical objection; no Lean check was run.

## Downward sign changes

I also checked the added section “The opposite sign change at each
fixed diagonal shape” at
`e7aaa2e74dd8b84d914b4bfef29d9a2a84f8e7aafb9404c982f36aae14432aa8`.
It gives a bounded residual in $(k,u)$ at each fixed
$u+2v=\alpha>0>\beta=v+z$, for arbitrary seven untested entries.

The sign at the stationary endpoint indeed yields
$\delta<\beta+7/5$. The positive-offer interval at its nonzero root
removes sufficiently negative $\delta$. For the positive-$u$ return,
differentiating the displayed formulas for $D^0$ on each side gives
the asserted uniform lower bound, since both coefficients of $r^2/H$
are nonnegative even at the weak upper bound for $\delta$. They agree
at the crossing; a two-sided derivative at that point is unnecessary.
The exact expression for the forced 3 offer is
$Q+(w/6)(u+2Cr)=[Q]_+$. I independently obtained the stated $G$
by inserting $l=(W-I)/(6+W)$ into the erased solo transfer.
The root estimate makes every $Q\le0$ trim feasible and reduces the
core stock to at most one third its old value. At the first positive
row this stock is exhausted, and the strictly increasing positive
piece of $D^0$ gives a strictly smaller next hazard, so the process
cannot reenter the negative piece. The terminated common-zero case
preserves the same continuous iteration.

On the fixed table the continuation decreases by at least $cr$ on
the positive tail. Its future total hazard is thus bounded by its
incoming erased value divided by $c$, and that value contracts by at
least the displayed geometric factor. If the switch is delayed by
$j$ steps the first positive state's size is $O(3^{-j})$, so a
uniform bound on the residual series holds across the variable switching
date. The strict small-$p$ slope and upper endpoint yield the claimed
return. The same argument allows the bound on $u$ to be chosen
uniformly on any compact subset of $\alpha>0>\beta$: its roots stay
uniformly inside $(0,1/2)$, both coefficients remain bounded, the
passive interval can be chosen uniformly, and the involved rational
functions retain their strict derivative margins on each compact
closed piece. The error and period needed after choosing a particular
table may still be table-dependent.
