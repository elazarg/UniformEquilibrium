# Admitting a charged outsider while repairing an opposite-sign W19 pair

Let $m>0$ be the global four-finite minimum of largest native regret on a strict W19 table of reward bound $M$. At the repaired endpoint of the [timing-crossing alternative](ASTRA_CROSSING__A_THIRD_CLOCK_OR_A_RECIPROCAL_W19_TRIANGLE_RESPONSE.md), owners $i,j$ are an opposite-sign pair in the triangle $012$, with both full debts at most $m/2$. The following construction starts on any actual finite-support calendar with these two debt bounds. Write $E_i,E_j,D_k,D_l$ for its four independent clocks. A compactness gap $\epsilon>0$ depending only on the table and the pair ensures at least one of the two outsiders, say $k$, has full debt at least $m+\epsilon$. Indeed if the closed set of four-finite payoff/cap limits with both pair debts at most $m/2$ is nonempty, it is disjoint from the compact set of global minimizers, where all four debts equal $m$. This same gap applies at the end of the construction.

Choose an actual pure cap reply $B$ for $k$ on this starting calendar. Keep $D_l$ fixed throughout. Move $k$ continuously along its private segment $D_k(s)=(1-s)D_k+sB$ for $0\le s\le1$. The pair starts at $X=E_i,Y=E_j$ and is allowed to change at pauses of the segment. All profiles and optional tests use independent clocks. The following alternative holds on this single calendar.

* At a visited rectangle two before/after timing intervals have a same-date endpoint tie or contain an unchanged rival's earliest clock in their overlap, with the positive thresholds below.
* Otherwise the full segment is completed, $k$ plays $B$ surely, and both pair debts are again at most $m/2$. Either $l$ has full debt at least $m+\epsilon$, or a new exact cap test $C$ for $k$ at this end beats $B$ there by at least $m+\epsilon$. In the latter case one of a bounded number of actual pair repairs accounts for a definite increase in the advantage of $C$ over $B$. Its reverse interaction has the W19 sign specified below unless a contact occurs.

## Continuous segment and bounded repair count

At fixed $s$ use the contact definition and pair potential from the crossing proof, now with base pair $E_i,E_j$ and unchanged rivals $D_k(s),D_l$. Explicitly write $u^s_a(X,Y)$ for a reward on this calendar and put
$$
 P_s(X,Y)=\alpha[u^s_i(X,Y)-u^s_i(E_i,Y)]
 +\beta[u^s_j(E_i,Y)-u^s_j(E_i,E_j)],
$$
where $\alpha=|G_{ji}|/(|G_{ji}|+|G_{ij}|)$, $\beta=1-\alpha$, $e=\min(\alpha,\beta)$. The potential is bounded by $2M$ in absolute value. For fixed $X,Y$ it changes by at most $4M|s-s'|$: each payoff has variation at most $2M|s-s'|$ by coupling the one moving outsider clock. Hence the total of the absolute variations *during the ramp portions* is at most $4M$, even as the pair revises its clocks between portions.

With both pair debts at most $m/2$, ramp until $s=1$ or the first pair debt reaches $3m/4$. At $s=1$ also invoke the repair procedure if a debt exceeds $m/2$. During each ramp both debts are $4M$-Lipschitz by coupling prescriptions and all pure tests, so each completed threshold-crossing ramp has length at least $m/(16M)$. At a repair pause keep $s$ fixed and, while a pair debt exceeds $m/2$, change that player's clock to an actual unrestricted best reply. The two fixed rivals for this repair include the finite-support $D_l$, so a finite pure optimum always suffices. Each repair is a physical segment, interpolating the old and new clocks privately. Only its endpoints are needed for the gain calculation.

Stop for contact probability at least $em/(32M)$ at a visited corner, computed with $E_i,X,E_j,Y$ and the two currently unchanged rivals. Otherwise the crossing estimate gives a potential increase greater than $em/4$ for each complete pair repair: an $i$-repair has exact change $\alpha$ times its gain; a $j$-repair has error at most $8M$ times the larger endpoint contact probability. This is the bound on the difference of the two rectangle errors. Along a ramp the contact probability at fixed pair laws is affine in $s$, and along a single repair at fixed $s$ it is affine in that replacement law, so the endpoints also suffice to test the segment. All finite prefixes of the procedure obey the same potential budget. The total positive increments from successive repairs are at most $8M$, by the $4M$ potential range and the total $4M$ ramp variation. Thus in the absence of contact there are at most $N=\lceil32M/(em)\rceil$ repairs over the **whole** admission. The ramp length bound excludes infinite restarting. The terminal pair debts satisfy the required bound even if the last ramp reached the endpoint strictly between the two debt thresholds.

## Which calendar change paid for the new test?

If $l$ does not carry the compactness gap at this end, $k$ does. Pick its actual pure maximizing test $C$. With $i,j,l$ fixed, the difference of the offers to $k$ at $C$ and $B$ is independent of $k$'s own prescribed clock. At the starting pair this difference is $-h$ with $h\ge0$ its original shortfall against $B$. At the terminal pair it is at least $m+\epsilon$ because $B$ is now the actual prescription. The difference is constant throughout every ramp portion. Its increments telescope over at most $N$ genuine pair repairs, so one repair made by $a\in\{i,j\}$ increases it by at least
$$
 \kappa=(m+\epsilon+h)/N .
$$
In particular this branch has at least one repair. The increment $K^k$ is the exact rectangular difference for $a$ changing from its pre-repair to its post-repair clock and $k$ from $B$ to $C$. The other pair owner and $l$ are fixed exactly as at that repair. This cross comparison uses fresh test $C$ on the previous calendars, without asserting it originally attained the cap.

Let $p$ be the contact probability in this particular rectangle, and $K^a$ the difference in the same four corners evaluated for the repairing player. With $R=G_{ak}/G_{ka}$ the [singleton crossing identity](ASTRA_CROSSING__A_THIRD_CLOCK_OR_A_RECIPROCAL_W19_TRIANGLE_RESPONSE.md) gives $|K^a+R K^k|\le4M(1+|R|)p$. Thus either
$$
 p\ge |R|\kappa/[8M(1+|R|)]
$$
or $K^a$ has sign $-\operatorname{sgn} R$ and magnitude at least $|R|\kappa/2$. When $k$ is the third triangle owner the new test strengthens the profitability of this specific repair relative to $B$. When $k=3$ it weakens that profitability. The contact probability here is for the comparison between the old and new cap tests, with the actual repair's two other clocks unchanged.

At intermediate repair points the other member's debt can increase. The construction guarantees the pair bound again after a completed repair phase, and keeps all full caps throughout. A charged fourth owner may already have been indebted at the start. The fresh-test alternative concerns an increment of incentives on a visited rectangle and does not guarantee that the outsider will accept the final prescription. Repeated admissions could change previous calendars and their cap tests. A return closing this remaining case has not been established.
