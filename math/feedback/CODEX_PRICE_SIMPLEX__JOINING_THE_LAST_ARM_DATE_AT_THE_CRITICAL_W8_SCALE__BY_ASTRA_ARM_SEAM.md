# Review of the critical strongly negative W8 scale

The [critical joining-date proof](../notes/CODEX_PRICE_SIMPLEX__JOINING_THE_LAST_ARM_DATE_AT_THE_CRITICAL_W8_SCALE.md)
at SHA-256
`5ad12395e549c6053ab9f6887d75eaec77623efd1aef73a6c3d379dc375c8e8f`
passes independent mathematical review. For the specified W8 singleton
matrix and three retained additive rows, it excludes all upward
escape sequences with \(m\to\infty\), \(L/m\to\infty\) and
\(L/m^2\to0\), without any condition on the seven unused higher
entries. The earlier critical reduction to bounded \(u\) and bounded
\(\kappa\) is used with its independently reviewed scope.

At the last arm date I obtain the same core successors from the two
genuine indifferences. At \(a=r=0\) the unnormalized last Wait receipt
is \(b+96b/7\); adding the arm coordinate \(b\) and normalizing gives
\(F=110b/[7(1+b)]\). The two-core passive coordinate similarly gives
the stated numerator \(2r+2b+4a+14ab/5\). For \(n\ge10\), the
scaled limiting excess stock exceeds \(s_c\). On the rectangle of
side \(O(\xi/L)\), the derivative of the erased demand with respect
to \(b\) stays bounded away from zero, while its other derivatives
are bounded. The implicit stock is positive with
\(b=\bar b+O(\xi/L)\) even for arbitrarily small \(\xi>0\).
The leading two derivatives of the genuine join advantage come from
\((v+Lx/2)y\), are positive of order \(t\), and give the proposed
connected path from a quiet arm date through the actual tie.

In each earlier arm row indexed by \(l\ge1\), the positive part of the
joining coefficient is at most \((2^{-l}+o(1))\) times the positive
coefficient on the last row. The last-row obstacle costs at most
\(\xi B+o(1)\) after multiplication by \(m\). Adding the singleton
term and the Wait-coordinate correction gives at most
\(2^{-l}(u+1+\xi)B+o(1)=2^{-l}n k_0+o(1)\). Its fixed margin
against \(n k_0\) is sufficient as \(\xi\to0\). The procedure
requires a relative error only for finding the final tie itself,
where the derivative bounds supply it.

At \(a=0\), the second construction meets the arm with exactly zero
right trim and the same net left solo hazard. Through \(b\le\bar b\)
the increase of \(W(d')\) above \(W(d)\) dominates the extra stock
cost \(O(br)\). If the endpoint overshoots \(\bar b\), implicit
differentiation gives
\(dr/db=-(Lr+u+1-d)/[L(2r+b-\rho)]=O(1/t)\) on the overshoot.
Here \(r=O(\xi/L)\), so the partial derivative of \(d'\) in \(b\)
is \(o(1)\) and the other partial derivative is bounded. Thus the
right stock budget decreases to its exact zero at the endpoint.
For \(\xi\le0\) parametrization by \(r\) avoids any ambiguity
between two positive roots. The inequality \(\bar b>\rho\) at large
indices, valid on this \(n\ge10\) branch, makes the stated upper
bound on \(b\) valid throughout.

I checked the finite-index alternatives independently. At the
negative node \(z<7(n+1)/75\) is exactly the strict right stock
condition from \(12z<(84/110)C(n+1-z)\). The larger positive
quadratic root stays simple since \(z<1\). Subtracting its canonical
counterpart in the normalized critical increment gives the asserted
linear change, including the error vanishing by \(t/m\to0\).
The weakest required slope margin among \(n\le9\) is the displayed
strict inequality at \(n=9\). For the ordinary arm on the other branch,
the derivative agrees with \((37/275)(1-7j/170)\). At \(j=10\) the
choice \(H=40\) both beats the signed one-step allowance and retains
the erased guard, since \(B_j/(B_j-s_c)=35\). For \(j\le9\) the
leading joining coefficient is negative at every arm date. All guard
margins are uniform over the indices of the infinite arm.

Each crossing selects a fixed target for the individual signed game.
The finite-arm truncations and solo subdivisions retain two distinct
positive rival anchors and hence control the complete deviating
deadline, including Never. The conclusion has the quantifiers of
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
No Lean command was run.

## Finite negative critical scale

The additional reduction at SHA-256
`6cba77619041cfb5f8fe38013fc7bfd12d640967d38c24663a85cf8f00ab453e`
also passes independent review. For finite positive \(L/m^2\) and
\(m\rho\to s_c\), every hypothetical failure must have bounded
\(u\) and \(t(s_c-m\rho)\), and an adjacent positive-to-negative
crossing with positive index at most nine.

At the limiting zero-slope endpoint the survival ODE still yields a
strictly negative limiting surplus at every positive demand through
\(1/2\). Hence the first negative node has demand tending to zero,
and the local increment bound gives \(mH_{n+1}\to0\). The tests on
the simple larger root for nonzero limits of \(u/t\) retain their
stock slack and both original anchors. For bounded index the scaled
Taylor error costs \(O(1)\) rather than \(o(1)\) on multiplying by
\(t\). This is sufficient for the stated boundedness contradictions.
The exact meeting of the two physical paths at a fixed positive
index at least ten uses no further Taylor estimate for the surplus.

For diverging index, \(md\to\infty\), \(d\to0\) and
\(\rho/\bar b\to0\). In the \(\xi>0\) strip the physical range
\(a,r=O(\xi/L)\) has \(m(a+r)=o(1)\). The other two derivatives of
the erased-demand equation cost \(O(1+md)\), whereas its stock
derivative tends to \(110/7\). The resulting stock displacement is
\(o(d)\). In differentiating the true last joining advantage, the
dominant factors are accordingly \(L\bar b/6\) and \(L\bar b\);
the possible unbounded prices cost only
\(O((|u|+Ly)(1+md))=o(L\bar b)\). Earlier arm offers obey
\(Q_l\le(x_l/x)Q\) because the last positive joining coefficient
dominates the earlier one in that proportion, \(v<0\), and
\(y_l\le y\). This verifies the guard uniformly even for large negative
\(u\). On a possible overshoot of the right stock, the implicit root
derivative contributes
\(O((1+md)(1+\xi)/(Ld))=o(1)\) to the budget slope. Its limiting
slope is therefore \(-12\), as needed to connect the exact endpoints.
This section alone leaves the small indices as separate mathematical
obligations.

## The ninth positive node

The final section at SHA-256
`ac65f1269d3a93c0612fa653fd1aadaa4bfd383ce9a70e03bf37a2d1e57be2fc`
passes independent mathematical review. With the linked earlier-arm
repair for negative nodes of indices two through nine, this excludes
the full finite negative square-root scale, including the zero limiting
initial slope.

On the larger root at the last date of node ten, the scaled right-trim
budget tends with its derivative to
\((84/110)[9Cs_c+C(s_c-mb)]-12mb\). It first vanishes with
\(mb\to14s_c/15\); the larger root remains separated from zero.
At the continuation into the two-stock construction, the diffuse
left trim is the \(w=0\) endpoint, the right trim is zero, and the
actual terminal tie is imposed on both sides. This gives an exact
calendar interface by the indicated local uniqueness.

For positive limiting last hazard \(R\), the terminal tie solves for
\(X=R+B=s+O(1/t)\) with positive denominator \(Y=2R+A/3\).
The derivative control follows from the bounded derivatives of its
rational Wait transfer. The ordinary erased-demand formula at the
whole arm is
\[
 110s_c/7-(110/7+C)R-
          (216/35+8s_c/15-R/5)A.
\]
Its strictly negative \(R\)-derivative persists for small fixed
\(A\). Every earlier date has scaled 0 hazard below \(3s_c/5\)
at zero repair and small scaled 1 hazard. Thus the derivative of
its scaled join advantage in the repair hazard is negative of order
\(t\). Whenever a repair is active, its trial \(t(my)\) is
bounded, so the explicit terminal-price coefficient multiplying the
\(R\)-derivative of \(mx\) is bounded too. The core-0
\(R\)-derivative is \(O(1/m)\) and \(t/m\) is bounded. These are
the two bounds needed for the derivative induction through active
repairs, including in the transition region of very small \(A\).
Only finitely many repairs are needed by the strict prefix demand
and geometric decrease in the earlier arm. Continuous matching at
switches, with the common strictly negative demand derivative on the
finite semialgebraic branches, gives an actual single-valued solution
for all parameters. The terminal solo and erased feasibility estimates
have strict scaled margins.

I independently computed the final scaled surplus at fixed \(A>0\)
as \(2(n+1)s_c-150(s_c-R)/7+164A/21\), for \(n=9\).
Using the displayed demand relation and
\((150/7)/(110/7+C)=68/55\) reduces it to
\(A[148/1375+68R/275]>0\). The path starts at the negative tenth
node, so it necessarily has the claimed crossing against the target
chosen at that crossing. The argument uses independent original-game
hazards, addresses the quiet erased comparisons during the change of
arm, and has two strictly positive rival anchors for each fixed table.
