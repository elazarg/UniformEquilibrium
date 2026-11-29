# Independent check of the arbitrary-recipient W8 simplex

I checked the [normalized and capped simplex proof](../notes/ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md)
at SHA-256 `8826b2ce23c47d597ab9dd062a014eb9140acbdd5e73b0341348ba08f2882d00`
and its [rational box checker](../experiments/ASTRA_RECIPIENT_CONTINUUM__W8_NORMALIZED_RACE.py)
at `06ffe70b060b19171f69b4e44220fecc42cd7cc8f19076bdb2a92822cf1a05b5`.
Both simplex arguments give the claimed original uniform-equilibrium
payoffs under their respective tests. The change of coordinates, capped
best-response condition, and their arithmetic are ordinary mathematics.
The first three reward rows are fixed; the conditions on the fourth row
are essential to the statements checked here.

The two core indifferences follow by solving independently for $x$ and
$y$ against their true successor values. In normalized units the exact
passive receipt of 3 is $x-6y/5+\delta xy$, including its original reward
on $01$. Substitution of the two indifferences cancels the constant terms
in each transformed error. I independently substituted the rational
formulas into both transformed errors and both survival identities,
including 189 exact numerical checks across a product grid. For the
lower bound on $-E_3/r$ the losses from the $b$, $a$ and $ab$ terms are
at most $(1-r)B(12/5-7r/5)$, $(7/20)A(1-r)(1-2r)$ and
$(14/25)(2-r)AB(1-r)(1-2r)$ respectively. Factoring the remaining
positive quantity gives the stated $D$. Its derivative times
$(1-2r)^2$ is decreasing, so an interior extremum cannot be a strict
minimum. Both survival multipliers use nonnegative hazards and their
logarithmic bound yields the claimed divisor $1+3R$.

I inspected the exact rational interval operations and ran the checker
with Python bytecode writing disabled. Both legs passed, with 9 and 6
boxes on their rectangles and 23 and 5 intervals on the upper edges.
For each $D$ endpoint the upper-face test bounds the convex function
over the whole budget interval by its two endpoints. The possible
negative part of the enclosing $\phi$ interval causes no omission.
Summing $E_3$ in chronological order gives a negative contribution at
least $dR$ after division by total survival, which is bounded below
uniformly in $N$. This supplies the upper $R$, lower $c$ and upper $p$
exclusions. On the small $p$ face the same inequality bounds $R=O(p)$
and charges all discarded products by $O(p^2)$; $s/p$ stays bounded
away from zero. The resulting strict positive $37s/42$ term survives
the seam limit. At $c=1$ the estimate $1.4R\le Z_e$ yields $p\le37/632$.
All assigned passive receipts there are nonpositive when $k\le6/5$.
The value after the first positive row is at least $(7/5)r/(1-r)$,
forcing $r<1/8$. Its actual Quit offer gives the claimed multiplier
sign. For $k\ge6/5$ the stationary diagonal endpoint has absorbed
passive payoff $(k-6/5)/2$, so the claimed sign reversal works. On
the positive-offer interval the endpoint $1/8$ exceeds the necessary
passive payment strictly at $p_c$ and the stated tie and telescoping
argument applies.

For the capped multiplier map, $\lambda=-L$ would assign every date
$m$ and violate the total constraint. At $\lambda=L$ all dates are
zero and its constraint forces $R=0$, which also forces $c=1$ and
contradicts $Z_b=Z_e>0$. The interior multiplier therefore recovers
the prescribed total $R$. At a cap the actual difference may exceed
the multiplier. The four-vertex inequality bounds the Quit offer by
$-b+6a/5-Kab$ exactly, and the signed transformed recursion bounds
the assigned Wait value below by the same expression up to the vanishing
seam loss divided by positive prefix survival. The resulting positive
surplus is charged once by a deviating deadline and in total by at most
$R$ times its maximum for the prescription. The stated example has
$-7/40-5b+a/6+20ab\le-7/40+a/6$ throughout its rectangle since
$20a\le 4.2<5$. It does satisfy the capped test.

In both arguments the two distinct positive solo movers uniformly bound
deleted-player survival. The physical finite-period schedules therefore
permit all private behavioral deviations and literal Never; taking
a subsequence of $p$ selects one original target before the requested
accuracy. I did not run Lean.

## The continuous interpolation and the first-impulse sign

I independently checked the two final sections starting with “A continuous
interpolation of full diagonal dates for large positive $u$” at notebook
SHA-256 `91a0bb98fd2e05250fbc28ad066d4daabbbf70eb425c0ac47c15e0b12e65a11d`.
The result at every fixed $(\alpha,\beta_0,k)$ with $\alpha<0<\beta_0$
and sufficiently large positive $u$ holds in the original game. I separately
derived the inverse relations and the adjacent-interval matching; a
related [explicit positive-price cone](../notes/CODEX_PRICE_SIMPLEX__GLUING_TWO_ORIGINAL_DIAGONAL_IMPULSES.md)
uses the same physical interpolation.

On a fixed compact interpolation chain away from the sure boundary,
$(1-H_0)Q-P_0>0$ gives $D^0(d,r)-d\ge c r$ wherever $d\ge Q(r)$.
Each completed positive hazard is at least the nonzero root and strictly
increases the demand, proving finite termination. The $u$-dependent
quantities $b,I$ are nonnegative and bounded by a constant times
$(d+r)/u$. On every positive-$d$ edge taking $u$ large keeps the
erased value after the left trim positive, including at its $r=0$
endpoint. The condition $I\le7D/8$ is exactly nonnegativity of the
right trim and has the needed margin away from the origin.

On the first interval the moving target $6b$ for 1 avoids the negative
erased value that a left trim would create. The surviving fraction from
the two closing solos is $1-9\tau$, so the incoming core is precisely
$W=14\tau+6b(1-9\tau)$. The right trim gives
$(6+W)D=96\tau+W+(16\tau-1)I$, reproducing the stated expression
for $\tau$. Near the origin the errors in all these formulas are
$O(r/u)$ relative to a limiting $D^0\ge c r$. The small-$r$ limiting
surplus slope is $74/275$ and the far limiting target exceeds the
passive maximum 4. The moving part of the core vanishes when
$Q(\rho)=0$, and all subsequent junctions preserve the total solo-0
survival by its core affine recursion. The resulting continuous surplus
does give an actual return with positive anchors.

For the opposite first-impulse sign, every positive hazard at a bad
simplex point exceeds $\rho$ because its assigned erased value is
nonnegative. Since those values increase and $Q$ is increasing above
$\rho$, the later positive hazards are at least the first one. I
checked the resulting affine upper bound on the full passive receipt
against the convex target $T$. The strict decrease of $G(s)/s$
makes the bound strictly negative relative to the target, also when
$G(\rho)=0$. All seven untested entries of row 3 enter at most a
bounded one-microdate error throughout these constructions.

For the same **fixed** $(\alpha,\beta_0,k)$ the negative exterior in
$u$ already follows from the literal pure $01$ test: $z=\beta_0-
\alpha/2+u/2$ eventually lies below $k$. The separate issue of
uniformity when the diagonal shape and $k$ vary is material.

## Uniform bounds away from the small-root endpoint

I checked the compact-residual and small-root sections against SHA-256
`996685c735da51417a36235622a632e35e3d99d14db1132223fac5b136d19c32`.
For every $a>0$, a single bound $M(a)$ controls the four indicated
prices of every possible failure whose sign-change root is at least
$a$. No size bound on any of the other seven erased entries is used.

In the upward orientation the stationary test at the positive root
bounds the passive price above, and the earlier strengthened simplex
exclusion bounds it below, uniformly once the root is bounded away
from zero. In the partial interpolation $d-Q=H_0(D^0-Q)-F$, so
$b/H_0=O(1/u)$ uniformly even close to a sure hazard. This gives the
stated absolute error in $D$ from its exact denominator and numerator.
On a positive-$d$ edge bounded away from zero, no cumulative
approximation over its full prefix is involved. For the floating
first interval the direct near-zero bound on $-P_0$ and the bound
$D^0\ge(1-H_0)(-Q)/H_0$ elsewhere give relative errors uniformly.
If tiny positive $d_1$ occurs, the first subsequent full demand at
least $\epsilon$ is still $O(\epsilon)$ when $L$ is bounded away
from zero: the corresponding root changes by at most
$\epsilon/(L\rho)$ and the rational passive demand has bounded
derivative on that compact proper interval. The preserved head
receipt of at least $2\rho$ then gives a strictly positive starting
surplus. The resulting threshold in $u$ is independent of the
number of canonical pulses.

For roots near $1/2$, the strict rational margins in the normalized
simplex proof persist for $k$ just above $6/5$. In particular the
normalized signed error extends continuously after division by $r$;
the new constant in its previous bound changes by $o(1)$ uniformly
on those compact one-date rectangles. The upper $p$ and $R$ tests
have strict compact margins, and the lower $c$ estimate is linear
and strict in $p$. On the $c=1$ face, $-P/(rH)\ge7/5-o(1)$ still
holds uniformly through the previous total cap $2/5$. Direct division
of the upper-payoff inequality by $p>0$ gives an upper bound for
$R$ strictly below $1/5$. This is uniform in the joining prices and
excludes a positive multiplier when the first positive root is at
least $1/5$. The remaining lower bound on such $k$, and the
stationary upper bound $\delta<.7/\rho$, exclude an entire
neighborhood of $1/2$.

Finally the substitution $r=\rho/2$ in the upward stationary
residual gives its displayed strict bound on $L$ once $\rho\ge a$.
For $L\to0$ the endpoint bound $\delta\le7/5+L(1/2-\rho)$ keeps
$d_1(\rho)$ positively separated from zero, removing the only
small-demand step that needed a lower bound on $L$. In the downward
orientation failure of the positive return at $\rho$ bounds the
passive price below; the stationary endpoint controls $L$ from above.
The previously checked piecewise increasing inverse has uniform
one-sided derivative bounds including at $L=0$. Extracting the
fixed-table target and the tail error never requires one horizon
valid throughout the parameter family. This verifies the boundedness
theorem in ordinary mathematics. It leaves the bounded boxes and the
small-root regimes undecided.
