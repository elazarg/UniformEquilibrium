# Independent check of the one-sided W8 joining region

I checked the [one-sided price theorem](../notes/CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE.md)
at SHA-256 `f086eafbafb5c9ddfcd246f66a115a16e03f3dcf6a31bf1035333361c2b7fe82`.
The upper bounds $u,z\le7/2$ and $v\le18/5$ suffice at every passive
price, with arbitrary seven other higher entries of 3 for the three specified
additive rows. This review concerns ordinary mathematics.

The zero erased seam gives $35KXY=162X-275Y$ on the two-solo preparation.
Direct evaluation with rational arithmetic reproduced the three displayed
$R-T$ values at $(Y,k)=(.013,8),(.009,-8),(.01,-8)$. At fixed
$Y$, its increase with $k$ follows by differentiating the terms in $X$.
In particular the small root used at $k<-8$ still exists at each
finite, arbitrarily negative price. The seam inequalities
$R<Y+3X$ and $T>5(15Y-4X)/7$ force $X/Y>68/41$. The last-date ratio
$X(2+Y)/(Y(4+X))$ exceeds $(X/Y)/2$ since $X<2Y$.
It increases when prepending a date by factor $3(2+x)/(4+3y)>1$.
The rational last-date formula increases in $K$, and at $K=-53/25$
decreases in $Y$. Its lower endpoint on $[-8,8]$ and upper endpoint
on $k<-8$ consequently have the stated signs and directions.

When the constant and decreasing-sign cases are removed, the residual has
$\alpha=u+2v<0$. The advantage of the quiet observer is
$u+1+(v-18/5)t+(z-u-v+3K)y$. Since $v\le18/5$, replacing $t$ by a
lower bound $g$ increases it. Then $g-y>0$ allows $v$ to be replaced
by $-u/2$. The coefficients of $u,z$ are now $1-(g+y)/2$ and $y$,
both nonnegative in every instance used, including the last date at
$k<-8$. Thus freely negative prices do not change the comparison.
At that last date the seam identity gives
$3Ky=486t/[35(2+Y)]-825/[35(4+X)]$ exactly. The coefficient
$243/35-7/4-18/5$ is positive, as needed when using the upper bound
$275/324$ on $t$. I independently obtained the upper margins
$-83/50000$ and $-103482653/12147408000$ at the two price ranges.
For the other dates at $k<-8$, already $g=6/5$ and the nonpositive
cross coefficient give strict slack.

The scalar root fixes positive proper solo-2 and solo-3 anchors for each
table. Quiet values on their diffuse dates interpolate between nonnegative
endpoints, and every erased guard on the nondiffuse dates is the literal
one-date comparison. Truncation, solo subdivision, and geometric rival
absorption yield the claimed original deviations and fixed payoff at signed
own levels. I found no mathematical objection.

## Fifteen quarters

I independently checked the price extension at manuscript SHA-256
`f35ed96fda6577caf50728dc86b1f096109d91fd3b3a73b079749ebffc865983`
and checker SHA-256
`3d34511d55bd05dac99bcaa7601a727784eb003e2a19dfc8dfca7969a65cc284`.
Recompiling with the manuscript's C++17, warnings-as-errors and
nonrecovering undefined-behavior sanitizer flags and running the binary
reproduced the six counts $35,193,43,36,356,32$ and accepted the
negative-price tail. No Lean command ran.

The residual rectangles follow from the full quiet guard with $g=.844$
or $34/41$. On the negative tail $C<2.32$, whence $-h=2C\rho<.232$
using the strict first-impulse bound at $1/20$.
The stationary endpoint gives $C-\delta>-7/5-h$ on the unresolved
tables, exactly the restriction used by the interval field.
The leaf tests use closed overlapping price intervals. All four
arithmetic operations enclose the true values, including negative
products, and the integer square-root corrections certify the square
bounds even for an inaccurate floating seed. The separate lower/upper
bisections of the growing-race field retain an enclosing range for
every actual root. The scalar seam bisection also retains the requisite
positive and negative signs, using its monotonicity in $K$.

For the floating leaf the fixed limiting quotients give
$\tau/r=3a/55$ and $l/r=7a/55+h/u$. The endpoint and whole path
tests certify positivity and a surplus change from that small-$r$
sign while respecting both stock constraints. For the growing leaf
the joint Wait recursion has the additional $2\delta xr$ term.
Dividing its tie by $w$ therefore gives the field coefficient
$C-\delta$, whereas the true new erased ratio uses $C$.
The upper and lower brackets enclose $e$ on the bounded box, and
the corrected ratio is $\max(d_0,b)$. On the negative tail the
field increases as the passive price decreases, hence evaluation at
$-3.55$ certifies an upper bound on $e$. The program skips the
lower bisection there and always uses $e\ge0$. The derivative
lower bound holds throughout that tail since $C-\delta>0$.
Each step decreases $W$ at least by a factor two. The final enclosure
therefore proves invariance of $d$ including arbitrarily small $W$.

On the bounded rectangle the extra headroom for the remaining erased
receipts is $(Z+W/6)/c$ in total hazard, from the true survival-weighted
recursions and $w+6l$ spending at most $W$. The correction may appear
at every date and is included in both budgets. At the negative end it
suffices to take $c=7/5$ at the initial stocks, giving
$(599/21)t<25t/(1-9t)$ at $t=1/72$. The opposite strict small-$t$
slope uses a constant depending on the fixed passive price, as allowed
by the original payoff quantifiers. I found no mathematical objection.
