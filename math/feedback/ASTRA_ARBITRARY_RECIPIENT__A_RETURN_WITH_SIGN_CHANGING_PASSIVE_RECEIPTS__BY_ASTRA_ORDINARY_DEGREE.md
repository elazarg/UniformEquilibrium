# Review of the W8 return with arbitrary untested receiver rewards

I checked the [return](../notes/ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md)
at SHA-256 `8d6d50c6eb3078e1ca9c1fa8484bfb464ea87efc6fa9389e883f3627e1b44097`.
The sign-changing diagonal, shorter-interval test and complementary
nonpositive-offer sector give the stated original uniform-equilibrium
payoffs. The first three additive rows and all sixteen singletons have
the paper's specified values, up to the four arbitrary original own
levels. I found no unresolved mathematical objection. This review is
ordinary mathematics.

On the diagonal the forced offer divided by the hazard is affine, with
endpoint values $u+2v$ and $v+z$. If the true stationary comparison
$F=(1-H)Q-P$ stays strictly positive, then at the two ends of the interval
the tie residual $Q-P-HD$ has opposite strict signs for every $D>0$ in
the indicated compact range. This remains true for the shorter interval
under its stated strict endpoint test. A quadratic with those signs has
one interior root. At $D=0$ no positive root appears, since $Q-P=F+HQ$
is positive there. This verifies continuity at both zero and positive
continuations, including when $Q$ has a zero at the selected root. The
compact family of roots avoids $1/2$ even when that is the trial
interval's endpoint. The exact depletion $D-Q=F/H$, with
$F/(hH)\to7/5$, supplies a positive multiple of $h$ uniformly. A bounded
$Q/h$ then gives geometric contraction, including the case $Q\equiv0$.
No sign for $P$ was used.

The passive update of 2 remains in $[0,4]$ by its literal payoff on
opponent exits. Summed changes are absolutely bounded by a constant times
the total future hazards. At small $p$ all the charges $h^2$ and $hD$ sum
to $O(p^2)$, giving $R(p)=l+(10/7)d+O(p^2)$ and slope $599/105$. At
large $p$ the bounded passive payoff lies below $5p/(1-p)$. This supplies
one fixed interior $p_*$ before choosing errors. Each quiet observer of
a diffuse solo has at most one forced stopping test and its true quiet
continuation is nonnegative. Every actual replacement faces at least one
of the two distinct repeat solo owners with fixed positive aggregate
hazard. These facts justify the seam estimate, geometric tail and signed
row translations against arbitrary behavioral replacements. For the
calibration $k=100$, $u=v=z=56$, the stationary numerator is positive
because $56(1-H)^2\ge224h^2$ dominates the positive quadratic in
$P$, and $P$ changes sign at $7/1002$. The stated bound before that
crossing follows from $H>1-3/140$.

In the finite-simplex extension the perturbation to the start value is
exactly $\delta\sum S_jx_jy_j$ for $\delta=k+1/5$. It has the correct
sign in the upper bounds on exposure and payoff, and is uniformly
$O_\delta(p^2)$ at the small-$p$ boundary. In particular, the
contradiction when $s/p\to0$ still follows from an upper bound on $Z_b$.
At the upper $c$ boundary the quiet receipt is $-7r/5+2\delta r^2$,
so the first positive hazard is bounded by the same $1/16$ as before.
The offer $Q(r)\le0$ at this maximizing date forces the multiplier to
vanish. The nonstationary solutions have the two distinct solo anchors
required by the preceding behavioral argument.

## Remaining prices after both sectors and stationary selection

For an exact check of the scope fix $(u,v,z,k)=(5,-3,3,0)$ and the same
three additive rows. Write $x,y,w$ for the rival hazards of player 3 and
$b_3=x-6y/5+4w$. Specify its fourth row by
$$P=b_3+xy/5+28xw,\qquad Q=(1-w)(5x-3y+xy).$$
These are multilinear polynomials with the required singleton
coefficients. Their values at the Boolean rival coalitions specify exactly
the original passive and participating entries. On the lower diagonal
$Q(h)=-h+2h^2<0$ for $0<h<1/2$. The complement's condition $k\le-1/5$
also fails.

Use the [full erased-row stationary and sure-opening
test](../notes/ASTRA_ORDINARY_DEGREE__PASSIVE_PRICE_EXTREMA_ON_WITNESS_EIGHT.md),
whose sign convention for its numerator is $\Phi=P-(1-H)Q$. On the
lower initial ray
$$\Phi/h=-7/5+(2/5)h+(1-H)(1-2h)<0.$$
On the rest of that arc $y=1,w=0,x\ge1/2$ gives
$\Phi=9/5-24x/5<0$. On the full upper ray
$Q\le t/49+(41\cdot68/49^2)t^2$ whereas
$P\ge(37/245)t+(28\cdot41\cdot12/49^2)t^2$, so $\Phi>0$.
Everywhere else on the upper arc $Q\le3$ and
$P\ge37/340+28(41/68)(3/17)>3$. Thus there is no nonblank stationary
solution or sustainable sure opening. With positive original own levels
the blank also fails. This separates these producers and gives no
positive lower bound on unrestricted regret.

## Review of the extended simplex and arbitrary-magnitude theorem

I also checked the sections added through SHA-256
`c3aca1166a3b8c1cf7b0b87f8f4915781347e9ea68bb74d2a9cd0a490b4c5c7e`.
The simplex extension through $k=0$, full nonpositive joining orthant,
and final arbitrary-singleton-magnitude theorem all pass. The $k=0$
calibration above is covered by this extended simplex.

For $0\le\delta\le1/5$, $B\le L+p$ gives (A); dividing by whole-tour
core survival gives an upper-endpoint Riemann sum as stated in (B).
At the upper exposure boundary the two inequalities would require both
$S_e\ge5/17$ and $(16/25-7/30)S_e\le1/12$. In the $c=0$ telescope the
additional $(L+p)/5$ cancels the available $L$ coefficient and leaves
a strict $0.3p$ deficit up to the exponentially small remainder.
Keeping the previously discarded negative $(1-S_e)Z_e$ in the combined
passive identity gives (C). The three bounds on $R$ follow by
substitution in $R+3R^2/2+3R^3/2$; all three resulting upper payoff
bounds are strictly below $5/11$. In particular the first is less than
$0.454$. At $c=1$ the correction is at most $(4/25)L$, yielding the
$31/25$ lower coefficient and $R<9/50$. The fully nonpositive orthant
uses the actual pure pair for $k\ge0$.

For the arbitrary magnitudes the general pair denominators stay positive
until the first sure coordinate. The two core receipts vanish identically
on that curve. Multiplication by their denominators leaves $Q_3/y$ with
an affine numerator, so the two endpoint sign tests suffice even when the
first derivative is zero. The cited singleton necessity supplies $U>0$,
and the cofactors give positive $V,W,L$ as used. If 3 is the only sure
owner, the endpoint has $Q_3>P_3$ and its actual refusal punishment
raises the native Wait offer above $P_3$ by at most $O(1/n)$. All other
owners face the sure rival already. In the remaining case $H_3=0$ at the
endpoint, yielding uniformly opposite endpoint signs for the quadratic
tie at positive $D$. The two possible solo orders give the displayed
positive value for 3 even when one final core solo block has length zero.
The $F/(H_3y)$ estimate again controls total future hazards. The row-2
tests cover both the continuation update and its literal Quit offer;
there is no need for a strictly negative joining offer there. The
small-$p$ expansions agree with the two determinant identities. Thus the
continuation crossing, distinct 2 and 3 solo anchors, and signed
finite-horizon conclusion apply as stated.
