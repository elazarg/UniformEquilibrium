# Review of the two-price W9 stationary branch

I checked the two independently high prices and the three-price
support-exclusion subfamily in the [alternating-pairs note](../notes/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#two-independently-high-positive-prices-with-all-fourteen-others-arbitrary).
This review concerns ordinary mathematics. I also decoded word 21615284
using the existing cube edge ordering.

For a recipient testing two rival odds $x,w$, its required passive pair
price is exactly $A(w)/x+C(w)+D(w)x$. Here $A=d_i(k)w-G_{ik}$,
$C=d_i(k)(1+w)+d_i(j)+d_i(jk)w-G_{ij}/w$, and
$D=(1+w)(d_i(j)+d_i(jk)w)/w$, with $j$ the rival at odds $x$.
The closed range $[r,p]$ lies in $(0,\infty)$ so $A,C,D$ are uniformly
bounded. For price $T$ large, $x=A/(T-C-Dx)$ maps
$[0,2\sup A/T]$ to itself with derivative bounded by a constant times
$T^{-2}$. This gives a continuous small solution even when $A=0$ at
one endpoint. It is positive exactly when $A>0$. At $r$, $u=0$ and
$v>0$; at $p$, $v=0$ and $u>0$ for each fixed pair of finite high
prices. In the remaining equality the coefficient of $1/u$ is
$d_2(1)v-G_{21}<0$ uniformly, and that of $1/v$ is
$d_2(0)u-G_{20}>0$ uniformly. At the respective endpoints all other
terms stay bounded for the fixed prices. Thus the opposite infinite
limits and surjectivity onto all finite $T_2$ hold independently of
the ratio of the two high prices.

With owner 3 quiet and 2 alone active the unnormalized wait surplus is
$G_{32}w-d_3(2)w^2>0$ uniformly by the strict lower bound on $r$.
At the four fixed passive floors compactness gives one tolerance on
$u,v$ for all $w\in[r,p]$. Holding joins fixed, higher passive prices
multiply nonnegative monomials in the cleared wait field. The floors
therefore suffice for the whole positive orthant above them. Below
any one floor, the prescribed certain rival coalition at the immediate
successor bounds the refuser by the larger of its two receipts there,
and yields the sure-3 alternative. At the proper 012 root even deleting
any one owner leaves a positive stationary rival hazard, so termination
has a uniform geometric tail over *all* its replacements. The native
stationary value is a full stopping cap by the one-stage comparison
and that geometric tail. Adding the signed own levels on finite outcomes
then preserves all terminal incentive comparisons and the geometric
bound gives the fixed uniform payoff in the original game.

For the stronger subfamily, the row-3 numerator against 01 is positive
termwise. At 02 and 12 its limits as the odds of 2 shrink are strictly
positive, while the odds of 0 and 1 in those respective comparisons
stay fixed by row 2. The row-3 scaling can therefore enforce both pair
rejections after the two earlier scales are fixed. The separate passive
reductions against 03 and 23 affect none of these comparisons. At 13
owner 3's required stationary odds would be negative. At sole 0 and
sole 3 the indicated opposite bounds can be crossed by successively
enlarging rows 0 and 3, in that order, while preserving $p>r$ by
selecting row 1 between those choices. Sole 1 is invaded and sole 2 has
empty interval. None of these exclusions uses $T_0,T_1,T_2$. Sure 0
forces 2 quiet, then 3 and 1 to join, and 0 refuses; sure 1 forces 0
quiet and then 2 and 3 to join, and 1 refuses. The two passive reductions
in rows 1 and 0 cannot compromise a refusal floor in rows 2 and 3.
The fixed-direction sure exclusions in those rows survive increasing
their joining scale and all relevant passive prices. These checks support
the specified support exclusions at the signed own levels in the note;
the blank exclusion uses a strictly positive own singleton.

## The 023 crossed-price branch and all seven free prices

I also checked the [023 branch and transverse price](../notes/GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md#a-crossed-price-upper-half-plane-from-a-stationary-023-response).
In the radial equation put $j=t(1-t)$,
$g=tG_{20}+(1-t)G_{23}<0$, and
$e=t d_2(0)+(1-t)d_2(3)<0$. After dividing by $A$, the
polynomial is $g+(Kj-e)A-j(e+d_2(03))A^2-j^2d_2(03)A^3$.
The last two coefficients are positive at an interior $t$, and
Descartes' rule and the endpoint signs give a unique simple positive
root. At $j=0$ the simple root is $g/e$. Positivity, continuity and
the last $x=a$ cut therefore supply a continuous interval with $x>a$.
The row-3 polynomial in $y$ has constant $x(G_{30}-d_3(0)x)<0$,
quadratic coefficient $-(1+x)(d_3(2)+d_3(02)x)>0$, and linear
coefficient $G_{32}+Tx-x(d_3(2)+d_3(02)x)-(1+x)d_3(0)x$.
Its positive root tends to zero at the cut by the stated strict
linear sign. At the right endpoint its value at $p$ is negative
if 3 strictly invades, forcing the positive root above $p$. The
row-0 endpoint signs then follow with no bound on the intervening
price $Z_0(23)$, fixed before this choice of root. This gives an
actual three-proper stationary response.

In the calibrated rational data $X=H$ and the row-2 scale makes
$\max A<H$: on every solution its absolute singleton contribution
is bounded by $C A$ and, after absorbing $|K|A^2/4$, the quadratic
lower bound grows linearly in the row scale. Once $b<V/2$ and $r<p$
are arranged in rows 0 and 1, making $a$ small in row 3 sends the
last cut to the endpoint $z=V$. The cut's linear coefficient tends
to $G_{32}+(H-1)G_{30}>0$. The pair-02 invasion remains strict
after this last enlargement. In the sure-2 obstruction the enlarged
row-1 coefficient is $100H$, so its positive root when $z\le2/9$
exceeds $H$, contradicting the remaining contact. In the sure-3
test the changed term is $-Hz(1-y)$ with $z>1/10$, $y<101/119$,
so the adverse comparison persists. The separate row-3 face and
pair exclusions can impose all their lower bounds at the same final
scale.

For the bounded rectangle without the new price, the two shell
inequalities $(Gx)_1,(Gx)_3\ge0$ require both $x_0,x_2>0$ by
the crossed W9 signs. This forces the single marked pair. When
$P$ ranges in the resulting fixed bounded interval, neither $Q$
nor its coupled participant receipt occurs in the 36 coordinates
bounded by the matched-pair exterior theorem. Those 36 have one
common bound over the closed interval, so a single threshold covers
both $Q$ tails.

For the whole fiber, the positive-side 023 triple is chosen without
using row 1's $P,L$. The two price coefficients of its guard have
ratio $z>0$. On the shell the ratio of the corresponding *joint*
masses is $q_3/(1-q_3)\le h<z$. This gives dominance over the
baseline $L=0$ negative shell bound in row 1 whenever
$P+hL\le-C_\delta$, including where both coefficients vanish. On
solo vectors both changes vanish. No term of rows 0 and 2 enters
these two controlled shell rows. After the triple uses one fixed
passive pair price per member of 023, its quiet guard uses just the
two remaining fixed pair prices of 1 and the two named prices $P,L$.
Thus the threshold for $L$ obtained by comparing the two affine
bounds is independent of the six unread prices of 0,2 and of $P$
itself. On the rational calibration the lower bounds on costs of
refusing 3 read only its row; the pair-03 and pair-23 exclusions
use the two fixed low passive prices. The remaining sparse rejections
and the 0,1,2 sure rejections are independent of all seven free
prices. The shell and the positive candidate both give the original
signed stationary payoff by geometric absorption under deviations.
The all-Never exception still requires its separate own-level test.
