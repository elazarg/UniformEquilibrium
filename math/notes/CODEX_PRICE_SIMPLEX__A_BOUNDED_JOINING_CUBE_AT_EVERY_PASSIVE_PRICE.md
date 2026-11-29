# A bounded W8 joining cube at every passive price

**Ordinary mathematical theorem.** Fix the W8 singleton matrix and the
three additive recipient rows with participation multipliers $-3,-1,-1$
as in the [arbitrary-recipient theorem](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md).
Write $u,v,z,k$ for the fourth recipient's centered entries on
$03,13,013,01$. For
$$u\le7/2,\qquad v\le18/5,\qquad z\le7/2,$$
an original uniform-equilibrium payoff exists for all real $k$, all seven
other higher entries of the fourth recipient, and all four original own
levels. In particular the entire closed joining cube of radius $7/2$ is
covered at every passive price. This is a result for the fixed three
recipient rows. It has a [positive independent review](../feedback/CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE__BY_ASTRA_PULSE_MERGER.md) and no Lean check.
The final section extends both upper bounds $7/2$ to $15/4$ with an
outward-rational interval certificate. That extension awaits review.

## The exact two-player arm with a variable passive price

The [variable-price $01$ arm](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#a-full-cone-of-sign-changing-diagonals-at-every-passive-price) is followed in physical order by diffuse solo 2 and solo 3. In the [normalized coordinates](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#two-exact-changes-of-coordinates)
write $X,Y$ for the core coordinates at the end of the arm, and put
$K=(k-13/5)/5$, $C=z-u-v$. For every finite $k\le8$ we can close the
erased-player and player-2 seams with
$$X=\frac{275Y}{162-35KY},\quad s=\frac{6(2Y-X)}7,\quad
 p=\frac{Y+2s/3}{1-s},\quad 0<Y<13/1000.$$
Indeed these give $X=2p(1-s)-5s/2$, $Y=p(1-s)-2s/3$ and
$4s+Y-6X/5+KXY=0$. The remaining seam is
$$R=\frac{Y+3X+(14/5)XY}{(1+X)(1+Y)}=\frac{5p}{1-p}=T.$$
For $0<Y\le13/1000$, one has $0<X<2Y$, and the displayed $p,s$ are
positive proper probabilities. For each fixed $k$, as $Y$ tends to zero,
$X/Y\to275/162>68/41$, and
$(R-T)/Y\to 1+3(275/162)-5(15-4(275/162))/7>0$.
At $Y=13/1000$, $R-T$ increases in $k$. In fact $X$ increases with
$k$, $R$ increases with $X$, and $s,p,T$ decrease with $X$. At $k=8$
this endpoint gives $R-T=-60057526321/5477022403108754<0$.
Take an intermediate root. If $-8\le k\le8$ we may take
$Y>9/1000$, by the same monotonicity and the value
$R-T=61542220591/917469216283266>0$ there at $k=-8$.

At any such root $R<Y+3X$ while
$T>5(Y+2s/3)=5(15Y-4X)/7$. Hence $X/Y>68/41$, including at
arbitrarily negative fixed $k$. At the last physical joint date
$x=Y/(2+Y)$ and $y=X/(4+X)$ are the two quitting hazards, so
$y/x>(X/Y)/2>34/41$. Moreover $y<3/500$ since
$X\le275(13/1000)/(162-35(27/25)(13/1000))$.
Each earlier joint date replaces $x$ by $x/(2+x)$ and $y$ by
$3y/(4+3y)$, which increases $y/x$ and decreases $y$.
For $-8\le k\le8$ the first ratio has the stronger lower bound
$$\frac{275(2+Y)}{648+(275-140K)Y}
 \ge\frac{922625}{1092389}>\frac{211}{250}.$$
The quotient increases with $K$ and decreases with $Y$ when evaluated
at its least allowed $K=-53/25$.

On each joint date the normalized core arguments are $a=3y,b=x$.
The exact erased seam gives $Z=-x+(18/5)y-3Kxy$.
Therefore the necessary and sufficient comparison for 3 to wait is
$$u+1+(v-18/5)y/x+(C+3K)y\le0.$$
The other three players' comparisons hold as in the
[growing-period return](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md#every-date-of-the-original-growing-period-return).
The scalar seam chooses fixed positive $s,p$ for each table.
Truncation, solo subdivision, and the two distinct rival anchors give
the fixed target $\ell+Te_2$ for all sufficiently long horizons against
every behavioral replacement. Any unused entry enters at most one solo
microhazard error along a deviating deadline.

## An upper bound on each joining price

Write $M=7/2$, $\alpha=u+2v$, $\beta=v+z$ and
$Q(r)=\alpha r+2Cr^2$. The [constant-sign theorems](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md)
and [full downward theorem](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md)
handle all cases except $\alpha<0<\beta$. If $k\ge z$, the sure pair
$01$ is a stationary equilibrium. Thus suppose $k<z\le M$ and
$v<-u/2$. At every $01$ date write $t=y/x$. For any lower bound $g$ on
$t$ satisfying $g>y$, since $v\le18/5$ the erased advantage divided by
$x$ is at most
$$1+u(1-y)+v(g-y)+zy+3Ky-(18/5)g
 \le 1+M-(M/2+18/5)g+(M/2+3K)y,$$
provided $1-(g+y)/2\ge0$. The last inequality uses only $u,z\le M$.

When $k\ge-8$ take $g=211/250$ throughout. Since
$K\le(M-13/5)/5=9/50$ and $y<3/500$, the final expression is
at most $-83/50000<0$.

For $k<-8$ take the scalar root with $Y<1/100$, available because
at $Y=1/100,k=-8$ one has $R-T=-60328709/354619834066<0$.
Then $X<17/1000$ and $y<17/4000$. After the last physical date is
prepended, all earlier dates have
$t\ge(34/41)6/(4+3(17/4000))>6/5$. There the preceding comparison
at $g=6/5$ is strictly negative, since $M/2+3K<0$.

At the last physical date take $g=t$. Its exact value is at most
$275/324$ because at $K=-53/25$ its displayed expression is decreasing
in $Y$ and it increases in $K$. The erased seam rewrites the cross
term as
$$3Ky=\frac{486t}{35(2+Y)}-\frac{825}{35(4+X)}.$$
Thus on that date the total advantage divided by $x$ is at most
$$1+M+\frac M2\frac{17}{4000}
 +\left(\frac{243}{35}-\frac M2-\frac{18}{5}\right)\frac{275}{324}
 -\frac{825}{35(4+17/1000)}=-\frac{103482653}{12147408000}<0.$$
The scalar construction therefore respects the original erased guard at
every date and finishes the one-sided price region.

## Increasing both upper bounds to fifteen quarters

**Ordinary mathematical theorem with an interval certificate.** The
same conclusion holds for $u,z\le15/4$ and $v\le18/5$ at every finite
$k$. Write $a=7/5$, $h=u+2v$, $C=z-u-v$ and $\delta=k+1/5$.
Only $h<0<h+C$, $k<z$ and stationary failure need be considered.
At $r=1/2$ the latter gives $\delta<a+h+C$.

First reduce the range that needs to be certified. If the $01$ arm
fails, some joint date of its chosen root has strictly positive
advantage. At this date, for $g\le y/x$ and $v\le18/5$, we obtain
$$0<1-(18/5)g+u[1-(g+y)/2]+h(g-y)/2+(z+3K)y.$$
For $k\ge-15/4$ take $g=211/250$. We have $z+3K\le4.44$ and
$y<.006$. Since $h<0$ the inequality first gives $u>3.48$.
Inserting $u\le3.75$ then gives $h>-.373$. Thus
$0<C=z-(u+h)/2<2.20$. The following slightly larger closed
rectangle contains every remaining input:
$$3.37\le u\le3.75,\quad -.46\le h\le0,\quad 0\le C\le2.4,
 \quad -3.55\le\delta\le3.95.$$
For $k<-15/4$, take $g=34/41$. Now $z+3K<0$, so the same
inequality gives $u>3.39$ and $h>-.52$, hence $C<2.32$.
At the upward root $\rho=-h/(2C)$ the
[negative-price simplex](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#paying-the-opposite-first-impulse-sign-below-the-passive-threshold)
closes unless $d_1(\rho)<55/619$, where
$d_1(r)=[ar-2\delta r^2]/[(1-r)(1-2r)]$. Since
$d_1(1/20)>55/619$ at $\delta=-3.55$ and this lower bound increases
with $r$, we get $\rho<1/20$, hence $h>-.232$. For this unbounded
passive tail the checker covers the single box
$$3.38\le u\le4,\quad -.285\le h\le0,\quad 0\le C\le2.85,
 \quad \delta\le-3.55.$$

### A finite or growing original calendar on each closed box

The [four-price checker](../experiments/CODEX_PRICE_SIMPLEX__W8_FOUR_PRICE_COVER.cpp)
uses the elementary sure pair, constant-sign and downward results,
stationary sign reversal, the nonpositive simplex through $1/8$, and
the upward first-impulse test cited above. Its sharper $01$ test
bisects the scalar seam at the two extremes of $K$. The positive sign
at the lower $Y$ bound for the smallest $K$, and the negative sign at
the upper bound for the largest $K$, bracket a seam root for every
intermediate $K$ by monotonicity in $K$. It verifies the exact guard
at the last physical date, then uses the ratio at the preceding one
as a lower bound for every remaining date.

The finite calendar uses the [floating core-1 target](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#the-first-interval-has-a-moving-core-payoff)
for $0\le r\le\rho$. In its formulas divide $b,I,D,\tau,W,l$ by
$r$, extending the quotients continuously to zero. In particular
$B=b/r=-(h+2Cr)/(u+2Cr)$, $x=r+b$,
$$I/r=12B/[(1-x)(1-r)],\qquad
 D/r=[a-2\delta r-(1+2\delta r)B]/[(1-x)(1-2r)].$$
With $B_0=-h/u$ the quotients at zero satisfy $I/r=12B_0$,
$D/r=a-B_0$, $\tau/r=3a/55$, $l/r=7a/55-B_0$.
The checker uses $B_0<49/275$, giving positive trim for small $r$.
The limiting head surplus divided by $r$ is $2-68a/55=74/275>0$.
Adaptive closed $r$ intervals verify $B,D/r\ge0$, $x,2r<1$,
$\tau/r>0$, $\tau<1/9$, positive matching denominator and $W\ge I$
through a tested endpoint with strictly negative head surplus.
The intermediate crossing gives a fixed exact original calendar.

For the growing case use the [corrected positive-core return](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md#a-diffuse-correction-of-the-one-positive-core-race)
with the actual passive price. With its data $d_0=(u-1)/12$, $d=Z/W$,
$e=r/w$, $x=(e+1/6)w$ and $w=W(1-x)(1-r)/2$, the forced-Wait tie
and the new erased ratio are exactly
$$d=\frac{1-r}{1-2r}
 \big[d_0+(a+h+2(C-\delta)x)e/2\big],
 \qquad b=u/6+(h+2Cx)e.$$
Nonstationarity allows replacing $C-\delta$ by
$\max(C-\delta,-a-h)$. The same derivative and bracketing proof
applies with coefficient $C-\delta$ in the field and $C$ in the
new ratio. The checker requires $b\ge0$, uses the exact solo-0
correction to $\max(b,d_0)$, and proves invariance of a shrinking
tail from every $0<W\le14t_u$ with $d=8/7$. All brackets have
$e\le8$. The term $2\delta xr$ in the erased receipt contributes
$O_\delta(t^2)$ in the small-$t$ telescopes at each fixed table,
so the limiting passive payoff has slope $599/21>25$ as before.

For the opposite endpoint consider all as-yet-unprepended dates from
$(W,Z,U)$. Their $x$ are at most $(8+1/6)W/2$. Put
$c=a-\max(\delta,0)(8+1/6)W$. If $c>0$, the positive-core and erased
telescopes give
$$\sum w+6\sum l\le W,\qquad c\sum r\le Z+W/6.$$
Indeed a joint date has passive numerator $-ar+w/6+2\delta xr$,
and the diffuse correction adds at most $l$ to the erased value.
All erased values are nonnegative. Dropping survival in the passive-2
sum gives the upper bound $U+2(Z+W/6)/c+W/6$. In the bounded-price
rectangle the program prepends at most ten exact-enclosed updates at
$t_u$ and checks this bound is below $25t_u/(1-9t_u)$. Continuity
and the two positive rival anchors give the fixed original equilibrium.

On the unbounded negative-price tail the field at every fixed $e$
is at least its value at $\delta=-3.55$. Its derivative test is
uniform there because $C-\delta>0$. The program uses the endpoint
field only for an **upper** bound on the root $e$ and always takes
zero for the lower bound. Thus the one closed box certifies all
finite $\delta\le-3.55$. At $t_u=1/72$ the previous passive upper
bound applies directly with $c=a$, giving $(599/21)t_u<T$.

Reproduce the certificate with

    c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all math/experiments/CODEX_PRICE_SIMPLEX__W8_FOUR_PRICE_COVER.cpp -o /tmp/w8-four-price
    /tmp/w8-four-price

On the bounded rectangle the six leaf counts are respectively
$35,193,43,36,356,32$ for a previously settled or excluded case,
quiet $01$, stationary reversal, simplex, corrected growing return,
and floating core return. The single negative-tail box is additional.
The computations use outward integer endpoints at scale $10^9$, wide
integer products, and a rounded square root corrected by exact squared
comparisons. Every successful price subdivision covers both closed
halves. The seven untested entries only affect the fixed table's
vanishing solo-mesh errors.

## A finite calendar through a change of support

The radius-four certificate uses one more physical family. A finite
joint block is followed in physical order by diffuse solo 2 and
solo 3. The native target at the head is $(f_0,g_0,T,0)$, with
$f_0,g_0>0$. Let $f,g,Z$ be the current assigned values of players
0, 1 and 3, and take hazards
$$x=r+g/6,\qquad y=2r+f/6,\qquad (q_0,q_1,q_2,q_3)=(x,y,0,r).$$
Write
$$b_0=(ug+vf)/6+Cfg/36-Z,\qquad
 h_0=h+C(g/3+f/6).$$
The forced offer to 3 minus its assigned value is
$2Cr^2+h_0r+b_0$. On a negative-slope branch use
$b_+=\max(0,b_0)$, and on a positive-slope branch use $b_+=b_0$.
The selected candidate is
$$r=\frac{-2b_+}{h_0+\operatorname{sgn}(h_0)
                         \sqrt{h_0^2-8Cb_+}}.$$
The certificate requires fixed strict sign of $h_0$ on each
enclosing row, a strictly positive discriminant, $r\ge0$, and all
hazards strictly less than one. If $h_0<0$ and $b_0\le0$ this
sets $r=0$ and makes waiting optimal for 3. Otherwise it enforces
the exact forced tie, also allowing equality at zero. Thus the same
continuous formulas cover the support change at $b_0=0$.

For $H=(1-x)(1-y)$, $J=H(1-r)$, propagate to the next date by
$$f'=\frac{4f}{3(1-y)(1-r)},\qquad
 g'=\frac{2g}{(1-x)(1-r)},\qquad
 Z'=\frac{Z-x+(6/5)y-\delta xy}{H}.$$
These are the exact two native core indifferences and the erased Wait
transfer. Sum the passive receipts $2r+g/6+f/2$ for player 2 with
preceding survival products $J$, to get $U$. The terminal solos have
aggregates $s=Z_{\rm end}/4$ and $p=U/(5+U)$, both checked in
$(0,1)$. Hence the player-2 and erased seams hold with $T=U$ and
the terminal player-2 continuation before the solos is zero. It
remains to zero the two components
$$F(f_0,g_0)=
 \begin{pmatrix}
 f_{\rm end}-(1-p)(1-s)f_0-4p(1-s)+5s\\
 g_{\rm end}-(1-p)(1-s)g_0-6p(1-s)+4s
 \end{pmatrix}.$$
Since $f,g$ stay positive, the core solo-block values interpolate
between nonnegative endpoints. Player 2 has positive passive receipts
and their negatives as forced offers. At a seam zero the two distinct
terminal anchors and diffuse subdivision give an original uniform
equilibrium, with native target $(f_0,g_0,U,0)$.

### Exact Brouwer tests over every parameter in a price box

The [finite-calendar code](../experiments/CODEX_PRICE_SIMPLEX__W8_FINITE_CALENDAR.hpp)
tests one to four joint dates. Numerical Newton iterations only
propose a core point, a preconditioner, and an affine choice of
core coordinates as the four prices vary. All acceptance checks
use the outward-rational arithmetic of the four-price checker.

Let $P$ be a closed parameter box, $c\in P$ its rational center,
$v_0$ a proposed rational core point, $M$ a rational $2\times2$
matrix and $N$ a rational $2\times4$ matrix. The program rejects
singular $M$. Put $v(p)=v_0+N(p-c)$ and enclose this affine image
in a rectangular interval. Differentiating the explicit formulas
over that interval and $P$ bounds the columns of
$F_p+F_vN$. Integrating along the straight segment from $c$ to $p$
therefore encloses $M F(v(p),p)$ for all $p\in P$, centered at
$M F(v_0,c)$. An interval straddling the positive-part switch in
the joint-date formula uses the hull of the incoming derivative and
zero. These piecewise differentiable formulas are Lipschitz along
the certified segments since denominators and square-root arguments
stay strictly separated from their singularities. The same derivative
bounds therefore give the required integral estimates at the switch.

For an error rectangle $E=[-e_f,e_f]\times[-e_g,e_g]$ the checker
tests the following enclosure componentwise:
$$-M F(v(p),p)+[I-M F_v(v(P)+E,P)]E\subseteq E.$$
For each fixed price vector this contains the image of
$e\mapsto e-MF(v(p)+e,p)$. Brouwer gives a zero of the actual two
seams. Every intermediate guard is checked throughout the containing
rectangle. Candidate rejection or a failed enclosure leads to a
different certified family or a closed price subdivision.

### The radius-four price region

Take $u,z\le4$, $v\le18/5$, and let $k$ be arbitrary. The symmetric
closed cube $|u|,|v|,|z|\le4$ follows as well: its remaining
$v>18/5$ implies $u+2v>0$, covered by the constant-sign and downward
theorems. For $k<z$ only the upward orientation needs the following
checks. At $k\ge-4$ the preceding failed-$01$ inequality with
$g=211/250$, $z+3K\le4.84$, $y<.006$ implies successively $u>3.47$,
$h>-.73$, and $C<2.64$. Thus all remaining bounded-price data lie in
$$3.39\le u\le4,\quad -.85\le h\le0,\quad 0\le C\le2.75,
   \quad -3.8\le\delta\le4.2.$$
For $k<-4$ one may already assume $k\le-15/4$, where $z+3K\le.19$.
Using $g=34/41$ gives $u>3.38$, $h>-.87$, hence $C<2.75$. The
same negative-price simplex gives $\rho<1/20$ and strengthens this
to $h>-.275$. These data are in the previously checked single
unbounded-negative-price box. All seven other erased rewards remain
arbitrary. To run the larger bounded rectangle use the same binary
with argument `4`.
