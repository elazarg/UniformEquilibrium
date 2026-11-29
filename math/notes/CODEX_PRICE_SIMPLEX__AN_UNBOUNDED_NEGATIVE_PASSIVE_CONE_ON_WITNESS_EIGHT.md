# An unbounded negative-passive cone on W8

**Ordinary mathematical theorem, awaiting independent review.** Fix the W8
singleton matrix and the three additive recipient rows with participation
multipliers $-3,-1,-1$ from the
[arbitrary-recipient construction](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md).
Let $u,v,z,k$ be the fourth recipient's centered rewards on $03,13,013,01$.
Suppose its diagonal offer is $Q(r)=Lr(r-\rho)$, $L>0$, $0<\rho<1/2$,
and write $m=-k-1/5$. If
$$m\ge1000,\qquad L\le (7/5)m,$$
the original game has a uniform-equilibrium payoff, for every $u$,
all seven other higher entries of the fourth recipient, and every choice
of the four signed own levels. The proof also improves the earlier
negative-$u$ sufficient condition to $u\le-(3/4)L/m$ for every $L$ at
$m\ge1000$. These results have no Lean check.

In particular, if the three tested joining prices stay in any bounded
set, every possible failure has its passive price in a bounded set as
well, even when the sign-change root tends to zero. Indeed bounded
joining prices bound $L=2(z-u-v)$, while every $k\ge z$ is covered by
the sure pair. The constant and downward orientations already have
original-payoff theorems at every price. The argument below concerns
the remaining upward orientation.

More generally, for each finite $M$, all four tested prices in any
hypothetical failure with $L\le M$ obey a common bound depending
only on $M$. Stationary failure at $1/2$ gives
$k+1/5<a+v+z\le a+M/2$, with $a=7/5$. The new theorem gives
$-k-1/5<\max(1000,5M/7)$ at a failure. The
[uniform positive joining-price bound](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#uniform-positive-joining-price-bound-across-upward-small-roots)
bounds $u$ above by an absolute constant times $1+M/2$.
The necessary inequality $z>k$ and
$z=(u+L(1-\rho))/2$ bound $u$ below. Then $v=(-L\rho-u)/2$
and $z$ are bounded as well. Together with the
[compact reduction away from zero](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#the-small-root-boundary-is-the-only-possible-escape-in-the-four-tested-prices),
this means that on any sequence of hypothetical failures whose
four-price norm tends to infinity, $\rho\to0$ and $L\to\infty$.

Put $a=7/5$, $h=u+2v=-L\rho$, $C=L/2$, and $c=C/m$.
Assume stationary failure. Write $H=(1-r)(1-2r)$, $J=(1-r)H$,
$d_1(r)=(ar+2mr^2)/H(r)$ and $T(d)=75d/(55-34d)$.
The [upward simplex test](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#paying-the-opposite-first-impulse-sign-below-the-passive-threshold)
closes unless $d_1(\rho)<55/619$ and
$$G(\rho)=2\rho+(7/55)J(\rho)d_1(\rho)-T(d_1(\rho))>0.$$
Then $a+2m\rho<55/34$, so $m\rho<.11$.

## A shorter oversized pulse

For $u\le-(3/4)L/m$, extend the [exact oversized pulse](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#an-upward-sign-change-at-a-large-negative-passive-price)
from $\rho$ to $r=3/(25m)$. Put $R=mr$ and
$$B=\frac{b}{r}=\frac{L(r-\rho)}{-u-Lr}.$$
On this interval $0\le B\le(100/63)R\le4/21$ and $r\le.00012$.
With $x=r+b$, the required core stock is
$I=12b/[(1-x)(1-r)]$, and the required erased stock is
$D=[a+2R-(1-2R)B]r/[(1-x)(1-2r)]$. Hence $12b\le I\le12.004b$,
$1.20<D/r<1.641$, and $D/r+B\ge a+2R$.
The matching parameter is
$$\tau=\frac{6(1+b)D-6b+I}{110+16I-54b-(14-54b)D}.$$
Its denominator lies between $109$ and $110.01$. It follows that
$6(a+2R)/110.01\le\tau/r<.112$. In particular all the terminal
probabilities are proper except possibly the sign of the right trim.
For its numerator, writing $W=14\tau+6b(1-9\tau)$, the bounds give
$$\frac{W-I}{r}\ge\frac{84(a+2R)}{110.01}-6.01(100/63)R
 \ge 206933/1925175>0.$$
The final minimum of the affine expression occurs at $R=3/25$.
Thus $l=(W-I)/(6+W)$ is a proper trim with nonnegative erased endpoints.
Since $I\ge12b$, the same exact expression gives $l\le7\tau/3-b$.
At the upper endpoint the passive head $2r+b+(1-x)(1-2r)(1-r)l$
therefore has surplus against $25\tau/(1-9\tau)$ at most
$$2r-(68/3)\tau\le
 \left[2-(68/3)6(a+6/25)/110.01\right]r=-(302/11001)r.$$
At $\rho$ it is $G(\rho)>0$. A crossing supplies the fixed original
return. This part uses no upper restriction on $L$.

## The intermediate joining prices

Suppose henceforth that $0<c\le7/10$. Then $-.154<h<0$.
If the preceding test fails and $u\le3$, we have
$-1.05\le u\le3$ and $v=(h-u)/2\le.525$.
Choose the exact [quiet $01$ candidate](CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE.md#the-exact-two-player-arm-with-a-variable-passive-price).
At its scalar seam let $X,Y$ be the closing core coordinates. It has
$X/Y>68/41$, $X<2Y$ and $35KY=162-275Y/X$,
where $K=-(m+14/5)/5$. Thus
$$mY<5(275(41/68)-162)/35=37/68.$$
The last and every earlier player-1 hazard $y$ satisfy
$y\le X/(4+X)<Y/2$. Writing $x$ for player 0's hazard, the
ratio $y/x>g=34/41$. Hence the exact erased advantage divided by $x$
is bounded above by
$$1+u+g(v-18/5)+(C+3K)y
 \le 1-(18/5)g+3(1-g/2)+(1/10)(37/136)
 =-11267/55760<0.$$
Here $C+3K\le m/10$. Thus the quiet return is an original equilibrium.

## A global invariant for the corrected growing return

It remains to consider $u\ge3$. Use the actual four-price version
of the [corrected growing return](CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE.md#increasing-both-upper-bounds-to-fifteen-quarters).
Its two closing solos give $(W_e,Z_e,U_e)=(14t,16t,0)$ and target
$25t/(1-9t)$ on player 2. Put $d_0=(u-1)/12$, and use its same
diffuse solo-0 correction once already at the closure if $8/7<d_0$.
For incoming ratio $b<d_0$ and stock $W$ this correction has aggregate
$l=W(d_0-b)/(1+6d_0+W(d_0-b))$; it sends the ratio to $d_0$ while
leaving strictly positive core stock
$W(1+6b)/(1+6d_0+W(d_0-b))$. Both erased endpoints are nonnegative.

At any current $W>0$ and $d=Z/W\ge d_0$ the row is determined by
$$d=\frac{1-r}{1-2r}\left[d_0+
              (a+h)e/2+(C+m)xe\right],
 \quad e=r/w,\quad x=r+w/6,\quad w=W(1-x)(1-r)/2.$$
The field starts at $d_0$ and increases strictly to infinity as
$r\uparrow1/2$. Indeed $a+h>0$, $C+m>0$, and $x,e$ both increase
with $r$ since $x/(1-x)=r/(1-r)+W/12$. The resulting root is unique
and continuous, also where $d=d_0$. This applies for arbitrarily
large finite $u,C,m$.

The new erased ratio, before any further correction, is
$b=u/6+he+2Cxe$. Define
$$D=\max\left(8/7,\frac{u+c}{6(1-c)}\right),
 \qquad q=\frac{2c}{1+c}.$$
This bounds $d_0$ and the initial corrected ratio. If $d\le D$, then
$$e\le\frac{2(D-d_0)}{a+h},\qquad
 b\le u/6+q(d-d_0)\le D.$$
The last inequality follows since $(u+c)/(6(1-c))$ is the fixed point
of $s\mapsto u/6+q(s-d_0)$ and $q<1$.
If $D=8/7$, then $|h|e\le2(.154)(8/7)/(1.4-.154)<1/2\le u/6$.
Otherwise $D-d_0=(u+1)(1+c)/(12(1-c))$, so
$$\frac{|h|e}{u/6}
 \le \frac{.154}{1.246}\frac43\frac{1.7}{.3}
 =748/801<1.$$
Thus $b\ge0$ and the next corrected ratio $\max(d_0,b)$ is in
$[d_0,D]$. This proves the invariant for all $W>0$, with one finite
upper bound on $e$ for each fixed table.

Take $0<t\le1/72$. The corrected stock drops by at least a factor
of two per joint row. This bounds all remaining hazards and solo
corrections by a convergent geometric series and gives a continuous
limiting passive receipt $R(t)$. The initial correction obeys the same
stock and erased ledgers as every later one. In particular the
first-order telescopes, including that correction, still give
$R(t)/t\to599/21>25$. Here $m$ is fixed before $t\downarrow0$ and
the added receipt term $-2mxr$ sums to $O_m(t^2)$. Since this term
is nonpositive, the global upper bound from the original untrimmed
$(W_e,Z_e,U_e)$ is
$$R(t)\le(10/7)Z_e+(17/42)W_e=(599/21)t.$$
At $t=1/72$ this is strictly below $25t/(1-9t)$. A fixed positive
crossing, followed by truncation and diffusion, gives an original
uniform-equilibrium payoff against all behavioral replacements. The
terminal solo blocks for two different players give geometric survival
uniformly over deviations. The seven other erased rewards affect only
vanishing single-deadline microhazard errors.
