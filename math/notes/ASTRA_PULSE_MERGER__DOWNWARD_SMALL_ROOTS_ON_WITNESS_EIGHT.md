# Every downward sign change for an arbitrary fourth recipient on W8

**Theorem in ordinary mathematics.** Take the W8
singleton matrix
$$G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.$$
For recipients 0, 1, 2 the centered passive rewards sum the singleton entries
of the quitters, and their participating rewards are respectively $-3,-1,-1$
times that sum over the other quitters. Let $u,v,z,k$ be recipient 3's
centered entries on $03,13,013,01$. Define
$$Q(r)=(u+2v)r+2(z-u-v)r^2.$$
If $Q(r)=Lr(\rho-r)$ for some $L>0$ and $0<\rho<1/2$, then an
original uniform-equilibrium payoff exists. All seven other higher entries
of 3 and all four original own levels are arbitrary finite reals. Together
with the [constant-sign results](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md),
this leaves only the upward orientation $Q(r)=Lr(r-\rho)$ for the
arbitrary-recipient problem. All root sizes and all four tested prices
in the downward orientation are covered, including bounded boxes.
On the upward side, a hypothetical failure must satisfy
$u<C(1+L\rho)$ for an absolute constant. When $m=-k-1/5\ge1000$ it
must also satisfy $u>-10L/m$ and $|u|+|v|\le C'(1+L/m)$.
On the unbounded upward branch, a nonnegative passive price must
stay bounded and its joining price $u$ must satisfy the explicit
weak-passive resonance below. A finite negative square-root passive
scale in the strict slope region forces bounded $u$ and a different
explicit equality. Divergence in the four tested prices also forces
one weighted combination of two further passive-minus-joining
differences to diverge. The resonances, other upward regimes, and
arbitrary higher rewards in the three retained rows remain open.
The [independent proof review](../feedback/ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT__BY_CODEX_PRICE_SIMPLEX.md)
identifies its manuscript versions and the scope of each check. None of these results has been checked in Lean.

## The two existing calendars

Set $a=7/5$, $\delta=k+1/5$, $H(r)=(1-r)(1-2r)$, $J(r)=(1-r)H(r)$,
$P(r)=-ar+2\delta r^2$, $c=7/55$ and $T(d)=75d/(55-34d)$.
These are the actual diagonal dates $(r,2r,0,r)$ of the
[erased-recipient construction](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md#an-absorbing-return).
Recipient 3 has assigned Wait transfer $P+HD$, and 2 has passive
transfer $2r+JU$. Under stationary failure $F=(1-H)Q-P>0$ off zero.
In particular $\delta<a+\beta$, where $\beta=-L(1/2-\rho)<0$
is the endpoint of $Q(r)/r$ at $r=1/2$.
Write $d_1(r)=-P(r)/H(r)$ and $d_*=55/49$, so $T(d_*)=5$.

On $[0,\rho]$ the full-date demand $B=(Q-P)/H$ is strictly increasing.
Indeed with $\alpha=L\rho$ it has the formula
$$(\alpha+a)r/(1-r)+2(\beta+a-\delta)r^2/H(r).$$
It maps that interval onto $[0,d_1(\rho)]$. At any $d$ in this range
the reverse positive-offer return starts at $(U,D)=(cd,d)$ after the
closing solos. Prepend $r=B^{-1}(D)$ and set $(U,D)\leftarrow(2r+JU,Q(r))$.
Here $Q(r)\ge0$ and $D-Q(r)=F(r)/H(r)>0$ at each nonblank date.
The existing small-$p$ expansion and geometric-tail proof give a continuous
limiting passive value with strictly positive surplus over $T(d)$ near
zero. These facts hold on the closed interval through $\rho$, including
the possible transition directly to zero there. If $d_1(\rho)\ge d_*$,
stop at $d_*$, where all passive values are at most $4<5$. Otherwise, at
$d=d_1(\rho)$ this return consists of just the single pulse $\rho$.
It therefore also gives an original equilibrium if
$$G(\rho)=2\rho+cJ(\rho)d_1(\rho)-T(d_1(\rho))\le0.$$

It remains to consider $d_1(\rho)<d_*$ and $G(\rho)>0$. Then
$$d_1(\rho)<(55/34)\rho,$$
since $T(d)/d-cJ\ge15/11-c=68/55$. For every $0<h\le\rho$,
$G(h)>0$ as well. Indeed
$$d_1(h)/h=a/(1-h)+2(a-\delta)h/H(h)$$
is strictly increasing, as is $T(d_1(h))/d_1(h)-cJ(h)$, and their
positive product is subtracted from $2$ in $G(h)/h$.

Use the [normalized simplex](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#closing-every-face-of-the-simplex)
for $0\le\delta<a$, and the [negative-price simplex](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md#a-complementary-sector-with-a-nonpositive-joining-offer)
for $\delta<0$. The only possible obstruction to that construction is a
finite exceptional face with multiplier $\lambda>0$. Erasing the blank
dates leaves a positive list $r_1,\dots,r_n$ in physical order, with
$$ Z_1=0,\quad U_1=T(d),\quad Z_{n+1}=d>0,\quad U_{n+1}=cd,$$
$$ Z_i=P(r_i)+H(r_i)Z_{i+1}=Q(r_i)-\lambda,\qquad
 U_i=2r_i+J(r_i)U_{i+1}.$$
All $Z_i$ increase in physical order, because $P<0$ and $Z_1=0$.
Thus $Q(r_i)>0$, giving $r_i<\rho$. At the last date
$d=B(r_n)-\lambda/H(r_n)<d_1(\rho)$. In particular every erased
continuation is below $(55/34)\rho$. The following estimates contradict
$U_1=T(d)$.

## The previous pulses cannot pay for a bad last pulse

The strict single-pulse sign bounds the root by $\rho<b=3/50$. Indeed
$g(h)=d_1(h)/h\ge a/(1-h)$, and both factors in
$g(h)[T(d_1(h))/d_1(h)-cJ(h)]$ increase up to $\rho$. At $b$ their
product already exceeds $2$ even using the lower bound $d_0=ab/(1-b)$
instead of $d_1(b)$ in both factors: exactly
$$2-\frac{a}{1-b}\left[\frac{75}{55-34d_0}-cJ(b)\right]
=-\frac{440567}{190796875}.$$
Thus $d<.098$. Put $m=-\delta$. From $a+2m\rho=H(\rho)g(\rho)<55/34$
we get $m\rho<.11$. Stationary failure at $1/2$ gives
$$0<L<\frac{2(a+m)}{1-2\rho}.$$
In particular $L\rho<(.168+.22)/.88$ and
$L\rho^2/4<.0067$. All decimals here denote exact rational bounds.

Write $r=r_n$ and $q=Z_n=Q(r)-\lambda$. Then $0\le q<Q(r)=Lr(\rho-r)$,
so $q<.0067$. The earlier erased values all lie between zero and $q$.
For each date $i<n$,
$$1.23r_i< Z_{i+1}-Z_i=(1-H(r_i))Z_{i+1}-P(r_i)<1.65r_i.$$
The lower coefficient follows from $a-2\delta r_i\ge a-2ab>1.23$;
the upper uses $1-H(r_i)\le3r_i$ and
$a+2\max(m,0)\rho+3q<1.65$. Therefore each passive value $U_i$
up to and including the last date is at most
$$cd+2r+2q/1.23<.145.$$
As $1-J(r_i)\le4r_i$, each previous pulse increases $U$ in reverse
order by at least $(2-4\cdot.145)r_i$. Summing gives
$U_1\ge U_n+.86q$, including the empty sum when $n=1$.

At the last pulse $d=d_1(r)+q/H(r)$. Its extra terminal passive value
over the single-pulse calendar with demand $d_1(r)$ is
$cJ(r)q/H(r)=c(1-r)q\ge.119q$. The extra target costs at most $1.87q$,
since $T'$ increases and
$$\frac{T'(.098)}{H(.06)}=
\frac{14648437500}{7841897783}<1.87.$$
These estimates yield $U_1-T(d)\ge G(r)-.891q$. It remains to use the
price information in the downward sign change. Since $G(\rho)>0$,
the product formula for $G(h)/h$ gives
$$
 G(r)> r\,(68/55)[g(\rho)-g(r)]
 \ge r\,(68/55)\,2(a+m)(\rho-r).
$$
Indeed $T(d_1(h))/d_1(h)-cJ(h)$ is increasing and at least $68/55$,
while $g'(h)\ge 2(a+m)$ follows by differentiating
$a/(1-h)+2(a+m)h/H(h)$ and using $(h/H)'\ge1$.
The stationary endpoint bound on $L$ now gives
$$G(r)>(68/55)(1-2\rho)Q(r)>1.08q.$$
This contradicts $U_1=T(d)$ at every exceptional face. It also excludes
the single-date case since $G(r)>0$ there.

Both actual constructions provide the original, all-horizons conclusion
with the two distinct positive rival anchors in their cited proofs.
They allow arbitrary behavioral replacements, including perpetual Wait,
and signed original levels. The semantic endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
A remaining question is whether an upward exceptional impulse can be split
through its nonzero offer root while preserving both core comparisons.

## An upward sign change at a large negative passive price

For the upward orientation $Q(r)=Lr(r-\rho)$ with $L>0$, the same
original conclusion holds whenever
$$m=-k-1/5\ge1000,\qquad u\le-10L/m.$$
There is no bound on $L$, the initial slope, the root, or the seven
other higher entries. In particular every hypothetical sequence of
upward failures with $m\to+\infty$ must satisfy $mu/L>-10$ eventually.

The [first-impulse estimate for the upward simplex](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#paying-the-opposite-first-impulse-sign-below-the-passive-threshold)
already gives the equilibrium unless $d_1(\rho)<.089$ and $G(\rho)>0$.
The last inequality again gives $a+2m\rho<55/34$ and hence
$m\rho<.11$. Thus $[\rho,1/m]$ is a nontrivial interval. On it set
$$ b=\frac{Lr(r-\rho)}{-u-Lr},\quad x=r+b,\quad
 I=\frac{12b}{(1-x)(1-r)},\quad
 D=\frac{ar+2mr^2-(1-2mr)b}{(1-x)(1-2r)}. $$
The denominator $-u-Lr$ is at least $9L/m$, so $0\le b\le r/9$.
Use the [moving core-1 target](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#the-first-interval-has-a-moving-core-payoff)
$(0,6b,T,0)$ and one head date $(x,2r,0,r)$. Its erased forced offer
$Q(r)+(u+Lr)b$ is zero. Waiting requires precisely $D$ for its child,
and core 1's required child is $I$. In physical order the date is
followed by diffuse solos 0, 2 and 3. With
$$
 \tau=\frac{6(1+b)D-6b+I}{110+16I-54b-(14-54b)D},\quad
 W=14\tau+6b(1-9\tau),\quad l=\frac{W-I}{6+W},
$$
their aggregate probabilities are $l,4\tau,5\tau/(1-4\tau)$, and
$T=25\tau/(1-9\tau)$. These solve exactly the child and core ties by
the moving-target calculation. All quiet endpoints are nonnegative:
the last two solos start at $(0,W,0,16\tau)$, and the right side of
the joint date is $(0,I,l,D)$. The two anchors are positive.

Here are uniform feasibility bounds. Since $r\le.001$ and $b\le r/9$,
$$12b\le I<12.04b\quad(b>0),\qquad 1.28r<D<3.53r.$$
At $b=0$ use $I=0$. The numerator of $D$ lies between
$(a-1/9)r$ and $(a+2+1/9)r$ and its denominator exceeds $.996$.
The denominator of $\tau$ lies between 109 and 111, and its numerator
is at least $6D$ and at most $(6.001)(3.53)r+12.04r/9$.
Consequently $.054D<\tau<.208r$. We have
$W-I\ge14\tau-6.04b-54b\tau>0$ from these same bounds, so $0<l<1$.
All three solo probabilities are proper. On the head date 2 waits
optimally, with numerator $2r+b$ against its negative forced offer.
Its actual head payoff is $2r+b+(1-x)(1-2r)(1-r)l$.

At $r=\rho$, $b=I=0$ and the head surplus of 2 is exactly $G(\rho)>0$.
At $r=1/m$, $D\ge3.4r$ so $\tau>(6/111)(3.4r)$. Since
$l\le W/6\le(7/3)\tau+b$ and $T\ge25\tau$, the surplus here is
at most $2r+2b-(68/3)\tau<0$. All expressions are continuous,
so an interior crossing closes the core and erased seams and the passive
payoff exactly. The fixed positive anchors, solo mesh and geometric
rival-survival comparison of the cited moving-target proof apply to this
single word with the four original signed own levels.

## Uniform positive joining-price bound across upward small roots

For $Q=Lr(r-\rho)$, suppose
$$u\ge100000(1+L\rho).$$
This gives an original uniform payoff whenever $\delta\le7/5$, with
arbitrary $\rho$, and also for every $\delta>7/5$ when $\rho\le1/1000$.
Together with the [bounded residual away from zero](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#the-small-root-boundary-is-the-only-possible-escape-in-the-four-tested-prices),
some finite universal constant in place of $100000$ therefore suffices
at all roots and passive prices. In particular for $m=-\delta\ge1000$
every possible failure has $|u|+|v|\le C(1+L/m)$ for an absolute $C$,
while $z$ can still be of order $L$.

Assume stationary failure. Use the [chain of full dates and single partial dates](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#a-continuous-interpolation-of-full-diagonal-dates-for-large-positive-u).
A full chronological date with $Q(r)=d$ leaves erased successor demand
$D^0=(d-P(r))/H(r)$. Start with the full date $\rho$, then follow these
nodes. An interval at a node of demand $d$ goes from $r=0$ to the next
upward $Q(r)=d$ or the first $D^0=6/5$, whichever occurs first,
with $Q(r)\le d$. The finite termination proof there uses only $F>0$,
so it applies before checking the actual trim prices. We establish a
uniformly feasible positive-surplus starting node with $d\ge .01\rho$.

For $\delta\le a=7/5$, the exceptional simplex bound already gives
$G(\rho)>0$ and $d_1(\rho)<.2$, or solves the original game. Here
$d_1(\rho)\ge a\rho$ by the formula for $g$ above, so $\rho<1/7$ and
this first node suffices. For $\delta>a$, take $\rho\le.001$.
Stationary failure gives $0<d_1(\rho)\le a\rho/(1-\rho)$, and the
single-pulse surplus is strictly positive, for instance from
$d_1(\rho)/\rho<1.402$, $T(d_1)/d_1<1.366$, and $1.402(1.366)<2$.
When $d_1\ge.01\rho$ this node again suffices.

Otherwise set $K=\delta\rho$ and $\Lambda=L\rho^2$. From
$a-2K=H(\rho)d_1/\rho<.01$ we get $K>.695$.
Stationary failure at $2\rho$ gives
$a-4K+2(3-4\rho)\Lambda>0$, hence $\Lambda>.22$.
Whenever $d<.01\rho$ the next full root satisfies
$$\rho<r\le\rho+d/(L\rho)<1.001\rho.$$
The numerator $-P(r)$ is decreasing on this root interval since
$a-4K<0$. It follows that
$D^0\le(d+H(\rho)d_1)/H(r)<.021\rho$. The successive increments
$F(r)/H(r)$ have a positive minimum on the fixed table's compact
interval $[\rho,1.001\rho]$. Thus the first node with $d\ge.01\rho$
exists, and there $T(d)<2\rho$. Its first full pulse alone delivers
$2\rho$ to player 2, and all other payments are nonnegative, giving
strictly positive surplus as required.

On every interval starting at or after the chosen node, we have
$.01\rho\le d\le D^0\le6/5$, since $F>0$ and $Q\le d$.
Use the exact two solo-0 trims and joint date of the cited proof:
$$
 b=\frac{d-Q(r)}{u+1-d+Lr},\quad x=r+b,\quad
 I=\frac{12b}{(1-x)(1-r)},\quad
 D=\frac{H D^0+(d-2-2\delta r)b}{(1-x)(1-2r)} .
$$
The global bound $Q(r)\ge-L\rho^2/4$ ensures $b\le.00026d$.
For $r\le\rho$ we have $H\ge(6/7)(5/7)>.61$, thus
$b/H<.0005D^0$. For $r\ge\rho$, use
$d-Q=H(D^0-Q)-F$ and $Q\ge0$ to get $b/H\le D^0/(u-.2)$.
Also $2\delta r<a+(3-2r)Q\le a+3d\le5$, by $F>0$
for $r>0$; the weak bound is immediate at zero. Consequently
$$D\ge D^0-7b/H\ge.996 D^0,\quad I\le49b\le.013d.$$
Indeed the numerator defining $D$ is positive and its denominator is
at most $H$, while $r<1/2$ and $x<.501$ throughout. These inequalities
imply $I\le7D/8$ and $(1+b)d-b>0$, the two trim feasibility conditions.

For the canonical closing demand write $d_e=(6D+I)/(6+I)$.
This is exactly the parameter satisfying
$d_e=110\tau/(6+14\tau)$ at $\tau=(6D+I)/(110+16I-14D)$.
Stop the family as soon as $d_e=d_*=55/49$.
Before and at this threshold the last denominator is positive since
$110+16I-14D=(6+I)(110-14d_e)/6$.
The final solo probabilities are proper and positive where required,
because $\tau=6d_e/(110-14d_e)$ corresponds to $p\le1/2$;
the right trim may have zero length. If the chain reaches $D^0=6/5$
then $I\le.0156$ and $d_e\ge6(.996)(6/5)/(6+.0156)>d_*$.
Thus a first stop occurs along this finite path. The physical returns
and the passive surpluses agree at successive full-date conversions,
as in the two-trim construction. The initial surplus is positive,
and at the stop $T(d_*)=5$ exceeds every passive payoff of player 2,
whose receipts are at most 4. An interior crossing gives the desired
fixed original uniform payoff with arbitrary signed levels and all
seven untested entries free. Finally under a surviving $m\ge1000$
the simplex inequality $m\rho<.11$ and the negative-$u$ exclusion
in the preceding section combine with $v=(-L\rho-u)/2$ to give
the stated two-price bound.

## A necessary resonance in the weak-passive singular limit

Suppose a sequence of hypothetical failures satisfies
$Q=Lr(r-\rho)$, $L\to\infty$, $\rho\to0$ and
$\delta/\sqrt L\to0$. Write $\epsilon=1/\sqrt L$, $\theta=\rho/\epsilon$
and $\gamma=\epsilon u$. Define the fixed number $d_*>0$ by the
unique positive zero in $(0,1/2)$ of
$$
 f(d)=\frac12+(cd-1/2)(1+3d/a)^{-4/3}-T(d),
 \qquad c=7/55,\quad a=7/5 .
$$
Then $\theta$ remains bounded, and necessarily
$$\gamma+\frac{\theta+\sqrt{\theta^2+4d_*}}2\ \longrightarrow\ 0.$$
Thus even when the passive price itself diverges, a weak-passive
failure requires a strictly negative joining price of order $\sqrt L$
with the displayed leading coefficient. This necessary condition does
not exclude failures at the resonance.

### Exact composition using a finite reserve of core 1

Write $s$ for the incoming required stock of core 1 divided by 6 and
$Z,U$ for the incoming erased and passive-2 values. If a diffuse
solo 0 goes from this stock to $b\ge s$ in physical order, its
aggregate probability is $(b-s)/(1+b)$. Its transfer of reward 1 to
both observers preserves their normalized requirements
$$d=(Z+s)/(1+s),\qquad V=(U+s)/(1+s).$$
Thus immediately to its right the erased requirement is $(1+b)d-b$.
On the next $013$ date take hazards $(r+b,2r,0,r)$. Equality with
the true erased Quit offer means
$$Q(r)+(u+1-d+Lr)b=d.$$
The required successor core stock is $s'=2b/[(1-r-b)(1-r)]$.
Write $H_x=(1-r-b)(1-2r)$ and $J_x=H_x(1-r)$. The required
unnormalized erased value is
$$D=[H D^0+(d-2-2\delta r)b]/H_x,\qquad D^0=(d-P(r))/H.$$
Set $d'=(D+s')/(1+s')$. The normalized passive transfer is
$$
 V=A+BV',\qquad A=\frac{2r(1+2b)}{1+b},\qquad
 B=\frac{(1-2r)[(1-r)^2+(1+r)b]}{1+b}.
$$
Indeed its numerator before dividing by $1+b$ is
$2r+2b+J_x[(1+s')V'-s']$, and $J_xs'=2b(1-2r)$.
These identities realize a sequence of such dates with independent
normalized transfers whenever the next $b$ is at least $s'$. The
last core requirement $6s'$ is reached by trimming the preparation's
$W$ as before. Its normalized end demand determines
$\tau=6d'/(110-14d')$, $W=14\tau$ and normalized passive value $cd'$.
In fact $(6D+6s')/(6+6s')=d'$ is the two-trim end identity.
At $b=r=0$ the normalized transfer is the identity.

### Canonical nodes at a transverse zero

All arguments in this section are along the alleged failure sequence.
Stationary failure at $\rho/2$ gives
$a-\delta\rho-(3-\rho)L\rho^2/4>0$, hence $\theta$ is bounded.
Pass to a subsequence so $\theta\to\theta_0\ge0$. Start with the
full pulse $\rho$ at erased demand zero. From each later demand $d$
the full pulse is $r=\epsilon t$, where
$t=(\theta+\sqrt{\theta^2+4d})/2$, followed by demand $D^0$.
On $0\le d\le.6$, all full hazards are $O(\epsilon)$ and
$$D^0-d=(a+3d+o(1))r$$
uniformly. This follows by expansion of $H$ and $P$, since
$|\delta|r=o(1)$. The demands increase across $.5$ in finitely
many steps per table by strict stationary failure, $r\ge\rho>0$
and the positive lower bound on the increment divided by $r$.

Write $S$ for the product of $J$ over a full prefix and $E$ for its
sum of passive-2 receipts $2r$ weighted by the preceding survival.
Uniformly up to a demand $.5+O(\epsilon)$ we obtain
$$ S=(1+3d/a)^{-4/3}+o(1),\qquad E=(1-S)/2+o(1). $$
The sum of the full hazards is bounded by the demand increments and
$\sum r^2=O(\epsilon)$. Summing
$\log J=-4r+O(r^2)$ and
$\log(a+3D^0)-\log(a+3d)=3r+o(r)$ gives the first assertion.
Summing $2r=(1-J)/2+O(r^2)$ gives the second.
Closing at each node with the usual exhaustive solo-0 trim and
two terminal solos gives surplus $E+Scd-T(d)=f(d)+o(1)$.

The function $f$ is strictly concave on $[0,1/2]$. In fact the derivative
of $1/2+(cd-1/2)S(d)$ is
$S(d)[c+4(1/2-cd)/(a+3d)]$, a positive strictly decreasing function
there, where $S(d)=(1+3d/a)^{-4/3}$. The target $T$ is strictly convex.
We have $f(0)=0$, $af'(0)=2-68a/55>0$, and $f(1/2)<0$. Thus the
stated $d_*$ exists with $f'(d_*)<0$. Choose a fixed positive demand
below $d_*$ where $f>0$, and select the first pair of consecutive
nodes with surplus of opposite signs after this demand. Equality at
any node already gives the original calendar. The nodes exist, both
demands tend to $d_*$, and their surplus magnitudes are bounded by
$C_0\epsilon$ for some fixed $C_0$. The last bound follows directly
by the one-date updates of $E,S,d$, each $O(\epsilon)$, and bounded
$T'$; it does not require an $O(\epsilon)$ error in the limiting
surplus approximation.

For a fixed finite suffix of these nodes with $r,b=O(\epsilon)$, the
exact normalized formulas above yield, uniformly at bounded scaled
$r,b$ and at $d$ near $d_*$,
$$d'=d+(a+3d)r+o(\epsilon),\qquad
 A=2r+O(\epsilon^2),\qquad B=1-4r+O(\epsilon^2).$$
Indeed in $D$ the additional first-order term is $(2d-2)b$;
normalizing with $s'=2b+O(\epsilon^2)$ adds $(2-2d)b$. The price
term $\delta r(r+b)$ is $o(\epsilon)$. Therefore changing that suffix
from full hazards $r_i^0$ to new hazards $r_i$ changes its closing
surplus by
$$K_*\sum_i(r_i-r_i^0)+o(\epsilon),\qquad
 K_*=S(d_*)(2-4cd_*)+[cS(d_*)-T'(d_*)](a+3d_*)
     =(a+3d_*) f'(d_*)<0.$$
This follows by using the same unchanged prefix payoff and survival
in the two compositions. All estimates are for a fixed finite suffix
chosen before sending $L$ to infinity.

### Changing finitely many last pulses

Extract a subsequence with $\gamma\to\gamma_0$ in the extended reals.
The case $\gamma_0=+\infty$ is excluded by the uniform positive-$u$
theorem above because $\theta$ is bounded. For $0<\gamma_0<\infty$,
interpolate between the two adjacent nodes by the usual single partial
pulse, varying $r$ from zero to its full root and taking
$b=(d-Q)/(u+1-d+Lr)$. Here $d\to d_*>0$ and $b=O(\epsilon)$,
so both trims are proper, every erased endpoint is positive,
and the end demand stays near $d_*$. At $r=0$ the date and the
two trims exhaust the same core stock as the preceding node;
at the full root the date attaches to the following node. A
continuous crossing gives the original equilibrium for large indices.

For $\gamma_0=-\infty$, use the last positive-surplus node and
oversize its last pulse, increasing $r$ from its full root to
$M\epsilon$ with $M>(\theta_0+\sqrt{\theta_0^2+4d_*})/2$ fixed.
The same tie formula now has negative denominator and $b\ge0$,
$b=o(\epsilon)$ uniformly. By choosing $M$ large, the strict
negative coefficient $K_*$ makes the surplus at this endpoint
negative even given the initial $C_0\epsilon$ allowance.
This physical family again crosses.

It remains to consider finite $\gamma_0\le0$. Put
$t_*=(\theta_0+\sqrt{\theta_0^2+4d_*})/2$. Suppose $-\gamma_0\ne t_*$.
A last row with $b=\epsilon h$, $h\ge0$ bounded, has its positive
scaled root determined exactly by
$$t^2+(h-\theta)t+\gamma h+(1-d)\epsilon h-d=0.$$
At any fixed bound on $h$ it converges uniformly for $d\to d_*$
to the unique positive root $t(h)$ of
$t^2+(h-\theta_0)t+\gamma_0h-d_*=0$. The constant term of the
limiting polynomial is at most $-d_*$, so there is also a unique
continuous positive root throughout the finite-table family.
Here $t(0)=t_*$ and $t(h)\to-\gamma_0$ as $h\to\infty$.
Choose finite $H$ so all $h\ge H$ give
$|t(h)-t_*|>|\gamma_0+t_*|/2$ with the same sign as $-\gamma_0-t_*$.
Choose an integer $N$ so
$N|K_*|\,|\gamma_0+t_*|/2>2C_0$.

If $-\gamma_0>t_*$ start at the positive node of the adjacent pair;
otherwise start at the negative node. Replace its last $N$ dates,
in physical order, using $b_i=\epsilon 3^{i-1} h$ for $0\le h\le H$
and solve the exact quadratic successively. These nodes have at least
$N$ full predecessors for large indices because their demands tend
to $d_*>0$ and the mesh tends to zero. For fixed $N,H$ all $b,r$
tend uniformly to zero and all normalized erased values in this suffix
tend uniformly to $d_*$. Since $s'_i=(2+o(1))b_i$, the next stock
$3b_i$ suffices, also at $h=0$ by equality. The final stock is
$o(1)$ while the closing core stock tends to $14\tau(d_*)>0$.
The erased endpoints are positive, and the passive-2 suffix values tend
to $cd_*>0$. Thus every trim is physical, 2 optimally waits on the
joint dates, and the actual erased and core ties hold throughout.
At $h=0$ this is the starting node. At $h=H$ the difference from
its surplus divided by $\epsilon$ tends to
$K_*\sum_{i=1}^N[t(3^{i-1}H)-t_*]$, enough to reverse its sign.
The continuous family therefore has a genuine zero for each large
index. At the crossing the two fixed rival anchors, solo diffusion
and the exact joint comparisons give the original uniform payoff.
Arbitrarily large fixed $N,H$ in this contradiction require no uniform
choice of periods or horizons across different reward tables.

Only the subsequential limit $\gamma_0=-t_*$ survives. Since every
subsequence with a different limit pair is excluded, the claimed
necessary resonance follows.

## A nonzero passive price on the square-root scale

Continue to take $L\to\infty$, $\rho\to0$, $\epsilon=1/\sqrt L$.
Every hypothetical failure sequence with $\delta\ge0$ must satisfy
$\epsilon\delta\to0$, hence obeys the preceding weak-passive resonance.
There is also a necessary resonance on the opposite side. Pass to a
subsequence with $\epsilon\delta\to\Delta<0$ finite and
$\theta=\rho/\epsilon\to\theta_0$. Assume the strict inequality
$-\Delta\theta_0<37/340$. Then $u$ stays bounded. Define
$$
 t(d)=\frac{\theta_0+\sqrt{\theta_0^2+4d}}2,\quad
 g(d)=a+3d-2\Delta t(d),\quad
 S(d)=\exp\left(-4\int_0^d\frac{dy}{g(y)}\right).
$$
At the unique positive zero $d_0\in(0,1/2)$ of
$1/2+(cd-1/2)S(d)-T(d)$, a failure requires the additional equality
$$
 S(d_0)(2-4cd_0)=[T'(d_0)-cS(d_0)](a+3d_0-2\Delta\theta_0).
$$
The argument leaves this equality and the non-strict slope endpoint
open. It applies throughout the unbounded seven-dimensional completion
because it uses only the true $013$ comparisons and diffuse solo anchors.

### An interior pair of nodes for both signs

Stationary failure at $\rho/2$ bounds $\theta$ whenever
$\epsilon\delta$ stays bounded. For $\delta\ge0$ this same inequality
bounds $\theta$ without assuming a bound on $\epsilon\delta$.
Stationary failure at $r=\epsilon$ then gives
$2\epsilon\delta<a+(3-2\epsilon)(1-\theta)\le a+3$.
It suffices to rule out every positive finite subsequential limit
$\Delta$. Pass also to limits of $\theta$ and of $\gamma=\epsilon u$
in the extended reals.

The full-node mesh in demand is $O(\epsilon)$ up to demand $.5$,
since each $r=\epsilon t$ with bounded $t$. For each fixed table
positive increments and finite passage through $.5$ follow by strict
stationary failure on the compact interval of full roots, starting at
$r=\rho>0$. If $\Delta<0$, the formula
$D^0-d=[g(d)+o(1)]r$ holds uniformly there, with $g\ge a$.
Summing $\log J$ using the uniformly continuous $1/g$ and the
demand mesh gives the stated survival $S(d)$, uniformly in that
range. The receipt sum is $(1-S(d))/2+o(1)$ as in the weak-passive
proof. The limiting surplus has derivative
$S(d)[c+(2-4cd)/g(d)]-T'(d)$, strictly decreasing for
$0\le d\le1/2$ because $g$ increases. Its initial derivative
is positive precisely when $-\Delta\theta_0<37/340$.
Its value at $.5$ is negative. It therefore has the claimed unique
positive zero $d_0$ and adjacent opposite-surplus nodes converging there.

If $\Delta>0$ we only need to find the adjacent nodes away from zero,
even if the demand increments approach a stationary bottleneck.
At a small, fixed positive demand $d$ select the first node crossing
it, whose demand tends to $d$. The full increments up to this node are
at most $(a+3d+o(1))r$ by $P\ge-ar$. The product of passive survivals
is at most $\exp[-(4-o(1))\sum r]$ uniformly, and every prefix
receipt sum is at least $(1-S)/2$ since $2r\ge(1-J(r))/2$.
Consequently the limiting lower bound for the surplus at the node is
$$1/2+(cd-1/2)\exp[-4d/(a+3d)]-T(d).$$
This vanishes at zero with strictly positive derivative
$c+2/a-15/11$. At a node reaching $.5$ the surplus is strictly
negative: the passive value is a convex average of its end value
and the per-date ratios $2r/(1-J(r))=1/2+O(\epsilon)$, while
$T(.5)>1/2$. Hence there is an adjacent positive-negative pair,
with all limit demands $d_0$ in a compact subinterval of $(0,1)$.
By passing to a subsequence take limits $d_0$ and $S_0$ of the
common demand and prefix survival. For $\Delta<0$ use
$S_0=S(d_0)$. In either case the absolute values of the two
surpluses are at most $C_0\epsilon$, by the exact one-date updates.

### The effect of the last few corrected dates

Put $t_0=t(d_0)$, $P_*=S_0(2-4cd_0)$ and
$A_*=T'(d_0)-cS_0>0$. The normalized formulas give the following
increment to surplus on a corrected date of $r=\epsilon R$,
$b=\epsilon B$ with $R,B$ in a fixed bounded interval:
$$\epsilon\,\Phi(R,B)+o(\epsilon),\qquad
 \Phi(R,B)=R[P_*-A_*(a+3d_0-2\Delta(R+B))].$$
This formula compares adding that date to directly closing the same
prefix at its required normalized demand. Indeed the priced term in
the demand increment is $-2\delta r(r+b)$, and the normalized passive
transfer otherwise has the same expansion as in the preceding proof.
For fixed finite suffixes just sum the increments; the limiting
$d_0,S_0$ are the same at all their nodes. Since the canonical
increment across the adjacent pair is nonpositive, $F_0=\Phi(t_0,0)\le0$.

If $\gamma\to+\infty$ the preceding positive-$u$ theorem applies.
If $\gamma$ tends to a strictly positive finite limit, interpolate
between the two full nodes with $r$ from zero up to its full root;
the same $O(\epsilon)$ stock and positive demand bounds apply as in
the weak-passive case. If $\gamma\to-\infty$, oversize one full
pulse to $M\epsilon$ with $b=o(\epsilon)$.
Here $\Phi(M,0)\to\operatorname{sign}(\Delta)\infty$ as $M\to\infty$:
use the negative-surplus node as start for $\Delta>0$ and the
positive-surplus node for $\Delta<0$. One fixed sufficiently large
$M$ reverses its sign. The same argument works for finite
$\gamma_0<0$ with $b=\epsilon B$ varied instead: the positive
root $R(B)$ tends to $-\gamma_0>0$, hence
$\Phi(R(B),B)\to\operatorname{sign}(\Delta)\infty$.
All these are genuine properly trimmed pulses at the fixed tables.

Only $\gamma\to0$ remains. The limiting tie then gives
$R(B)^2+(B-\theta_0)R(B)=d_0$, and therefore
$$\Phi(R(B),B)=2A_*\Delta d_0+
 R(B)[P_*-A_*(a+3d_0-2\Delta\theta_0)].$$
Since $R(B)\to0$, the limit is $2A_*\Delta d_0$.
If this differs from $F_0$, use a fixed finite suffix
$b_i=3^{i-1}H\epsilon$ exactly as in the weak-passive proof.
For sufficiently large fixed $H$ each pulse changes the normalized
increment from $F_0$ in the same direction by an amount bounded
away from zero. An arbitrarily large fixed number of such pulses
overcomes $C_0$. If the direction is positive, start at the
negative node; otherwise start at the positive node. The genuine
solo trims fit because the final stock is still $O(\epsilon)$ and
$d_0>0$. For $\Delta>0$ the limit is positive whereas $F_0\le0$.
This excludes every positive $\Delta$. For $\Delta<0$ equality is
exactly the asserted resonance, by $t_0>0$.

### Divergent joining prices at the remaining negative resonance

Even when $\gamma\to0$ and the last equality holds, an unbounded
$u$ does not survive. For $u\to+\infty$ use the usual underfilled
pulse at the positive-negative seam, varying $0\le r\le r_{\rm full}$
and solving the tie for $b$. Here $b=O(1/u)=o(1)$ and
$rb=O(\epsilon^2)$ because $u+1-d>0$ and
$d-Q\le d+L\rho^2/4=O(1)$. More precisely
$rb\le (d+L\rho^2/4)/L$. All normalized demands stay
$d+O(\epsilon)$ by the identity below, and child stock is $o(1)$.
The exact underfilled endpoints are the adjacent nodes, giving a crossing.

For $u\to-\infty$ take a prefix just before the positive node and
vary $b$ from zero to $B_*/|u|$ with $B_*>0$ fixed.
The positive root of the exact quadratic in $r$ exists continuously
throughout, since its constant coefficient is $(u+1-d)b-d<0$.
It has $r=O(\epsilon)$ and $Lrb=O(1)$ uniformly: indeed
$Lr^2+Lbr=d-(u+1-d)b+L\rho r$, with $\rho/\epsilon$ bounded.
At the final $b$, $b/\epsilon\to\infty$, hence $r/\epsilon\to0$
and $Lrb\to d_0+B_*$. To verify the resulting real demand and
stock estimates also at this larger scale, direct subtraction in
the normalized erased formula gives
$$d'-d=
\frac{r\{(1-r)[a+(3-2r)d-2\delta r]
       +b[2dr-2-2\delta(1-r)]\}}
     {(1-2r)[(1-r)^2+(1+r)b]}.$$
Thus $d'=d+O(\epsilon)$ on the path and at its end
$(d'-d)/\epsilon\to-2\Delta(d_0+B_*)$.
The exact normalized passive constant term and survival change there
are $O(r)=o(\epsilon)$. The resulting incremental surplus divided
by $\epsilon$ tends to $2A_*\Delta(d_0+B_*)$.
For negative $\Delta$ choose fixed $B_*$ sufficiently large that
this decreases the canonical surplus by more than $C_0\epsilon$.
Both right stock and left trim are $o(1)$ over the path, all relevant
erased and passive endpoints stay positive, and the resulting exact
zero is physical. This excludes either divergent sign of $u$ at the
remaining negative resonance. No boundedness of the seven other
prices or table-uniform horizon is required.

### The passive price is bounded at the weak-passive resonance

Along every weak-passive failure sequence above, $\delta$ stays bounded.
Suppose on the contrary $|\delta|\to\infty$ along a subsequence
and its sign is constant. Write $\theta\to\theta_0$, take $d_*,t_*$
from the weak-passive proof, and use the already necessary condition
$\epsilon u\to-t_*<0$. The prefix just before either node of the
adjacent positive-negative pair has demand tending to $d_*$.
Vary $b$ from zero to $H_*/|\delta|$, with $H_*>0$ fixed.
The true tie has a continuous positive root throughout, since its
constant coefficient $(u+1-d)b-d$ is strictly negative. If
$h=b/\epsilon$ and $t=r/\epsilon$, the root solves
$$t^2+(h-\theta)t=d-[\epsilon u+(1-d)\epsilon]h.$$
All these roots stay uniformly bounded even if $h$ grows: test any
fixed $t$ above both limiting positive root at $h=0$ and $t_*$
with strict margin, putting the terms in $h$ on the left. At the
final $h$, which tends to infinity by $\epsilon|\delta|\to0$,
divide the quadratic by $h$ to obtain $t\to t_*$. The exact
$d'-d$ identity above now yields at the endpoint
$$(d'-d)/\epsilon\longrightarrow
 t_*[a+3d_*-2\operatorname{sign}(\delta)H_*].$$
Throughout the entire interval it is $O(\epsilon)$, since
$|\delta|b\le H_*$, $r=O(\epsilon)$, and $b=o(1)$.
The normalized passive transfer also satisfies $A=2r+o(\epsilon)$
and $B=1-4r+o(\epsilon)$ uniformly, by its exact rational factors.
Both trims therefore fit the positive terminal stock; erased and
passive endpoints are positive.

Comparing to the same prefix's full-date continuation, the change at
this endpoint divided by $\epsilon$ tends to
$$2[T'(d_*)-cS(d_*)]t_*\operatorname{sign}(\delta)H_*.$$
Its coefficient in absolute value is strictly positive. Starting at
the negative node for positive $\delta$, or at the positive node for
negative $\delta$, choose fixed $H_*$ large enough to exceed $C_0$.
The true finite calendar then crosses. In particular every sequence
of hypothetical failures with $L\to\infty$, $\rho\to0$ and
$\delta\ge0$ has its passive price bounded, as well as the negative
joining-price resonance of the weak-passive theorem.

## Two further erased-row prices must separate at an escape

Write $p_{12},p_{012}$ for recipient 3's centered passive rewards on
$12,012$, and $j_{123},j_{0123}$ for its centered joining rewards on
$123,0123$. Fix any finite upper bound on
$$27(p_{12}-j_{123})+41(p_{012}-j_{0123}).$$
Then the four tested prices $k,u,v,z$ of any hypothetical W8
erased-row failure satisfy a common finite bound, with no bound on
the remaining three entries or the individual values in the two
differences. This is a compactness reduction for such rows.

Indeed stationary failure at the first sure vertex of the
[upper erased arc](ASTRA_ORDINARY_DEGREE__PASSIVE_PRICE_EXTREMA_ON_WITNESS_EIGHT.md#one-price-with-ten-arbitrary-entries)
requires strict preference for Wait by 3. There the actual hazards
are $(41/68,1,3/17,49/68)$, so the two literal offers give
$$
 27(p_{12}-j_{123})+41(p_{012}-j_{0123})
 >\frac{14}3[27(\beta+6/5-k)+14(z-k)],\quad \beta=v+z.
$$
To see the coefficients, condition first on whether 2 quits. Without
2 the forced-minus-passive difference is
$[27(v+6/5)+41(z-k)]/68$; with 2 it is the negative of the
left side divided by 68. The corresponding probabilities are $14/17$
and $3/17$. Also $z>k$ by failure of the sure pair. On every sequence
of hypothetical failures escaping in the four tested prices the
[negative passive cone theorem](CODEX_PRICE_SIMPLEX__AN_UNBOUNDED_NEGATIVE_PASSIVE_CONE_ON_WITNESS_EIGHT.md)
gives $L\to\infty$ and $\rho\to0$ in the upward orientation, hence
$\beta=L(1/2-\rho)\to\infty$. The positive part of $k$ is bounded
on any such sequence by the two square-root-scale results above.
The displayed lower bound consequently tends to infinity, indeed
at least linearly in $L+\max(-k,0)$ up to a fixed additive constant.
This proves the compactness assertion.
