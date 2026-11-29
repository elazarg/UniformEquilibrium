# Interpolating diagonal impulses at unbounded W8 joining prices

**Internal ordinary theorem, pending independent review.** Fix the three
additive recipient rows and W8 singleton matrix of the
[arbitrary-recipient problem](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md).
Let $u,v,z$ denote the actual centered row-3 joining prices on $03,13,013$.
Every triple in the following unbounded cone section admits an original
uniform-equilibrium payoff, with all eight other higher rewards of 3
arbitrary, including its actual passive price $k=Z_3(01)$:
$$
 L=2(z-u-v)\ge200,\qquad u\ge(12/25)L,\qquad
 49/1000\le\rho=-(u+2v)/L\le51/1000.
$$
For example this includes every $\lambda(100,-55,145)$, $\lambda\ge1$.
The construction allows the three prices to vary independently subject to
these inequalities. All four original own levels can be signed. It leaves
arbitrary retained rows open.

On a diagonal date $(r,2r,0,r)$, write
$$
 H(r)=(1-r)(1-2r),\quad J(r)=(1-r)H(r),\quad
 P(r)=-(7/5)r+2\delta r^2,\quad Q(r)=Lr(r-\rho),\quad \delta=k+1/5.
$$
Here $P,Q$ are player 3's passive numerator and actual offer; player 2's
passive numerator is $2r$ and its offer $-2r$. If
$(1-H)Q-P$ vanishes anywhere in $(0,1/2]$, there is a stationary
equilibrium, by the cited stationary test. Otherwise it is positive there,
since it starts with derivative $7/5$. In particular $P(\rho)<0$ and
$\delta<7/(10\rho)$.

## A single pulse and the exceptional simplex face

Write $c=7/55$, $d_1(r)=-P(r)/H(r)$ and
$T(d)=75d/(55-34d)$. For the diagonal closing solos, $d$ is the value
of 3 just before the solo blocks, and $cd$ is player 2's value there.
These follow from the usual preparation with $p=15d/(55-19d)$.
Set $d_1=d_1(\rho)$. If $d_1<55/49$, define the single-pulse surplus
$$ F_1=2\rho+J(\rho)c d_1-T(d_1). $$

For $\delta\le7/5$ the normalized simplex construction, or its
negative-$\delta$ version, supplies the equilibrium unless it has a
$c_{\rm simplex}=1$ fixed point with positive multiplier. In the latter
case its head has $Z_b=0$, $U_b=T(d_e)$ and $d_e<55/49$, with both
core values zero. Every active $r$ has $Q(r)=Z+\lambda>0$ and hence
$r>\rho$. Indeed the assigned chronological values of 3 start at zero
and increase, since $P(r)\le0$. Each active date increases $Z$ by at
least $d_1(r)$. Moreover
$$g(r)=d_1(r)/r=(7/5)/(1-r)+2(7/5-\delta)r/H(r)$$
is positive and strictly increasing. Thus $d_1<d_e$. After the first
active hazard $h>\rho$ the assigned value is exactly $d_1(h)$. All
remaining passive contributions of 2 sum to at most
$2(d_e-d_1(h))/g(\rho)$, even if their survival weights are discarded.
This bounds the entire payoff by
$$
 T(d_e)\le 2h+J(h)\left[c d_e+\frac{2}{g(\rho)}(d_e-d_1(h))\right].
$$
If $F_1\le0$, then $2/g(\rho)\le T(d_1)/d_1-cJ(\rho)$ and
$J(\rho)[c+2/g(\rho)]<T'(d_1)$: multiply the first bound by
$J(\rho)<1$ and use $T(d_1)/d_1>cJ(\rho)$. The preceding right
side less $T(d_e)$ therefore decreases in $d_e\ge d_1(h)$. At its
lower endpoint it is strictly negative because
$$
 2-g(r)\,[75/(55-34d_1(r))-cJ(r)]
$$
is strictly decreasing in $r$ wherever $d_1(r)<55/34$ and equals
$F_1/\rho$ at $r=\rho$. This contradiction excludes every positive
multiplier. It proves the desired original equilibrium whenever
$d_1\ge55/49$ or $F_1\le0$ on this passive-price region.

In particular all $\delta\le0$ are covered: if $d_1<55/49$ then
$H(\rho)<.86$, $J(\rho)<.82$ and $g(\rho)\ge1.4/.86$ force
$2-g(\rho)[75/55-cJ(\rho)]<0$. For $\delta\ge7/5$ and $P(\rho)<0$
one instead has $0<d_1\le(7/5)\rho/(1-\rho)<.076$.
Here $J(\rho)>.80$ and $g(\rho)<1.476$ yield
$2-g(\rho)[75/(55-34d_1)-cJ(\rho)]>0$. Consequently every still
unresolved case has $0<\delta<7/(10\rho)$, $0<d_1<.09$, $F_1>0$.
For $0<\delta<7/5$ the upper bound $d_1<.09$ follows directly from
$\rho\le.051$.

## Reaching a positive continuation with enough room for a trim

Start at physical head $Z=0$ with the obligatory pulse $r_1=\rho$.
Its successor has $Z=d_1$. Given a successor demand $d_j$ after $j$
pulses, choose $r_{j+1}>\rho$ solving $Q(r_{j+1})=d_j$ and set
$$ d_{j+1}=[d_j-P(r_{j+1})]/H(r_{j+1}). $$
Stop as soon as $d_j\ge d_*=55/49$. While $d_j\le d_*$ the root exists
in $(\rho,.127)$ since $r_{j+1}\le\rho+\sqrt{d_*/L}$. The increment
is $[(1-H)Q-P]/H>0$; its minimum on $[\rho,.127]$ is positive for
each fixed table. Hence the recurrence exits in finite time.
At a node short of $d_*$, closing with aggregate $p=15d_j/(55-19d_j)$
makes the head value of 3 zero. Its player-2 surplus is the passive
payoff of that finite prefix, with $cd_j$ at its end, less $T(d_j)$.

The first node with $d_j\ge.03$ still has positive surplus. If $d_1\ge.03$
this is $F_1>0$. Otherwise $d_1<.03$ implies $4\delta\rho>7/5$:
$2\delta\rho=7/5-H(\rho)d_1/\rho>7/5-.03/.049$.
Thus $P$ increases beyond $\rho$. From any $d_j<.03$ we have
$r_{j+1}\le\rho+d_j/(L\rho)<.055$ and
$$ d_{j+1}\le(.03+.86\cdot.03)/(.945\cdot .89)<.067. $$
Consequently $T(d_{j+1})<.098\le2\rho$, whereas the first date alone
contributes $2\rho$ and all later passive payments of 2 are nonnegative.

## One continuous interpolation for each remaining edge

Fix a kept node $d=d_j\in[.03,d_*)$ and its $j$ physical prefix dates.
Starting in reverse order from $Te_2$ prepend solo 3 of probability $p$
and solo 2 of probability $4p/(5+4p)$. This gives data
$(0,W,0,8W/7)$ with $W=14p/(5+4p)$. Prepend, in reverse order,
a solo-0 trim, one proper $013$ date, and a second solo-0 trim.
The second trim exhausts core 1, leaving the incoming data for the
$j$ given prefix dates. This two-trim interpolation was also derived
independently by the [recipient-race author](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md).

Use $0\le r\le r_{j+1}$ as parameter and set
$$
 w=\frac{6(d-Q(r))}{u+1-d+Lr},\quad x=r+w/6,\quad
 I=\frac{2w}{(1-x)(1-r)},\quad H_x=(1-x)(1-2r),
$$
$$
 D=\frac{d-P(r)+(d-2-2\delta r)w/6}{H_x},\qquad
 W=\frac{7(6D+I)}{55+8I-7D}.
$$
Stop this edge when $W=1$, if it gets that far. The two solo-0 probabilities
are respectively $(W-I)/(6+W)$ and $w/(6+w)$ in reverse order.
On the intermediate date use hazards $(x,2r,0,r)$; 0 is indifferent
at zero, and 1 is indifferent at $w$, since its child after the first
trim is $I$. The 3 offer is $Q(r)+(u+Lr)w/6=d+(d-1)w/6$.
After the second trim its assigned value is exactly $d$. After the
first trim its assigned value is $D$, by the defining equation
$(6+W)D=(55/7)W+[(8/7)W-1]I$. Its true Wait offer at the joint date
is $P(r)+(1+2\delta r)w/6+H_xD$, equal to its Quit offer.

All probabilities and quiet values here are physical, as checked by the
following rational bounds (decimals denote exact rationals). One has
$d\le55/49<1.123$, $r<.127$ and $(u+1-d)/L>.479$.
For $r\le\rho$, $-Q(r)/L\le .051^2/4$, so
$w<.063d+.0082$. For $r\ge\rho$, $w\le(6/.479L)(d-Q(r))$
and in particular $w<.063d$ except at a zero numerator, where $w=0$.
Thus $x<.141$, $d+(d-1)w/6>0$ and the second trim has nonnegative
erased values. To see that the first trim is legitimate, its condition
$W\ge I$ is equivalently $D\ge(8/7)I$, or
$$ d-P(r)\ \ge w\left[(2-d+2\delta r)/6+(16/7)(1-2r)/(1-r)\right]. $$
For $r\le\rho$, $P(r)\le0$ and $2\delta r\le7/5$. The right side
is at most $2.853(.063d+.0082)<d$ when $d\ge.03$. For $r\ge\rho$,
stationary failure gives $P(r)<(1-H)Q(r)$, so $d-P(r)\ge d-Q(r)$.
The bracket is below $3.3$ using $\delta<.7/.049$, and
$3.3\cdot 6/(.479L)<1$. The inequality also holds when $w=0$.
Lastly $D\le(d+1.4r)/H_x<2.1$ since $d<2$, $\delta>0$, so the
denominator defining $W$ is positive. Whenever $W\le1$ this yields
$0<p=5W/(14-4W)\le1/2$. The quiet core and passive 2 have nonnegative
values throughout the solo blocks, as does 3. Player 2's joint-date
passive numerator is $2r+w/6$ and its forced offer is its negative.

At $r=0$ the middle date is itself a single solo-0 hazard. The two
trims and this hazard together exhaust the same $W$ and therefore have
the same aggregate as one exhaustive solo 0. In fact their total survival
is $6/(6+W)$ from the affine core-1 equation. The output $d$ for 3 is
then $(55/7)W/(6+W)$ and the output for 2 is $cd$. Thus both $p$ and the
surplus agree with the canonical node $j$. At $r=r_{j+1}$ one has $w=0$,
so just the exhaustive right trim and the next diagonal pulse remain.
The same data now agree with node $j+1$. These equalities concern the
prescribed transfers; the finite solo-0 date at $r=0$ also has its own
valid comparisons by the joint-date identities. The model allows
zero-length diffuse blocks.

The finitely many incident intervals therefore define one continuous
surplus until $W=1$ ($d_*$ at a canonical endpoint). The first kept surplus
is positive, and at $W=1$ the target of 2 is $5$ while its passive payoff is
at most $4$, the largest of its possible receipts on the race and solo-0
trims. There is a zero in between. Fix its $p$, prefix and hazards and
subdivide all diffuse solos into vanishing microhazards. Every unilateral
replacement has geometric survival across tours because the two anchors 2
and 3 have fixed positive probabilities. All joint comparisons are exact;
each deterministic deviating deadline costs at most one microdate error.
This gives terminal and all sufficiently long finite-average obedience,
also for Never and mixtures of deadlines. The same signed own levels are
added to every response by absorption. The fixed original target is
$\ell+[5p/(1-p)]e_2$.

The behavioral endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
No Lean command was run. It remains open how to construct these physical
returns for unrestricted core and observer rows, or for every
sign-changing erased reward vector.

## The opposite sign change at each fixed diagonal shape

Put $\alpha=u+2v>0>\beta=v+z$, $C=\beta-\alpha<0$, and now
$Q(r)=r(\alpha+2Cr)$. For each fixed $(\alpha,\beta)$, every
possible failure has $k$ and $u$ in a bounded rectangle depending only
on this pair. This claim is uniform in the other seven entries of row 3.
The result below does not discretize $k$ or $u$.

Let $\rho=-\alpha/(2C)\in(0,1/2)$. Stationary failure at $1/2$ gives
$\delta<\beta+7/5<7/5$. Conversely all sufficiently negative $\delta$
already satisfy $-P(\rho)/H(\rho)>55/34$, where
$P=-7r/5+2\delta r^2$ and $H=(1-r)(1-2r)$ as above. The
[positive-diagonal return](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md#an-absorbing-return)
then applies on $[0,\rho]$ since $Q\ge0$ there and $Q(\rho)=0$.
This confines $\delta$ to a fixed compact interval. As $u\to-\infty$,
$z=\beta-\alpha/2+u/2\le k$ uniformly throughout this interval;
the original sure pair $01$ is then an equilibrium. It remains to
treat large positive $u$.

Use the [large-positive-core return](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md#bounded-remaining-prices-on-the-whole-nonpositive-diagonal)
with the following change. From $(0,W,U,Z)$ in reverse order prepend
a solo 0 followed by an $013$ date. During the latter set
$$
 w(r)=\frac{6[-Q(r)]_+}{u+2Cr},\quad x=r+w/6,\quad
 I=\frac{2w}{(1-x)(1-r)},\quad
 D=\frac{[Q(r)]_+-[x-12r/5+2\delta xr]}{(1-x)(1-2r)} .
$$
These expressions are defined on $[0,.47]$ for all sufficiently large
$u$. The erased recipient's true forced offer there is $[Q(r)]_+$.
Its equality with Wait requires $D$ for the successor, while core 1
needs the value $I$. Take the solo-0 probability $(W-I)/(6+W)$.
Choose $r$ by
$$ G(r)=D-\frac{6Z+W+(Z-1)I}{6+W}=0. $$
At $1/u=0$, $D^0=([Q]_+-P)/H$ is strictly increasing, even across
the sign change. On $Q\ge0$ and $Q\le0$ its formulas are respectively
$$
 (\alpha+7/5)\frac r{1-r}+2(\beta+7/5-\delta)\frac{r^2}{H},
 \qquad
 (7/5)\frac r{1-r}+2(7/5-\delta)\frac{r^2}{H}.
$$
Both have derivative at least $7/5$ on their closed pieces, by the
stationary endpoint inequality. Also $D^0(.47)>8/7$ from its first
summand in either piece. For $0\le W\le1$, $0\le Z\le8/7$, all
one-sided derivatives and values of $G$ converge uniformly, as
$1/u\to0$, to those of $D^0-(6Z+W)/(6+W)$ on the two closed pieces.
This follows by their rational formulas on the compact price interval,
including its weak upper bound $\delta\le\beta+7/5$; the pieces join
continuously. Thus $G$ is strictly increasing with slopes at least one,
$G(.47)>0$, $x<1$, and $I\le r/2$. Since $G(0)=-(6Z+W)/(6+W)$,
the least root is unique and continuous and satisfies $r\le Z+W/6$.

Initially $W=14\tau,Z=16\tau$, $\tau=p/(5+4p)$,
$0<p\le1/2$ and $U=0$, from the usual two preparations. If the selected
row has $Q(r)\le0$, the new state is $(w,0)$ in the $W,Z$ coordinates.
As long as such rows are used, $r\le4W/3$, $I\le2W/3$, $w\le I/2$;
the trim is feasible and $W$ decays by a factor at most $1/3$ per row.
At the first $Q(r)>0$ row, $w=I=0$ and the trim exhausts $W$.
Thereafter the process stays diagonal forever. Indeed $0<r<\rho$ there,
$D^0(r)$ was the required trimmed value, and the next erased state
$Q(r)<D^0(r)$ by strict stationary failure. With $W=0$ the next root
is smaller, since $G=D^0-Z$ on $[0,r]$, so it too is in the positive
interval. This also bounds the first positive state by $8/7$, since the
preceding trimmed value is between $1$ and the input $Z$ (with endpoints
ordered in either direction). The common zero at $r=\rho$ gives
$w=Z_{\rm new}=0$ and terminates the recursion. All trims have
nonnegative endpoints for every quiet owner, and the joint-date core
and erased comparisons are exact. The passive row 2 receives $2r+w/6$
and its actual forced offer is its negative.

The negative part of each such sequence has a geometric hazard tail
from the decay of $W$. For a fixed nonstationary table, on the positive
part the difference $D^0(r)-Q(r)=[(1-H)Q-P]/H$ is at least $c r$
for some $c>0$ on the reached compact interval $0\le r\le.47$, by
strict positivity off zero and the nonzero limit at zero after division
by $r$. Since $Q(r)\le M r$ on this interval, the remaining positive
phase has a uniform geometric tail in its input $Z$. Its first $Z$
is $O(W)$ if it follows negative steps. These two bounds together give
a geometric bound uniform over the time of the change of sign, for
example by combining $(1/3)^j$ and $(M/(M+c))^{n-j}$ after a change
at date $j$. The limiting player-2 receipt is continuous in $p$ by
uniform convergence of the continuous finite iterations.

For sufficiently small $p$ the first root is strictly between 0 and
$\rho$, so the return starts by exhausting $W$ and is exactly the
positive diagonal construction on its small parameter interval.
Its fixed-table passive slope is $599/105>5$ in $p$ by the two
telescopes in the cited proof. At $p=1/2$ the passive receipt is at
most $4<5=T$. The scalar crossing and the two positive solo anchors
give one fixed target and the original unrestricted uniform payoff.
This proves the high-positive-$u$ exterior uniformly in $k$ even
though the geometric tail and horizon threshold may depend on the
fixed full table.

One direct elimination also controls growing diagonal coefficients.
At stationary failure $\delta<\beta+7/5$ implies
$$
 -P(\rho)/H(\rho)>
 (7/5)\rho/(1-\rho)-2\beta\rho^2/H(\rho).
$$
If the right side exceeds $55/34$, the same positive-diagonal argument
at $\rho$ solves the entire price line for every $k$ and $u$.
Consequently at every fixed root $0<\rho<1/2$, all sufficiently large
positive radial multiples of each shape $\alpha>0>\beta$ are solved
with all eight remaining erased entries independent and arbitrary.
