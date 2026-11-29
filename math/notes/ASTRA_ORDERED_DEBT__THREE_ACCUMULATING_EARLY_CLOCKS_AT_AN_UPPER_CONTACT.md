# Three clocks accumulating at an upper contact of the physical debt gauge

**Ordinary mathematics.** At every positive Pareto source on every hard
strict four-player class, at most two owners' clocks can accumulate at
an atom-free initial endpoint. Thus a whole initial interval, of positive
exposure when any clock accumulates, uses at most two owners. No comparison
between their probabilities, common marginal density, or bound on the
sizes of accumulating atoms is required. A quadratic upper contact of
the physical gauge gives a direct proof on a dense set of minimax
directions. The final section removes that assumption by physically
canceling all the lower-order terms on disjoint earlier intervals.
Two owners with opposite singleton signs cannot both accumulate there.
An initial material atom and intervals with
only one or two owners still leave the equilibrium problem open.

## A quadratic upper test for the true minimum

Use the [physical radial minimizer and solo comparison](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md).
Under hypothetical positive native absorbing gap let
$E(w)=\min_p\max_i d_i(p)/w_i$ on the physical closure and $F=1/E$
on the full positive orthant. Here $d=b-u$ uses actual unrestricted
caps. $F$ is locally Lipschitz and homogeneous of degree one. All
minimizers at $w$ have the same strictly positive $d=w/F(w)$ and
strictly positive caps. Every attainable $d'>0$ has $F(d')\ge1$,
by using its own physical source in the minimization defining $E(d')$.

On the relative interior of the probability simplex there is a dense
set of directions $w$ where $F$ has a quadratic upper test. Indeed,
in any closed interior ball centered at $w_0$, maximize
$F(w)-C\|w-w_0\|^2$. For large enough $C$ every maximizer lies in
the interior of the ball and the translated quadratic, plus its constant
term, majorizes $F$ there with equality. Homogeneously extend the
quadratic test function $g$ from this simplex neighborhood by
$\widetilde g(x)=(\sum_i x_i)g(x/\sum_i x_i)$. At the physical
debt $d=w/F(w)$ it touches $F(d)=1$. Its gradient $n$ satisfies
$n\cdot d=1$ by homogeneity. Taylor's theorem gives a finite $C'$ with

$$ n\cdot(d'-d)\ge-C'\|d'-d\|^2                                  \tag{1} $$

for every nearby positive physical debt $d'$. A small initial solo
pulse of owner $i$ gives $d'=d+q(b_i e_i-d)$, so $n_i b_i\ge1$.
In particular $n$ is strictly positive, common to every minimizing
physical source at this weight. The test need not be affine or concave.

## Signed changes of pieces of the original laws

Use native centered finite rewards $Z$, own singleton and perpetual
payoff zero, bounded in absolute value by $M$. Consider a real-time
initial physical prefix, with arbitrary ties and any physical limit
tail, that has no atom at its initial endpoint zero. Say owner $i$
accumulates if it has positive mass in $(0,t)$ for every $t>0$.
Choose an initial block so short that all four complete caps strictly
prefer tests past it: a deadline in the block earns at most $M$ times
the total marginal mass there, which tends to zero. This persists for
all sufficiently small changes below. Mesh the real prefix on original
dates, retaining each selected material atom at one date, as in the
[reached interval proof](ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM.md#overlap-of-arbitrary-nonatomic-clock-measures-near-the-start).
Thus the resulting payoff and cap pairs belong to the true physical closure.

For a finite word of accumulating owner labels, one can choose disjoint
subintervals in the specified chronological order, each of positive
original mass for its label, inside this arbitrarily short block.
Choose them successively from right to left, using positive support
strictly between zero and the last chosen interval. Small positive-mass
neighborhoods about distinct support points can be made disjoint;
atoms are allowed. In each subinterval use the labeled owner's original
law conditioned on that subinterval as a unit probability measure.
A signed linear combination $v_i$ of such measures with coefficients
summing to zero redistributes that owner's actual early mass. For small
enough $|t_i|$ *both* $\mu_i+t_i v_i$ are genuine probability measures.
The allowed interval in $t_i$ can be tiny and need not be uniform across
different choices of subintervals.

Since all tests pass the block and all total masses there are fixed,
the four debt coordinates are multi-affine in the $t_i$. Impose on
each signed direction $v_i$ the four additional linear equations that
the whole debt derivative from changing that owner alone is zero. For
two selected owners the exact joint change is then $t_jt_kB_{jk}$.
For three it has the form

$$ \Delta d=\sum_{j<k}t_jt_k B_{jk}+t_i t_j t_k T_{ijk}.           \tag{2} $$

At an upper contact (1), testing both signs at magnitude $t\downarrow0$
gives $n\cdot B_{jk}=0$ for every chosen pair, since the error is
$O(t^4)$. Then testing all three simultaneously gives $n\cdot T_{ijk}=0$,
again by sign reversal and the same $O(t^4)$ bound. This last conclusion
does not require the three pair vectors themselves to vanish.

## Pair comparisons at arbitrarily different probability scales

For accumulating $j,k$ choose $N=11$ disjoint subintervals per owner
in order $j_1,k_1,\ldots,j_N,k_N$. Their signed coefficient vectors
$a,b$ must each satisfy at most five homogeneous linear constraints
(total mass and the four single-owner debt derivatives). Write their
kernels as $K_j,K_k$. The matrix $L_{pq}=\mathbf1_{p\le q}$ has
invertible first-difference inverse of Euclidean norm at most two.
Choose a Euclidean unit $a\in K_j$ with $L^\top a\in K_k$; the two
conditions have total codimension at most ten. Take
$b=L^\top a/\|L^\top a\|$, so $a^\top Lb\ge1/2$. Both signed
measures have total variation at most $\sqrt N$.

Let $v^{jk}=G_{jk}e_j-G_{kj}e_k$, where $G_{ij}=Z_i(j)$.
When the two unchanged clocks lie after the short block, the coupled
deletion-minus-prescription vector on a $j,k$ event is $G_{jk}e_j$ if
$j$ is first and $G_{kj}e_k$ if $k$ is first. Its signed double integral
is therefore exactly $(a^\top Lb)v^{jk}$. The unchanged clocks contact
the block with probability at most its total assigned mass $h$, including
all atoms. Bounded payoffs and bounded total variations show

$$ B_{jk}=(a^\top Lb)v^{jk}+O_{M,N}(h). $$

The coefficient remains bounded away from zero as $h\downarrow0$.
Thus (1) and (2) force $n_jG_{jk}=n_kG_{kj}$ for every pair of
accumulating owners at an upper contact, regardless of their relative
probabilities or any time ordering of their clocks.

There is an unconditional conclusion for an opposed pair at *any*
positive Pareto source. Change the signs of the two perturbations so
the double integral strictly lowers both domestic debts at order
$t^2$. Its two outsider coordinates are $O(h)t^2$. A root solo pulse
of owner $j$ of size $qt^2$, with $q>0$ chosen sufficiently small,
preserves the two domestic gains and reduces the other two by
$qd_l t^2+o(t^2)$. Choose $h$ small after fixing this $q$, and then
$t$ sufficiently small for the chosen actual subintervals. This gives
strict physical improvement in all four coordinates. Hence no opposed
pair can accumulate together even on mutually singular and incomparable
clock laws.

## The cubic signed comparison

Suppose three owners accumulate at an upper contact. Their pair comparisons
give symmetric edge scores $s_{ij}=n_iG_{ij}=n_jG_{ji}$. Every
reciprocal-sign triangle among the 21 hard strict classes contains both
a positive and negative edge, by the [three-draw sign enumeration](ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM.md#strict-sign-census-and-remaining-sources).
Choose its ordering $i,j,k$ so
$s_{jk}-(s_{ij}+s_{ik})/2\ne0$.

We describe a finite choice of neutral signed measures for the third
term of (2). Take a fine nominal partition of $[0,1]$ into $N$ equal
cells. For each cell choose in order three positive-mass original
subintervals, one for each owner, so the entire word $i,j,k,i,j,k,\ldots$
occurs in the actual short block. A smooth function $A$ compactly
supported in $(0,1)$ defines the signed mass
$A(p/N)-A((p-1)/N)$ on the owner's $p$-th subinterval; total mass
is zero. Requiring the single-owner derivative to vanish for *each*
of the three labels imposes at most twelve linear constraints on $A$.

Use the finite-dimensional disjoint-bump argument of the
[three-draw proof](ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM.md#retiming-without-disturbing-a-rare-clock).
Choose thirteen disjoint support sets in $(0,1)$, and on each choose a
fixed thirteen-dimensional space of compactly supported smooth functions.
On each set some coefficient-unit function $H_l$ satisfies all twelve
constraints. Their derivatives are uniformly bounded and
$\int[((H_l)^2)']^2$ is uniformly bounded below by a positive constant,
by compactness of each coefficient sphere. Among the thirteen functions
$(H_l^2)'$ take a coefficient-unit combination $B$ obeying the same
constraints. Choose $H$ at an index with $|c_l|\ge1/\sqrt{13}$.
Disjoint supports and integration by parts give
$|\int H^2 B'|\ge c>0$ uniformly. All functions involved and their
first derivatives remain bounded independently of $N$, the chosen
physical positions, and the constraints.

Use $B,H,H$ for the three owners $i,j,k$. When the fourth owner is
later, the $n$-weighted score of the earliest two is their symmetric
edge value. Its triple integral against the signed measures is within
$O(1/N)$ of

$$ \left(s_{jk}-\frac{s_{ij}+s_{ik}}2\right)\int H^2 B' . $$

Indeed in nominal continuous coordinates the term with $i$ last is
$s_{jk}\int H^2B'$, and each of the other two integrals contains
$\int BH H'=-\tfrac12\int H^2 B'$. The discretized signed weights
are the exact cell integrals of $B'$ or $H'$. Different-cell order is
preserved, and the total variation of configurations with two coordinates
in the same nominal cell is $O(1/N)$ by the uniform derivative bounds.
No assumption about the elapsed times or distribution within the
selected *physical* subintervals enters this estimate. The fourth
owner's chance of reaching an earlier or interposed position in the
short initial block is at most $h$, giving an additional $O(h)$ error.

Take $N$ large once, then choose the block arbitrarily short. The
uniform nonzero integral contradicts $n\cdot T_{ijk}=0$. This proves
the two-owner result at upper-contact weights. For an arbitrary Pareto
source the opposed-pair argument already suffices except on W4, W9, W10,
W11, W12 and W13, the only classes with a reciprocal-sign triangle.

## Physical cancellation of all quadratic terms at arbitrary Pareto sources

Only assume $b_i,d_i>0$ and that no original absorbing calendar strictly
improves every debt. For a short interval $(0,l)$ define $V_l\subseteq
\mathbb R^4$ as the linear span of all actual bilinear vectors $B_{jk}$
from pairs of individually neutral signed redistributions as above, on
subintervals whose closures lie strictly inside $(0,l)$. Each pair
uses finitely many actual positive-mass pieces, possibly all from tiny
atoms. Both signed redistributions are of total mass zero on one common
enclosing subinterval strictly inside $(0,l)$. Linear spans $V_l$ are
nested, so for all sufficiently small $l$ they equal a fixed space $V$:
choose a short $l$ of minimum attainable dimension, and use inclusion
for all smaller $l$. This is exact equality of subspaces, not convergence
of selected vectors.

Arbitrary vectors of $V$ can be implemented to quadratic order, of
either sign, on disjoint intervals strictly before any specified positive
cutoff. Choose a first basis vector from attainable pairs there. Below
the positive lower endpoint of its interval the same span is available.
Choose a second attainable vector outside the first one's span, and
continue. The resulting basis uses disjoint chronological intervals.
For each basis vector the exact change from its two neutral directions
is their product times that vector, with the sign freely chosen. Joint
changes on disjoint intervals **add exactly** when the root caps pass
all of them. Indeed every owner's mass in each interval is preserved.
All individual survival probabilities before each interval are unchanged.
The root assigned receipt and each late test's receipt split into the
sum of contributions from the first exit in each interval and a fixed
remainder. The same argument applies after deleting the tested owner.
Consequently no cross term from separate intervals appears in the debts.

For a pair of accumulating owners, the normalized alternating-parcel
calculation gives $B_{jk}/(a^\top Lb)\to v^{jk}$ as the enclosing
block shrinks. Every one of these vectors belongs to $V$ eventually,
and the finite-dimensional linear subspace is closed. Thus $v^{jk}\in V$.
Let $p_m=-d+b_m e_m$ be the four root solo directions. Suppose a
normalized nonnegative row $n$ annihilates $V$ and obeys $n\cdot p_m\ge0$
for all $m$. Every such row satisfies
$n_m\ge \min_i d_i/\max_i b_i>0$. Its restriction to any accumulating
triangle therefore symmetrizes the three native pairs, and up to scale
that strictly positive triangle normal $\ell$ is unique. If no such row
exists then $V+\operatorname{cone}\{p_m\}$ already meets the strictly
negative orthant by finite-dimensional separation. The disjoint basis
construction, followed by small root pulses at the quadratic scale,
would strictly improve every coordinate. Thus we may assume those rows
exist and normalize $\ell$ on the triangle to sum one.

For three accumulating owners choose a central triple of neutral signed
directions in an arbitrarily early interval as in the preceding section,
using $\ell$ in the choice of which edge to single out. The triangle has
mixed signs. Choose one sign so its native weighted cubic is strictly
negative, with a fixed margin from the uniform disjoint-bump estimate.
For any row $n$ just described its triangle restriction is $c_n\ell$,
where $c_n$ is bounded below by three times the preceding uniform
coordinate bound. When the fourth owner draws beyond the block, the
cubic has zero fourth coordinate. The reached $n$-weighted error from
the fourth owner's earlier draw is $O(h)$ uniformly over the normalized
rows, and the discretization error is $O(1/N)$ uniformly. Choose $N$
sufficiently large and then the interval sufficiently early. Its actual
cubic vector $T$ consequently satisfies $n\cdot T<0$ for *every*
normalized row annihilating $V$ and nonnegative on the root pulses.

For this fixed central test the three quadratic vectors in (2) each
belong to $V$, as its support lies in the stable range. Taking all
three amplitudes $t>0$ (put the selected sign inside the direction),
the change is $t^2 B+t^3T$ for some $B\in V$. Before this central
test's positive lower support endpoint, select the disjoint basis of
$V$. For any chosen $v\in V$ use products of the two amplitudes on
its basis intervals to implement *exactly* $-t^2B+t^3v$. In fact a
basis coefficient $x(t)$ is realized with amplitudes
$\operatorname{sgn}(x(t))\sqrt{|x(t)|}$ and $\sqrt{|x(t)|}$, both
tending to zero. Hence each signed redistribution is feasible on its
fixed positive-mass pieces for all sufficiently small $t$. The combined
debt change is precisely $t^3(T+v)$. Adding four root solo pulses of
sizes $q_m t^3$, $q_m\ge0$, realizes all limiting changes at scale
$t^3$ in

$$ T+V+\operatorname{cone}\{p_0,p_1,p_2,p_3\}. $$

The individual caps before the added pulses converge to the old ones
as $t\to0$, which suffices for their stated first-order coefficients.
If this affine cone did not meet the open negative orthant, separating
it from that orthant would give exactly a normalized row $n$ as above
with $n\cdot T\ge0$. This contradicts the uniform cubic comparison.
Choose a negative vector in the cone and then a sufficiently small
$t$ for the finitely many physical intervals. All four strict gains
transfer through the physical mesh to an original absorbing calendar.

This proves the two-owner accumulation restriction for **every** positive
Pareto source on the 21 strict classes. Applied to a true minimax
minimum under positive gap, it requires no change of its weights.
The two surviving accumulating owners, if both present, must have reciprocal
singleton signs. At a root without an atom all other owners have a common
initial interval of zero mass because there are only four owners. If just
one or two owners accumulate, the earlier
[two-clock order test](ASTRA_ORDERED_DEBT__CHANGING_EARLY_ODDS_TO_ORDER_THE_ASSIGNED_DRAWS.md#two-active-owners-need-no-common-strict-minimizer-of-the-three-costs)
further requires $G_{jk}/b_j=G_{kj}/b_k$ in the two-owner case even at
unequal mass scales. The [finite two-clock comparison](CODEX_PRICE_SIMPLEX__FIRST_ATOM_IDENTITIES_AT_A_PHYSICAL_DEBT_MINIMUM.md#an-exact-cap-bound-when-two-early-clocks-can-occur-in-either-order) further bounds this common ratio by one.

## Two alternative solo openings of one physical source

If the initial endpoint has no atom and exactly two labels $j,k$
accumulate, choose a sufficiently short positive-exposure block on
which all other laws are zero and every cap strictly passes. Both
strict orders have positive probability conditional on both selected
owners drawing in the block. Indeed either owner's conditional law
has positive mass arbitrarily close to zero, while the other has
some positive mass strictly above a positive date. Independence gives
both assertions. Fix $k$'s conditional draw at a middle date. Put the
conditional $j$ draw before it, on it or after it with the three
original conditional order probabilities. Keep both occurrence
probabilities, the later conditional laws and the tail unchanged.
When both draw, the original first-quitter distribution is preserved.
With one or zero draws the identity of the first quitter or the
continuation is also unchanged. The same holds in each deleted-owner
law when its tester waits past the block, including the unchanged
probability of reaching the tail. Early forced deadlines stay strictly
below the caps uniformly by the small block's marginal masses.
Thus this replacement preserves all four assigned payoffs and all four
complete caps. The new earliest row is a positive solo of $j$.
Interchanging $j,k$ gives the same physical source with a positive
initial solo of $k$ and the same final tail. A one-owner accumulating
block can just concentrate its conditional draw on one date. These
extensions use ordinary private choices on deterministic dates.

## A straight segment of the original gauge or a weight excluding every paired accumulation

For each reciprocally signed pair put $v^{jk}=G_{jk}e_j-G_{kj}e_k$
and $H_{jk}=\{n:n\cdot v^{jk}=0\}$. Under the same positive-gap
assumption, in **every** open ball of strictly positive weights one
has at least one of the following conclusions.

- There is a quadratic upper contact of $F$ at which all representations
  of all minimizers have at most one accumulating clock at an atom-free
  initial endpoint.
- There is a nondegenerate two-sided segment $y+s v^{jk}$ in that
  ball for one reciprocal pair, on which the **original** $F$ is
  constant. All its points have quadratic upper test functions with
  the same strictly positive gradient $n\in H_{jk}$ and the same
  Hessian. Thus the actual efficient debt surface contains the segment
  $(y+s v^{jk})/F(y)$, and each point has a true minimizing source.

Take an inner ball $U$ compactly contained in the prescribed ball
and a slightly larger compact ball $D$ still contained in it. For
$x\in U$ and a fixed sufficiently small $t>0$ put

$$ F_t(x)=\max_{y\in D}\{F(y)-\|y-x\|^2/(2t)\}. $$

Every maximizer lies in the interior of $D$ uniformly in $x$,
by bounded oscillation of $F$ there and separation from the boundary.
At such a $y$ the translated quadratic majorizes $F$ locally with
gradient $n=(y-x)/t$. Applying its two-sided inequality on the ray
through $y$ gives $n\cdot y=F(y)$. Scaling the test to the contact
at $y/F(y)$ preserves $n$. In particular all four solo tests give
$n_i b_i\ge1$ for every minimizing source at $y$. If any one of
these maximizers has $n$ outside the union of the $H_{jk}$, the
bilinear comparison and the opposed-pair exclusion above give the
first conclusion.

Otherwise let $A_{jk}$ consist of centers $x\in U$ admitting a
maximizer $y$ with $(y-x)\cdot v^{jk}=0$. These are relatively
closed by compactness of $D$ and continuity of the maximum. Their
finite union covers $U$, so one contains an open ball $B$. The
function $F_t$ is Lipschitz on $U$, being the maximum of functions
uniformly Lipschitz there. Wherever it is differentiable, the branch
from any maximizing $y$ touches $F_t$ from below as a function of
$x$. Hence $(y-x)/t=\nabla F_t(x)$ and the maximizer is unique.
On $B$ the derivative along this one fixed $v^{jk}$ vanishes almost
everywhere. Local convolution with smooth approximate identities, or
absolute continuity on parallel lines followed by continuity, shows
that $F_t$ is constant on every segment parallel to $v^{jk}$ in $B$.

Take a differentiability point $x$ in a smaller ball. For all small
$|s|$ the identities $F_t(z+s v^{jk})=F_t(z)$ hold for $z$ in a
neighborhood of $x$. It follows that $F_t$ is differentiable also
at $x+s v^{jk}$ with exactly the same gradient $n$. Its respective
maximizers are $y_s=x+s v^{jk}+tn=y_0+s v^{jk}$. Returning to
the original maximizing equation gives

$$ F(y_s)=F_t(x)+t\|n\|^2/2 $$

for the full two-sided interval. Every quadratic just used is an
upper test of Hessian $I/t$. This proves the second conclusion
without concavity or any regularity of the map selecting minimizing
calendars. It gives a straight segment of efficient debts and makes
no common-source assertion for different points on that segment.
Material initial atoms remain possible in either conclusion. No Lean
commands ran.

## An open region of efficient order changes over fixed physical tails

There is also an alternative at **arbitrary** positive weights with
an open-region conclusion and a physical calendar realizing each line.
In every positive weight ball either some weight excludes a pair of
accumulating clocks at every atom-free initial endpoint of every
minimizing representation, or there is an open subball and a fixed
reciprocal pair $j,k$ with the following property. On every chord
of the subball parallel to $v^{jk}$, the original $F$ is constant
and the minimizing debts **on the entire chord** can be realized over
one fixed physical tail with fixed early occurrence probabilities.
Only the conditional probabilities of $j$ preceding $k$ and $k$
preceding $j$ change. Different chords can use different tails. This
alternative does not specify an upper test at the weight in its
first case.

Take a smaller bounded open ball $O$ with positive compact closure.
On its minimizing sources the four caps have a common positive lower
bound $\beta$ by the positive [radial bound](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md)
and compactness. Write $M>0$ for the native reward bound. Fix
$0<h<\min(1/2,\beta/(8M))$. For each pair $j,k$, consider a
three-date opening over a physical tail. Each owner's occurrence
probability in the opening is $m_j,m_k$ respectively, with
$m_j+m_k\le h$. All other owners wait through it. Conditional on
occurring, $k$ uses the middle date and $j$ draws before, at or after
it with probabilities $p,r,q$ summing to one. A player who does not
draw in the opening uses its original conditional tail. These
parameters and the physical tail payoff/cap pair range over compact
spaces. Backward recursion on three actual dates is continuous and
preserves physical realizability in the limit.

For each integer $l\ge1$ let $A_{jk,l}$ consist of the weights in
$O$ for which such a choice is a minimizer and
$m_jm_k\min(p,q)\ge1/l$. Each set is relatively closed by compactness,
continuity of the three-row payoff/cap recursion and continuity of
the minimizing debt $w/F(w)$. If every weight in $O$ has a minimizing
representation with two accumulating clocks at an atom-free initial
endpoint then these countably many sets, over reciprocal pairs, cover
$O$. Indeed the exact three-date replacement above applies with
arbitrarily small total occurrence probability and with $p,q>0$.

For a marked calendar at $w$, move a signed probability from $q$ to
$p$, leaving the tie probability $r$, both occurrences, and the tail
fixed. The two domestic caps are constant. The domestic assigned
payoffs change only when both draw, giving exactly the signed change
$s v^{jk}$ in their two debts, where $s$ is the change of $m_jm_kp$.
On deletion of either outsider the two owners' conditional order law
and their joint occurrence probability remain exactly the same as
under the prescription. Thus the two outside debts are constant.
These statements use full caps: every early deadline pays at most
$Mh$, whereas any change of the conditional order can change each
old late offer by at most $2Mh$ (in fact the difference is supported
on the both-draw event). Thus the full optimizing tests continue to
pass the opening. It follows that

$$ d(w)+s v^{jk}\text{ is physical for every } |s|\le1/l. $$

In particular $F(w+t v^{jk})\ge F(w)$ as long as this weight is
positive and $|t|\le F(w)/l$, by homogeneity and the physical bound
$F(d')\ge1$. By Baire, some $A_{jk,l}$ contains an open ball. Shrink
it to a subball of diameter less than $\|v^{jk}\|\inf_{\overline O}F/l$.
For any two points on a parallel chord in it the preceding inequality
works in both directions, proving equality of their $F$ values.
Now choose one marked source at any fixed point of the chord. Its
permitted changes at unchanged tail reach the normalized debts of
**all** other points on the chord, by the diameter bound. Equality of
their gauge values makes these actual resulting physical sources
global minimizers there. No common physical choice across different
chords or equilibrium at zero debt is needed for this conclusion.
