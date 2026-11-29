# Moving private hazard inside an interval at a physical regret minimum

**Ordinary mathematics.** Consider a physical limit with positive complete
unilateral debts in every coordinate and positive complete caps. Suppose a
positive-length interval at its beginning is a diffuse race with constant
rates, all four strictly positive. If no original absorbing calendar strictly
lowers all four debts, there is a row $\lambda\gg0$ with
$\lambda^\top G=c\mathbf1^\top$. If $Gx\gg0$ for some $x\gg0$, then $c>0$.
The same criterion applies to such an interval following an arbitrary fixed
finite prefix with positive survival, provided each row of $Gr$ is nonzero.
The physical tail and all nonsingleton rewards are unrestricted. In nine
printed sign classes a nonpositive singleton column excludes this possibility
at *every* hard magnitude. A second private retiming only uses positive
initial densities of an opposed-sign pair and finite right derivatives of
all four initial cumulative laws. It strictly lowers all four debts on
twenty strict classes whenever all four initial densities are positive.
An additional three-owner order comparison gives the same conclusion on
the remaining matched class W9 at every hard magnitude. Using the sum of
the four nonatomic clock measures as time, the exclusions hold at almost
every sufficiently early point, including programs with singular continuous
clocks, oscillating rates, and additional common or private atoms.
Full-class equilibrium remains open when the minimizing prescriptions
avoid such initial behavior.

## Calendar and physical comparison

Use native centered exit rewards $Z_i(S)$, own singleton zero, native Never
zero, and $G_{ij}=Z_i(j)$, $G_{ii}=0$. Denote prescribed payoffs by $u_i$,
complete private unilateral caps by $b_i$ and debts by $d_i=b_i-u_i$. A
physical comparison uses independent original prescriptions with almost-sure
absorption. An individual finite deadline and Never suffice to test a cap
because a replacement privately mixes deadlines. A limit tail is a limit of
the four prescribed payoffs and caps of such calendars. The results below
concern strict improvement over a particular source's debts and require no
assumption about existence of an equilibrium.

Use a finite prefix of joint survival $s>0$ (empty is allowed), a diffuse
interval of length $T>0$ with rates $r_i>0$, and any one physical limit
tail. Write $s_{-i}$ for the prefix survival after deleting $i$. Each rate
is a conditional Poisson rate on the common time coordinate, with independent
private clocks. The prescription uses the first ring, or the tail after
survival. This is a description of a limit of original physical calendars.
For bounded piecewise continuous rates, use a common mesh of width $h$ and
private stage hazards $1-\exp(-\int_{\rm cell}r_i)$. Survival at cell
boundaries is exact. Any change from ordering within cells in the assigned
payoff has probability $O(h)$, by summing the at-most-two-clock coincidence
bound $O(h^2)$ over the interval. For a pure deadline its own-cell rival
contact has probability $O(h)$ uniformly in its position. The same bound
for the three rival clocks handles passive coincidences on all earlier
cells. Thus both prescribed values and the suprema over all deadlines
converge, including tests before the interval and through the same tail.
All bounds are at the fixed finite reward table; its higher rewards may be
arbitrarily large. Appending the physical approximants of the selected tail
preserves the limiting comparison.

Suppose $b_i,d_i>0$ for all $i$ and no physical prescription has all four
debts strictly less than $d$. For a nonempty prefix assume $(Gr)_i\ne0$
for all $i$. A finite deadline inside the interval has value equal to a
fixed earlier contribution plus
$s_{-i}\beta_i(1-e^{-(R-r_i)t})$, where

$$R=\sum_i r_i,\qquad \alpha_i=(Gr)_i/R,\qquad
\beta_i=(Gr)_i/(R-r_i).$$

This offer is strictly monotone in $t$ for each $i$. Choose a proper closed
subinterval of the interior with nonempty interior. Deadlines there have a
uniform gap from the cap, since moving toward the better end of the original
interval strictly increases their value. If the prefix is empty, allow
$(Gr)_i=0$ and take a sufficiently short initial subinterval instead.
Every deadline in it earns at most $O(t)$, below $b_i>0$. We may choose a
closed subinterval away from both endpoints of this short interval.
Small bounded rate perturbations preserve the gap. Regard the part before the
subinterval as fixed, and redefine $s,s_{-i},T$ at its two endpoints.
In particular $s,s_{-i}>0$.

## First variations inside the interval

Vary the rate of owner $j$ by $\epsilon f(t)$ inside the subinterval,
with $f$ continuous of integral zero and supported in its interior. Both signs
are feasible. All reaches of the end of the subinterval stay exactly fixed.
All finite tests before the subinterval are unchanged, including every reward
they could obtain by the time they stop. Every test after the subinterval
has the same additive cap change for owner $i$, whatever deadline it chooses
later. The later tests have one maximum in the sense of a supremum. The root
cap is consequently the larger of the early and late suprema for small
perturbations. This handles ties between early and late optimal tests.

The derivative of the assigned payoff is

$$ s\int_0^T f(t)(G_{ij}-\alpha_i)e^{-Rt}\,dt. $$

Indeed, differentiate the expected singleton receipt
$\int_0^T e^{-Rt}(Gr)_i\,dt$ with respect to the rate function and integrate
the derivative of survival in the opposite order. The endpoint term is
$\alpha_i e^{-RT}\int f=0$. The derivative of the common late cap
contribution is zero for $i=j$ and otherwise

$$ s_{-i}\int_0^T f(t)(G_{ij}-\beta_i)e^{-(R-r_i)t}\,dt. $$

This follows by the same computation with player $i$ deleted.

Independently allow four infinitesimal solo pulses, one per owner on separate
physical dates before the entire plan. At the origin every cap-maximizing
test passes all four added dates: the blank-date Quit offer is zero whereas
$b_i>0$. This comparison persists for small positive pulses and small rate
changes. A solo pulse of owner $j$ has one-sided debt derivative
$-d_i+\mathbf1_{i=j}b_i$ for *every* active cap branch of owner $i$. For
$i\ne j$ the assigned payoff and the selected test both collect $G_{ij}$
on that early exit, so their difference scales by survival. For $i=j$
the cap stays fixed while the assigned payoff moves toward zero.

Consider any finite collection of rate variations and the four positive
pulses. At zero, take the linearized change of each active early or late
cap minus its owner's assigned payoff. If an admissible combined direction
made all of these changes strictly negative, a sufficiently small step
would strictly lower every debt. This is a finite maximum of smooth
branches at the limit, and the physical mesh comparison would give an
original calendar with the same strict improvement. By finite-dimensional
separation there are nonnegative weights on these active branches summing
to one with nonnegative weighted derivative for every allowed direction.
Equivalently, separate the convex cone of the rows' joint derivative
vectors from the open strictly negative orthant. Enlarging the finite
collection of variations gives closed nested feasibility conditions on the
same compact simplex of at most eight branch weights. The finite intersection
property gives common weights for all rate variations. Let $\lambda_i$ be
the weight of both branches of $i$ together, and $\eta_i$ its late weight.
The four pulses imply

$$\lambda_j b_j\ge\sum_i\lambda_i d_i>0 \qquad(j=0,1,2,3).$$

Thus every $\lambda_j>0$. Both signs of every rate variation are feasible,
so its weighted derivative is zero. For every $j$ the continuous function

$$
\sum_{i\ne j}\eta_i s_{-i}(G_{ij}-\beta_i)e^{-(R-r_i)t}
   -s\sum_i\lambda_i(G_{ij}-\alpha_i)e^{-Rt}
$$

is constant on the subinterval, by testing against arbitrary continuous
zero-integral bumps. The exponent $R$ differs from each $R-r_i$ and from zero.
Distinct exponentials are linearly independent on any open interval, by
successive differentiation and the Vandermonde determinant. Its coefficient
therefore vanishes for each $j$. This proves

$$ \lambda^\top G=c\mathbf1^\top,\qquad c=\sum_i\lambda_i\alpha_i. $$

Multiplication by $x\gg0$ with $Gx\gg0$ gives $c>0$. When $G$ is
invertible the exact test is $G^{-\top}\mathbf1\gg0$ as a necessary
condition. Thus failure of this test supplies a strict simultaneous
improvement by finitely many private physical variations, independently
of the tail. The proof does not claim coordinatewise improvements from
each individual variation.

If all $r_i$ are distinct, each exponent $R-r_i$ also has a unique
coefficient. For every $i$ with $\eta_i>0$, all of its foreign entries
$G_{ij}$ must equal $\beta_i$. In the empty-prefix case every early
branch on the chosen initial interval is strictly below the cap, hence
$\eta_i=\lambda_i>0$ for every $i$. More generally this holds after a
prefix if every cap selects the late branch strictly. Therefore a single
mixed-sign row excludes a positive-debt minimum under these conditions
even if $G^{-\top}\mathbf1\gg0$.

## A private reordering at a variable-rate start

Now suppose a physical source begins with independent diffuse private clocks
with cumulative distribution functions $F_i(t)$, $F_i(0)=0$, possessing
finite right derivatives $r_i$ at zero. Their subsequent laws are arbitrary.
One can use such an interval before any original limit tail. Mesh
reproduction for atomless continuous cumulative laws holds without bounded
densities: the probability of rival contact in a deadline's cell is bounded
by the maximum cell mass summed over the opponents, tending to zero, and
the probability of a pair collision over the whole interval is bounded by
one owner's largest cell mass times the other owner's total mass. Thus strict
comparisons in this limit are physical.

Suppose $r_j,r_k>0$ and $G_{jk}G_{kj}<0$. We construct a physical
prescription strictly improving all four debts, whenever $b_i,d_i>0$.
The construction does not require a common linear functional.

For $h\downarrow0$, the independent probabilities of drawing in $[0,h]$
are $m_i=r_ih+o(h)$. Conditional on a draw in this block, for each owner
with positive derivative the law of its rescaled position $t/h$ converges
weakly to uniform on $[0,1]$, since $F_i(hx)/F_i(h)\to x$. Change only
the conditional position draws of $j,k$, keeping their block probabilities,
their laws beyond $h$ and all other clocks as prescribed. Give the two
new draws the respective cumulative distribution functions

$$ x+e H(x),\qquad x+f H'(x),\qquad
 H(x)=x^2(1-x)^2(x-1/2). $$

Both $H,H'$ vanish at the endpoints and have integral zero. Choose $e,f$
of sufficiently small nonzero absolute value so the two derivatives of the
displayed cumulative functions are strictly positive. Each new draw wins
against an independent uniform draw with probability exactly $1/2$, since
its cumulative function has integral $1/2$. The probability $p$ that $j$
beats $k$ converges from $1/2$ under the old law to the new value

$$ p=\int_0^1(x+eH(x))(1+fH''(x))\,dx
     =\tfrac12-ef\int_0^1 (H'(x))^2\,dx. $$

Here integration by parts gives $\int xH''=0$. Thus the change
$\Delta=p-1/2$ can have either sign while both comparisons against every
other positive-density owner's limiting uniform draw stay unchanged.

For small $h$ every optimizing test waits past this initial block, for
both prescriptions: any deadline inside it receives at most $O(h)$ while
the positive cap can change by at most $O(h)$. Later caps and assigned
payoffs use unchanged survival through the block. Condition on which of
the four owners draws within it, also doing this with an owner deleted
for its cap. A single draw changes no paid identity. Three draws have
probability $O(h^3)$. A pair involving a zero-density owner has probability
$o(h^2)$. For a pair with one other positive-density owner the change of
winning probabilities is $o(1)$, by independence and the preceding
uniform limit. Pair $j,k$ changes only the two domestic debts to leading
order: each of their unilateral tests omits its own draw; every outsider
collects the same changed passive singleton in both its prescribed payoff
and its late test. Consequently the entire debt change is

$$ h^2 r_jr_k\Delta\,[G_{jk}e_j-G_{kj}e_k]+o(h^2), $$

where now $e_i$ denotes the $i$-th coordinate vector. Choose the sign of
$\Delta$ to strictly lower both domestic debts at this order. Prepend a
single physical solo pulse of owner $j$ of size $a h^2$, with $a>0$
small. Its assigned and cap effects in third and fourth owners lower
their positive debts at order $h^2$; its possible cost in $j$ is less
than the domestic gain by choosing $a$ small. Thus all four changes are
strictly negative for sufficiently small fixed $h$. One sufficiently
fine physical mesh preserves each strict margin. All randomness used to
shift a draw is private to that owner.

Only the paired owners need positive densities. In the printed census
every strict class except W9 has an opposed-sign reciprocal pair. Hence
on the other twenty classes an efficient full-positive-debt physical
source cannot have a diffuse starting interval with finite positive
initial densities in all four owners, even when its rates immediately
change and every higher reward is free. A starting law can still have
one or more rates zero, lack right derivatives, or start with a material
atom. The [second-order test for adding a prefix at harmonic equality](CODEX_COORDINATOR__HARMONIC_PREFIX_ORDER_TEST.md)
uses a different source. Here the retiming replaces already assigned
draws and needs no harmonic equality.

## The remaining matched class by the order of three original draws

On W9 all reciprocal pairs have the same sign in the two rows. The positive
pairs form a matching; the four other pairs have negative entries in both
directions. Assume all four right derivatives $r_i$ at the diffuse start
are strictly positive. We retain each owner's exact $m_i=F_i(h)$ and its
law conditional on the end of the block, and change only the four
independent conditional positions within the block. We prove strict
improvement of all four debts for every such W9 source with $b_i,d_i>0$.

For small $h$ every optimal test waits past the block. Couple its Waiting
part to the same four draws by deleting its owner's draw and using its
optimal tail deadline after the block. The supremum interpretation suffices
if this deadline is only approximated. Conditional on the subset $S$
drawing in the block, the contribution to a debt change is independent of
the order when $|S|\le1$. If $|S|\ge2$, with first two owners $j,k$ in
that order, the conditional cap-minus-prescription vector is exactly
$G_{jk}e_j$. Every other owner's waiting test sees the same first singleton
as its prescription. Owner $j$ collects zero as the first, and $G_{jk}$
upon deleting its physical draw. Thus this identity applies with both old
and new conditional position laws. All constructed position laws are
continuous and introduce no ties.

Write $v^{jk}=G_{jk}e_j-G_{kj}e_k$ for the change on a two-owner event
when its order is reversed toward $j$ first. On any chosen subinterval of
the rescaled block where all four conditional position laws have uniform
density one, insert the two cumulative perturbations used above after
affinely rescaling its endpoints. Endpoint masses and conditional means
on the subinterval are preserved. Pair order probabilities change only
for the targeted owners and their change is a nonzero constant times
$ef$, with an additional factor equal to the square of the subinterval
length. This holds *exactly*: pairs drawn in distinct intervals keep their
order, and a third conditional law inside the subinterval is uniform.

First suppose no positive $\lambda$ solves
$\lambda_jG_{jk}=\lambda_kG_{kj}$ on all pairs. A nonzero vector
annihilating every $v^{jk}$ would have nonzero coordinates of the same
sign, since every edge is nonzero and reciprocal signs agree. Thus the
six vectors span $\mathbb R^4$. Start the new positions uniformly on the
whole rescaled block, using disjoint subintervals for four pairs spanning
$\mathbb R^4$. They can generate any sufficiently small desired linear
combination of $r_jr_k v^{jk}$ by varying their respective $f$.
In particular choose a strictly negative vector. The old pair order
probabilities all tend to $1/2$; the new weighted combination thus gives
a strictly negative change in every coordinate at order $h^2$, with larger
subsets contributing $O(h^3)$.

It remains to treat a positive diagonal symmetrizer $\lambda$. Put
$s_{jk}=\lambda_jG_{jk}=s_{kj}$. On the two-owner events the
$\lambda$-weighted debt is $s_{jk}$ exactly, independent of all retiming.
The leading weighted change is therefore of order $h^3$. For normalized
positions with independent cumulative laws $L_i$ on $[0,1]$ define

$$
 V(L)=\sum_{\{i,j,k\}} r_ir_jr_k\,
          \mathbb E[s_{\text{first},\text{second}}\mid i,j,k].
$$

For one triple its expected score is the sum of the three terms
$s_{jk}\int L_j L_k\,dL_i$ over the possible last owner $i$.
The old $V$ in the limit has all four positions uniform. We first obtain
a strict decrease in $V$ using smooth densities symmetric about $1/2$,
so every pair still has winning probabilities exactly $1/2$.

In a triple having unequal $s$ entries, pick $i$ so
$s_{jk}-(s_{ij}+s_{ik})/2\ne0$. W9 has such a triple at every magnitude,
as it contains both a positive and a negative edge. Choose a nonzero
smooth function $H$ odd about $1/2$, compactly supported inside a symmetric
central subinterval of $(0,1)$. Put $B=(H^2)'$, also odd and compactly
supported there. In the three cumulative position laws add independently
small signed multiples of $B,H,H$, respectively, leaving the fourth law
uniform. These give positive symmetric densities. The coefficient of the
product of the three amplitudes in $V$ is

$$ r_ir_jr_k\left(s_{jk}-\frac{s_{ij}+s_{ik}}2\right)
              \int H^2 B'\ne0,\qquad
       \int H^2 B'=-\int ((H^2)')^2. $$

Indeed $\int BH H'=-\tfrac12\int H^2 B'$, and no other triple
contains all three perturbations. The polynomial $V$ is affine in each
amplitude separately. At the eight sign choices of any sufficiently small
equal positive size its values average to its central value, while their
signed third difference is nonzero. At least one choice thus strictly
lowers $V$. Fix this choice and a positive fraction of its strict margin.

To obtain a strict decrease in *each* debt, three additional position
parameters remove the imbalance between coordinates. Take three disjoint
subintervals outside the central subinterval, where every law has density
one. Assign to them the edges of a spanning tree on the four owners.
Install the two-owner cumulative perturbation on each, with a nonzero
fixed $e$ and its own variable $f$. At all three $f=0$ no pair winning
probability changes. Choose the fixed $e$ small enough that the strict
decrease in $V$ persists for all $f$ in a neighborhood of zero. Symmetry
of the new laws need not persist; exact pair *weighted* scores are still
independent of order. Each targeted pair winning probability varies
affinely with its own $f$ with nonzero slope, and all other pair probabilities
are unaffected. This holds even for owners assigned to more than one
interval, since their interval masses do not depend on the parameters.

Let $D_h(f)$ be the four-component debt change from the baseline physical
limit. Its pair terms divided by $h^2$ converge, locally uniformly in $f$
and in their first derivatives, to a linear map $Tf$ with columns nonzero
multiples of the three vectors $r_jr_k v^{jk}$. At $f=0$ the old pair
order probabilities converge to the new value $1/2$. Higher-cardinality
terms divided by $h^2$ tend to zero with their first derivatives:
their probabilities are $O(h^3)$ and the bounded densities of the four
independent position laws are affine in the parameters. The three columns
span $\lambda^\perp$, since a row annihilating tree-edge vectors has its
four ratios to $\lambda$ equal along the tree. Let $P$ project onto
$\lambda^\perp$ along $\mathbf1$. There exist $f_h\to0$ with
$P D_h(f_h)=0$. For example, the map
$f\mapsto f-T^{-1}P D_h(f)/h^2$ on a small closed ball has derivative
norm tending to zero and sends its center to $o(1)$, so it has a fixed
point tending to zero. Here $T^{-1}$ is defined on $\lambda^\perp$.

Finally, $\lambda^\top D_h(f_h)/h^3$ tends to the strictly negative
change in $V$ at the corrected central choice $f=0$. Pair weighted
changes are identically zero; triple weights divided by $h^3$ tend to
$r_ir_jr_k$, the old positions converge to four independent uniforms,
and the four-owner contribution is $O(h^4)$. Since $D_h(f_h)$ is a
multiple of $\mathbf1$, all four actual debts strictly decrease for
small fixed $h$. Mesh approximation then realizes strict improvement in
the original calendar model. This proves the variable-rate initial
exclusion on the remaining W9 at arbitrary higher rewards and all hard
singleton magnitudes.

## Overlap of arbitrary nonatomic clock measures near the start

The reached-interval argument below was also derived independently by Astra
Arm Seam. Consider actual private time laws on a common real interval at
the beginning of a physical limit, permitting atoms and arbitrary nonatomic
parts, followed by any physical tail. Here early pure tests include the
date of each common atom and the gaps between dates, exactly as in physical
mesh approximations. To realize these limits on integer dates, select
finitely many atoms so the total unselected atomic mass is arbitrarily small,
reserve a separate date for each selected atom, and subdivide the remaining
intervals into cells of small total nonatomic mass. Reserve test slots in
the gaps. Ignoring unselected atoms costs at most their total mass times
a uniform reward bound, also for any deletion. For a test in a cell, other
clocks' contact there has uniformly small probability; for the prescribed
passive path the pair coincidence bound summed over all cells also tends
to zero. This preserves the whole cap as well as the assigned payoff.

Let $\mu$ be the sum of the four nonatomic initial clock measures.
Assume all root caps and debts strictly positive as above. There is
$\delta>0$, depending only on the fixed table and these strict margins,
such that at $\mu$-almost every date by which the sum of the four
unconditional clock masses is less than $\delta$, the following hold if
no original prescription strictly lowers all four debts.

* Two owners with $G_{jk}G_{kj}<0$ cannot both have positive
  Radon–Nikodym densities with respect to $\mu$.
* On W9 all four owners cannot have positive densities together.

In particular every hard strict class forbids four-owner overlap almost
everywhere in this early portion. On W2 and W3 the two disjoint opposed
pairs $03,12$ force at most two owners with positive densities. If a
large initial atom consumes the whole early allowance, this statement
makes no assertion about what follows it.

To prove this, choose a right differentiation point of all four nonatomic
parts with respect to $\mu$ and of the total atomic measure relative to
$\mu$. The atomic derivative is zero almost everywhere by singularity.
These one-dimensional differentiation statements can equivalently be seen
by using $\mu$'s continuous cumulative function as time. Its generalized
inverse sends Lebesgue measure back to $\mu$ and the pushforward of the
countable set of atomic clock dates is countable. At almost every chosen
point, a block of subsequent $\mu$-mass $h$ therefore has atomic mass
$o(h)$. Flats of the cumulative function do not carry nonatomic mass;
their countably many endpoint clock values can be excluded. For every
owner of positive density, the position of a nonatomic draw in the block,
conditional on this draw, tends after rescaling to uniform in the common
clock. This follows by differentiation over the block and over its initial
fraction of mass $hx$ for each $x\in[0,1]$. Each owner of zero density
has only $o(h)$ total clock mass there.

Write $s$ for joint survival through the prefix ending at the chosen
point, and $k_i$ for survival there after deleting $i$. These numbers
are uniformly close to one when $\delta$ is small. Conditional on its
own survival until then, each positive-density owner has probability
$a_i h+o(h)$ of drawing in the block, with $a_i>0$. The common time
coordinate need not give the sum of the *conditional* $a_i$ equal to one.
Because $b_i>0$, for sufficiently small $\delta$ and small $h$ every
optimal test waits through this whole prefix and block: earlier absorption
by any rival has probability $O(\delta+h)$ and a solo deadline pays zero.
After retiming only within the block, this strict margin persists.

Retain every individual atomic probability at its original date. Change
the conditional positions of the nonatomic draws, using the common
nonatomic clock for their mesh. This introduces no ties even with other
owners' unchanged atoms. Condition on the subset of the four residual
draws falling in the block. The only order-dependent contributions when
the first two are distinct $j,k$ are the four coordinates of the vector

$$ C_{jk}(i)=(k_i-s)G_{ij}+\mathbf1_{i=j}k_iG_{jk}. $$

Indeed the prescribed payoff sees the first owner with weight $s$.
For $i\ne j$ the late test also sees $j$, with weight $k_i$, whereas
deleting $j$ reveals $k$. The contribution on a two-owner tie is determined
by its coalition and is unchanged in expectation: its conditional
probability is exactly unchanged because all atomic masses and all block
masses are retained. A triple involving any atomic position has probability
$o(h^3)$. The rare ties among larger subsets therefore cannot affect the
strict cubic argument.

For an opposed pair change its two nonatomic position distributions by the
two-polynomial retiming above. All changes involving another two-owner
order are $o(h^2)$ apart from the targeted pair, by differentiation for
the positive-density owners, and the total mass bounds for the other
clocks and the atoms. The targeted change, divided by
$h^2 a_j a_k|\Delta|$, tends with the chosen sign to
$\pm(C_{jk}-C_{kj})$. Its two domestic entries approach the strictly
negative entries of the initial construction as $\delta\downarrow0$,
while the other two are $O(\delta)$ uniformly. Add a root solo pulse
of owner $j$ of size $q h^2 a_j a_k|\Delta|$, with $q>0$ fixed small
enough to preserve both domestic gains. It lowers each outsider debt
at this scale by $q d_i$, dominating the $O(\delta)$ errors for small
$\delta$. This proves the first assertion without requiring positive
density of the remaining owners.

For W9 assume all four densities positive at the point. In the six pair
controls replace $v^{jk}$ by $C_{jk}-C_{kj}$. On two-owner events this is
the exact order direction even for nonzero elapsed prefix. Uniform and
derivative convergence of the pair changes after division by $h^2$ still
holds: all conditional nonatomic positions converge to uniform initially
and all residual atomic fractions are $o(1)$. Changing atomic-versus-
nonatomic comparisons can perturb an individual pair coefficient by
$o(1)$ at that scale, including its first derivatives, since the
densities of the constructed normalized nonatomic draws and their
parameter derivatives are bounded.

If the six pair vectors had rank four at the original start, they retain
rank four for small enough $\delta$ and the second-order construction
already gives simultaneous strict descent. Otherwise fix any three tree
edges. They remain independent for small enough $\delta$, and at the
original start their positive normalized annihilator $\lambda^0$ is
unique. At the chosen point, rank four again suffices. At rank three
their normalized annihilator $\lambda$ is positive and close to
$\lambda^0$, by continuity of the three-row minors. Then
$s'_{jk}=\lambda^\top C_{jk}=\lambda^\top C_{kj}$ is symmetric.
Its entries are uniformly close to the initial values
$\lambda^0_jG_{jk}$, so a triple with unequal edge scores persists.
In weighted order comparisons, every two-owner term is *exactly*
unchanged, including its fixed tie probability. The cubic variation and
the tree projection now apply verbatim with $s'$, $a_i$, $\lambda$
and $C_{jk}-C_{kj}$. Atomic triple errors are $o(h^3)$; the full
four-owner contribution is $O(h^4)$. Thus the projected physical vector
has four strictly negative coordinates for a sufficiently short fixed
block. This contradicts the assumed absence of a strict improvement.

This formulation permits nonatomic rates to oscillate arbitrarily and
permits mutually singular clocks. It constrains their overlap where
original full tests are obliged to wait. It gives no bound on the
exposure from atomic dates, or on the number of switches between
different sets of positive-density owners.

### Which reciprocal pairs can remain diffuse

Write $J_{jk}=Z_j(jk)$. Besides the opposed-sign exclusion, on all 21
strict classes a reciprocal same-sign pair $j,k$ cannot overlap on the
early nonatomic part if

$$
 |G_{kj}|J_{jk}+|G_{jk}|J_{kj}>|G_{kj}|G_{jk}.                 \tag{*}
$$

This additional necessary test at a positive Pareto minimum allows all
other higher rewards to be arbitrary. For example, if all participating
pair rewards are zero, it excludes every reciprocal negative pair and
leaves only reciprocal positive pairs. On any hard strict matrix one
can give the participating pair entries sufficiently large positive
values to satisfy (*) on all same-sign pairs. In this open region any
positive minimum has its four nonatomic clock components pairwise
mutually singular throughout a sufficiently early interval. Atomic
simultaneous dates are still allowed.

By the [three-draw theorem](ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM.md),
at a good point of overlap only $j,k$ have positive density. Use the
short-block notation above. In addition to the two strict orders, allow
the two selected nonatomic draws to meet on a new actual date. For a
two-draw event the tie vector has domestic entries
$k_jG_{jk}-sJ_{jk}$ and $k_kG_{kj}-sJ_{kj}$ and outsider entries
$(k_i-s)Z_i(jk)$. It follows by deleting one draw exactly as before.
As total prefix exposure tends to zero the two strict orders and tie,
in the domestic plane, therefore approach

$$ A=(G_{jk},0),\quad B=(0,G_{kj}),\quad
   T=(G_{jk}-J_{jk},G_{kj}-J_{kj}). $$

The old positive-density conditional positions have order probabilities
tending to one half each. Any mixture of the three outcomes can be
implemented independently: put $k$'s selected conditional draw on a
single new date, and put $j$'s before it, on it, or after it with the
three required probabilities. Choose these three positions away from all
existing atoms. Original atomic draws retain their probabilities and
positions. Every two-draw comparison involving another type contributes
only $o(h^2)$ since that type has mass $o(h)$. One-draw outcomes do not
depend on their position, and every early test still lies strictly below
the root cap, including the new tie date.

The positive row $L=(|G_{kj}|,|G_{jk}|)$ is constant on the segment $AB$.
Condition (*) says $L\cdot T<L\cdot A$. Thus a mixture with a small
positive tie probability strictly improves both domestic coordinates
relative to $(A+B)/2$. Explicitly, $A-B$ spans $L^\perp$, so choose $t$
such that $T-(A+B)/2+t(A-B)$ is a negative multiple of $(1,1)$.
Add a small positive multiple of that change at the midpoint; all three
resulting mixture weights are nonnegative. In the reached block the
strict domestic margins persist uniformly when the total prefix is
sufficiently small. The two outsider changes are $O(\delta)$ in the
same pair-event scale because $k_i-s=O(\delta)$. A sufficiently small
root solo pulse of $j$ in that scale, followed by a sufficiently small
choice of $\delta$, makes all four debts strictly smaller. A fine
mesh preserving the new tie implements the original-calendar improvement.

## A discrete alternative for every near-minimizing calendar

The [three-draw theorem](ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM.md)
strengthens the overlap conclusion to at most two owners at almost every
sufficiently early point on all 21 strict classes. An admissible set below
is a singleton or a same-sign pair failing the strict comparison (*).
The source
condition for the following discrete consequence is the actual global
minimum. In particular no real-time representation of the given physical
minimizing calendars has to be supplied.

Fix a hard strict table and positive weights $w_i$. Let the minimum $m$
of $\max_i d_i/w_i$ on the compact native absorbing payoff/cap closure
be strictly positive. Then there is a fixed $\delta\in(0,1/4)$ such
that for every $\varepsilon>0$ there are a nonnegative integer $l$ and
$\xi>0$ with the following property. Take *any* original absorbing calendar
with objective below $m+\xi$. Count the unconditional private masses
$p_{it}=\Pr(D_i=t)$, whether or not the other three have survived that
long. Stop just after the first physical date for which their cumulative
sum over the four owners reaches $\delta$. Then one of these alternatives
holds.

1. A date through this cut has $\sum_i p_{it}\ge\xi$.
2. Divide the total exposure through the cut into $2^l$ equal bins in
   chronological order, splitting a boundary date pro rata among its
   owners. For each bin one can select an admissible set of at most two
   owners so that the sum over all bins of the mass assigned outside
   their selected sets is less than $\varepsilon$.

The split is only a statistic of the input masses. Each calendar and its
true unilateral caps use the original physical dates. This says that a
sequence of genuinely near-minimizing plans escaping an early large atom
must exhibit persistent concentration on small sets of owners on a common
finite partition in total exposure. The chosen owners may vary between
bins, while the bin count and thresholds are fixed before the calendar.

All exact minimizers at positive weights have $d_i=mw_i>0$, $b_i\ge d_i$
and strongly Pareto efficient debts, by the
[physical minimizer theorem](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md).
The early overlap theorems apply uniformly over those pairs: their initial
exposure allowances use only the fixed finite rewards, the lower cap and
debt margins, and a uniform upper bound for caps. Choose $\delta$ less
than these allowances and small enough that any deadline up to cumulative
opponent mass $2\delta$ earns less than half the common lower cap bound.
Deadlines with no prior or simultaneous rival pay zero in the native table.
Every absorbing calendar reaches the cut since some owner's total finite
mass is one by independence.

Suppose the assertion fails for some $\varepsilon$. For each $n$ there
is a calendar with objective below $m+1/n$, greatest date mass through
the cut below $1/n$, and outside-set sum on the dyadic level $l=n$ at least
$\varepsilon$. Pass to a subsequence whose prescribed payoff and caps
converge to a physical minimizer. Denote total cut mass by $y_n$, so
$\delta\le y_n<\delta+1/n$. On $[0,\delta]$ give each date an interval
of length $(\delta/y_n)\sum_i p_{it}$; linearly interpolate each owner's
cumulative assigned masses across these intervals. The resulting four
cdfs $F_{i,n}$ are nondecreasing and have Lipschitz constants at most
$y_n/\delta\to1$. Their sum is exactly $(y_n/\delta)x$. Take a uniformly
convergent subsequence with limit $F_i$, so $\sum_i F_i(x)=x$ on this
whole interval. The conditional continuation after the cut is absorbing:
all four survival probabilities are positive for large $n$, and the original
product prescription absorbs. Pass also to a subsequence on which its
prescribed payoff and full cap pair converges.

These diffuse cdfs followed by that one physical limit tail realize the
original minimizing payoff/cap pair. To see this, first spread the original
date mass of each owner independently and uniformly across its assigned
interval. This affects the first identity only if two original clocks
drew at the same early date, an event of probability $O(y_n/n)$ by summing
the pair products. The same bound holds on deleting any owner. An optimum
cap waits past the cut for large $n$, since all earlier full tests earn at
most $2M\delta$ for $M$ bounding the absolute exit rewards, while the
caps converge to the stated positive lower bound. This remains true for
the spread clocks since the value attainable by waiting through the
prefix changes by $O(My_n/n)$. Survival through the cut is exactly
preserved. In the uniform cdf limit the diffuse positions have no ties,
so first-singleton probabilities on the prefix and under each deletion
converge by independence. Together with the converging tail values this
gives the asserted pair, including every full unilateral cap.

The limiting prefix has pooled nonatomic mass equal to Lebesgue measure.
At almost every $x$ its density vector lies on an admissible set, by the
three-draw theorem and the opposed-pair test. For a vector of nonnegative
masses $z$, put $g(z)=\min_A\sum_{i\notin A}z_i$ over the finitely many
admissible sets, and let $L_k(F)$ sum $g$ on the mass vectors of the
level-$k$ dyadic bins. Refining bins can only lower $L_k$ because each bin
can keep its parent's set. For fixed $k$, $L_k$ is continuous in the
four cdfs under uniform convergence. The assumption at $l=n$ therefore
gives $L_k(F)\ge\varepsilon$ for every fixed $k$. On the other hand the
dyadic averages of the bounded density vector converge almost everywhere
to its actual value, where $g$ is zero. Since $g$ is homogeneous,
dominated convergence gives $L_k(F)\to0$, a contradiction.

The thresholds are existence bounds, not computable constants from
the signs. Concentration in this alternative controls private scheduled
mass; it does not produce a cap-obeying repeated schedule or rule out
the early atom branch.

### A missing owner on the strict harmonic branch

There is a distinct restriction on the *whole* early prefix, even when
different owners use disjoint dates and some dates are atoms. On the
strict harmonic branch, at least one owner's total early mass vanishes
at a positive minimum. The quantitative statement below also applies
directly to original approximants and to arbitrary singleton matrices.
The [matched-face early-flag theorem](ASTRA_MATCHED_FACE__A_PAID_JOINT_DATE_BEFORE_THE_FIRST_PAYOFF_DROP.md#removing-private-early-mass-at-a-differentiable-face-minimum)
computes the single-coordinate slope used here, and at differentiable
two-debtor faces excludes particular strict owners while maintaining the
two outsiders' obedience. Here the four early masses move together.
The original physical comparison strictly reduces every debt. No derivative
of the minimum as a function of the weights is required.

In any four-player native calendar with payoffs bounded in absolute value
by $M\ge1$, assume the actual caps satisfy $b_i\ge\beta>0$ and
$P=\sum_i d_i/b_i\le1-\alpha$, for some $\alpha>0$. Put

$$ r_i=d_i/b_i+(1-P)/4,\qquad \gamma=\beta\alpha/4. $$

These $r_i$ are positive, sum to one, and
$b_i r_i-d_i\ge\gamma$ for every $i$. At any finite initial cut let
$m_i$ be the unconditional private probability of owner $i$ quitting by
the cut. Suppose $m_0^{\rm tot}=\sum_i m_i\le\delta$ with
$\delta\le\min(\beta/(8M),\gamma/(24M),1/4)$. There exists another
original absorbing calendar, provided the given calendar absorbs, with

$$ d_i'\le d_i-\tfrac12\gamma \min_j(m_j/r_j)
                         \qquad\text{for every }i. $$

For a positive source admitting no simultaneous strict improvement,
this forces some $m_j=0$ on every such cut. The conclusion also applies
to a physically approximable real-time prefix followed by a physical
limit tail: the common strict improvement would transfer to the original
model. Along all cuts of increasing low total exposure on a fixed
representative, the sets of absent owners are nested. On their entire
union some owner therefore remains absent. A large crossing atom can
still make all four owners present immediately after the cut.

To prove the inequality, the case where some $m_i=0$ is immediate.
Otherwise keep all four conditional prefix date laws and conditional
suffix laws fixed. Set the new independent prefix occurrence
probabilities to $x_i\in[0,m_i]$; an owner that does not enter there
uses its own conditional suffix law. The unchanged conditional suffix
absorbs since $\prod(1-m_i)>0$ and the original prescription absorbs.
The same holds for the changed unconditional profile. Couple flags and
conditional clocks in the original and changed profiles. A root test
past the cut can lose at most $2M\delta$; a test inside the cut earns
at most $M\delta$. As all original caps exceed $4M\delta$, every full
cap for the entire box of $x$ is attained as a supremum of late tests.
All four debt coordinates $D_i(x)$ are consequently multi-affine in $x$.
Write $u^+,b^+,d^+$ for the fixed conditional suffix values. At the
all-zero prefix mass, differentiating in owner $j$ gives exactly

$$ \partial_j D_i(0)=\mathbf1_{i=j}b_i^+-d_i^+. $$

Indeed if the sole early owner is $j$, its assigned native payoff is zero,
whereas another owner and its late test see the same singleton $G_{ij}$.
For any $x$ in the box, the difference between this derivative and the
one at $x$ is at most $8M\delta$: the derivative is a difference of two
conditional debt contributions bounded in absolute value by $2M$ each,
and some other flag is on with probability at most $\delta$. Each assigned
and late cap value at the original root differs from its suffix value by
at most $2M\delta$. For $i=j$ the displayed suffix expression reduces
to $u_i^+$; for $i\ne j$ it is $-d_i^+$. Consequently throughout the box

$$
 |\partial_jD_i(x)-(\mathbf1_{i=j} b_i-d_i)|\le12M\delta .
$$

Reduce $x=m$ along $x(t)=m-tr$ until its first zero coordinate,
$t_*=\min_j m_j/r_j$. All the true debts have derivative at most
$-(b_i r_i-d_i)+12M\delta\le-\gamma/2$ along this segment.
Integration proves the four explicit inequalities.

In particular let $E(p)=\max_i d_i(p)/w_i$ for any fixed positive
weights and $m_*$ its infimum on the native absorbing closure. Applying
the bound to the original input, and comparing the resulting absorbing
calendar with $m_*$, gives for every eligible early cut

$$ \min_j m_j/r_j\le
        (2\max_i w_i/\gamma)\,[E(p)-m_*]. $$

Thus on any sequence tending to a genuine minimum with a fixed strict
harmonic margin and positive caps, at least one owner's entire initial
mass through each low-exposure cut tends to zero, *uniformly over the
cuts*, at most linearly in the actual excess objective. The identity may
depend on the input; along a fixed nested family the largest eligible
cut suffices. In the equality branch the strict derivative margin can
vanish, and the [existing 75-order second-order test](CODEX_COORDINATOR__HARMONIC_PREFIX_ORDER_TEST.md)
addresses that separate case.

### Retaining the small dates among persistent atoms

There is also a version for the entire prefix **strictly before** the
first date crossing the same small exposure $\delta$. This cut may be
empty. A large date inside it does not exempt the other dates from the
conclusion. For each $\varepsilon>0$ there are integers $N,l$ and
$\xi>0$, independent of the near-minimizer, with the following property.
Put each pre-cut date at the midpoint of its own interval of cumulative
unconditional exposure, on $[0,\delta]$. The unused end of this interval
is left empty. Set aside at most the $N$ dates with greatest total
individual mass (breaking ties chronologically). On the level-$l$ dyadic
bins of $[0,\delta]$, computed *before* setting these dates aside, the
remaining masses of any calendar with objective below $m+\xi$ admit
admissible sets, one per bin, with total outside mass less than
$\varepsilon$. Thus it suffices to allow finitely many exceptional dates
and finitely many changes of selected set, uniformly at any fixed mass
accuracy. The statement does not change any original calendar or cap.

For verification, take any sequence approaching the minimum. Write
$z_{n,t}=\sum_i p_{n,it}$ for each positive pre-cut date, $x_{n,t}$
for its exposure midpoint. Marginal $i$ places mass $p_{n,it}$ at this
point. Take weak limits on $[0,\delta]$ of the four finite measures and
extract a compact limit of the single absorbing continuation starting
with the crossing date. Joint survival through the pre-cut portion is
at least $1-\delta$. List each calendar's points by decreasing mass,
padding with zeros. Extract also the four masses and the common location
along each fixed rank. Every rank of strictly positive limiting total
mass gives an isolated common calendar date carrying exactly those limiting
individual masses. In fact two ranked points of masses $z,z'$ are separated
by at least $(z+z')/2$ in the pooled clock. Conversely all atoms of the
pooled limit arise in this way. The points of any fixed consecutive
spatial window of length $a$ cover disjoint exposure intervals of total
length at most $a$ plus the largest mass in that window. After excluding
the first $L$ ranks, this bound still holds, with greatest residual mass
at most $\delta/(L+1)$. Letting $a\downarrow0$ and $L\to\infty$
rules out any further atom.

These limiting marginal measures, with the retained physical conditional
tail, realize the original minimizing payoff/cap vector. A direct check
is to retain the first $L$ positive limiting atoms as separate dates.
All combinations hitting any chosen atom have convergent contact
probabilities and their temporal order relative to other draws is stable
because of its fixed neighboring gap. More formally, use independent
uniform quantiles for the four draws, with a separate symbol for survival
out of the interval. Weak convergence on the line gives almost sure
convergence of their positions away from quantile endpoints. A tie at a
positive limiting atom is physically the same tied date for large $n$,
almost surely under this coupling: its four individual masses converge,
its location is isolated, and all individual cumulative masses just before
it converge. Every limiting finite tie between two independent draws
occurs at one of the countably many such atoms, so this accounts for
all ties. Distinct limiting dates have their correct order eventually.
Dominated convergence gives each prescribed prefix receipt and the passive
receipt with any owner deleted. Root caps pass the entire prefix uniformly
by its total mass $\le\delta$ and the choice of $\delta$. Joint and
deleted survival converge, proving the claimed physical representation.
All original higher rewards at retained ties are used. The early cutoff
can be chosen smaller than half the early allowance in the overlap theorem,
so it applies throughout the nonatomic part of the limiting prefix even
when a limiting atom falls at an endpoint.

If the uniform assertion failed, take for $n$ a calendar with objective
below $m+1/n$ for which removal of the top $n$ ranks and use of the
level-$n$ bins leave outside mass at least $\varepsilon$. The same is
then true after any fixed smaller rank removal and coarser binning.
In the preceding weak limit, let $\mu_i^c$ denote the nonatomic parts.
The top $L$ ranks remove all but a residual limiting atomic mass $e_L\to0$.
For any fixed bins, after removal of these ranks the limiting nonatomic
mass vectors are measured exactly at bin boundaries (the nonatomic
parts give them zero mass). Remaining atoms may be counted on either
side of a boundary, but their total contribution to the upper limit of
outside mass is at most $e_L$. To see this, pass to convergent individual
bin masses. The interior of each bin already contributes at least its
nonatomic mass vector by weak lower semicontinuity; the total excess
over these nonatomic vectors is $e_L$. Decreasing a nonnegative mass
vector can lower $g$ by at most the total removed mass. Therefore, at
each fixed level $k$,

$$
 \varepsilon\le\sum_{B\text{ level }k}
       g\big((\mu_i^c(B))_i\big)+e_L .
$$

First send $L\to\infty$. At almost every point for
$\mu^c=\sum_i\mu_i^c$, the density vector of the four continuous
parts is supported on an admissible set. This is precisely the
[reviewed three-draw conclusion](../feedback/ASTRA_ARM_SEAM__THREE_PRIVATE_DRAWS_AT_AN_EARLY_DEBT_MINIMUM__BY_ASTRA_ORDERED_DEBT.md)
and the opposed-pair comparison. Dyadic conditional expectations of
the four bounded densities converge almost everywhere for this finite
measure, also when it is singular with respect to ordinary length.
Homogeneity of $g$ and dominated convergence send the sum to zero as
$k\to\infty$, a contradiction.

## Application to the strict singleton classes

On the hard branch $G^{-1}e_k\gg0$ for a positive inverse axis. Perturbing
$e_k$ slightly toward $\mathbf1$ gives $x\gg0$ with $Gx\gg0$. In the
printed sign classes below the listed singleton column has exclusively
negative off-diagonal entries. Its scalar product with $\lambda\gg0$ is
strictly negative, contradicting $c>0$ at every hard magnitude.

| Printed class | W1 | W2 | W3 | W4 | W7 | W11 | W12 | W15 | W17 |
|---|---|---|---|---|---|---|---|---|---|
| Column | 0 | 0, 2 | 0 | 2 | 2 | 0 | 0 | 1 | 1 |

For the printed numerical matrices the inverse test additionally fails in
W5, W8, W10, W13, W16, W19 and W21. This can be checked by replacing row
$i$ of $G$ by ones and dividing its determinant by $\det G$ to compute
$(G^{-\top}\mathbf1)_i$. These seven extra sign patterns may change
the test with magnitudes. [Strict witness arrays](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

The [physical positive-hull proof](ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL.md)
uses the [strong minimizer theorem](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md).
There every positive weighted minimum under hypothetical failure has
$b_i,d_i>0$ and admits no common strict improvement. The present theorem
excludes the specified positive-duration programs as representations of
*any* such minimum in the nine classes, at arbitrary higher rewards.

In particular, take the [blank-only strict-harmonic example](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md#a-physical-positive-box-with-four-debts-and-strict-harmonic-inequality).
Its single physical pulse followed by a diffuse race has $Gr\gg0$ and
$b_i,d_i>0$. On each of the nine classes and the seven additional printed
matrices, the proof gives a fixed strict common improvement at the diffuse
limit, with the same fixed scaled table. Choose a finite physical mesh
giving half the smallest strict margin. This one original calendar improves
all four debts of *every sufficiently fine* stationary-hazard implementation
of that source, since the latter's physical debt vectors converge to the
diffuse debt vector. Moreover, at *every* hard singleton matrix the
directions $r$ used to obtain that strict-harmonic source range over an
open set. Choose $r$ with distinct coordinates. The solo pulse can be
chosen so small that every cap strictly passes the pulse and a short
following subinterval, since the limiting $Gr$ and the tail caps are
strictly positive and any test there earns $O(p+T)$ for pulse probability
$p$ and subinterval duration $T$. Each hard matrix has a row with both
positive and negative foreign rewards, so the isolated rival-exponent
test gives the same strict physical improvement. Thus every hard matrix
has examples with a strictly improvable physical positive-debt box and
all the blank-only, stationary-exclusion and no-sure-opening properties
of that construction.

The unresolved source question is whether every positive regret minimum on
one of these classes must expose some interval on which comparable hazard
variations are possible. Arbitrarily changing rates, singular distributions,
and positive simultaneous atoms are all allowed in the physical minimization.
No representation by a constant-rate interval follows from the existing
compactness of the payoff and cap pairs. The present conclusion concerns
native positive minimizers and uses the original payoff-selection reduction
of the linked positive-hull proof. No Lean commands were run.
## A reached gap after some owners have already had an optimal deadline

The branch weights from the constant-rate argument have a version for
arbitrary private clocks, including interleaved atoms, on intervals that
contain no nearly optimal deadline. Fix a positive physical Pareto source
with $d,b\gg0$, and a reached interval $I$ whose final joint assigned
survival is at least $\theta>0$. Suppose that for every owner the
supremum of all legitimate deadlines **in** $I$ is strictly less than
its original root cap. End dates can be retained as separate seams in
stating this condition. Outside $I$, deadlines before and after the
interval may *both* maximize the cap. Let $C$ consist of the owners
whose pre-interval supremum already equals their full root cap.

For a triple $T$, call a member $j$ unequal if its two foreign singleton
receipts at the other two members of $T$ differ. A finite partition
of $I$ has the following property on every open piece: **each triple
of labels present has every unequal member in $C$**. The bound on the
number of cuts depends only on the table, $\theta$, and positive
lower bounds for the four starting debts and caps. It is independent
of the strictly positive deadline gap and the prior cumulative hazard.
In particular if the three foreign entries in each row of $G$ are all
different, and at most two players have already had an optimal earlier
deadline, every open piece uses at most two owners. The higher rewards
are arbitrary. On every hard strict magnitude, if at least one owner
lacks an optimal earlier deadline then the partition always has at most
three owners per open piece. These are statements about the actual
source, without stationary rates or a common testing time for the players.

For the proof retain, for each player, each *active* pre-interval and
post-interval cap branch separately. There are $r\le8$ coordinates,
with one or two per owner. Each is its specified optimizing supremum
minus the prescribed payoff. When each owner's mass in a local window
is fixed under a retiming, the early branch is constant before
subtracting the assigned payoff. Every later deadline receives the
same shift because its subsequent conditional law and all survival
weights to the interval end stay fixed. Thus its supremum receives
that shift. The root's full cap is the maximum of its active branches
through sufficiently small signed changes, by the strict gap within
$I$ and the gap for any inactive outside branch. Uniform total
variation bounds all deadline changes for each fixed finite test
construction. A strict decrease on every active branch is a true
Pareto improvement.

Work inside a window with conditional private mass at most $h$, and
write $s_l$ for each player's entry survival and $S=\prod_l s_l$.
In the [full-passage order score](CODEX_PRICE_SIMPLEX__TWO_OWNER_INTERVALS_BEFORE_THE_FIRST_OPTIMAL_DEADLINE.md)
replace its four debt coordinates by these $r$ coordinates. Write
$n_i$ for total separating weight on owner $i$'s branches and $\eta_i$
for its weight on the later branch (zero if absent). For each root solo
$m$ its derivative in every active coordinate of owner $i$ is the
same $b_i\mathbf1_{i=m}-d_i$. Indeed all old optimizing tests pass
the added small pulse and every active branch originally earns the
same $b_i$. Hence, with the separating weights normalized to sum one,
$n_i\ge\min d/\max b>0$. We have $0\le\eta_i\le n_i$ and
$\eta_i=n_i$ for $i\notin C$.

Define

$$ a_i=\eta_i/s_i,\qquad
   p_j=\sum_l(a_l-n_l)G_{lj},\qquad E_{jk}=p_j+a_jG_{jk}. $$

For ordered signed positions whose earliest two owners are $j,k$,
the local scalar price inside the signed integral is $S E_{jk}$ up
to the intervention of the other conditional clocks in the small
window. In the assigned outcome all rows collect singleton $j$;
their coefficients are $Sn_i$. Only later testing branches collect
a receipt from the window. Their coefficient is $S\eta_i/s_i$ and
only in row $j$ is the singleton replaced by $k$. These calculations
use signed measures of total mass zero, so earlier fixed receipts
integrate to zero. The remaining clocks cost $O(h)$ uniformly for
bounded signed variations and $s_i\ge\theta$. In contrast with
synchronized passage, $a_i-n_i$ may have either sign.

For clarity, the bounded-word argument applied to these branch
coordinates is as follows. Single-owner changes must preserve the
total mass and annihilate at most $r$ root branch derivatives.
Use $2(r+1)+1$ alternating parcels per owner in the order-matrix
construction of a neutral pair. For the three neutral signed shapes
use $3r+1$ disjoint supports, each with a smooth space of dimension
$3r+1$, leaving a coefficient-unit function after the at most $3r$
constraints for the three labels. The earlier finite-difference
and disjoint-support estimates still yield a pair-order factor
$\ge1/2$ and a cubic factor $|\int H^2 B'|$ bounded away from
zero, uniformly in the parcels. On fixed finite positive-mass
parcels both signs are feasible at sufficiently small amplitudes.
The finite-dimensional group selection now uses at most $(r+1)!$
elementary blocks to find a disjoint physical basis for the span of
the central bilinear terms. Use separate central subblocks for each
distinguished owner of each triple whose scores are to be compared.
Take an elementary word repeating the three selected labels for a
triple test, or all four for the joint four-label test.

If this repeated word were present, finite-dimensional separation
from the open negative orthant would give a single nonnegative row
on the active branches, nonnegative on the four root solo directions,
annihilating the bilinear span and **all** those central cubic vectors.
Otherwise signed cube-root amplitudes realize any selected combination
of central cubics, the earlier basis cancels their joint quadratic
terms, and solo pulses complete the strict improvement. All changes
add across disjoint chronological intervals because they preserve
each individual interval mass, for early and late branches separately.
This is the same finite physical cancellation as in the full-passage
proof, in $r$ coordinates.

The pair comparisons then force $E_{jk}-E_{kj}=O(h)$ throughout
the tested label set. The three cubic comparisons on each tested
triple force its three symmetrized edge prices to agree up to
$O(h+1/N)$, with $N$ the nominal resolution. Their constants are
uniform because $S\ge\theta$. On any triple containing an unequal
$j\notin C$, an equality of all six directed prices is impossible:

$$ E_{jk}-E_{ji}=a_j(G_{jk}-G_{ji}),\qquad
   a_j=n_j/s_j\ge\min d/\max b. $$

The right side is bounded away from zero using the fixed table.
Choose $N$ large and then $h$ small. The repeated word on any
such triple is forbidden. For the four-label word, if some $j$ is
outside $C$, its native row has both signs on every hard strict
matrix, hence it differs at some two other labels. Testing all
triples in the common four-label word gives the same contradiction.
Indeed any valid triple exclusion already forbids a four-label
piece containing all its members. Partition a small window by the
attainable prefix counts of the excluded words; each open piece
omits some label from each forbidden set. Split $I$ into at most
uniformly many such windows by accumulated unconditional mass,
retaining crossing dates as cuts and using $s_i\ge\theta$.

The same computation gives a further restriction **even when all
four owners have a best earlier deadline**. A four-label piece may
be excluded whenever no $n\gg0$ satisfies $n^\top G=c\mathbf1^\top$.
Indeed simultaneous exact equalities of the directed prices on all
triples imply $a_j=0$ for every $j$ since every row has both signs.
Then $p_j=-\sum_l n_lG_{lj}$ and all four $p_j$ agree. Compactness
of the normalized branch weights with the stated lower bound makes
failure of that system uniform in small $h$ and large $N$.
For invertible hard $G$ with a strictly positive attainable axis the
common $c$ must be positive, by multiplication by the positive axis
vector. The test is equivalently $G^{-\top}\mathbf1\gg0$. The
[negative inverse-column census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#negative-inverse-columns-and-reference-rewards-of-both-signs)
forces a negative column on every hard magnitude of W1, W3, W4, W11
and W12. Summing that column violates the test. Thus these five entire
classes permit at most three owners per open piece of this positive-
survival deadline gap, even if all four players have already had
maximizing earlier deadlines. Intervals that themselves carry nearly
optimizing deadlines are outside these assertions. No Lean commands ran.
