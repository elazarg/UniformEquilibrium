# A physical bridge between specified sole-debt minima

Suppose the compact carrier $K$ of native absorbing prescriptions and their
full unilateral caps has total debt at least $A>0$. Write $d_i=b_i-u_i$.
For each of two owners $h,k$, assume the corresponding sole-debt face
is nonempty, and choose **any specified minimizing point** $X_h,X_k$ on
those faces. Then a compact connected subset of $K$ contains both chosen
points and has $d_j=0$ at every point for every $j\notin\{h,k\}$.
It passes through a physical state with both $h,k$ sure on the first date.
No convex combination of rival clocks occurs. The sign or size of the
higher rewards is unrestricted. In W9 every sole-debt face exists on the
positive-inverse branch by its diffuse axis races.
[Matched race sources](ASTRA_FOUR_COLUMNS__SURVIVAL_AT_EVERY_PRICE.md)

## The two physical prefixes

At either chosen endpoint use the full cap $b$ as a one-stage continuation.
Every ordinary Nash row $q$ there has physical output debts
$d'_i=\alpha d_i$, where $\alpha=\prod_j(1-q_j)$. Indeed the two actions
are optimized using the true cap and substituting the actual child payoff
only lowers the assigned payoff by $\alpha d_i$. A nonblank row would give
a smaller sole debt on the very same face. Thus blank is the unique Nash
row. In particular $b_i\ge0$ for all $i$ since quitting alone earns zero,
and prefixing this blank leaves the chosen physical pair unchanged.

On $s\in[0,1]$ use tail $X_h$ before the midpoint and $X_k$ after it.
Require each of $h,k$ to have hazard at least
$\ell=1-|2s-1|$. Give both outsiders their full interval. All four optimize
at the chosen tail caps within their intervals. For clarity, extend the
equations to an open box around the hazard cube by clipping each input
$q_i$ to its interval $[\ell_i,1]$, writing the result as $\widehat q_i$.
The residual is
$$
 q_i-\operatorname{proj}_{[\ell_i,1]}
 \big(q_i+Q_i(\widehat q)-P_i(\widehat q)-H_i(\widehat q)b_i\big).
$$
Here $Q_i$ is the immediate Quit offer, $P_i$ the nonblank passive
contribution and $H_i$ the probability of no rival quitting. At the midpoint
both programmed hazards clip to one; every $H_i$ is zero even off the zero
set. Therefore the residual extends continuously across the change of tail,
including when the outsiders' midpoint game has several Nash equilibria.
At every parameter its degree in the box is one by contracting the
projected cube-valued map to a constant. Its entire zero set is compact.

The parametric degree continuation theorem gives a connected component of
zeros meeting both end slices. One justification is to separate the compact
zero set into disjoint clopen pieces carrying opposite slices if no component
meets both. Excision and homotopy invariance make the degree of the first
piece constant along the interval, contradicting its end degrees one and
zero. The endpoint roots here are both unique. On the zero set the physical
image is
$$
 b'_i=\max(Q_i,P_i+H_i b_i),\qquad
 u'_i=q_i Q_i+(1-q_i)P_i+\alpha u_i .
$$
It too is continuous across the midpoint because all survival factors vanish
there. Each half is physically realized by prepending that one product date
to absorbing approximants of its own specified tail. Outsiders use ordinary
best replies at their true, obedient continuations. Thus their full debts
vanish on the complete connected image. A spanning component meets the
midpoint and both specified endpoints. No choice of a unique midpoint
equilibrium or a continuous selection of product hazards is needed.

At a one-head point above $X_h$ the exact identity is
$$
 d'_i=\alpha d_i(X_h)+
 \max(Q_i,W_i)-q_iQ_i-(1-q_i)W_i,qquad W_i=P_i+H_i b_i .
$$
The added term is zero for an outsider. For a programmed owner it is zero
unless Wait strictly wins and its hazard is the imposed floor, when it is
$\ell(W_i-Q_i)$. This prices the cost of the bridge on its own physical
profiles. At the midpoint both programmed debts are the positive parts of
their unilateral withdrawal gains against the actual outsider Nash row.
Their sum must be at least $A$, a necessary condition on each such anchor
even without knowing which one lies on the spanning component.

## An extremal bridge with these endpoints

The [balanced-saddle theorem](CODEX_CENSUS_AUDIT__BALANCED_SADDLE_ON_A_PHYSICAL_TWO_DEBTOR_BRIDGE.md)
assumes a connected physical set meeting both axes and optimizes over sets
allowed to end anywhere on those axes. Here one may minimize the same height
$\max\min(d_h,d_k)$ over compact connected subsets containing the two
*specified* minima. This is a nonempty compact hyperspace condition by the
construction above. Let $L$ be the resulting minimum. Every minimizing
bridge contains a point with $d_h=d_k=L\ge A/2$,
$u_h,u_k>0$, $u_h u_k\ge L^2$, and nonnegative outsider payoffs.

To check that the proof applies, both spanning Nash families used in that
proof preserve each specified endpoint exactly. Its force is zero on the
axes. At $v=u+t d$ with $0<t<1$, an ordinary head contracts each positive debt
by at least the factor $1-t(1-\alpha)$ in the sense
$d'_i\le[1-t(1-\alpha)]d_i$, and keeps zero debts zero. Hence every Nash
head at either specified minimum is blank, by sole-debt minimality.
All caps there are nonnegative, so its physical image is the original
endpoint. The forced and unforced grafted sets in the proof therefore
remain in this smaller hyperspace. The remaining argument and its harmonic
inequality apply at the stated $L$.

The chosen endpoints can be joined without identifying their rival clocks
or equating the intermediate point to either minimum. The positive saddle
bound is compatible with finite strictly positive debts and large
higher-coalition awards. None of these statements yields a diagonal physical
point. The fixed-target consumer is
`quittingGame_exists_uniformEquilibriumPayoff_of_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).

## All four prescribed minima in one family

Choose one minimizer $X_i$ for each owner. Let $z$ range over the closed
three-simplex and take the tail $X_h$ of any owner maximizing $z_h$. Impose
the continuous floors
$$
 \ell_i(z)=\min(1,4z_i)\min(1,4(1-\max_j z_j)).
$$
At each vertex the floor vector vanishes. At a tie of two or more maximal
coordinates the maximum lies in $[1/4,1/2]$, so at least two owners are
compelled to quit surely. The clipped residual and its physical output
there are independent of the choice of maximizing owner, precisely as for
the midpoint above. The finitely many closed chambers therefore glue to a
continuous residual and a continuous physical map on its zero graph. On a
face $z_i=0$ owner $i$ is unconstrained, its tail is obedient, and its
output debt is exactly zero. At the barycenter all four are sure, so the
physical state there is prescribed uniquely as well.

The compact-base spanning-component argument in the balanced-saddle paper
applies verbatim: a finite disjoint clopen partition of the zero graph into
pieces each missing some fiber would force every piece to have fiberwise
degree zero on the connected base, contradicting total degree one. Hence
there is a compact connected component projecting onto the whole simplex.
The same argument restricted to each face gives a spanning component for
that face. It belongs to the full component through the unique vertex
roots. Face and edge components through a common vertex belong to the same
component in any larger face containing them. Consequently all six pairs
of specified minima and all four three-owner faces are represented in one
physical family. On each edge its two outsiders remain exactly obedient.
These statements refer to connected zero sets and their actual physical
images. They do not require a parametrization by a single-valued selection.

One can also solve for any desired relative output debts $c_i>0$ with
$\sum c_i=1$ in this same one-date construction. Add the residual
$z-\operatorname{proj}_{\Delta}(z-(d'_i/c_i)_i)$ to the head equations,
using simplex projection on external input parameters when extending the
formulas. The clipped physical formulas extend continuously across the
switching chambers even off the head zero set. The combined degree is
one by deforming the cube- and simplex-valued projected outputs to constants.
On the support of a simplex solution the scaled debts share their minimum.
A zero simplex coordinate has zero actual debt by the face assertion, so
positive $A$ implies full support. Thus the output debts have the prescribed
ratios over an actual one-head graft of one of the four specified minimizing
tails. On the switching set the compulsory heads consume the entire tail.
The degree argument requires keeping the whole zero set; it does not locate
every prescribed ratio in a preselected component.

### Scope over the strict singleton census

All 21 surviving strict classes have the four required faces under
hypothetical original failure. The [physical complementarity seed construction](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md)
uses the necessary homogeneous $R_0$ and degree-one conditions and the
negative outsider in each singleton column. At target $e_h$ choose a
complementarity solution $y\ge0$, $Gy\ge e_h$, with equality on its
positive coordinates. The corresponding diffuse absorbing race has $d_j=0$
for each $j\ne h$, because either its hazard is zero with nonnegative
passive payoff or its singleton rate payoff is zero. There are at least two
active clocks, so the full caps follow from the geometric-race computation
in that construction. Positive total gap forces $d_h\ge A$. Compactness
of the closed face supplies the minimum, independently for each $h$. No
positivity of all inverse columns is required.

In canonical W19, one may therefore take the very sole-2 minimizer in the
[incoming joint-row theorem](ASTRA_RESELECTION__INCOMING_JOINT_ROW_AT_THE_SOLE_DEBT_MINIMUM.md)
as one specified vertex, keeping its positive payoffs and realized incoming
description. Its three incident edges lead to any preselected minima on the
other axes. The compulsory prefixes attached to this vertex offer new
comparisons over that exact incumbent. They need not reproduce the incoming
row or recover its post-row continuation.

### A ray test using only compulsory openings

Independently of the fixed-minimum construction, choose for each $i$ any
value $c_i$ of its full native cap in the compact closure of four-surely-finite
clock tails. Different owners may use different tails. One may in particular
choose the minimum over this compact carrier; only its approximating
calendars need exist. For every positive vector $a$ of sum one, either some
physical sure-opening limit has zero debt or there are $q\in(0,1]^4$,
$\max_i q_i=1$, and $D>0$ with
$$
 q_i\big(P_i(q)+H_i(q)c_i-Q_i(q)\big)=D a_i\qquad(0\le i<4).
$$
In the latter case $D$ is the full sum of physical debts and is at least any
lower bound for debt on absorbing profiles. Thus failure to cover a single
specified ray produces a sure-opening diagonal. Four individually finite
clocks on the realizing profiles and their surviving tails make all original
row-level shifts cancel in unilateral comparisons; compact payoff selection
then yields the original uniform payoff. This necessary ray condition
strengthens a test for existence of some sure-opening point with a positive
debtor by prescribing *all four* positive withdrawal amounts up to scale.
It does not exclude simultaneous ray coverage.

Use the floors $\ell_i(z)=\min(1,4z_i)$, giving at least one sure owner.
Attach the chosen tail of a maximizing owner. At a tie at least two are
sure; if only one is sure it is the unique maximizer and is the only
coordinate whose Wait cap can see any tail. Hence the physical Wait offers
throughout are $P_i+H_i c_i$ despite selecting the caps separately. This
holds for carrier tails by taking common physical approximants to the one
tail used at each point. Apply the coupled simplex degree equations above
with target $a$. Unforced owners have zero debt on their faces, since tail
survival is zero. At a positive proportional output, a constrained Nash
choice can incur positive debt only by strictly preferring Wait and using
the imposed positive Quit floor. Its debt is exactly the displayed signed
withdrawal. There is no inherited tail debt even for a sole sure owner.

For a finite test in terms of rewards alone, one available choice is
$c_i=\min_{j\ne i}\max(G_{ij},Z_i(\{i,j\}))$. Use a tail with the
minimizing rival sure on the first date and the others scheduled later.
All clocks can be finite. Against these rivals the only two offers pay the
two displayed rewards. With these caps the ray test is a finite polynomial
feasibility question, split over the four possible sure owners. Optimizing
over all four-finite tails instead uses a carrier infimum whose value need
not be known. The ordinary-mathematics [independent review](../feedback/ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS__BY_ASTRA_SUPPORT_REVIEW.md#finite-sure-opening-ray-test) covers the ray test and its physical-tail interpretation.
