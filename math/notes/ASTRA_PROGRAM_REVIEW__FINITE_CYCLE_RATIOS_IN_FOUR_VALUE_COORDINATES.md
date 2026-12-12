# A finite cycle-ratio test in four continuation coordinates

Astra Program Review. Ordinary mathematics for review. This gives a
finite negative certificate and an asymptotically complete test, with
no example of a failing game. A four-phase positive test is given at
the end. No Lean checks ran.

## The graph

Fix a rational signed four-player table with integer absolute bound
$M\ge1$, and put $B=M+2$. Assume normality, at least one positive own
singleton, and exclusion of the punishment-vector sure root. These are
the same hypotheses as in the [one-calendar reduction](ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md#one-calendar-with-a-renewal-value).
The graph itself requires none of the preliminary tests. UE denotes
one fixed uniform-equilibrium payoff against all behavioral deviations.

At continuation x and product hazards q let $F(x,q)$ be the expected
one-row payoff with x on a blank, $e(x,q)$ the largest one-row unilateral
gain, $a=1-\prod_i(1-q_i)$ and $m=\sum_i q_i$. Thus $a\le m\le4a$.
For $h=1/n$, take the four-dimensional grid in $[-B,B]^4$ of spacing h.
Allow these edges.

* From every x and every q in the spacing-h probability cube take an
  edge to a nearest grid rounding y of $F(x,q)$ (resolve ties downward)
  with cost $e(x,q)+\|F(x,q)-y\|_\infty$ and mass m.
* Between adjacent grid points at sup distance h take correction edges
  of cost h and mass zero, in both directions. They include diagonals,
  so the least correction cost between two vertices is their sup distance.

Write $R_h$ for minimum total cost divided by total mass on cycles of
positive mass. The graph is finite with $(2Bn+1)^4$ vertices and at
most $((n+1)^4+80)$ outgoing edges per vertex. The minimum exists
on a simple cycle by decomposition. For rational t, a negative cycle
with edge lengths cost minus t times mass exists iff $R_h<t$. A
certificate for $R_h\ge t$ consists of one rational label per vertex
such that every such length dominates the target label minus the source
label. Necessity follows by shortest distances from a free super-source.
The labels must be 1-Lipschitz because of the corrections. No period bound
or growing-dimensional optimizer enters the test.

**Theorem.** Under the stated hypotheses UE holds iff
$\liminf_{n\to\infty}R_{1/n}=0$. More precisely, if UE holds then
for every $0<d\le1/(24B)$,

$$
 R_h\le 80Bd+192Bh/d.                                    \tag{1}
$$

If also all principal minors of the centered singleton matrix G of
size at least two are nonzero, the improved bound is

$$
 R_h\le160Bd+(384Bh/\rho)(1+2KL)^4,                       \tag{2}
$$

with constants below. Taking $d=\sqrt h$ in (1) or $d=h$ in (2) for
sufficiently small h gives error orders $\sqrt h$ and
$h(1+\log(1/h))^4$, respectively. A finite dual lower certificate
strictly exceeding either applicable right side excludes UE. The
constants are large. These are directional bounds under the positive
hypothesis. A bound in the reverse direction for the literal cycle is
given in the [single-cycle estimate](ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE.md).

## Why the negative side has a uniform gap

The robust polynomial characterization cited below gives, under
failure, a Lipschitz function P of constant A on this box and some
$\tau>0$ such that
$P(x)-P(y)\ge a$ whenever e and Bellman error are both at most
$\tau a$. For every other action edge of cost c, $a\le c/\tau$ and

$$
 P(x)-P(y)\ge-A(2Ba+c)
 \ge m/4-[A+(2BA+1)/\tau]c.
$$

The last bound also holds for good edges and for every correction.
Summing around any cycle bounds its ratio below by a fixed positive
constant independent of grid size. In particular neither a cycle of
tiny rounded movements nor a sparse set of very expensive corrections
can fake the limiting criterion.

## Getting long low-cost paths from UE

The fixed-box characterization cited below supplies for every small
$\theta>0$ arbitrarily long paths in **prefixing order** with unbounded
total absorption, Bellman error and e each at most $\theta a$ per row.
This first use of UE is essential. Since
$\|F(x,q)\|_\infty\le M a+(1-a)\|x\|_\infty$, after discarding a
bounded initial charge the remaining states have norm at most $M+1$
(take $\theta<1/4$). We may drop zero rows since they leave x unchanged.

For both versions take $\eta=d/(256B)$ and $\theta=\eta^2$.
In each row delete coordinates $q_i\le\eta a$, leaving annotations
unchanged. New absorption is at least $(1-4\eta)a$. Changing hazards
in total by $4\eta a$ changes any endpoint or prescribed payoff by
at most $8B\eta a$ by coupling. Hence both new errors are at most
d times new absorption. Moreover on any retained active coordinate
the old Continue-minus-Quit advantage was at most
$\eta^2a/q_i\le\eta$. After perturbation it is at most d. From
now on use the new rows and call their total mass S, arbitrarily large.

Each step moves its annotation by at most $3Bm$. On an interval of
mass $l\le1$ starting at x, ending at y and with hazard sum vector z,

$$
 \|y-x-\sum_j z_j(r(\{j\})-x)\|_\infty\le dl+7Bl^2.      \tag{3}
$$

Indeed the corresponding one-row error excluding Bellman residual is
at most $4Bm^2$: only outcomes with at least two quitters affect the
linear approximation, and the expected number of quitters on them
is at most $m^2$. Replacing intervening annotations by x costs at
most $3Bl^2$ in total. Throughout this interval every
$\Delta_i=Q_i-C_i$ differs from $s_i-x_i$ by at most $7Bl$, where
$s_i=r_i(\{i\})$. The endpoints each differ by at most $2Bm$
from their blank-rivals values and the continuation moves by at most
$3Bl$.

### Three allowed operations

Partition the path as below, keeping all cut annotations. Increase
**all** retained annotations by the same vector $24Bd\mathbf1$.
They remain inside the graph box. This shift reduces each Quit
advantage by $24Bd$ times rival survival, increases e by at most
$24Bd m$ and adds at most $24Bd a$ to the Bellman error per retained
or merged row. Use three kinds of interval.

1. An unchanged single row incurs total shifted cost at most $50Bd m$.
2. On an interval with $l\le d$ replace the rows by a single row z
   (componentwise hazard sums). By (3) and the one-row estimate the
   unshifted Bellman error is at most $dl+11Bl^2$. The merged
   unshifted Quit advantage differs from any constituent advantage
   by at most $11Bl$. Each original positive advantage is at most
   $dl/(1-l)$ by one-row regret. The merged shifted advantages are
   therefore nonpositive since rival survival is at least $1-d$.
   On a merged active coordinate some original active row has
   advantage at least $-d$. Thus new regret is at most
   $(d+11Bl+24Bd)l$. The combined shifted cost is at most $80Bd l$.
3. On an interval with only owner j active, total $l\le1/4$, try
   replacing by its exact solo aggregate $1-\prod(1-q_j)$. Accept
   if all outsiders have nonpositive unshifted Quit advantage at x.
   Prescribed updates compose exactly up to accumulated Bellman
   error $dl$. For j the unshifted advantage equals $s_j-x_j$,
   already tested on the first row. Its negative part is at most d
   by activity, and its positive part is at most $dl/(1-l)$ by
   the first regret bound. After the shift it is negative. Total
   shifted cost is again at most $80Bd l$.

In each case the new row mass is at least $l/2$, using
$1-e^{-l}\ge l/2$ for the solo aggregate. The shift is what permits
compression of arbitrarily many small rows even with a quiet owner's
joining offer exactly at contact.

### Counting and rounding

For (1) keep all rows with $m>d/2$ as singletons. Greedily group
successive intervening rows to mass at most d. At most $1+6S/d$
rows result since all groups except the last of each run have mass
at least $d/2$. For (2) use the finer decomposition below instead.

Round retained annotations to the grid and each action component
upward. Each step's prescribed value and pure endpoints change by at
most $(8B+1)h$, so e changes by at most $(16B+2)h$.
Take the corresponding graph action and then correct to the next
rounded annotation by the shortest grid route. Including both
roundings of the action's output (distance to the grid and back
toward the desired endpoint) increases cost in total by at most
$32Bh$ per compressed step. Mass can only increase in this rounding.
Close the path with corrections costing at most $2B$. Since total
mass is at least $S/2$, the bound obtained from this calculation for
(1) is initially $160Bd+384Bh/d$ after sending S to infinity.
For (1) only operations 1 and 2 are used, so mass is actually at
least S, giving (1) directly. For (2) the factor two can be kept
explicitly as detailed next.

## Refinement with nonsingular singleton principals

Let $G_{ij}=r_i(\{j\})-s_i$ and let $\kappa$ be the minimum of
$\|G_{II}z\|_\infty$ for $|I|\ge2$ and $\|z\|_1=1$. Put

$$
 g=\min_{i\ne j}|G_{ij}|,\quad k=\min(g,\kappa),\quad
 \rho=\min(1/4,k/(32B)),\quad
 K=\lceil3(1+64B/k)\rceil,\quad
 L=1+\lceil\log_2(1/d)\rceil.
$$

Group as before with $\rho$ in place of d, so at most $1+6S/\rho$
regions occur. Only regions with multiple rows need attention.
Here is a direct adaptation of the
[calendar packing argument](ASTRA_PROGRAM_REVIEW__POLYLOGARITHMIC_CALENDARS_FROM_APPROXIMATE_TIMING.md)
to arbitrary packet annotations, without genuine clock payoffs.

Inside a region recurse on intervals by their mover set I (positive
hazard somewhere). Keep single rows and merge intervals of mass at
most d. If there is a single mover try operation 3. In all other
cases split at the weighted median by m, making the central date
one child and recursively treating each nonempty side. Each
nonsingleton child has mass at most half its parent's.

Within any root interval of mover set I, pause the recursion as soon
as the mover set shrinks. For a split node of mass l with that same
set I and starting annotation x, if $|I|\ge2$ then
$$
 |s_i-x_i|\le8Bl\qquad(i\in I).
$$
Indeed i is active somewhere, so the negative advantage there has
magnitude at most d. Positive advantage is at most $dl/(1-l)$.
Use $l>d$ and the $7Bl$ bound after (3). For a solo split the
same estimate holds for at least one responsible outsider i. Its
merged advantage is positive, and the original first row had positive
part at most $dl/(1-l)$. Both advantages differ from $s_i-x_i$
by at most $4Bl$.

For split nodes of comparable masses in $(u,2u]$, fix the same
responsible outsider in the solo case. Nodes are disjoint by the
median rule. Take any two starts x,y in order separated by mass D.
All intervening rows have support in I. On the tested coordinates
(I or the fixed outsider), (3) gives a lower bound for the sup
distance between starts of
$$
 kD-8B\rho D-dD-7B\rho D\ge kD/2 .
$$
Here $D\le\rho$, $d\le\rho$ when splits occur, and the solo case
uses the single nonzero off-diagonal slope. Yet both starts lie
within $16Bu$ of the same tested singleton values. Thus
$D\le64Bu/k$. There are at most K such nodes per scale after
counting all possible outsider labels, hence at most KL internal
nodes before pausing. Each ternary split adds at most two leaves.
At most four successive strict-support levels occur. The total
number of compressed rows is bounded by
$(1+6S/\rho)(1+2KL)^4$. Dividing the rounded cost by at least
$S/2$ and sending S to infinity proves (2).

## What is gained and what is still missing

The existing [quantile hierarchy](../formalized/ESCAPE_AWARE_QUANTILE_CLOCK_SEMIALGEBRAIC_HIERARCHY.md)
already approximates actual exploitability. Existence of some
counterexample is already semidecidable by
`exists_finFourCounterexampleStep_iff_exists_real_infimum_pos`
(`Research/Quitting/FinFourCounterexampleSemidecision.lean`).
The new formulation is an alternative finite graph with additive
edge costs on four value coordinates. It is not a decision algorithm
for existence and does not approximate the numerical exploitability
infimum. Even though the graph size is polynomial in n, exhaustive
evaluation becomes expensive quickly. No full-grid run is claimed.

As a positive test the [E3 certificate](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md)
gives a real zero-cost cycle. Its rounded path in this graph uses
four action edges plus grid corrections. Its mass exceeds one, so
$R_h\le128Bh$ directly. In contrast the small-hazard limit described
there cannot make its cost per unit mass vanish, even before
rounding. The explicit positive test uses direct nonlinear solution
on a fixed word, not inference from a finite grid minimum.

To settle Fin4 via this route it would suffice to contradict each
finite dual certificate with ratio threshold strictly above (1), or
above (2) on generic hard data. A positive proof would need a family
of cycles or a structural obstruction to all such labels. The graph
criterion itself gives neither. Any proposed counterexample requires
the preliminary absence of a sure root in addition to a strict
separating label.

The imported exact alternatives inspected are
`quittingGame_exists_uniformEquilibriumPayoff_iff_fixedBoxPackets_or_sureRoot`
(`UniformEquilibrium/Quitting/Projective/FixedBoxForwardCharacterization.lean`),
`QuittingAbsorptionWeightedForwardPacket`
(`UniformEquilibrium/Quitting/Projective/AbsorptionWeightedForwardPacket.lean`),
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`),
`quittingFloorFreeRobustChargedRelation`
(`UniformEquilibrium/Quitting/Projective/RobustChargedRelation.lean`)
and `quittingRootCoordinateNashDefect`
(`UniformEquilibrium/Quitting/Root/NashDefect.lean`).
