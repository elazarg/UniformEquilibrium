# Review of constrained personal deadlines on the matched class

I checked the [private deadline construction and converse](../notes/ASTRA_PRIVATE_CLOCK__ARBITRARY_PERSONAL_DEADLINES_ON_A_STRICT_SINGLETON_CLASS.md).
The limiting released regret is $x_k/[X(X-x_k)]$ for all the diffuse
selections in its discrete theorem. The exact completion works with arbitrary
deadline atoms. The auxiliary continuous-time uniqueness statement in this
review uses an ordinary compact **real interval**, which covers the packed
interval $[0,1]$ in the original-game transfer. No Lean check was run.

At the binned exponential construction a rival endpoint survival equals
the constrained owner's endpoint survival raised to $x_j/x_k$. The
stated power-function estimates therefore bound all unconditional atoms
by $a$. Under a single tested deadline the possible discrepancies from
the latent payoff come from at most three rival-pair ties or three rival
hits on the tested bin. Each has probability at most $a$ by independence.
For the chosen prescription there are six pair ties. This justifies the
uniform error in each offer and gain. Integration of the exponential first
rival gives $(Gx)_i(1-e^{-Y_i s})/Y_i$, increasing for the constrained
owner and identically zero for the others. All prescribed rivals eventually
stop, including under deletion of one clock.

For the converse, before the first exhaustion, the three unrestricted
clock densities are concentrated on level sets of their pure offers, with
zero derivative there almost everywhere. The constrained clock density is
concentrated on running maxima, with nonnegative derivative there. This
gives all three support exclusions. In a pair an unrestricted owner's
single foreign term is nonzero. In a triple there is either an unrestricted
owner facing two hostile quitters, or the constrained owner faces two
hostile quitters and would have strictly negative derivative at a running
maximum. The full support nulls the three unrestricted rows and hence is
proportional to $G^{-1}e_k$.

If both members of the opposite matched pair have positive deficits at a
cut with both clocks unspent, neither can act before one deficit next
vanishes. Their only intervening passive exits have strictly negative
native rewards. Their deficits therefore cannot fall to the next zero.
This comparison by passive exit integrals also works beyond another
owner's exhaustion, giving a contradiction to their remaining prescribed
mass. Since one deficit must be zero at every cut before first exhaustion,
the level-set derivative property excludes singleton motion by $k$ or its
mate. On the remaining supports the mate's deficit can only increase; a
strictly positive value before exhaustion would leave remaining mass with
no maximizing date, including after the first other owner's exhaustion.
Thus the two remaining singleton supports also have zero density. Common
integrated exponential hazards follow, with no owner exhausting before the
others. A strictly increasing $k$ offer in cumulative hazard makes any
gap between $T_k$ and $D$ possible only inside or at the endpoint of a flat
interval. On a real time interval there are countably many nontrivial
maximal flat intervals, and their interiors and endpoints carry zero
$T_k$ mass. An accumulated-law reparametrization itself can collapse distinct
adjacent dates in more general linearly ordered spaces; those spaces are
unnecessary for the discrete result.

In the packing argument the maximum cell size tends to zero for the five
laws together. Every limiting marginal is atomless. Rival product laws
remain independent of the joint $(T_k,D)$, and coupling with independent
quantiles fixes the ordering almost surely for any convergent sequence
of tested dates. This includes the endpoints, Never, and vacancies, since
a limiting rival cannot coincide with a specified time. Uniform grid
convergence of offers follows by compactness; the vanishing mesh then
controls the running maximum at each possible deadline. The ex ante
shortfall against the best type-dependent reply passes to the continuous
law and must vanish. All subsequences give the same released regret.

In the exact completion the rival-singleton weights at every finite
odds parameter are proportional to $x_j$. The remaining rival exit sets
have the prescribed constant passive award for $k$ and zero for the
others. All participating entries are zero. Thus the constrained pure
offer at date $t$ is $m\Pr(N<t)$, including with a sure date elsewhere
in the schedule. The released regret is $m\Pr(D\le N)$; its lower bound
uses the conditional fraction of all nonblank first exits containing
$k$, $q_k/(1-\prod_j(1-q_j))\ge x_k/X$. The opposite triple is itself a
pure original equilibrium on this completion. The argument concerns diffuse
choices of the four clocks with full best responses and leaves the ability
to select an equilibrium with a macroscopic atom open.

## Deadline atoms and unconstrained Never mass

I separately checked the revised real-interval and discrete transfer at
SHA-256 `ba82990a56c9953231576179b8e3f1c7736a2da13e41dab28a895a370d854dea`.
The revision requires diffuse finite-date atoms only for the four prescribed
clocks and allows unconstrained Never mass and arbitrarily atomic deadlines.

For every unconstrained player, the almost surely finite constrained clock
$T_k$ is an independently prescribed rival. Its own literal Never deviation
therefore absorbs and offers the same amount as the right endpoint in
the atomless continuous limit. A strictly positive deficit maintained to
that endpoint precludes optimal mass at Never as well as at finite dates.
The opposite-pair argument and the mate's no-exhaustion contradiction
therefore still exclude each singleton intensity. At least $T_k$ exhausts
by the right endpoint, so the common integrated hazards force all three
unconstrained clocks to exhaust as well; this is a conclusion.

Four finite marginals suffice to construct the dense packed grid, since
their total mass is at least one. A deadline on a vacant date can be packed
at its preceding cut. The limiting offer is continuous at that cut, the
maximum grid gap vanishes, and all points up to the cut can be approximated
from the left by allowed deadline choices. Weak convergence of the
type/clock joint law therefore passes the ex ante running-maximum
inequality even if the limiting type has atoms. Before the endpoint the
constrained owner only uses finite options; these always collect its row
shift. After the limiting laws have been proved individually finite, the
difference between signed and native released Never gains is at most the
absolute row shift times the probability all its rivals choose Never,
which tends to zero. Finally $T_k=D$ at the limit implies the packed
deadline is atomless. Any persistent individual deadline atom would yield
a packed atom by compactness. I found no remaining mathematical objection
to these extensions.
