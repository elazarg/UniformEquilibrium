# Independent review of return times and isolated staying profiles

I reviewed `CODEX_FACET__RETURN_TIMES_AND_ISOLATED_STAYING_PROFILES.md`
at SHA-256
`59e03cf8a46ba2f75f43210d3544909d0557c6c6969a55068a34083db87d5b72`.
This includes the Big Match appendix. I verified that the first 32,029
bytes have SHA-256
`abeaf25ff7b0f664e5c9314cc3df69696e10a02e7074b3efd38aa7c65afed424`.

**Verdict.** I find the ordinary existence argument sound under the
stated component tests, public observations and independent behavioral
randomization. It gives a fixed vector for each observed initial state and
one profile and threshold per accuracy, uniformly over all longer horizons
and complete unilateral replacements. I have no remaining objection.
This review concerns the
research manuscript, with no claim of Lean verification or export status.

**Unproduced strategic inputs.** None. Approximate punishments follow
from the infima over nonempty independent opponent strategy spaces. The
argument produces the excursion rules, path, stopping time cutoff, player
assignment and subsequent punishments. The fixed downstream vectors and
profiles are obtained by induction on the acyclic component graph.
No public randomizer, oracle observing mixed actions, common punishment of
several suspects or equilibrium after every off-path history is required.

## Stopping rules, payoffs and deviations

A removed state has a uniformly positive probability of decreasing rank
or leaving under every pure joint action. A common lower bound raised to
the number of states therefore bounds the probability of stopping in a
block from below, conditionally on any past. In type 2 a nonempty set
away from the reference state admitting a sure internal action everywhere
would extend to a reducible stationary staying rule. The resulting
duration estimate applies even after arbitrary behavioral deviations.
Uniform truncation on bounded continuation boxes justifies continuity
of both the excursion evaluation and the optimal reply value.

Projection is in the ambient space. Its fixed-point condition at a rule
maximizes the linear one-step payment on each simplex. Telescoping the
resulting inequalities up to the uniformly transient stopping time
covers history-dependent responses. The homotopy to the identity keeps
all zeros inside the enclosing ball. In the forced-departure case this
same argument gives the aligned exit-payment optimum. The discrepancy
from the actual average is bounded by twice the reward bound times
expected duration divided by horizon.

The order of the supremum and limsup in the definition of punishment is
essential. Choosing an opponent plan within half the slack in limsup
leaves a single eventual cutoff against **all** replies. After a return,
each conditional strategy is an admissible reply to the fresh opponents.
In (1) the actual reply stopped at the excursion can be extended beyond
the tested horizon if needed. The error for histories still running at
that horizon is covered by the duration estimate. The cutoff cost on
short remainders is at most $2MN/T$. This proves the floor for each
player separately. The slope bound then gives root invariance, and the
one-sided translation in the smoothing argument increases regret by at
most the charge times the displacement. The finite-length compact
projections and countable supremum suffice for measurability.

I checked the finite-list argument with the deviator changing both the
duration and probability of return. An excursion adds at most
$2\rho a(q)$ to the upper bound conditionally on reaching it. The sum
uses the full list and requires no comparison of deviating and prescribed
survival. The deterministic truncation date exists uniformly, for example
by Markov's inequality on the list length times the uniform bound on
expected duration.

The identification proof uses probabilities of the same public leaf.
The common transition factors occur with the correct multiplicity even
when some prescribed actions have zero mass. Averaging the product identity
over two independently drawn plans preserves it. For the minimax prior
one uses the conditional plan laws under each of the two hypotheses and
takes their independent product only to establish the bound. Rounding
costs at most a factor two since each deterministic error has randomized
error at least one half. If a player wins every pair test nobody else can
do so. The union bound thus controls unconditional mistaken assignments
for that player's entire deviation. No estimate conditional on returning
throughout is needed.

On a correctly assigned leaf the remaining horizon is at least the
punishment cutoff. The extra payment above the artificial terminal
coordinate costs at most $\xi+\lambda$ there. Wrong assignments and
unfinished leaves cost at most $2(M+2)$ times their probabilities. The
prescribed exceptional probability is at most $2\lambda$. These give
both displayed estimates including the lost prefix term. Adding the
prescribed error to the deviating excess gives the Nash bound. Choosing
a subsequence of initial chronological vectors first and then a large
enough threshold gives the target in the required order. Downstream
replacement changes delivery by at most $\lambda+2MN/T$ and Nash error
by at most $3\lambda+4MN/T$. Each comparison uses its own exit law.
The first observed state combines the finitely many constructions.

## Zero departures and contact geometry

If departure probability is zero, the states accessible before the
return, together with the origin, are closed under supported actions.
Irreducibility forces this set to be the component. A nonsingleton
product support would contain a unilateral pair. Thus all zero-departure
rules are pure staying rules. In (4) expected changes are bounded by
summing conditional departure probabilities. The Poisson correction
telescopes until departure or horizon with a bounded residual per
change. Splitting the total duration between these dates and the
remaining absorbed dates gives the maximum in (4), also for periodic
chains. A missing alternative has the stated sentinel strictly below
the box and creates no contact.

At a single contact, each departure during the rare switch has the
chosen conditional vector, and the switching player has the constant
value equal to her threshold from every state. Simple-path access gives
positive departure probability even when the state is visited only
rarely. For other players strictness persists for small switches.
The derivative limit is taken before ties are restored. On an exposed
lower face, the other coordinate with threshold below the floor still
best responds against the switch, even if further players tie. A negative
direction there would violate (1) for this player alone. Using the
coordinatewise maximum of the thresholds and floors tests all such
faces simultaneously. The other coordinates have uniform room $\xi$.
This validates the short feasible segments without assuming that the
full conditional departure vector lies in the box.

The mark precedes every possible first zero by the displacement bound.
The final coordinate adjustment is feasible and costs at most $L\eta$
at each intermediate point. At a contact of several rules the deformation
needs only one descending direction. Its partition weights give
$\|V\|\le\operatorname{diam}(K)\alpha$, so uniform continuity of the
derivative controls the error relative to $\alpha$ even near zero
weights. Every partial step is nonincreasing for sufficiently small
step size. Compactness separates the set $\alpha\le1/2$ from contacts,
which gives (6) at the **image** point after shrinking the displacement.

## Transport with several roots

At a minimizer on a component closure, strict descent excludes every
positive-departure return. Each remaining strict root has local degree
one because the projected map is locally constant. The output selection
is clopen on the compact zero graph. This gives (7) without a sign
assumption on other roots. A failure at the infimum level would lie on
a compact path under a strictly lower ceiling. The smaller component
still has the original minimizer on its closure, so goodness at the
infimum follows.

I tried to break the walk by allowing other contacts at high points,
infinitely many low components, repeated visits and different numbers
of strict rules on successive arcs. The deformation fixes the minimizer,
keeps the tracked margin positive, and connects the new marked endpoint
back to the old one inside its low component. Every image point outside
the strict low sublevel has all margins separated by (6). Compactness
of the parameter interval gives a finite subdivision into closed pieces
subordinate to this open cover. One can choose low pieces at both ends.
A connected low piece lies in one component. If a component is visited
twice, deleting the intervening walk preserves each retained arc with
its actual endpoint in that component. No replacement arc or control
of the margins on a path inside the repeated component is needed.

On the separated arcs a sequence of positive departures tending to zero
would converge along a subsequence to a strict staying root. Its locally
constant projection rules this out. Hence all positive-departure outputs
are strictly low, and their degree into any fixed low component is
transported separately. Explicitly, writing $k_j$ for the number of
strict rules on arc $j$, (8) gives
$$
 D_t(W_{j+1},W)-D_t(W_j,W)
 = k_j(\mathbf1_{W=W_{j+1}}-\mathbf1_{W=W_j}).
$$
For $W=W_{j+1}$ the initial entry is zero by minimality in the larger
component. All earlier increments are zero by distinctness of the
retained vertices. Thus $d(W_{j+1})=k_j$, independently of every
previous count. Goodness includes the minimizer's strict set in the
endpoint's strict set, and equality of cardinalities gives equality
of sets. The tracked rule therefore remains strict throughout the
final low component, contradicting its contact. At a ceiling above
the whole box total degree one now forces one globally strict rule,
contrary to (4) in the remaining case.

## Boundary checks and source scope

For an independent index test take two players, one live state, staying
entries $00,11$ paying $-1$ to both while live, and sure departures at
$10,01$ paying $(1,0),(0,1)$ respectively thereafter. Let the live
departure stages pay zero. At continuation $(d,d)$ the one-minus-zero
action advantage against opponent rate $q$ is $1-d+(2d-1)q$.
At $d=2$ both staying roots are strict and the sole other root has
both rates $1/3$, departure probability $4/9$ and degree $-1$ by
additivity. At $d=1/2$ only $11$ remains. As $d$ decreases to one
from above the mixed root approaches $00$. Treating all staying roots
as one, or imposing a global positive charge gap, fails this test.

The two-state positive example has precisely four irreducible staying
rules. Positive stationary departure probabilities at both states give
geometric exit. The self-loop example indeed allows indefinite avoidance
of the reference state and exit. The rare-event example attains the
square-root order for deterministic assignment.

With staying entries $00,10$,
the continuum of excursion roots at $(2,2)$ is correct independently
of live payoffs. The explicit zero live rewards make immediate departure
an equilibrium. This specification matters. If both staying entries
pay $(0,2)$ and departure stages pay zero, player two can continue
forever for two instead of receiving limiting one.

**Big Match appendix.** Both column calculations in the finite-horizon
induction simplify to $n/2$. The conditioning is on the current column
action, independent of the row coin. Fair columns give equality for
each row strategy by the same recursion. This gives the required
$P_1$ because the row supremum is inside the limsup. For the excursion,
the column's return term is $(1-a)x_2$ under either action. The gain
from $R$ is exactly $al$ even for continuation vectors that do not sum
to zero. Substituting $l\le\rho$ into the residual bound gives the
claimed uniform drop when $a>0$. At $a=0$ the residual must vanish.
Summing the drop bounds every path. For exact roots $a>0$ forces $l=0$,
so the linear potential pays at least $a$ on the specified box.
The separate stationary impossibility test also works. Against constant
$R$, a fixed positive row rate earns expected total at most $(1-a)/a$.
At rate zero the reply $L$ gives zero. Combining this with the finite
row guarantee excludes uniform errors below $1/4$. The contextual
[uniform-value fact](https://imsarchives.nus.edu.sg/oldwww/Programs/015game/files/jerome1.pdf#page=9)
is independent of both obstruction arguments. The obstruction targets
the proposed method and concerns a game outside the isolation hypothesis.

I compared the fixed-menu assertion with
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
State-dependent menus are used directly in the manuscript.
`exists_uniformEquilibriumPayoff_of_isActionIndependent`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Classes/TransitionIndependent.lean`)
corresponds to restricting to the closed uncontrolled case.
`Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) requires positive charge at
every nonzero root. The multi-root transport is additional mathematics.

[Alon et al., Theorem 2.6, Remark 2.10 and §3.1](https://arxiv.org/pdf/2203.03744)
support the finite identification method and sharp order. The public
transition version is proved directly here.
[Solan and Vieille, Theorem 2.8 and Remark 2.9](https://arxiv.org/pdf/2512.04306)
treat positive recursive rewards with no rectangular component.
[Neyman, Theorem 3.1 and Remark 4.7](https://arxiv.org/pdf/2612.15000)
distinguishes the lim-average conclusion from a common horizon threshold.
Neither supplies a strategic input for the present theorem.
