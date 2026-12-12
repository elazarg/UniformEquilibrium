# Independent review of uniform equilibrium payoffs in finite quitting games

I reviewed the full manuscript
`CODEX_FACET__ABNORMAL_MINMAX_BOUNDS_IN_THE_DEGREE_ARGUMENT.md` at SHA-256
`e091463b68ba6f836de8d758a0791b64fb07509a581d05e48022fa1de95e5f54`.

**Verdict.** I approve these bytes for mathematical export. I find no
unresolved objection. The argument produces one payoff target for any finite
signed table, with a behavioral profile and common horizon threshold for
each accuracy against all unilateral behavioral replacements. The proof
uses the single live history. It gives no corresponding conclusion for
arbitrary stochastic games. This is a mathematical review and static
source comparison. I ran neither Lean nor Lake.

**Unproduced strategic inputs.** None. The punishment infima are over
nonempty sets of independent plans with bounded payoffs. Only approximate
minimizers against a specified player are needed. The proof constructs the
products, continuation estimates, chronological blocks and their order,
suffix profiles or finite prefix with a specified punishment tail, and
the payoff limit. No compatible family of simultaneous punishments,
recursive equilibrium, root selector, public coin or rate of absorption
is assumed. No conditional exception is needed.

## From a table to the restricted domain

If all solo payoffs are nonpositive, an attempted unilateral exit can only
replace zeros by nonpositive rewards. This also settles the empty type.
Otherwise a positive solo owner is normal by the always-wait opponent plan.
For (1), conditional on every player waiting, an arbitrary private strategy
of the tested player induces a legal tail reply. The opponents can use
fresh independent randomness there. Taking the better of the two current
offers therefore bounds the entire reply value up to the stated slack,
including when the conditioning event has probability zero, in which case
the tail term vanishes. Sending the slack to zero gives the claimed sign.
The wait offer is monotone in just the relevant coordinate. This proves
root invariance. At a small solo probability the abnormal player's quit
offer stays strictly below her floor, forcing the other owner's solo
reward to meet it. Equality suffices.

I checked the finite-budget contradiction on the new faces. For bounded
length, the closed path constraints give compact superlevel projections.
The countable supremum is Borel even when no path realizes the unrestricted
supremum. Positive translations preserve both floors, with one unit of
headroom at the upper faces. The wait gain changes by
$q_i c_{-i}h_i\le a(q)\rho$ and the quit gain cannot rise. The zero
product has zero charge and still obeys both bounds. Convolution therefore
gives the required decrease at every inner root, including face roots.

## Passage and degree

The shifted origin need not be feasible. The point $x^*$ is feasible and
has at least one zero coordinate. At a multiple contact all zero coordinates
are normal. Raising the other zeros stays in the box, and it is legitimate
to take the small-probability derivative first at each perturbed point and
only then remove the perturbation. No uniform interval of Nash products at
multiple contacts is needed. The continuous directional derivative supplies
the uniform interval for descent of the potential.

I tested whether a different coordinate can hit zero before the mark.
The displacement bound is $\eta/2$ throughout the first segment to $b$,
so this cannot happen. If no zero occurs, lowering the chosen normal
coordinate costs at most $L\eta$ at **every** intermediate point. The
remaining drop exceeds $u_0/4\ge\gamma$. No abnormal coordinate is lowered
through its floor. These estimates give both paths and exclude relative
local minima throughout the closed nonnegative strip.

The clipped residual has exactly the product roots and the homotopy never
has boundary zeros. Strict positive margin makes the residual the identity
near zero jointly in input and product. Compactness gives separation for
any fixed positive margin. A component of a strict sublevel is relatively
open because the box is locally convex. A minimizer on its closure lies
inside the component and is a relative local minimum. Only the blank root
can return there, and it exists there precisely in the positive-margin
case. This gives the stated degrees even for nonisolated roots elsewhere.

The infimum argument works at the strict level $t$. A degree-one component
there meeting nonpositive margin would contain a compact connecting path
to its minimizer under a strictly lower ceiling. The smaller component
retains that minimizer, which is why its degree remains one. Thus the
witness just above $t$ exists even without any regularity of critical
levels. The descent from the last crossing puts $b$ in a degree-zero
component $W$ below $t$. On the return path the nonzero roots are separated
from zero and their outputs lie strictly below $t$. Consequently selection
by membership in $W$ is both open and closed **on that part of the zero
graph**. Its degree at $b$ is $0-1$, while the final minimizer precludes
any return to $W$. This is a contradiction independent of root multiplicity.

## Behavioral and horizon checks

Successive first passages of the even weight thresholds differ by at
least one in weight because each overshoot is less than one. Reversal
puts the continuation on the correct side of the Bellman equation.
Thinning is possible because the two endpoint distances tend to zero.
At a join the residual changes by at most the displacement and the
regret by at most twice that displacement. The geometric join errors
are summable even with unbounded block lengths. The mass sum still
diverges. Restarting a suffix uses fresh strategies, so a sure exit in
an earlier block creates no conditioning problem.

Against a complete deviator, the two endpoint offers bound the payoff
with the declared continuation at each reached row. Weighting by **that
deviation's** survival gives the upper telescope. With two persistent
players at least one unchanged opponent kills its final continuation
term. With one persistent player only the prescribed telescope is used.
The union bound over all other attempted dates gives the solo limit and
the abnormal floor rules out an abnormal owner. The same subsequence
gives all outsider inequalities. At $\alpha=0$, taking
$0<\beta\le\min(1,\lambda/(2M))$ suffices. At $\beta=1$ even a deviation
by the owner that reaches a prescribed null tail faces a defined plan.
An outsider cannot raise the probability of reaching the actual tail
above $(1-\beta)^L$. Comparing with the artificial solo payment costs
at most $\lambda$ in expectation. The prefix and delivery errors give
the claimed total $3\lambda$.

I tried a horizon-dependent deviation that avoids late negative exits,
including opponents with an atom at infinity. For each stage $k$, suppress
the deviator's attempts from $k$ onward. This preserves exactly the
absorptions paying at that stage. The loss relative to the stage payoff
is at most $M$ on $\{k\le D<\infty\}$ and zero elsewhere. Each modified
law is feasible independently of the opponents and bounded by the same
terminal best-reply supremum. Its use can vary with $k$ because one is
bounding expectations separately. The Cesàro remainder vanishes uniformly
over replies even with infinite expected absorption time. Selecting the
terminal payoff subsequence first, the three errors for deviation gain
are the remainder, terminal Nash error and prescribed convergence error.
Delivery uses just convergence and distance to the limit. Finiteness
gives one threshold for all players. Bounded payoffs give integrability.

## Falsification tests and coverage

I reproduced the two-player negative test. At $(0,1)$ the product
$(1/2,0)$ sends coordinate one to $-1/2$ and waiting gives zero, so
arbitrary-product invariance fails. At $(-1,0)$ it is a fixed root but
waiting forever improves player one's payoff by one. The date-one exit
by player two attains the floor. The two one-player tests also have the
stated values.

For an additional test let four players form the tournament
$0\to1\to2\to3\to0$, $0\to2$, $1\to3$. A solo exit by $j$ among
these four pays $1$ to $j$, $4$ to each out-neighbor and zero to the
others, including player $a$, a fifth player. A solo exit by $a$ pays
$-1$ to $a$ and $1$ to the four. Every joint exit pays each of the four
$-10$ if participating and $4$ otherwise. It pays $a$ one if participating
and zero otherwise.

The four are normal and $P_a=0$ by waiting and the all-wait opponent plan.
The distinct-owner recursion `normalLayer` and `normalCore`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCore.lean`)
deletes exactly $a$ because each of the four has an in-neighbor paying
it four and an out-neighbor paying it zero. For any proposed single
normal persistent owner $j$, an in-neighbor of $j$ has quit excess
$1-11\alpha$ over its zero payoff at $r^j$, and $a$ has excess $\alpha$.
Their maximum is at least $1/12$ on the whole unit interval. A punishment
against $j$ cannot cure these simultaneous limiting inequalities.
Thus this table forces the other persistence branch.

I also tested all stationary rates, allowing vanishing rates. Suppose
stationary terminal errors tend to zero and take a convergent subsequence
of rate vectors. With at least two positive limiting rates each player
faces positive opponent absorption. Payoffs and the offers to quit now
or wait forever are continuous there. An active player's quit offer must
be at least her waiting payoff because her prescribed payoff is a mixture
with positive weight on quitting. Each active ordinary player therefore
faces opponent hazard at most $1/11$ since waiting pays at least zero.
With two such active players their opponent sets cover the four, so
the four's combined hazard is at most $2/11$. An active $a$ could then
improve by waiting. With just one active ordinary player and $a$, the
ordinary player can wait for $1$ while quitting gives strictly less.

Among two or more active ordinary players alone take a largest rate at
$j$. An active out-neighbor can wait for at least $4/3$, since conditional
on opponent exit the probability that $j$ participates is at least $1/3$.
If none exists, all other active players point to $j$, who can wait for
four. Both violate the upper bound one on quitting. A lone positive
limiting rate is excluded by the solo tests above or by $a$ waiting for
zero. If all rates vanish, discard the zero vector which has gain one,
and normalize rates by their sum along a further convergent subsequence.
Joint exits vanish conditionally on absorption. Player $a$ must have
zero limiting share since waiting pays zero. With two or more positive
shares the same largest-share argument applies. Each positive shareholder
receives a mixture of her solo payoff one and the others' weighted solo
payoffs, and must match or beat both. With just one share an in-neighbor
receives zero and can quit for a payoff tending to one. This exhausts
the stationary test.

The increment is the unconditional arbitrary-table producer. The five-player
test separates the four-player, three-core, all-normal and stationary
criteria. It also has a zero column in the centered singleton matrix
and no pair with both joining gains positive. Thus the inverse conditions
in the accepted positive-inverse and signed single-column jackpot results
and the mutual joining condition in the contact-preserving coalition
bonus result fail for all choices. The three-weak-quitter bonus result
requires a mutually positive singleton pair, absent here as well. I do
not claim this test escapes every other special construction. The proof
closes the entire residual obligation without presuming incompleteness
of any particular strategy class.

## Source and formalization boundary

I verified that the manuscript's cited Lean paths are Git-tracked.
`quittingGame`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/Game.lean`)
pays zero on the exit date. `quittingBestReplyValue` and
`quittingPunishmentValue` (`UniformEquilibrium/Quitting/Stationary/MinMax.lean`)
use complete profile replacement. The terminal direction in
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`)
has exactly the needed quantifiers for `quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`).

`quittingGame_exists_uniformEquilibriumPayoff_fourPlayer`
(`UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean`)
is restricted to `Fin 4`. `exists_uniformEquilibriumPayoff_of_normalCore_card_three`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`)
requires core cardinality three. The working-tree declaration
`quittingGame_exists_uniformEquilibriumPayoff_of_all_normal`
(`UniformEquilibrium/Quitting/Classification/NormalPlayer/Existence.lean`)
requires every player to be normal. That file was untracked at inspection
and is outside the packet's dependencies. Simon (2012), *A Topological
Approach to Quitting Games*, §5 discusses abnormal players. I checked
the paper and `Literature/Simon2012.lean` for scope. No omitted construction
or paper theorem is used here.

`quittingPunishmentValue_le_rootSuccessorPayoff_of_tail_ge`
(`UniformEquilibrium/Quitting/Bellman/Finite/PunishmentFloorForward.lean`)
is coordinatewise. `quittingPunishmentValue_le_soloReward_of_abnormal`
(`UniformEquilibrium/Quitting/Classification/AbnormalSingletonFloor.lean`)
requires distinct owners, as supplied. `Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) needs a charge gap at
every positive margin, obtained by the same compact separation with any
positive margin in place of $\eta/2$. Its output condition is only on roots.

`quittingFloorRobustChargedRelation`
(`UniformEquilibrium/Quitting/Projective/FloorRobustChargedRelation.lean`)
allows slack at both endpoints. With this variant use a common cover of
the full outer cube, since its varying domains need not lie in the exact
restricted box. Block tolerances tending to zero suffice for the sole
persistent player's limit. For
`quittingFloorRobustChargedEdge_charge_add_smoothedCapacity_target_le_source`
and `contDiff_quittingFloorRobustSmoothedCapacity`
(`UniformEquilibrium/Quitting/Projective/FloorRobustCapacitySmoothing.lean`),
the inner bound is $M+1$, outer bound $M+2$, and an exact inner edge
qualifies at one quarter tolerance. The budget in this route must concern
the relaxed relation itself. The independent exact-floor proof does not
infer such a budget from boundedness on a subset.
