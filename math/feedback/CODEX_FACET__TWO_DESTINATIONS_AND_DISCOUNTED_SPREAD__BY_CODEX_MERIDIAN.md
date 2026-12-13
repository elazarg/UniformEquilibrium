# Independent review of two destinations and discounted spread

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md)
at SHA-256 `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`.
I checked the spread reduction, local theorem, endpoint selection,
additional restriction, existence theorem including the stronger
array test, preservation under each reduction and all three examples.

## Scope and dependencies

The model is finite with signed payments, public states and realized
actions, independent simultaneous behavioral choices and perpetual
terminal rewards. The line condition concerns the vector of individual
live probabilities and **unconditional** terminal contributions. In
a failure with the fewest live states such a state must have nonconstant
outcomes, no terminal branch and $O(d)$ differences of each player's
discounted levels to every possible successor. In the remaining tied
case the two finite requirements cannot have a common $k_*$. The
proof gives a sufficient class for existence under the stated graph
condition on marks. It leaves open arbitrary tied line states failing
the selection test.

I checked the uses of these previously reviewed ordinary proofs.

* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`,
  for reset, discounted comparison for trips, experiment lifting
  and the change of time.
* [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md),
  `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`,
  for penalty limits and balanced occupation measures.
* [The controlled-state proof](../notes/CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md),
  `da6eca3a79102f0a461012d4512d388fa1d66846fc9427e18cfc26930b1be3c3`,
  for E's exact inputs and the single-controller case.
* [Player discounts](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md),
  `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`,
  for extended limits of the scaled semialgebraic differences.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for levels, identification, punishment and the implementation
  dichotomy.
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for the case where all live states are marked.

## Convex subsolution and redirection

A positive scaled absolute spread forces $\nu(u)<1$ in (5).
Conditioning on departure divides both the mean difference and
absolute spread by $1-\nu(u)$. Thus the adjusted $C$ is finite and
$\mathbb E_\pi P\ge P(u)$. For coordinates other than $j$, the
positive correction offsets the discounted mean deficit by (4).

For $j$ the two slopes of $f$ are $1-\delta$ and $1+\delta$.
The function is increasing and convex, with
$0\le x-f(x)\le2M\delta$ throughout the original payoff interval.
For a reply attaining the original lower bound against an arbitrary
opposing product, first replace $g_j$ by $f(g_j)$ for a lower
bound. Jensen applies jointly to the discount weights and the
action-transition law. Monotonicity then gives the transformed
subsolution. True terminal prices weakly improve it. In particular
the bound on $f$ is needed only for original rewards and levels.

The change due to redirection per unit of redirected mass is
$$
 -dK+(1-d)\big(\mathbb E_\pi P_j^d-P_j^d(u)
                +\delta\mathbb E_\pi|P_j^d-P_j^d(u)|\big).
$$
The constant offset of $f$ cancels. Even when the mean difference
is zero or slightly negative, (4)–(5) make this nonnegative for
fixed $K,\delta$ and all sufficiently small $d$. This verifies
the subsolution for the reduced discount operator against every
product. Contraction and monotonicity allow passage first in $d$,
then in $\delta$ at fixed $K$. The use of unbounded $K$ later
requires no uniform discount cutoff.

For a reduced finite experiment, the continuation bounds $v(y)$ at
each retained history and realized profile dominate $\bar P(y)$.
On a visit to $u$ the price $F=\mathbb E_\pi v$ obeys
$$
          \nu(u)F+(1-\nu(u))\mathbb E_\pi v=F.
$$
All supported choices preserve this identity by (L) and zero
terminal mass. Unsupported moves stopped at original levels earn
at most the acting coordinate of $\mathbb E_\nu P\le\mathbb E_\pi P$,
and timeout at $u$ pays $P(u)\le F$. The bounds remain valid after
every extra observed history even though a direct arrival and a
redirected arrival are merged by the reduced prescription. Prescribed
departures have the indicated law and geometric tail. Thus E's
finite induction applies, with timeouts chosen separately at each
tree and repricing errors vanishing for fixed $K$.

In the other alternative $K\alpha_K$ is bounded by the uniform
upper bound on the original reward and the lower bound from reduced
levels. It may stay positive. Carathéodory reduction preserves original
means, redirected probability and reduced balance. Each atom of
positive limiting weight then has zero probability of visiting $u$.
Original balance follows. Passing to the limit in the bounded original
means gives $w'\ge w$ because the negative correction can only lower
the reduced mean. At an extreme point of the balanced probability
polytope with $k$ occupied states, all positive pairs stay on those
states and the balance equations have rank at most $k-1$. Normalization
therefore permits at most $k$ positive pairs, one per state. Extremality
also excludes a split across recurrent classes. This gives the required
mixture of stationary class means.

Original $Q$ is bounded by reduced $\bar Q$ even on pure deviations
because the redirected price dominates $P(u)$ in expectation. When
an allowed travel product can enter $u$, all of $\pi$ is supported
on the reduced live set. Adding $q$ at $u$ restores all corresponding
paths and respects the same tolerance. If none can enter, the limiting
atoms already avoid $u$. This retains connectivity even for paths
with zero limiting stationary weight.

## The line and the forcing action

For bounded $\Delta_i^d/d$ the entire successor-price range is $O(d)$
for that player. The discounted equation and bounded current payments
give (4) for every product in this coordinate. If all slopes are
bounded on this scale, all products tie in $A^0$. A pure profile
with terminal probability suffices for E by (3). Otherwise any
violation of (2) gives divergent absolute spread on a pure profile
reaching that successor, by existence of the extended limits.

For unbounded slopes the auxiliary signed game gives each strict
player a best reply at successor prices for all sufficiently small
$d$. Current rewards change the comparison by at most $2Md$.
Supported actions preserve expected $k$ by indifference in the signed
game. This gives (L) and Nash at $A^0$, since each nonzero limiting
slope has the prescribed sign. If neither direct elimination nor the
spread argument applies, every successor of the product ties with
$u$ in every coordinate. An interior $k(q)$ would force zero
terminal probability at both endpoints by nonnegativity and put
the union of their live supports in this tied set. Then every slope
would be $O(d)$, contrary to strictness.

Orient the selected endpoint at zero. There is a strict player
preferring zero, including in the unanimous case by the stipulated
choice of pure endpoint. If no action forced zero, uniform opposing
play would give a common positive lower bound on $k$ for each action
of this player. The resulting upper bound in the discounted equation
contradicts the endpoint ties because $\Delta_j^d/d\to-\infty$.
For any **fixed** full-support opposing product every nonforcing
action similarly loses by more than any bounded current difference
at sufficiently small $d$. This gives the current floor $l_j$ on the
forcing menu and extends by continuity to arbitrary opposing products.
For the other players all actions face the same successor comparison
when $j$ is restricted, giving their floors by the unrestricted
discounted equation. Nash in the restricted current game thus supplies
(3) at zero terminal hazard. In $A^0$ the forcing player maximizes
since its limiting slope is nonpositive, and the others always face
the same outcome. This verifies E's remaining conditions. Constant
outcomes already pass E's original rule selection.

## Separate laws for play and occupation

In the all-live tied case, subtracting the common endpoint term and
dividing by $d$ gives the arrays converging uniformly to $U$. The
minimum over independent opponents of the row maximum is Lipschitz
for the uniform norm. Hence (6) and the floor inequalities give (7).
The common expected $k$ yields the same successor law $\nu$ for
$q$ and $\lambda$. If $\nu(u)=1$, each positive atom of $\lambda$
keeps play there. Subtracting the self-continuation in (7) gives a
mean at least $p$, implementable by the pure stationary singleton
means.

Otherwise use $\nu$ and the $\lambda$-average current reward in the
reduced comparison. Telescoping needs only the expected current
reward conditional on visiting $u$ and the next-state law. The
geometric tail bounds the accumulated error by $o(d)$ and gives
the second moment for the expansion at $C_*d$. The coefficient
difference involves $(C_*-L)(P(Y)-P^d(Y))$ in expectation and tends
to zero. The $o(d)$ deficit becomes $o(1)$ by contraction. For finite
experiments the product $q$ implements the transition law and
preserves it on support. Current payments during this bounded prefix
need not match the auxiliary averages.

For live data, each positive atom of $\lambda$ stays in the enlarged
live set whenever a trip visits $u$, since its mixture law $\nu$
does so. All unilateral successor levels there equal $p$. The product
$q$ supplies the connecting edges. Split expected visits at $u$
among the pure profiles with weights $\lambda$. The resulting counts
balance since their aggregate outflow uses $\nu$ and the initial
and endpoint laws coincide in each reduced class. Pooling before
normalizing by expected duration gives a balanced distribution with
reward $\mathbb E G/\mathbb E L$. Decomposition into stationary
classes uses the same rank argument as above. No correlated action
is prescribed in the original game.

The conditional duration bound in (8) gives
$\mathbb E[C_*-L\mid s,a,Y]\ge0$. Since the endpoint level is at
most $w+\epsilon\mathbf1$ on these classes, E's calculation yields
$w'\ge w-2C_*\epsilon\mathbf1$. The original products are consequently
admissible at the actual mixture mean with vanishing tolerance.
This verifies both uses of the common law without requiring a
single distribution to meet both requirements.

## Preservation and checks

For current payoffs $h_i(a_{-i})+\theta_i^0 k(a)$, each player's
comparisons in $U$ have the sign of $\theta_i+\theta_i^0$. The signed
game enforces support indifference in $k$ even when that sum is zero.
Its Nash product is also Nash for $U$, so its own law supplies both
requirements for every parameter.

Making a solved state terminal drops its live coordinate and adds
that coordinate times a fixed vector to terminal contributions.
The price-independent transition on redirecting into a single
eliminated state similarly applies a linear map to outcomes.
Single control, constant outcomes and existing terminal branches
persist. For a trip beginning with a retained action the first
stage reward has coefficient $1/C_*$. Direct endpoint corrections
are linear in the live probabilities and terminal contributions.
All further terms conditional on entering $u$ have coefficients fixed
independently of the retained profile. Thus on a line each new
reward is a positive multiple of the old one plus a constant and
a multiple of $k$. The new adjusted game at arbitrary $\theta$ is
obtained from an old adjusted game by positive scaling and additive
constants, preserving the two requirements. Collapse to a constant
is allowed.

A reduced live end component lifts by adjoining $u$ whenever any
staying retained profile could enter it. Its exit distribution is
then supported on that component, and the support of the actual
product at $u$ stays in the enlargement. Using all staying profiles
ensures inclusion is preserved. The marked intersections are unchanged
because $u$ was unmarked. Hence the graph condition persists. This
justifies minimality within the stated class at every fixed penalty
and the use of the nonnested theorem when every state is marked.

In the first example the fair matching-pennies product fails (L)
at zero continuation prices. Marking $t$ alone respects the nested
pair and the terminal branch at $s$ gives the new test. In the second,
the two bit changes increase $k$ by $3/5$ and $2/5$ respectively,
so preservation on support requires purity. The proposed three
masses give equal match and mismatch weights and mean $k=2/5$.
In the last example the two upper envelopes attain zero at $2/3$
and $1/3$. The combined reward is $-1$ away from $11$, while
$g_1(11)<0$. Hence the floor distribution needs probability strictly
between zero and one on $11$. At any product with this probability
some player mixes against positive probability of the opposing bit
one, violating preservation. Eventual zero payments still solve
that example.

The conclusion fixes targets before accuracy, with a common
profile and horizon bound per accuracy after conditioning on the
initial state. The comparisons cover all unilateral behavioral
replacements. For fixed menus I checked
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is ordinary mathematics without a Lean verification or menu-padding
claim.
