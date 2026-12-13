# Independent review of uniform equilibrium with two successors

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md)
at SHA-256 `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`.
I checked the mixture lemma, scaled Bellman comparison, choice and
transfer of auxiliary experiments, recovery of a common price, weighting
of the stationary means, tied case, minimality arguments and examples.

## Scope and dependencies

The game is finite with signed payments, public realized states and
actions, and independent simultaneous behavioral randomization.
The sufficient class requires collinear outcome vectors or single
control of the successor law at each unmarked live state, and equality
of the marked intersections for nested live end components whenever
the smaller one meets the marks. It includes the case of at most
two successors **over all profiles at each state** with no marks.
There is no condition on the shape of the current payoff tables.
Binary support at each individual profile alone does not establish
the hypotheses when their union contains more states.

In the unrestricted minimum by live state count the mixture exclusion
holds for finite lists satisfying conditions 1–3. This excludes every
all-live state with (8), regardless of its number of successors.
Combining with T excludes affine dimension at most one. Neither the
mixture exclusion nor this last deduction requires a minimum number
of live triples.

I checked uses of the following previously reviewed ordinary arguments.

* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`,
  through the local theorem, for all line cases preceding (8).
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`,
  for reset and the finite and live lifts from the trip game.
* [The controlled-state proof](../notes/CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md),
  `da6eca3a79102f0a461012d4512d388fa1d66846fc9427e18cfc26930b1be3c3`,
  for single control with arbitrary current incentives.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for levels, identification, punishment, finite tests and live data.
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for the all-marked case.

## Auxiliary levels

For any fixed product in the lemma, condition 3 and the scaled
semialgebraic limits make $c(q)$ finite and give
$\mathbb E_{\nu_q}P=p$. Condition 2 and the limiting Bellman equation
give $Q(u,q)=p$. The unscaled auxiliary operator at $P^d$ has the
original output away from $u$. At $u$ all actions give the same
payment and successor law, and (1) gives
$$
       d c(q)+(1-d)\mathbb E_{\nu_q}P^d=P^d(u)+o(d).
$$
The error can be taken uniformly over the finite coordinates and
states.

At the stated $D$, the scaled operator is the old auxiliary operator
at weight $d$ multiplied by $\rho$ plus $(1-\rho)P$. The minmax
commutes with this positive scalar and statewise translation.
In particular the residual at $P^d$, divided by $D$, is bounded by
$$
      \alpha\,o(1)+(1-\alpha)\|P^d-P\|_\infty.
$$
Here $\rho d/D=\alpha$ and $(1-\rho)/D=1-\alpha$. Contraction by
$1-D$ bounds the fixed point error by that expression. As $d$ goes
to zero at fixed $\alpha>0$, $D$ also goes to zero, proving (4).
There is no requirement that $P^d-P$ be of order $d$. The later
choice of small tolerances relative to $\alpha$ is made after
this level equality has been established.

## Choice of experiments and public histories

An arbitrary auxiliary prescription at $u$ could use its public
action labels to coordinate subsequent play. Replacing those labels
by a fixed one without controlling the choice of prescription would
not justify transfer. The construction here obtains the required
choice directly from E. In the auxiliary game a fixed pure profile
at $u$ is Nash at every discount and preserves all branch laws.
If $\nu_q(u)=1$ then $c(q)=p$ and the constant-state singleton
itself supplies live data. Otherwise the trip exits $u$ geometrically
to a retained live state. E applies with this fixed pure profile and
the strictly smaller trip game has solutions by minimality. Applying
the dichotomy to that smaller game supplies either the bounded trees
with the required convention via E, or live data in the auxiliary
game via E's other lift.

In the bounded case, on each supported move at $u$ feed the same
fixed profile into the simulated history. Conditional on any original
history and any supported own action the next-state law is $\nu_q$.
Consequently the expected continuation bound agrees with the bound
for that fixed auxiliary profile, even if opponents' realized labels
are correlated with the next state. Under prescription the simulated
law is exact. A first unsupported action is evaluated at actual
successor levels before conditioning on the simultaneous opposing
choices. Its expected payment is at most $p_i$. Auxiliary best
remaining payments dominate the auxiliary levels by backward induction
at every history, including unreached histories. Equation (4) therefore
justifies this comparison.

Induction through the tree works after every extra original history
because the prescribed continuations only use the simulated history.
A deviator may use the extra labels or the trip duration. The bound
still holds conditionally. No extra draw or observation of private
mixes is used. Failure and terminal payments agree in the two games.
Thus vanishing prescribed failure and regret would give an original
solution through LM and L. This rules out the first alternative at
even one fixed $\alpha$.

## Recovering and combining live data

Choose auxiliary live data at $\epsilon_\alpha=o(\alpha)$ for each
fixed product. Replacing all its auxiliary prescriptions at $u$ by
$q$ preserves the actual transition kernels, connectivity, stationary
classes and state frequencies. All original $Q$ bounds are preserved
by (4) off $u$ and equality to $p$ at $u$. Consequently (5) holds
also at states used only for travel.

Write $\bar P_\alpha=\int P\,d\mu_\alpha$ and
$\bar h_\alpha=\int h^q\,d\mu_\alpha$. Then
$\bar P_\alpha\le w^\alpha+\epsilon_\alpha\mathbf1$ and the
auxiliary mixture mean is
$(1-\alpha)\bar P_\alpha+\alpha\bar h_\alpha$. Solving for
$\bar h_\alpha$ gives the lower bound
$w^\alpha-(2-\alpha)\epsilon_\alpha\mathbf1/\alpha$.
The change at $u$ in the actual mean is exactly $f_\alpha e(q)$.
This proves (6).

If some subsequence had $f_\alpha\to0$, all original $Q$ bounds
would be at most the **actual** mean plus vanishing slack. This
mean is bounded by the original rewards and is itself the required
class mixture. LM would solve a live start after taking a fixed set
and convergent target subsequence. Thus the chosen frequencies are
eventually bounded below and $u$ is present. The statewise deficits
$w^\alpha+\epsilon_\alpha\mathbf1-P(s)$ are nonnegative. Their
average is at most $2\epsilon_\alpha\mathbf1+O(\alpha)\mathbf1$
by the auxiliary mean identity and boundedness for fixed $q$.
The contribution at $u$ alone then gives (7). This step forces
a common price across the auxiliary games.

For a finite list use the same sequence of $\alpha$ and discard
zero desired weights. All live sets eventually contain $u$, so
their union is strongly connected by the union of allowed products.
Each class keeps its own stationary choice. LM permits different
products at the same state in different classes and for travel.
For $R_\alpha=\sum_l\lambda_l/f_{l,\alpha}$, the new weights satisfy
$z_j^\alpha f_{j,\alpha}=\lambda_j/R_\alpha$. Therefore the gain term
in the weighted lower bound is exactly $\sum_j\lambda_j e(q^j)/R_\alpha$.
If this vector is nonnegative, the actual class mixture mean dominates
$p-o(1)\mathbf1$ while all selected $Q$ are at most $p+o(1)\mathbf1$.
One-sided control suffices. Use the actual mean as target and pass to
a fixed live set and convergent subsequence. LM implements the mixture
by long blocks with travel and empirical monitoring. The construction
never prescribes the weighted average of different joint laws as a
correlated action.

## Tied successors and minimality

With (8) and only live successors, every pure profile satisfies the
three conditions. In particular every unilateral change still leads
to states of vector $p$. The scaled arrays in the proof of (9) have
independent-opponent minmax zero at every discount, since subtracting
the level and scaling commute with the minmax. Uniform convergence
on the finite arrays gives minmax zero in $e$. Any Nash product of
this game earns at least zero coordinatewise. Its distribution on
**separate pure profiles** contradicts the mixture restriction even
if the mixed product fails the supported-law equality. This closes
the tied case in T without requiring its earlier common $k_*$ test.

Within the marked class a solved state can be made terminal at its
fixed solution. The resulting linear map on outcomes preserves
collinearity, and single control and the graph test persist. Reset
after the hit gives the usual uniform bounds on the remaining totals.
There is therefore no solved live state in a least failure within
this class.

For each earlier reduction of an unmarked state the endpoint law
after entering it is fixed for that construction. The resulting
linear map on the remaining outcome vectors preserves collinearity.
The full successor law at a controlled state is still determined by
the same player. A reduced end component lifts by adjoining the
removed state when any staying profile can enter it. In that case
the fixed rule exits into the component almost surely and its support
stays inside the enlargement. Taking all staying profiles makes
inclusion monotone and leaves the marked intersection unchanged.
This applies also to each fixed-penalty game in T. Arbitrary changes
of current rewards are permitted. Thus the earlier local reductions
can be run within the class up to the tied case.

For the final contradiction the auxiliary games only need to use
a **pure** profile at the unmarked state. Replicating its law for all
profiles cannot create a new end component, since any internal edge
there already occurs under that original profile. The reward scaling
changes no transition.
The same-size auxiliary game therefore lies in the class, and its
constant-state elimination gives a smaller game in the class or
the direct singleton. This avoids an appeal to minimality for a
same-size game. If every state was marked, any proper nesting would
violate the graph test, so the nonnested theorem handles that case.

## Checks and strategic interpretation

In T's last table the row and column indifference equations give
probabilities of playing one of $1/3$ and $2/3$ respectively and
both expected payments zero. The $11$ probability is $2/9$, which
cannot be preserved by all supported unilateral changes at a product
with that probability. The four pure profiles have no such problem.
For frequencies $1/2,1/4$ and equal desired visit weights the block
weights are $1/3,2/3$, giving each rule visit mass $1/6$.

The conclusion fixes the target before accuracy and uses one profile
and threshold per accuracy against every unilateral behavioral
replacement at every sufficiently long horizon. The start is public,
so finitely many implementations can be combined. For fixed menus I
checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
