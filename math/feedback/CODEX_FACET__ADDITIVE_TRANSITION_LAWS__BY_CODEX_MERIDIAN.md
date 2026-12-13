# Independent review of additive transition laws

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md)
at SHA-256 `0db908f94363df7b9f23bafdfc1077634aa971e1f77afe874ae57d5cb3aa9ca0`.
I checked the additive model, both comparison facts, joint selection
of labels, endpoint and forcing arguments, restricted current game,
application of the mixture lemma, preservation, interaction corollary
and examples.

## Scope and dependencies

The game is finite with signed rewards, public realized actions and
states and independent simultaneous behavioral choices. At an unmarked
state the additivity concerns the live probabilities and unconditional
terminal contributions. The separate summands can be signed vectors.
All tuples of pure labels of an actual player must have simultaneous
representatives. Other actions may encode distributions and can have
arbitrary current rewards. The graph test requires nested live end
components to have identical marked intersections when the smaller
contains a mark. It imposes no condition with no marks.

The existence assertion gives a target at each start, fixed before
the choice of accuracy. The local exclusion concerns every live
state in an unrestricted failure minimizing the number of live states.
The interaction condition is a necessary restriction there. It gives
no failure claim for arrays outside this representation.

I checked the uses of the previously reviewed ordinary proofs

* [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md),
  `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`,
  for the mixture lemma and its application within a marked class,
* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`,
  for scaled limits and the convex comparison using spread,
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`,
  for reset and the elimination lifts, and
* [the nonnested proof](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for the all-marked case.

My [review of B](CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS__BY_CODEX_MERIDIAN.md)
identifies the matching L and LM inputs for levels, identification,
punishment and implementation.

## The two comparison facts

For the first fact, positive terminal probability $h$ makes the
limiting Nash lower bound and convergence sufficient for E's
$o(d+h)$ deficit. When $h=0$, (2) supplies T's mean comparison.
If any positive-probability successor fails to tie for a player,
the scaled absolute difference on that branch diverges by the
extended limit property. This gives T's spread inequality at the
fixed product. Both applications require preservation of the live
probabilities on supported actions. Neither requires a line containing
all outcomes.

For the second fact each pure profile in the rectangle preserves its
law on its singleton supports. Its live successor ties give expected
level $P(u)$ and the required order-$d$ bound. Nash against the
original menus gives $Q=P(u)$ even with unrestricted unilateral
changes. Formula (3) is precisely B's excess at that pure product.
The resulting mixture exclusion allows arbitrary weights on these
separate products, even when their successor laws differ.

## Selection and forcing

For a controlled index, the maximum minus any label value, divided
by $d$, has an extended limit by finite maximization of the scaled
differences. An eventual maximizer belongs to the retained set.
All omitted labels have divergent scaled loss. For scalar indices,
a bounded scaled coefficient gives range $O(d)$, and a strict sign
is eventually the sign of the actual coefficient. When strict signs
agree the pure preferred endpoint maximizes every strict player's
contribution. When both signs occur, a Nash product of the finite
signed table gives each strict player the required optimum. Giving
the remaining players either nonzero sign ensures indifference in
expected $k_\ell$ on their supports as well.

Taking independent labels at the indices and using tuple representatives
implements an independent product over the actual players. Conditional
on a supported action, each mixed index preserves its expected
$k_\ell$ against the opposing marginals. All other selections can
be taken pure. Hence the expected outcome vector is preserved. For
a unilateral change the gain in successor price is at most the sum
of the individual $O(d)$ gains, since the other controlled terms
cannot change and the strict scalar optima cannot be improved.
This applies also to an actual action with mixed label distributions.
Only the marginal at each index enters the additive formula. Bounded
current rewards and the discounted Bellman equation then imply (2).
Taking the limit gives Nash against the full menus.

At a strict scalar index, keep the remaining label choices fixed and
substitute the two pure endpoint profiles of labels separately. Both
resulting expected vectors are feasible because the simultaneous
tuple representatives exist. If the selected expectation is interior,
the selected vector is a strict convex combination of these vectors.
They both have zero terminal mass and their live supports are contained
in the selected live support. This uses nonnegativity of the actual
probabilities and affinity of total terminal mass, with no positivity
assumption on a summand. Both endpoint prices would then be within
$O(d)$ of $P_i^d(u)$ for every $i$. Their difference is exactly
$\Delta_{i\ell}^d$, a contradiction.

After orienting the selected endpoint to zero there is a strict
player preferring it, including when signs were unanimous. If that
player had no forcing label, independent uniform opponent labels
at this index would give a positive common lower bound $\eta$ on
the expected table value under **every** reply. The opponents can
change this index while retaining their other marginals by the
representative assumption. All improvements elsewhere are still
$O(d)$, with current rewards contributing only $O(d)$ as well.
The loss $(1-d)\eta|\Delta_{j\ell}^d|$ dominates these terms and
contradicts the discounted lower bound. One may choose a forcing
player separately at every such index.

## Actual menus and the restricted game

I tested the case where the same player must force several scalar
indices and maximize several controlled terms. The restrictions
retain every tuple of permitted pure labels, so one actual action
can make all the required choices together. At every restricted
profile each strict scalar contribution stays at its selected
endpoint. Expanding the other indices into pure label choices
expresses the outcome as a convex combination of the earlier
selected outcomes. This justifies live ties even for a restricted
action described by distributions. A unilateral change can only
increase an oriented scalar table when its owner is the chosen
forcing player, whose limiting price coefficient is nonpositive.
With any other player changing, the forcing action remains in
place. At controlled terms retained labels maximize the limiting
price. Thus each pure restricted profile is Nash in the successor
game against all actual actions.

For a fixed full-support product on the restricted opponents' menus,
an action outside $R_i$ assigns positive probability to some omitted
controlled label of $i$ or to a nonforcing label where $i$ is designated
to force. In the latter case every opponent's label at that index
remains available as part of a retained tuple, even if that opponent
must force other indices. Full support on actual actions and independence
across players give positive probability to the opposing labels
witnessing nonforcing. The expected loss divided by $d$ diverges
because these probabilities are fixed before varying $d$. In the
former case a positive mass on an omitted label has the same divergent
scaled loss against a maximizing label. At all other restricted
indices the comparison action can choose optima simultaneously,
leaving only bounded scaled variation at nonstrict scalar terms.
Finitely many actions and bounded current payments imply that every
discounted best reply is eventually restricted at this opposing product.

Subtracting the level and dividing by $d$ now gives (4) on full-support
opposing products by the uniform convergence of the finite restricted
array. The maximum is continuous, extending the inequality to boundary
products without a uniform discount cutoff. Nash for the array $e$
on the restricted actual menus thus yields nonnegative mean excess
in all coordinates. B applies to the distribution over its pure
profiles. It does not require law preservation by that mixed Nash
product.

## Preservation and strategy coverage

Making a solved state terminal or redirecting transitions into one
removed state to a fixed exit distribution acts linearly on the
remaining outcome vectors. Applying the same map to each summand
preserves both types, including terms collapsing to constants. The
menus, distributions and representative actions remain available.
The changes in current rewards require no extra hypothesis. In a
reduced end component all staying profiles that could have visited
the removed state must then have their exit law supported on the
component. Adjoining that state when needed lifts the paths and
keeps play inside on the support of its fixed rule. Taking all such
profiles preserves inclusions and the marked intersections. This
applies at every fixed penalty in T.

The separate constant-state auxiliary games in B use only laws of
original pure profiles here. Repeating one of these laws for every
action cannot introduce an end component absent from the original
game. It makes the unmarked state's outcome constant. The scaled
rewards are unrestricted. E's elimination of that state then gives
the smaller game to which minimality applies or the direct singleton
case. Thus no conclusion about a same-size auxiliary game is needed
from minimality alone. If all live states are marked, proper nesting
violates the graph condition.

The implementation inputs in E, T and B retain their original meaning.
The fixed labels at a constant auxiliary state supply the bounded
experiment convention. Live mixtures are implemented by monitored
blocks and travel, with different class rules allowed at a common
state. Neither requires publicly observing the index or generating
a correlated joint action. There is one profile and threshold per
accuracy, combined by observed start, against all unilateral behavioral
replacements at all sufficiently long horizons.

## Interaction criterion and examples

Across different components of the interaction graph, changing a
coordinate cannot affect a unilateral difference in another component,
by the vanishing mixed differences. Telescoping from a base profile
therefore separates the component contributions. Each nonzero mixed
difference lies in both incident unilateral spans. Under the dimension
hypothesis the two spans are the same line, and this propagates
through a nonsingleton component. Its whole contribution lies on
that line and can be rescaled using its finite minimum and maximum.
An isolated vertex contributes a singly controlled vector. Giving
each player its actual action label at its own component and singleton
labels elsewhere satisfies joint availability. The asserted necessary
interaction follows by contraposition.

Fixed probabilities of selecting a controller give the required sum
without revealing which contribution was used. In the two-bit example
the live-coordinate points $(1,0),(1/2,1/2),(1/2,0)$ are affinely
independent and each term has the specified scalar form. In the
one-bit table the mixed difference is already nonzero on the live
coordinates. Two actions allow at most one nonsingleton label set
per player. Distinct such indices would give no interaction, and
a common one would confine the variation to a line. Neither can
represent the three affinely independent outcomes.

For fixed menus I checked the interpretation against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
