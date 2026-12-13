# Adversarial review of additive transition laws

**Verdict.** I found no unresolved mathematical objection in the
21,325-byte [manuscript](../notes/CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md)
at SHA-256

```text
0db908f94363df7b9f23bafdfc1077634aa971e1f77afe874ae57d5cb3aa9ca0
```

I checked the local exclusion in a smallest failure, existence
under the additive decomposition and the marked-set condition,
the sufficient interaction test, and the three examples. The
representative requirement covers every tuple of pure labels
of an actual player. It is used in more than one part of the
proof. Correlations among that player's indices are permitted.
The result does not assume that a realized index is observed.

I checked the fixed-menu target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
It requires fixed targets before tolerance, with one profile
and threshold per tolerance covering all longer horizons and
unilateral behavioral replacements. This review concerns
ordinary mathematics. I ran no Lean or Lake checks.

I checked the uses of the following previously reviewed versions.

* [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md),
  SHA-256 `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`
* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  SHA-256 `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

## Can changing several indices together defeat the comparison?

For an actual product $p$, the label marginal at index $\ell$
for player $i$ is $\sum_{a_i}p_i(a_i)\tau_{i\ell}(a_i)$.
Expanding the expectation of a single term of (1) gives the
product of these marginals across players by independence.
The same expansion holds after any unilateral change of the
whole action. There are no products of terms from two indices.
Thus correlations within one player's label tuple cannot
increase the sum beyond the sum of the individual upper bounds.
This reasoning makes no separability assumption on $g$.

Conversely every selected product of label choices is
implemented by sampling a tuple for each player independently
and using its actual representative. Distinct pure tuples
cannot share a representative, since the specified point
masses would conflict. At the mixed scalar indices every
supported label gives the same expected $k_\ell$ against
the opposing marginals by the signed Nash condition. This
holds also for a player assigned an arbitrary sign. At
the other indices the selected labels are pure. A supported
whole action therefore preserves the entire expected outcome
vector, including individual live probabilities.

For a singly controlled index the scaled gap from the maximum
is the maximum of finitely many scaled differences with
extended limits. At least one label has bounded gap by taking
a maximizing subsequence. Every omitted label loses an
unbounded multiple of $d$. At strict scalar indices the
chosen action maximizes the relevant signed contribution
for all small $d$. At nonstrict ones its loss is $O(d)$.
Terms controlled solely by someone else are unchanged.
Thus even a linked change of many labels improves expected
successor price by at most $O(d)$. Bounded current rewards
cost only $O(d)$ more. The discounted minmax is bounded
above by the best response to these particular opponents,
giving (2). At the limit there is no profitable change.

This verifies the first comparison fact. A positive terminal
mass absorbs the vanishing discounted deficit in E's criterion.
With zero terminal mass an untied successor of positive fixed
probability gives divergent scaled absolute spread by
semialgebraicity, so T applies even if the signed changes
cancel in expectation. Neither application assumes the full
outcome table lies on one line.

## Strict scalar indices

I tried allowing signed or individually infeasible $Y_\ell$
to hide a terminal branch at an endpoint. Holding all other
selections fixed and replacing one index by either pure
endpoint gives two actual expected outcome vectors by joint
availability. The selected vector at an interior average is
a strict convex combination of these. Each live probability
is nonnegative in both actual vectors and terminal mass is
one minus the sum of live probabilities. Thus zero mass
on terminals and on each untied successor passes to both
endpoints. Their expected prices then differ by $O(d)$
for each player, contrary to a strict slope. This reasoning
uses positivity only for actual outcome vectors.

After orientation there is a strict player preferring zero.
With opposite signs one such player exists at either endpoint.
With a common sign the selected endpoint is the preferred
one. In the absence of a forcing label for that player, the
uniform opposing marginals at this index give every label
expected $k_\ell$ at least some fixed $\eta>0$. The other
opposing marginals can be left unchanged using representatives.
This matters even for other indices whose coefficients need
not be small. Relative to the old selection the new index
loses at least $\eta|\Delta_{j\ell}^d|$, and all other indices
together can gain at most $O(d)$. The old successor payment
is $P_j^d(u)+O(d)$ because every successor used there ties.
The new discounted best payoff would be strictly below the
level against one genuine opposing product, a contradiction.

## Full support in the restricted actual game

The retained menus can be imposed simultaneously even when
the same player must force several endpoints. Each restricted
tuple has an actual representative. Any restricted pure
profile fixes the strict scalar contributions at the chosen
endpoints. Expanding the other terms in the pure choices
retained above expresses its outcome as a convex combination
of selected outcomes. This preserves absence of terminal
and untied mass. For a change leaving the rectangle, only
the designated forcing player can move a strict endpoint,
and that player's limiting coefficient is nonpositive.
A retained controlling label is optimal at the limit and
all nonstrict scalar coefficients vanish there. Thus each
restricted pure profile is Nash at successor levels even
against unrestricted changes.

I tried an action violating several restrictions with very
small masses on forbidden labels. For any fixed full-support
product of restricted opponents, at each index forced by
the acting player every opposing label profile still has
positive probability. Other restrictions can be fulfilled
at the same time by the representatives. Consequently
positive probability on any nonforcing label creates a
fixed positive expected $k_\ell$. Its loss divided by $d$
diverges. A positive mass on an omitted controlling label
has the same effect. One restricted representative can use
all the maximizing controlling labels and all the forcing
labels at once. Gains at the other indices cannot offset
a divergent scaled loss, nor can bounded current payoffs.
Finiteness gives a common small-discount cutoff for this
fixed opposing product. Taking the limit first and extending
the finite maximum by continuity then proves (4) on the
boundary. No uniform cutoff near boundary products is used.

The restricted Nash product for $e$ therefore supplies a
distribution with nonnegative mean in every coordinate.
B uses the separate actual pure profiles as inputs. Each
has unchanged law within its singleton supports, $Q=P(u)$
by unrestricted Nash and the tied successors, and the
required discounted comparison within $O(d)$. B's excess
is exactly (3). Its implementation uses a separate fixed
auxiliary rule for each input and inverse-frequency weights
on stationary class mixtures. It does not require that the
mixed Nash product preserve the successor law, or that a
controller or index be publicly drawn. E's bounded stop
comparison and B's live implementation still concern all
behavioral replacements of actual players.

## Induction and the intrinsic test

Turning a solved state terminal replaces its probability
coordinate by its contribution to the terminal expectation.
The fixed-law redirections in E and T also act linearly
on the recorded outcome vector. Applying this map to every
summand preserves the label data. A scalar term whose
direction vanishes is harmless. Rewards are unrestricted.
A reduced live end component lifts by adjoining the removed
state if any staying profile can enter it. In that case
the fixed exit law stays in the component, all supported
intermediate profiles stay in its enlargement and every
edge lifts. Taking all staying profiles preserves inclusion
and the unmarked enlargement leaves marked intersections
unchanged. B's constant-law game at a pure input can use
only the edges of that old pure profile at the selected
state, so it creates no new live end component. Its reduction
is again in the class. The all-marked case forbids proper
nesting exactly as required by the nonnested theorem.

A mixed second difference belongs to both players' unilateral
spans because it is a difference of unilateral differences
in either order. Thus along every interaction edge the
assumed one-dimensional spans coincide. Vanishing cross
differences let one change each outside coordinate in turn
without affecting a given unilateral difference. Telescoping
therefore gives an additive decomposition by components.
A nonsingleton component has nonzero scalar range because
it contains an interaction edge. Normalizing its two extrema
is legitimate. A singleton permits an arbitrary vector
term. Each player needs the actual menu only at its own
component, so joint availability holds. The contrapositive
gives the stated interacting player of dimension at least two.

## Examples

Fixed weighted sums of singly controlled kernels require no
signal revealing which term contributed to the next state.
In the two-bit example the live coordinates include
$(1,0),(1/2,1/2),(1/2,0)$, with difference determinant
$1/4$. Both players can change both entries and one mark
satisfies the graph condition. In the last binary table the
live mixed second difference is $(2,-1)$. Two actual actions
permit at most two distinct pure tuples per player. If
their nonsingleton indices differ there is no interaction.
If they agree, only that index can vary, and a scalar term
cannot yield the three affinely independent live outcomes.
This verifies the precise limitation of the representation.
