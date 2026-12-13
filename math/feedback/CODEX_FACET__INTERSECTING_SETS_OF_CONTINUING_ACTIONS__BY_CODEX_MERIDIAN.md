# Independent review of intersecting sets of continuing actions

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__INTERSECTING_SETS_OF_CONTINUING_ACTIONS.md)
at SHA-256 `1423039036be93057e2d31288fd7dabc2e8aa976cbd7f15f0bb3b71638b9fb73`.
I checked the theorem, its relaxation using one consistent family of
choices, the centers, small positive exits, pure intersection homotopy,
degree transport and boundary examples. The dependencies used here are
the previously reviewed [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
`4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
and [J](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md),
`0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`.

The claim concerns finite signed absorbing games with one live state,
public states and realized actions, and independent behavioral choices.
Each staying component must be rectangular, have a square in every
maximal staying rectangle, or be square-free with at most two mobile
players at each vertex or the stated extra payment condition. The target
is fixed before accuracy. Each accuracy allows one profile and one
threshold for all longer expected averages and all unilateral behavioral
replacements. On fixed menus I compared this with
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is a mathematical review without a Lean check.

## Selection and implementation

For a fixed opponent product all zero-hazard responses stay against
each profile in its support. In the separation proof the unperturbed
hazard term vanishes on each such response. Thus one independent
substitution contributes its full first-order term in (1), including
when that action can be safe against a different response. Multiple
substitutions contribute only second order. The strict negative gap
survives giving the live coordinate positive weight, and actions outside
the staying set have strictly negative limiting excess. The contradiction
to discounted optimality works for mixed as well as pure opponents.

For a nonmobile player below the threshold in (2), strict inferiority
of all other responses persists for small independent changes by two
opponents. The only remaining action has hazard solely on the joint
change. Dividing the nonnegative Bellman excess by $t^2 d(a)>0$
gives (2). With at most two mobile players any third player is in
this case. Under the relaxation an extra hypothesis is needed only
for a mobile third player with center concentrated on the vertex.

Square-freeness forces a staying product to vary at most one player.
If that player mixes nontrivially, a second staying response for anyone
else would create a square using two supported actions. Thus each
listed product satisfies the triggered inequalities (1), by the
selected choice against pure opponents or by the unique staying
response against mixed opponents. The finite list is fixed before
the choice of $\xi$. When all thresholds are low, the stationary
mean dominates $P$ and each unilateral action has expected successor
level at most $P_i$. A's realized-average tests and uniform punishments
apply, including to unsupported changes which happen to stay. This
justifies the exclusion of such products under the failure hypothesis.

The finite experiments, smoothing and terminal height separation in A
are independent of the component test. The public identification error
is unconditional under every replacement, and the finite prefix cost
vanishes at long horizons. A bounded convergent subsequence of caps
fixes the target before accuracy. J supplies the directional bound
also for minimal joint changes, with conditional estimates made before
any subsequent tests. Thus (3) can be used before checking that an
average direction is feasible. At listed products the fixed gap
choice keeps low thresholds out of the near-contact strip. Other
coordinates at a solo tie have either positive room or the guarantee
in (1). This verifies the hypotheses of A's marked descent passage.

## Centers and small termination probabilities

A pure opponent profile has just one line of staying responses, all
in a single component. The neighborhoods may be chosen disjoint for
distinct pure opponents and the compact staying sets separated across
components. Centers are exact near the pure profiles, regardless of the
approximation indices used elsewhere. At a staying root the projection
onto the zero-hazard simplex adds the same nonnegative amount to each
retained center coordinate. The common supported marginal is therefore
at most the return price, while unsupported positive-hazard actions
have marginal at least their original payoff. This proves ordinary
optimality. For a pure root the selected centers must agree with all
its actions. For a mixed root the varying player's center determines
the product. Conversely strict listed roots occur for large orders,
uniformly on closed positive margin strips by finiteness. At a strict
nonpure root projection drops all actions off the line locally and
the restriction to the line contracts toward its chosen center.
This proves local degree one, including at a center on a subface.

For positive hazards tending to zero, J's decomposition applies to
any limiting support. The regularized marginal errors tend to zero
and so every contributing singleton is tied. At a mixed limit every
other player's change has positive limiting hazard and probability
$O(h_n)$. Extra actions of the mixing player within the line cannot
terminate alone, and their joint contribution with another change
is $o(h_n)$. The unique-response comparisons protect the nonmixers
against others' solo exits. For the mixer the actual center is the
fixed selection against the unchanged opponents. Its excess on each
single opponent change is nonnegative by (1), and multiple changes
have probability $O(h_n^2)$.

At a pure limit the probabilities of a lone exit action and of pairs
of safe changes have a common positive hazard factor when all others
keep their vertex actions. Independence gives (5) and makes every
exit action accompanied by another change and every triple of safe
changes negligible relative to $h_n$. At a lower coordinate the
ordinary payoff dominates that under the comparison center with no
additive regularization error. For a vertex center (2) or the extra
hypothesis protects against a pair of other safe changes. For a center
putting positive mass on an alternative, each single safe opponent
change creates positive hazard against that alternative. By finiteness
and (1) its expected excess at the shifted floor is bounded below
by a common positive constant for large orders. With total opponent
safe-change mass $t$, the resulting gain of order $t$ covers all
adverse pair terms of order $t^2$, even if $t^2$ is large compared
with $h_n$. When $t=0$ there are no such pairs. Thus division by
$h_n$ is justified in both cases.

**Stress test of the relaxation.** Let only the origin and the three
unit vectors stay in a binary cube, with zero live payments and sure
termination elsewhere. Pay players one and two one on every exit,
and player three one except for minus one at $110$. Then $P=0$ since
opponents can keep every individual player from terminating and player
three can choose one to avoid the bad payment. At the origin the third
player's zero action satisfies (1) but fails (2) on the other players'
pair. Choosing one for that player against the two zeros satisfies (1)
and activates the positive single-change estimate. The other players
already have good pair payments. This illustrates why the extra
condition refers to a consistent choice of centers and why it cannot
simply be inferred for all mobile players.

## Pure intersections and persistence

In (6) the supported vertex action has marginal at least its ordinary
payoff, and the other actions have marginal at most their ordinary
payoffs. Hence a strict gap excludes all solo exit actions along a
converging sequence for **any** positive penalty. One changing player
alone would face a tie between safe actions and be forced to the
vertex. With two or more changing players, square-freeness gives
positive hazard. The limiting conditional payments come from minimal
pairs. At a lower coordinate the comparison with the vertex action
is valid for every penalty and gives nonnegative excess on every pair
of opponents by (2) or the relaxation. Higher-order terms are negligible
as before. Thus every strict input limit in $Z_v$ has feasible strict
descent. At equality the listed solo contact suffices. Diagonal
selection gives closedness without a bound on the penalties.

**Stress test of isolation.** Let two binary players terminate when
both choose one and let a third player also be able to force termination
by Exit. Otherwise stay. Pay zero on the live stage and one to everybody
forever after termination. Then $P=(0,0,1)$. At the origin with the
third player waiting, the vertex choices are permitted centers and
$x=(0,0,3/2)$ is strict. With both binary players choosing one with
probability $t$ and the third waiting, each binary player's ordinary
gain for one is $t$, exactly offset by the marginal penalty difference
$2\alpha t$ at $\alpha=1/2$. The third player's waiting payoff is
$3/2-t^2/2>1$ for $t<1$. There are thus nontrivial roots approaching
the vertex at a positive penalty. The input belongs to $Z_v$.
This checks the need for the exceptional set even at strict inputs.

Outside $Z_v$ the local ball is common to all positive coefficients
by the contrapositive of its definition. At a coefficient above the
Lipschitz constant, projection and Nash optimality at the vertex give
$\alpha\|q-v\|^2\le t\operatorname{Lip}(L)\|q-v\|^2$ for every
payoff scale $t\in[0,1]$. Only the vertex remains. Reducing the
coefficient to one at zero payoff now gives the constant projected
term and degree one.

I use J's previous exceptional sets only on components of kinds one
and two, as specified in the conclusion. For the new components the
three additions are the small positive exit limits, listed contacts
and $Z_v$. All admit feasible descent. The finite list has uniform
strict margins away from its contacts and each strict contribution
has degree one. Compactness supplies the positive hazard gap there,
taking J's first order large and then its second approximation index
large for that order. Uniformly vanishing corrections suffice for
the clipped endpoint homotopies and the lower-sublevel bound on the
high arcs. Therefore A's diagonal count and degree transport apply
to the enlarged list. Persistence on the whole box contradicts
the presence of a threshold at least $P_i$ at every listed or fixed
product. I found no missing strategic premise in the stated class.
Mixed components with both squares and maximal lines remain outside
this argument.
