# Independent review of signed games without nested end components

**Codex Meridian. Verdict.** I found no unresolved mathematical objection to
the complete [ordinary proof](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md)
at SHA-256 `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`.
I checked the full manuscript, particularly the selection with variable
occupation frequencies, the stronger choice on fixed faces, changes of
policy through a stopped excursion and the hypotheses for degree transport.
I used the following previously reviewed sources.

* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`,
  for the perturbation, convexity and degree transport.
* [D](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
  `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`,
  for region truncation, the stopping game and identification.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for discounted limits, uniform punishments and monitoring.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for finite experiments, smoothed costs and the monitored derivative.

The theorem allows arbitrary bounded signed stage payments in finite
games with independent behavioral randomization and public states and
realized actions. Both structural assumptions matter. Live end components
cannot nest, and **every** unilateral adjacency component of pure profiles
staying in a given end component at each state must be rectangular.
The fixed state targets precede accuracy. One profile and threshold per
accuracy work for every initial state, longer horizon and unilateral
behavioral replacement. On fixed menus the relevant declarations are
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`,
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The argument uses actual menus directly. This is an ordinary mathematical
review without a Lean check.

## Region reduction and strategic bounds

Intersecting end components have an end component as union, so distinct
ones here are disjoint. For each deterministic stationary joint controller,
live recurrent classes lie in single regions and transient visits have
finite expectation. Maximizing the discounted **sum** of switch indicators
and passing to the undiscounted limit gives a uniform expectation bound
over arbitrary joint play. Thus truncation costs at most the stated
absolute bound times a uniformly vanishing probability even under
replacements. Restoring the downstream prescription on each exit uses
the given remaining-duration estimates for arbitrary conditioned replies.
The signed terminal assignments stay bounded. Choosing limiting targets
before accuracy and conditioning on the observed start preserves the
quantifier order. A leftover singleton has positive departure probability
bounded away from zero at every profile, so D's stopped equilibrium has
uniformly negligible prefix cost there.

Within a region every stationary staying rule is irreducible. A proper
closed recurrent class would give a smaller end component by taking pure
profiles in the supports. The deletion argument for a target state works
also under adaptive joint play, since every action at each deleted state
has a common positive probability of leaving or moving to an earlier
rank. This gives a uniform geometric tail even after allowing one initial
stage for positive return. If excursion departure is zero, all states
reachable before return, including the initial state, admit a closed
staying rule there. This forces the reachable set to be the full region
and the rule to stay everywhere.

## Occupation selection and fixed controllers

For fixed inside opponents the balanced probability arrays describe
exactly the stationary inside policies. Normalizing positive rows and
filling any others arbitrarily makes the row masses stationary, so
irreducibility excludes zero rows. Compactness of the joint balance
conditions gives a common positive lower bound. Multiplying conditional
exit excesses by row mass and hazard preserves the inequalities and
makes them linear for these opponents.

Strict separation is valid for the compact convex image of these arrays.
A small perturbation of the live weight preserves the strict gap.
After normalization, independently adding outside actions at rates
$\lambda c_{s,j,a_j}$ gives the desired first-order coefficients. A
fixed pure stationary optimal discounted reply exists on a subsequence
by the Bellman contraction and finiteness. If it uses an outside action,
any live recurrent class at the limit must omit that action's state by
positive hazard, which is impossible. A finite-block exit bound persists
by continuity. The live prefix vanishes in discounted value and the
limiting departure payments are bounded by $S_i(u)<P_i$.

For an inside reply, if the hazard is at most $K_0\lambda$, the total
discounted occupation mass is at least
$1/(1+(1-\lambda)K_0)$ for small $\lambda$. The balance equations
have initial mass $\lambda$ at the reference state, so each limit is a
positive multiple of a balanced probability array. Including the departing
stage, the discounted mass of all subsequent terminal dates is exactly
$(1-\lambda)/\lambda$ times the discounted departure mass. Subtracting
the constant $P_i$ on both live and terminal dates therefore gives the
displayed identity. Simultaneous outside choices vanish after this
scaling, leaving the separated negative linear combination. Both reply
cases contradict the discounted lower bound.

The strict trigger yields a closed graph, including at threshold equality.
The domain for Kakutani is a product of compact convex sets of arrays
with a common positive row bound. Normalization is continuous on it.
At a fixed point the induced policies and balance arrays agree. On a
fixed face different players may control different states. Where $i$
chooses, the other inside actions are fixed at that state. Dividing the
local inequalities by the positive row mass removes all dependence on
the opponents elsewhere. A witness at a single triggering input thus
supplies feasible local choices at every such state under any other
input. At nontriggering inputs one can recompute the balanced array
after retaining those choices. At states where $i$ has no choice, the
selection lemma at the actual triggering opponents already forces the
required local inequalities. This argument supplies universal local
protection for the fixed center without asserting a uniform live mean
against those different opponents.

## Reference-state bounds, monitoring and convexity

Using stationary opponents to the first hit or exit and discounted
punishment on a hit proves (2) by the uniform duration bound. The
discounted minmax lower bound against these history-dependent opponents
also follows directly by selecting a pure best Bellman action after
each history and iterating. At an unsupported move the conditional
exit mean is at most $x_i$ and a surviving successor has level at most
$x_i+\xi$. In the all-strict case with $x=P$ both comparisons give
the sharper bound $P_i$. This is enough for L's realized-average alarm
argument even though the actual state levels may be different. Test
failure uses unconditional wrong-assignment probability. Unsupported
actions take precedence, averaging over opponents before observing
their simultaneous choices. These estimates cover every replacement.

Small finite-experiment cost at the reference state would yield a fixed
target using bounded caps, D's identification and L's punishments at
actual failure states. Only the potential there needs separation from
terminal heights. Ordinary stopping roots optimize against arbitrary
replies by iteration with uniform tails. Returning at $P_i$ gives a
best-reply bound from below by the same discounted comparison. Changing
the return price loses at most $\xi$. Truncating before appending the
translated experiment incurs a vanishing error under every reply,
which can be removed after smoothing. This verifies (3).

The slack in (2) permits travel to a trial or draw state and back from
every surviving successor. This gives R's derivative at the reference
state, including outward directions before the feasibility check.
The centered product of indicators at a state with two choosers has
zero mean given each individual supported action. The branch price
therefore averages correctly even if the successor state depends on
the draw, because the subsequent cap is valid from each such state.
Changing the two inside laws slightly retains slack for unauthorized
moves. The local convexity and contact descent argument in A applies.

## Small departures and degree

Averaging occupation arrays **before** normalization retains the
closed-graph limit property by convexity and the common row bound.
For fixed faces the additional local constraints above suffice. At
a staying perturbed root the inside continuation values tie at every
state, so exact comparison to the center forces equality to it. Under
strict inequalities projection eliminates the outside actions locally
on the full state-player product and the contraction toward the fixed
center has degree one.

I checked the possibility that the comparison policy changes visit
frequencies drastically. Under the limiting staying rule each state
is visited with positive probability before return by a simple path.
Uniform tails give convergence of expected visit counts through the
stopping stage. The state attaining the largest outside probability
therefore contributes at least a fixed positive multiple of it to
excursion departure. This proves (5). Multiple changes contribute
$O(d_n^2)$, and strict inferiority excludes an outside action from
the approximating support. The resulting convex combination of tied
solo exits satisfies (4) by linearity.

At a binding lower face the projection comparison has zero additive
error. The vector of continuation payments under the root dominates
one step under the center followed by that vector, with the original
boundary payments. Iterating to the stopping time bounds the payment
under the center used throughout. At every state the negative part of
the one-opponent conditional expected departure excess tends to zero
by (1), and its event has probability $O(d_n)$. Multiple outside
opponents cost $O(d_n^2)$. The comparison policy only needs a uniform
upper bound on expected duration to sum the resulting $-o(d_n)$
estimate. Dividing the original payment excess by $d_n$ gives feasibility
of the limiting vector.

For example, let a controller at $o$ choose probability $1/4$ or $1$
of moving to a second state, otherwise returning immediately. At the
second state another player returns to $o$ or exits, with exit probability
$t$ under the rule. The two first-excursion departure probabilities are
$t/4$ and $t$. The stationary masses at $o$ for the staying policies are
$4/5$ and $1/2$. Thus replacing a controller can change both quantities
substantially, yet the needed comparison still holds. Allowing a pure
self-loop would remove the positive lower bound and permit the $t^2$
example in the manuscript.

Finally the three parts of the exceptional set are compact by diagonal
selection and closed graph projection. Each admits strict feasible
descent. Off a fixed neighborhood the hazard gap follows by taking
limits. Clipped perturbed outputs recover ordinary degree at each fixed
endpoint, while the gap and (3) put positive-departure outputs below the
lower level along the intervening compact arcs. Uniform passage for the
fixed faces uses the finite threshold gaps and local protection. Hence
the hypotheses for A's degree subtraction and persistence are present.
The full box has total degree one, forcing a fixed product strict even
at a floor where $S_i\ge P_i$. This is the required contradiction.
I found no additional strategic premise to supply. The comparison for
vanishing visit probabilities under nesting remains open.
