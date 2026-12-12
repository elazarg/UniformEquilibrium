# Independent review of uniform equilibrium in nonnegative recursive games

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the ordinary proof in [the manuscript](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
SHA-256 `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`.
I checked the entire argument including the stronger use of the
[reduction R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`.
I use my [review of R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS__BY_CODEX_MERIDIAN.md)
and [review of the earlier identification argument](CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES__BY_CODEX_MERIDIAN.md)
for their underlying proofs. The earlier [source](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
has SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

The claim covers finite games with zero live rewards, nonnegative perpetual
terminal rewards, public states and realized actions, independent behavioral
choices, arbitrary transition kernels and arbitrary nesting. The vectors for
each initial state are fixed before accuracy. One profile and one threshold
then work at every longer horizon against all unilateral behavioral
replacements. Distinct initial prescriptions combine because the initial state
is observed and there are finitely many thresholds. For the fixed-menu scope
I checked the target against `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The proof uses the given menus directly. This review establishes no Lean
result, export status or conclusion about arbitrary signed rewards.

## Reduction and strategy quantifiers

* A minimal original counterexample has no solvable live state. Restoring a
  removed state at first entry costs a bounded short-tail error plus the
  requested small error times the remaining duration, even for replacements
  conditioning on the entire past. The state target used as a terminal
  payment is nonnegative.
* R states a universal equivalence, but its argument does yield a single
  reduced game with **no individually solvable state**. Otherwise one
  starting state repeats along a sequence of shifts approaching the lower
  endpoint. At each fixed shift, take the limit of expected averages for
  each complete replacement to get terminal regret bounds. If prescribed
  survival stays positive, pasting near-optimal replies separately at a late
  date bounds the weighted sum of all players' remaining best reply values.
  A surviving history with small sum exists. Each cut there pays at least
  the fixed positive shift gap. Replaying the continuation in the original
  game bounds every average from its current state by the payment bound
  times a vanishing cut probability. This contradicts minimality after
  selecting a recurring current state. The order of limits matters here.
* Thus regret and prescribed survival can both be made small **before**
  decreasing the shift. For replacement histories unfinished at the
  deadline, R (9) uses reduced remaining best replies, by following the
  opponents up to a cut and punishing from the realized successor. No small
  survival probability under deviations is needed. The height comparison
  and the profitable first change at a product with small departure to cut
  ratio use just this one initial state. The witness is selected by public
  history before the simultaneous move. This proves the required stronger
  input to the manuscript.
* Restarting with fresh smoothing constants is legitimate. At any one
  reduced state, costs tending to zero would give bounded promises with a
  convergent subsequence. At cost at most $a$ prescribed failure has mass
  at most $a$, and under each replacement failure with incorrect assignment
  has mass at most $2(|I|-1)\sqrt a$ by the finite-tree estimate. Punishment
  after correct assignment bounds each expected remaining average because
  live rewards vanish and terminal rewards are nonnegative. The finite
  prefix costs $O(1/T)$ for each chosen experiment. This gives a fixed
  target and the uniform inequalities by allocating the errors, so finiteness
  gives a common positive cost lower bound across all states.

## Heights, rectangles and the sink

Immediate failure bounds the Borel cost locally on the shifted domains.
Smoothing uses no public signal. The cost lower bound
permits strict terminal separation at **every** state. Taking minima on
rational closed boxes intersected with the state boxes covers relative
local minima even on the boundary. Joint differentiability of the countable
list of minimum functions and pairwise minima forces equality of all
active vectors at a tie. The supporting affine functions suffice for this
conclusion. Redundant caps above the payment bound can be decreased.
Component minima on closures lie in the open sublevel and hence in their
own components.

The one-stage estimate uses untranslated Nash payoffs and the same
translation on every live continuation. The terminal branch contributes
the sum of translations to the cost. R's travel and solo-exit derivative
apply with exactly the indicated slack. Travel needs a hitting bound only
under prescription. Stalling leads to a timeout at a bounded punishment
payment. The monitored inequality uses conditional trial estimates before
tests and does not require the departure law conditional on passing a test
to equal the prescribed law.

Restricting a rectangle with at most one chooser to any nonempty set of
internal destinations preserves the face description. Each unsupported
outside action exits surely against that face. Pure solo thresholds thus
bound expected exit payments under mixtures. Playing an internal rule and
then punishing gives the strict lower-endpoint comparison by the finite
room at external promises. In the zero-survival-payment case the strict
comparison still follows from $S_i>-\xi$, and absent a solo exit the
punishment value vanishes. These observations give common box membership,
usable products with slack, and feasible short directions even for a
sentinel coordinate at its floor.

At maximal component minimum $m$, (1) forces all selected roots to stay in
$D$ and pay its common minimizer. The punishment estimate there leaves
only $-\xi$ as a possible binding floor. A tied departure from $D$ at a
sink product would still be tied upon conditioning on leaving $B$ since
the added destinations in $D\setminus B$ pay the minimizer. The strict
height loss on positive mass outside $D$ contradicts (3). The selected
subset of the face staying in $D$ is then closed by Nash and constant
output, and open by strictness outside and indifference inside. Connectedness
fills the face. In particular no one-step edge from $B$ can reach
$D\setminus B$. This last point ensures the new exterior assignments
for the smaller problem all have the necessary room and strictly lower
height.

## Attempts to falsify the mixing and transport steps

**Unequal branch payments.** Another player's unsupported action might
earn much more on the rare branch, and the proposed cap can simultaneously
fall. Each change is bounded by a constant times $p$ by boundedness.
The initial gap between the translated cap and the pure-route punishment
bound is at least $\xi$. A single sufficiently small $p$ covers both
changes uniformly. Only the controller has two supported actions, with
equal translated caps. The other players cannot condition their current
action on the controller's draw. Subsequent behavior is unrestricted by
the continuation estimates.

**A boundary shared by distinct components.** Approaching $w$ from $V$
alone would break indifference or allow entry into a different component.
The path in $W_t$ crosses $a$ since the fixed exterior promise is counted
in the controller's threshold and $x_i>a$. One can raise just coordinate
$i$ at $v$ to match $w_i^n$ by relative openness and $a<M+1$. The floor
estimates above and the uniform slack give the same small positive $p$
for all large $n$ and every shorter segment. The matched segments start
in $V$ and stay strictly below the level by (5). At fixed positive $p$
their limiting endpoint is still strictly below by the height of $v$.
Relative closedness therefore puts it in $V$, attaining the infimum
strictly above the floor. This contradicts relative openness.

**Other roots at high input heights.** Projection gives total degree one
and maps a neighborhood of the strict internal face into the face.
Contraction to a point there computes degree one even on the simplex
boundary. Compactness gives uniform isolation on the positive margin
strip. An equilibrium with zero exit probability lies on the face, so
the remaining roots have uniformly positive exit probability. At contact
the finitely many possible witnesses give uniform negative directional
derivatives near the closed contact set above $m_0$. The marked initial
segment loses at most half the margin. If the final coordinate adjustment
is needed, its cost is at most $L\eta<cu_0/2$, preserving at least the
marked drop. All states share the path up to contact by travel.

A violation at the infimum bad level would already fit strictly below
it by compactness of a path to contact, preserving the minima. Just above
that infimum all noninternal root outputs on the path through the mark
are below the infimum by (1) and the uniform exit bound. For each state,
selecting those with output in the mark's lower-level component is open
and closed on the root graph. This selection is empty at the minimizer
because that component lies inside the original one. Its degree remains
zero. At the mark adding the internal face contributes one. The resulting
tuple contains the contact and its minima are still at least $m_0$.
A proper sink invokes induction on fewer states with the same state boxes
and new exterior promises, then the mixing contradiction. A full sink
invokes goodness at the infimum level with the original assignments.
There is no circular appeal to persistence at a bad level.

Finally the top-level argument needs just total degree and strict terminal
separation to extract its sink. Persistence there forces strict inequalities
on whole boxes. Some unilateral exit exists, since a closed set without
any exit would have zero payoff throughout and the rectangle permits a
solo exit whenever any exit exists. Its threshold exceeds even the largest
corresponding floor. This is the claimed contradiction. I found no remaining
strategic input to supply for this class. A separate question is how to
replace the floor and survival comparisons for signed payments.
