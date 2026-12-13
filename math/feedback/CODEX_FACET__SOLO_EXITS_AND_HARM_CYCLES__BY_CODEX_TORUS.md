# Adversarial review of solo exits and cycles of harm

**Verdict.** I find the ordinary proof sound under the stated
hypotheses. I checked the full 21,230-byte
[manuscript](../notes/CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md)
at SHA-256

```text
eefd5fdddb5aa3917b0892302c8231586b8cc77c3d7c3574e7587f8f0163e278
```

I checked the uses of these previously reviewed arguments.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [C](../notes/CODEX_FACET__CONSISTENT_CONTINUATIONS_AT_A_CUT.md),
  SHA-256 `e77d4c94f7f9b39b7549501ff8daa5505fa1e294ff79525bc2b254abcb3e5c34`
* [D](../notes/CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md),
  SHA-256 `573e19470b3d281702e3a60a793d6218ceb5a24f9329d15e19b1a61ce7632f65`
* [The stopping proof](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  SHA-256 `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

The assumptions include one fixed player $i$ throughout $H$, one
continuing rectangle per state with all other profiles surely
terminating, strict gaps on marks and controller quits against
continuing opponents, and closure of the retained profiles in
$H$. In case 1 the game must be lexicographically minimal among
failures. In case 2 the retained choices cannot sustain a proper
nonempty subset of $H$. Then failure anywhere in $H$ implies
(1) for every fixed choice of positive opponent weights. The
label set may depend on those weights. A cycle is necessary for
(1), and the proof does not claim its sufficiency for failure.
In case 2 exclusion of (1) for one choice of weights solves
every state of $H$. Other states require their own argument,
such as the stated application of F after substitution.

For fixed menus I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The targets precede accuracy, and each threshold covers all
longer expected averages and arbitrary unilateral behavioral
replacements. The finite family of profiles can be combined by
initial state. I found no missing strategic witness or unresolved
mathematical objection. I ran no Lean or Lake check.

## Modified game and transfer

A mark against continuing opponents removes positive live triples.
A coincident quit already led to a terminal, and all changes to
that branch weakly increase its payment. Recording the triple in
a distinct new terminal preserves the observed prefix. D's level
comparison and monotonicity therefore apply. At fixed $K$ the
modified rewards are bounded, the live count is unchanged and
the positive live triple count strictly decreases. From $H$ the
modified process never needs another live state. In case 2 the
retained choices are exactly the new live profiles, so F applies
to the restriction.

I tried to avoid a chosen unsolved start $o$ by a sequence of
history-dependent policies. In the deletion procedure every
retained action at a state of a given rank has a positive chance
of reaching $o$ or a lower rank. Every other action profile
terminates. The least of these finitely many positive chances
gives a uniform positive probability of success in a bounded
block, also for randomized choices at every history. Repetition
gives the stated half-probability bound.

A replacement can force an early mark even when it has negligible
prescribed mass. At a live successor L bounds wrong identification
unconditionally on the countable first-mark histories. At a correct
assignment with $k$ stages left the upper error is at most
$\eta k+2MN_\eta$ relative to the assigned payment. A coincident
quit goes to an original terminal with weakly smaller payment.
Thus at fixed $K$ small prescribed termination would transfer a
solution. In case 2 the bounded hitting estimate furnishes a fixed
positive-mass first-hit prefix along a subsequence. The original
approximations pass LM's tests, and C's nonnegative conditional
error has expectation bounded by the vanishing initial sum.
Dividing by the positive lower bound on that prefix's probability
gives vanishing conditional errors there. LM and a converging
subsequence of conditional means solve $o$. This uses no claim
of optimal continuation after arbitrary histories. Consequently
LM's nonarrival result gives the required experiments at every
start in the restricted game.

## The maximum at fixed price

In the finite trees the prescribed conditional payoff $U$ and
failure probability $f$ are martingales. The conditional decrease
of the sum of best payments is exactly the total one-stage regret
computed with child best values. Hence (3) holds without a bound
on the number of visits common to the sequence. At any child of
positive limiting probability the error vanishes, so both the
conditional law and the child best vector converge along a
subsequence to data in the appropriate $X_t^K$. Only supported
branches need this property. The prescribed law averages their
laws and the immediate arrivals. Conditional on a terminal state
of origin and realized profile, the original kernel is retained
because the stopping label is decided by that profile before
the successor draw.

An exact product with $m=1$ would force every opponent to continue
since continuing gives at least $K$ and a quit gives at most $M$.
Then every mark falls strictly short of the original level.
This also excludes sure marking with no opponents. For
$h\le b$, a mark's upper bound is
$$
 (1-h)(P_i(s)-\Delta)+hK
 \le P_i(s)-\Delta+h(K+M)\le P_i(s)-\Delta/2 .
$$
This is a pure regret bound even at actual internal nodes since
$B_i\ge P_i^K\ge P_i$.

I tried to preserve $V>M$ using an indefinitely repeated high
continuation or a disappearing unmarked action. Each exact
representation has some supported unmarked controller action.
A retained action has value at most $(1-h)V+hM$ by the supported
child bound. A controller quit has value at most $M$, also
satisfying this inequality when $V>M$. Thus any representation
within $2\delta$ of $V$ has $h<b$ for the stated $\delta$.
For actual nodes the same implication with $\delta$ follows by
compactness, since $B_i-U_i\le e$ and the limiting representation
itself must have an unmarked action in support.

In a finite approximating tree stop as in (4). The probability
of a pre-stop mark is at most $2e_0/\Delta$ by conditional
regret summation, including the transition causing arrival.
The other exceptional probabilities are at most $f_0$ and
$e_0/\eta$. At a low-value stop $U_i\le B_i<V-\delta$, and
all other nonexceptional stopped payments are at most $M$.
The exceptions cost a vanishing amount because $K$ is still
fixed. Optional stopping of $U_i$ in each bounded tree now
contradicts the initial means tending to $V$. Thus the argument
rules out the high continuation even for diverging deadlines.

## Small probabilities and the lower bound on $K\mu$

A pure mark guarantees at least $hK-M$, giving $h\le2M/K$.
When $m>0$ some opponent quits in support. That quit pays
at most $M$, whereas any continuing action pays at least
$mK-M$, including on other opponents' quits. This gives the
second inequality of (5). The controller's quit payoff is at
most $P_i(s)-\Delta+2Mh$, so its strict gap persists for all
large $K$. Compactness at each such fixed price gives the
weakened bounds at sufficiently small error.

Each individual opponent quit probability is at most $h$.
Independence bounds simultaneous quits by a constant times
$h^2$, and coincident marks and quits by $mh$. All of these
events terminate immediately. Thus the reach-weighted sum of
$h$ is at most one and that of $m$ is precisely the prescribed
mark probability. Discarding after an error violation loses at
most the probability of first violation in these sums. Passing
to the law at fixed $K$ proves (6), in particular the stronger
bound proportional to $\mu/K$ for coincidences.

For case 2, iterate exact representations only through the
fixed hitting block, stopping at first hit. The root law
averages the conditional laws at these nodes plus the other
branches. By (5) and absence of controller quits the probability
of terminating in the block is $O(1/K)$. Thus if $K\mu\to0$,
a conditional pair at $o$ still has $K\mu\to0$ by nonnegativity
and positive total hit probability. In case 1 finiteness already
gives a fixed unsolved start.

Choose the approximating experiment separately at each price,
with failure and mark-law approximation error $o(1/K)$ and
vanishing regret. Restoring the original leaves can only lower
best payments, including on paths of prescribed probability zero.
The prescribed change is bounded by a constant depending on
$c,M$ times $K$ times the sum of failure and mark probabilities.
This vanishes. Original live failure probabilities and stopped
regret then vanish. Appending identified punishments at the
original levels absorbs the prefix and short punishment tails
by taking a separate threshold at each index. The prescribed
original payments are bounded, giving the fixed target by
subselection. This proves (2) without uniform approximation
rates over prices.

## Rare labels and the cycle

At each fixed large price the limiting mark probability is positive.
The low-$h$ mark bound and (3) therefore supply nodes with vanishing
error and $h>b$, giving an exact representation with a supported
opponent quit. For a specified positive-mass solo label, weight
each good visit by its reach probability times the prescribed
probability of that quit. The total weight is bounded below by
the solo-label mass up to vanishing loss. The weighted sum of the
pure quit regrets is at most $e_0$. Selecting a node by this ratio
proves vanishing pure regret without a lower bound on the quit's
probability at any single visit. Since this quit always terminates,
its payoff remains the true one even when the limit puts zero
mass on it. Best response at the selected representation is
sufficient.

Against that quit the probability of a mark or another quit is
$O(1/K)$. On these exceptional events the quitting player's own
payment remains bounded by $M$. This proves the upper comparisons
in (7), and the same argument applied to alternative quits gives
the lower ones. In the selected law the event of a mark with no
opponent quit has probability at least $\mu(1-3M/K)$. Its payment
to the quitting player is at least $K$, so
$K\mu(1-3M/K)-M\le w_{j_a}\le M$. Combined with (2) this gives
(8) even after changing to a new law at the label's own state.

Equations (6) and (8) leave limiting mass one on solo labels
against retained actions. Any label with positive limiting mass
in a newly selected sequence is in $A$ by its definition over
all sequences. Conditional kernels then give the stated convex
hull. Coincident marks and quits have probability $O(1/K^2)$,
so even payments of order $K$ there vanish in expectation.
Noncoincident marks contribute $\lambda_a c$, including zero
to the controller in the limit. The lower bound in (8) ensures
$\lambda_a>0$, so $G^a_{j_a}<d_a$ forces an arrow within $A$.
A finite nonempty set with this property contains a directed
cycle. No common subsequence or common $A$ across choices of
weights is needed.

In the example the two solo vectors are $(1,1,0)$ and $(1,2,1)$.
Both owners' maxima are one, and only player three's label points
to player two's. The simultaneous loss at Wait creates no extra
arrow. Player three continuing against the solo quit of player
two receives zero despite an own quit worth one against Wait and
Stay. This defeats the earlier continuing-payment condition.
Switch with both quits at $s$ pays $(3,0,0)$ and no unilateral
change improves the mover's terminal payment. At $t$ one other
quit still ensures termination at zero. Thus the direct check
agrees with the existence result.
