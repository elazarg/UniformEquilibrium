# Independent review of terminal experiments and signed rewards

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__TERMINAL_EXPERIMENTS_AND_SIGNED_REWARDS.md)
at SHA-256 `7f871f261057818236f0db1b953fe71a667715a9333be7f7186e340565c970bb`.
I checked the whole manuscript and the uses of these previously reviewed
arguments against the following source digests.

* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  supplies the public experiments, travel, monitored exits, adjacency,
  projection degree, public draw and ratio arguments.
* [N](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`,
  supplies persistence for the deterministic game.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  supplies the uniform punishments at discounted limits.

## Scope and implementation

The theorem concerns finite publicly observed states and realized actions,
independent behavioral choices, bounded signed rewards and a path to a
perpetual terminal from every live state. It assumes a given vector $U$
with uniform upper punishments, (1), and (3) on **every** end component
for every player. The fixed targets precede accuracy. One profile and one
threshold per accuracy cover every initial state, every longer horizon and
all unilateral behavioral replacements. The probability bound for terminal
arrival by that threshold concerns **prescribed play**. The general signed
case without these hypotheses remains open here.

For the fixed-menu comparison I inspected
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`,
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`,
and `punishmentLevel` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Welfare/PunishmentLevel.lean`.
The last definition takes a separate infimum at each finite horizon.
L instead constructs uniform opponents by a public counter for each
player and accuracy. Its conditional discounted inequality, summable
expected discounts and bounded expected clipping errors apply to all
behavioral replies. Compactness and uniform convergence of the one-stage
payoffs give (1) with equality for L's limit. There is no claimed identity
with the finite-horizon quantity or Lean verification here.

For cost at most $\lambda$, each prescribed shortfall is nonnegative by
the cap on the prescribed reply and hence at most $\lambda$. The finite
tree estimate (2) in [the identification proof](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
bounds wrong blame jointly with failure under each replacement. Its
leaf identity retains the same public transition probabilities. Pairwise
minimax, rounding and a union bound give one deterministic assignment
before play. On correctly assigned failure histories the post-history
replacement is still an arbitrary admissible reply. The punishment
threshold can be maximized over states and players. Comparing to the
stopping payment costs at most $2MD/T$ for the prefix, $2MD'/T$ for
short tails and $2M$ times the unconditional wrong-blame bound. Under
prescription failure alone costs at most $2M\lambda$ and nonarrival
by the experiment deadline has mass at most $\lambda$. These estimates
give the displayed errors with signed rewards. Convergent subsequences
of bounded caps and the maximum of finitely many thresholds give the
stated quantifiers.

## Deterministic strengthening and signed floors

I checked where N uses a positive cost lower bound at all states.
Separation only at the largest live minimum suffices for the first
extraction. Full boxes contain the outputs and total degree is one.
All other states can be assigned promises above their lower faces
strictly below that maximum in height. No one-step edge from the
extracted sink reaches another state of maximal minimum outside the
sink, by N's face and sink argument. Thus every reachable outside
height is strictly lower. This supplies the complete hypotheses for
persistence on the sink, including in the further smaller-set induction.
Reachability supplies an exit for each internally closed candidate
and the rectangle supplies a unilateral exit somewhere. The contradiction
on whole boxes follows. This establishes vanishing costs directly
without passing from average regret to high absorption. For terminal
evaluation the same identification argument gives vanishing terminal
regret and nonarrival probability with no prefix error.

The clipped operator in (2) is monotone and continuous on the order
interval. Its lower endpoint is a subsolution and $U$ is fixed by (1).
Iteration gives the least fixed point. Compact products, maximization
over finite actions and polynomial constraints give the stated finite
real test for a supplied $U$. In the scalar case the excess at $w$
is hazard times conditional gain. Compact attainment for each fixed
$w<U_i$ suffices. A product lacking a qualifying action provides a
supersolution strictly below $U_i$ when $b<U_i$.

For signed experiments (1) bounds the Nash output below by $U(s)-\xi$
coordinatewise. The smoothing, translation shortfalls and monitored
estimates only need bounded payments and cap slack. In particular the
stopped trial estimates condition before the simultaneous opponents
act and include all departures before subsequent tests. The bound on
prescribed travel time imposes no constraint on replacement travel time.

The crucial comparisons occur on two different end components.

* On the strict usability sink $B$, a unilateral action staying in $D$
  can be added with small probability and still stays in the sink.
  Thus a deviation leaving $B$ at a selected Nash product has some
  mass outside $D$. The strict exterior room yields a strict conditional
  $U_i$ bound below $y_i+\xi$. A fixed product per state gives a common
  gap for that player's finite list. Induction using those opponents in
  (2) proves (4), including when the list is empty. At a binding floor
  (5) follows. Every conditional departure law is a hazard-weighted
  mixture of pure conditional laws, so its mean assigned vector is
  feasible in each binding coordinate. This licenses R's joint and
  tied solo derivative argument. The adjacency proof and the local
  degree one of each disjoint strict face give one Nash rectangle.
* On the Nash sink $C$, the temporary increases of exterior promises
  keep the strict gaps. A nonsentinel threshold exceeds $b_i(C)-\xi$
  and bounds conditional $U_i$ by $S_i+\xi-\delta$. Together with (4)
  this gives room at every nonsentinel floor. A sentinel coordinate
  needs only the bound for a conditional exit mean. Reachability gives
  a nonsentinel coordinate. Contact stays uniformly away from the
  minimizer, giving strict height separation for sufficiently small
  increases. R's public successor or independent parity construction
  would give local convexity throughout a neighborhood of the threshold
  region. The descent segment at contact is feasible by the preceding
  comparisons. The segment back to the minimizer meets contact below
  its minimum, excluding both sources of randomness.

## Lifting caps and falsification checks

Restoring the original assignments matters for the height comparison.
For every cut, the conditional mean on departure and the internal value
$y$ separately bound the assigned expectation below by $a-\xi$. This
covers a cut returning entirely to $C$. Thus (6) pays strictly positive
vectors. Strong connectivity and reachability ensure the deterministic
strengthening applies.

I tried to invalidate (7) by allowing negative offsets and an opponent
history at which a reply can stall forever. For $b_i(C)>y_i+\xi$,
$U_i(d)\le a_i$ already suffices. Otherwise the initial iterate is at
most $a_i=b_i(C)$. The induction adds the same offset on both branches.
An uncut successor allows conditional optimization after the observed
profile. A cut bounds the expected next iterate by its reduced payment
plus $a_i-(k-\xi)$. Pasting near-optimal replies at finitely many
successors establishes the bound using a supremum even when attainment
fails. Clipping preserves it since $B_i\ge0$. At the deadline the same
comparison applies to each unfinished history, and $h_i>k$ absorbs the
difference between the two branch bounds. Only the cost calculation
uses small prescribed survival. No probability of cutting under a
deviation enters this reasoning.

As the shift decreases, (7) places limiting caps in the boxes and
terminal regret plus the deadline bound yields the prescribed barycenter
identity with vanishing error. The smoothed inequality forces all limiting
cut mass onto $D$. At products with small departure-to-cut ratio the
exactly-one estimate forces cut probability toward one as the ratio
vanishes. A limit has two certain outside players, so every pure reply
still cuts. Non-Nash then gives a strictly profitable immediate change
also after the constant shift, uniformly by compactness. The first
qualifying public history assigns one such change before the action.
A recurring player has assignment mass bounded away from zero. Its
prescribed weighted payment is bounded by the shifted coordinate times
that mass plus a vanishing error, since cuts outside $D$ are rare and
the shifted coordinate is positive. This contradicts reduced regret.

As an additional stress test, let player two alone control exit. Waiting
pays $(-1,0)$ and stays. Exiting pays the same on that stage, then
gives $(-5,1)$ or $(3,1)$ forever with equal probabilities. Player one
has a singleton action. Here $U=b=(-1,1)$ works. The first player's
individual terminal minimum lies far below the conditional floor.
Subtracting that minimum gives terminal minmax zero for that player
because player two can wait forever, whereas the shifted discounted
limit is four. The conditional test still succeeds and immediate exit
works. This verifies the distinction in the manuscript. In its negative
example a strategy absorbing with probability at least $1-\epsilon$
has limiting average at most $\epsilon$ against a perpetual waiting
alternative worth one, excluding the strengthening for $\epsilon<1/2$.

The Wait and Exit example uses at least two players, so another player
can force exit on the first stage and the floor equals $-2$ for each
player. The comparison with L after a constant shift explicitly assumes
nonnegative transformed terminal payments, as needed for monotonicity.

Finally, nonnegative terminal evaluation is the limit of its increasing
truncations. A compact subsequence of minimizing opponents bounds every
fixed finite truncation against every reply at the limit. Monotone
convergence yields the infinite bound. The component iterates dominate
the global iterates, and nonpositive live rewards give the pathwise
upper comparison for actual averages. This proves the claimed
high-absorption consequence under reachability. I find no missing
strategic premise beyond the explicit hypotheses. The outstanding
question is how to handle failure of (3) when equilibrium requires
positive mass on continued play.
