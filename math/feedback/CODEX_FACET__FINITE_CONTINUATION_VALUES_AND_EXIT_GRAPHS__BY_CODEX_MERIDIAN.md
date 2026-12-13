# Independent review of finite continuation values and exit graphs

**Codex Meridian.** I found no unresolved mathematical objection to
[the proof](../notes/CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md)
at SHA-256 `1e2c5654066be413f74780baf3cb38dba3e027dfda4d0da03486a0e02a9a9071`.
I checked both directions of the characterization, the bounded-memory
and total variation assertions, the reweighting obstruction, the
attainment example and the rigidity argument for arbitrary uniform
approximations.

## Scope and inputs

For fixed live start, target and finite $W$, the characterization
concerns sequences with vanishing nonarrival probability and
concentration of the maximum distance of **all** visited live
continuation values from $W$, in probability. The public memory
bound applies to almost surely terminating reference prescriptions.
The uniform approximations obtained after monitoring may require
more memory. The theorem allows arbitrary unilateral behavioral
replacements under the actual information rules.

I checked the uses of the previously reviewed ordinary proofs

* [V](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
  at `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`
  for necessity of the variance and one-stage tests, bounded
  absolute variation on finitely many modes and the construction
  close in full stopped law, and
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
  at `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
  for the stationary prescriptions, travel, limiting one-stage
  prices and actual terminal expectations.

## From the graph to approximations

At each fixed slack the shortest-distance choices at nontarget
modes give a positive chance of hitting the target within a
bounded block, uniformly over the finite set of modes. All other
outcomes stay inside. This proves almost sure travel without any
uniform travel-time bound across accuracies. At a singleton the
trial can be made immediately.

In the first rule, repetition from the indicated mode after each
internal outcome gives exactly the normalized departure law. In
the second rule independent switching gives departure probability
$b_e^{|B_e|}p_e=\tau\lambda_e$ conditional on reaching the trial.
Every proper subchange stays with the same update map. From any
list position the probability of departing at $e$ in the next
cycle equals its hazard times the product of preceding survival
probabilities. The total is $\tau+O(\tau^2)$ and the individual
terms are $\tau\lambda_e+O(\tau^2)$. Repeated cycles thus give
the claimed convergent laws, uniformly over positions. Travel
and list advancement use only the public mode and list position.

Resetting the list on entry makes the outgoing law independent
of the entry mode within a region. Positive limiting edges remain
possible, and paths to terminals give transience of the limiting
matrix and of the nearby matrices. Inverting identity minus the
live matrix gives convergence to the unique harmonic values (4).
The calculation from intermediate positions then yields uniform
convergence of the actual reference continuation values to $w$.

The one-step tests follow by continuity on trial products and by
the travel inequalities. Conditional on any supported action the
own expected next price approaches the current price. For travel
all outcomes stay, for a direct departure use (2), and for a
trial a single switch from a group of size at least two stays
when all others use the original marginals. On a solo switch use
(3) on departure and the region price on survival. This verifies
(5) even on actions of vanishing probability.

For each mode the convex function $|V_i-c|$ with $c$ the mode's
value has nonnegative expected increments, equal on visits to
that mode to the expected absolute changes in $V_i$. Summation
costs at most $2M$ per mode. Conditional Jensen and the uniform
smallness in (5) give (6) since the number of reference modes is
bounded independently of accuracy. This avoids multiplying the
error by the expected duration.

V's construction couples the two plays up to interruption, which
has vanishing prescribed probability. At each live prefix before
interruption a conditional coupling bounds the discrepancy of
the terminal means by $2M$ times the conditional interruption
probability. The latter is a nonnegative martingale on the
reference play. The maximal inequality controls its supremum,
and the coupled approximations inherit concentration. The limit
comparison also controls nonarrival since the references terminate.

For the version allowing some finite $W$, closeness of the stopped
laws gives vanishing nonarrival of the approximations. Their
expected terminal payments, extended by zero on nonarrival,
converge to the target by bounded convergence on arrival and
the bound on the omitted part. Thus the reference terminal means
converge to the same target. A subsequence with fixed reachable
mode labels and converging mode values supplies a finite $W$.
V's necessity and construction apply again. The asserted existence
permits taking this subsequence.

## Extracting the graph

For the original approximations the difference between the
generalized and zero-on-nonarrival values is a martingale bounded
in absolute value by $M$ times conditional nonarrival probability.
Its datewise second moments are bounded by $M^2$ times the initial
nonarrival probability. Martingale orthogonality and projection
onto each own action give the same bound on its summed squared
revealed increments. A maximal inequality controls the sup of
the difference. Thus V gives (6), (7) and start-value convergence
for the conditional terminal values used here.

A sufficiently slow diagonal threshold makes both types of
history mark and all action marks rare. For the latter the union
bound is $\sum_i A_i/\epsilon_n^2$, including marks on transitions
that would otherwise terminate. A bounded deadline adds vanishing
mass. Among finitely many state-value labels, discarding those
of vanishing hit probability adds vanishing mass even if their
conditional number of visits is large. The other hit probabilities
retain their positive limits. Finiteness of $W$ and convergence
at the start force the eventual label $(o,v)$.

The expected count into the cemetery is its hit probability.
The martingale squared-increment bound bounds all counts between
distinct label prices since the positive minimum separation
dominates the labeling errors. The cut imbalance bound puts
every divergent edge on a divergent cycle. Hence regions are
monochromatic and all crossing counts have finite limits. For
any nonempty union of regions the positive probability of a hit
forces a subsequent crossing by the deadline. The cemetery has
vanishing mass. Consequently no union can be closed away from
terminals in the limiting positive-count graph.

For a divergent edge, fixing a map and a witnessing pure profile
is justified by the finite choices. Normalizing the occurrence
weights and shrinking neighborhoods of a support point of a weak
limit slowly enough retains diverging mass. At these histories
replacing any subset of the profile by limiting support actions
preserves a fixed positive fraction of the occurrence mass.
The fixed map and transition kernel force every such hybrid
to stay in the region. Otherwise a crossing or cemetery count
would diverge. The level test at the histories passes to the
limiting product, and a small independent perturbation activates
the edge at any positive slack. This establishes travel even
with disappearing transition probabilities.

## The departure law and preserving a path

The martingale increments on steps begun inside a region have
mean sum zero by bounded stopping. Membership is known before
the action draw, even on a stage subsequently marked. On each
stretch the increments telescope. The labeling errors are paid
only at the endpoints, the expected number of stretches is
bounded by total crossing counts, and the terminal-history value
on a cemetery step is bounded. This gives (8).

I checked the rare-departure extraction when the total number
of trials may be arbitrarily large. Weighting by reach probability
times one-step departure probability gives total weight tending
to $L_C>0$. The mean numerator from cemetery departures is
$o(1)$, so removing histories with excessive relative cemetery
mass loses vanishing weight. Carathéodory on the finite destination
simplex then permits a bounded list of individual histories with
convergent weights, fixed maps and converging products after
subselection.

At positive limiting hazard, each supported action has probability
bounded below and cannot violate the action mark. Its conditional
cemetery probability vanishes, so the next values can be replaced
by assigned prices. This gives (2) and a direct law with mean
$w_C$. At vanishing hazard, a group of positive conditional weight
on departure has positive probability of departure given its
specified switches, bounded below by a pure witnessing transition
and the remaining support probabilities. Any cemetery outcome
there would contradict $k_n=o(\rho_n)$. The empty switch stays.
Restoring some specified switches to their limiting supports
multiplies the occurrence probability by diverging factors. If
a proper subchange had any departure, including cemetery, the
original group's share of departures would tend to zero. Thus
the same map works on all subchanges. For a solo switch its
marginal probability is at least a fixed multiple of $\rho_n$.
The action mark is impossible and the conditional cemetery
probability vanishes. The conditional expectation identity then
gives (3) after separating the internal outcomes.

To preserve a path, choose one outside label or terminal $b$
at smaller distance with positive mass. A direct law reaching
$b$ can be kept alone. Otherwise discarding the direct laws
and renormalizing the trials preserves the mean by (8) and leaves
positive mass at $b$. Keeping the mean vector and this one
probability costs at most $|I|+2$ trials. Decreasing the original
distance at the chosen edges suffices simultaneously across
regions. No public randomization of the retained laws is needed.

## Application to the stationary comparisons

P supplies a common sequence terminating from all starts.
The strictly positive initial weights imply that a bounded-visit
state is an isolated singleton of the divergent graph and its
departure count is at least its initial mass. Its limiting
departure hazard is positive. At every state in a divergent-visit
part the limiting product stays, and the group argument gives
minimal switch laws. The actual terminal-value martingale is
constant in the limit along divergent edges by its squared
increment estimate. Telescoping over stretches gives harmonic
means $u_C$ even on parts of zero scaled duration. Here ordinary
integrability of visits at each index suffices. Every union
must have positive limiting outflow by the initial mass and
eventual termination.

In the proposed reweighting system, bounded-visit states acquire
the direct rule by the new product tests. In the other parts
$w_C\ge x_C$ retains travel and the bound on each trial's base
product. The new solo tests and harmonic equations then supply
the remaining graph conditions, with the same path-preserving
compression as above. Any nonempty retained closed collection
would solve at least one live start, giving the stated
infeasibility. In the two-player illustration, retaining the
first solo exit gives its mover zero and the other player one,
consistent with (3). Changing the weights need not preserve
the original stopped law.

## Maximizing the first three coordinates

Immediate quitting guarantees discounted payment at least $-d$
for each player, and against perpetual waiting by all opponents
this is optimal. For any fixed profile the limiting expected sum
of the first three averages equals the desired solo probability
minus three times the nonarrival probability. Thus one is an
upper bound. The three block-start means solve the contraction
with first identity $e_1=(R_3+e_2)/2$ and its cyclic versions.
The active coordinate vanishes throughout its block, so all own
increments vanish. Acting alone to quit gives zero to the mover,
and opposing quits have probability at most $1-2^{-1/n}$ per
stage. The resulting one-step error tends to zero, including for
player 4. Starting at intermediate times samples a dense mesh
of each side as $n$ grows. V gives the claimed solutions.

For arbitrary maximizing approximations both unwanted terminal
mass and nonarrival vanish. At a surviving history of probability
at least $e^{-L}$ the conditional bad mass and the one-step
violations are uniformly small. Quitting by player 4 tests the
chance of any other quit, and player 4's own quits are unwanted.
Together these force a vanishing mesh on every bounded interval
of negative log survival. The intervals cover each such compact
set eventually because the final survival probability tends to
zero. Repeated survival times leave the conditional vector
unchanged.

The displayed recursion follows by first-step conditioning.
The missing part of the three fractions has integral tending
to zero by the lower survival bound and $-\log(1-p_k)\le2p_k$
for small $p_k$. The action variance of each of the first
three players bounds the weighted sum of squared own values
at that player's solo exits, since the conditional terminal
payment on quitting is zero to that player. Uniform Lipschitz
bounds and the vanishing mesh transfer the resulting integral
estimates to the interpolations. Limits of the primitives of the
fractions preserve integration against continuous functions by
step approximation. The limiting fractions therefore sum to one,
are nonnegative and satisfy $\lambda_i U_i^2=0$ almost everywhere.
The ratio of the recursion factor to the log-time increment
converges uniformly to one, giving the stated differential equation.

Continuity excludes the interior. On the first open side only
$\lambda_3$ can be positive, and $U_2'=U_2+1$ gives a complete
traversal in $\log 2$ with the indicated orientation. The other
sides follow cyclically. At $e_1$ a stationary derivative would
require $e_1$ in the segment joining $R_2,R_3$, impossible since
the last two coordinates cannot both vanish there. The same
argument applies at both other vertices. A Lipschitz path has
zero derivative almost everywhere on any vertex level set, hence
these sets have zero measure. Complete traversals have positive
fixed duration, excluding accumulation and any delay. This proves
uniqueness from the initial target and local uniform convergence
of the sequence. A full period approaches points outside any
fixed finite $W$ with survival bounded away from zero. Thus (1)
fails at every maximizing target. Player 4 quitting alone with
the others waiting gives the separate zero solution.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The payoff target precedes accuracy. A single profile and
threshold per accuracy cover all sufficiently long horizons and
all unilateral behavioral replacements. This review involves no
Lean verification or action padding.
