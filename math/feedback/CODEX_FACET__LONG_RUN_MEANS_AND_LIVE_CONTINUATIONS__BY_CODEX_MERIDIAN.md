# Independent review of long-run means and live continuations

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary reduction](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
at SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`.
I checked both directions of the equivalence, the finite-test version,
the live implementation, the path and occupation arguments, the
stopping-history estimates and the statewise consequences. I used the
following previously reviewed sources and checked the relevant arguments.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for the discounted levels, counter estimates and staying implementation.
* [Finite public identification](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
  `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`,
  for the finite inequality extended to countably many histories in L.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for the definition of finite experiment cost, here using L's levels
  at live failure and the actual signed terminal payments.

## Scope and quantifiers

For a fixed start and target in a finite game with public states and
realized actions, independent behavioral choices and bounded signed
rewards, the theorem gives an equivalence with approximate equilibrium
for a common positive linear extension of the limit applied to sequences
of **expected** averages. One may choose a different functional for
each accuracy if it is common to all coordinates and replies at that
accuracy. The target remains fixed. The conclusion permits changing
the profile and chooses one profile and threshold per accuracy for
every longer horizon and every unilateral behavioral replacement.
The proof imposes no restriction on live end components.

On fixed menus I compared the conclusion with
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`
and the existential target in `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`.
The reduction leaves the construction of passing profiles in general
open. This is a mathematical review without a Lean check.

## Finite tests and the conditional values

A norm-one extension of the limit preserving the constant one is
positive by applying the norm bound to $1-z$ for $0\le z\le1$.
It ignores finite initial discrepancies, so the forward implication
follows even if an arbitrary finite prefix violates an inequality.
The same reasoning applies after restricting to a common unbounded
subsequence tending to infinity with a single profile for that accuracy.

For the converse, the second use of L's counter is valid. Against any
given opponents one can choose a pure maximizing action after each
history for the counter's current discount. The specified opponents
give a product at that history, so the conditional Bellman expression
is at least the discounted minmax. The derivative bound in L is
unchanged on changing signs of the scalar functions. The same drift,
summable expected discounts and bounded expected clipping give a
single long-horizon lower reply. This reply may depend on the opponents'
strategies. It uses no observation of their current random choices.

A stopped prefix has finitely many leaves. At a leaf of positive
prescribed mass resuming the prescription gives the specified conditional
law. At any leaf one can instead use the lower reply against those
remaining opponents. Pasting these replies gives one behavioral change.
Adding the fixed prefix and omitting the corresponding last dates
changes the average by at most twice the payoff bound times prefix
length divided by horizon. Thus no shift invariance of the functional
is needed. Finite linearity and positivity give the finite-test bounds.

Under prescription finite conditioning makes the history values a
bounded martingale. For (2), approximation of a measurable event by
a cylinder event in symmetric-difference probability $r$ changes
each side coordinate by at most $Mr$, uniformly over all horizons
on the right. This gives the identity without moving the functional
inside a path integral. For (3), stop just before a first violation
through a fixed date, or at that date if none. The stopped value
has expectation $U_i$ by bounded stopping. On the violation branch
replace it by a maximizing action followed by the level payment.
The gain is at least $a$ times the branch mass. The finite test allows
this extra stage, even if the successor has prescribed probability
zero. Increasing the date and taking the union over players gives
the stated bound.

## Rare transitions and occupation measures

The countable basis in the recurrence argument handles products
selected after seeing a whole path. Each relevant indicator is known
one stage later and its conditional probability is known before the
stage. With cumulative conditional sums $S_n$, the normalized
differences have total expected quadratic variation at most one,
since $\sum_n (S_n-S_{n-1})/(1+S_n)^2\le1$ pathwise. Martingale
convergence followed by Kronecker's lemma or summation by parts gives
both directions of the recurrence criterion simultaneously for the
countable list.

A limit product along visits stays in the recurrent set because
each of its supported profiles has probability bounded below in a
neighborhood. For any infinitely recurring pure profile $u$, choose
a product limit along its occurrences. In a small basis neighborhood
each combination obtained by retaining some entries and replacing
the others by supported actions has conditional probability bounded
below by a fixed positive multiple of the probability of $u$. This
uses independence coordinate by coordinate even when some original
probabilities vanish in the limit. Thus all its possible successors
recur. Adding small independent masses on the entries of $u$ stays
in the recurrent set and retains the unilateral inequalities with
the extra slack. The allowed graph includes all infinitely traversed
edges and is strongly connected.

As a stress test let two states switch exactly on a simultaneous pair
of attempts, each independently made with probability $1/\sqrt n$ at
stage $n$, and give zero rewards. The conditional switch probabilities
sum to infinity and both states recur. Every limiting product stays
at its own state. Discarding rare moves would lose both communication
edges. The independent additions recover them. A possible successor
outside the recurrent set from a single attempt would also have to
recur by the above argument.

The bounded martingale difference laws for transitions and payoffs
hold before partitioning paths. Hence subsequential empirical limits
are balanced and reproduce the chosen payoff limit even within a
positive-mass part. At each state with positive mass a finite mixture
of products preserves the joint vector of transition means and rewards.
Balance forces each positive entry to transition only to positive-mass
states. For $k$ such states the balance equations on the positive
columns have rank at most $k-1$, and normalization adds at most one.
At an extreme point there is exactly one product per positive state
and a single closed irreducible class by stationary decomposition.
Thus the required hull contains every subsequential payoff limit.
This avoids assuming an empirical average of products is a product.

Distance to this fixed closed convex hull tends to zero almost surely
on the part. Bounded convergence and convexity transfer that statement
to conditional expected averages. Applying any separating linear
functional and then the common positive generalized limit puts the
conditional expectation of the martingale limit in the hull by (2).
The grid cell gives the required approximation to its representative.

To test commonality, let two binary players stay at $00$ and $11$,
earning $(1,0)$ and $(0,1)$ respectively. Mismatches terminate for
zero with zero current reward. Prescribe alternating deterministic
blocks of these two profiles with lengths $2^{2^n}$. A unilateral
change cannot improve any horizon. Every common linear evaluation
lies on the segment of total payoff one. Taking separate coordinate
upper limits gives $(1,1)$, impossible even for prescribed delivery.
This also illustrates why the hull is implemented by time sharing.

## Returning to the uniform inequalities

The limit Bellman equation gives $P_i(s)\le Q_i(s,q)$ at every allowed
product. This supplies the level bounds throughout $B$ even with
different state levels. Repeated rounds with rational block lengths
and resetting at a common state have independent identically distributed
durations and rewards before alarms. Prescribed trips have geometric
tails. Long blocks make the ratio of expected totals approximate the
target, and the strong law makes late realized-average failures rare.
Summable timeout bounds control all trips jointly. Until an alarm,
supported moves remain in $B$. At an unsupported move, average the
successor level conditional on the history and the player's own move
before observing the other actions. Correctly assigned alarms cost
at most the level plus the punishment accuracy over long tails.
The triggering stage, initial untested prefix and short tails give
bounded total errors. Wrong assignment has unconditional mass at most
$2(|I|-1)\sqrt b$ by L, which yields the stated $e(b)$ after increasing
the threshold. No travel-time bound under a replacement is required.

The finite public identification proof uses the leaf probability
identity for two replacements, valid also on prescribed-null leaves,
then pairwise minimax, rounding and a union bound. The countable alarm
version follows by taking a diagonal subsequence of deterministic
assignments on finite truncations. All finite partial sums of the
error obey the same bound for every replacement. This covers both
the live tests and the final finite failure set.

A late deterministic date gives high prescribed probability of
arrival or an available continuation. The actual decision depends
only on the finite history, without conditioning play on which
infinite-path event will occur. Any matching pair works. Declaring
every prescribed-null history a failure keeps the choice of $V_i$
legal. The prefix test for a replacement pays $V_i$ on success and
$P_i$ on failure. Correctly assigned failures therefore cost at most
$a$ beyond the test, even when failure is frequent under the change.
The wrong-assignment contribution is at most $4M(|I|-1)\sqrt\delta$.
On prescription the failure cost is at most $2M\delta$. Adding the
prefix and $2a+e(3a)$ continuation errors gives the displayed bounds.
They vanish with $a=\sqrt\epsilon$. The fixed target and Nash
inequality follow by the triangle inequality.

If nonarrival stays positive along a sequence of passing profiles,
a positive-mass live part persists at each sufficiently accurate
step. Extracting a common state set and limiting representative gives
a live solution from every state in that set with vanishing prescribed
probability of ever reaching a terminal. Conversely, absent such a
solution, from **each start admitting a uniform payoff** one can
truncate at deadlines with vanishing prescribed nonarrival mass.
The all-level test supplies the cap and immediate stopping bounds it
below by the initial level. The stopped mean differs from the generalized
mean by at most twice the payoff bound times the failure mass. This
gives the asserted vanishing finite-experiment costs. Finally, if no
uniform payoff exists at a fixed start, compactness of the means
excludes arbitrarily small test errors even with varying common
functionals. There is no asserted uniform bound on test length.
