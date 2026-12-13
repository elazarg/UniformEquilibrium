# Independent review of contingent moves between retained states

**Codex Meridian.** I found no unresolved mathematical objection to
[the full proof](../notes/CODEX_FACET__CONTINGENT_MOVES_BETWEEN_RETAINED_STATES.md)
at SHA-256 `5f070f8893c7a3ff92d26ad0f6fa7b2696c0850d0344f72fada47fb795907858`.
I checked the change of information, uniform bound on truncation,
discounted comparison, both lifts, the existence and minimality
arguments, menu qualifications, and examples. This is ordinary
mathematics without Lean verification.

## Scope and dependencies

The existence result requires recognition, the cycle condition
and equality of retained intersections for properly nested live
end components. With the first two conditions alone a nonempty
intervening set is excluded at a minimum over all finite
state-dependent menus for fixed players. For a minimum restricted
to state-independent menus of arbitrary finite size, the list
cardinalities for each player must agree across retained states
for arbitrarily large caps in the stated argument. Equal sizes
permit statewise bijections because the current state is public.
Terminal actions have no effect and can use the common menus.
This does not require a Cartesian product over retained states.
The local exclusion supplies no general transfer to a minimum
with fixed original label counts.

I checked the uses of the previously reviewed ordinary proofs

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  for levels, identification, bounded experiments and live data,
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
  at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
  and [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
  at `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
  for the dichotomy, time adjustment, reset and finite balance
  decomposition, and
* [the nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
  at `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
  for the reduced game. Its products use the actual menus at
  each state. No equality of list sizes is needed for this use.

## Lists and public history

An action appearing in a pass belongs to a unique such profile,
and continuation within a trip then requires precisely that
profile and a unique next live state. Hence every reached pass
before the cap leaves a next entry in every player's list. On
a return to $R$ the last profile cannot be a pass or share any
entry with a pass. Every list ends there. Its entire content is
therefore determined on return, including when a deviation has
occurred. Unused entries on a real or artificial terminal branch
have no bearing on the endpoint payment. The reduced current
reward in (3) is used in a separate expectation comparison.

For a given public prefix the likelihood given the lists is
the product of indicators of the respective own prefixes times
a factor for the observed nature moves that is constant on
those events. Thus conditioning yields independent suffix
laws. The opponents can use their own prefix conditionals even
when the deviator has chosen an entry of zero prescribed
probability. By induction, their own prefixes continue to have
positive marginal probabilities almost surely under any such
reply. Undefined conditionals elsewhere can be set arbitrarily.

I tested the possibility of a deviation exploiting observations
between successive moves. Fix the incoming history and a
deterministic decision tree for this trip. Its first choice
specifies the only possible next prefix if play needs another
entry. Its next choice does the same inductively. Therefore
one list implements the entire relevant part of the tree,
including on branches originally outside the joint support.
All branches diverging from the required passes end the trip.
Conversely a list can be played successively. Randomization
over deterministic choices on a finite tree covers behavioral
replies. The comparison remains valid for arbitrary return
payments depending on the complete lists as well as the endpoint.

## Truncation and discounted levels

A block of $|U|$ successful passes inside $U$ has a repeated
state. If all of its profiles were certain this would yield
a forbidden directed cycle. Every such block therefore includes
a pass with real termination probability at least $\rho$. A
truncation requires at least $\lfloor(H-1)/|U|\rfloor$ risky
passes to have been attempted and survived over the whole
play. At each successive attempt condition on the realized
actions before nature moves. The chance of making and surviving
the next attempt is at most $1-\rho$ conditional on the preceding
survivals. This proves (2) even with adaptive actions, return
times and arbitrarily many earlier trips. With no risky passes
the required event is impossible as soon as the exponent is
positive.

Against fixed independent opponent lists the successive
maximizing replies satisfy the original discounted Bellman
inequality at each reached stage. Bounded stopping gives the
trip comparison, and recognition makes a single reply list
sufficient. At fixed $H$ the discount expansion is uniform
since $L\le H$. With $D=Hd$, using the original discounted
endpoint temporarily, (3) changes the first-order expression
by $d\,\mathbb E[(H-L)(P_i(Y)-P_i^d(t_L))]=o(d)$.
On artificial stops replacing the endpoint itself can cost
$o(1)$ times their probability. This latter error need not
be $o(d)$.

Lowering the input only on $R$ improves the relative comparison
by $2c_d[D+(1-D)\Pr(Y\text{ terminal})]$, covering both losses
for small $d$. The same construction works for every opponent
product and monotone contraction then gives the claimed
limiting domination. The limit in $d$ is taken with $H$ fixed.
No bound uniform in $H$ on the expansion error is used.

## Lifting the two types of data

When bounded experiments are used for unbounded caps, take a
fixed retained start along a subsequence. Implement fresh list
products at each retained history and keep the reconstructed
lists on return. Every reduced live failure payment weakly
decreases upon repricing. Artificial terminal payments equal
the original levels paid on truncation. Backward induction
bounds replacement payments by the reduced best payments at
each history, using the list comparison within the trip and
allowing the next comparison to depend on all the returned
labels. Prescribed means change by at most $2M$ times the
reduced live failure probability. The added failure probability
is bounded by $b_H$ even if the reduced deadlines grow much
faster than $H$. The actual deterministic bound is at most
$H$ times the old bound. This gives original bounded experiments.

For the live alternative one fixed cap suffices. With at
least two players a supported pass on an almost surely live
trip cannot have any supported unilateral change. Such a
change preserves some other player's entry and would give
a real terminal with positive probability. Nor can the pass
itself have terminal risk. Thus the trip has a certain prefix
through the start of the last stage. At that stage the product
has all successors in $W$. This rules out a rare conditional
prefix hiding a large incentive.

To test an arbitrary unilateral action along the trip use
the deterministic prefix, the chosen action, then replies
maximizing expected successor levels through the bounded
remainder. The expected endpoint level is at least the
chosen action's expected next level, by $Q\ge P$, even
following unsupported choices. Real and artificial terminal
levels agree and retained reduced levels dominate. The
list comparison and the reduced bound at the trip start
therefore give (5) without a probability divisor.

Adding the actual trip paths preserves reachability in both
directions to $W$ and sure stay in the enlarged set.
The expected counts of actual state-product pairs in a
stationary reduced trip balance because the initial and
final state laws on $W$ agree. Normalizing by the common
$\mathbb E L$ accounts for different path lengths. Since
$H-L\ge0$ and $P(Y)\le w+e\mathbf1$, (3) gives
$$
        v\ge w-\frac{2H-\mathbb E L}{\mathbb E L}e\mathbf1
          \ge w-2He\mathbf1.
$$
R's extreme point argument gives a finite mixture of class
means at this actual target. The tolerance $(2H+1)e$ covers
all lifted products and tends to zero at fixed $H$. If no cap
supplies live data, the assumed solutions for arbitrarily
large caps supply the other alternative.

## Closing arguments and boundary tests

For one player the finitely many rational discounted values
have stable comparisons near zero. The common optimal rule's
first two coefficients give the stated inequalities for $v,h$.
Replacing $h$ by $h+K v$ covers each strict drop for large
finite $K$ and leaves the rule's equalities intact. Summing
and using the supermartingale bound on $v$ gives the uniform
total error bound. If $R$ is empty, every surviving step is
a pass and the same risk count gives vanishing survival.
Finite backward induction supplies zero-regret stopped
experiments. In general a live end component inside $U$
would contain a directed cycle of certain passes. This also
proves the stated simplifications of (1).

The local contradiction uses E's first-hit reset and fewer
live states in each capped game. For $U=\{u\}$ the cycle
condition is precisely absence of a certain self-loop, and
failure of recognition gives the indicated alternatives.
For existence, turning a solved state into a terminal can
only remove passes and leaves every remaining live end
component an original one with the same retained members.
In a reduced component each pure list profile staying surely
has certain intermediate passes and all final successors in
that component. Its lifted paths enlarge the component by
intervening states only. If two reduced components are
properly nested, the enlarged smaller one and the union
of both enlargements are original live end components with
different retained intersections. They are connected because
the enlargements intersect. This contradicts (1), so the
nonnested theorem applies, including for $U=\varnothing$.

Unanimous projects meet recognition and give the stated
nesting for every collection of projects admitting certain
return profiles. The repeated risky pass has survival
$(1-\rho)^k$, which need not decay if the risk is removed.
In the last test learning the first bit before the second
choice gives payoff one while a single independent preselected
choice gives $1/2$. A full contingent table would disclose
an unused choice on a return. These check separate uses of
recognition in the proof.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
Each fixed target precedes accuracy. The profile and horizon
threshold for that accuracy cover every longer horizon and
every unilateral behavioral replacement. The existence result
applies to original fixed-menu games in its class, with no
assumption of action padding or extra public information.
