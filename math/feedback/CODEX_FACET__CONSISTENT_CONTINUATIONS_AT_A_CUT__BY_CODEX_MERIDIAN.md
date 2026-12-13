# Independent review of consistent continuations at a cut

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__CONSISTENT_CONTINUATIONS_AT_A_CUT.md)
at SHA-256 `e77d4c94f7f9b39b7549501ff8daa5505fa1e294ff79525bc2b254abcb3e5c34`.
I checked both directions of the pair recursion, the upper bounds
obtained by iteration, the rare-hazard criterion, transfer, minimality,
the controller argument and the example. I used these previously
reviewed proofs and checked their applications here.

* [D](../notes/CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md),
  `573e19470b3d281702e3a60a793d6218ceb5a24f9329d15e19b1a61ce7632f65`,
  for the level comparison, interval test and transfer estimates.
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for finite tests, conditional lower replies, conversion to uniform
  approximations and the consequence of nonarrival.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for identification and uniform punishment.
* [Stopping on action profiles](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`,
  for the two minimality choices.
* [The high-level theorem](../notes/CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md),
  `e5c50b8797aeb15986c20f565aea4e3a226d875d6dec2a800191b9a5356d0bea`,
  for existence when the modified game excludes both patterns.

## Scope

The claims concern finite signed games with simultaneous independent
behavioral choices given public realized states and actions. New
terminal labels identify positive live triples and pay at least the
original successor levels from the next stage on. Exclusion of (4)
at every source with compact upper bounds on the actual solution
sets preserves each cut-game target at its original live start.
The controller hypotheses give this transfer, and existence follows
when the cut game has solutions, in particular in the stated
single-destination class.

A target is fixed before accuracy. A profile and threshold per
accuracy then cover all sufficiently long expected finite averages
and all unilateral behavioral replacements. The observed start allows
one to combine the prescriptions and take a maximum threshold.
For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. I did not run Lean.

## The two fixed points

A fixed common generalized limit commutes with finite conditioning,
so the prescribed means form a martingale. Restarting after a
fixed public history changes the bounded averages by a vanishing
prefix error. At a positive-probability history descendant support
is exactly the support of the fresh continuation. At a null history
every descendant remains null and only the level can be claimed
at a test stop.

The supremum in (2) needs no common bound for all tests. To approach
the one-step value choose near-optimal tests separately after each
of the finitely many children and take the largest of their bounds.
Immediate stopping is dominated because the next best values dominate
the levels everywhere and the prescribed conditional means on support.
Use the limiting Bellman inequality for the former and prescribed
averaging for the latter. The reverse bound follows by conditioning
any continuing test on its first action and child. Thus (2) holds
even off path. The conditional expected loss of $e$ is exactly the
sum of the one-stage best-reply excesses at the child values $B$.
Telescoping to bounded depth and stopping at a first violation yield
both bounds in (3). Their infinite versions use monotone limits.

The pair sets $X_s$ are compact by choosing one sufficiently accurate
profile per term in a converging sequence of pairs. Immediate stopping
puts their vectors above $P'$. LM converts the limiting first coordinate
to a uniform solution. Conversely a sequence implementing a solution
passes the finite tests and has a subsequence of converging arrival
probabilities. This gives exactly the asserted projection. The argument
does not require LM's conversion to preserve the arrival probability.

For $X\subseteq\mathcal T(X)$ every child with positive limiting
probability has vanishing conditional error by (3). Its $B$ and $V$
have the same limit. The conditional means and eventual arrival
probabilities give a pair in the appropriate $X_t$. Root regret tends
to zero. Taking limits and lowering all unused live payments to $P'$
preserves the prescribed output and cannot increase any deviation.
For the converse paste profiles approximating the prescribed pairs.
On a unilateral unsupported action its owner is publicly identified.
Against L's punishment every finite prefix test with only the level
option is capped to the punishment accuracy, since pasting LM's lower
replies at its finitely many stops would otherwise violate the uniform
cap. Supported actions lead only to positive prescribed histories
almost surely. At those histories the conditional tests use the
chosen continuation profiles. The first-stage Nash inequalities
therefore control every test, and finite averaging gives both desired
limiting coordinates.

For compact input families the operation preserves compactness and
decreasing intersections. Passing to fixed supports before taking
limits allows every surviving branch choice to converge in the
nested compact sets. The same lowering of unused prices treats loss
of support. Hence iteration from the full boxes gives the greatest
fixed point. It can strictly contain $X$. The forced zero-reward
self-loop, left live while another transition is cut elsewhere, carries
all the displayed vectors in the iteration and only zero as a solution.

## Rare arrival, transfer and smallest counterexamples

The reach-weighted sum of new hazards is the eventual new arrival
probability, even with infinite expected duration. Discarding the first
violation of $e\le\lambda$ and everything after it loses at most the
violation probability. Discarding $c>Kb$ then loses at most $1/K$.
The remaining sum of reach times $b$ is bounded away from zero.
Against these weights the mean of
$$
 \frac{D_s+\Pr(\text{child violates}\mid h)}{b_s}
$$
tends to zero, since the child events count disjoint first violations
and total regret is bounded by (3). Selecting a history approaching
this bound works for countably many histories. Unbounded depth of
the chosen histories is harmless because each conditional profile
can be restarted exactly for the generalized evaluation.

The good children have $B$ uniformly close to the solution sets by
compactness and $\|B-V\|_\infty\le\lambda$. Otherwise a subsequence
of fresh profiles with vanishing errors gives a contradictory pair
in $X_t$. This also excludes good children at states with empty $X_t$
for sufficiently small tolerances. The bad child probability is
$o(b_s)$. No modification of the actual child values in the regret
calculation is needed. Thus (4) is necessary at some source if new
arrival persists.

For positive limiting new hazard, supported live prices in the
limit belong to the closed bounds. Lowering other prices gives an
exact Nash product. With actual solution sets one may choose a pair
over each supported price and use (1). For finite outer bounds the
diagonal argument needs one common bound on $c/b$. Nested compact
projections approach their intersection, which is the projection of
the nested intersection by compactness of the fibers. Enlarging the
distance tolerance alone leaves the relative regret intact.

Excluding (4) gives vanishing prescribed first-cut probability. The
identification error is unconditional under each replacement, so
D's stated upper error and the prescribed comparison hold with no
arrival assumption under deviations. Selecting the original horizon
threshold after the punishments proves transfer of the same target.
In a smallest counterexample every cut lowers the second count. A
modified live solution with vanishing arrival at any terminal would
already transfer by this last estimate. LM therefore excludes persistent
nonarrival along vanishing-test-error profiles. A pair with zero new
arrival would now yield bounded stopping experiments reaching old
terminals with probability tending to one. At new or unfinished
stops the original level is bounded by the corresponding test payment.
Appending punishments yields a forbidden original solution. Finitely
many compact pair sets give a positive common lower bound for the
fixed cut and prices.

## Controller test and example

At each opponent product, some reply strictly beats each controller quit, since each assigned payment
dominates the original successor level. For (5) take a minimizing
negative gap over the compact projections. With no mark the guaranteed
quit contradicts minimality. If the minimizing player always quits,
the controller faces sure termination and the presence of a maximizing
mark forces only marks by condition 3. Switching to continuation
then gives at least the required bound. Otherwise use a supported
continuation. Every uncut live child it reaches is supported, hence
has the successor lower bound or inherits a gap at least the same
minimum. The controller's mark still has positive conditional
probability, giving strictly more than the proposed negative-gap
value. This proves (5).

A marked action carrying at least $b/k$ has pure regret $o(1)$.
The finite strict loss on continuing opponents then forces opposing
quit mass bounded away from zero. Thus $c=O(b)$ implies positive
limiting $b$. In the resulting exact Nash product the controller
continues. A quitting noncontroller also continues with positive
probability since $b>0$. That supported continuation gets at least
its quit bound everywhere in expectation and strictly more upon a
cut, an event of positive conditional probability by independence.
This contradicts optimality of quitting. With at most one remaining
live destination per state, each live end component is a directed
cycle with no nested proper live end component, excluding both patterns.

In the example the original levels follow from Wait, Stay, Quit at
$t$ and Burn. The price $(0,2)$ preserves the first player's level
one at $s$ and the second player's level zero there. The choice
$d_2(s)=1$ meets the hypotheses. In the original game Burn after
a deviation from Quit caps player two at zero. Against Quit the
prescribed terminal payoff maximizes player one's return.

For any $(l,r)\ge(0,0)$ D's proposed Wait continuation lies in the
intervals by the always-Stay and Burn bounds. When $l\ge1$ pure Switch
against Stay is Nash, including the tie at $l=1$. For $l<1$ the given
probabilities give the two controller choices payoff one and both
opponent choices payoff $r/(1+r)$, including $r=0$. In every case
positive cut mass and zero regret defeat D's interval test.

Finally the recurrence in the example solves to
$$
 z_k=1-\frac1{2^{k+1}-1}.
$$
The displayed mixed witness using the depth-$k$ continuation switches
with probability $1/(2^{k+2}-1)$ and quits with probability $1/2$.
It gives the next vector $(1,z_{k+1})$ and some allowable probability
coordinate by applying the pair operation. Thus its old-to-new hazard
ratio is $2^{k+2}-1$, unbounded despite exact indifference at every
finite depth. This verifies the relevance of the fixed ratio bound
in the diagonal argument. I found no additional strategic premise
within the stated scope.
