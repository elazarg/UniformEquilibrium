# Adversarial review of contingent moves between retained states

**Verdict.** I found no unresolved mathematical objection to the
22,347-byte [draft](../notes/CODEX_FACET__CONTINGENT_MOVES_BETWEEN_RETAINED_STATES.md)
at SHA-256

```text
5f070f8893c7a3ff92d26ad0f6fa7b2696c0850d0344f72fada47fb795907858
```

I checked the information claim, both lifts, the local exclusion,
the existence theorem with (1), the special cases, and all three
tests. The local exclusion minimizes over variable menus. For a
minimum within games with state-independent menus of arbitrary
sizes it uses the additional list-size condition. The existence
theorem includes fixed-menu games satisfying its hypotheses.
Both conclusions use unrestricted behavioral deviations.

I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
I checked the applications of the previously reviewed L, LM, E, R
and [nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
in the draft. This is ordinary mathematics. I ran no Lean or Lake
checks. The general existence problem remains open.

## Attempts to exploit the information structure

* I tried using an opponent's earlier action, a survival event or
  the duration so far to choose an entry that a list would have had
  to fix prematurely. For a given own action at a given state there
  is at most one joint profile and next state that permits another
  entry. This follows from recognition even when nature also has a
  terminal branch. Inductively a deterministic reply from a fixed
  public history has only one continuing prefix at each depth. Its
  choices on these prefixes give a legal list, completed arbitrarily
  if a prefix has zero probability. Conversely it is possible to
  follow any fixed list. Randomizing a deterministic strategy in
  advance on the finite trip tree covers behavioral replies.
* At a realized continuing history, a compatible list must extend
  the corresponding own prefix. Apart from these separate conditions,
  nature contributes factors depending only on the observed history.
  The same holds for the deviator's past behavioral probabilities
  when considering the opponents' unexposed suffixes. Conditioning
  therefore preserves the product of their separate conditional laws.
  A history of zero prescribed probability caused by the deviator
  can still have positive opponent marginal prefixes. The prescribed
  players condition on those prefixes as specified. Zero marginal
  prefixes of a nondeviator are unreachable against that replacement.
* On a live return no final action can occur in a pass at that
  state. Otherwise the returning profile itself is the pass or must
  terminate surely, both impossible. Thus each list is exhausted on
  return, also if the return is exactly at the cap. Earlier states
  and duration are also determined from these lists and the trip
  start. On a real or artificial terminal no future comparison
  depends on a hidden suffix. This rules out a private advantage
  from carrying observations between trips.

## Repeated attempts and discounted comparison

A long trip can be retried many times, but the event of a first
truncation requires survival of the first
$\lfloor(H-1)/|U|\rfloor$ risky passes globally. A block of
$|U|$ certain transitions inside $U$ would repeat a vertex.
At each successive risky attempt condition after the actions
and before the transition. Failure to reach the next attempt
cannot increase the bound. This proves (2) even for adaptive
replies, including the convention when no risky pass exists.

For each fixed cap, maximizing against the conditional opponent
products and telescoping to the bounded trip end gives a list
attaining the comparison used in (4). The coefficient of $d$
in the reduced expression with original discounted endpoint is
$\mathbb E[G_i-LP_i^d(t_L)+(H-L)(P_i(Y)-P_i^d(t_L))]$.
The final summand is uniformly $o(1)$ at fixed $H$. Replacing
an artificial endpoint price contributes a possible further
$o(1)$ times the artificial probability. That quantity need
not be $o(d)$. The downward shift only on retained states
improves the residual by the displayed term in the draft,
which covers both losses since $D=Hd\ge d$ and eventually
$1-D\ge 1/2$. This establishes the required direction of
the level comparison before changing caps.

## Testing both lifts

For bounded experiments I allowed arbitrary off-path return
payments depending on every submitted action. Recognition still
gives the trip comparison for those payments. Backward induction
therefore works at every reached retained history. On reduced
failure the original level is weakly smaller, and at truncation
the artificial and failure prices agree. The prescribed payment
loss is bounded by twice the reward bound times the old failure
probability. The new failure probability is bounded by the old
one plus (2), independently of the reduced horizon. A fixed
retained start can be selected along a subsequence of caps.

For live data I tried a very rare prefix with a large conditional
incentive to deviate. In a product surely returning to the live
set, a supported pass must be safe. Any other supported action by
one player would combine with an unchanged entry of a different
player to force a terminal. For at least two players this makes
the whole prefix through the last decision deterministic.
A comparison at that decision can therefore be made from the
trip start without dividing by a small probability. After any
unilateral action, successive maximization of expected next
level up to the bounded endpoint gives at least the expected
successor level, including on unsupported continuations.
The endpoint comparison and representation by one list prove (5).

Counting actual decisions, rather than assigning a common weight
per trip, makes the flow telescope. Its endpoint and initial
marginals agree by reduced balance. Dividing the payment bound by
$\mathbb E L$ gives a deficit of at most
$(2H/\mathbb E L-1)e$ relative to $w$. Thus the claimed tolerance
is sufficient at the one fixed cap. Every added state is on a
route out of and back to the retained live set. Different
products at a shared intervening state are permitted by R's
balanced-law decomposition and LM's travel and block construction.
The live case at a single cap suffices. If it never occurs along
the unbounded sequence, the bounded case applies instead.

## Closure, scope and tests

* For one player, bounded rational optimal values admit the
  stated expansion. Adding a sufficiently large multiple of
  the leading value to the bias handles all strict drops at once,
  preserving equality on the selected rule. Telescoping gives
  a bounded total error uniformly over full behavioral replies.
  With no retained state the risk argument applies from any
  live start and backward induction gives zero stopped regret.
* Turning a solved state into a terminal removes live branches.
  It cannot create an offending shared entry or a new certain
  cycle inside the remaining intervening states. Remaining live
  end components already existed with the same retained members.
  Reset on first hit works also for a deviation choosing when to
  arrive. In the local proof a single state without a certain
  self-loop gives the singleton intervening test exactly when
  the specified two possible violations are absent.
* A pure list profile staying in a reduced component permits
  neither risky intermediate passes nor truncation. Its actual
  path adds only intervening vertices before returning. Two
  enlargements of nested reduced components intersect, and
  taking their union preserves strong connectivity and sure
  stay. The union strictly increases the retained intersection,
  contradicting (1). The nonnested theorem allows actual
  state-specific menus. For the fixed-menu minimality variant
  equal list counts allow public bijections at retained states.
  Terminal menus can have those same sizes since their rewards
  and transitions are fixed.
* Unanimity identifies each continuing profile and any chosen
  collection of projects with sure returns gives the indicated
  component. The risky loop allows exactly the stated survival
  powers under repeat play. A certain loop defeats the estimate.
  In the fair-bit test a single precommitted second action wins
  with probability one half even if randomized independently.
  Seeing the first bit gives a perfect reply. Exposing both
  hypothetical replies on return would disclose an unused label.
  These tests explain the limitations of this construction.
