# Adversarial review of one player forcing termination

**Verdict.** Restricting the stopped-payment bound to live
starts resolves my objection. I found no remaining mathematical
gap in the 22,831-byte [manuscript](../notes/CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md)
at SHA-256

```text
e83eb97f23d2a58cc6971ec562f788efa37d1131790eb0b5f839c9888d0db23a
```

I checked the necessary switch configuration for every limit
of the stated stationary comparisons under the absence of
a trap for $j$, the deletion test, both all-start conclusions,
the maximizing-start conclusions including mixed terminal
hazards, and the examples. The test uses an end component
of the limiting **vector** classes. The existence of one such
configuration does not imply failure.

For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
I checked the uses of
[L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
and [W](../notes/CODEX_FACET__WHICH_CURRENT_REWARDS_CAN_MATTER.md),
SHA-256 `1f929b914098bb9b60c28ca70e8adfd94aaf57be862f9f904ade0388cd263bdd`.
This is an ordinary mathematical review. I ran no Lean or Lake
checks.

## Deletion and stationary comparisons

Failure of deletion on $D$ would give a pure opposing profile
at each state keeping all replies in $D$. Maximizing $P_j$ on
$D$ gives a trap, since any positive mass on a nonmaximizer
strictly reduces the expectation. With deletion, let $\kappa$
be the minimum positive pure transition probability and $a$
the largest menu size of $j$. Conditional on any history the
probability of moving to an earlier rank or a terminal is at
least $\rho\kappa/a$, by averaging over the simultaneous
opposing profile. Thus even opponents adapting to every past
draw cannot reduce the block termination probability below
$(\rho\kappa/a)^{|S|}$. For the converse with constant low
live reward, uniform play against the discounted minimizers
has a uniformly bounded expected absorption time. The
discounted live prefix then has weight $O(d)$, proving the
lower bound by the minimum terminal payment in the limit.
The strict gap against a trap's fixed holding products would
instead bound the highest discounted level there by $c$.

For fixed $\rho$, uniform truncation gives continuity even
at the boundaries of the unrestricted opponents' simplices.
The one-step maximizing maps have linear objectives in the
new marginal with the input continuation held fixed, giving
Kakutani's hypotheses. The constrained best reply loses at
most the forced mass times the full spread $2M$. Only for
$i\ne j$ does every positively used action automatically
maximize the unrestricted comparison at that index.

For $i\ne j$ a reply maximizing next $P_i$ yields a
submartingale in $P_i$ and a supermartingale in $v_i^\rho$.
These bounded processes agree at almost sure absorption.
For $j$, equality in the maximal-gap comparison forces the
whole successor law onto maximal-gap states, where $P_j$
cannot exceed its value at the chosen maximizer. Equality
of expectations then keeps every successor at that same
level. This proves the trap contradiction without assuming
termination under arbitrary replacements of $j$.

## Counting jumps, attempted exits and empirical alarms

I tried making almost all attempts at crossing a component
return to the same state. Under prescription, orthogonality of
martingale increments bounds the expected sum of squared
increments by $|I|M^2$, even over arbitrarily long deadlines.
For large indices a transition between distinct limiting live
vectors costs at least a quarter of the squared minimum
separation when such vectors exist. A terminal with identical
vector is still counted at most once. Each exit entry of the
initial partition causes a jump with probability at least
$\kappa$ given the profile. During a refinement, between old
exit **entries** the path in the old staying graph traverses
its acyclic graph of components. With expected old count $A_0$,
the expected number of new attempted exits is at most
$|S|(1+A_0)/\kappa$. This follows by summing the conditional
crossing probabilities before each successor draw. It does
not require conditioning on a future stretch length.
There are finitely many strict refinements.

The prescribed sample at a state can be represented by
prefixes of one independent list. A random visit count can
bias such a prefix, but the union bound over all deterministic
prefixes costs only
$O(\sqrt{k_n}\exp(-2\sqrt{k_n}))$ per action.
Under deviations the empirical inequality is deterministic
through the penultimate local visit, with one additional
action allowed even on a terminal transition or simultaneous
alarms. No concentration under deviations is invoked.

A hypothetical sequence of bounded experiments with vanishing
failure and maximal gain would give a fixed target by compactness
of the prescribed stopped means. L's unconditional wrong-assignment
estimate applies even to replacements making failure frequent.
For each accuracy the deterministic prefix and the common
punishment thresholds are negligible for all sufficiently
long horizons under every behavioral replacement. Thus failure
gives the positive $\gamma$ used here. A fixed large $R$
suffices because the prescribed loss and failure need only be
small relative to $\gamma$. For $i\ne j$ the stopped
supermartingale bound survives replacement of $v_i^n$ by
$P_i$ at failure. Hence $j$ must gain at least $\gamma/2$
over the limiting initial value for large indices, allowing
both prescribed error and convergence. Replacing the failure
price by $v_j$ can only improve this lower bound.

## Extracting the minimal switches

I tried making $j$ synchronize a rare own move with a
history predicting another player's action. Whether the
next step is played is known before its draws. Conditional on
that history, opponents use the same independent product
at the state. Thus the expected joint counts factor exactly
as stated, including the triggering step. The expected sum
of $G$ telescopes to the change in $v_j$ because each
successor is sampled after the pure profile. The cap of $R$
holds pathwise for exit entries even under these replies.

The contribution of states with $N_s b_n\to0$ is bounded
**above** by $o(1)$, enough even if negative. At other states
on the selected subsequence $N_s\ge c/b_n$ eventually for
some $c>0$. Thus $k_n/N_s\to0$ and the normalized expected
counts converge to $q_s$. Any exit on its support would
accumulate unbounded count. A singleton with no staying
profile is therefore impossible at such a state. Every
nonsingleton strongly connected part already has a staying
profile at each vertex.

Let $U_i$ be the limiting supports at one such state. The
group count for switches $B$ is
$$
 N_s\prod_{i\in B}p_i^n(\beta_i)
     \prod_{i\notin B}p_i^n(U_i).
$$
Every entry with the same switches and the remaining
coordinates in support has a positive limiting conditional
fraction whenever that count is positive. Hence a single
exit bounds the group count. Groups without exits contribute
zero. Finitely many groups and (5) force a positive limiting
count and positive limiting conditional gain in one group.
Restoring the switches in $B\setminus B'$ multiplies the
count by
$\prod_{i\in B\setminus B'} p_i^n(U_i)/p_i^n(\beta_i)$,
diverging for every proper subset. No proper subgroup
can contain an exit. This handles unrelated rates of
vanishing action probabilities. The group cannot be empty
or consist solely of $j$. Switching opponents are limiting
best replies by their positive finite-index use. If $j$
switches, the singleton change stays in the constant-vector
part and hence also gives a best reply. No positive-use
optimality for a forced action of $j$ was needed.

## Corollaries and examples

Removing one switching opponent leaves all then-supported
actions of $j$ staying against at least one opposing profile.
The first staying hypothesis extends this to every profile,
contradicting the full switch. Fixed positive support for
continuing actions and unavoidable positive terminal hazard
for the others give the asserted example of this hypothesis.

For sure termination actions (3) bounds the conditional
terminal mean uniformly by the maximum live price plus
$o(1)$. The bound is from any **live** start. A game with
one live state and a single action leading equiprobably to
terminals paying one and three has live value two, while
a terminal start can give three. Terminal starts already
have solutions. In the live game, failure pays at most
the maximum, so deadlines alone work at maximizing starts.
Every supported pure opposing profile keeps the minimizing
set of $v_j$ closed under continuing moves by (1). Selecting
one such profile per state proves constancy under the
connectivity condition. A forced next edge on a cycle
suffices even if a second action sometimes leaves a smaller
end component.

For mixed terminal risks I tried repeatedly attempting a
nonminimal switch with a high conditional payment. Whenever
its group has positive mass, a minimal terminating subchange
also has positive mass for large indices and its conditional
hazard is bounded below. The ratio of their terminal masses
tends to zero by the extra vanishing factors. There are
finitely many states, pure replies and groups. Thus conditional
on each past and own action the terminal reward contribution
is at most $(m+o(1))$ times that step's termination probability.
Summing over the first termination or failure incurs the
error only once, regardless of the deviator's duration.

Finally the two-state example gives
$(2a-a^2)v_j^\rho(s)=3a-2a^2$. The value exceeds one,
so continuing strictly maximizes the free share. Always
continuing until Move and then quitting takes at most two
exit entries. Failure to see Move by a deadline of order
$\omega(1/a)$ has vanishing probability. The frequency
discrepancy at $s$ is $a$ and at $t$ only one visit is
needed. The limiting gain is $1/2$. The opponent is
indifferent, so the switch is a best reply and changing
the original prescription to immediate Move gives the
stated solution.
