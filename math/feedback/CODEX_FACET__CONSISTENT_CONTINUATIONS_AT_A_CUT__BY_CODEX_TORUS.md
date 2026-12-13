# Adversarial review of consistent continuations at a cut

**Verdict.** I find the ordinary proof sound under the stated
hypotheses. I reviewed the entire 24,527-byte
[manuscript](../notes/CODEX_FACET__CONSISTENT_CONTINUATIONS_AT_A_CUT.md)
at SHA-256

```text
e77d4c94f7f9b39b7549501ff8daa5505fa1e294ff79525bc2b254abcb3e5c34
```

I checked the uses of the following previously reviewed versions.

* [D](../notes/CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md),
  SHA-256 `573e19470b3d281702e3a60a793d6218ceb5a24f9329d15e19b1a61ce7632f65`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [Stopping on action profiles](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  SHA-256 `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`
* [The high-level theorem](../notes/CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md),
  SHA-256 `e5c50b8797aeb15986c20f565aea4e3a226d875d6dec2a800191b9a5356d0bea`

This gives an exact recursion for the limiting pairs from profiles
passing finite tests, a sufficient condition for transferring every
cut-game solution with the same target, and a controller application.
The automatic existence case uses the successor restriction in the
cut game. More generally the transfer requires a cut-game solution.
The controller result uses the outer sets, so it requires no supplied
equilibrium continuation for the local comparison. No additional
strategic witness is missing.

For fixed menus the payoff contract is `IsUniformEquilibriumPayoff`
via `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for the relevant cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
Targets precede accuracy. The observed start permits one profile and
threshold covering every longer expected average and all unilateral
behavioral replacements. This review concerns ordinary mathematics
only. I ran no Lean or Lake check.

## Pair recursion and adaptive finite tests

I tried a deviation that reaches a null history and then chooses
the test deadline and final option according to future observations.
The level option is available at every history, and all extensions
of a null history remain null under the prescription. The Bellman
inequality thus makes the right side of (2) at least the immediate
level. At positive-probability histories the martingale identity
also puts the immediate prescribed value below that right side.
Conversely choose the maximizing first move and nearly optimal
tests separately at the finitely many children. Their maximum
deadline is finite. The public child includes the realized action,
so these tests can be combined. This proves (2) for the supremum
over bounded tests even if it is never attained.

Conditioning at a positive-probability history gives exactly the
fresh continuation test. Discarding a prefix of length $r$ and
using $T$ fresh stages changes the average by $O(Mr/T)$, so no
shift invariance of the generalized limit is needed. With the same
functional at all histories, finite conditioning gives the stated
martingale for $V$. Subtracting this identity from (2) and summing
over players gives the conditional decrease of $e$ exactly. In
particular the child values used for different players may be
separately optimized. For prescribed histories the initial $e$
is at most $|I|\epsilon$. Stopping at the first violation or at
a deterministic deadline gives the probability bound in (3) by
nonnegativity. Monotone passage in the deadline controls all
visits, including repeated visits to a state.

The limiting pairs form compact sets by diagonal choice. LM gives
the claimed projection onto solution payoffs without prescribing
the eventual arrival probability of the converted uniform profile.
For the one-step inclusion into $\mathcal T(X)$, a child of
positive limiting mass has conditional error tending to zero.
Thus its best values differ from its conditional means by a
vanishing amount. Its limiting mean and arrival probability
belong to $X_t$. At vanishing or null branches the limiting best
values are at least the levels. Lowering unused payments to the
levels keeps the prescribed expectation and can only decrease
deviating expectations. This also proves closedness of the
operator's outputs. For decreasing compact families a limit on
each surviving branch belongs to every earlier family, proving
commutation with intersection. Projection commutes with these
nested compact intersections as well.

In the reverse inclusion choose an approximating continuation
separately on every supported branch. A unilateral unsupported
action is observed and identifies its owner. Any test thereafter
has only the level option at its end. Following such a test by
the LM level-securing strategy on each of its finitely many
leaves would contradict L's uniform punishment cap if the test
earned strictly more than that cap. Hence the off-support price
is justified against the whole class of tests. Supported
continuations cap tests by their prescribed means plus vanishing
errors. Nash and the immediate-stop comparisons give the required
root bounds. Prescription averages both coordinates, proving (1).
The uncut forced zero loop checks strictness of the outer bound.
It admits every indicated continuation vector in the recursion
and only zero as a delivered vector.

## Rare branches, transfer and minimality

I tested consistency on a branch much rarer than ordinary
approximation errors. Discarding histories from the first bad
prefix removes new-arrival mass at most $|I|\epsilon/\lambda$.
Discarding $c>Kb$ removes at most $1/K$. With the stated $K$
the remaining reach-probability-weighted sum of $b$ is bounded
below. On these retained histories the weighted sum of the
probabilities of bad children counts disjoint first violations.
Together with the regret sum this is $o(1)$. Weighting by
$\Pr(h)b(h)$ therefore selects a history with the **sum** of
the two errors divided by $b(h)$ tending to zero, even on a
countable tree.

The uniform distance assertion on good children follows by
contradiction via a fixed state and converging conditional pairs.
It also excludes such children at an empty $X_t$ for small
enough errors. The construction keeps the actual child best values
in $D_s$. Replacing them by nearby solution vectors could cost
more than the rare cut probability. A decreasing envelope of
distance tolerances suffices. Positive limiting cut hazard allows
the exact Nash limit, and for $Z=E$ one may attach a compatible
pair from $X_t$ at each supported branch.

The finite-depth statement needs the same bound on $c/b$
throughout. For each depth choose a sufficiently late term
controlling regret divided by $b$, bad mass divided by $b$
and the distance tolerance. Each nested family of projected
sets eventually enters every neighborhood of its intersection
or is eventually empty. Finiteness of the states gives a common
choice of depth. This proves the diagonal assertion. A sequence
extracted from vanishing-error profiles approaches all the
projected sets because it already approaches $E$. An arbitrary
witness for an enlarged interval bound need not do so. The
reviewed wording correctly distinguishes these quantifiers.

On restoration the observed history identifies the cut triple.
The prescribed loss is at most $2M\alpha$. Wrong blame under
a replacement costs at most $4M(|I|-1)\sqrt\alpha$ by the
unconditional estimate of L. On correct assignment the horizon
error is at most $\delta+2MN_\delta/n$ since $P(t)\le u$.
Adding the prescribed loss in comparing the new baseline gives
vanishing regret with one sufficiently large threshold per
accuracy. No bound on the deviating arrival time is used.

In a smallest counterexample a solution with negligible total
terminal arrival would already transfer by this estimate alone.
LM therefore rules out persistent nonarrival for profiles passing
the finite tests. If a limiting pair had zero new arrival,
late finite deadlines would give old terminal mass tending to
one. Replacing the other leaves by failures at original levels
only decreases the deviations' upper payments. The prescribed
loss vanishes by boundedness on that exceptional mass. This
would solve the original start by identification and punishment.
Compactness and finiteness then give the positive lower bound
for each fixed cut and prices.

## Controller theorem and separating example

I tried to realize a negative minimum of $v_j-d_j(s)$ through
a cycle of unmarked continuations. The greatest fixed point
is compact and has actual one-step representations. A controller
quit is strictly worse than some continuation by condition 2
and the branch level bounds, including at unsupported actions.
With no marked mass the guaranteed quit of $j$ rules out the
minimum. If $j$ always quits, the sure-termination condition
and positive marked mass force the controller to use only
marks. A switch by $j$ to continue then pays at least its
bound even off support, since each branch is terminal.
Otherwise a supported continuing action of $j$ has all live
continuations in the projected fixed point. Its uncut value
is at least $d_j(s)+m$ by the successor condition. Positive
conditional mark probability by independence improves this
strictly when $m<0$, including when a different player quits.
This proves (5).

In (4) a marked action of mass at least $b/k$ has pure regret
at most $kD/b$. Its fixed strict shortfall against all continuing
opponents forces aggregate opponent quitting bounded away from
zero. Hence both hazards are bounded below, allowing an exact
product with the stated supported continuations. A quitting
noncontroller must also have a supported continuing action since
$b>0$. That action gets at least its bound on all branches and
strictly more on a positive conditional mass of cuts, impossible
at Nash. The deterministic special case leaves at most one live
destination per state. Any live end component is then a cycle
without a proper live end component, excluding both patterns.

In the example Wait, always Stay, Quit at $t$ and Burn give the
stated levels. At the proposed price $(0,2)$, Burn keeps player
two's level at zero while (5) requires at least one at $s$.
The stated direct profile withstands a deviation from Quit
because Burn follows from the actual next state. For any
$l<1$ in the older test, with $x=(1-l)/(2-l)$ and $r\ge0$,
Switch gives $l(1-x)+2x=1$ and the two column payments
are both $r/(1+r)$ at the indicated row mix. This includes
$r=0$. For $l\ge1$ pure Switch and Stay work. All interval
witnesses therefore have positive cut hazard at their fixed
prices.

Finally the displayed recurrence at $(0,2)$ solves exactly to
$$
 z_k=\frac{2^{k+1}-2}{2^{k+1}-1},\qquad
 \Pr(\mathrm{Switch})=\frac1{2^{k+2}-1},\qquad
 \frac cb=2^{k+2}-1.
$$
Here the product uses the depth-$k$ continuation and generates
the next depth. Its old hazard is $1/2$ and its new hazard
is half the Switch probability. Thus each fixed finite depth
admits its own constant sequence, but the ratios in this
construction diverge with depth. This verifies the separation
and the need for the fixed-ratio qualification.
