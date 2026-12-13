# Independent review of travel to common maximizers

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__TRAVEL_TO_COMMON_MAXIMIZERS.md)
at SHA-256 `0d8afcfda2ce53ebb3966fa33beed934078be4f453cfc65fc73799cc346c741b`.
I checked the truncation, the two choices of target set, both strategic
transfers, the limiting contradiction and the example. I used these
previously reviewed proofs, checking their application to varying levels.

* [P](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md),
  `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`,
  for the pairwise comparison and the reverse-order choices.
* [R](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md),
  `d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31`,
  for the rectangular comparison and separation.
* [A](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md),
  `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`,
  for the one-state alternatives, projected histories and occupation
  decomposition, including its uses of the [absorbing theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
  and [finite tests](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for the levels, public identification, uniform punishments and
  monitored implementation of stationary class means.

## Scope checked

In the finite signed game with independent behavioral choices and public
realized actions and states, the players' maximum live limiting minmax
levels must occur together. The set $T$ must be all such joint maximizers
or the survivors of the specified priority rule starting from all live
states, contained in those maximizers. It must be nonempty, unmarked
for every player, and reachable at every positive slack from every live
start to **each** destination in $T$ via surely live products meeting
the stated unilateral successor bounds. A common highest discounted
class up to $O(d)$ ties implies the required unmarked property on the
intersection, since every live successor difference divided by $d$ is
bounded above there. Rectangularity throughout $D$ also suffices for
that property. Both corollaries retain their respective travel condition.

The conclusion fixes a common live vector before choosing accuracy.
One profile and threshold then cover every live start, every longer
expected finite average and every unilateral behavioral replacement.
Terminal starts have the designated constant payments. For fixed menus
I inspected `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This review concerns ordinary mathematics. I did not run Lean.

## Truncation and the pairwise lemma

Write $E=E_i(d)$ or the common maximum used for $T=D$. For small $d$
we have $d\le E<1$. Finiteness gives a positive minimum gap to any
strictly lower levels when present. Thus the floor leaves top values
unchanged and replaces every lower one by $p_i-\sqrt E$. At a pure
staying profile from a top state with probability $a>0$ of a lower
successor the new expected difference before scaling is
$-a\sqrt E+O(E)$. Its scaled limit is negative infinity, just as for
the original strictly negative limiting difference. At all other pure
staying profiles from that state the difference agrees exactly. This
argument is for the finite pure profiles. It requires no uniform
lower bound on $a$ over mixed profiles. The live oscillation is
$O(\sqrt E)$, giving $d\max|f_i^d|\to0$.

For (3) subtract the original discounted value, divide by $1-d$ and
raise only the live successor terms. The current value is unchanged
for sufficiently small $d$. This qualification matters. For example,
let a single player receive $-10$ at $s$ and move to $t$, where the
reward is zero and staying or returning to $s$ is possible. Both limits
are zero. At $d=0.9$ the original value at $s$ is $-9$ and the raised
one is $-\sqrt{9.9}$. The adjusted current reward
$-10+\sqrt{9.9}/9$ is below $-9$, so (3) would fail at that discount.
The reviewed statement imposes the needed restriction explicitly.

Taking limits gives the other scalar inequality against every fixed
opponent product. Both inequalities also hold for each of the opponent
products chosen in the comparisons at its specified scale. In R the
outside probability ratios have sum $B=O(1+\max|f_i^d|)$ at fixed
$\delta,\eta$. Thus $kB\to0$ for $k=d/(1-d)$ and the error in the
rescaled inequality is absorbed by the strict loss proportional to
$kB$, with zero error if $B=0$. In P's nonrectangular case uniformly
positive infinite adjustments exclude an adverse auxiliary limit.
Otherwise the finite or negative infinite limits allow the upper
comparison at $e$ sufficiently small after fixing $d$. The restoration
bound applies unchanged since neither product supports nor hazards
changed. Its constant may depend on $d$. At that fixed $d$,
$e\max(|f_i^e|+|f_i^d|)\to0$, as needed for the error proportional to
hazard. These checks give (2) without requiring equality of levels
away from the tested state.

## Selection and limiting products

Eligible products form a compact family. In the disjoint case strict
separation from the nonnegative reward cone with zero flow gives
nonnegative reward weights. A small positive perturbation preserves a
strict gap by boundedness. The empty family causes no constraint.
For $T=D$, at a common discount the unscaled weighted advantage of any
inside state over any outside one is at least
$(\min_i l_i)\sqrt E-O(E)$. A common $E$ controls gains in all other
coordinates in this estimate. Scaling and subtracting the bounded
potential difference prove (6). In the list case every earlier player
ties on the pair at a top limiting level since the survivor belongs to
$D$. The first discarding player has a diverging advantage even after
truncation. Fixing unlisted discounts first and listed discounts in
reverse order allows domination of the fixed later oscillations, the
uniform earlier tie bounds, the potential oscillation and $n$. All
choices can meet (2) at the prescribed parameters. Scalar minmax uses
only that player's reward table, so these choices form one auxiliary
game at each index.

At a fixed subsequential maximizing state, expanding $W_n$ verifies
the sign in (7). Put $C$ equal to an upper bound on its first line
on the right. Averaging gives
$$
 -\eta_n\sum_i l_i\le l\cdot(m_n-p)
       \le C-K_n\Pr(t\notin T).
$$
Hence all coordinates of $m_n$ are bounded by positivity and the
coordinatewise lower bounds. The auxiliary mean converges to $p$ and
the outside probability vanishes. A's (5) applies separately to each
product. Replacing the auxiliary live payment by $P_i(t)$ increases
its bound by at most $\delta_n\eta_n$. With at most $|I|+1$ terms,
compactness now yields eligibility at each positive limiting weight.
Terms of vanishing weight cannot affect the bounded first line of
(7). Taking a limit of that line alone gives the contradiction to
(5), even if some individual adjusted rewards diverge.

## Strategic transfers and checks

A balanced convex combination uses only states in $T$. After fixing
a finite representation, the rank bound for stationary occupations
in A gives one product per occupied state in each extreme occupation,
supported on a single recurrent class. Thus rational block proportions
and deterministic targets in $T$ suffice. From any live state the
chosen distance-decreasing products give a uniformly positive chance
of reaching each such target within a bounded number of steps at fixed
slack. This supplies geometric tails under prescription. L's repeated
rounds can start and end at a reference state in $T$. Empirical average
checks, summable timeouts and identification control arbitrary supported
deviations. A supported alarm leaves a live state with level at most
$p_i$. Unsupported moves take precedence and use the bound averaged
over simultaneous opponents and the successor. No return estimate
under deviations or travel to an outside destination is needed.

In the experiment case take total prescribed timeout probability at
most $1/(n(1+\|\widehat P\|_\infty))$, possible after fixing the
finite experiment. Together with the same failure bound this controls
both coupling errors and the possibly growing auxiliary payment.
At every projected live history the best auxiliary stopped payment
dominates the auxiliary level by backward induction, including at
prescribed-null histories. At each actual refinement a trip interruption
ends play within the stated single additive upper error in conditional
expectation. Supported travel preserves the projected history. At a
simulated action each pure choice induces the auxiliary law after
projection. Maximization therefore propagates the same error through
all trips even if a replacement uses all intermediate observations.

For original failure mass $\beta$, L bounds wrong assignment probability
under each replacement by $2(|I|-1)\sqrt\beta$. Correct punishment uses
the actual successor level. Only bounded original rewards enter the
prefix and short-tail costs divided by the horizon. The prescribed
change on failure and the worst reply errors vanish, uniformly in the
finitely many starts. A subsequence of bounded prescribed means thus
fixes the common target. Conditioning on the public start and taking
the maximum threshold gives all the stated quantifiers.

In the example, Wait at $s$ guarantees one for player one and R at $t$
forces a limiting payment of $-1$. Waiting caps player two at zero.
Go against L at $t$ has $Q=(1,0)$. Independence and the two terminating
cross profiles force every staying product moving from $s$ to $t$ to
be pure Go against R, with $Q_2=1$. Both singleton loops and the cycle
are available. The prescribed direct solution achieves the claimed
limit and unilateral bounds.

As a further test, allow player one an additional action at $t$ that
against L goes equally to a terminal $(3,0)$ or back to $t$, and
against R goes to $(-1,0)$. The same levels hold since R still forces
the low payment at $t$ and L caps player one at $s$. The travel bound
against this action is $(3-1)/2=1$, although the terminal branch alone
pays three. Punishment on the returning branch is essential to that
estimate. The manuscript uses precisely the conditional expectation
before the lottery, so the test creates no gap. I found no unproduced
strategic input within the stated hypotheses.
