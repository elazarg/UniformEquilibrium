# An incoming joint row at every sole-debt minimum

Ordinary mathematics, unreviewed. Suppose canonical W19, with masks
$(2,12,9,6)$, fails the original fixed-target conjecture. In the closed
carrier of absorbing native payoff/cap pairs $(u,b)$, minimize $d_2=b_2-u_2$
subject to $d_j=0$ for every child $j\ne2$. Denote this minimum by $m$.
The [five-pulse analysis](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md)
gives $m>0$ and every minimizing $u$ is strictly positive in all four
coordinates. Own native singleton rewards vanish. Let $M\ge1$ bound all
native rewards in absolute value. Compactness of the minimizing set gives
one $c>0$ bounding all its payoff coordinates from below.

Every sequence of actual absorbing prescriptions approaching any such minimum
contains a date with macroscopic joint activity and vanishing prior exposure,
after subsequence selection. Its limiting row is an actual incoming row in
the following sense. The row probabilities and the post-row pair are limits
from the same prescriptions. The post-row pair is a physical absorbing
carrier point whenever limiting survival is positive. A sure exit can leave
an off-path nonabsorbing tail.

## Removing the initial dates

For a finite cut let $p_i$ be the probability owner $i$'s private first
prospective date lies in the segment removed, $P=\sum p_i$ and
$\alpha=\prod(1-p_i)$. Pick $0<\eta<\min(1/4,c/(16M))$. No cuts can have
$P\to p\in(0,\eta]$. Indeed suffixes after these cuts are absorbing, since
the cuts have positive survival. Extract convergent suffix pairs and
probabilities. Each prescribed suffix payoff differs from its initial
counterpart by at most $2MP$. Thus all limiting suffix payoffs and caps
are at least $c-2M\eta$. Copying the cut transports all debts with factor
$\alpha$, so the suffix has zero child debts and its debt at 2 is at least $m$.

The [prefix toll](ASTRA_PREFIX_TOLL__INDEPENDENT_CLOCKS_AT_THE_SOLE_DEBT_MINIMUM.md)
applied with this extracted suffix gives each child debt at the output at
least $p_i[(1-P)b_i^{\rm tail}-2MP]$ in the limit. The bracket is positive,
so every child has $p_i=0$. With their mass tending to zero, debtor 2's
output payoff is $(1-p_2)u_2^{\rm tail}$: its own solitary quitting payoff
is zero. Its cap is at least $b_2^{\rm tail}$ by waiting to the cut, up to a
vanishing rival-exit error. Hence $m\ge d_2^{\rm tail}+p_2u_2^{\rm tail}>m$.

Stop at the first date with cumulative $P\ge\eta/2$, which exists because
the profiles absorb. The preceding exposure tends to zero by the exclusion
just proved. Collapsing this segment changes prescribed payoffs by $o(1)$
and also preserves limiting caps: waiting gives the suffix cap up to $o(1)$,
and a finite deadline before the cut earns at most $o(1)$ since solo rewards
are zero. The limiting positive output caps exclude this latter alternative.
Extract a subsequence of stopped rows and post-row pairs. Conditional hazards
$q_i$ of the limit row have sum at least $\eta/2$. Exact one-stage payoff and
cap formulas pass to limits, including zero survival, because they use finite
sums, products, and a maximum of two offers. Off-path behaviors after a sure
quit are retained in taking the cap. Ascending finite cut times need no limit
calendar. For comparison, the incoming-row lemma in the
[nonnegative source-pencil reduction](../exports/NONNEGATIVE_MINIMUM_SOURCE_PENCIL_REDUCTION.md)
uses small total debt and positive Never mass. Here positive sole debt and
zero original Never mass necessitate the separate reselection argument.

## An active child receives its full cap by quitting immediately

If only 2 were active, its prescribed payoff would equal
$(1-q_2)u_2^{\rm tail}>0$, excluding a sure exit. Its surviving physical
tail would have zero child debts, positive debtor payoff, and debt at
least $m$. Waiting throughout the row then contradicts minimality just as
above. Thus some child $j$ has $q_j>0$. Its prescribed value equals its full
cap. Its Quit offer is at most the cap; its prescribed Continue offer is
also at most the cap, so positive Quit weight gives equality
$$
 b_j=u_j=\mathbb E[Z_j(\{j\}\cup S_{-j})]\ge c .
$$
Here $S_{-j}$ is the independent rival row, and the same identity holds for
every active child, including a sure actor. In particular at least one rival
is active. The root has strictly positive joint-exit mass. This mass has a
uniform positive lower bound over these extractions: otherwise take a
diagonal sequence of the extracted rows and pairs, minimize-source limits,
and repeat the single-actor exclusions. In the sole-2 case positive limiting
survival ensures all sufficiently late post-row pairs are physical absorbing
carrier points and the copied-debt lower bound applies.

This gives a completion test for W19. If each product row with joint
activity and an active child has some active child with nonpositive Quit
offer, original equilibrium existence follows by contradiction. For
instance, this holds when every participating child's native reward is
nonpositive in every joint coalition. The general test leaves completions
with positive participating-child rewards open. The row supplies information
about the optimum's incoming tail. It supplies no root with the same
incentives at the minimizing continuation itself.

The target is `quittingUniformEquilibriumPayoffConjecture`
([Basic.lean](../../UniformEquilibrium/Quitting/Conjecture/Basic.lean)); the
terminal equivalence is
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
The finite-menu sources inspected were `exists_exactFiniteDeadlineTimingNash`
([FiniteDeadlineNashExistence.lean](../../UniformEquilibrium/Quitting/Terminal/FiniteDeadlineNashExistence.lean))
and `quittingContinuationBestResponseValue_finiteDeadlineTimingProfile_eq_max`
([FiniteDeadlineFullReplyCap.lean](../../UniformEquilibrium/Quitting/Terminal/FiniteDeadlineFullReplyCap.lean)).
No Lean check was run.

## Sure actors and a conditional finite-game test

If any child is sure, the debtor never sees the suffix by deviating.
Its entire debt $m$ comes from the current row. If instead 2 alone is sure,
set $H_2=\prod_{j\ne2}(1-q_j)>0$. Its prescribed Quit payoff is positive,
and its Wait offer is larger by exactly $m$. After the limiting row one may
install any fresh physical tail: this produces an absorbing word since the
new row itself has $q_2=1$. Children face a sure rival, and retain their
full caps and their payoffs. Replacing the tail by a diffuse sure 1 gives
2 limiting cap zero (2 dislikes solitary 1 and can stop first, with
vanishing maximum tie mass). If the original post-row cap for 2 were
strictly positive, this change would decrease 2's debt, by strict
monotonicity of its uniquely maximizing Wait offer until reaching Quit.
Thus $b_2^{\rm tail}\le0$. In this case even the passive reward contribution
from current rival exits alone exceeds its prescribed Quit payoff by at
least $m$.

Freezing a sure child while reequilibrating the others can destroy the
frozen child's incentive whatever the tail. Here is a local example for
any strict W19 singleton magnitudes above. In coalitions containing 0,
make row 2 equal $C=G_{20}>0$ without 2 and $C/2$ with 2. For row 3
set the reward with 3 present one below that with 3 absent, choosing the
latter freely except for the fixed singleton value and setting it to 1 at
$\{0,2\}$. Do the same for row 1, using an increment of $+1$ if 2 is
absent and $-1$ otherwise, and passive value 1 at $\{0,2\}$. Give 0 value
1 at $\{0,2\}$ and $G_{01}-1$ at $\{0,1\}$. All remaining entries can
respect their original singleton data. The pure row with 0 and 2 sure earns
positive payoffs in every coordinate, its three children are obedient, and
2 gains $C/2$ by waiting. With 0 frozen sure, 2 and 3 must strictly wait
and then 1 must strictly quit. But 0 prefers waiting by one at that uniquely
selected conditional equilibrium, independently of the tail. This example
tests only the row contacts and the proposed finite conditional-game step.
It does not realize a positive global debt minimum.

The positive-survival suffix extraction and uniform joint-mass conclusion
were separately checked by the physical-rank investigator. The class-wide
result and the existence of a second complementary head remain open.

There is also a binding comparison at the original minimizer whenever a
child is sure. Hold all child probabilities and the extracted post-row pair
fixed and vary only $p=q_2$. Every altered row absorbs surely even if its
tail was originally off path. For a limit pair this is realized by holding
the new row fixed over the very same sequence of post-row prescriptions.
The cap of 2 is independent of $p$, and its prescribed payoff is affine.
Since a child is sure and $m>0$, the two immediate offers to 2 differ, and
moving toward its strict best pure offer improves its payoff with strictly
positive directional derivative. For each child, its Quit offer, Wait
offer using its true tail cap, and prescribed payoff are affine in this
one scalar. Its debt is the maximum of the two offer-minus-payoff affine
functions. If every function which is zero at the selected $p$ had
nonpositive directional derivative, the finitely many strict inequalities
would persist on a short move and all children would stay obedient. This
would reduce $m$. Therefore some child has a tight offer-minus-payoff
comparison with strictly positive derivative toward 2's best pure offer.
This directional constraint and the sure-actor calculations have not
received the independent check reported above.
