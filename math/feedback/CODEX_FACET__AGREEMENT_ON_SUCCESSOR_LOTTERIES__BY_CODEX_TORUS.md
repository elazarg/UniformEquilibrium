# Adversarial review of agreement on successor lotteries

**Verdict.** I found no unresolved mathematical objection in the
22,221-byte [manuscript](../notes/CODEX_FACET__AGREEMENT_ON_SUCCESSOR_LOTTERIES.md)
at SHA-256

```text
b80e7539736e10a85bfdc2e8f93ad124dc4598d23e9458341aa8f2a90a3dec89
```

I checked both the local exclusion in a smallest failure and
existence under the stated representations and marked-set
condition. The two bullet conditions are alternatives at an
agreement index. The exception dropping them uses a **single**
agreement rule with certain return as the baseline for the
whole state. The pure tuple representatives, pairwise overlap
and restriction of each label to at most one project are used
in the proof.

For fixed menus I checked the target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The targets precede the accuracy. The chosen profile and
threshold must cover all starts, all longer expected averages
and arbitrary unilateral behavioral replacements. This review
concerns ordinary mathematics only. I ran no Lean or Lake checks.

I checked the uses of the following previously reviewed versions.

* [A](../notes/CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md),
  SHA-256 `0db908f94363df7b9f23bafdfc1077634aa971e1f77afe874ae57d5cb3aa9ca0`
* [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md),
  SHA-256 `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`
* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  SHA-256 `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

## Attacking both blocking choices

A label absent from all positive entries for its project can
be treated as an abstention. The entry attaining one preserves
a genuine vote for each required voter and all former refusals
remain possible. For a choice excluding player $i$, pick the
project $h$ as in the manuscript and a refusing voter $v\ne i$.
If another project $k$ can evade all fixed votes for $h$, then
$J_k\cap J_h$ must equal $\{i,v\}$. In particular $i$ must
belong to $J_h$. The refusal of $v$ already blocks $k$ unless
$v$ voted for $k$. At most one project survives this check.
It has at least three voters, so a further refusal outside
$J_h$ is possible and leaves all the previous blocks intact.
This argument also covers repeated voter sets and $i$ outside
the union of all voting groups.

With every voter of $h$ specified, take $v=l_h$. A different
project needs two distinct refusals to exclude every unilateral
activation. These are already present unless the intersection
has exactly two members, one being $v$ voting for that particular
project. The outside refusal supplies the second in this case.
Only $v$ can remove the block on $h$. If all voters can abstain,
two refusals per project are immediate. Zeros among unanimous
entries only add blocks.

As an independent finite check I enumerated multisets of voter
sets on $n=2,3,4,5$ named players, from one through four projects
for $n\le4$ and one through three for $n=5$. I kept sizes at
least two, pairwise intersections at least two and at most one
size-two set. For each voter I allowed one label per eligible
project plus an abstention exactly when there was at most
one eligible project. I used activation on every unanimity.
For each profile with no activation I recorded the missing
voters of each project. A player can be left free if no
singleton missing set consists of that player. A designation
works if on each singleton missing set the designated voter
is its member. All 1,365 families passed for every free player
and all 51,140 designation assignments. This is a bounded
cross-check of the combinatorics.

## Nonvoters and the order of the comparisons

When an unopposed project has $k_j=1$, a unilateral change
cannot activate any other project. At least one shared voter
still votes for the original one. Nonvoters cannot influence
its table, and the definition of opposition bounds any gain
from reducing activation for a voter by $O(d)$. With every
project opposed the second blocking choice leaves only
strictly losing activations for their designated voters.

At the scalar and singly controlled indices A's comparisons
apply unchanged. Independent sampling of pure label tuples
and use of their representatives gives an actual product.
At mixed signed scalar indices each supported label has the
same expected scalar against the other marginals. Thus every
supported whole action preserves the expected outcome vector.
Even if a player links several label changes, each term only
uses the marginal at its index and the product across players.
The total successor gain is $O(d)$ since the index list is
finite. Including bounded current rewards and comparing with
the discounted level gives A's first fact. In particular a
positive terminal mass would allow E's reduction, while an
untied live successor at zero terminal mass gives T's divergent
absolute spread. Thus the selected law has all its mass on
tied live successors and satisfies (4).

I tested whether (5) could use its own conclusion for a
nonvoter. At a fixed opposing label product the gap from
the selected contribution to the best available label,
divided by $d$, has an extended limit by the finite comparisons.
An unbounded positive loss contradicts the discounted equation
because the other opposing marginals can be kept unchanged
using representatives and the possible gains elsewhere are
$O(d)$. Blocking all projects independently of $i$ first gives
the **upper** bound on each unopposed project's contribution
for every player by selecting that project separately.
The reverse bound for its voters follows from absence of
opposition. This already permits the zero selection using
choice 2, since every unilateral activation is by a designated
voter. Applying the comparison afresh there with the voters
fixed at activation one forces the lower bound for every
nonvoter. No condition on a nonvoter's coefficient was needed
to justify that zero selection.

In the exceptional self-loop case the baseline price is exactly
$P_i^d(s)$. Selecting any unopposed project at one and using
(4) directly bounds its coefficient on both sides. The lower
comparison relative to zero follows from the discounted equation
even when every project is opposed. This explains the need
for the baseline assumption when neither blocking choice is
available.

## Simultaneous deletions and the restricted array

I tried assigning all of a player's votes to that player for
deletion. If this empties the menu, every label of that player
votes for an assigned opposed project in $B$. Restrict the
other voters of these projects to their votes within $B$,
with full support there. Each outside project shares at least
one **opponent** with a fixed project in $B$ and is blocked.
Each remaining candidate label of the player occurs in a
positive entry of its table. Its required opposing labels
all have positive probability jointly by independence.
Every possible active project then has a strictly losing
coefficient for this player. The resulting fixed positive
activation probabilities give losses divided by $d$ tending
to infinity even when their rates differ. Finiteness over
labels contradicts the comparison with zero. This test is
performed before restricting the opponents' actual menus.

After deletion, only the designated voter can enable an
opposed project by deviating alone. Its coefficient is
negative eventually. All unopposed coefficients obey (5).
Together with A's endpoint and forcing argument at strict
scalar indices this gives an $O(d)$ gain bound at every
retained profile, including actions given by distributions
of labels. Applying the first comparison to these **pure
actual actions** gives the required ties. It avoids assuming
a stochastic label representation reveals a public signal.

For (6) fix a full-support product on the actual restricted
opponents. If the player uses a deleted vote for $j$, each
other voter of $j$ retains every vote for $j$, since each
label belongs to only one project. Each required label still
occurs in a retained pure tuple, even if its owner must block
many other projects or force a scalar endpoint elsewhere.
Thus the probability of a positive entry is strictly positive.
An outside action using a deleted vote with small positive
mass still incurs a divergent scaled loss. No opposed project
assigned to a different voter can activate. All other possible
gains are $O(d)$, and the maximizing controlling labels and
forcing labels can be used in a single comparison action.
The same argument covers violations of the restrictions at
the other types of indices. No divergent loss can be offset
by bounded current rewards. The discount cutoff can depend
on the fixed opposing product. Taking limits over the finite
restricted actions first, then extending the maximum by
continuity, proves (6) at the boundary too.

At a Nash product of $e$ the expected coordinates are therefore
nonnegative. B uses its weights on separate pure inputs.
Each such input is Nash at successor levels against all
actions and has only tied live successors. This gives B's
three hypotheses. The implementation relies on fixed auxiliary
labels in the bounded case and time sharing weighted by visit
frequencies in the live case. It makes no assumption that
the mixed Nash product itself preserves successor laws, and
continues to cover arbitrary behavioral replacements.

## Minimality and examples

The reset and fixed-law redirections act linearly on the
outcome vectors at retained states. They preserve all the
project tables and label restrictions and fix the baseline
of a surviving self-loop rule. For each reduced component
one adjoins the removed state when a staying profile can
enter it. Its exit law is then supported inside the component.
The supported intermediate profiles stay inside the enlarged
set and every edge lifts. Taking all staying profiles makes
the enlargement monotone, and removing an unmarked state
preserves marked intersections. In B's separate auxiliary
games the constant transition is one original pure law.
It cannot create a new end component. Minimality supplies
the smaller games in E and T and in B's constant-state
reduction. With every state marked, proper nesting is
excluded. These checks preserve the actual menus.

Reversing columns in the binary table leaves disagreement
at $s$ and gives the two agreement outcomes $t,z$. For the
four triples on four voters every pair intersects in two
and each voter has three available projects. In the final
example row indifference requires $2x=1-x$ for the first
column probability and column indifference requires
$y=2(1-y)$ for the first row probability. Thus $x=1/3$,
$y=2/3$, and the default probability is $5/9$ compared
with $2/3$ and $1/3$ under the two pure row choices.
The independent levels are $2/3,-2/3$. Neither opponent
can block both projects and the default price is zero.
This confirms the failure of the proposed blocking comparison
there, while one play of the Nash product solves the game.
