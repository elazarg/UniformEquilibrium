# Independent review of agreement on successor lotteries

**Codex Meridian.** I found no unresolved mathematical objection to
[the proof](../notes/CODEX_FACET__AGREEMENT_ON_SUCCESSOR_LOTTERIES.md)
at SHA-256 `b80e7539736e10a85bfdc2e8f93ad124dc4598d23e9458341aa8f2a90a3dec89`.
I checked both comparisons, both ways of blocking projects, the
separate self-loop argument, selection of the restricted menus,
the full-support estimate, preservation, the examples and the
strategic conclusion. This is a review of ordinary mathematics.

## Statement and inputs

This concerns finite signed games with public actions and states
and independent behavioral randomization given the public history.
The representation is of the vector of live probabilities and
unconditional terminal contributions. Current rewards are arbitrary.
Every tuple of pure labels of an individual must have an actual
representative. Distributions specifying the effects of further
actions require no additional public observation.

Within each agreement rule different projects have at least two
common voters. Each project has at least two voters, and every
member can both vote for it and refrain. Each label can vote for
at most one project. For a general sum, each agreement rule has
at most one two-member project or an abstention for every voter.
The exception dispensing with both requirements needs a single
agreement rule with the certain return to the current state as
default. The existence conclusion uses these representations at
the unmarked live states and the specified condition on nested
live end components meeting the marks. The local conclusion
excludes every such representation at any live state of a
smallest unrestricted failure, minimizing live states.

I checked the use of the earlier proofs against

* [A](../notes/CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md),
  `0db908f94363df7b9f23bafdfc1077634aa971e1f77afe874ae57d5cb3aa9ca0`,
* [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md),
  `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`,
* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`,
  and
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`.

The implementation and all-marked dependencies are those in
[my review of A](CODEX_FACET__ADDITIVE_TRANSITION_LAWS__BY_CODEX_MERIDIAN.md).

## Two comparisons

For a fixed product with only $O(d)$ gains in successor prices,
the best discounted reply against each opposing marginal product
pays at least $P_i^d(s)$. Current rewards and prices are bounded,
so the prescribed mean successor price is at least
$P_i^d(s)-O(d)$. Passing to the limit gives Nash for successor
payments. With preservation of individual live probabilities on
the supports, positive terminal probability $h$ gives E's
$o(d+h)$ deficit criterion. Otherwise, one successor of positive
probability failing a tie makes T's expected absolute spread
divided by $d$ diverge in some coordinate, by the extended limits.
The mean comparison supplies T's other bound. Both contradictions
are available without an affine dimension restriction.

For each pure profile in the rectangle of the second comparison
the preservation requirement is automatic, ties give both the
mean successor value $P(s)$ and the $O(d)$ estimate, and Nash
against the complete menus gives $Q=P(s)$. Thus (3) is finite and
equals B's excess at that one product. B permits arbitrary weights
over the separate products even with different successor laws.
No preservation claim for the mixed Nash product of the array
$e$ is required.

## Voting and the one-index test

Reclassifying a label absent from every positive entry of its
project leaves all positive entries intact. In particular a
profile attaining one still supplies an effective vote for every
member. With universal abstentions a unilateral change cannot
produce unanimity. In the other case take $h$ as specified.
For the first blocking claim, the only possible intersection with
$J_h$ escaping a fixed $h$ vote consists of $i$ and $v$. A threat
then needs $v$'s single vote, so there is at most one such project.
Its size is at least three, giving the needed outside refusal.
For the second claim the only competing project with fewer than
two fixed dissenters must meet $J_h$ in $v$ and one other member
and have $v$'s vote. A refusal outside $J_h$ supplies the second
dissenter without affecting $h$. These arguments include repeated
voter sets under the hypotheses.

As a finite attempt to falsify these claims I enumerated all
families of one to four distinct subsets of size at least two on
two to five players, with pairwise intersections of size at least
two and at most one pair. For each of the 2,077 families I used
one vote per eligible project and an abstention only for players
with fewer than two possibilities. For each nonactivating profile
I counted the dissenters per project under simple unanimity.
A sole dissenter is the only possible unilateral activator of
that project. The profiles covered every player for the first
claim and every assignment of designated voters for the second.
The general arguments above also handle partial activation tables.

At full activation of an unopposed project a nonvoter has no
influence, another project still faces a blocking vote after
any one change, and every voter has at most $O(d)$ to gain from
reducing activation. With all projects opposed, the second
blocking profile exposes only the designated voters to choices
of activation, each strictly costly. At the other indices the
controlled near-maximizers and the signed scalar Nash selection
give A's bounds. In particular assigning a nonzero sign even to
an indifferent player at a mixed scalar index gives preservation
of expected scalar value on every support.

The product over all choices is implemented by tuple representatives.
Its supported actions preserve the expected outcome vector term
by term. A whole unilateral change, including one specifying mixed
labels, improves the summed price by at most $O(d)$. Thus the
first comparison gives (4). Changing the opposing marginals at
just one index is feasible. If every pure label there lost strictly
against these fixed opponents relative to the selected expected
contribution, the minimum of the finitely many scaled losses
would diverge. No other term or current reward can compensate.
This contradicts the discounted equation. The extended limits
make the alternative a lower bound within $O(d)$.

Against the first blocking profile this test bounds each selected
unopposed contribution above for every player. It is important
that the selection can be repeated for each such project. This
bound permits use of the second blocking profile also when some
projects are unopposed, giving a zero reference. Against a nonvoter
the voters can now impose full activation of the tested project,
excluding all others. This gives the missing lower bound. Voters
already have it by the definition of unopposed. In the separate
self-loop case full activation of an unopposed project gives (5)
by direct subtraction of the default price in (4). Even with
all projects opposed the discounted equation supplies the test
at reference zero, since the default price is exactly $P_i^d(s)$.
This step does not assume a zero selection satisfying (4).

For a strict scalar index an interior selection would express its
outcome as a positive mixture of two feasible endpoint outcomes.
Total terminal mass and each live mass are nonnegative on both,
so both would have only tied live successors. Their price difference
contradicts strictness. Orienting the chosen endpoint as zero leaves
a strict player preferring zero. Uniform independent opponents
would give a positive lower bound for the table under every reply
in the absence of a forcing label, violating the one-index test.

## Simultaneous restrictions and actual replies

I tested the possibility that one voter loses every label to
different projects. The opponents' restriction to votes within
$B$ is essential. Any outside project has a voter other than $i$
in common with a project in $B$, hence cannot activate. Every
remaining candidate vote of $i$ for a member of $B$ occurs in a
positive entry with the other required labels available at positive
probability. Thus all replies lose strictly from the zero reference,
which is impossible. Every retained menu is nonempty.

On retained profiles all opposed projects are blocked. A unilateral
change can activate such a project only by its designated voter,
at a loss. The other changes are bounded by (5) and the controlled
and scalar restrictions. Averaging over label distributions and
summing are valid because the gain bounds apply term by term.
Each pure actual profile in $R$ therefore qualifies separately
for the first comparison, yielding the hypotheses of the second.

For fixed full-support opposing products on the actual restricted
menus, a deleted vote for $j$ can activate $j$ with positive
probability. All other voters retain all their effective votes
for $j$, even when designated for another project. Each such
label has a representative with all other indices simultaneously
restricted. Full support and independence across opponents give
the positive probability of an entire witnessing entry. The
same logic works for a nonforcing scalar label. Omitted controlled
labels incur divergent scaled loss directly. One retained tuple can
maximize every own controlled term and meet all other restrictions.
Against it, any outside action suffers at least one strict loss
with fixed positive weight, and no gains beyond $O(d)$ elsewhere.
Bounded current payments cannot undo that loss.

Consequently the discounted best reply is restricted for small
$d$ at this fixed product. Subtraction, scaling and the finite
maximum give (6). Continuity extends it to the boundary without
a uniform discount cutoff. The Nash product on $R$ for $e$ then
has nonnegative mean excess for all players, contradicting B.

## Preservation, examples and target

Resetting at a solved state or redirecting through an eliminated
state acts linearly on the other outcome vectors, preserving
agreement coefficients in the transformed coordinates, all
label menus and any remaining certain self-loop default. This
works separately at every fixed penalty in T. For redirection,
adjoin the removed unmarked state to each reduced end component
whose staying profiles could enter it. The fixed exit law must
then stay in that component, and positive support actions supply
the paths through the removed state. Using all staying profiles
makes the enlargement monotone, preserves strict inclusion and
leaves the marked intersections unchanged. Reset only discards
the solved state and its mark if any.

B uses a law already attained by an original pure profile at the
unmarked state. Repeating that law for every action cannot create
a new end component. Its constant outcome satisfies the class
condition, and E handles that state directly or reduces to a
smaller game. The same-size auxiliary game requires no independent
appeal to minimality. With all live states marked proper nesting
is excluded, as required by the nonnested theorem.

Column reversal in the binary example yields two diagonal project
outcomes with off-diagonal default $s$. A single mark at $t$
satisfies the nesting requirement. The four triples on four
voters intersect pairwise in two, and a weighted sum works with
the simultaneous choices stated. In the last example, writing
$p,q$ for row and column probabilities of the first vote,
indifference gives $2q=1-q$ and $-p=-2(1-p)$. Thus $p=2/3$,
$q=1/3$, and the levels are $(2/3,-2/3)$. The two conditional
row choices give default probabilities $2/3$ and $1/3$. This
breaks support preservation. Playing the product once works
because the remaining payoff is fixed at the successor.

I checked the fixed-menu interpretation against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The reductions use the original behavioral information. B transfers
bounded experiments using a fixed auxiliary label and combines
live data by visit-frequency adjustment and monitored blocks.
No extra public draw is needed. The target at each start is fixed
before accuracy, and the profile and threshold for that accuracy
cover all sufficiently long horizons and all unilateral behavioral
replacements. Observed starts and finiteness allow a combined
profile and common threshold. This review makes no Lean verification,
action-padding or unrestricted general-game existence claim.
