# Matched chords on whole thirteen-tie faces

Every signed four-player quitting table in any of the 936 labeled partial
words below has a uniform-equilibrium payoff. The singleton matrix, four
own levels, all sixteen higher passive receipts and all fifteen nonzero
joining magnitudes are arbitrary. Each partial word has exactly thirteen
ties and none of its 8192 strict refinements is in the four baseline
mask lists. The proof uses the exact ties in the original game.

## A product of one-dimensional response inequalities

Take the graph of nonempty quitter coalitions. Every strict joining
comparison orients the corresponding edge toward the endpoint preferred
by its changing player. Suppose each vertex has precisely one strict
departure, with target $f(v)$, player label $i(v)$ and positive payoff
gain $g(v)$. Choose a nonempty union $V$ of directed cycles. Let $p(v)$
denote the predecessor of $v$ on its cycle. Assume that $V$ can be
partitioned into adjacent pairs $(A,B)$ such that:

* The joining comparison between $A$ and $B$ is tied.
* $i(A)=i(p(B))$ and $i(B)=i(p(A))$, with $i(A)\ne i(B)$.

The cycles are vertex-disjoint and the matching covers each chosen vertex
once. Other vertices, including vertices on unselected cycles, need only
respect the stated one-departure condition at the selected vertices.
For an adjacent pair write $A$ for the smaller endpoint. Prescribe the
players in $A$ to quit, those outside $B$ to wait, and the sole player
of $B\setminus A$ to mix with odds $x>0$. The smaller endpoint is
nonempty because the graph omits the empty coalition. The mixer is
indifferent. For a fixed actor, let slack mean prescribed reward minus
the reward from flipping that actor's action. In the two realized
corners its slacks are as follows:

| Actor | At $A$ | At $B$ |
|---|---:|---:|
| $i(A)$ | $-g(A)$ | $+g(p(B))$ |
| $i(B)$ | $+g(p(A))$ | $-g(B)$ |

Indeed $p(B)$ differs from $B$ only at $i(A)$, and the same identity
holds after exchanging the endpoints. Every other fixed actor has
nonnegative slack at both corners because a vertex has no second
strict departure. If a sole sure actor's flip at a singleton gives a
blank, use the signed refusal completion described below. The indicated
four nonzero slacks always compare two nonempty coalitions.

Thus both binding comparisons can be paid if and only if
\[
     g(A)/g(p(B))\le x\le g(p(A))/g(B).
\]
At least one matched pair has a nonempty interval. Otherwise multiply
the strict inequalities $g(A)g(B)>g(p(A))g(p(B))$ over all pairs.
Each side becomes $\prod_{v\in V}g(v)$ because $p$ permutes $V$.
The argument includes equality, which yields a single strictly positive
finite choice of odds.

## Sole-sure refusal and the original signed payoff

For two or more sure actors the first date absorbs even after any one
deviation. All comparisons above are precisely the behavioral deviation
tests, hence produce the original uniform payoff. With just one sure
actor $h$, all deviations other than $h$'s again absorb at once. Refusal
by $h$ on a singleton corner can lead to a blank. In the original game,
assuming no uniform payoff implies that every player is punishment-normal
by `normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
and `all_punishmentNormal_of_normalCore_eq_univ`. Thus one can bound
the best original child refusal payoff of $h$ by its own singleton level
plus arbitrary positive error. Equivalently, take an arbitrarily good
stationary rival punishment from the stationary punishment theorem. Its
bound is over every stopping rule (including Never); at each prescribed
tolerance the same bound with arbitrarily small extra error applies on
all sufficiently long horizons. This is the usual signed sole-sure
completion. In particular even if the own singleton level is negative,
one does not replace the child by perpetual play at zero. The eventual
target is the fixed first-date mixture of the rewards at $A$ and $B$.
The error vanishes while those prescribed probabilities remain fixed.
This contradicts absence of a uniform payoff and handles all singleton
matrices directly. The proof does not require perturbing a singleton
comparison. See the [signed sure-opening classification](FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md)
and the [pure sink and punishment audit](../feedback/FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md).

## Exact residual instances

Reproduce with `python3 math/experiments/FIN4_THIRTEEN_TIE_FACES.py`.
The [checker](../experiments/FIN4_THIRTEEN_TIE_FACES.cpp) extracts the
directed cycles of each residual shape, enumerates each nonempty union,
and searches for a matching with the displayed labels. Feeders cannot
change a selected corner's unique strict departure or turn the matched
chord into a strict edge. The count below is restricted to patterns
outside the 597 baseline masks. All feeder assignments that preserve the
chosen one-departure graph satisfy the mathematical lemma.

Each row lists the fifteen successor masks, one for each vertex in numerical
order from 1 through 15. Zero marks a vertex off the listed cycles.

| Directed cycle skeleton | Residual orbits | Labeled partial words |
|---|---:|---:|
| 0 0 0 5 13 14 6 12 8 11 15 4 9 10 7 | 6 | 144 |
| 0 0 0 5 13 14 6 12 11 8 15 4 9 10 7 | 30 | 720 |
| 0 6 11 12 7 4 3 10 13 2 9 8 5 0 0 | 3 | 72 |
| **Total** | **39** | **936** |

For a literal example in the last row choose $1\to3$, $14\to6$,
$15\to14$. The two directed cycles are $(2,6,4,12,8,10)$ and
$(3,11,9,13,5,7)$. Match $(2,3),(4,5),(6,7),(8,9),(10,11),(12,13)$.
In the standard edge ordering the strict mask is 136208113 and the
positive mask is 1182865. Every baseline mask disagrees with a fixed
strict edge. For these examples the number of remaining thirteen-tie
patterns drops from 6,521,520 to at most **6,520,584**, and orbits from
271,730 to at most **271,691**. These counts measure coverage by the
specified tests; they do not certify failure on any remaining table.

A strict change of the selected chord alone destroys its mixer's exact
one-action indifference. Thus this product proof does not give a whole
strict joining word. Its payoff and odds may depend on all the actual
entries used in the selected comparisons.

## An exact converse for one proper mixer and a sure opening

In the nominal comparison game take the certain sole owner's payoff on
a refusal blank equal to its own singleton receipt. On any tied edge
$(A,B)$, the only possible strictly proper supporting products have odds
in the interval above, with the following exhaustive interpretation.
Each endpoint has a strict outward gain. If these are by the same actor,
both contributions of that actor have the wrong sign. Otherwise each
outward gain must be paid by a *strictly* inward gain of that same actor
at the opposite endpoint, because both endpoint probabilities are
positive. A blank gives nominal slack zero and cannot pay a strictly
outward move. When both necessary compensating edges exist, write
$s_A\to A,s_B\to B$ for them. These sources may initially be feeders.
All other action slacks are nonnegative. The interval test therefore
reads $g(A)g(B)\le g(s_A)g(s_B)$. A strict internal edge cannot
support an indifferent proper actor.

For each such candidate let $b=e_A+e_B-e_{s_A}-e_{s_B}$ in the vector
space indexed by the fifteen vertices. Each strict magnitude belongs to
exactly one source vertex, so all $l_v=\log g(v)$ are independent.
All candidates fail at one common choice of magnitudes exactly when
$b\cdot l>0$ for all rows. By Gordan's theorem of the alternative,
this is impossible exactly when some nonzero nonnegative vector of row
weights has weighted row sum zero. Equivalently, the sum of chord
weights incident at each vertex equals the total weight attached to it
as a compensating source. Pushing the latter distribution forward under
$f$ gives the former, so this common distribution is invariant under
$f$. Since the graph is finite its mass is supported on a union of
cycles and is constant over each individual cycle. One can see this
directly by pushing forward fifteen times and then using the predecessor
bijection on the periodic vertices. In particular no positively weighted
compensating edge comes from a feeder. Every such edge must come from
the unique cycle predecessor of its endpoint. The resulting dual is a
fractional matching on the eligible cycle chords with a common weighted
degree on each selected cycle. Distinct cycles may have different
positive degrees. Conversely such a weighted chord family gives
annihilating row weights, since the predecessor permutes each cycle
and preserves its degree.

In the residual census even a fractional matching needs every vertex of
its selected union to lie on an eligible chord. The checker verifies
independently for every residual skeleton that this weaker incidence
test holds for some cycle union exactly when an ordinary perfect
matching holds for some cycle union. Thus **936 is exact within the
6,521,520 baseline-residual thirteen-tie patterns for a universal
sure opening with at most one proper mixer**.

Indeed in each remaining partial word choose logs from the strict
system and exponentiate. This defeats all nominal candidates at once.
No nominal pure product works because every vertex has a strict
departure. The maximum one-action nominal regret therefore has a
strictly positive minimum on the compact union of all sure products
with at most one proper actor (including the pure boundaries).
Hold an arbitrary signed singleton and higher passive table fixed,
and multiply all fifteen strict increments by a common large number.
Nominal regrets scale linearly. A sure refuser on a blank can always
play Never, guaranteeing the minimum of zero and its finitely many
fixed passive receipts, independently of the multiplier and subsequent
opponent plans. The difference from the nominal refusal bound is
therefore bounded independently of the scale. For sufficiently large
finite scale, every one of these products has a profitable actual
deviation, allowing arbitrary continuation after refusal. Compactness
at each fixed completed table likewise excludes asymptotically zero
regret with initial products approaching this union. This converse
allows two or three proper actors, or a nonsure equilibrium. It does
not infer failure of uniform payoff existence.

## Six exact ties suffice on the two parallel cycles

The matching argument uses comparisons only at its selected vertices.
For the given proof keep the directed cycle edges strict. An additional
edge with both endpoints selected must be tied to avoid departing from
either end. A boundary edge may point inward or tie. An edge between two
unselected vertices is unrestricted. These rules determine the exact
tie requirements of this certificate for a fixed skeleton; other proofs
or extra magnitude inequalities might use fewer.

In the three listed skeletons the respective numbers of required internal
ties are 8, 8 and 6. The first two have six boundary and two free edges;
the last has nine boundary edges and one free edge. Its six internal
ties are exactly its matched chords, at edge positions 3,8,13,16,21,24
in the standard zero-based order. Thus one can choose all 22 other
entries strictly nonzero, keeping arbitrary magnitudes and all sixteen
higher passive rewards. Give every boundary edge the inward sign and
orient the remaining edge $15\to14$. The strict mask is **249487095**
and the positive mask is **1182871**. Each of its 64 strict refinements
misses the baseline mask lists; the driver verifies these facts from the
actual cube. The original signed equilibrium holds on this entire
six-tie pattern, including arbitrary singleton matrices. Reversing the
free edge also gives an equilibrium by the matching proof, although
that variant admits a baseline refinement. Here the one proper actor is
always player 0, with its six joining comparisons tied on the six
nonempty proper subsets of the other three players. Its comparison at
the triple of all three remains unrestricted.
