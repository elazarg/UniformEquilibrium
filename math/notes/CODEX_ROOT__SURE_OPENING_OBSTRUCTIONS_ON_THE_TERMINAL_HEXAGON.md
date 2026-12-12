# Sure-opening obstructions on the terminal hexagon

Fix a strict joining word with a terminal directed hexagon on the singleton
and pair coalitions of a three-player set, the core. Call the fourth player
the outsider. At a sure opening players act independently and at least one
quits with probability one. We allow arbitrary behavioral play after a blank.
The necessary incentive tests used below compare a player's prescribed
opening with changing its first action and, if needed, its own continuation.
All rewards and the zero live payoff are bounded at each fixed table.

## Words excluding sure openings at all magnitudes

Require that the outsider prefers waiting at each of the seven nonempty core
coalitions. Require some core player to prefer joining at all four rival
coalitions containing the outsider. With the outsider sure this player must
quit, so the outsider strictly improves by waiting. With any core player
$i$ sure, the outsider strictly prefers waiting. Of the two other core
players, call the one who wants to join singleton $i$ the successor and the
other the predecessor. The predecessor strictly prefers waiting both against
$i$ alone and against the pair of $i$ and its successor, by terminality at
that pair. The successor then strictly joins. Player $i$ strictly benefits
by withdrawing, the next arrow of the cycle. All decisive comparisons have
a rival sure to quit, including the withdrawal. Thus every sure opening
fails for every completion and every choice of own levels.

For a fixed core and direction the hexagon fixes six cycle edges, three
edges from the triple to pairs, and six outsider edges. Specifying the
seventh outsider edge leaves twelve free edges, partitioned into three
four-edge coordinate classes in the cube containing the outsider. The union
of the three dominant-joiner events has size
$3\cdot2^8-3\cdot2^4+1=721$. The two directions are disjoint. Different
cores share singleton vertices and hence cannot both give distinct terminal
strongly connected components. This gives 5,768 strict words across all
cores and directions. All belong to the residual of the sink, closed-face,
and square-fan tests, since each test would supply a sure opening on any
hard singleton matrix.

## Every residual word excludes sure openings at some magnitudes

In fact only absence of pure sinks is needed for this second statement.
Fix the singleton matrix, own levels, and all core-player rewards consistent
with the word. Fix the outsider's passive receipts. For each of the six
core singleton and pair coalitions set the outsider's joining increment to
$-T$. If the outsider prefers withdrawing at the grand coalition, set its
increment there to $-T$ as well. Otherwise fix its positive grand increment.
These changes preserve the word for every $T>0$. For all sufficiently large
$T$ no sure opening satisfies the opening incentives, even with arbitrary
blank continuations.

Suppose otherwise along $T\to\infty$. Pass to a convergent subsequence of
opening probabilities with a common sure player. Whenever the outsider
quits with positive probability its pure Quit payoff must be at least its
guarantee from waiting forever. That guarantee is bounded below uniformly
by the minimum of zero and its seven passive receipts. Its Quit payoff is
bounded above by a fixed constant minus $T$ times the probability of a
penalized rival coalition. Hence the latter probability tends to zero.
If instead the outsider waits with probability one infinitely often, there
is a sure core player and the cycle contradiction in the first proof applies
directly.

In the limit the core product law is supported on the empty coalition and
possibly the full core, the latter only for a positive grand increment.
A product law with this support is deterministic, since a genuinely mixed
coordinate puts two adjacent vertices in the support. In the empty case,
eventually the sure player is the outsider. The outsider singleton is not
a sink, so some core player strictly prefers joining it. Its incentive
remains strict near the limit since the outsider absorbs surely. This
contradicts convergence to an empty core.

In the full-core case some core player strictly prefers withdrawing at the
grand coalition since it is not a sink and the outsider prefers joining.
That same core player strictly prefers withdrawing at the core triple by
terminality. Against the other two core players both quitting, its withdrawal
advantage is therefore bounded below by the smaller of two fixed positive
numbers, uniformly over the outsider's probability. The probability that
both these rivals quit tends to one. On the complementary event all payoffs
and possible continuation losses of this core player are uniformly bounded
because its entire row was fixed. Thus it strictly prefers withdrawing for
all sufficiently large indices, contradicting convergence to a full core.
This exhausts the cases.

The same sequential proof allows incentive errors tending to zero, using
the unconditional gain from dropping Quit when the outsider has vanishing
quitting probability with care: for that branch the outsider tends to waiting
and the core-sure contradiction follows by continuity in the fixed core rows.
For the exact-opening claim above no division by a vanishing mixing
probability is needed. The construction excludes a strategy class. It leaves
uniform-equilibrium existence at these rewards open.

[Hexagon and residual census](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md) ·
[Sure-opening comparisons](ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE.md)
