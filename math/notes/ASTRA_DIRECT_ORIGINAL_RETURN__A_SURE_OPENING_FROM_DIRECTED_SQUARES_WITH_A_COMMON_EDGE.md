# A sure opening from directed squares with a common edge

In the graph of the fifteen nonempty quitting coalitions, suppose a terminal
strongly connected component consists of two or three directed squares with one
common edge. The squares use different third and fourth vertices. On every hard
four-player singleton matrix, the original game then has a uniform-equilibrium
payoff for arbitrary signed own levels. A comparison of the leaves' indifference
probabilities selects a mixed opening in one of the squares. The three-square
case uses all four coordinates of the cube and can occur with no protected
rectangular face anywhere. The proof is ordinary mathematics.

## Selecting the two mixing players

For every pair of nonempty coalitions differing only in player $i$'s action,
draw an arrow toward the endpoint giving $i$ the higher original reward. Ties
give no arrow. Let the common edge differ in coordinate $x$, and denote its
tail and head by $x=0$ and $x=1$. These names may reverse the physical actions
of player $x$. Write $i=0$ for a leaf's action on this common edge and $i=1$
for its opposite. Let $L$ contain two or three distinct leaf players. The
component consists of both endpoints of the common edge and both endpoints
obtained by flipping exactly one $i\in L$. Each common-edge square is a
strictly directed cycle. The proof needs only these cycles and the absence
of profitable departures from their union to another nonempty coalition.

With all other leaves at their base actions, let $D_i(p)$ be the expected
advantage of switching leaf $i$ when $x=1$ with probability $p$. The directed
cycle implies $D_i(0)<0<D_i(1)$. Thus $D_i$ is affine with a unique root
$p_i\in(0,1)$. Choose $k$ with smallest $p_i$ and set $p=p_k$. Mix leaf
$k$ with the unique switching probability $q\in(0,1)$ that makes $x$
indifferent. This probability exists because $x$ strictly prefers its head on
the common edge and its tail when $k$ switches. Keep every other player fixed
at its common-edge action. The two mixers are indifferent by construction.

If $k$ stays at base, each remaining leaf $j$ weakly prefers its base action
in expectation over $x$, since $D_j(p_k)\le0$. If $k$ switches, switching
$j$ would put two leaves off base. On each of the two $x$ outcomes its switch
therefore either leads outside the component or removes the only quitter.
In the former case terminality gives the desired weak inequality. Any fourth
player outside $\{x\}\cup L$ has the same pair of alternatives at each of the
four vertices on the selected square. The sole-quitter comparison is justified
below. These checks allow ties between thresholds and on boundary comparisons.

## The continuation on refusal

An entire two-coordinate square of nonempty coalitions must have at least one
other player fixed at Quit. Otherwise the physical all-Continue vertex would
belong to the square. With two fixed quitters all one-player replacements
still absorb at the opening, and the preceding comparisons give an exact
equilibrium. With a unique sure quitter $h$, the comparison at a vertex
consisting only of $h$ uses its actual continuation after refusal.

Let $s_h$ be the original own singleton. Every row of a hard matrix has a
hostile rival $b$, with $r_h(\{b\})<s_h$. After a blank at the opening let
$b$ stop uniformly on the next $N$ dates, while the two other rivals wait.
Against these three rivals, a pure deadline by $h$ pays either its own
singleton, the hostile singleton, or its joining receipt for tying $b$.
The tie has probability at most $1/N$. This bounds its full continuation cap
by $s_h+|r_h(\{h,b\})-s_h|/N$, for arbitrary signs of the rewards. Waiting
forever faces the finite hostile clock. This one continuation applies to
every original vertex where $h$'s refusal could produce a blank.

The selected square therefore gives gain $O(1/N)$ against every unilateral
behavioral replacement. The prescribed first-exit law at its opening is
independent of $N$, so it supplies a single fixed target. The semantic
consumer for a supplied sure root is
`quittingPunishmentSureRootTarget_isUniformEquilibriumPayoff_and_floor`.
For two fixed quitters
`exists_uniformPayoff_of_persistentBase_inducedNash_signs` is the earlier
mixed-face consumer. The threshold calculation supplies their opening
comparisons from the ordinal data. Every table accepted here also passes
the general sure-opening test. [Sure-root payoff](../../UniformEquilibrium/Quitting/Classification/InstantPunishmentSureQuitterPayoff.lean)
· [Persistent-base criterion](../../UniformEquilibrium/Diagnostics/Quitting/Collision/Toggles/PersistentBaseNashSemanticAdapter.lean)
· [Fixed-target selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

## Separation from pointwise protected faces

Fix any hard singleton data. Take player 0 as the shared coordinate and take
Quit as the base action of each of the three other players. The eight vertices
of the component now have two or three of these leaves quitting, with player 0
free. Direct the common edge toward 0 quitting. For leaf $i$ choose any
$p_i\in(0,1)$, with the three numbers distinct. Assign advantage $-p_i$
for its withdrawal when 0 waits and advantage $1-p_i$ when 0 quits, against
the other two leaves quitting in each case. Give 0 advantage $+1$ for
quitting on the common edge and $-1$ when exactly one leaf withdraws. Orient
each edge from outside these eight vertices to inside. At vertices with fewer
than two leaves quitting direct their leaf-addition edges toward having more
leaves quitting, and orient the remaining edges strictly in either direction.
Each outside vertex has a path of leaf additions to the specified component.

All specified edge differences can be set independently at the prescribed
singleton data. For each toggling player its comparison pairs partition its
reward row, after omitting its own singleton-to-empty comparison. Each
remaining pair includes at least one higher receipt. This proves existence
at every hard magnitude with no change to the sixteen original singleton
rewards. All the edge signs persist under small independent reward changes.

The eight vertices form the unique terminal component. A nonempty
pointwise protected rectangular face would have to contain that component,
since every improving path from such a face stays in it and every vertex
has a path into the component. A rectangular face containing all eight
would allow both actions of all four players, hence contain the empty
coalition. Thus the nonempty graph has neither a pure sink nor a rectangle
protected at every vertex. The selected opening nevertheless has two sure
quitters and two mixing players, and it obeys all original comparisons.

## Smaller terminal components

Every nontrivial terminal component of size at most five is a single directed
square. Every vertex belongs to a simple directed cycle, and in this range
the bipartite cube allows only length four. Two different square vertex
sets intersect in at most an edge and therefore have at least six vertices
in their union. On a terminal square the two free coordinates have their
ordinary mixed equilibrium, while each fixed coordinate is protected
pointwise, using the same refusal comparison if required. A singleton sink
is the corresponding pure case.

The earlier cardinality theorem concerns the minimum and maximum *size of
coalitions* inside terminal components of the full cube, with a specified
empty payoff and assuming every vertex has a strict exit. It locates a pair
inside each such component in four players. The results here concern the
number and arrangement of *vertices* in the nonempty graph. All strict
singleton classes allow orientations outside these criteria. Their
unrestricted existence question remains open.
[Earlier cardinality theorem](CLAUDE_EXTERNAL__TERMINAL_TOGGLE_SCC_CARDINALITY_BOUNDS.md)
· [Earlier distinction between toggle paths and reached dates](CLAUDE_EXTERNAL__PURE_TOGGLE_COLLAPSE_AND_SCC_BOUNDARY.md)
