# Independent check of the two-mixer square extension

Take opposing selected vertices $H_0,H_1$ at distance two. They must
share a sure actor, and their outgoing and predecessor labels must
avoid both changing coordinates. For each $H_j$ let $T_j$ be the
remaining corner with its arrow to $H_j$ along the same coordinate
$i$. Relabel each of the two actions locally, purely as coordinates
for the endpoint probabilities, so $T_0,H_0,T_1,H_1$ take the values
$00,10,11,01$. Give the two axes odds $x,y$. The mass ratio of $T_0$
to $T_1$ involves both odds, but the action comparison for $i$ does
not: it is proportional to $g(T_0)-y g(T_1)$. Thus a single strictly
positive $y$ pays it. The other mixing player's two edges are tied
because every corner already uses its one departure on a different
edge. Its equality holds independently of $x$. The free ratio
$\Pr(H_0)/\Pr(H_1)=x/y$ ranges over all strictly positive values.

The two fixed owners' guards on the heads are the matched-chord
inequalities with this freely variable ratio. Each tail gives a
nonnegative additional slack to both fixed owners, because its
strict departure belongs to $i$. There is no omitted cross term:
the four masses are proportional to $1,x,xy,y$. The two actual
guards can hold even when the head-only interval fails, so the
construction is sufficient. When a sole sure owner can leave a
blank in one corner, the same signed punishment as in the chord
proof gives the nominal zero lower bound on its slack there.
Independence of the root hazard choices and signed long-horizon
refusal completion are preserved.

For an independent census I first generated simple directed cycles
in the punctured four-cube by starting at their minimum mask and
extending to previously unused larger masks. I kept lengths six or
more: a four-cycle already supplies a baseline square. All single
cycles and pairs of disjoint cycles of total size at most fifteen,
canonicalized over the 24 simultaneous player permutations, gave
347 cycle skeletons before checking any feeder or baseline. For each
nonempty subfamily I matched the least remaining vertex with a
vertex at distance one or two, checking both reversed labels. For
distance two I tried the two choices of parallel tail arrows,
accumulating their exact prescribed successor values and rejecting
conflicts. Only after a matching was found did I assign the
remaining feeder arrows, check for additional cycles, reject each
word with a compatible baseline mask, and canonicalize the *full*
successor map. This independent order of enumeration gave **51**
residual orbits, 39 by chords alone. The four populated skeletons
contribute 3, 6, 12 and 30 orbits. Since all residual full-word
stabilizers are trivial, there are **288 additional labeled
thirteen-tie patterns**. This checks the reported sufficient
construction and does not classify all two-proper products.
