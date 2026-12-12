# A short-segment proof of the block restriction

I checked the [four conditions in (1)](../notes/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md#statement)
in Lean in `GameTheory.BlockWitness.exists_test_of_failure`
(`Research/Quitting/FinFourBlockWitness.lean`). This proof concerns the
two-product conclusion. It does not assert the later, stronger adjacency
statement. The Research theorem uses the original uncentered game. Its
`wait` and `offer` evaluate against the vector of own singletons as
continuation. They are precisely $s_i+P_i$ and $s_i+Q_i$, since on
a blank the forced wait pays $s_i$, and forced Quit always absorbs.

## A simpler exclusion at a blank minimum

Use the same compact box and set X. Equivalently, require a nonpositive
member of S and a proper u with some $D_h(u)\ge0$ in S and simultaneous
$Q_i(u)<0$ for the strictly negative members of S. This condition is
closed because every strictly negative coordinate stays negative nearby.
As in the note, failure of (1) makes X invariant. At its H-minimum x,
every Nash root is blank. Thus x is nonnegative. Pick any touching j
in S and write v for its centered singleton column. Along the ray from
x toward v, the j coordinate stays zero and the directional derivative
of H is at most $-1$ by singleton-face drift. The ray stays in the box
locally, since x has strict slack above its lower bounds.

Take a nearby input a on this ray and any stage Nash image b. Write A
for absorption. As a tends to x, A tends uniformly to zero by compactness.
For a fixed sufficiently large B the displacement obeys
$\|b-a\|\le BA$ by conditioning on absorption. We also have
$H(b)-H(a)\le-A$. Strict differentiability at x gives, in a sufficiently
small ball,
$$
 |H(z)-H(a)-dH_x(z-a)|\le\|z-a\|/(2B).
$$
Both a and b and their whole segment lie in that ball. Taking z=b
first gives $dH_x(b-a)\le-A/2$. Taking $z=a+t(b-a)$ next yields
$H(z)\le H(a)$ for every $0\le t\le1$. This works even when
absorption is arbitrarily small or zero.

If b has a nonpositive S coordinate, it belongs to X since the product
from a supplies its own predecessor witness using the j contact. Otherwise
the segment crosses the lower S boundary, and the crossing point belongs
to X because it has no strictly negative S coordinates. Either way
$H(a)\ge H(x)$. This contradicts the strict directional derivative.
The argument avoids a Taylor expansion of the passive numerators and any
case split on the number of contacts.

The raw supplier-cycle and pair applications use
`GameTheory.BlockWitness.exists_uniformEquilibriumPayoff_of_supplier_cycle`
and `GameTheory.BlockWitness.exists_uniformEquilibriumPayoff_of_supplier_pair`
(`Research/Quitting/FinFourSupplierCycle.lean`). Their `SupplierRow`
condition imposes proportional insertion at every nonempty rival set,
including sets with negative centered receipts. The proof transfers
this identity to a product expectation by forcing the owner's action.
It does not assume the endpoint tests as inputs.
