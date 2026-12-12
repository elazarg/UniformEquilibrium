# All passive prices on a single joining ray of the thirteen-tie face

Use the thirteen-tie face in the [sure-opening audit](../feedback/FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD__BY_GLOBAL_INDEPENDENT.md#actual-sure-openings-on-the-thirteen-tie-face).
Write a string of digits for a rival coalition. In the following table
every omitted joining increment is zero. All displayed coefficients are
strictly positive magnitudes.

| Owner | Positive increments | Negative increments |
|---|---|---|
| 0 | $d_0(3)=C$ | $d_0(1)=-B$ |
| 1 | $d_1(0)=A$ | $d_1(2)<0$ |
| 2 | $d_2(1)=h$ | $d_2(0)=-a$, $d_2(3)=-b$, $d_2(01)=-c$ |
| 3 | $d_3(2)=K$ | all six other entries |

**Claim.** Suppose $G_{03}>0>G_{30}$, $G_{13}>0$, $G_{01}\ge0$
and $bB\ge hC$. Fix all singleton receipts, all sixteen higher passive
receipts, all signed own levels and all indicated joining magnitudes
apart from $K$. For all sufficiently large $K$ the original game admits
a stationary uniform-equilibrium payoff. No approximate sure opening
exists at any sufficiently large such $K$ by the linked audit. Neither
threshold is asserted uniform over unbounded choices of prices.

For each row write $S_i$ for the sum of nonempty rival odds monomials,
$P_i$ for their sum weighted by the centered passive receipts, and $D_i$
for their sum weighted by the joining increments. The stationary residual
is $F_i=P_i-S_iD_i$. Waiting is optimal when $F_i\ge0$ and mixing requires
equality. Every constructed support contains players 0 and 3, so at least
one geometric rival remains under any unilateral deviation, and these
terminal comparisons give the original signed uniform payoff.

Set the odds of 0,1,2,3 to $(x,y,et,z)$ with $e=1/K$. After replacing
$K(et)$ by $t$ in row 3, the residuals are polynomials also for signed $t$
and $e=0$. In the latter limit the first two are
\[
 F_0=G_{01}y+G_{03}z+Z_0(13)yz+(y+z+yz)(By-Cz),\quad
 F_1=G_{10}x+G_{13}z+Z_1(03)xz-(x+z+xz)Ax .
\]
For any $y>0$, the first is a downward quadratic in $z$ with strictly
positive constant. Its unique positive root is simple; at $y=0$ it
extends to the simple positive root $v=G_{03}/C$. At every such $z>0$,
the second is a downward quadratic in $x$ with positive constant,
and likewise has a unique simple positive root $x=x(z)$. Put $x_1=x(v)$.
As $y\to\infty$, $z/y\to B/C$. For example, substitution of
$z=(B/C\pm\epsilon)y$ gives opposite signs from the cubic leading term
for each $0<\epsilon<B/C$. Similarly $x(z)$ tends to the unique positive
root of $G_{13}+Z_1(03)x-Ax(1+x)=0$, by dividing the polynomial by $z$
and bracketing that root on either side.

In row 3 let $S=x+y+xy$. Write $D_3^0$ for its joining sum without
player 2. At $e=0$ the row reads $F_3=P_3-S(D_3^0+t)$. Set
$t=P_3/S-D_3^0$. This defines a possibly signed path at every finite
$y\ge0$. As $y$ grows, $P_3/S$ stays bounded and $D_3^0\to-\infty$
by the negative singleton-1 join. In row 2 one has exactly
$D_2=-ax+hy-bz-cxy$, so $D_2/y$ tends to
$h-bB/C-c\lim x<0$, including equality in the assumed magnitude bound.
The conditional mean $P_2/S_2$ stays bounded. Consequently one can choose
a finite $M>0$ such that both $t$ and $F_2$ are strictly positive at $M$.

The equations $(F_0,F_1,F_3)=0$ along $0\le y\le M$ have triangular
Jacobian in $(z,x,t)$ at $e=0$. The first two diagonal entries are strictly
negative derivatives at simple positive roots, and the last is $-S<0$.
Compactness, the implicit function theorem and local uniqueness glue the
nearby solutions for small $e$ into a continuous path, uniformly close
with its first derivatives. All $x,z$ remain positive. At $M$ the pair
$(t,F_2)$ is in the open positive quadrant. If it starts outside this
quadrant or on its boundary, follow the path to an entry into the closed
quadrant on its boundary. There either $t=0,F_2\ge0$ or $t\ge0,F_2=0$.
Both satisfy the original stationary comparisons at this finite positive
$e$. This argument imposes no simplicity requirement on an encountered
zero of $F_2$. If $y=0$ the assigned equality $F_1=0$ still pays the
silent owner.

It remains possible that the path already starts strictly in the quadrant.
Write $d=-d_3(0)>0$, $u=-G_{30}/d>0$. At $y=e=0$ one has $t=G_{30}+dx$,
hence $t$ is negative at the start if $x_1<u$. If $x_1=u$ the point
$(x,y,t,z)=(u,0,0,v)$ satisfies all three equations for every $e$,
so local uniqueness gives exactly this boundary start. Therefore only
$x_1>u$ needs attention. On the separate branch $y=0$ solve just
$F_0=F_3=0$ with parameter $x$ on a compact interval from $u$ to
a little past $x_1$. Their Jacobian in $(z,t)$ at $e=0$ is triangular
with diagonal $-G_{03},-x$; the branch there is $z=v,t=G_{30}+dx$.
The nearby actual branch starts exactly at $t=0$ at $x=u$, and
$\partial_x t>0$ by uniform derivative convergence. Along it $F_1$
is strictly positive until its first simple zero near $x_1$: at $e=0$
it is the preceding downward quadratic at $z=v$, with precisely this
sign and negative derivative at its zero. Local uniqueness identifies
this first zero with the initial point of the three-equation path. If
$F_2(u)\ge0$, the pair 03 itself works. Otherwise $F_2$ changes sign
on this branch before or at its end, since the end was strictly in the
positive quadrant. There $F_1\ge0,t\ge0$ and all four original
comparisons hold. This proves the claim.

The strict singleton sign assumptions occur, up to simultaneous relabeling,
in W12, W15, W16, W17 and W19. Reproduce this sign check from the root:

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from itertools import permutations
from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import EDGES,WITNESSES
counts = {}
for i,w in enumerate(WITNESSES,1):
    g = dict(zip(EDGES,w))
    number = sum(min(g[a,d],g[a,b],g[b,d])>0 and g[d,a]<0
                 for a,b,c,d in permutations(range(4)))
    if number:
        counts[i] = number
assert counts == {12:1,15:1,16:2,17:1,19:1}
PY
```

No choice of higher passive receipts was made to arrange a sign crossing.
The endpoint $M$ and the two implicit-function neighborhoods are chosen
after fixing the monetary table. This argument covers no general simultaneous
divergence of passive receipts with $K$ and leaves the finite middle of
the joining ray open.

## Exact structural census at thirteen ties

Run `python3 math/experiments/FIN4_THIRTEEN_TIE_FACES.py` from the repository
root. The [driver](../experiments/FIN4_THIRTEEN_TIE_FACES.py) constructs the
597 baseline masks; the [counter](../experiments/FIN4_THIRTEEN_TIE_FACES.cpp)
scans actual signed partial words, not their potentially many strict refinements.
There are $\binom{28}{13}2^{15}=1,226,904,698,880$ labeled partial words.
With no weak sink each of the fifteen nonempty vertices must have exactly
one strict outgoing arrow. Choose one neighbor of each vertex, excluding
mutual choices (one edge cannot point both ways). This encodes each
sink-free face exactly once. The scanner intersects the sets of baseline
masks compatible with each chosen signed edge. The intersection is empty
exactly when no strict refinement satisfies a baseline mask.

There are 20,901,168 sink-free labeled faces. Of all the partial words,
exactly **6,521,520** have no baseline refinement, in **271,730** orbits
under simultaneous relabeling of the four players. Every orbit has size
24. All other 1,226,898,177,360 partial words have an original payoff at
every magnitude by baseline coverage and fixed-table joining refinement.
For arbitrary singleton matrices this uses generic singleton approximation
while preserving the actual joining increments, as in the sure-opening audit.
This count gives necessary locations for a counterexample; a surviving
partial word need not contain a failed game.

| Directed cycle lengths | Residual labeled words | Residual orbits | Directed cycle patterns up to relabeling, with feeding arrows erased |
|---|---:|---:|---:|
| 6 | 2,622,624 | 109,276 | 8 |
| 6 and 6 | 21,888 | 912 | 48 |
| 6 and 8 | 1,248 | 52 | 16 |
| 8 | 3,057,072 | 127,378 | 29 |
| 10 | 708,864 | 29,536 | 66 |
| 12 | 105,216 | 4,384 | 106 |
| 14 | 4,608 | 192 | 56 |

Any directed four-cycle is a cube square. Its bottom corner belongs to
the graph, hence is nonempty and provides a player who quits throughout
the square. The four strict departures at its corners already stay within
the square. All boundary comparisons therefore point inward or tie. The
square's face mask admits a strict refinement. This explains the omission
of cycles of length four. The eight-cycle in the theorem visits all four
singleton vertices, in the order $0,1,2,3$, passing each time through
the adjacent pair. Exactly 2,240 residual orbits have that same directed
cycle up to relabeling; the stationary proof above uses the indicated
feeding arrows as well.

Two checks accompany the enumeration. Inclusion-exclusion on forbidden
mutual-neighbor choices gives matchings of the fifteen-vertex graph:
a matched edge contributes $-1$, and every unmatched vertex contributes
its full degree. The driver evaluates this independently by vertex
deletion and recovers the sink-free total. The scanner separately counts
lexicographically canonical full words and stabilizer sizes. Their
fixed-point sum divided by 24 gives the same orbit count within each
cycle group, and the summed orbit sizes recover the labeled total.

A six-cycle can lie on a sure-owner face without paying that owner. Use
the following two directed cycles on coalition masks:
`1,3,2,6,4,5` and `8,10,11,15,13,12`. Close each cycle at the first
listed vertex and add arrows $7\to3$, $9\to1$, $14\to6$. The strict
edge mask is 94782303 and its positive entries have mask 10617105.
Each baseline mask disagrees on at least one fixed edge. On the face
where player 3 is sure, the missing vertices 9 and 14 are antipodal.
A product avoiding both must fix at least two of the three other
coordinates. A pure rival product at a cycle vertex is strictly invaded
along the cycle. A one-proper rival product needs a tie on its internal
edge, and all edges joining two remaining vertices belong to the induced
cycle and are strict. Hence every rival Nash product places positive
probability on 9 or 14; compactness gives a positive minimum for fixed
rival increments. Owner 3's only nonzero joins are negative at those two
rival corners. Increase both losses to the same sufficiently large
magnitude while keeping every rival comparison and all passive
receipts fixed. Conditional on refusing, player 3 can always choose
Never after a blank, with a lower bound depending only on its fixed
passive receipts and zero. This dominates the sure opening, uniformly
over rival Nash products. The example concerns the proposed particular
sure-owner construction; other players or equilibria may still work.

The [independent ray review](../feedback/GLOBAL_INDEPENDENT__ALL_PASSIVE_PRICES_ON_A_SINGLE_JOINING_RAY_OF_THE_THIRTEEN_TIE_FACE__BY_UNRESTRICTED_ENDGAME.md)
also weakens the magnitude condition at a single finite passive receipt.
Indeed the endpoint only requires $h-bB/C-c\lim x<0$. If $h>bB/C$, put
$T=(h-bB/C)/c>0$. The root bracketing gives this strict endpoint
whenever $Z_1(03)>A(1+T)-G_{13}/T$. Thus arbitrary positive magnitudes
of the fourteen joins are permitted with fifteen passive receipts free.
The same review gives an additional boundary test at equality.

## One neighborhood for all 8192 strict refinements and all large gains

At any reference input satisfying the ray theorem (more generally, its
strict sign endpoint at finite $M$), put all raw entries other than $K$
in a parameter vector $p$. Use joining and passive coordinates, so
changing a passive entry while holding its joining increment fixed also
moves the corresponding participant receipt. There exist $\rho>0$ and
$K_0<\infty$, both fixed before the perturbation, such that every input
within $\rho$ of this reference in those coordinates and every $K\ge K_0$
admits a stationary equilibrium with 0 and 3 proper. In particular all
thirteen zeros may be replaced independently by small increments of
arbitrarily prescribed strict signs, held fixed for the entire infinite
tail. This gives a tube in every one of the 8192 residual words. Both
constants may depend on all the finite reference prices. This statement
does not transfer the tied-table no-sure assertion to every tube.

Here are details at the contact where two branches meet. Treat $(p,e)$
as a joint parameter in the three residual polynomials after the single
cancellation $K(et)=t$. The implicit-function argument on $[0,M]$ for
the three-equation path B works on a common neighborhood of $(p_0,0)$.
Its positive endpoint inequalities and positive incumbent odds persist.
For path A take a compact interval of strictly positive $x$ containing
both $u$ and $x_1$ in its interior, regardless of their original order.
The two-equation implicit solutions there persist with $\partial_x t>0$.
At the reference the remaining row $F_1$ is a downward quadratic with
a simple zero at $x_1$. Locally its derivative remains negative; on
the rest of this compact interval its sign is separated from zero.
Hence it has exactly one zero $x'$ on the perturbed A branch, and it is
nonnegative to its left. Local uniqueness for the three equations shows
that the B start lies exactly at $x'$ on A. The reference zero of $t$
on A has positive derivative and lies at $u$. At finite $e$ its
perturbation $u'$ is also the literal 03 pair, since $y=t=0$. The two
active singleton equations fix positive pair odds continuously by their
unchanged strict signs. In particular the relative order of $x'$ and
$u'$ need not be chosen in advance.

Follow B as in the preceding proof if it starts outside the open
positive quadrant. Otherwise $t(x')>0$, whence $x'>u'$. If $F_2(u')\ge0$
the pair pays, as $F_1(u')\ge0$. Otherwise $F_2$ crosses zero between
$u'$ and $x'$, where $t\ge0$ and $F_1\ge0$. This proves the assertion
uniformly on a sufficiently small product of a parameter ball and an
interval in $e$ containing zero. There is no division by the separation
between $x_1$ and $u$. Small independent changes of previously vanishing
joining increments are included because they multiply ordinary bounded
polynomials of the odds on these compact paths.

### Comparison with the full-owner-axis shell

In W15, W16 (both placements) and W17, the sole favorable donor of row
3 is 2. Their strict-refinement tails are already in the favorable-donor
specialization of the [one-row theorem](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#only-gains-against-favorable-singleton-donors-need-grow).
The positive invader at donor 3 can always be row 0. In W12 and W19
row 3 has favorable donor 1, and $d_3(1)<0$ at the reference and at
every sufficiently small strict refinement. Against only donor 1 at odds
$w>0$, the signed stationary residual has the sign of
$G_{31}-w d_3(1)>0$. Thus no shell surrounding blank can have strict
negative row-3 residual everywhere, including when $K$ is arbitrarily
large. W12 has favorable donors $\{1\}$ in that row and W19 has
$\{1,2\}$, so neither favorable-donor theorem supplies this $K$-tail.

For a concrete reference choose the printed W12 witness in roles
$(3,2,0,1)$, with nonzero off-diagonal rows given by
\[
 G=\begin{pmatrix}0&1&-3&2\\2&0&-3&1\\3&-2&0&-1\\-1&3&-1&0\end{pmatrix}.
\]
Take all unmarked strict magnitudes one, all centered higher passive
receipts zero, and own singletons one. Here $bB=hC$. In every nearby
strict refinement with $d_1(3)<0$, all four full-axis outer-shell tests
fail at every $K$: rows 0,1,2,3 have a positive $G$ and negative join
against donors 1,3,0,1 respectively. Each continuous axis from rival
blank to the pure donor has positive wait residual throughout its
positive proper part. The tube theorem supplies the equilibrium at
these very inputs. These shell failures need not preclude a different
sure opening or another former producer.

### A nonsure-required tube in 256 of the refinements

Choose positive signs for all five tied entries in row 0 (rival sets
2,12,13,23,123), and either sign independently for each of the eight
other ties. On any limiting sure product with 2 or 3 sure, player 0 sees
strictly positive joining increments at every rival corner. Thus it must
itself be sure. Every potential sure opening therefore has 0 or 1 sure.

On these last two faces the unbounded join $K=d_3(2)$ is never accessed
by row 3 in comparing its actions: the rival coalition always contains
0 or 1. All other rows' receipts are independent of $K$. Suppose there
were nearby inputs approaching the reference and a limiting sure product
on either face at each. Extract a common sure label $h\in\{0,1\}$ and
take a convergent subsequence of the products. At every input, the
comparisons for actors other than $h$ are the literal first-action
comparisons independent of all future behavior. If $h$ itself faces a
rival approaching sure, the effect of an arbitrary child after a blank
vanishes in its comparison, since its row receipts are uniformly bounded.
In particular every player facing a sure rival in the limiting reference
product satisfies the nominal joining comparison. This is impossible:
with 0 or 1 sure, row 3 strictly waits at every corner; with 0 sure,
row 2 then strictly waits (both 0 and 01 are negative), so 1 surely
joins, and 0 strictly prefers refusing. With just 1 sure, if 2 is sure,
row 1 has a strictly negative comparison unless 0 is sure, which has
just been excluded. If 2 is not sure, at the reference row 0 strictly
waits against 1 and 12 since 1 alone occurs with positive probability
and the other join is zero. Row 2 now surely joins, a contradiction.

For rigor with approximations, at each *fixed finite* candidate game a
vanishing-regret sequence approaching a sure opening would first give,
by compactness and boundedness of that game, a limiting product with a
sure player. Every comparison against a sure rival is exact there, and
when a designated sure player faces an almost sure rival along a sequence
of such products its possible child advantage is bounded by the row's
payoff range times the rival blank probability. This latter range is
uniform across the candidate inputs for the designated player 0 or 1.
The preceding contradiction shows that a sufficiently small fixed
neighborhood excludes such a sure limit for every positive finite $K$
in the 256 specified strict refinements. Intersect this neighborhood with
the equilibrium tube. For each resulting game with $K\ge K_0$ a proper
stationary equilibrium exists and approximate sure openings are excluded.
In the W12 example one may also impose $d_1(3)<0$, leaving 128 refinements
that simultaneously fail every full-axis shell test. No positive regret
floor common to the entire neighborhood is asserted.
