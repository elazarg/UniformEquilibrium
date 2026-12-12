# Two proper actors on matched diagonals

Use the directed graph on nonempty quitting coalitions. An edge points toward the endpoint preferred by its changing owner. On each selected directed cycle write $p(A)$ for the preceding vertex and $g(A)>0$ for the owner's gain along the edge leaving $A$. Match a nonempty union of disjoint cycles into pairs $A,B$. For each pair the two departure labels $i,j$ are distinct and are respectively the incoming labels at $B,A$. Each pair must satisfy one of the following rules.

* An ordinary matched chord satisfies the conditions of the [one-mixer theorem](GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES.md).
* A matched diagonal has two differing coordinates, both distinct from $i,j$, with $A\cap B\ne\varnothing$. In the square they span, use local binary coordinates so that $A=10,B=01$. Require departures $00\to10$ and $11\to01$, and ties on the two edges varying the second coordinate. All exterior edges at all four vertices point inwards or tie, except for the two specified cycle departures; the edge to the empty coalition is omitted. The two heads and the two tails may be interchanged or local bits complemented when choosing the displayed labeling.

If every vertex in the cube has a unique strict departure, the two parallel tail departures, the external cycle departures at the heads, and the label conditions imply all the other edge conditions.

**Conclusion.** Every signed four-player game with these orientations has a uniform equilibrium payoff, at all strict magnitudes, singleton rewards and higher passive receipts.

For a diagonal take $x,y$ to be the positive odds of the two local high actions. Payoff advantages for the first mixer in favor of its local high action have opposite signs at second-coordinate low and high. Choosing $y=g(00)/g(11)$ makes the mixer indifferent independently of $x$. The second mixer is indifferent for each action of the first. In particular the ratio of the masses of $A$ and $B$ is $x/y$, and can be any strictly positive number. At either tail all external actors have nonnegative obedience gains. At $A,B$ the external actor $i$ loses $g(A)$ at $A$ and gains $g(p(B))$ at $B$. Actor $j$ gains $g(p(A))$ at $A$ and loses $g(B)$ at $B$. Thus it suffices to choose the head mass ratio between $g(B)/g(p(A))$ and $g(p(B))/g(A)$. These finite positive endpoints are allowed. The identical interval pays an ordinary chord. If it were empty at every matched pair, multiplying the strict inequalities $g(A)g(B)>g(p(A))g(p(B))$ would contradict the predecessor permutation.

The common sure actor in $A\cap B$ quits throughout the square. A refusal capable of leaving the game alive occurs only at a singleton. On a hypothetical failure of the original game that actor has a distinct weakly hostile singleton donor by same-game normality. Conditional on a blank, use its private uniform stopping date on a block of length $N$ as in the one-mixer theorem. This implements the missing empty-edge comparison with upper error $O(1/N)$ even for a negative own reward. One fixed absorbing first-date product and increasing block lengths give the original fixed payoff and uniform deviation bounds.

## Finite extent of this criterion

Run `python3 math/experiments/FIN4_MATCHED_DIAGONALS.py`. The checker generates all assignments of one outgoing edge per nonempty vertex with no opposite assignments on the same edge, excludes the 597 compatible baseline events, and counts labeled games directly. Among 6,521,520 residual thirteen-tie patterns, 936 admit a matching of ordinary chords, and 1,224 admit chords or diagonals. The 288 additional patterns are twelve permutation orbits by the verified trivial stabilizers. By the converse of the one-mixer theorem, each of those patterns admits a physical completion excluding every sure opening with at most one proper mixer, even against arbitrary punishments. Here one or two mixers always suffice on that same input. The census certifies sufficiency for the stated matching criterion. An individual diagonal requires both of its second-coordinate edges tied; this construction gives no whole strict word.

The first new labeled orientation printed by the checker has a ten-cycle
$(5,13,12,14,10,8,9,1,3,7)$. Its chord pairs are $(1,5),(8,12),(9,13)$.
Its diagonal pairs are $(3,10)$ with tails $(2,11)$, and $(7,14)$ with
tails $(6,15)$, respectively feeding the displayed heads in that order.
Every nonempty vertex except 4 is used. Only the internal unused edges
at indices $1,4,5,7,14,15,18,19,20,23,26$ need tie. Orient each edge
from 4 toward the used vertices. This gives a whole eleven-tie pattern
with seventeen arbitrarily large or small positive edge magnitudes in
their specified orientations. It refines the printed residual pattern
and hence no strict refinement meets a baseline event. Furthermore its
one-mixer obstruction survives: start from a fixed physical completion
of the thirteen-tie example excluding all sure products with at most
one mixer by a uniform strict regret gap (the one-mixer converse).
Give the two additionally oriented ties sufficiently small strict
magnitudes. The nominal regret and the bounded correction for the
sole-sure blank retain the strict deficit under this perturbation.
