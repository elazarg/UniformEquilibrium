# A complete grand reward plane at E3

**Ordinary proof and exact integer certificate for review.** Use the
[56 raw receipts on masks 1 through 14 of E3](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#the-benchmark),
zero running and Never reward, and any four finite raw grand rewards
$R_i$. Each row of the following table suffices for an original
uniform-equilibrium payoff. Entries range independently. The first row
includes the entire plane through the original data obtained by varying
2 and 3.

| $R_0$ | $R_1$ | $R_2$ | $R_3$ |
|---|---|---|---|
| $[-7,28]$ | $[-7,31]$ | arbitrary | arbitrary |
| $[-7,\infty)$ | $[-7,\infty)$ | $[88,\infty)$ | arbitrary |
| $[-7,\infty)$ | $[-7,\infty)$ | arbitrary | $[89,\infty)$ |
| $[28,\infty)$ | $[-3,7]$ | arbitrary | $[-3,7]$ |

On the first row with $R_2\le88$, $R_3\le89$ use the
[common triple calendar](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#a-different-equilibrium-tolerates-four-independently-unbounded-grand-receipts).
Every remaining case is covered by a proper stationary profile below,
where some hazards may be zero. This joins the finite cutoff directly
to that calendar. The [asymptotic reciprocal-pair test](ASTRA_FOUR_ACTIVE_CHOICE__GRAND_REWARDS_AT_A_RECIPROCAL_PAIR.md#a-positive-grand-reward-with-an-unbounded-second-leaf)
places its positive cutoff after the two core grand rewards. Here both
of those may even rise without bound on the second and third rows.
The last row varies two grand rewards on different sides of the
reciprocal pairing. Four unrestricted grand rewards remain open.

## Index at the blank row

Subtract one on each nonempty exit in every row. For independent
hazards $q$ let $P_i$ be the unconditional passive centered numerator
on nonempty rival exits, $Q_i$ the centered forced Quit offer, and
$H_i$ rival blank probability. Put
$$
 F_i=P_i-(1-H_i)Q_i,\qquad D_i=\min(q_i,F_i).
$$
A zero of D is complementary and nonnegative. Work on a box
$\prod_i(-1,u_i)$ with $0<u_i<1$, extending these polynomials and
the minimum to negative coordinates. At zero the linear part of F is
$$
 G=\begin{pmatrix}
 0&3&-1&-1\\\\4&0&-1&-1\\\\-1&-1&0&3\\\\-1&-1&3&0
 \end{pmatrix}.
$$
The local degree of D at zero is $+1$ at every fixed finite table.
For the homogeneous map $\min(q,Gq)$ no nonzero complementary solution
can have an active player without its mate (pairs 01 and 23), unless
it is a solo, which has a hostile observer. A lone active pair cannot
balance its positive mate receipts. The full matrix has determinant
66. Compactness on the unit sphere therefore preserves the local
degree under the quadratic remainders. To compute it subtract a
sufficiently small $\epsilon\mathbf1$ from the linear field inside
the minimum, keeping the local sphere free of zeros. Now every
coordinate of $Gq$ must be positive, forcing all four hazards positive.
The unique solution is $\epsilon(15,20,19,19)/22$ with derivative G
of positive determinant there.

For a marked coordinate j, certify the following boundary implication
on the nonnegative part of the four outer faces $q_i=u_i$.
Whenever all coordinates except j are complementary, $F_j<0$.
Then homotope $F_j$ to the constant $-1$ inside its minimum. The
boundary stays zero-free and the final map omits zero, so the degree
on the whole box was zero. Excision supplies a nonzero complementary
root. A solo is impossible by the same hostile observer, since a single
rival's pair participation award is centered zero. Every player thus
faces positive rival absorption. Waiting forever gives $P_i/(1-H_i)$,
and every finite deadline interpolates this and $Q_i$. Positive hazards
mix at equality and quiet players attain the upper endpoint by waiting.
Behavioral deviations mix deadlines along the blank history. Uniform
geometric tails over all deviations give one fixed original target,
restoring the one subtracted on absorption, at every sufficiently long
horizon for each accuracy. The endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
No Lean command was run.

## Boundary certificate

Run the [standalone checker](../experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_GRAND_PLANE.py)
from the repository root.

```sh
python3 -B math/experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_GRAND_PLANE.py
```

For $j=2,3$ respectively use $16u=(10,12,8,8)$.
At $(R_0,R_1,R_j)=(-7,-7,88)$ or $(-7,-7,89)$ respectively, each
closed face box is covered by subboxes on which one of $F_0,F_1,F_j$
is strictly negative. This persists for every increase of the three
prices since $\partial F_i/\partial R_i=-(1-H_i)\prod_{k\ne i}q_k$.
The unused price is invisible. The four leaf counts in face order
are $(1913,2321,85,79)$ and $(92,90,24,75)$ respectively.

For $j=0$ use $16u=(4,12,6,5)$. The tests are $F_0<0$ at 28,
or for some $i=1,3$ either $F_i<0$ at $-3$ or $q_i>0$ and $F_i>0$
at 7. One holds on each subbox. The latter alternatives exclude
complementarity of i on the whole stated interval. The four counts
are $(502,56,13,397)$.

The checker scales probabilities by $2^{18}$, evaluates $P,Q,H$ at
the eight rival vertices, and uses their separate affine dependence
in each probability to enclose the whole box by coordinate intervals.
Writing $V=2^{54}$, it stores $2VP,2VQ,VH$ exactly as integers.
Taking extreme products of interval endpoints for $2VQ$ and
$V(1-H)$ encloses $2V^2 F$ after subtraction from $2V^2P$.
Bisection always covers both closed halves, and exhaustion of mesh
without a strict test raises an error. Thus no floating-point sign,
numerical root, or claim of a uniform positive hazard floor enters
the proof.
