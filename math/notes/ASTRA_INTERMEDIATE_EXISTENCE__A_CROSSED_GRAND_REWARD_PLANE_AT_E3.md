# A crossed grand reward plane at E3

**Ordinary proof with computer-assisted inequalities for review.**
Fix the [56 raw E3 receipts on masks 1 through 14](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#the-benchmark),
zero live and Never rewards, and raw grand rewards
$$
 (R_0,R_1,R_2,R_3)=(R_0,-1,R_2,-1).
$$
For **every two finite real numbers** $R_0,R_2$ independently the
original four-player game has a uniform-equilibrium payoff. An exact
terminal Nash strategy of period at most four suffices. This is a
second full plane through E3, with one varying coordinate in each
reciprocal pair. The [earlier plane](ASTRA_INTERMEDIATE_EXISTENCE__A_COMPLETE_GRAND_REWARD_PLANE_AT_E3.md)
varies 2 and 3 together and also handles every $R_0\ge28$ here.
For $R_0\le28$, $R_2\le88$ use the
[common triple profile](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#a-different-equilibrium-tolerates-four-independently-unbounded-grand-receipts).
For $R_0\ge-7$, $R_2\ge88$ the earlier plane already suffices.
Thus take $R_0<0$, $R_2\ge88$ and put $\lambda=-R_0/R_2$.
The two arguments below overlap at $\lambda=7/5$.
No assertion for four unrestricted grand coordinates is made.

## Stationary case through ratio 7/5

Use the earlier plane's centered stationary fields F and
complementarity map $D_i=\min(q_i,F_i)$. Use the same degree argument,
now on the box with upper corner
$$
 u=(120586,196608,73400,99615)/2^{18}.
$$
Write $A_i=1-H_i$ for the rival absorption probability and $F_i^0$
for the field with that row's raw grand reward zero. Throughout the
homotopy from the desired ratio down to zero, a complementary point
must satisfy
$$
 F_2^0\ge R_2 A_2 q_0 q_1 q_3,\qquad
 F_0^0+\lambda R_2 A_0 q_1 q_2 q_3\ge0 .
$$
Here $\lambda$ denotes the current ratio. In particular
$$
 F_2^0\ge 88 A_2 q_0q_1q_3,\qquad
 5F_0^0 A_2 q_0 + 7F_2^0 A_0 q_2\ge0.
$$
This uses no division by a possibly missing hazard. Also $F_0^0\le0$
if $q_0>0$ and rows 1,3 must be complementary. The
[boundary checker](../experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_DEGREE.py)
excludes these necessary conditions together on the nonnegative
portion of each outer face. It uses the earlier checker's vertex
enclosures of $2V^2 F_i^0$ and $VA_i$, $V=2^{54}$, with hazards
scaled by $2^{18}$. It tests the final sum only when the first field
is strictly negative and the second upper bound is nonnegative.

At ratio zero, homotope $F_2$ to the constant $-1$ inside its minimum.
A complementary point during this deformation still requires the
undeformed $F_2\ge0$ and $F_0^0\ge0$, so the same boundary exclusion
applies. The final map omits zero. The full degree is zero while
the local degree at blank is one by the earlier calculation at every
fixed table. A nonblank stationary solution follows, with the same
geometric rival absorption argument.

## Four dates for every larger ratio

Use raw values throughout this part. In chronological order use masks
15, 13, 7, 14. Take parameters
$$
 a=89/R_2,\qquad b=R_2/(-R_0)\in(0,5/7].
$$
At the first date parameterize the four hazards by $(X,aY,bZ,W)$.
At each other date use one probability for each of its three marked
players, all others quiet. Thus there are thirteen variables x including
$X,Y,Z,W$. At the first date the two grand contributions to the raw
Quit offers of 0 and 2 become
$$
 -89YZW,\qquad 89XYW,
$$
respectively. At the last date test quiet 0's offer even at raw grand
reward zero. The actual negative value only helps there. All remaining
offers are computed normally with grand table $(0,-1,0,-1)$.
This removes all divisions by the parameters. Only positive a,b are
used for physical play.

For each date t and player i write Q for the raw Quit offer, P for
the raw unconditional passive numerator with blank contributing zero,
and H for rival survival. Write $w_{ti}=Q_{ti}$ at marked positions
and $w_{ti}=P_{ti}+H_{ti}Q_{t+1,i}$ at quiet positions, cyclically.
A quiet player is always marked at the next date. Thus use the thirteen
polynomial residuals
$$
 f_{ti}=P_{ti}+H_{ti}w_{t+1,i}-Q_{ti}
$$
at marked positions and test strict positivity of the three quiet
residuals of the same form. At zero of f these annotations give both
the prescribed values and the unilateral bounds by Bellman recursion.

Put $a_-=1-2^{-11}$ and $a_+=1+2^{-11}$.
The [interval checker](../experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_RETURN.cpp)
verifies the following.

* For every $0<a\le a_-$, $0<b\le5/7$ there is a solution of the
  equalities, with strict quiet guards and all marked hazards in $(0,1)$.
* For fixed $0<b\le5/7$ there is one continuous solution as a varies
  over the full closed interval $[a_-,a_+]$, with all the same
  comparisons and strict hazard bounds except that Z can be signed.
  It starts strictly positive and ends strictly negative.

For an actual $a\ge a_-$, take the first zero $a_*$ of Z on the
second branch. Up to that point use the physical solution at a.
For $a\ge a_*$ use the solution at $a_*$ unchanged. Its first date
now also leaves 2 quiet, so the actual lower grand receipt of 2 can
only improve its waiting guard. There is no other exposure to that
receipt. Player 0 has no grand exposure on the first date and has
already passed the last quiet test at zero, so the actual negative
$R_0$ is admissible as well. This argument needs no matching of
solutions at the seams of adjacent parameter boxes.

On every selected profile, each player faces at least one positive
rival hazard per period. Iteration of the equalities gives the
prescribed terminal values. Both pure actions are bounded above by
the annotations, so iteration of the inequalities bounds every
unilateral behavioral deviation by the initial value. Rival survival
decays geometrically under any such deviation, giving uniform
convergence of long finite-horizon averages to the terminal values
on that table. The target and profile are fixed before accuracy.
Hazards may approach zero as prices diverge. No rate uniform in
the grand rewards is used.

## Exact verification of the polynomial return

The checker covers the two parameter rectangles, extending the upper
b endpoint to the next dyadic lattice point. It subdivides both
directions in the first rectangle and only b in the second. Newton
iteration in double precision supplies candidate data at each cell.
Every quantity passed to the proof as a point is a dyadic integer
multiple of $2^{-40}$. Floating-point approximation quality plays no
role in acceptance.

For a cell parameter $s=(a,b)$ let c be a proposed central solution,
$s_0$ the central parameter, p a $13\times2$ slope matrix and M a
square preconditioner. Put $d=s-s_0$, $y=c+pd$. The code searches
for a symmetric interval vector E of strictly positive radii such
that the following enclosure lies strictly inside E:
$$
 -M f(c,s_0)+(J_s+J_x p)d+(I+J_x)E.
$$
Here J encloses the full derivative of $-Mf$ over an interval box
containing all $(y+E,s)$ for this cell. Hence by integration on the
line from $(c,s_0)$ to $(y+e,s)$ the display encloses
$e-Mf(y+e,s)$ for all $e\in E$. Additionally $(I+J_x)E$ is strictly
inside E, so each fixed parameter has a contraction in the sup norm
weighted by the radii of E. In particular M is nonsingular since
$-J_x$ at each point is invertible. The fixed point gives $f=0$,
and it depends continuously on s inside the closed cell. In the second
rectangle each accepted cell spans the entire a interval, so for
each fixed b just one such cell suffices. The sign of Z on the two
respective a faces is tested using the affine predictor restricted
to that face plus E. The hazard and quiet tests are interval inclusions
on the entire box.

The arithmetic uses ordinary product and sum differentiation with
interval values and outward-rounded products. Stored endpoint integers
are bounded by $2^{60}$, so sums fit signed 64-bit and intermediate
products including the upward rounding offset fit signed 128-bit.
The right shifts use C++20 floor semantics. In the raw receipt array
the only noninteger entry, mask 5 in row 1, is inserted separately
as $-5/2$ in passive terms. It cannot occur as a Quit receipt of 1.
No file of floating-point witnesses or external solver is needed.

From the repository root run the following with Python 3 standard
library and a C++20 compiler supporting GCC's signed 128-bit type.

```sh
python3 -B math/experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_DEGREE.py
g++ -std=c++20 -O3 -ftrapv -ffp-contract=off math/experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_RETURN.cpp -o /tmp/astra_e3_crossed
/tmp/astra_e3_crossed
```

The stationary check printed leaf counts 148, 6, 205, 427.
The return check printed 5 bridge cells and 627 cells total.
The endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
No Lean checks ran. Other sign patterns with several large negative
receipts can alter the other quiet and active offers simultaneously.
They remain outside this plane.
