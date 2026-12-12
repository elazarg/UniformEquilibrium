# A return through the negative transfer

**Ordinary proof for review.** The [exterior transfer example](ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#outcome-of-the-exterior-transfer-test)
has an original uniform-equilibrium payoff. The construction uses the
negative output on exactly the same triple branch, choosing a different
input on its two-contact face. Player 2 retains the nonzero pair offer
on 23. No restriction on the own singleton levels is needed.

## Physical data and the reverse construction

Four independent players use behavioral Quit or Continue actions until
a nonempty coalition exits. Live and Never rewards are zero. Subtract
each own singleton level on every nonempty exit. For a passive player
use the sum of its row over the coalition in
$$
 G=\begin{pmatrix}
 0&-2&-5&4\\\\-6&0&-4&6\\\\1&3&0&-5\\\\1&-6/5&4&0
 \end{pmatrix}.
$$
For a participant multiply that sum by $-1$ in rows 0,1,2 and by
$1/2$ in row 3. With hazards q, centered continuation x and rival
survival $H_i=\prod_{j\ne i}(1-q_j)$, the waiting offer is
$P_i+H_ix_i$ for $P=Gq$. The Quit offers are $-P_i$ for the first
three rows and $P_3/2$ in the last.

Take $r\in[.01,.04]$, $v\in[.2,.55]$. Write $d=7/12-v>0$ and
$L=(1-r)^2(1-2r)$. Define u by
$$
 (2+v/2)u=.7r(1-vu)(1-u).
$$
There is a unique continuous solution in $(0,r/3)$ by strict
monotonicity of the difference and the endpoint signs. Start at
$$
 x=(0,0,z,w),\quad
 z=\frac{(41/6-2v)u}{1+du},\qquad
 w=\frac{.7r}{(1-r)(1-2r)} .
$$

* Prepend triple 013 with hazards $(r,2r,0,r)$. The first two
  passive numerators vanish, the last is $-1.4r$, and the choice of
  w ties 3. Player 2 strictly waits. The output is
  $y=(0,0,2r+Lz,-.7r)$.
* Prepend triple 023 with hazards $(vu,0,u,5u/4)$.
  Here $P_0=0$, $P_1=6du$, $P_2=(v-25/4)u$ and
  $P_3=(v+4)u$. Thus 0 and 3 tie by construction and 1 strictly
  waits. Player 2 ties exactly when
  $$
    B=2+Lz/r-\frac{(12.5-2v)u}{r(1-vu)(1-5u/4)}=0.
  $$
  At that equality the output is
  $(0,6du,(25/4-v)u,(2+v/2)u)$.
* Prepend a solo 0 block with aggregate odds $du$. It cancels
  coordinate 1, keeps 0 at zero, and gives exactly z in coordinate
  2. Coordinate 3 returns to w when
  $$
    A=\frac{(2+7/12-v/2)u}{r(1+du)}-w/r=0.
  $$

## Closing both equations

At $v=.2$ the equation for u gives
$$
 A\ge\frac{(2+7/12-.1)(1-.2/75)(1-1/75)}{3(1+.384/75)}
     -\frac{.7}{.96\cdot.92}>.017.
$$
At $v=.55$,
$A\le(2+7/12-.275)\cdot.7/2.275-.7/(.99\cdot.98)<-.011$.

For the other residual, $B=2-.7C/(2+v/2)$ with
$$
 C=\frac{17}{3}
 +(12.5-2v)\frac{u/4}{1-5u/4}
 +(41/6-2v)\left(1-\frac{L(1-vu)(1-u)}{1+du}\right).
$$
At $r=.01$ the parenthesis is at most
$4r+(1+v+d)u\le.04+19/(12\cdot300)$. Hence
$$
 C\le17/3+\frac{12.1/1200}{1-1.25/300}
       +(41/6-.4)(.04+19/3600)<6
$$
and $B>0$. At $r=.04$,
$C\ge17/3+(41/6-1.1)(1-.96^2\cdot.92)>6.5$, so $B<0$.
Projecting $(v+A,r+B)$ back onto the parameter rectangle and applying
Brouwer now gives both equations at once. Fix one solution before
choosing accuracy.

## Play

Repeat the solo block, triple 023, triple 013, in that order. Each
solo block consists of n equal hazards $1-(1+du)^{-1/n}$ for 0 and
no other hazard. At each split date the solo owner is indifferent.
All nonowner waiting values are nonnegative by interpolation between
the two block endpoints. Immediate offers have magnitude at most
six times the split hazard. The assigned values are exact for the
prescribed strategy and the two triple dates have both pure actions
capped by the assigned value.

For a unilateral change every player faces strictly positive rival
absorption per period, independent of n. Waiting to any deadline
therefore costs at most one split-offer error and Never obeys the same
cap by taking limits. Private behavioral changes mix these deadlines
on the unique surviving history. Every replacement absorbs almost
surely, so adding back the singleton levels gives the original payoff
and comparisons. For each fixed n the expected time to absorption is
bounded uniformly over deviations by a geometric period sum. Thus the
finite-horizon expected averages converge uniformly to those terminal
payoffs. Taking n sufficiently large for each accuracy gives the one
fixed original target x plus the own levels.

I used the game-level contract of
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
No Lean checks ran. The proof gives a particular signed game with
arbitrary levels. It leaves general transfers between exterior
components unresolved.
