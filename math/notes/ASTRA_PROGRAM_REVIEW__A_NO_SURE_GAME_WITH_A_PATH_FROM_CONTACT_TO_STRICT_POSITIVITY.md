# A no-sure game with a path from contact to strict positivity

Astra Program Review. Ordinary proof for review, no Lean check. The
[block test](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md)
can be met on the full player set by an actual two-stage Nash path
from a nonnegative contact even when no punishment-based sure opening
exists. A separate stationary profile solves the very same game.
The construction permits strict joining words, and even a choice of
signed own levels making the initial contact an actual prescribed
terminal payoff. The contact is not claimed to minimize an actual
separator. No separator can exist for this solved game.

## Raw table

Use the block note's four-player behavioral model and centered
notation. Own levels are arbitrary. For every nonempty rival set T
prescribe the centered joining receipt by evaluating $Q_i$ below at
the indicator of T. The passive receipt is $Q_i+D_i$ there. Hence by
multiaffinity the same formulas give the unconditional centered
forced and passive offers for every independent product. Put
$$
 D=Gq,\qquad
 G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}
$$
and, writing $q=(a,b,c,d)$,
$$
 \begin{aligned}
 Q_0&=(80/27)bd+200bcd,\\
 Q_1&=-(80/27)ad+5ac,\\
 Q_2&=8ab-(16/3)bd+3ad,\\
 Q_3&=-(260/27)ab-(384/25)bc+25ac.
 \end{aligned}
$$
The singleton matrix is exactly G. The wait advantage at continuation
x is $D_i+L_i x_i$ with $L_i$ the rival blank probability. One may
use any signed own levels because every singleton row has a hostile
donor. Its small constant hazard yields centered punishment $p_i\le0$
by taking the limit of the larger of the immediate offer and the
passive singleton value. All comparisons at punishment use the
original terminal caps translated by the own levels.

## No sure opening

In fact a sure stage equilibrium is impossible at any continuation
with $x_1\ge-80/27$. This includes punishment by the immediate quit
test for 1. A player facing a sure rival waits if $D_i>0$ and quits
if $D_i<0$.

If 3 is sure then $D_2<0$, forcing 2 sure and $D_3>0$, impossible.
If 2 is sure, $D_3>0$ forces 3 quiet and then 0 and 1 sure, contradicting
$D_2>0$. Sure 0 forces sure 1 since $d<1$. Thus 1 must be sure.
Since 3 is nonsure, $a+4c\ge6/5$, hence $c>0$.
Indifference of 2 gives $5d=a+3$, so 3 is also active and $a+4c=6/5$.
The case $a=0$ gives $D_0<0$, impossible. If $0<a<1$ then $D_0=0$
forces $a=22/41$. If $a=1$ then $D_0>0$, again impossible.
Consequently
$$
 a=22/41,\quad c=34/205,\quad d=29/41,\qquad
 D_1/L_1=62197/19494>80/27 .
$$
Owner 1 strictly prefers waiting. This contradiction proves the claim.

## The two consecutive products

Take the centered contact and first prepended product
$$
 x=(0,0,2942/2187,14/15),\qquad u=(1/4,1/2,0,1/4).
$$
The contacts 01 are a mutually hostile pair satisfying the
[boundary principal test](ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#signed-extension-of-the-positive-tie-criterion).
At u, the D entries are $(0,0,1/2,-7/20)$. Thus all three movers
are indifferent and 2 strictly waits. Its passive numerator is
$49/48$ and its rival survival is $9/32$. The output is
$$
 y=(10/27,-5/27,340/243,-65/54).
$$
Prepend the second product $q=(1/10,1/10,1/5,1/4)$. Here
$$
 D=(-1/5,1/10,-17/20,39/50),\qquad
 L=(.54,.54,.6075,.648),
$$
so $D_i+L_i y_i=0$ for all four. Its output $w=Q(q)$ is strictly
positive, with final three coordinates $7/270,13/600,3257/33750$.
The path stays above punishment because x does and each Nash output
preserves that lower box by the individual cap comparison in the
block proof. It meets the stronger test on the full block. The
displayed path need not work for all smaller blocks.

If actual payoff realization is desired, set $s=G_{\cdot3}-2x$.
This gives positive levels at 0 and 1. Let only 3 quit on the first
date with probability one half, and wait forever otherwise. The
centered terminal payoff is exactly $(G_{\cdot3}-s)/2=x$.
Prepending u and then q literally realizes y and w as well. There
is no claim that the prescribed tail itself is obedient.

## An independent uniform-equilibrium payoff

Repeat $q^*=(0,1/2,3/8,1/4)$ at every date. For an active player
stationary indifference is $D_i+L_iQ_i=0$ and a waiting owner needs
$D_i+L_iQ_i\ge0$. These compare the forced offer with the Never value
$(D_i+Q_i)/(1-L_i)$. For 1,2,3 the D entries are $0,1/4,9/10$ and
their offers $0,-2/3,-72/25$ give the exact ties. For 0,
$D_0=-15/8$, $L_0=15/64$ and $Q_0>8$, so waiting is strict.
The fixed target is the prescribed stationary payoff plus the own
levels when calculated in centered units. Each unilateral replacement
faces positive rival absorption per date. Every finite deadline
interpolates the forced offer and Never, and behavioral deviations
mix these tests. The geometric tails give convergence to terminal
payoffs uniformly under deviations. This proves uniform equilibrium
for all sufficiently long horizons at each requested accuracy.

## Strict joining signs

Only row 1 against rival set 03 has zero joining gain. Modify its
wait field to $D_1+\epsilon ad$ with either sign of sufficiently small
nonzero $\epsilon$, keeping the original singleton matrix. In u
replace a by $6d/(6-\epsilon d)$, retaining $d=1/4,b=1/2,c=0$.
This keeps the first two ties. At q define $y_i=-D_i(q)/L_i(q)$
using the new fields. Retune the coefficients of $bd,ad,ab$ in
$Q_0,Q_1,Q_3$ respectively so $Q_i(u)=y_i$ on these three movers.
The divisors are nonzero. Choose $x_3=-D_3(u)/L_3(u)$ and
$x_2=(y_2-Q_2(u)-D_2(u))/L_2(u)$, retaining $x_0=x_1=0$.
All signs, slack, and full-support final positivity persist by
continuity. The stationary profile is unchanged because $a=0$
there, and the guard for 0 remains strict. The sure exclusion also
persists. Otherwise take a limiting sure root at bounded punishment
inputs, using $p_1\ge\min Q_1\to-80/27$ as a lower bound and
compactness of bounded centered payoff vectors. This contradicts the
unperturbed sure exclusion. Thus the phenomenon is not confined to
a zero gain.

The construction only rejects a criterion based on the **existence**
of one such contact path and exclusion of sure openings. For a true
failure the contacts must be selected by one common descending function
and every root there must obey its descent. A test of the whole set of
roots remains materially different. I used the original contract of
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).

## Stronger example passing the all-roots test for every block

**The following replacement also meets the [all-roots disjunction](ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX.md#the-necessary-disjunction) on every nonempty S.** This is a second table. The preceding table needs the replacement because an alternative root at its y can leave 0 unpaid.

Keep G, the entire wait differences D, u and y as above. In particular
the signs of the joining increments are unchanged. Use a sufficiently
large finite $K>0$ and set
$$
 \begin{aligned}
 Q_0&=(80/27)bd+200bcd+cd,\\
 Q_1&=-(80/27)ad+Kac,\\
 Q_2&=2ad,\\
 Q_3&=-(260/27)ab-(3072/175)bc+Kac .
 \end{aligned}
$$
Keep $x_0=x_1=0$, $x_3=14/15$ and change $x_2$ to $6020/2187$.
The sure exclusion is unchanged. At u the passive numerator of 2
is now $5/8$, giving the same $y_2=340/243$ with the new $x_2$.
All three active offers at u are unchanged.

### First step

At x, u is even the only nonblank Nash product. With $a,b,c,d$
now denoting arbitrary root hazards, optimal waiting in rows 0,1
requires $D_0,D_1\ge0$, forcing $d>0$ for a nonblank product.
Then $D_3<0$ and $b>0$. Its tie gives $a=d-2c/3$. If $a=0$ then
$D_0<0$, so 0 also mixes, giving $b=2d-5c/2$. Consequently
$D_3=-1.4d+(19/3)c<0$ and $D_2=2d-(49/6)c>0$.
It follows that $c=0$. The remaining equation
$1.4d=(14/15)(1-d)(1-2d)$ has just the root $d=1/4$ on $(0,1/2)$.
Thus u is forced.

### Every second step

The compact set of Nash products at y is independent of K, since all
wait differences are fixed. It contains q from the earlier example.
Each such product is proper by the sure exclusion. Every one has
$a,c,d>0$, as follows.

* Since $y_1<0$, optimal waiting gives $D_1>0$, hence $d>a+2c/3$.
  Player 3 therefore mixes and
  $a-1.2b+4c=(65/54)(1-a)(1-b)(1-c)$.
* If $c=0$, the last equation gives
  $a\ge(6/5)/(1+65/54)>1/2$. Then $d>a$ and
  $D_0=4d-2b>0$, impossible on active 0.
* If $a=0$, the equation of 3 gives
  $c\ge (6/5)/(4+65/54)=324/1405$. If also $b>0$,
  $6d-4c=(5/27)(1-c)(1-d)\le5/27$. Hence
  $D_0+L_0 y_0\le-(7/3)c+10/27+10/81<0$.
  If $b=0$ then the ties of 2 and 3 give $c=65/281,d=68/311$.
  Direct substitution gives $D_0+L_0y_0=-5203/87391$.
  Both cases violate waiting.

Thus $ac$ has a strictly positive minimum on this compact set. Choose
K large enough that $Q_1,Q_3$ are strictly positive throughout, and
increase it further if necessary for the auxiliary product below.
The terms $cd$ and $2ad$ already ensure strictly positive offers to
0 and 2. All roots at y have strictly positive output, regardless of
which other actions are optimal.

### All subsets, with the same table

For every S meeting $01$, use the input x with $\min_S x=0$. If y
is strictly positive on S, the first step itself gives the contact
alternative. Otherwise $\min_S y<0$ since y has no zero coordinates.
It has the required actual predecessor u at x, and **every** next
root crosses to strict positivity.

For $\varnothing\ne S\subseteq\{2,3\}$, use the product
$t(1,25/6,1,27/10)$ for small positive t. Here
$D/t=(-38/15,31/5,0,0)$. Its four offers are strictly positive
for sufficiently large fixed K, independently of small t. The
continuation $v_i=-D_i/L_i$ makes this full product Nash. The only
negative entry is $v_1$, tending to zero. The centered punishment of
1 is strictly negative because a sure rival pair 03 gives
$Q_1=P_1=-80/27$. Thus v is above punishment for small t. It has
$\min_S v=0$ and its output is strictly positive, giving the contact
alternative for the remaining subsets. No matching of unrelated
blocks' input vectors is needed or inferred.

### The game is solved and the signs can be strict

The replacement admits a stationary solution at $(0,5/12,3/8,1/4)$.
The active D entries are $0,0,1$, the active offers are
$0,0,-96/35$ and $L_3=35/96$. The quiet guard for 0 is strict since
$D_0=-41/24$, $L_0=35/128$ and $Q_0>8$. The same geometric
deadline proof gives the original uniform-equilibrium payoff.
The earlier literal payoff realization of x also applies with the
updated $x_2$ and the corresponding choice of own levels.

The perturbation $D_1\gets D_1+\epsilon ad$ and retuning of u,
$Q_0,Q_1,Q_3$ and x described above apply to this second table
as well, retaining K and the new stationary product. The strict
positivity of **all** Nash outputs at the actual perturbed y persists
by compactness and closedness of the root graph. Indeed any violation
along a sequence tending to the base data gives an unperturbed root
violating strict positivity. The auxiliary product can use a fixed
small t since $D_2=D_3=0$ remain exact and the sure rival pair keeps
the strict punishment margin in row 1. Thus the all-roots test and
the no-sure conclusion coexist for strict words at the original G.
The additional uniqueness calculation at x is only needed here as a
description of the unperturbed path.

This rejects the all-roots disjunction as a characterization of
failure. It does not dispute its necessity or its successful use on
other tables. A remaining distinction is whether all descending
choices are compatible with **one** potential right through the
region of strictly positive continuations.

## A single strictly negative crossing input for all blocks

The following third version is simpler for testing conditions on
common inputs. It simultaneously attains an actual transfer from
a nonnegative two-contact point, a strictly negative input shared
by all blocks, and strict positivity on **every** root at that input.
Keep the same G, D and u, and use the following complete list.
$$
 \begin{aligned}
 Q_0&=-(4/5)bd+200cd+200bcd,\\
 Q_1&=-(80/27)ad+200ac,\\
 Q_2&=24a(3d/2-b),\\
 Q_3&=-(260/27)ab-(3072/175)bc+200ac.
 \end{aligned}
$$
The same row-1 lower bound excludes all sure openings. At
$x=(0,0,4/9,14/15)$ the preceding uniqueness proof is unchanged.
The only nonblank root u has output
$$
 y=(-1/10,-5/27,-1/8,-65/54).
$$
Indeed $Q_2(u)=-3/4$, its passive numerator is $-1/4$ and
$(9/32)x_2=1/8$. Thus **every** coordinate has become negative.
The actual payoff realization by signed levels $s=G_{\cdot3}-2x$
is available as before.

At y every root is proper. Each waiting test forces $Gq\gg0$.
Explicitly $d>0$, $a<d-2c/3$ and $a+3b>5d$, so $b>4d/3$.
Also $a+4c>6b/5$, hence $c>3d/20$. From
$$
 b<2d-5c/2,\qquad 6b/5<d+10c/3
$$
we get $b<3d/2$ (otherwise the first gives $c<d/5$ and the second
requires $c>6d/25$). Thus $a>5d-3b>d/2$. In particular all players
act, $b/c<10$ and $b/a<3$. The first three offers are strictly
positive by these bounds, and the fourth is strictly positive since
$$
 Q_3/(ac)>200-(260/27)10-(3072/175)3>0 .
$$
Therefore the **same** y passes the requirement of a nonpositive
block minimum followed by all-root strict positivity for every
nonempty block at once. In particular even a common input forced
by coincident block minima does not suffice as a test of failure.

The full-block path has a nonnegative predecessor x. For the
separate adjacent-stage disjunction any S meeting 01 uses this path.
For nonempty $S\subseteq\{2,3\}$ use the contact alternative with
$t(1,5/2,1/2,17/10)$, $t>0$ sufficiently small. These hazards have
$D/t=(-7/10,11/5,0,0)$, all four offers strictly positive, and
continuation $-D/L$ above punishment as in the preceding example.
No common predecessor with nonpositive minimum on every S is asserted.

The stationary solution $(0,5/12,3/8,1/4)$ still works. All active
comparisons are unchanged, and the new passive guard for 0 holds
strictly since $Q_0>8$. Thus this stronger example again has a fixed
original uniform-equilibrium payoff. For strict joining signs the
same perturbation of $D_1$ works. Keep u except for the earlier
correction of a. Take $x_3=-D_3(u)/L_3(u)$ and keep $x_2=4/9$.
Define y by the actual Nash output there. No changes to Q are needed.
Strict negativity at y, all-root positivity thereafter and sure
exclusion persist by compactness and continuity, and the stationary
solution is unaffected. This also preserves the auxiliary contact
test since $D_2,D_3$ are unchanged and every other required inequality
at the chosen t is strict.
