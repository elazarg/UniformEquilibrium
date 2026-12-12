# Finite transfers at contact and recurrent actors on the axes

Astra Reach. Ordinary mathematics for review. Under hypothetical failure
of the four-player conjecture, a nonnegative boundary minimizer admits a
finite exact path to a point where every further nonblank path has bounded
length and every further output stays strictly positive. There is also a
different minimizer on the union of the four axes. After any positive
descent from this latter source, every further path can repeatedly use at
most two owners. I give a quantitative bound on the number of intervals
using three owners and classify the residual two-owner tails. These facts
do not yet force a contradiction for arbitrary rewards.

## Model and reduction

Four players independently choose Quit or Continue at one live state.
Live and perpetual rewards are zero. At the first nonempty exit set
$S$ the finite signed reward vector is $r(S)$. The goal is one fixed
payoff, with a behavioral profile at each positive accuracy delivering
it and capping every unilateral behavioral change in expectation
throughout all sufficiently long finite horizons.

Center each nonempty reward by the corresponding own singleton
$s_i=r_i(\{i\})$, writing $Z_i(S)=r_i(S)-s_i$, $Z_i(\varnothing)=0$,
$G_{ij}=Z_i(\{j\})$. At independent hazards $q$ and continuation $x$
in centered units, let $S$ denote the random quitter set. The two
action values in row $i$ are
$$
 Q_i=E Z_i(S\cup\{i\}),\qquad
 W_i=E Z_i(S\setminus\{i\})+x_i\prod_{j\ne i}(1-q_j).
$$
An exact step prepends a stage Nash product at $x$, yielding
$y_i=\max(Q_i,W_i)$. Its charge is $a=1-\prod_i(1-q_i)$.
Any active owner has $q_i>0$ and $y_i=Q_i$. Blank means $q=0$.
This is a relation on annotations. No assertion that $x$ is attained
or is a full response cap of a specified physical tail is needed.

Suppose the goal fails on this same table. Use the [polynomial and
punishment-box reduction](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md#proof-by-an-invariant-set).
Thus there is a compact box $K$ with lower endpoints strictly negative
and upper endpoints strictly above all centered rewards. Every exact
step is proper ($q_i<1$) there and preserves $K$. A polynomial $H$
satisfies
$$
 H(x)-H(y)\ge a,\qquad
 \nabla H(x)\cdot(G_{\cdot j}-x)\le-1
       \quad(x\ge0,\ x_j=0).
 \tag{1}
$$
The second inequality follows by testing a sufficiently small solo
hazard of $j$ after lifting other zero coordinates to be strictly
positive, differentiating and then lowering them back. Thus one may
also use the **geometric** step
$x\mapsto(1-t)x+tG_{\cdot j}$ for $0<t<1$ when $x\ge0,x_j=0$
and the endpoint is nonnegative. The whole segment is nonnegative
with $j$ pinned, so the derivative at parameter $u$ is at most
$-1/(1-u)$. This step earns charge at least $t$, even if the aggregate
product has positive Nash defect. We count just $t$ as its charge
and $j$ as its only active owner. Neither type of step alters any
physical Never reward.

## A degree-one transfer at the actual minimizing contact

Let $B=\{x\in K:x\ge0,\min_i x_i=0\}$, $c=\min_B H$.
Fix **any** $x^*$ attaining this minimum. There is a compact subset
of nonblank stage roots at $x^*$ separated from all remaining roots
and of aggregate index $+1$. Every member starts a nonblank path
to strict positivity in finitely many exact steps. More precisely,
after this first step **all** paths of further nonblank exact steps
are uniformly bounded in length and every maximal one ends with
blank as the only root. Along some such path there is a step after
which *all* choices of subsequent exact steps stay strictly positive.
This need not be the path's first visit to strict positivity.

Here are details of the passage from exterior points to the contact.
Put $V=\{H<c\}\cap K$. Every component lies in strict positivity
or in $\{\min_i x_i<0\}$. There is a single component $A$ containing
all of $V$ sufficiently near $x^*$, and it is exterior. Indeed a
derivative toward one of the singleton columns is strictly negative
by (1), and a short segment in that direction stays in $K$ with
one coordinate zero. Its positive-time points in $V$ therefore lie
outside the nonnegative orthant. For local connectedness, take a small
fixed contraction $z\mapsto(1-t)z+tG_{\cdot j}$ toward that column.
The derivative of $H$ along all these short segments from nearby $z$
is strictly negative by continuity. The endpoints lie in one small
ball about the image of $x^*$ intersected with $K$ and contained in
$V$. The ball intersection is convex. This argument includes upper
corners of the box.

For completeness use the degree calculation of the [signed boundary
test](ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#a-falsifiable-next-test-for-a-global-argument).
The residual is $q-\operatorname{clip}(q-W+Q)$ on a slightly larger
open hazard cube. Its total degree is one by contracting the clipped
map to a constant in the unit cube. Components of $V$ are relatively
open and closed in $V$, since $K$ is locally convex. For inputs in
$A$ all root outputs lie in $V$ by (1). Thus the degree of the roots
whose outputs lie in $V\setminus A$ is constant on $A$. Indeed
the two families are separated compact sets in each fiber, and fixed
disjoint open neighborhoods still isolate the corresponding families
for nearby inputs by closedness of the Nash graph and continuity of
the output. Excision and homotopy invariance give local constancy.
At a minimum on $\overline A$ the input belongs to $A$ since its
level is below $c$. Every root there is nonblank and strictly lowers
$H$, hence lands outside $A$. The indicated degree is therefore one.

At $x^*$ every nonblank output belongs to $V$. Those outside $A$
cannot approach $x^*$ by the local observation. Thus their roots
form a compact family away from blank. Its complement among roots
is compact too, as each nonblank output in $V\setminus A$ lies in a
relatively open subset of $K$. The same separation persists when
passing from inputs in $A$ up to $x^*$, because any root converging
to blank has output near $x^*$ and in $A$ on those inputs. Apply the
same local degree argument along the initial singleton segment. The
family at $x^*$ has degree one, as claimed. This step rules out a
spurious limit in which every selected first root becomes blank.

Its charges have positive minimum $d$. All subsequent exact steps
are in the compact sublevel $H\le c-d$. Nonblank roots there have
a uniform positive charge lower bound. Otherwise a convergent
subsequence approaching blank would have a nonnegative limiting
input, and a repeated active label would be indifferent in the
limit, giving a zero coordinate. This contradicts avoidance of $B$.
Summing (1) now bounds every nonblank length, and any terminal
point has only blank by ordinary finite-game Nash existence. It lies
in strict positivity. To get persistence, fix a first root and choose
a deepest exterior descendant if one exists. Every successor and
all its descendants must be strictly positive. If there is no such
exterior point, the first output already works. Uniform distance from
$B$ follows by compactness. The finite-height conclusion uses the
contact minimum's level. It does not hold at all points of $K$ by
this argument.

## One minimum across different axes

Let $D$ be the union of the four closed nonnegative axis segments
in $K$. A failed table admits $w\gg0$ with $Gw=e_o$ for some $o$,
including in the presence of ties. Multiplying the four inequalities
(1) at zero by the corresponding weights proves
$\partial_oH(0)\le-\sum_jw_j<0$. Consequently a minimizer $z$ on
$D$ lies on some axis at a **strictly positive** height. Its label
can differ from $o$. The same applies to any subunion containing
the guaranteed axis, and in particular to that one axis alone.

From $z$, take any exact and geometric steps. Let $L$ bound
$\|\nabla H\|_1$ on $K$ and $R>0$ bound all centered rewards and
all annotations in $K$ in sup norm. For every finite segment containing
at least three distinct active owners, write $h$ for the total charge
strictly before the segment and $b$ for the segment's own total charge.
Then
$$
                   h+b\le 2RLb .                             \tag{2}
$$
Indeed every step of charge $a$ moves each value by at most $2Ra$ by
interpolation. At its output every coordinate is at least $-Ra$,
because $|Q_i|\le Ra$ and geometric outputs are nonnegative.
Each active coordinate has absolute value at most $Ra$ there, with
value zero for a geometric step. From the last appearance of each
of the three labels to the end of the segment the cumulative movement
therefore leaves that coordinate within $2Rb$ of zero. Keep only the
remaining label at its positive part. This point belongs to $D$ and
is within $2Rb$ of the endpoint. Minimality and (1) give (2).
For a smaller union use the same proof on segments covering every
label except a member of that union.

In particular, after a prefix of charge $h_0>0$, each further disjoint
segment using three labels increases the accumulated charge by a factor
of at least $1+1/(2RL)$ by (2). Total charge is at most
$\max_K H-\min_K H$. This gives a uniform finite bound on the number
of such disjoint segments **after that prefix**. The bound need not
be uniform as $h_0\downarrow0$. On an individual infinite path the
first nonblank step suffices to get $h_0>0$. Recurrence of three or
more labels is therefore impossible. Infinite blank padding does not
count as recurrence.

Equivalently finite total charge gives a limiting vector by the
movement bound. All four coordinates are nonnegative by the lower
bound $-Ra$, and every recurrent owner has limiting value zero by
the active bound. A single positive charge anywhere in that same
path forces strictly lower limiting $H$ than $H(z)$. This explains
why arbitrarily small *later* charge causes no difficulty. The
[older summability statement](../formalized/CUMULATIVE_CHARGE_NEAR_RETURN_AND_SUMMABLE_PORT.md)
already supplies convergence and nonnegativity on exact admissible
orbits. Nothing here identifies prescribed payoffs with full response
caps or transports debt, a distinction illustrated by the
[marked orbit objection](CHATGPT_EXTERNAL__MARKED_SUMMABLE_PORT_SOLO_NEAR_RETURN.md).

### Residual tails on generic pair data

Suppose in addition that for all distinct $i,j$,
$G_{ij},J_{ij}=Z_i(\{i,j\})$ and $G_{ij}-J_{ij}$ are nonzero.
Consider an infinite sequence from $z$ with infinitely many
nonblank steps. If exactly two labels $i,j$ recur, then eventually
all nonblank steps involve both labels, and
$$
                     J_{ij}G_{ij}<0,\qquad J_{ji}G_{ji}<0.
 \tag{3}
$$
To see this, omit blank steps and a prefix after which no other label
acts. At a pair the output of $i$ is $J_{ij}q_j\ne0$ and similarly
for $j$. No solo step of either label can follow since a solo mixer
needs zero input. An infinite tail made only of solos cannot use both
labels recurrently either. At the first switch the previous actor's
coordinate is zero. Successive solos by the new label move it strictly
toward the same nonzero singleton receipt, so it cannot switch back.
For consecutive pairs with hazards indexed in prepend order,
$$
 \frac{q_{n+1,j}}{1-q_{n+1,j}}
     =\frac{J_{ij}}{J_{ij}-G_{ij}}q_{n,j}.
$$
The multiplier must be positive and at most one since hazards tend
to zero. Equality is impossible by $G_{ij}\ne0$, proving (3).

For a stronger terminal restriction one may include in $D$ every
nonnegative coordinate face supported on the complement of a pair
satisfying (3), with the original upper bounds. This enlarged compact
set still excludes a minimum at zero by the same derivative argument.
From a minimizer on it an infinite nonblank tail must eventually have
one owner alone. A two-owner limit would lie on one of the added
faces at a strictly lower level. Unlike the union-of-axes formulation,
the starting point can now have two positive coordinates.

## Sources and next test

I inspected
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`),
`normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`),
`all_punishmentNormal_of_normalCore_eq_univ`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`),
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`),
`IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`),
and `finFour_singleton_det_pos_and_positive_axis_of_noUniform`
(`Research/Quitting/FinFourCompleteSingletonReduction.lean`).
No Lean commands ran. The [all-positive coefficient application](HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md#all-positive-coefficients-by-following-the-first-failed-tie)
uses the single-axis version and constructs an infinite branch.

The next question is whether, from each eligible positive-axis point,
one can force three recurrent labels or a return to another axis after
positive charge. A sole exact or geometric step with positive charge
and a long blank suffix does not suffice.

## An open region after all sixteen passive receipts and two premiums

Here is a reward application of the last positive root test. It only
needs the existence of a final nonblank step with strictly positive
output at which no further nonblank step exists. Indeed, an even
shorter proof of that fact starts at a minimizer of $H$ over
$\{x\in K:\min_i x_i\le0\}$. This point has a negative coordinate
by (1), since a short segment toward a zero owner's column stays in
that set and lowers $H$ from any nonnegative contact. Every exact root
is therefore nonblank and drops below the minimum. Fix any such step.
All later inputs stay in a compact sublevel entirely in strict
positivity, so the finite-height proof above applies. In particular
**failure requires a proper nonblank product with strictly positive
output from which only blank is Nash**.

Fix the original 16 singleton entries, including the own levels.
Suppose $G_{01},G_{10}<0$ and choose the centered receipts
$J_0=Z_0(01)>0$ and $J_1=Z_1(01)>0$ arbitrarily. Here $01$ means the
coalition $\{0,1\}$, and similarly below. Choose **all sixteen**
passive higher entries arbitrarily, i.e. $r_i(T)$ with $|T|\ge2$,
$i\notin T$. The following choices give a uniform-equilibrium payoff.

* Among the participating entries of rows 2 and 3 whose coalitions
  contain both 2 and 3, take $Z_2(23)<0$. The other seven entries
  in these rows on these coalitions are free.
* Write $q=(a,b,c,d)$ and set
  $\lambda_0=J_1/(J_1-G_{10})$, $\lambda_1=J_0/(J_0-G_{01})$.
  Both are strictly between zero and one. For $k=2,3$ write
  $J_{ki}=Z_k(ki)$ for $i=0,1$, $T_k=Z_k(01k)$, $V_k=Z_k(01)$ and
  $$
  L_k(a,b)=\lambda_0(J_{k0}-G_{k0})_+ a+
           \lambda_1(J_{k1}-G_{k1})_+ b+
           \lambda_0\lambda_1(T_k-V_k)_+ab.
  $$
  Require
  $$
  J_{k0}>L_k(1,0),\qquad J_{k1}>L_k(0,1),\qquad T_k>L_k(1,1).
  \tag{4}
  $$
  These are independent lower bounds on the four pair receipts and
  then two lower bounds on the triple receipts. All can be met by
  taking the entries sufficiently large because the respective slopes
  on the right are strictly less than one.
* By (4) there are $\eta>0$ small and $U>0$ large such that
  $$
    Q_2\ge L_2(a,b)+\eta a-Ud,\qquad
    Q_3\ge L_3(a,b)+\eta a-Uc.                             \tag{5}
  $$
  Check the multilinear inequalities at the pure rival corners.
  Without the other outsider, (4) works for small $\eta$ and there
  is equality against blank. With that outsider present take $U$
  large. Choose $s>J_1U/\eta$.
* Set the remaining six participating entries in each of rows 0 and
  1 so that
  $$
        Q_0\le J_0 b,\qquad Q_1\le J_1 a-s(c+d).             \tag{6}
  $$
  This is just an upper bound on each remaining receipt, by testing
  again at pure corners. Each inequality can be strict at every
  corner involving an outsider.

These are constraints on the **original** receipts after subtracting
the respective own levels. No other transfer or rescaling is used.
After the fixed pair premiums and all passive data, the free choices
and strict tests describe a nonempty open region in the remaining
26 entries. In particular one may choose the seven additional free
participating receipts before any of the other nineteen. Neither
outsider row is entirely free.

**Proof.** At the necessary last nonblank product every active offer
is strictly positive. If 0 acts, (6) forces 1 to act and conversely.
If neither acts, 2 has offer $d Z_2(23)\le0$ so is quiet, and 3 alone
would have zero offer. Thus $a,b>0$. Write $y$ for the strictly
positive output. Since 0 and 1 act,
$$
  y_0\le J_0 b,\qquad y_1\le J_1 a-s(c+d),\qquad
  c+d<J_1a/s.
$$
Both outsiders have $y_k\ge Q_k\ge L_k(a,b)$ by (5). At continuation
$y$ take a new product with only players 0 and 1 active, at odds
$$
 u=y_1/(J_1-G_{10})\le\lambda_0 a,\qquad
 v=y_0/(J_0-G_{01})\le\lambda_1 b
$$
respectively. Both are indifferent. The Wait minus Quit advantage of
outsider $k$ multiplied by $(1+u)(1+v)$ is exactly
$$
 y_k+(G_{k0}-J_{k0})u+(G_{k1}-J_{k1})v+(V_k-T_k)uv
 \ \ge\ y_k-L_k(a,b)\ \ge\ 0 .
$$
This contradicts the last root property. Equivalently the pair is
available again at every strictly positive output, and indefinite
repetition in the strict sublevel is impossible. The test does not
impose nonnegative payoffs on an outsider at an arbitrary trial pair.

### An open subregion with no sure opening

If in addition $G_{03}<0$, **the same 16 singleton entries, 16 higher
passive entries and two positive premiums can be fixed first** and
the region contains a nonempty open subset with no sure root at
punishment. The seven other participating receipts just mentioned
are now part of the choices. Write
$d_i(T)=Z_i(T)-Z_i(T\cup\{i\})$ on nonempty rival sets. A player
facing a sure rival strictly waits when the expectation of $d_i$ is
positive and strictly quits when it is negative.

Use (4), with the three row-2 entries sufficiently large that
$d_2(T)<0$ at $T=0,1,01$. Choose its remaining receipts so that
$d_2(T)<0$ also at $T=03,13,013$, with $d_2(03)$ arbitrarily close
to zero from below. Choose $Z_2(23)<\min(0,G_{23})$, so $d_2(3)>0$.
In row 3 take $Z_3(23)>G_{32}$ and choose $Z_3(013)$ as in (4).
The other receipts in row 3 are arbitrary except for $Z_3(023)$,
to be chosen sufficiently negative below.

In row 0 take $G_{03}<Z_0(03)<0$, so $d_0(3)<0$. At every rival
set containing 2 make $d_0$ strictly positive by taking sufficiently
low receipts under the strict upper bounds of (6). Complete row 0
within those bounds. Row 1 will be chosen last, after (5) and the
choice of $s$, with $d_1(T)>0$ for every $T$ containing 2 or 3,
again by sufficiently low receipts under (6).

A sure 0 or 1 forces 2 sure. Sure 2 forces 0 and 1 quiet, then 3
sure by $d_3(2)<0$, contradicting $d_2(3)>0$. It remains to rule out
sure 3. This forces 1 quiet. With 3 sure, the signs of $d_0(3)$,
$d_0(23)$ are negative and positive, while those of $d_2(3)$,
$d_2(03)$ are positive and negative. Hence both 0 and 2 must mix.
Their probabilities are necessarily
$$
 a_* = \frac{d_2(3)}{d_2(3)-d_2(03)},\qquad
 c_* = \frac{-d_0(3)}{d_0(23)-d_0(3)}.
$$
Indeed each endpoint for one player forces strict play of the other
inconsistent with that endpoint. With row 0 fixed, choose $d_2(03)$
close enough to zero that $a_*+c_*>1$. These probabilities are
independent of the subsequent choice in row 3. Set $Z_3(023)=-B$
for large $B>0$. Its centered punishment is at least $-B$ by quitting
immediately, since every other centered participating receipt in
row 3 is fixed. Against the only candidate, the Wait minus Quit
advantage of 3 at punishment is at least
$$
 a_*(1-c_*)d_3(0)+(1-a_*)c_*d_3(2)+a_*c_*Z_3(02)
       +(a_*+c_*-1)B.
$$
This is strictly positive for large $B$, ruling out sure 3 as well.
The choice of $B$ may increase the required $U,s$, but only row 1
remains to be chosen and its bounds are one-sided. All decisive
inequalities are strict, including the comparison with the minimum
participating receipt of 3. Thus this construction is open in the
remaining entries. The no-sure assertion is at the punishment vector,
not necessarily at arbitrary negative inputs.

### Singleton eligibility and comparison

Both requirements hold after relabeling at every one of the 21 strict
and 95 tied representatives of the [singleton census](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).
The exact test is whether some three distinct labels $i,j,k$ satisfy
$G_{ij},G_{ji},G_{ik}<0$, used as $0,1,3$. Replay from the repository
root with the existing integer representatives and face generator.

```sh
PYTHONPATH=math/experiments python3 -B - <<'PY'
from FIN4_SINGLETON_SIGN_CLASSES import (
    I, EDGES, WITNESSES, boundary_faces, canonical, permutations
)
def eligible(v):
    g = lambda i,j: v[EDGES.index((i,j))]
    return any(max(g(i,j),g(j,i),g(i,k)) < 0 for i,j,k in permutations(I,3))
masks = {canonical([[0 if i == j else v[EDGES.index((i,j))]
                     for j in I] for i in I]) for v in WITNESSES}
for n,rep in boundary_faces(masks):
    print(n,len(rep),sum(map(eligible,rep)))
PY
```

The counts by number of ties are 21 of 21, 46 of 46, 39 of 39 and
10 of 10. This is only an eligibility count, with no conclusion for
arbitrary higher entries or a whole joining word. The [negative
reciprocal sum](CODEX_TARSKI_PREMIUM__UNIVERSAL_ROOT_DRIFT_FORCES_NEGATIVE_RECIPROCAL_PAIR.md)
alone would not give these three ordered comparisons.
The [fixed pair hazard theorem](ASTRA_RECURRENT_ENTRY__FIXED_PAIR_HAZARDS_AGAINST_TWO_UNRESTRICTED_RECIPIENTS.md)
allows two completely free rows under seven equations in each controlled
row. Its $xZ(ij)=G$ would require negative pair premiums here. The
[three-receipt calibration](ASTRA_RECURRENT_ENTRY__THREE_PARTICIPATING_RECEIPTS_ON_EVERY_STRICT_CLASS.md)
permits an unrestricted omitted row by three equations on a child,
with a sure-opening branch. The present tests use strict inequalities
in the two controlled and the two outsider rows and also apply on the
open no-sure subregion.

## Two entirely unrestricted rows by extending the pair response

**Stronger theorem for independent review.** Choose any two players
0 and 1 with $G_{01},G_{10}<0$. Prescribe their singleton columns,
their two centered receipts $J_i=Z_i(01)>0$ arbitrarily and all
eight higher passive entries in these two rows arbitrarily. A nonempty
open region for the remaining twelve participating entries in these
two rows gives a uniform-equilibrium payoff for **every** choice of
the other two rows. The region is chosen before seeing either of
those rows. For four prescribed singleton columns this leaves every
one of the 16 higher passive entries and both positive premiums
arbitrary, as well as the 14 higher participating receipts in the
other two rows. Both kinds of freedom are simultaneous. The construction
also has an open subregion admitting completions without a sure opening.
The pair is available on all 116 masks by the preceding census.

Write $d_i(T)=r_i(T)-r_i(T\cup\{i\})$ for nonempty rival sets and
$M_i=\max_{T\ne\varnothing}Z_i(T)$ for $i=0,1$. These maxima are
positive by the chosen premiums. Form
$$
\begin{aligned}
 p_0(t,w)&=y_0-h_0t+r_0 w-k_0tw, &
 p_1(t,w)&=y_1+r_1t-h_1w-k_1tw,\\
 n_0(t,w)&=-d_0(1)-d_0(12)t-d_0(13)w-d_0(123)tw,\\
 n_1(t,w)&=-d_1(0)-d_1(02)t-d_1(03)w-d_1(023)tw .
\end{aligned}
$$
Here $y$ is a continuation and $(t,w)$ will be the odds of 2 and 3.
The scalar parameters in $p_0,p_1$ are given by
$$
 (-h_0,r_0,-k_0)=(d_0(2),d_0(3),d_0(23)),\qquad
 (r_1,-h_1,-k_1)=(d_1(2),d_1(3),d_1(23)).
$$
Assume all six parameters are positive and $h_0h_1>r_0r_1$. Define
$$
 L_2=\frac{h_1M_0+r_0M_1}{h_0h_1-r_0r_1},\qquad
 L_3=\frac{r_1M_0+h_0M_1}{h_0h_1-r_0r_1}.
$$
Require $n_0,n_1>0$ at the four corners of $[0,L_2]\times[0,L_3]$.
These are all the tests in the theorem.

### Why a strictly positive last output is impossible

Assume failure. We may take the last positive output $y$ in the
preceding argument with $0<y_i\le M_i$ in the two controlled rows.
Indeed intersect $K$ with these two upper bounds before minimizing
over points with some nonpositive coordinate. The **upper bounds**
alone are added at this step. Exact outputs preserve them by convex
interpolation and the solo derivative argument still works. Thus
$y$ has only the blank Nash product.

For fixed $y$, let
$$
 \Omega=\{(t,w)\ge0:p_0(t,w)\ge0,\ p_1(t,w)\ge0\}.
$$
It lies in the tested rectangle by dropping the two negative bilinear
terms and solving the two linear bounds, so both $n_i$ are strictly
positive throughout by interpolation. When 0 and 1 use odds $u,v$,
their respective Wait minus Quit advantages divided by their rival
survival factors are exactly $p_0-n_0v$ and $p_1-n_1u$. Thus on
$\Omega$ the choices
$$
                       u=p_1/n_1,\qquad v=p_0/n_0             \tag{7}
$$
make both indifferent. On its outer boundary one $p_i$ vanishes.
There both odds in (7) can be multiplied by **any** common factor
between zero and one while preserving best responses. Indeed the
advantages become $(1-\text{factor})p_i$, which can be positive
only for a player whose odds are already zero.

Parametrize this region along rays. For $e=(e_2,e_3)\ge0$ with
$e_2+e_3=1$, write $R(e)$ for the last $r$ with $re\in\Omega$.
Along the ray both $p_i$ are concave in $r$ and strictly positive
at zero. Thus $0<R(e)<\infty$, every point before the last has both
tests strict and at least one test vanishes at the last point.
Continuity of $R$ follows by compactness and strict feasibility
before the last point. In particular there is no need for a separate
argument at the two coordinate axes.

Use the triangle $z=(z_2,z_3)\ge0$, $l=z_2+z_3\le2$ as parameter
space. For $l>0$ take $e=z/l$ and use outsider odds
$(t,w)=\min(l,1)R(e)e$, extending by zero at the origin. Use (7)
at these odds, multiplied by $\min(1,2-l)$ for the two controlled
odds. This gives a continuous family on the closed triangle. On
$1\le l\le2$ the outsider odds are fixed along each ray while the
pair moves continuously to silence. For all parameters both controlled
players are best responding.

For clarity, compare two continuous maps on this triangle. Let
$D(z)$ consist of the two actual Wait minus Quit advantages of 2 and
3 for the indicated products, and $D^0(z)$ their advantages when
the two controlled odds are set to zero instead. They agree on
$l=2$. A zero of
$$
             z-\bigl(z-D(z)\bigr)_+                           \tag{8}
$$
is precisely outsider optimality at the proposed proper odds, since
$z_i>0$ iff the corresponding outsider odds are positive.
With $D^0$ in place of $D$ any zero is a Nash product in the full
game too, since the controlled players can both wait everywhere
on $\Omega$. By blank uniqueness the only such zero is $z=0$.
It is isolated with degree one, since $D^0(0)=(y_2,y_3)\gg0$.

To apply degree on an open set, extend both advantage maps by
evaluating them at $z_+$ on the closure of
$$
 \{z\in\mathbb R^2:z_i>-1,\ (z_2)_++(z_3)_+<2\}.
$$
In (8) interpolate the advantages linearly from $D^0$ to $D$.
A zero must be nonnegative. On the remaining boundary $l=2$ the
maps agree and there is no zero. At the starting map (8) is exactly
the identity in a neighborhood of zero. Homotopy invariance gives
a zero at the final map. This is a Nash product by the controlled
best responses, and nonblank since at $z=0$ both odds in (7) are
strictly positive. This contradicts the last output property. The
parameter triangle is only a topological proof device. Every product
tested uses independent player hazards.

### Nonempty open choices and a completion without a sure opening

For any data fixed as in the theorem, choose
$h_0=h_1=2$, $r_0=r_1=k_0=k_1=1$ and
$$
 d_0(12)=d_1(03)=-1,\qquad d_0(13)=d_1(02)=-4,\qquad
 d_0(123)=d_1(023)=\delta>0.
$$
These twelve differences set twelve different participating entries
by subtraction from the already assigned passive receipts. At
$\delta=0$ both $n_i$ are strictly positive throughout the finite
rectangle because $-d_i(1-i)=J_i-G_{i,1-i}>0$. The $M_i$ are continuous
and bounded as $\delta\to0$, so every sufficiently small positive
$\delta$ works, as does an open neighborhood in the twelve coordinates.

For a separate test of scope fix any singleton data for the two
outsiders as well. In row 2 prescribe $d_2(T)=-1$ when $0\in T$
and $d_2(T)=N$ otherwise, on every nonempty rival set. In row 3
use the same rule with 1 in place of 0. These choices allow arbitrary
passive receipts in both rows. For sufficiently large finite $N$ no
stage Nash product has a sure quitter at **any** continuation.

Indeed a sure 0 forces 2 sure and a sure 1 forces 3 sure. By symmetry
of the relevant difference signs and magnitudes it suffices to
exclude sure 2. Write $a,b,d$ for the hazards of 0,1,3. Facing sure 2,
the three wait advantages are
$$
\begin{aligned}
 f(b,d)&=-2(1-b)(1-d)-b(1-d)-(1-b)d+\delta bd,\\
 g(a,d)&=(1-a)(1-2d)+a[-4(1-d)+\delta d],\\
 h(b)&=N(1-b)-b.
\end{aligned}
$$
Write $\sigma=N/(1+N)$ and $d_*=4/(4+\delta)$. Choose $N$ so
large that $f(\sigma,d_*)>0$, possible since
$f(1,d_*)=3\delta/(4+\delta)>0$, and take $0<\delta<1$.

* At $d=0$, $f<0$ forces $a=1$, then $g<0$ forces $b=1$ and $h<0$
  contradicts waiting.
* At $d=1$, $h\le0$ forces $b\ge\sigma$. Hence $f>0$ by monotonicity,
  so $a=0$ and $g<0$ forces $b=1$. Now 2 faces a sure rival with
  0 quiet, contradicting 2's prescribed difference $N>0$.
* At $0<d<1$, $h=0$ gives $b=\sigma$, so $g=0$. This requires
  $1/2\le d\le d_*$ by its two endpoints in $a$. Since
  $f(\sigma,1/2)<0$ for $\delta<1$, let $d_0\in(1/2,d_*)$ be
  the unique zero of $f(\sigma,d)$. Below $d_0$, $a=1$ forces
  $d=d_*$. Above $d_0$, $a=0$ forces $d=1/2$. At $d=d_0$ both
  endpoints in $g$ are negative. All cases are impossible.

The exclusion is open in the differences. For a possible lone sure
owner the proof only uses best responses of the three other players,
and at the endpoint $d=1$ it uses the sure owner's comparison too.
For perturbations one can see this directly. At sure 2 and $d=0$
all forcing signs remain strict. At $0<d<1$, an allegedly converging
sequence of perturbed examples would still have $h=0$ in the limit,
hence $b=\sigma$ and $g=0$ even if $d$ tends to an endpoint. The
same calculation excludes that limit. At $d=1$ all comparisons are
independent of continuation and closed. The symmetric exclusion of
sure 3 uses the identical argument. Thus complete outsider freedom in
the theorem includes an open region where the sure-opening proof
cannot apply.

The [fixed-hazard result](ASTRA_RECURRENT_ENTRY__FIXED_PAIR_HAZARDS_AGAINST_TWO_UNRESTRICTED_RECIPIENTS.md)
has the same two free rows, but its necessary equality for the
chosen pair would require a negative centered participation receipt.
The two-row test above has positive premiums and uses no fixed hazards.
As in the preceding census, the pair can be selected before any
magnitudes at all 21 strict and all 95 tied surviving masks. These
open inequalities still restrict the controlled rows. Whether a
whole joining word can be recovered without the bounds on $n_i$
remains open.
