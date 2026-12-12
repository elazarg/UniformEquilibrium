# A shrinking triple return on the additive wait field

Halcyon. Ordinary proofs for review. No Lean checks. The
[all-player degree proof](#all-four-owners-and-nonnegative-maxima-on-the-nonmatching-pattern)
covers the whole nonmatching singleton sign pattern under the nonnegative
maximum condition on each product. The
[connecting-level proof](#a-first-connecting-level-allows-nonzero-pair-receipts)
allows some signed offers beyond this condition. The
[second proof](#all-positive-coefficients-by-following-the-first-failed-tie)
covers every $A,B,C>0$ and further changes to the stage-game data. The
first proof includes a short-period estimate under size restrictions. The
[additive wait field stress case](ASTRA_PROGRAM_REVIEW__AN_ADDITIVE_WAIT_FIELD_TO_STRESS_THE_GLOBAL_TEST.md)
with $A\ge10$, $0<B,C\le1/10$ has a uniform-equilibrium payoff. The proof
allows a larger region of coefficients. The full four-player question remains
open. The key point is to set today's ratio of two hazards by imposing a tie
**one step later in the construction**. A simultaneous choice at arbitrarily
many steps allows the three hazards to tend rapidly to zero without switching
to the pair.

## Table and claim

Four players $0,1,2,3$ independently choose Quit or Continue at the single
live state, with zero live and Never rewards. The first nonempty quitting
coalition absorbs at its specified rewards. Center every nonempty outcome by
subtracting the respective own singleton levels $\ell_i$, which are arbitrary
real numbers. At independent hazards $q=(a,b,c,d)$ let $Q_i$ denote the
expected centered reward from forcing Quit. Let $P_i$ be the centered
contribution on nonempty rival exits when waiting, with zero contribution
on a blank. Set $D_i=P_i-Q_i$. Use
$$
 G=\begin{pmatrix}
 0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0
 \end{pmatrix},\quad g=6/5,
 \qquad D=Gq,\qquad Q=(A bd,B ad,0,C ab).
$$
These data assign raw centered receipts on pure rival sets, including
$Q_i=0$ against an empty set. Multiaffinity gives the displayed expectations.

**Theorem.** Assume $A,B,C>0$ and
$$
 A\ge100C,\qquad A\ge2B,\qquad A\ge2BC .
$$
There is a fixed $T>0$ such that $\ell+T e_2$ is a uniform-equilibrium
payoff. For every positive error, one private behavioral profile delivers
this target and caps every unilateral behavioral improvement within the
error over every sufficiently long finite horizon. In the displayed table
it suffices to use periods of length $O(1+\log\log(1/\epsilon))$ as
$\epsilon\downarrow0$, with constants depending on the table.

## Preparation

All constructions prepend dates, hence physical play is reversed. With
$0<p\le1/2$ and $1/10\le k\le2/5$ set $T=5p/(1-p)$ provisionally.
From $T e_2$ prepend a solo 3 with quit probability $p$, giving
$(4p,6p,0,0)$. Prepend a solo 2 with probability $kp/(1+kp)$, giving
$(2X_1,6Y_1,0,Z_1)$, where
$$
 (X_1,Y_1,Z_1)=\frac{p}{1+kp}(2-5k/2,1-2k/3,4k).
$$
These are exact one-stage equilibria at their inputs since every solo
quitting offer is zero, the mover stays at zero and all values are
nonnegative. We have $0<Y_1\le X_1\le1$, $Y_1\le p$.

## Solving two ties and retaining the third for the next parameter

Write $(2X,6Y,U,Z)$ for the input of a step with index $n\ge1$, dropping
the index. We shall prepend a row $(a,b,0,d)$. Introduce the free ratio
$t=t_n\in[0,2C/A]\subseteq[0,.02]$ and solve
$$
 d=ta,\qquad a=d+Y(1-a)(1-d),\qquad b=2d+X(1-b)(1-d).
$$
Indeed $(1-t)a=Y(1-a)(1-ta)$ has a unique solution in $[0,1)$ by
monotonicity, continuous also at $Y=0$. Then $b$ is uniquely determined
in $[0,1)$ since $2d<1$. In terms of odds
$$
 u=\frac{a}{1-a}=Y+\frac{d}{1-d},\qquad
 v=\frac{b}{1-b}=\frac{X(1-d)+2d}{1-2d}.
$$
Thus $a\le Y/.98$, $u\le1.03Y$, $v\ge X$. Whenever $X\ge Y\ge0$,
we have $v\ge u$ and $a\le b$.

These equations impose the ties at 0 and 1. The third tie, for 3, is
$g b-a=Z(1-a)(1-b)$, or equivalently
$$
 h_n=g v-u+(g-1)uv-Z=0.
$$
The waiting comparison of 2 holds whenever $U\ge0$, since its offer is
zero and $a+3b-5d\ge0$. Over the entire parameter cube use the recursions
$$
 X_{n+1}=A bd/2,\quad Y_{n+1}=B ad/6,\quad Z_{n+1}=C ab,
 \qquad U_n=a+3b-5d+(1-a)(1-b)(1-d)U_{n-1},\quad U_0=0.
$$
Here $U=U_{n-1}$ is the input. These formulas are trial values until the
residuals vanish. At a zero they are the exact output, including when
some hazards vanish. We have $X_{n+1}\ge6Y_{n+1}$ by $b\ge a$ and
$A\ge2B$, so the order used above holds by induction. Also $0\le U_n\le4$
since the centered passive receipts in row 2 are at most four.

For every $n$ the next residual $h_{n+1}$ is nonpositive on $t_n=0$.
Indeed $X_{n+1}=Y_{n+1}=0$, so $a_{n+1}=b_{n+1}=0$ and
$h_{n+1}=-Z_{n+1}$. On $t_n=2C/A$ we have $X_{n+1}=Z_{n+1}$, hence
$$
 h_{n+1}\ge(g-1)X_{n+1}-1.03Y_{n+1}\ge0 .
$$
The signs are independent of every other ratio, including $t_{n+1}$.

For $h_1$, at $k=.1$ its lower bound is
$(1.2\cdot1.75-1.03-.4)p/(1+kp)>0$. At $k=.4$, writing $X=X_1$,
we have $Y_1=11X/15$, $Z_1=1.6X$, $X\le.5$ and
$d\le .02Y_1/.98\le .015X$. Hence $v\le1.05X$, $u\le.76X$ and
$h_1\le(1.2\cdot1.05+.2\cdot.76\cdot1.05/2-1.6)X<0$.

## Quiet value and the return equations

Uniformly over the cube,
$$
 Y_{n+1}\le \frac{BC}{3A}a_n^2\le Y_n^2/5,\qquad
 X_{n+1}\le C a_n b_n,\qquad Z_{n+1}=C a_n b_n.
$$
In particular $Y_n\le p^{2^{n-1}}$ and $b_n\le X_n+2d_n$. All three
active coordinates tend to zero at least doubly exponentially. The
hazards do also, since $X_{n+1}\le C Y_n/.98$. For small $p$ the sum
of hazards at all steps $n\ge2$ is $O(p^2)$, using also $a_1,b_1=O(p)$
in $X_2$. All constants may depend on the table.

We only need a lower bound on $U_N$ at small $p$ when $h_1=0$. At the
first triple, uniformly in the parameters,
$$
 a=d+(1-2k/3)p+O(p^2),\qquad b=2d+(2-5k/2)p+O(p^2).
$$
The third tie implies
$$
 (19/3)kp=(7/5)(p+d)+O(p^2).
$$
Consequently
$$
 U_1=7p+2d-(49/6)kp+O(p^2)
     =(987/190)p+(37/190)d+O(p^2).
$$
All subsequent passive contributions are nonnegative. Their survival
product is at least $1-O(p^2)$, so uniformly for all $N\ge1$ we get
$U_N>T$ at some fixed sufficiently small $p=p_0>0$ whenever $h_1=0$.
At $p=1/2$, $U_N\le4<5=T$.

For any $N\ge1$ fix $t_N=0$. On the compact rectangle of
$p\in[p_0,1/2]$, $k$ and $t_1,\ldots,t_{N-1}$ use the continuous map
adding $U_N-T$ to $p$, adding $h_1$ to $k$, and subtracting $h_{n+1}$
from $t_n$ for $1\le n<N$, then projecting back to each interval.
Brouwer gives a fixed point. The signs force all $h_n=0$ there, even
at a ratio endpoint. With $h_1=0$ the $p$-face tests now force $U_N=T$.

Pass to a diagonal subsequence as $N\to\infty$ to obtain fixed $p,k$
and a sequence of ratios. Each finite residual still vanishes by
continuity. The tail bound above makes $U_N$ uniformly Cauchy because
each increment is bounded by a constant times the current hazard sum.
Thus $U_\infty=T$ for these fixed parameters. If any ratio were zero,
the first such step would have $a,b>0$ and the next residual would be
$-Cab<0$. Hence the limit uses strictly positive triples at every stage.

## Physical strategy and scope

Fix the parameters just obtained. Truncate at step $N$ and repeat the
finite rows in chronological order $N,\ldots,1$, solo 2, solo 3. The
only disagreement in the assigned stage values occurs at the period
boundary, where
$$
 \delta_N=\|(2X_{N+1},6Y_{N+1},U_N,Z_{N+1})-T e_2\|_\infty
    =O(2^{-2^{N-1}}).
$$
For each player the rivals alone give survival per period at most
$\lambda=\max(1-p,1/(1+kp))<1$. Thus the actual prescribed payoff at
the start differs from its assigned first value by at most
$\delta_N/(1-\lambda)$ by iterating the equality at each row. Any
unilateral deadline has payoff at most that same assigned value plus
$\delta_N/(1-\lambda)$, by iterating the waiting inequalities until
using the quit comparison, paying each boundary error with its rival
survival probability. Never follows by a limit and all behavioral changes
mix such deadlines along the unique live history. Absorption is almost
sure under every deviation, so restoring own levels adds exactly $\ell$.
At each fixed period the same geometric bound makes finite-horizon
averages converge to terminal payoffs uniformly in the deviation. For
example, truncate after $L$ periods and bound the error by twice a raw
reward bound times $((L(N+2)+1)/H+\lambda^L)$ at horizon $H$. This proves
the fixed-target assertion and the period estimate.

The [earlier switch](ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET.md)
and [its refinement](ASTRA_PROGRAM_REVIEW__QUIET_GUARDS_AT_THE_RETURN_AND_LOGARITHMIC_REFINEMENT.md)
use nonzero participating receipts at pair 01. Those hypotheses and the
positive pair premiums in the [nonmatching pair construction](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)
are absent here. The next argument drops the bounds on $A,B,C$ for existence.
The resulting period lengths are not controlled by that argument.

I inspected `quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`),
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`)
and `not_exists_uniformEquilibriumPayoff_iff_exists_terminalExploitabilityGap`
(`UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean`). The argument
above verifies the horizon conclusion directly. No literature theorem about
quitting games is used.
## All positive coefficients by following the first failed tie

**Stronger existence proof for review.** On the displayed table above the
conclusion of uniform-equilibrium payoff existence holds for **all**
$A,B,C>0$. There is no claim of the preceding length estimate or of
the same form of the target over this larger range. Here are more general
hypotheses, followed by the proof. We use a hypothetical separating
polynomial to avoid solving any equation in the returning passive value.

### The general table

Use the same four-player model and arbitrary own levels. For this section
use new positive parameters $\mu,\nu,e,R,S,M,N,l,m,k,g,h$ and
$$
 G=\begin{pmatrix}
 0&-\mu&-\mu M&\mu R\\
 -\nu&0&-\nu N&\nu S\\
 l&m&0&-k\\
 e&-eg&eh&0
 \end{pmatrix}.
$$
Require
$$
 \Delta=gR-S>0,\quad L=h+gM-N>0,\quad
 0<\tau=\Delta/L<s_*=\min(R/M,S/N),\qquad
 l(S-N\tau)+m(R-M\tau)>k.
 \tag{1}
$$
At $q=(a,b,0,d)$ prescribe
$$
 \begin{aligned}
 D_0/\mu&=-b+R d+\pi bd,& Q_0/\mu&=A_0 bd,\\
 D_1/\nu&=-a+S d+\rho ad,& Q_1/\nu&=B_0 ad,\\
 D_3/e&=a-gb+\theta ab,& Q_3/e&=C_0 ab.
 \end{aligned}
$$
Here $A_0,B_0,C_0>0$ and
$$
 R'=R+\pi>\max(1,S'),\qquad S'=S+\rho,\qquad R'+S'\ge2,
 \qquad J=g-1-\theta\ge0.
 \tag{2}
$$
Assume also that
$$
 g A_0/S-B_0/R-C_0\le0
 \quad\text{or}\quad
 B_0\pi/R-g A_0\rho/S\ge0 .
 \tag{3}
$$
For the quiet player 2 assume the guard
$$
 P_2(q)\ge\max(0,Q_2(q))
 \quad\text{whenever }0\le d\le 1/R',\quad
 a\ge S d/(1-\rho d),\quad b\ge R d/(1-\pi d)
 \tag{4}
$$
for products $q=(a,b,0,d)$ in the unit cube. Both denominators are
positive by (2). Rows 0,1,3 are entirely free on nonsingleton coalitions
containing 2. The polynomials on the face $q_2=0$ prescribe ordinary
centered receipts at pure corners, with the passive numerator given by
$P_i=D_i+Q_i$.

For the opening table take
$(\mu,\nu,e)=(2,6,1)$, $(R,S,M,N)=(2,1,5/2,2/3)$,
$(l,m,k,g,h)=(1,3,5,6/5,4)$,
$(A_0,B_0,C_0)=(A/2,B/6,C)$, $\pi=\rho=\theta=0$.
Then $\tau=21/95$ and
$l(S-N\tau)+m(R-M\tau)-k=37/190$. Condition (3) holds by its
second alternative. In (4), $b\ge2d$ suffices for $a+3b-5d\ge0$.
For example, the seven centered joining receipts of 2 can all be chosen
independently nonpositive and its four passive nonsingleton receipts can
all be increased independently from the additive table, while the listed
freedom in the other three rows is retained.

**Claim.** Every game satisfying (1) through (4) has an original
uniform-equilibrium payoff.

### A positive minimizer on the axis

Suppose this fails. At least one own level is positive, since otherwise
perpetual waiting works. Every player has a rival with a negative centered
singleton entry. Let that rival alone use a constant positive hazard
approaching zero. Against it the passive terminal value from Never is
strictly negative in centered units and each deadline interpolates this
value and an immediate offer tending to zero. Absorption is sure under
any deviation. Thus each individual punishment value is at most its own
singleton level. These separate tests give normality.

The polynomial characterization cited below now supplies a differentiable
$H$ on a box containing the centered reward box in its interior. At any
one-stage Nash product with input $x$ and output $y$ in the box,
$$
 H(x)-H(y)\ge1-\prod_i(1-q_i).
 \tag{5}
$$
Indeed the one-stage Bellman residual and Nash defects vanish, so this
is the exact part of the robust relation. Translation of the continuation
and every nonempty exit by the same own level preserves comparisons.
No translation of Never in the physical game is being made.

At $x\ge0$ with $x_i=0$ in the centered reward box,
$$
 \nabla H(x)\cdot(G_{\cdot i}-x)\le-1.
 \tag{6}
$$
First take all rival coordinates positive, apply (5) to sufficiently small
solo $i$ probabilities, and differentiate. Then approach the other contacts
from above in the surrounding box. Consequently a solo move
$x\mapsto(1-p)x+pG_{\cdot i}$ with $0<p<1$, from such a contact to a
nonnegative endpoint, strictly lowers $H$. Along its segment at parameter
$t$ the derivative is bounded above by $-1/(1-t)$ by (6). This need not
be a literal equilibrium at the aggregate probability $p$.

Let $U_{\max}$ be the largest centered receipt of 2. Minimize $H$ on
$[0,U_{\max}]e_2$. The minimizer is $T e_2$ with $T>0$. Indeed
$w=(S-N\tau,R-M\tau,\tau,1)>0$ satisfies $Gw=\lambda e_2$ with
$\lambda=l(S-N\tau)+m(R-M\tau)-k>0$ by (1). Multiplying (6) at zero
by these weights gives a strictly negative derivative along $e_2$.

### A continuous interval of starting points

Write centered values as $(\mu X,\nu Y,U,e Z)$. From $T e_2$ take
solo 3 of probability $p=T/(k+T)$ and then solo 2 of odds $s p$,
$0\le s\le s_*$. This gives $U=0$ and
$$
 (X,Y,Z)=\frac p{1+sp}(R-Ms,S-Ns,hs).
$$
All endpoints are nonnegative. Define
$$
 F(X,Y,Z)=gX-Y+JXY-Z.
$$
At $s=0$ this is strictly positive, at $s=s_*$ strictly negative by
$\tau<s_*$. Begin the parameter interval at the last zero and continue
to $s_*$. There $X=0$ or $Y=0$. If $X=0$ continue the interval with
solo 0 of odds $r$ increasing from zero to $Y$. It replaces $(X,Y,Z)$ by
$(0,Y-r,Z+r)/(1+r)$. If instead $Y=0$ use solo 1 of odds $r$ up to
$X$, giving $(X-r,0,Z-gr)/(1+r)$. In this case $Z>gX$ at $s_*$, so all
values remain nonnegative. In either case $U$ remains nonnegative by
$l,m>0$. Ignore any zero-length extension. Throughout the interval
$F\le0$ and $Z>0$, and the final endpoint has $X=Y=0$. At every point
$H$ has decreased strictly from $H(T e_2)$ by the solo argument.

### The three ties and the alternative pair

At $X,Y,U\ge0$, $Z>0$, solve the first two ties with $0\le d<1/R'$.
The odds of $a,b$ must be
$$
 u=\frac{Sd+Y(1-d)}{1-S'd},\qquad
 v=\frac{Rd+X(1-d)}{1-R'd}.
$$
They ensure the bounds in (4) by comparison with $X=Y=0$. The remaining
tie is
$$
 f(d)=gv-u+Juv-Z=0,\qquad f(0)=F(X,Y,Z).
$$
This follows by dividing the wait-minus-quit equality for 3 by
$e(1-a)(1-b)$ and reversing sign. For $F\le0$ there is a unique root
in this interval, depending continuously on the input. It has $d=0$
exactly when $F=0$.

To verify this, multiply $f$ by $(1-S'd)(1-R'd)$. The result is of
degree at most two and is strictly positive at $1/R'$ since $g>0$,
$J\ge0$ and $R'>S'$. Hence negative $F$ gives a unique crossing. When
$F=0$ its initial derivative equals
$$
 g(R+(R'-1)X)-S-(S'-1)Y
       +J(SX+RY+(R'+S'-2)XY).
$$
If $S'\le1$ this is at least $\Delta>0$. If $S'>1$, use
$Y(1-JX)\le gX$ since $F=0$ and $Z>0$. Grouping the derivative as
$(g+JY)(R+(R'-1)X)-(1-JX)(S+(S'-1)Y)$ bounds it below by
$\Delta+g(R'-S')X>0$. The quadratic therefore has only its initial
root in this case. Continuity follows by uniqueness and compactness,
with no root at $1/R'$.

Whenever $F\le0$ call this the **tie step**. Its output has
$$
 (X',Y',Z')=(A_0bd,B_0ad,C_0ab),
 \qquad U'=P_2+(1-a)(1-b)(1-d)U\ge0.
 \tag{7}
$$
A second option at $F\le0$ is a **pair step** with $d=0$, $u=Y,v=X$.
Player 3 prefers waiting weakly. Its output has $X'=Y'=0$ and
$$
 Z'=C_0ab-F(1-a)(1-b).
 \tag{8}
$$
Both choices are exact Nash steps by (4). From the prepared interval a
tie step always has $a,b>0$. When $d>0$ this follows from the formulas,
and $d=0$ at the first endpoint has $X,Y>0$. Later a tied pair can only
follow a step with $d>0$ since $X=Y=0$, $Z>0$ gives $F<0$. Thus the
tie rule always maintains $Z'>0$ as long as it is used.

### What happens after a pair

When $X=Y=0$, $Z>0$, the tie step has hazards
$$
 q(r)=(S r/(1-\rho r),R r/(1-\pi r),0,r),\qquad 0<r<1/R'.
$$
Every $r$ in this interval corresponds to a unique such $Z$. Indeed
$Z=gv-u+Juv$ with $u=Sr/(1-S'r)$ and $v=Rr/(1-R'r)$ is strictly
increasing from zero to infinity. Its derivative is at least
$\Delta/(1-S'r)^2$ by $R'>S'$.

For this particular step the next test satisfies
$$
 \frac{F(X',Y',Z')}{ab}=\phi(r)
 =\frac{gA_0}{S}(1-\rho r)-\frac{B_0}{R}(1-\pi r)
       +J A_0B_0 r^2-C_0.
$$
By (3) the set of positive $r$ with $\phi(r)\le0$ is empty or an
initial interval. Indeed the quadratic is convex and either starts
nonpositive or has nonnegative initial derivative.

**No such step with $\phi(r)\le0$ can be reached from the prepared
interval under the assumed failure.** Otherwise follow it by the pair
(8). Its output has $X=Y=0$ and $Z>0$, so the next tie step has the
same form $q(\mathcal R(r))$. The function $\mathcal R$ is continuous
on this initial interval and $\mathcal R(r)=O(r^2)$ at zero, since
(7) is $O(r^2)$, the pair outputs $Z=O(r^2)$ and the inverse of the
preceding strictly increasing function has finite derivative at zero.
If $\mathcal R(r)\ge r$ anywhere in this interval, a positive fixed
point follows by the intermediate value theorem. At the fixed point
start with the required $(X,Y,Z)=(0,0,Z)$ and $U=0$. This $Z$ lies in
the centered reward box since it is the pair output from (7), whose
three coordinates are themselves actual expected forced receipts, and
(8) is an expected waiting receipt with continuation. The two exact
steps repeat in these three coordinates for every nonnegative $U$.
The quiet coordinate stays nonnegative and bounded by its reward maximum.
The fixed positive charge each time contradicts (5).

Hence $\mathcal R(r)<r$ throughout the initial interval. Starting at the
reached step, alternate this pair and the corresponding next tie step
indefinitely. More generally **any infinite sequence of tie steps after
preparation, with at most one optional pair step immediately after each
tie step, gives a contradiction**. Indeed (5) on the
compact box makes the sum of absorption probabilities finite. Every
hazard therefore tends to zero. By (7) the three coordinates $X,Y,Z$
tend to zero on the tie outputs. The inserted pairs follow such outputs
and also tend to zero in these coordinates by (8). A cluster point is
on $[0,U_{\max}]e_2$ and has strictly lower $H$ than the minimizer,
since the preparation already incurred a strict drop. This proves the
assertion.

### Parity of the first failure

From every point of the prepared parameter interval keep using the tie
rule until the first strictly positive $F$, counting the number of
successful steps. The number must be finite by the preceding infinite
sequence argument. Every reached step $q(r)$ is followed immediately
by failure, since $\phi(r)>0$.

The parity of the count is locally constant on this interval. If all
successful steps have strictly negative input $F$, this is continuity of
a finite string ending with strict failure. Otherwise take the first
step with $F=0$. It has $d=0$ and $a,b>0$. Its output has $X'=Y'=0$,
$Z'>0$ and hence strictly negative $F$. The following step is $q(r)$,
followed by strict failure. Thus precisely two more steps were taken
starting at this equality. Near the parameter in question the earlier
strict steps persist. At the equality test a neighbor either fails there
or takes two more steps, by continuity on the closed feasible side and
the two subsequent strict signs. This proves local constancy of parity.
At the initial endpoint there are two steps and at the final endpoint
there is one. This contradicts connectedness and proves the claim.

### Source and remaining question

I inspected `IsQuittingNormalPlayer`
(`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`),
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
and `IsQuittingFloorFreeRobustEdge`
(`UniformEquilibrium/Quitting/Projective/RobustChargedRelation.lean`).
The [block test](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md)
and [reachable crossings](ASTRA_FINITE_RETURN__COMMON_MINIMA_AND_REACHABLE_CROSSINGS.md)
use the same exact-step descent and solo derivative. The axis-minimum
shortcut was suggested independently by Astra Reach. This argument uses
the full sequence of steps, including from strictly positive states.
A next test is to allow nonzero participating receipts on pair 01.
Those change the two zeros in (8) and remove the parity argument's
forced next step.

## A first connecting level allows nonzero pair receipts

**Further theorem for review.** The preceding parity argument can be
replaced by a connectedness argument. It allows both participating
receipts on 01 to be positive and even allows two distinct positive
solutions for the triple. For every hard singleton matrix of this
nonmatching sign pattern the hypotheses below cover an open set in the
44 higher receipts. The sign pattern with completely arbitrary higher
receipts remains open.

### Inputs on the original table

Use the general $G$ of the second proof and (1). Keep the original
singletons fixed. Write $X=x_0/\mu$, $Y=x_1/\nu$, $U=x_2$, $Z=x_3/e$
as before. Replace (2) through (4) and the preceding restrictions on
$D,Q$ by the following conditions. They apply only to $q=(a,b,0,d)$.
Write the actual differences as
$$
 D_0/\mu=\alpha(-b+r d+\pi bd),\qquad
 D_1/\nu=\beta(-a+s d+\rho ad),\qquad
 D_3/e=E a-G_* b+\theta ab,
$$
where $\alpha,\beta,r,s,G_*>0$. These coefficients are read from
the actual table. For example $\alpha=1+Z_0(01)/\mu$ for centered
receipts $Z_i(C)$, $r=(R-Z_0(03)/\mu)/\alpha$. Use
$$
 r'=r+\pi>\max(1,s'),\quad s'=s+\rho,\quad J=G_*-E-\theta\ge0,
 \qquad G_*R/\alpha\ge E S/\beta,\qquad G_* r\ge E s .
 \tag{9}
$$
On the indicated cube region require
$$
 \begin{gathered}
 0\le d\le 1/r',\qquad a\ge s d/(1-\rho d),\qquad
 b\ge r d/(1-\pi d)\\
 \Longrightarrow\quad Q_0,Q_1,Q_3\ge0,\qquad
 P_2\ge\max(0,Q_2).
 \end{gathered}
 \tag{10}
$$
No other conditions are imposed on the higher entries. In particular
rows 0,1,3 on the seven nonsingletons involving 2 per row are free.
Under these assumptions **there is a uniform-equilibrium payoff**.

### Two continuous maps with a common boundary

Assume failure and use the same $H$ and positive axis minimizer $T e_2$.
Let $K$ be the product of the four intervals from zero to the largest
centered receipt of each player. Define $B=K\cap\{X=Y=0\}$. The first
two active ties give the odds
$$
 u=\frac{s d+(Y/\beta)(1-d)}{1-s'd},\qquad
 v=\frac{r d+(X/\alpha)(1-d)}{1-r'd}
$$
for $a,b$ at $0\le d<1/r'$. These imply (10)'s lower bounds on $a,b$.
For $x\in K$ let
$$
 W_x(d)=(1-s'd)(1-r'd)(G_*v-Eu+Juv-Z),\qquad
 M_*(x)=\min_{0\le d\le 1/r'} W_x(d).
$$
Use the polynomial extension at $1/r'$. The degree in $d$ is at most two
and $W_x(1/r')>0$ because $G_*,r>0$, $r'>s'$ and $J\ge0$. In
particular $M_*$ is continuous.

Where $M_*\le0$ the set $\{d\in[0,1/r']:W_x(d)\le0\}$ is a closed
interval. Indeed a quadratic with two separate nonpositive pieces in
this interval would be nonpositive at the right endpoint. For $M_*=0$
the set is a singleton by positivity there. Its smallest and largest
points are continuous in $x$ on $M_*\le0$. To see this, take converging
inputs. Limit endpoints belong to the limiting interval, and if $M_*<0$
the open interior of the limiting interval has strict negativity
throughout, hence each interior point eventually belongs to all the
intervals. The singleton case follows from compactness.

Take the product rows at the smallest and largest points respectively.
Both are exact Nash rows. The 3-tie holds at either endpoint, except
possibly at a smallest point zero where $W_x(0)<0$ says 3 strictly
prefers to wait. The quiet 2 comparison follows from (10).
Their outputs $P(x),D(x)$ respectively are in $K$ by (10) and the
upper reward bounds. Here $P,D$ are **maps on continuations** and the
earlier $P_i,D_i$ are row quantities on products. We have
$$
 P=D\text{ on }M_*=0,\qquad
 H(P(x)),H(D(x))\le H(x).
$$
Outside $B$ both inequalities are strict since blank would force $X=Y=0$
by the first two ties. At $y\in B$ with $Z>0$ we have $M_*(y)<0$ by
$W_y(0)=-Z$, $P(y)=y$ via blank, and $H(D(y))<H(y)$ by the strictly
positive upper endpoint. The only part of $B$ with $Z=0$ lies on the
axis of minimization.

### First level and the local move to the double contact

Put $c=H(T e_2)$. The solo preparation of the second proof gives a path
in $K\cap\{H<c\}$ from $B$ to $\{M_*\ge0\}$. Use the full parameter
interval of solo 2 odds from zero to $s_*p$, followed by the solo 0 or 1
extension, and reverse this path. The guarantee of nonnegative values
on the extension uses only (1). The endpoint just after solo 3 has
$X=Rp$, $Y=Sp$, $Z=0$. There $G_*v\ge E u$ throughout $0\le d<1/r'$
by (9) and $r'>s'$ if $E\ge0$, and trivially if $E<0$. Thus $M_*\ge0$.

Let $t$ be the infimum, over all paths in $K$ from $B$ to $\{M_*\ge0\}$,
of their largest $H$. The path just exhibited gives $t<c$. We do not
assume the infimum attained. No path component of
$K\cap\{H<t\}$ that meets $B$ can meet $\{M_*\ge0\}$, by compactness of
the image of a single path.

For $y\in B$ with $H(y)\le t$ we have $Z(y)>0$. In a neighborhood of
$y$, each $z\in K$ admits the following segment to $B$,
$$
 z\longrightarrow z^*=
 \frac{z+Y(z)G_{\cdot0}+X(z)G_{\cdot1}}{1+X(z)+Y(z)}.
 \tag{11}
$$
The first two coordinates cancel exactly. Coordinate 2 stays nonnegative
since $l,m>0$ in the singleton table, and coordinate 3 stays positive
by continuity at $y$. The upper bounds follow from convexity. Along this
segment $H$ is nonincreasing. Indeed (6) at $y$ applies to both columns,
so for all $z$ sufficiently close to $y$ and all $w$ on the segment,
$\nabla H(w)\cdot(G_{\cdot i}-z)<0$ for $i=0,1$. Its direction is a
nonnegative combination of these two differences. This use of the
gradient does not assert a mixed solo move is an available correlation.

### A lower component would be invariant

Take paths as in the infimum with largest $H\le t+1/n$. Stop each at
the first $M_*=0$, which is possible for large $n$ as the start belongs
to $B$ below $c$. These stopping points have $X+Y$ uniformly bounded
away from zero by compactness and $t<c$. For fixed small $\eta>0$,
start the retained portion at its last $X+Y=\eta$ before that stop.
On the retained portion both row charges are bounded below by a
positive constant depending on $\eta$, since $X+Y\ge\eta$, $M_*\le0$
and the rows are continuous on this compact set. For sufficiently large
$n$ both image paths therefore lie in $K\cap\{H<t\}$ by (5). They meet
at the stop.

Now take $\eta\downarrow0$ and choose $n\to\infty$ large enough at each
step for these conclusions. The starts $x$ of the retained portions have
a subsequence tending to some $y\in B$ with $H(y)\le t$. Thus
$P(x)\to y$ and $P(x)^*\to y$. For sufficiently late members of the
subsequence, $P(x)$ and $D(x)$ belong to one path component $V$ below
$t$ by the joined image paths. The segment (11) puts $P(x)^*$ in the
same $V$. Consequently $M_*<0$ throughout $V$. Also $D(P(x)^*)\in V$.
Indeed the segment from $x$ to $P(x)^*$ lies in $K$ near $y$, where
$M_*<0$ and $H(D(\cdot))<t$ since $H(D(y))<H(y)\le t$. Applying $D$
to this segment connects the stated point to $D(x)$ below $t$.

Fix one such $V$. For every $z\in V$, $D(z)$ lies in $K$ below $t$.
Since $D$ is continuous and $D(P(x)^*)\in V$, we get $D(V)\subset V$.
But the upper-endpoint row has uniformly positive absorption on
$\{z\in K:H(z)\le t,M_*(z)\le0\}$. A blank would require $z\in B$,
where $Z>0$ and the upper endpoint is positive. Compactness now gives
the uniform bound. Iteration in $V$ contradicts (5), completing the
proof.

### Coverage, including arbitrarily large pair premiums

The [nonmatching pair theorem](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#why-the-singleton-magnitudes-impose-no-additional-raw-restrictions)
proves by ordinary mathematics that failure at this singleton sign pattern
requires its (N), regardless of all higher receipts. Under its substitution
$(a,b,c,d,A,B,f,h)=(\mu,\nu,\mu M,\nu N,\mu R,\nu S,eg,eh)$ the
cofactor vector there equals
$$
 \mu\nu e\,(SL-N\Delta,RL-M\Delta,\Delta,L).
$$
Dotting with row 2 gives the determinant. Hence (1) is exactly (N).
I inspected the cited degree input
`finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff`
(`UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean`).
No claim that (N) is sufficient for failure is made.

For each $G$ satisfying (1), choose **arbitrary positive** centered pair
premiums $\mu v_0,\nu v_1$ on 01 for players 0,1 respectively. Put
$\alpha=1+v_0,\beta=1+v_1$. Choose $r<R,s<S$ sufficiently close to
$R,S$ that $l s+m r>k$, and choose $\pi,\rho>0$ with
$r+\pi>\max(1,s+\rho)$. Choose $0<E<1$ and $G_*>g$ sufficiently
large for both comparisons in (9) strictly, and $J>0$. Set the offers
$$
 \begin{aligned}
 Q_0/\mu &=v_0 b+(R-\alpha r)d+A_1 bd,\\
 Q_1/\nu &=v_1 a+(S-\beta s)d+B_1 ad,\\
 Q_3/e &=(1-E)a+(G_*-g)b+C_1 ab
 \end{aligned}
$$
with **arbitrary** $A_1,B_1,C_1>0$. These are compatible with (9) and
the given singleton entries by $P_i=D_i+Q_i$. On the region of (10)
the first offer divided by $\mu$ is at least $v_0(b-rd)+(R-r)d\ge0$,
and similarly for the second. The third is nonnegative. Give 2 any
strictly negative centered joining receipts against nonempty rival sets,
and any four passive nonsingleton receipts strictly above the additive
singleton sums. Then $P_2\ge l a+m b-k d\ge0$ throughout (10).

All choices can be strict in the 44 original higher coordinates. Indeed
the two coefficients $R-\alpha r,S-\beta s$ parametrize two independent
pair receipts, $1-E,G_*-g$ two more. Each triple coefficient and its
passive difference are separately free within the strict bounds.
The 21 nonsingleton entries involving 2 in rows 0,1,3 remain arbitrary.
Together with 11 higher entries of 2 this accounts for all 44. At any
fixed positive premiums this gives a relatively open set in the other
42 entries. It violates the older (P) comparison
$Z_3(03)\le-e v_1$ by construction. Conversely that comparison allowed
many negative offers absent from (10). Neither statement addresses all
higher-reward choices at a fixed hard singleton matrix. The next question
is whether one can use a component invariant under *some* exact Nash
step without a continuous upper branch, especially when player 2 joins.

## All four owners and nonnegative maxima on the nonmatching pattern

**Stronger theorem for review.** For the singleton sign pattern of the
general $G$ above, suppose only that
$$
 \max(P_i(q),Q_i(q))\ge0 \qquad\text{for every }i,\ q\in[0,1]^4.
 \tag{12}
$$
Then there is an original uniform-equilibrium payoff. In particular
**all sixteen higher passive receipts are free** when all twenty-eight
higher participating receipts are nonnegative in centered units. There
is no upper bound on the participating receipts. This statement requires
neither fixed support nor a particular continuous family of roots.
The sign pattern with arbitrary signed higher receipts remains open.

Use the same reduction to (1) and the hypothetical polynomial (5),
(6). Both apply under failure with arbitrary higher receipts in this
pattern. We may assume $\det G_{123,123}\ne0$. Otherwise increase
$G_{13}$ by arbitrarily small positive amounts. This preserves (12),
since only a passive singleton increases, and raises that determinant
strictly. Failure is open by the fixed terminal gap, since each gain
changes by at most twice the maximum reward change.

Use $K$ as in the preceding section, enlarging each upper endpoint by a
small positive amount inside the polynomial box. Every exact Nash step
from $K$ stays in $K$ by (12). Its output and charge are continuous on
the graph of roots. The following argument concerns actual stage roots
on continuation annotations, with no assertion that these annotations
already have obedient physical realizations.

### Which contacts can minimize the potential?

Call a point of $K$ a contact if its zero index set $I$ is nonempty.
Call it bad if
$$
 v\ge0,\qquad G_{II}v\ge0\qquad\Longrightarrow\qquad v=0.
 \tag{13}
$$
On the present pattern the bad sets are precisely
$$
 01,\quad 012,\quad\text{and also }123\text{ if }\det G_{123,123}<0.
$$
For 01 and 012 use the negative columns of rows 0 and 1. Every other
pair and the triples 013 and 023 have a column weakly nonnegative on
the set and strictly positive somewhere. On 123 the adjugate has all
entries strictly positive, as in the cofactor calculation of the
nonmatching pair theorem. At positive determinant take the inverse
applied to the all-ones column. At negative determinant multiply by the
negative inverse to see (13). On all four coordinates use the positive
vector $w$ with $Gw=\lambda e_2$ from (1).

At a contact which is not bad, normalize a witness to failure of (13)
to have mass one and extend it by zeros. The direction $Gv-x$ is feasible
for a short segment in $K$ and decreases $H$ by (6) and linearity.
This includes singleton zero sets. At any such contact of size at least
two the witness may be taken to make at least one zero strictly positive,
as the enumeration shows.

At a bad contact $y$, a nearby $z\in K$ admits a short nonincreasing
segment for $H$ to a bad contact. Here is a general version of (11).
Maximize $\sum_{i\in I}r_i$ subject to
$$
 r\ge0,\qquad z_I+G_{II}r\ge0.
$$
The polytope is nonempty and bounded by (13). Moreover $\|r\|_1\le
C_I\|z_I\|_\infty$ by compactness of the unit simplex, since every
normalized vector gives at least one strictly negative coordinate.
Extend $r$ by zeros and put $z'=(z+Gr)/(1+\|r\|_1)$. For $z$ close
to $y$ the coordinates outside $I$ remain positive, and all upper bounds
hold. The tight set $J\subset I$ at $z'$ must be nonempty, since
otherwise $r$ could be increased. It is bad, since a nonzero nonnegative
direction on $J$ with nonnegative image on $J$ would also allow a small
increase. Along the segment $z$ to $z'$ each of the finitely many
directions $G_{\cdot i}-z$, $i\in I$, has derivative at most $-1/2$ by
(6) at $y$ and continuity, for $z$ sufficiently close. The segment
direction is their nonnegative combination.

### Degree into a component

Use a slightly enlarged open cube for the hazard residual
$q-\operatorname{clip}_{[0,1]^4}(q-W+Q)$, where
$W_i=P_i+x_i\prod_{j\ne i}(1-q_j)$. The total degree is one by
contracting the clipped map to a constant in the cube. The local degree
at blank for strictly positive $x$ is one, by strict waiting.

At a bad contact the blank is isolated and has local degree zero.
To see this, perturb the tight coordinates to $-\epsilon$ for
$\epsilon\ge0$. No nonblank roots can tend to blank as
$\epsilon\downarrow0$, including constant $\epsilon=0$. Indeed only
labels in $I$ can act near blank. All wait optimally there since all
hazards are proper, so $P_i-Q_i\ge0$ for $i\in I$. By (12),
$P_i\ge0$ on $I$. Divide by the sum of hazards and take a subsequential
limit, using $P=Gq+O(\|q\|^2)$ to contradict (13). Thus a small ball
about blank isolates it and has no zero after a small strictly negative
perturbation. Homotopy invariance proves the assertion. This calculation
uses only the local hazard equations and does not require the negative
perturbed inputs to stay in $K$.

For any real $h$, let $V$ be a component of $K_h=\{x\in K:H(x)<h\}$.
It is relatively open and path connected by local convex neighborhoods
inside this open subset of the box. For inputs in $V$, define $d(V)$
as the degree of the roots whose output also belongs to $V$. All outputs
are in $K_h$, and $V$ is clopen there. The two classes of roots therefore
have compact fibers and can be separated by disjoint open neighborhoods
at each input. These neighborhoods still isolate the two classes at
nearby inputs by closedness of the graph. Excision and local homotopy
invariance prove constancy on $V$ as in the
[contact transfer](ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#a-degree-one-transfer-at-the-actual-minimizing-contact).
At a minimizer on $\overline V$ the level is below $h$, so the minimizer
belongs to $V$. It must be strictly positive or a bad contact. No
nonblank root can return to $V$ there by (5). Thus $d(V)$ is either
one or zero, respectively. In particular, if $d(V)=1$, every minimizer
on $\overline V$ is strictly positive.

### The first level with both a bad contact and degree one

Let $t$ be the infimum of levels $h$ at which some component of $K_h$
has degree one and contains a bad contact. The set is nonempty because
$K_h=K$ for large $h$, and bounded below by compactness. No component
of $K_t$ with a bad contact has degree one. Otherwise connect the contact
to a minimizer within the component by a path. This compact path is
already in some $K_{h'}$ with $h'<t$. Its component there contains the
same strictly positive minimizer and thus has degree one, a contradiction.

Choose $h_n\downarrow t$ and witnessing components $V_n$, and join a
bad contact $y_n\in V_n$ to a strictly positive minimizer $z_n$ of $H$
on $\overline V_n$. After subsequences take limits $y,z$. The point $z$
is strictly positive. Indeed if $z_j=0$, (6) gives a negative derivative
toward $G_{\cdot j}$ near $z$. From each nearby strictly positive $z_n$
that direction is feasible for a short time even at upper faces, which
contradicts minimality.

We can arrange that $y$ itself is a bad contact. By the list above, the
only other possible limits of $y_n$ lie on the nonnegative axis of 2 or
at zero. If $y=0$ first move $y_n$ by a fixed short positive multiple
of $e_2$. This lowers $H$ throughout for all large $n$ by the strictly
negative derivative at zero from (1), (6). Thus in the exceptional case
we start at points tending to $T' e_2$ with $T'>0$, possibly lacking any
exact contact after the move. From $T'e_2$ the complete solo preparation
above, using solo 3, solo 2 to the first exhausted coordinate, and a last
solo 0 or 1 if needed, ends at a bad contact with $Z>0$. The path persists
from the nearby starts with $H$ strictly decreasing on each nontrivial
segment. In detail choose the first probability $U/(k+U)$ at the actual
start so that coordinate 2 becomes zero. Its limiting segment has
derivative at most $-1$ throughout by (6), so continuity handles any
small initial $Z$. The two positive new coordinates $X,Y$ then determine
the solo 2 odds $\min(X/M,Y/N)$, followed by cancelling the remaining
coordinate by solo 0 or 1 as before. These are genuine geometric contact
segments. The final $Z$ remains strictly positive by (1) and continuity,
including the case where no last solo is needed in the limit. Every
endpoint is in $K$. Thus the new starting bad contacts are still in $V_n$
and converge to a bad contact. Relabel them as $y_n,y$.

### Moving a connecting path away from other multiple contacts

Take paths $\gamma_n$ in $V_n$ from $y_n$ to $z_n$. Let $C$ be the
compact set of subsequential limits of points on these paths as the
indices tend to infinity. Put $B$ equal to the closure in $K$ of the
bad contacts. The difference between $B$ and the bad contacts consists
exactly of the axis of 2, including zero. Call a zero set good if it
is nonempty and fails (13).

First remove zero and then all points on the positive axis of 2 from
$C$ by deforming the paths as described below. These are compact sets
at their respective stages. The resulting $C$ stays a fixed positive
distance from that axis. For any small fixed $\eta>0$, we can now
arrange that $C$ has no point with two or more zeros at distance at
least $\eta$ from $B$. Indeed treat successively the points with
exactly three zeros at distance at least $\eta/4$ and the points with
exactly two zeros at distance at least $\eta/2$. Keep the total movement
of both deformations below $\eta/8$ and below half the previous fixed
distance from the axis. The first set is compact since zero is absent.
The second is compact since no point with more zeros can remain at
distance $\eta/2$ after the first operation. Every treated point has a
good zero set. In these two operations no new zero can be created.

At each treated point $x$ choose the normalized direction $Gv-x$ above
that makes at least one zero strictly positive. In a small neighborhood
it is possible to move every $w$ toward $Gv$ by a uniformly short
positive fraction. This lowers $H$ along the whole segment. Every
previously positive coordinate stays positive, using nonnegativity of
$Gv$ on the zero set of $x$ and positive slack elsewhere. A continuous
bump in that neighborhood multiplying the fraction leaves all other
points unchanged. A finite cover with bumps positive on smaller open
sets suffices. For precision use their weighted average displacement
at each point, dividing by the number of bumps. The steps can be made
uniformly small so each used direction has negative derivative along the
combined segment. Convexity preserves feasibility. On a stratum of fixed
cardinality, neighborhoods can be taken so any point of that cardinality
in them has exactly the specified zero set. Thus each targeted point
gains a positive coordinate. No new zeros are created. The maps can fix
both endpoints for all large $n$ by avoiding their two limits. They
preserve $V_n$ by the nonincreasing segments, and transform $C$ to its
continuous image. When removing the axis use the positive direction
$e_2$ at zero followed by the solo 3 direction on the positive axis.
No further movement need approach this axis. For example, keep the
combined displacement of all subsequent moves less than half the
positive distance from the compact image to the axis.

### The contradiction

After the fixed axis removal take $\eta\downarrow0$. For each fixed
$\eta$ perform both remaining removals as above and retain
the path from its last point $x_n$ at distance $\eta$ from $B$ to
$z_n$. Such points exist for all small $\eta$, since $z$ is strictly
positive. After a subsequence $x_n\to x(\eta)$ and
$x(\eta)\to y'$ along a sequence $\eta\downarrow0$. Here $y'$ is a
bad contact, because the paths stay uniformly away from the axis of 2.

Apply the linear-program segment at $y'$ to the nearby $x_n$. Stop
halfway to the constructed bad point $x_n'$ and denote the midpoint by
$b_n$. The length of $x_n'-x_n$ is at least $\eta$. The descent bound
from the segment therefore gives $H(b_n)\le h_n-c_0\eta$ for a fixed
$c_0>0$, using the bounded norms of $G_{\cdot i}-x_n$. Thus
$b_n,x_n'$ lie in a common component $W$ of $K_t$ for sufficiently
large $n$ at fixed small $\eta$. This $W$ contains a bad contact, hence
$d(W)=0$, and $W\subset V_n$. On the half segment all coordinates are
at least half their initial value. Consequently no limit point of the
half segments at fixed $\eta$ has more zeros than the corresponding
$x(\eta)$, which has at most one by the path removals.

Join $b_n$ to $z_n$ via $x_n$ and the retained path. Nudge this entire
joined path by a uniformly vanishing amount toward one fixed strictly
positive point of $K$, making every coordinate strictly positive. The
two perturbed endpoints are chosen to remain in $W$ and $V_n$ respectively.
The maximum level is at most $h_n+1/n$. At fixed $\eta$ every nonblank
root along these perturbed paths has absorption uniformly bounded below
for all large $n$. Otherwise some such roots would tend to blank at a
limiting input with at most one zero. But a nonblank proper root at a
strictly positive input needs at least two active labels, since a solo
mixer would forgo its positive continuation. Passing to fixed active
labels and taking limits of their ties forces two zero coordinates.
This proves the uniform bound. Choose $n$ large enough that all these
nonblank outputs lie below $t$ by (5).

The nonblank degree toward $W$ is therefore constant along the perturbed
path. At the perturbed start it equals $d(W)-1=-1$ after removing blank.
At the perturbed end it is zero, since no nonblank root can land in $V_n$
from its minimizer. The endpoint perturbation may be taken sufficiently
small for this assertion at the chosen $n$. Indeed near this strictly
positive minimizer blank is uniformly isolated and any limiting nonblank
root into $\overline{V_n}$ would contradict its minimality. This is the
required contradiction.

### Status of the extension

The [earlier positive-tie test](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#positive-ties-on-the-actual-crossing-row)
requires (12) and excludes $P_i=Q_i>0$ on proper products. Here there
is no tie restriction. For instance on the additive wait field with
positive $A,B,C$ the row-0 tie at $b=2d>0$, $c=0$ has value $2Ad^2>0$.
The crucial new use of the reward hypothesis is preservation of $K$
for every exact root and the blank calculation at (13). The unresolved
extension to signed negative outputs would need a substitute for both.
