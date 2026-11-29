# A two-core closing arm at the weak-passive resonance on W8

**Ordinary mathematical result.** Fix the
singleton matrix and the three retained recipient rows below. Every sequence
of upward sign-changing tables with
\[
 L\longrightarrow\infty,\qquad \rho\longrightarrow0,\qquad
 (k+1/5)/\sqrt L\longrightarrow0
\]
has an original uniform-equilibrium payoff in each sufficiently late game.
The seven other higher entries of recipient 3 and the four original own
levels can vary without bound along the sequence. Consequently any escape
in the four tested prices of putative failing tables has
\(\limsup (k+1/5)/\sqrt L<0\). The three retained rows, the fixed singleton
magnitudes, negative passive scales, and bounded four-price tables outside
existing results restrict this first conclusion. An [independent
review](../feedback/ASTRA_ARM_SEAM__THE_WEAK_PASSIVE_RESONANCE_ON_WITNESS_EIGHT__BY_CODEX_PRICE_SIMPLEX.md)
checks it. The overlapping-return construction also excludes every strictly
subcritical finite negative square-root scale, including its former scalar
resonance. At a finite positive curvature-to-passive-price ratio and
vanishing scaled root, moving the first date and checking a quiet pair
return force \(u\to0\) and \(\liminf L/m\ge94/5\) on any hypothetical
failure sequence. The same independent review covers those results at
its recorded versions. None has been checked in Lean.
A final construction repairs the joining offers on the terminal pair arm
at a finite negative critical scale. The same independent review covers
its reduction of the nine possible early positive-to-negative crossings
to the ninth. The [two-stock argument](CODEX_PRICE_SIMPLEX__JOINING_THE_LAST_ARM_DATE_AT_THE_CRITICAL_W8_SCALE.md)
closes the ninth, completing this scale for the fixed W8 data.

## Data and the pair of canonical nodes

The four players have independent private stopping strategies, the first
nonempty quitting coalition pays its stated reward thereafter, and live
play pays zero. Subtract each recipient's own singleton level from its
nonempty-coalition rewards. The centered singleton matrix is
\[
 \begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.
\]
For each of the first three recipients, the passive entry sums its
singleton entries for all quitters. Its joining entry multiplies the
corresponding sum over the other quitters by respectively \(-3,-1,-1\).
Recipient 3 has arbitrary finite higher entries. Denote those on
\(03,13,013,01\) by \(u,v,z,k\). On the diagonal hazard date
\((r,2r,0,r)\) this recipient's forced offer is
\[
 Q=(u+2v)r+2(z-u-v)r^2=Lr(r-\rho),\qquad L>0,\quad 0<\rho<1/2.
\]

Suppose infinitely many games in the stated sequence fail. Use
\(\epsilon=1/\sqrt L\), \(a=7/5\), \(c=7/55\), \(T(d)=75d/(55-34d)\).
By the [reviewed weak-passive necessary conditions](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#a-necessary-resonance-in-the-weak-passive-singular-limit)
we may pass to failing tables with \(k\to k_0\) finite,
\(\rho/\epsilon\to\theta\ge0\), and \(\epsilon u\to-t\), where
\[
 t=(\theta+\sqrt{\theta^2+4d_*})/2>0,\qquad
 S(d)=(1+3d/a)^{-4/3}.
\]
Here \(d_*\) is the unique positive zero below \(1/2\) of
\(f(d)=1/2+(cd-1/2)S(d)-T(d)\).
In particular \(\epsilon v\to(t-\theta)/2\).

Use the consecutive positive and negative surplus nodes from that proof.
At a node, the physical diagonal prefix requires value \(d\) of recipient
3 at its right end, has both core values zero, and transports a
passive-2 terminal value \(V\) to \(E+S_nV\) for its own prefix sum and
survival \(E,S_n\). The canonical three-solo closing word supplies
\(V=cd\) and target \(T(d)e_2\). At both nodes \(d\to d_*\),
\(S_n\to S_*=S(d_*)\). The difference of the two surpluses divided by
\(\epsilon t\) tends, in the direction of adding one full date, to
\[
 K_* = S_*(2-4cd_*)-(T'(d_*)-cS_*)(a+3d_*) <0.
\]
Indeed one full date increases demand by \((a+3d_*+o(1))r\);
its passive transfer has constant \(2r\) and coefficient \(1-4r+O(r^2)\),
with \(r/\epsilon\to t\). Thus the absolute surplus at either node is
at most \((|K_*|+o(1))\epsilon t\). Exact node equality already closes
the return. The same demand and survival limits hold one date earlier.

## The decaying core pair at the right end of a full prefix

For \(k_0\le100\) keep the positive node's entire prefix. Close with
the decaying \(01\) arm and two terminal diffuse solos \(2,3\), allowing
positive erased demand at the entrance to the arm. Use the
[two exact coordinate identities](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#two-exact-changes-of-coordinates).
For end core values \(2X,6Y\), take
\[
 K=(k-13/5)/5,\qquad
 Y=\frac{d(1+X)+(162/35)X}{55/7+KX-d(1+X)},\qquad
 s=\frac67(2Y-X),\quad p=\frac{Y+2s/3}{1-s}.
\]
These give the two solo probabilities \(s,p\), in physical order.
Just before them the four centered values are \((2X,6Y,0,4s)\),
and the target after them is \(T_Xe_2\). The exact entrance demand,
passive value, and target are
\[
 d=\frac{4s+Y-(6/5)X+KXY}{(1+X)(1+Y)},\quad
 V_X=\frac{Y+3X+(14/5)XY}{(1+X)(1+Y)},\quad
 T_X=\frac{5p}{1-p}=\frac{5(15Y-4X)}{7-27Y+10X}.
\]
The first two identities follow by telescoping the transformed rows
on the arm. Equivalently their transformed values are multiplied by
the rival survival at each date, and the product of those survivals is
\(1/[(1+X)(1+Y)]\). At \(X=0\) the values are exactly
\(V_0=cd,T_0=T(d)\).

Vary \(0\le X\le2t\epsilon\). Uniformly there
\(Y\to Y_*=d_*/(55/7-d_*)>0\), and both solo probabilities are proper
and positive by the formulas at \(X=0\). In particular terminal solo
and arm endpoints for the retained players are nonnegative. Counting
the arm dates backwards from the solos, at index \(n\ge0\) the hazards
of players 0 and 1 are
\[
 x_n=\frac{2^{-n-1}Y}{1+Y(1-2^{-n-1})},\qquad
 y_n=\frac{(3/4)^n X/4}{1+X[1-(3/4)^{n+1}]}.
\]
They give the required indifferences for the two cores. The passive
receipt of 2 is nonnegative and its forced offer is its negative.
The actual value and immediate forced offer of 3 at this date are
\[
 Z_n=d(1+3y_n)(1+x_n)-x_n+(18/5)y_n-3Kx_ny_n,\qquad
 Q_n=(u+Ly_n/2)x_n+vy_n.
\]
The formula for \(Z_n\) uses exactly the same telescoping identity
starting at this date with normalized core stocks \(3y_n,x_n\).
For all sufficiently late tables \(Z_n>.03\) uniformly, since
\(x_n\le Y/2<.003\), \(d\to d_*>.043\), \(k\) is bounded and
\(y_n=O(\epsilon)\). Also
\(u+Ly_n/2<-t/(2\epsilon)\) by \(y_n\le t\epsilon/2\).
No sequence of guard violations is possible. For a bounded index,
\(x_n\) stays bounded away from zero and \(vy_n\) is bounded, so
\(Q_n\to-\infty\). For indices tending to infinity,
\(|vy_n|=O((3/4)^n)\to0\) and the first term is nonpositive.
This checks the true erased guard on every date, including the
degenerate arm at \(X=0\).

Write \(D\) for the derivative of the surplus \(E+S_n V_X-T_X\)
at \(X=0\) in the limiting parameters. With \(Y=Y_*\),
\(K=(k_0-13/5)/5\), define
\[
 Y' =\frac{d_*+162/35+(d_*-K)Y}{55/7-d_*}.
\]
Direct differentiation gives
\[
 D=\frac{S_*(3+9Y/5)}{1+Y}
 +\frac{140+210Y}{(7-27Y)^2}
 +\left[\frac{S_*}{(1+Y)^2}-\frac{525}{(7-27Y)^2}\right]Y'.
\]
It increases with \(k_0\) because the bracket is negative. The bounds
below give \(D<-.34\) at \(k_0=100\) and \(|K_*|<.28\).
All rational functions have positive denominators near the limiting
parameters. Hence the displacement at \(X=2t\epsilon\) equals
\((2D+o(1))\epsilon t\) and turns the initially positive surplus
negative. Continuity yields an exact crossing.

## A fixed trim when the limiting passive price is at least one hundred

For \(k_0\ge100\) start at the negative node and retain its prefix up to
the penultimate demand \(d\). Replace the final full date with the
[normalized two-trim date](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#exact-composition-using-a-finite-reserve-of-core-1),
at stock \(0\le b\le b_0=3/2000\). The positive root of
\[
 R^2+(b/\epsilon-\rho/\epsilon)R+
   [\epsilon u+(1-d)\epsilon]b/\epsilon-d=0
\]
is continuous in \(b\), and \(r=\epsilon R\) is the actual hazard of 3.
Here \(R\to t\) uniformly. For bounded \(b/\epsilon\) each limiting
quadratic has the unique positive root \(t\), by the resonance
\(t^2-\theta t=d_*\). At diverging \(b/\epsilon\), the root stays
bounded by testing a fixed number above \(t\) with strict margin and
division by \(b/\epsilon\) gives the same limit.

Write \(d'\) for normalized successor demand and \(A+B V'\) for the
normalized passive transfer at this date and its left trim. Uniformly
in the indicated stock interval their first-order coefficients at the
limiting table parameters are
\[
 \frac{d'-d}{r}=\frac{a+3d_*-2(1+\delta_0)b}{1+b}+o(1),\quad
 \frac A r=\frac{2(1+2b)}{1+b},\quad
 \frac{B-1}{r}=\frac{-4-b}{1+b}+o(1),\quad \delta_0=k_0+1/5.
\]
These follow by direct substitution in the cited exact formulas.
The left trim leaves erased value \((1+b)d-b>.04\) for large indices.
The right stock \(I=12b/[(1-r-b)(1-r)]\) has limsup below .019, and
the right erased value \(D=(1+s')d'-s'\), with \(s'=I/6\),
has liminf above .04. Hence \(I<7D/8\), the right trim fits, and
the normalized terminal demand is positive below .05. Both terminal
solo probabilities are proper and positive. Player 2 waits optimally
because its actual current receipt is \(2r+b\), its forced offer is
the negative, and its right-trim and terminal passive values are
nonnegative. The erased equality and both core ties are exact on the
partial joint date.

At \(b=0\) the surplus is that of the original negative node. Its
displacement at \(b=b_0\), divided by \(\epsilon t\), tends to
\[
 \frac{b_0}{1+b_0}
 \left[S_*(2+3cd_*)+
   (T'(d_*)-cS_*)(2+2\delta_0+a+3d_*)\right].
\]
Indeed the new date delivers \(A+Bcd'\) after normalization and
requires target \(T(d')\). Subtract its full counterpart using the
three expansions and the common prefix survival. The display exceeds
.4 at every \(k_0\ge100\), so this time the surplus changes from
negative to positive. Its continuous crossing is again physical.

For the arithmetic used in both cases put
\(d_-=.04338,d_+=.04339,S_-=.8881,S_+=.8884\).
At the two rational endpoints the sign of
\([(1/2-T(d))/(1/2-cd)]^3-(1+3d/a)^{-4}\) is respectively
positive and negative. Cubing also gives
\(S_-<S(d_+)<S(d_-)<S_+\). In particular \(-K_*\) is bounded above by
\((a+3d_+)[T'(d_+)-cS_-]-S_-(2-4cd_+)<.274\).
For the upper bound on \(D\) take \(K=(100-13/5)/5\), and write
\(Y_\pm=d_\pm/(55/7-d_\pm)\). Bound \(Y'\) below by
\([d_-+162/35+(d_--K)Y_+]/(55/7-d_-)>.5841\).
The upper bound on \(D\) is then
\[
 S_+(3+9Y_+/5)/(1+Y_-)+(140+210Y_+)/(7-27Y_+)^2+
 .5841[S_+/(1+Y_-)^2-525/(7-27Y_-)^2]<-.354.
\]
For the positive displacement it suffices to discard its first positive
term, use \(T'(d_-)-cS_+\) in the second, and set
\(\delta_0=100+1/5,d_*=d_-\) in the last factor, giving more than .405.
All finite decimals in these bounds denote rationals.

## Original uniform payoff and remaining cases

For a fixed table at a crossing, take its native target \(T_Xe_2\)
in the first construction, or \(T(d')e_2\) in the second. In both,
select the crossing before the accuracy. Truncate the backwards-generated
pair arm in the first case, with entrance and core seam errors tending
to zero by the two geometric hazard sequences. Subdivide every designated
diffuse solo so its largest hazard tends to zero; the two positive solo
aggregates of players 2 and 3 remain fixed. A deterministic deviating
deadline incurs at most one solo-date joining error, bounded by a
table-dependent constant times the maximal microhazard. The prescribed
or deviating survival through each complete word is uniformly bounded by
\(\max(1-p,1-s)<1\), so repeated seam errors have a geometric bound.
This also controls never quitting. Along the unique live history every
behavioral replacement is a mixture over deadlines. Restoring original
own levels adds the same constants under the prescription and all these
replacements. For each fixed finite word the geometric rival tail gives
uniform convergence of finite averages over all deviations. This yields
the required single target over all sufficiently long horizons. The
semantic endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

The stated limsup consequence uses the [reviewed positive-scale
exclusion](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#a-nonzero-passive-price-on-the-square-root-scale)
and the [small-root reduction](CODEX_PRICE_SIMPLEX__AN_UNBOUNDED_NEGATIVE_PASSIVE_CONE_ON_WITNESS_EIGHT.md).
It applies to sequences escaping every compact set in the four tested
prices.

## Overlapping returns at a finite negative passive scale

Suppose now that \(L\to\infty\), \(\rho\to0\),
\(\epsilon(k+1/5)\to\Delta\in(-\infty,0)\), and
\(\limsup[-(k+1/5)\rho]<37/340\). Every sufficiently late table has an
original uniform-equilibrium payoff, with the same seven unrestricted
entries and arbitrary signed own levels.

Suppose otherwise. The [reviewed finite negative scale
reduction](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#a-nonzero-passive-price-on-the-square-root-scale)
gives a bounded joining price \(u\) and a bounded \(\rho/\epsilon\).
It also gives adjacent physical full nodes with positive and negative
surpluses, whose common limiting demand is some \(d_0\in(0,1/2)\).
Extract limits of the parameters and of the prefix survival. Use \(d\)
for demand at the positive node, and \(S_n\to S_0\) for survival there.
Put \(A_0=T'(d_0)-cS_0>0\). The erased value and target of the
canonical ending at this node are \(d,T(d)\). All comparisons below use
this *same* prefix.

### Partial dates from the negative node

Let
\[
 u_c=103/7,\qquad \xi=u_c-u,\qquad
 \bar b=\frac{7d}{110-7d}.
\]
Then \((u_c+1-d)\bar b=d\). For \(\xi\ge0\) take
\(b\in[0,\bar b]\); for \(\xi<0\) take
\(0\le b\le d/(u+1-d)<\bar b\).
Use the same normalized two-trim partial date. Its physical
hazard \(r\) solves
\[
 Lr(r+b-\rho)=d-(u+1-d)b.
\]
The right side is positive before the endpoint, giving a unique positive
root. When the endpoint has zero right side the endpoint stock stays
bounded away from zero (since \(d\to d_0>0\) and \(u\) is bounded).
It therefore exceeds \(\rho\), and the positive branch ends at \(r=0\).
Throughout these paths \(r=O(\epsilon)\) and \(r(r+b)=O(\epsilon^2)\):
the right side is bounded, \(b\ge0\), and \(\rho=O(\epsilon)\).

Here are the physical budget estimates, including at the stock boundary.
The exact end demand is
\[
 d'-d=
 \frac{r\{(1-r)[a+(3-2r)d-2\delta r]
              +b[2dr-2-2\delta(1-r)]\}}
      {(1-2r)[(1-r)^2+(1+r)b]},\qquad \delta=k+1/5.
\]
Thus \(d'=d+O(\epsilon)\) by the two product bounds above and
\(|\delta|=O(1/\epsilon)\).
The left trim leaves \((1+b)d-b>0\) because \(b/(1+b)\le7d/110\).
For the right trim write \(I=12b/[(1-r-b)(1-r)]\) and
\(W(d')=84d'/(110-14d')\), the stock available before the final
two solos. At \(r=0\), \(I=12b/(1-b)\le W(d)\) with equality
at \(\bar b\). On \(b\le\bar b/2\) there is a fixed strict margin
since \(d\to d_0>0\). On \(b\ge\bar b/2\) the numerator of the
displayed rational expression divided by \(r\) (braces alone) is at
least a constant times \(|\delta|\) for all large indices, as
\(\delta\to-\infty\) and \(b\) is bounded below. Thus
\(d'-d\ge C|\delta|r\). On a fixed neighborhood of \(d_0\),
\(W'\) is bounded below by a positive constant, whereas
\(I-12b/(1-b)=O(r)\) uniformly. Hence \(I\le W(d')\)
throughout, including at zero hazard. The right trim is proper,
with erased endpoints positive: its normalized successor \(d'\)
is near \(d_0\), and its right-row stock \(s'=I/6\) satisfies
\(s'\le W(d')/6=14d'/(110-14d')\), so
\((1+s')d'-s'>0\). Both final solo probabilities are proper and
positive. All prescribed passive-2 values are nonnegative as before.

At \(b=0\) the physical surplus is the negative node's. At an endpoint
\(r=0\) the normalized passive transfer is the identity and \(d'=d\),
so the physical surplus equals that of the preceding positive node.
This proves the conclusion whenever \(\xi\le0\), including equality.

Take a subsequence with \(\xi>0\). It can tend to zero arbitrarily fast.
At \(b=\bar b\) the exact root satisfies
\[
 r(r+\bar b-\rho)=\epsilon^2\xi\bar b,\qquad
 r=(1+o(1))\epsilon^2\xi.
\]
In the demand formula only the term \(-2\delta b(1-r)\) in the braces
contributes after division by \(\epsilon\xi\). The passive coefficients
give \(A=O(r),B=1+O(r)\), since \(\bar b\) stays bounded. Therefore
the endpoint surplus less the positive node's surplus, divided by
\(\epsilon\xi\), tends to
\[
 2A_0\Delta\lim\frac{\bar b}{1+\bar b}
       =2A_0\Delta\frac{7d_0}{110}.
\]
This comparison computes the change relative to adding no date at the
positive node. Its error is \(o(\epsilon\xi)\) even when \(\xi\to0\).

### A larger displacement at the preceding positive node

Close the same positive node by the decaying core pair with
\(0\le X\le7\xi\epsilon^2\). With \(B_d=55/7-d\),
\(Y_0=d/B_d\), the preceding formulas give exactly
\[
 Y-Y_0=X\frac{d+162/35+(d-K)Y_0}{B_d+(K-d)X}.
\]
Here \(K\epsilon\to\Delta/5\) and \(\xi\) stays bounded.
Consequently \(Y-Y_0=O(\epsilon\xi)\) uniformly and at the endpoint
\((Y-Y_0)/(\epsilon\xi)\to-(7/5)\Delta\lim(Y_0/B_d)\).
The two solo probabilities stay proper and positive. The quiet guard
of 3 needs checking also when the two paths touch in the limit.
At \(X=0\) let \(x_n^0\) be the core-0 hazard. Its largest value is
\(x_0^0=d/(110/7-d)\), so
\[
 d(1+x_0^0)-x_0^0=u_c x_0^0.
\]
At \(n\ge1\) one has \(x_n^0\le x_1^0\), with a fixed strict
gap from \(x_0^0\), since \(d\to d_0>0\). Thus
\(d(1+x_n^0)-x_n^0-u_cx_n^0\) is bounded below by a strictly
positive constant there. Uniformly in all indices,
\(x_n-x_n^0=O(\epsilon\xi)\), \(0\le y_n\le7\xi\epsilon^2/4\),
\(v=O(1/\epsilon)\), and \(K=O(1/\epsilon)\).
At every arm date,
\[
 Q_n\le (u_c-\xi/8)x_n+O(\epsilon\xi),\qquad
 Z_n=d(1+x_n^0)-x_n^0+O(\epsilon\xi).
\]
At \(n=0\) the saving \(\xi x_0^0/8\) exceeds the error for large
indices. At \(n\ge1\) the fixed gap suffices. This proves the guard
uniformly for arbitrarily small positive \(\xi\).

The partial derivative in \(Y\) of \(S_nV_X-T_X\) at \((0,Y_0)\)
is exactly \(-(T'(d)-cS_n)B_d^2/(55/7)\). Indeed at \(X=0\)
the function is \(S_ncd-T(d)\), and \(dY_0/dd=(55/7)/B_d^2\).
The direct partial derivative in \(X\) is bounded on this compact
region since the functions \(V_X,T_X\) expressed in \(X,Y\) have no
price coefficients. Thus the arm endpoint displacement from the same
positive node, divided by \(\epsilon\xi\), tends to
\[
  A_0\Delta\frac{49d_0}{275}.
\]
It is strictly below the endpoint of the partial date since
\(\Delta<0\) and \(49/275>14/110\). For every sufficiently late table,
if the arm reaches zero it supplies the original return. Otherwise its
endpoint remains positive, whence the partial date endpoint also has
positive surplus despite having begun at the negative node. Continuity
gives a physical crossing in either case. The same original clocks,
two rival anchors, truncation and signed-level argument above apply.
This excludes even the previously required equality at a subcritical
finite negative scale. The case where the limiting initial slope
vanishes, \( -(k+1/5)\rho\to37/340\), remains a distinct question
because \(d_0\) need not stay positive there.

## Floating the first date at a finite curvature-to-price ratio

Let \(m=-k-1/5\to\infty\), let \(\lambda=L/m\) stay in a compact
subinterval of \((0,\infty)\), and suppose \(s=m\rho\to0\) and
\(\liminf u>0\). Every sufficiently late game has an original uniform
payoff under the same three fixed rows and arbitrary seven remaining
entries. Suppose otherwise. The [positive joining-price
bound](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#uniform-positive-joining-price-bound-across-upward-small-roots)
ensures \(u\) is bounded on the failing subsequence, since
\(L\rho=\lambda s\to0\).

### The number of diagonal dates

Write \(D=md\), \(R=mr\).
At a full node, use the positive solution of
\(\lambda R(R-s)=D\) followed by the update
\[
 D_{i+1}^{0}=(D_i^{0}+aR_i^0+2(R_i^0)^2)/H(R_i^0/m),\qquad
 H(r)=(1-r)(1-2r),\quad D_0^0=0.
\]
Thus \(R_0^0=s\). The first nonblank node has positive passive surplus
for large indices, because its surplus times \(m/s\) tends to
\(2-(68/55)a>0\). Some node of bounded scaled demand has negative
surplus. To see this, the head surplus there times \(m\) is at most
\(2\sum R_i^0-(68/55)D_j^0\) by the exact prefix receipts and
\(T(d)\ge(15/11)d\). The sum of the hazards with \(R_i^0<1\) is bounded
by a fixed constant: divide their total demand increments by \(a\);
at the last such step \(D_i^0=\lambda R_i^0(R_i^0-s)\) is bounded
and its successor stays bounded. All later increments exceed
\((a+2)R_i^0\). Since \(2/(a+2)<68/55\), a first node above a
sufficiently large fixed demand has negative surplus. The node is
reached in finitely many steps, and its overshoot is bounded since
the previous full root was bounded in scaled units.

Choose adjacent positive and negative nodes of lengths \(n,n+1\).
An exact nodal zero already solves the game. Then
\(n=O(1+\log\log(1/s))\). Indeed \(D_1^0\ge as\) and
\(D_{i+1}^0\ge c_1\sqrt{D_i^0}\) with
\(c_1=a/\sqrt{\sup\lambda}>0\). Dividing by \(c_1^2\) shows repeated
square roots reach any sufficiently small fixed threshold in the stated
number of steps. From that threshold to the fixed upper bound the
increments have a positive lower bound. In particular \(s3^{n+1}\to0\).

### A continuous path between those exact nodes

Float the first physical pulse through \(0\le R_0\le s\). Use native
core-1 target \(6b_0\), where the scaled excess stock is
\[
 B_0=mb_0=\frac{\lambda R_0(s-R_0)}{u+\lambda R_0}.
\]
This makes the actual erased forced offer at \((r_0+b_0,2r_0,0,r_0)\)
zero, as required by the final solo 3. Uniformly
\(0\le B_0\le C sR_0\). The first date has no left trim.
Its successor core stock, divided by six, is
\(s'_0=2b_0/[(1-r_0-b_0)(1-r_0)]\). Its successor erased value is
\[
 Z=\frac{a r_0+2m r_0^2-(1-2m r_0)b_0}
          {(1-r_0-b_0)(1-2r_0)}.
\]
Therefore the first normalized demand \(D_1=m(Z+s'_0)/(1+s'_0)\)
lies between \(aR_0/2\) and \((a+o(1))R_0\) uniformly, with zero
at \(R_0=0\). This uses \(s\to0\) and \(B_0=O(sR_0)\).

Append \(n\) more dates in physical order. At date \(i=1,\ldots,n\)
use excess stock \(b_i=3^i b_0\) and the ordinary normalized
partial-date tie
\[
 \lambda R_i(R_i+B_i-s)=D_i-(u+1-D_i/m)B_i,\qquad B_i=mb_i.
\]
Insert the left solo-0 trim between the previous successor stock
and \(b_i\). Every \(B_i=o(R_0)\) uniformly, where the bound is a
factor times \(R_0\) also at zero. The root is the unique positive
one when \(R_0>0\), as verified below. At \(R_0=0\) take the positive
root also at the first demand zero, namely \(s\). This choice is
continuous on each fixed table since \(s>0\).

Here are uniform bounds on all intermediate demands. When \(D_i\) is
bounded and at least \(aR_0/2\), the right-hand side of the tie is
positive for \(R_0>0\) and \(0<R_i\le R_{\rm full}(D_i)\); the last
bound uses \(u+1-D_i/m>0\). The same weak comparisons use the stated
positive full root at \(R_0=0\). The exact normalized-demand formula
of the preceding section, with \(\delta=-m\), yields uniformly on
these bounded scaled stocks and hazards
\[
 D_{i+1}-D_i=R_i[a+2R_i+2B_i+O(1/m)].
\]
In particular the lower demand bound propagates. To justify boundedness
without assuming a fixed number of dates, choose a sufficiently small
fixed \(\eta>0\). While \(D_i^0\le\eta\), inductively
\(D_i\le2D_i^0\); this holds at \(i=1\) by the first pulse bound.
Indeed \(R_{\rm full}(2y)\le\sqrt2 R_{\rm full}(y)\) for \(y\ge0\),
so in this range \(R_i\le\sqrt2 R_i^0=O(\sqrt\eta+s)\). In the
last display its incremental upper bound is
\(\sqrt2 R_i^0[a+O(\sqrt\eta)+o(1)]\le2aR_i^0\) after first choosing
\(\eta\) small, then the table sufficiently late. Thus the factor of
two bound holds at the successor. Only a bounded number of full nodes
remain after the first \(D_i^0>\eta\). Iterating the same upper-root
bound and increment estimate a bounded number of times gives a
common finite demand bound on them too. This proves all assertions
used in constructing this family.

The preceding successor stock on each row is \((2+o(1))b_{i-1}\),
so the proposed next trim fits, including at zero. Both erased
endpoints of each left trim are nonnegative since
\(B_i=o(R_0)\) and \(D_i\ge aR_0/2\). Write \(d=D_{n+1}/m>0\)
for final normalized demand. Closing with the moving target requires
\[
 \tau=\frac{3[(1+b_0)d-b_0]}{55-7d-27b_0(1-d)},\qquad
 W=14\tau+6b_0(1-9\tau).
\]
Indeed the two closing solos take probabilities \(4\tau\) and
\(5\tau/(1-4\tau)\); just before them the values are
\((0,W,0,16\tau)\) for target
\((0,6b_0,25\tau/(1-9\tau),0)\). The normalized erased value
\((16\tau+W/6)/(1+W/6)=d\) is exactly the displayed equation.
Here \(d=O(1/m)\), all excess and successor stocks are \(o(d)\)
uniformly, and \(\tau/d\to3/55\). When \(R_0=0\) the stocks are zero
and at least one full nonblank date gives positive final demand.
Consequently the terminal solo-0 trim from the last successor stock
to \(W/6\) is proper, its erased endpoints are positive, and the two
final solo probabilities are proper and positive. On a joint date
2's nonnegative passive receipt is \(2r_i+b_i\) and its forced offer
is its negative; all its terminal and intermediate passive values
are nonnegative.

The passive surplus against the displayed moving target is continuous
throughout this physical path. At \(R_0=0\) every \(b_i\) is zero,
the first row is blank, and there are exactly \(n\) full dates before
the canonical closing. At \(R_0=s\) the excess stocks are again all
zero, and now the word has \(n+1\) full dates. Their opposite signs
give an exact crossing in each sufficiently late fixed table. The target
at the crossing is fixed before the accuracy; subdivision, geometric
rival absorption and the full deadline comparison again establish the
original uniform conclusion.

### Oversizing a first date with a strictly negative joining price

Under the same finite-ratio, small-scaled-root hypotheses, the conclusion
also holds if \(\limsup u<0\). Along a hypothetical failing subsequence
\(u\) stays bounded by the [oversized-pulse
bound](CODEX_PRICE_SIMPLEX__AN_UNBOUNDED_NEGATIVE_PASSIVE_CONE_ON_WITNESS_EIGHT.md#a-shorter-oversized-pulse).
Instead of adjacent nodes choose two canonical nodes of lengths \(n,n+K\)
whose surpluses multiplied by \(m\) have fixed positive and negative
margins. The first can be taken at the first \(D_n^0\ge\eta\) for a
sufficiently small fixed \(\eta>0\). Before it all \(R_i^0\le C\sqrt\eta+o(1)\),
the overshoot is bounded, and \(D_n^0\le[a+O(\sqrt\eta)+o(1)]\sum R_i^0\)
by the increment formula. The full prefix survivals are \(1-O(1/m)\)
by \(\sum R_i^0\le D_n^0/a\). Thus the positive surplus times \(m\)
is at least \([2/(a+O(\sqrt\eta))-68/55-o(1)]D_n^0\), giving the
claimed margin with small \(\eta\). The first node above a sufficiently
large fixed demand gives the negative margin by the earlier sum bound.
There are at most a fixed number of steps \(K\) between the two, and
we may pass to a subsequence where \(K\ge1\) is constant.

Oversize the first scaled hazard through \(s\le R_0\le R_K^0\), and
append \(n-1\) partial dates. Here \(R_K^0=O_K(s^{2^{-K}})\), by
successive use of the full root and update at the first \(K\) small
dates. The first moving-target formula still gives
\[
 B_0=\frac{\lambda R_0(R_0-s)}{-u-\lambda R_0}\ge0,
 \qquad B_i=3^i B_0\le\omega_m R_0\quad (i<n),\quad \omega_m\to0.
\]
The negative denominator in the original tie changes sign in the
displayed rearrangement; \(-u-\lambda R_0\) is uniformly positive.
Indeed \(\omega_m\) can be taken to be \(C3^n R_K^0\), which tends
to zero by the logarithmic length bound. On this path \(D_1=(a+o(1))R_0\).
All physical stocks and positive roots exist just as above. For clarity,
the comparison bounding the path now uses the shifted full demands
\(D_{K+i}^0\), since \(D_1\le(1+o(1))D_{K+1}^0\). When \(D_i\)
is bounded and \(D_i\ge aR_0/2\), the corrected quadratic has negative
constant term. It gives a bounded positive root by first using
\(\lambda R_i(R_i-s)\le D_i+C B_i\).
Reinserting bounded \(R_i\) gives
\[
 R_i=R_{\rm full}(D_i)[1+O(\omega_m)]
\]
uniformly: the full-demand argument changes by
\(-(u+1-D_i/m+\lambda R_i) B_i=O(\omega_m D_i)\), and
\(D R_{\rm full}'(D)/R_{\rm full}(D)=(R_{\rm full}-s)/(2R_{\rm full}-s)\le1/2\).
The demand-increment formula and the factor-of-two induction therefore
give \(D_i\le2D_{K+i}^0\) during the small-demand portion and bounded
demand afterward. All required stocks remain \(o(D_i)\) in scaled
units. Thus the two trims, the moving target and the positive terminal
solo anchors remain feasible.

At the left endpoint all excess stocks vanish, giving exactly the
robust positive node. At the far endpoint compare with the canonical
negative node. Its initial normalized demand ratio
\(D_1/D_{K+1}^0\to1\), since \(D_K^0=\lambda R_K^0(R_K^0-s)=o(R_K^0)\).
This relative approximation persists through the possibly increasing
number of dates. In fact let
\(F(D)=[D+aR+2R^2]/H(R/m)\) for the positive full root at \(D>0\).
On a sufficiently small fixed demand interval
\[
 \frac{D F'(D)}{F(D)}\le \frac12+O(\sqrt{D}+s+R/m)<\frac34.
\]
To check this, the numerator's logarithmic elasticity is at most
\((D+aR/2+2R^2)/(D+aR+2R^2)\); use \(D/R=\lambda(R-s)\).
The denominator adds \(O(R/m)\). The perturbed root and incremental
formula give \(D_{i+1}/F(D_i)=1+O(\omega_m+1/m)\) at all bounded
demands, since \(F(D_i)\ge D_i+aR_{\rm full}(D_i)\). Thus throughout a
small-demand prefix the absolute logarithmic ratio to the shifted full
demand is at most three quarters of its previous value plus
\(O(\omega_m+1/m)\). The factor-of-two bound ensures the entire
interval between the arguments stays in the small-demand range until
the reference demand reaches half its upper threshold. Only a bounded
number of later steps remain, at demands bounded above and away from
zero; their full maps have uniformly bounded logarithmic derivatives.
It follows that all shifted demand and hazard ratios tend uniformly to
one at this endpoint.

The scaled payoff comparison also survives. The \(K\) omitted initial
full hazards have sum \(o(1)\), the new first hazard is \(R_K^0\),
and all the subsequent scaled hazards compare with their shifted full
counterparts within a uniform relative \(o(1)\). Their common total
is bounded by the demand increments. All normalized prefix survival
products are therefore \(1+O(1/m)\), since a partial date has
\(B=1+O(r)\) uniformly at small stocks in the earlier notation
\(A+B V'\). Each passive constant is \(2R_i[1+O(b_i)]\) in scaled
units. On the first floating date the unnormalized passive constant
is \(2R_0+B_0\) and passing to its successor's normalized stock costs
\(O(B_0)=o(1)\). At the end the normalized passive value is
\((W/6)/(1+W/6)\), by the solo-0 identity and zero passive-2 value
before the terminal solos. It equals \(cd+O(b_0)\), and the target
equals \(T(d)+O(b_0)\) by the closing formulas. Hence the final scaled
surplus agrees with the robust negative node up to \(o(1)\).
The continuous floating word crosses zero. This proves the additional
strictly negative-price conclusion. In particular any surviving sequence
with finite positive curvature-to-price ratio and \(m\rho\to0\) must
have \(u\to0\).

There is also a lower bound \(\liminf L/m\ge94/5\) on this residual
finite-ratio branch, regardless of the other seven higher entries.
In fact take a failing sequence with \(u\to0\) and extract
\(\lambda\to\lambda_0<94/5\). Here \(v=(-\lambda s-u)/2\to0\).
Use the independent [quiet pair return](CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE.md#the-exact-two-player-arm-with-a-variable-passive-price).
Its terminal core coordinates satisfy
\(q=X/Y>68/41\) and \(4s_{\rm solo}+Y-6X/5+KXY=0\) with
\(s_{\rm solo}=6(2Y-X)/7\). Consequently
\[
 (m+14/5)X=(275-162q)/7<37/41.
\]
On every pair date the ratio \(y/x>34/41\) and \(my<mX/4<37/164\).
The true erased advantage divided by \(x\) is
\[
 u+1+(v-18/5)y/x+(L/2+3K)y.
\]
Its uniform upper limit is at most
\(1-(18/5)(34/41)+(\lambda_0/2-3/5)_+(37/164)<0\).
The equality threshold in this last expression is exactly \(94/5\).
Thus every date obeys the guard, and the two terminal solo anchors of
the cited construction finish the original return. The strictly positive
and negative price arguments together therefore cover all finite-ratio
sequences with \(m\rho\to0\) and \(\limsup L/m<94/5\).

## Repairing early arm dates at a finite negative critical scale

Suppose \(m\to\infty\), \(L/m^2\to\Lambda\in(0,\infty)\) and
\(m\rho\to s_c=37/340\). Set \(t=L/m\). The [independent critical
reduction](CODEX_PRICE_SIMPLEX__JOINING_THE_LAST_ARM_DATE_AT_THE_CRITICAL_W8_SCALE.md#at-most-nine-positive-dates-before-a-finite-negative-scale-critical-crossing)
reduces any failure subsequence to bounded \(u\) and
\(t(s_c-m\rho)\), with the first negative canonical surplus at a
fixed index \(j\in\{2,\ldots,10\}\) after extraction. This section
excludes \(j\le9\). Write \(d\) for the erased demand after the \(j\)
full dates. Then \(md\to D=jk_0\), \(k_0=(55/34)s_c\), and the
negative canonical surplus is \(O(1/L)\). The canonical closing pair
arm with zero core-0 stock has terminal normalized core-1 stock
\(Y_0=d/(55/7-d)\). Its largest hazard of player 0, multiplied by
\(m\), tends to \(B_j=7js_c/68<s_c\). This strict inequality permits
the erased owner to join each offending date with a small positive hazard.

### Two continuous changes of the terminal arm

Start the backwards preparation from the target on player 2 and prepend
the usual solos 3 and 2 to obtain normalized core stocks \(X,Y\),
erased value \(4s_{\rm solo}\), and passive-2 value zero, with the
previous formulas for \(s_{\rm solo},p\). There are two legs in the
construction, in both of which \(Y\) will be chosen to match demand.

1. Take \(X=0\) and a parameter \(0\le w\le1\). Prepend a diffuse
   solo 0 to leave core-1 stock \(wY\), using aggregate probability
   \((1-w)Y/(1+Y)\). Core-0 stock stays zero. Both observer values
   follow their actual solo transfer, and their normalized values
   \((Z+b)/(1+b),(U+b)/(1+b)\) are preserved.
2. Leave out that solo, take \(w=1\), and vary \(X\) from zero to
   \(H/L\), with \(H\) a sufficiently large fixed constant chosen
   below. The two legs coincide at \(w=1,X=0\).

On either leg prepend arm dates backwards from these values. Given the
normalized successor core stocks \(A',B'\) and erased successor \(Z'\),
for a prospective hazard \(r\) set
\[
 a=\tfrac34 A'(1-2r-a/3)(1-r),\quad
 b=\tfrac12 B'(1-r-b)(1-r),\quad x=r+b,\quad y=2r+a/3 .
\]
The equations determining \(a,b\) are linear and give nonnegative
stocks as long as \(r\) is small. Define
\[
 Z=x-6y/5-mxy+(1-x)(1-y)Z',\quad
 N=ux+(v+Lx/2)y-Z.
\]
If \(N(0)\le0\) use \(r=0\). Otherwise use the first positive root
of \(N(r)=0\). This is the literal erased Wait comparison at a pure
Wait date and the literal indifference at a mixed date. The retained
cores have their required ties, and 2's passive receipt is
\(2r+b+a\ge0\) against its negative immediate offer.

Here are details establishing these choices uniformly while also
matching the initial erased demand. Work on the interval
\(|m(Y-Y_0)|\le\eta\) with sufficiently small fixed \(\eta>0\).
The terminal core-1 stock bounds every such stock by geometric decay
in backwards order (factor at most \(1/2\)); the core-0 factor is
at most \(3/4\). Our strict \(B_j<s_c\) allows \(\eta\) such
that every \(mx\le s_c-c_0\) for some \(c_0>0\) whenever
\(r=O(1/L)\) at these dates. The erased child is \(O(1/m)\) at
any fixed finite number of such dates. On any fixed interval
\(0\le r\le H'/L\),
\[
 N_r=t(mx-m\rho)+O(1)+o(t)\le -c_0t/2.
\]
Indeed \(a_r=O(A')\), \(b_r=O(B')\), \(y_r=2+O(A')\),
\(x_r=1+O(B')\), \(Ly=O(1)\), and the differentiated Wait transfer
is bounded since \(mx=O(1),my=o(1)\). In \(N(0)\), \(v+Lx/2<0\)
for all large indices, so its positive part is bounded by
\((|u|+1)x+O(1/m)\). Thus a sufficiently large finite \(H'\)
contains the required root whenever it is positive. The selected
hazard is continuous, including at \(N(0)=0\), by strict decrease.

Only a bounded number of dates requires any such repair, uniformly in
both legs. To see this, first treat a fixed number \(N_0\) of dates
by the preceding finite recursion. Each selected hazard is
\(O_{N_0,H}(1/L)\); all these states differ by \(O_{N_0,H}(1/L)\)
from the ordinary arm with the same terminal data. Indeed the core
changes gain bounded factors, and the derivative of the actual Wait
transfer on these small stocks is bounded because \(m(x+y)=O(1)\).
After these dates prepend the ordinary infinite \(01\) tail. Its
entrance demand is within \(O_{N_0,H}(1/L)\) of the ordinary entrance
demand: the latter tail is the rational arm formula in its final
stocks and observers, whose first derivatives are bounded here
(\(mA',mB'=O(1)\)). For \(X=0\) the ordinary entrance demand is
exactly \((55/7)Y/(1+Y)\), independent of the intermediate solo
trim. For \(X\le H/L,w=1\) it differs from this by \(O_H(1/L)\)
by the arm formula. Consequently the actual entrance demand
\(d_{\rm in}\ge D/(2m)\) for small \(\eta\) and large indices.
On this ordinary tail the exact formula gives
\(Z_l\ge d_{\rm in}-x_l\), since \(K<0\). Its offer
\(Q_l\le ux_l\), since the joining coefficient is negative.
Choose \(N_0\) first so large that after \(N_0\) halvings the
bound \((1+|u|)mx_l<D/4\) holds. These estimates then verify the
guard on every remaining date. The choice of \(N_0\) uses only the
bounded scaled terminal stock, \(D\), and the bound on \(u\), so the
constants in the finite-repair approximation can be taken afterward.

The resulting demand is continuously and strictly increasing in \(Y\)
on the above interval for all large indices. We include the derivative
check because the guard can change between the two cases in the
recursion. On each fixed finite choice of active repairs, the derivative
of each selected nonzero \(r\) with respect to terminal \(Y\) is
\(O_{N_0,H}(1/t)\). Inductively the successor derivatives of \(B'\)
and \(Z'\) are bounded, and the derivative of \(A'\) is
\(O_{N_0,H}(1/L)\): terminal \(X\) is fixed and the sole dependence
of the core-0 recursion on terminal \(Y\) comes through \(r\), with
coefficient \(O(A')\). At fixed \(r\), differentiating the advantage
thus costs \(O(1)\) (use \(Ly=O(1)\) and \(t/L=1/m\)), whereas
\(|N_r|\ge c_0t/2\). Compared with the ordinary arm using \(r=0\),
the derivatives of \(a,b,Z\) change by \(o(1)\): the derivative of
the passive transfer in the states changes by \(O(m/L)=o(1)\),
and multiplying its bounded \(r\)-derivative by \(O(1/t)\) gives
\(o(1)\). This induction applies also to the closed entrance formula
on the remaining ordinary tail; its second derivatives are \(O(m)\)
and its arguments change by \(O(1/L)\). The ordinary full entrance
derivative tends to \(55/7\), uniformly on both legs. The piecewise
formulas therefore have derivative bounded below by a positive constant
in \(Y\). At a switching point the two branches take the same value;
equivalently, on this finite piecewise-semialgebraic construction the
same derivative bound gives strict increase across the entire interval.
The \(O(1/L)\) demand comparison at its two endpoints brackets \(d\).
Thus a unique continuous \(Y=Y_0+O(1/L)\) gives \(d_{\rm in}=d\)
throughout the two legs.

### The surplus crosses

At \(w=0,X=0\) the terminal diffuse solo 0 exhausts the core-1
stock and the arm is blank. The surplus is exactly that of the
negative node. At \(X=H/L\) every repair vanishes for all large
indices if \(H\) was chosen sufficiently large. To verify this test
the ordinary arm first at its exact demand solution. For each of its
first \(N_0\) reverse dates the joining coefficient
\(v+Lx/2\le-c_0t/4\), and \(Ly_l\ge c_l H\) with \(c_l>0\) by the
explicit geometric hazard. The remaining terms in \(m(Q_l-Z_l)\)
have bounded upper limits independent of fixed \(H\): one has
\(m(Y-Y_0)=o(1)\), \(mKx_ly_l=o(1)\), \(mZ_l=D-mx_l+o(1)\).
Since \(mt=L\), choosing \(H\) large makes all these first
guards strictly favorable. The ordinary-tail estimate handles later
dates with the same \(N_0\), chosen independently of \(H\).
Uniqueness of the demand solution identifies this ordinary arm with
the repaired one at that endpoint.

Its surplus gain multiplied by \(L\) tends to
\(H(37/275)(1-7j/170)>0\), by direct differentiation of the ordinary
arm at \(md\to jk_0\) as in the [critical index
calculation](CODEX_PRICE_SIMPLEX__JOINING_THE_LAST_ARM_DATE_AT_THE_CRITICAL_W8_SCALE.md#the-first-nine-possible-crossings).
Choose the fixed \(H\) also large enough to exceed the bounded
absolute value of the negative node's surplus multiplied by \(L\).
Continuity then yields an exact zero. All prices remain the actual
prices on every date. The closing solos are positive of order \(1/m\)
at each fixed table, and the other solo endpoints used on the first
leg are nonnegative. The truncation and two-anchor argument therefore
gives the original uniform conclusion. This leaves only the crossing
from node 9 to node 10 at this particular critical scale.
