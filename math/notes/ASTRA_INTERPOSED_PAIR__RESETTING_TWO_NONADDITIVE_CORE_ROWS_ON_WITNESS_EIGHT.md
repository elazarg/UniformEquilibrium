# Resetting two nonadditive core rows on witness eight

**Ordinary mathematical result, awaiting independent review.** A physical
013 date can pay both core players strictly positive amounts even though
the two core values on either side of its *whole block* vanish in the
limit. This gives a W8 construction with no proportionality identities
on the two core rows, including on the coalitions that actually occur.
The proof below gives a full-dimensional region near a nonstationary
calibration and an exterior theorem at every W8 singleton magnitude. Both
allow unused higher rewards to vary arbitrarily. A further open family
allows a fourth owner to mix when its waiting comparison fails. The entire sign class,
with every higher reward arbitrary, remains open.

Use the four-player independent private stopping model. Each nonempty first
coalition pays the original reward, and perpetual play pays zero. Subtract
the own singleton level in each row on finite exits. All four own levels
are arbitrary signed reals. In native units write the singleton matrix as

$$G=\begin{pmatrix}
0&-a&-c&A\\-b&0&-d&B\\ L&M&0&-k\\e&-f&h&0
\end{pmatrix}$$

with all letters positive. Put $\kappa=A/a$, $\beta=B/b$,
$u=f\kappa-e\beta$ and $s=L\beta+M\kappa-k$.
The [W8 necessity and solo preparation](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)
and the [two-zero preparation](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#the-two-zero-arm-at-arbitrary-singleton-magnitudes)
allow us to assume (N), positive determinant and a strictly positive
inverse column at 2. In particular $u,s>0$.

## A joint date with both core payoffs restored

Write $J_0=Z_0(01)=a v_0$, $J_1=Z_1(01)=b v_1$ and assume $v_0,v_1>0$.
At a date with hazards $(x,y,0,r)$ write $P_i,Q_i,H_i$ for the actual
passive numerator, forced-Quit offer and rival survival. The successor
has values $(0,0,V,D)$. Pick $x(r),y(r)$ by solving

$$P_0(y,r)=Q_0(y,r)=aX(r),\qquad
  P_1(x,r)=Q_1(x,r)=bY(r). \tag{1}$$

These are two separate affine equations in $y$ and $x$. At blank the
coefficients of $Q_i-P_i$ are $a+J_0,b+J_1$ respectively. Thus they
determine unique rational functions in a neighborhood of zero. Below we
use intervals where they extend continuously, $X,Y\ge0$, and all
three hazards belong to $[0,1)$. Write $x_1=x'(0)$, $y_1=y'(0)$,
$X_1=X'(0)$, $Y_1=Y'(0)$. The passive singleton coefficients alone give

$$X_1=\kappa-y_1,\qquad Y_1=\beta-x_1.$$

Immediately *before* each such date in physical order put decreasingly
small paired dates near the beginning of its block. Precisely, starting
from $X_0=X,Y_0=Y$, prepend in construction order the 01 rows

$$b_n= X_n/(1+v_0+X_n),\quad a_n=Y_n/(1+v_1+Y_n),\qquad
 X_{n+1}=v_0 b_n,\quad Y_{n+1}=v_1 a_n.$$

Their hazards are $(a_n,b_n,0,0)$. Both owners are indifferent by their
actual 01 rewards. If either initial coordinate is zero the same identities
hold at zero hazard. Write

$$K_i=\frac{G_{i0}v_1+G_{i1}v_0+Z_i(01)}{1+v_0+v_1},\quad
 N_i=G_{i0}Y+G_{i1}X+K_iXY,\quad B_*=(1+X)(1+Y).$$

The pair summation in the [nonmatching return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#two-solo-blocks-then-a-pair-block-in-reverse-construction-order)
maps a quiet continuation $z$ to $(z+N_i)/B_*$ in the infinite limit.
The survival factors of 0 and 1 over this prefix are $1/(1+Y)$ and
$1/(1+X)$. The first $n$ reverse dates approximate the limit uniformly
on compact parameter sets because $X_n\le (v_0/(1+v_0))^n X$ and
similarly for $Y_n$. All physical profiles below use finite truncations.

Consequently put

$$\bar P_i=(P_i+N_i)/B_*,\quad \bar H_i=H_i/B_*
\quad(i=2,3),\qquad \bar Q_3=(Q_3+N_3)/B_*.$$

The two core values at the start approach zero. The row-2 value becomes
$\bar P_2+\bar H_2V$. The player-3 tie on the joint date itself is precisely
$\bar Q_3=\bar P_3+\bar H_3D$. The assigned value at the beginning
then tends to $\bar Q_3$. In particular

$$\bar P'_2(0)=s,\qquad \bar P'_3(0)=-u. \tag{2}$$

Indeed the pair prefix supplies exactly the missing first-order masses
$Y_1$ of 0 and $X_1$ of 1. These identities require no core triple-payoff
formula. They concern literal probabilities on the constructed dates.

## Multiple roots and the fixed return

Suppose (1) works on $[0,r_*]$ for $0<r_*<1$, with $x(0)=y(0)=0$ and
the stated properness and nonnegative core payoffs. Require for some $m>0$

$$\bar P_3(r)\le-mr,\quad \bar Q_3(r)\ge0,\qquad
 \bar Q_3(r_*)-\bar P_3(r_*)>\bar H_3(r_*)\max(e,h). \tag{3}$$

Require also that $P_2\ge0$, $Q_2\le0$ on the joint date and on
every pair row used above. On the pair prefix require every immediate
offer of 3 to be at most its actual partial-prefix Wait value, starting
with the terminal $Q_3$ of the joint date. These requirements have raw
producers below.

From $Te_2$, $T=kp/(1-p)$, prepend solo 3 of probability $p$, solo 2
until the first of 0,1 has zero value, then that core's solo until its mate
has zero value. The cited two-zero preparation gives $(0,0,V_0(p),D_0(p))$,
$0\le D_0\le\max(e,h)$, with $V_0,D_0=O(p)$ at zero. It proves

$$\lim_{p\downarrow0}\{V_0(p)+(s/u)D_0(p)-kp/(1-p)\}/p>0. \tag{4}$$

The two formulas there cover both orders of exhaustion including equality.
In particular both solo 2 and solo 3 have positive aggregate probability
for each $p>0$. No higher reward occurs in the diffuse preparation.

Even if the equation for $r$ has several folds, (3) supplies a return.
Choose $C>0$ so $\bar Q_3(r)\le Cr$ and put $t=C/(C+m)<1$. For fixed
$N$ use coordinates $(p,r_0,\ldots,r_{N-1})$ in
$[p_L,p_H]\times[0,r_*]^N$, defining continuous recursions

$$D_{j+1}=\min(\bar Q_3(r_j),tD_j),\qquad
 V_{j+1}=\bar P_2(r_j)+\bar H_2(r_j)V_j.$$

Map $r_j$ to the projection onto its interval of
$r_j+\bar P_3(r_j)+\bar H_3(r_j)D_j-\bar Q_3(r_j)$, and $p$ to
the projection of $p+V_N-T$. At any Brouwer fixed point each row has
the actual tie. Indeed the upper face is strictly inward and the lower
face has weakly positive increment equal to $D_j$ at zero.
At such a tie $D_j\ge\bar Q_3(r_j)+m r_j$, hence
$\bar Q_3(r_j)\le tD_j$ and the clipping in $D_{j+1}$ is inactive.
In particular $D_N\le t^N D_0$ and $\sum r_j\le D_0/m$.

Here $V_N$ is bounded by the largest absolute fixed passive row-2
reward (enlarged to bound the preparation), by its probabilistic formula.
Choose $p_H<1$ giving strictly larger $T$. For small $p$, all $V_j=O(p)$
since $V_0=O(p)$, $\bar P_2=O(r)$ and $\sum r_j=O(p)$. Using (2),
Taylor expansion at zero and $1-\bar H_i=O(r)$ gives uniformly at
the row ties

$$u\sum_j r_j=D_0+O(p^2+p t^N),\qquad
 V_N=V_0+s\sum_jr_j+O(p^2).$$

By (4) first choose $p_L>0$ sufficiently small, then $N$ sufficiently
large, to exclude the lower $p$ face. Thus $V_N=T$. This argument
uses the fixed-point equations at the root only and requires no
continuous selection among possible roots.

Take a convergent subsequence of these $p$'s. Its limit $p_*>0$ fixes
the original target $\ell+[kp_* /(1-p_*)]e_2$. For each $N$, truncate
each of its $N$ pair prefixes so its four boundary errors are at most
$1/N^2$. Every intervening pair comparison uses the actual untruncated
successor at its joint date as an annotation. These truncated annotations
therefore have at most $1/N$ total mismatch inside one tour, in addition
to $D_N$ at its period boundary. Subdivide the solos at maximum hazard
$\eta$. A deterministic deadline encounters at most one $O(\eta)$
immediate-offer error there. The two different solo owners ensure
deleted survival per period uniformly below one because $p\in[p_L,p_H]$.
Telescoping the assigned comparisons to every finite deadline or Never
thus bounds the accumulated seam errors by a geometric series. The
prescribed payoff has the same error bound. Every behavioral change is
a mixture of these deadlines and Never along the unique live path.
For a fixed finite word, the same geometric survival gives uniform
convergence of finite-average payoffs over all such changes. Restoration
of each own level is exact at terminal payoffs, including against Never.
This proves the original fixed-target uniform equilibrium under (3) and
the explicit internal comparisons.

## Raw exterior at arbitrary singleton magnitudes

Keep (N) and the two strictly positive $J_i$. Let $T_0=Z_0(03)$ and
$T_1=Z_1(13)$. The joint-date derivatives are

$$y_1=(A-T_0)/(a+J_0),\qquad x_1=(B-T_1)/(b+J_1).$$

Suppose $x_1,y_1,X_1,Y_1>0$ and

$$
 Lx_1+My_1-k>0,\qquad
 x_1+y_1>Y_1/(1+v_1)+X_1/(1+v_0). \tag{5}
$$

Require $Z_2(02),Z_2(12)<0$ and
$Z_2(02)x_1+Z_2(12)y_1+Z_2(23)<0$.
Fix arbitrary values of the remaining higher rewards. Increase the three
row-3 rewards on $03,13,013$ by the same $K$. For every sufficiently
large $K$ the original table has a uniform-equilibrium payoff. Its
threshold only uses the entries involved in (1), in the 01 rows or in
rows 2 and 3 at the joint 013 date. In particular the seven higher entries
involving 2 in each of rows 0, 1 and 3 can be assigned *after* fixing $K$.
The four passive-pair and participating-triple values
$Z_0(13),Z_0(013),Z_1(03),Z_1(013)$ are independently arbitrary,
with their finite values fixed before taking the price sufficiently high.
Condition (5) is feasible at every (N) singleton matrix: choose
$X_1,Y_1$ positive and sufficiently small and recover $T_0,T_1$ by the
displayed formulas. Outside (N) the earlier W8 argument already gives UE.

Indeed take $r_*>0$ sufficiently small using the fixed data before
increasing the price. Formula (1) has proper positive hazards and core
values there by the strict derivatives. Row 2 has strictly positive
passive and strictly negative forced offers on positive joint dates to
first order. On 01 dates its two singleton passive gains are positive,
its two pair joining rewards are negative, and any remaining term is
$O(a_n b_n)$. Thus its required comparisons hold throughout, uniformly
in the pair truncation. From (2), $\bar P_3\le-ur/2$.

To check 3's incentives at all internal dates, let $M_0$ bound its
fixed pre-increase native rewards. Write $g=x+y-xy$. The joint Quit
offer is at least $(K-M_0)g$. The probability of any partial-prefix
pair exit is at most $X+Y$ by the two survival formulas. When $K>M_0$,
all partial Wait values for 3 are therefore at least

$$ (1-X-Y)(K-M_0)g-M_0(X+Y).$$

Choose $r_*$ so $X+Y<1$. Every internal Quit offer is at most
$(K+M_0)(a_n+b_n)$ and
$a_n+b_n\le Y/(1+v_1)+X/(1+v_0)$. By (5), after further shrinking
$r_*$ the difference between the two coefficients of $K$ is bounded
below by a fixed positive multiple of $r$ uniformly on $(0,r_*]$.
The other terms are $O(r)$. Thus every internal guard holds once $K$
is sufficiently large. The limiting Wait value with terminal $Q_3$
is nonnegative by the same bound, giving $\bar Q_3\ge0$. At the now
fixed positive $r_*$ the joint offer grows without bound with $K$,
yielding the strict last inequality of (3). This applies the preceding
construction to actual reward data.

## A bounded-price test away from both zero-core identities

Use the printed W8 singleton matrix with $(a,b,c,d,A,B)=(2,6,5,4,4,6)$
and $(L,M,k,e,f,h)=(1,3,5,1,6/5,4)$. Fix the three retained rows at
their usual additive base with participating factors $-3,-1,-1$,
and for 3 start with passive factor one and participating factor $-2$.
Add $(6,-3,0)$ to its rewards on $03,13,013$. The
[stationary and sure-opening census](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md#an-explicit-point-still-missed-by-these-constructions)
excludes both at the center with unit own levels. The earlier two-zero
return gives UE there.

Now increase each core's three participating entries on the joint pulse
(the pair with its mate, the pair with 3, and 013) by a small common
positive $\epsilon$. On the old zero-passive graph $y=2r,x=r$,
the actual difference $Q_i-P_i$ becomes $\epsilon$ times the probability
of any rival. Its derivative in the mate hazard was $(1+v_i)a$ or
$(1+v_i)b$ and remains positive on $0\le r\le 2/5$. At zero mate
hazard the difference was strictly negative times $r$ and remains so.
The new roots consequently have $0<y<2r,0<x<r$ for $r>0$ and
$X,Y>0$, uniformly $O(\epsilon r)$. Their ratios to $r$ are bounded
below by a positive multiple of $\epsilon$ uniformly, by the positive
lower and upper bounds on the affine coefficient and on the old
probability of any rival divided by $r$.

At the unperturbed center on this interval
$\bar P_3=-7r/5$, $\bar Q_3=(14/5-6r)r\ge2r/5$.
At $r=2/5$ one has $Q_3-P_3=18/25>4H_3=12/25$.
Player 2 has $P_2=2r=-Q_2$ at the joint dates and strictly signed
first-order comparisons on its pair dates. All these strict bounds
persist for small enough fixed positive $\epsilon$ by rational
continuity, dividing by $r$ where appropriate. The internal Wait
values for 3 are at least $(1-X-Y)Q_3-M_0(X+Y)$, whereas its pair
offers are bounded above by $M_0(X+Y)$, with $M_0$ now a fixed bound
on the entries used. Hence all internal guards persist as well.

For fixed sufficiently small $\epsilon>0$, every strict estimate
just used persists on a full neighborhood, with $X/r,Y/r$ bounded
strictly away from zero there. The rational formulas divided by $r$
extend at $r=0$. The pair-row strict signs for 2 follow uniformly from
their negative joining and positive passive singleton coefficients.
The two acting core rows can therefore have independent nonadditive
passive *and* participating rewards at the actual 013 dates. The
twenty-one unused coordinates involving 2 in rows 0, 1 and 3 can be
assigned arbitrary finite values throughout. An immediate deviation
can encounter the changed entries on a solo-2 microdate, where its
finite payoff bound is multiplied by the mesh. No global census of
other admissions on this enlarged family is asserted.

## Allowing a fourth mixer when the waiting comparison fails

On another open family the proof actually needs the fourth hazard in its
own construction. Keep the last centered singleton matrix. Give 0 and 1
their base additive rows, and prescribe the following native payoffs for
2 and 3 using their multilinear Bernoulli offers. The variables
$(x,y,z,r)$ are the hazards of $0,1,2,3$. Fix $K>0$ and $S=1000K$.
Let

$$
\begin{aligned}
P_2&=x+3y-5r,& Q_2&=-P_2+Kxr+S(x-r),\\
P_3&=x-6y/5+4z,& Q_3&=4x-3y/5-3xy.
\end{aligned}
$$

These are literal finite reward tables: evaluate each multiaffine polynomial
on the zero-one rival vectors for its corresponding wait and quit actions.
Every sufficiently large fixed $K$ gives a uniform-equilibrium payoff.
For each such $K$ a small independent perturbation of every entry is
permitted on an open set with *both* core rows nonadditive, as specified
below. Every sufficiently accurate word produced in this proof has a date
where all four mix. Other strategy families on these games are unclassified.

Use $r_* =2/5$, $\delta=1/1000$ and allow $0\le z\le\delta r$.
The core ties at zero successor are now

$$ x=r-2z/3,\qquad y=2r-5z/2.$$

Initially $X=Y=0$; the extra paired rows will enter in the perturbation.
Uniformly for this whole wedge,

$$ P_3=-7r/5+(19/3)z\le-1.39r,\quad Q_3\ge0.39r,\quad
P_2=2r-(49/6)z\ge1.99r.$$

Indeed $Q_3\ge (14/5)r-(7/6)z-6r^2$. On $r=r_*$ one has
$H_3=(1-x)(1-y)(1-z)<0.122$, hence $Q_3-P_3>4H_3$.
At $z=\delta r>0$,

$$Q_2\le -1.99r+(2/5)Kr-(2/3)S\delta r<0.$$

Moreover $Q_2\le-0.99r$ throughout the wedge for $0<r\le1/K$,
using $x\le r$. Thus sufficiently small positive pulses always favor
waiting by player 2, whatever its nonnegative successor value.

In the finite Brouwer cube give every block an extra scalar $t_j\in[0,1]$
and set $z_j=\delta r_jt_j$. Compute the same $D_j,V_j$ in reverse order,
using the actual current four hazards. Map $t_j$ to the projection of

$$t_j+Q_2-P_2-H_2 V_j.$$

This compares player 2's two offers on the physical joint date. At positive
$r_j$ the upper $t_j$ face is strictly inward. At each fixed point,
$z_j>0$ therefore gives indifference, and $z_j=0$ gives optimal waiting.
At $r_j=0$ all hazards vanish and waiting is optimal from $V_j\ge0$.
Every $r_j$ still satisfies its player-3 tie by the same projection;
$\sum r_j\le D_0/m$ and $D_j\le t^jD_0$ with one $t<1$, using (3)
uniformly over the wedge. When $p$ is sufficiently small, every $r_j$
is small, hence $z_j=0$ on every positive row. The earlier small-$p$
expansion and the fixed-return argument now apply verbatim. The passive
recursion used to compute $V_{j+1}$ is exact even when 2 mixes because
it is indifferent there.

There is a fixed positive lower bound for $\max_j z_j$ over these
closed returns as $N\to\infty$, once $K$ is sufficiently large.
First consider the reduced equations with every $z_j=0$ and temporarily
omit the player-2 comparison. These equations are independent of $K$ and
$S$. Both for infinite returns ($V_\infty=T$) and for finite returns of
sufficiently large length ($V_N=T$), (4) and the uniform small-$p$
expansion bound $p$ below by a common positive number. Their starting
$D_0=55p/(15+19p)$ is then bounded below. The first pulse in reverse
order must satisfy $D_0=(Q_3-P_3)/H_3$ where the right side is bounded
above by a fixed multiple of $r_0$ on $[0,2/5]$, since $H_3\ge 3/25$.
Thus $r_0\ge c>0$ independent of $K$. Its second-player advantage is
at least $Kc^2-4(2/5)-1$, using $V_0=7p/(15+19p)\le1$. Fix
$K$ large enough for strict positivity. If the four-player construction
had a sequence $N\to\infty$ with $\max z_j\to0$, take a diagonal
limit of all finite reverse prefixes and $p\in[p_L,p_H]$. It solves
the reduced equations, including $V_\infty=T$: the remaining change in
$V$ after block $j$ is bounded by a constant times $\sum_{n\ge j}r_n
\le D_j/m$, uniformly tending to zero. Since $r_0\ge c$, the first
$t_0$ tends to zero; the fixed-point projection gives player 2 weakly
optimal waiting there at the limit, contradicting the strict advantage.
Because $x,y$ are both bounded below by a positive multiple of $r$,
a substantial fourth hazard gives four substantial hazards on that date.

For each such fixed $K$, increase every core participating reward against
a nonempty rival set in rows 0 and 1 by a common small $\epsilon>0$.
Solve $Q_i=P_i$ in the mate hazard with $r,z$ held fixed, and compute
$X,Y$ from (1). At the old root $Q_i-P_i$ has increased by
$\epsilon(1-H_i)$, between positive constants times $\epsilon r$.
The affine coefficient in the mate hazard is positive and uniformly
bounded above and below on the wedge. Both mate hazards decrease by order
$\epsilon r$, remaining positive. Since the passive rows still equal
their singleton sums, both $X,Y$ lie between positive constants
times $\epsilon r$. Insert the same 01 prefixes. Their corrections
$N_i/B_*$ are $O(\epsilon r)$, uniformly on the wedge. All strictly
signed joint estimates used above persist, with slightly smaller margins,
by choosing $\epsilon$ sufficiently small for the fixed $K,S$.
For player 2 the joint Wait value is at least a positive constant times
$r$ at every block, including when it mixes. Its partial-prefix Wait
values stay above a positive multiple of $r$ because the total rival
pair-exit probability is at most $X+Y=O(\epsilon r)$, and its internal
pair offers are $O_{K,S}(\epsilon r)$. The same comparison protects 3
starting with its positive joint offer. Thus every pair deadline is
protected, including one at a reached 01 tie.

For fixed sufficiently small $\epsilon$ all these inequalities persist
in a full neighborhood of the new table: use coordinates $(r,z/r)$
on the compact rectangle, extend the rational expressions divided by $r$
at zero, and use the uniform lower bounds on $X/r,Y/r$. At small $r$
the actual fourth hazard again vanishes, so (2) and (4) use the actual
perturbed singleton values. The preparation order is strict at this
matrix. Its formulas and the positive gap in (4) persist. The lower
bound on the fourth hazard persists for sufficiently small $\epsilon$
and neighborhoods. Otherwise take tables tending to the original central
one and use the preceding reverse-prefix compactness argument. At this
fixed $K$, all estimates in the choice of $p_L,p_H$, including small
positive $r$ forcing $z=0$, are uniform on the perturbations in question.
The diagonal limit would again give the same forbidden reduced return.
This proves the adaptive four-active and independent nonadditivity
claims with the original behavioral and uniform-horizon quantifiers.

Semantic declarations inspected were
`quittingUniformEquilibriumPayoffConjecture` in [Basic.lean](../../UniformEquilibrium/Quitting/Conjecture/Basic.lean),
`quittingContinuationBestResponseValue_rootThenContinuation_eq_max` in
[TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
No Lean check was run. The remaining question for this construction is
how to handle a negative $X$ or $Y$ on the joint date, where the 01
pair prefix above cannot start.
