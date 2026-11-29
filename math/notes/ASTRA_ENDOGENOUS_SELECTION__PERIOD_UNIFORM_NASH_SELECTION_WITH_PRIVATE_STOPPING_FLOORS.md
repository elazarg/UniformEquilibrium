# Nash selection with date-dependent stopping floors at unbounded periods

Under the four-player residual singleton conditions, there is a dichotomy
uniform in the number of dates in a period and in the distribution of the
floors across owners and dates. For sufficiently small total floor per
period, the constrained Nash correspondence always contains a branch with
total hazard of order the floor and a fixed positive unrestricted regret.
Any sequence of constrained Nash arrays on the other branch, with floors
tending to zero, gives an original uniform-equilibrium payoff. In particular
the exposure scale separating the two branches is independent of the period.
This reduces the selection question for this construction to the production
of any one equilibrium above the small branch. It leaves every one of the
21 whole classes open. The argument is ordinary mathematics, unreviewed.

## The game and its scale gap

Center each player's nonempty first-exit rewards at its own singleton
level. Call the resulting table $Z$ and its singleton matrix $G$.
Assume that the only complementary solution to $z\ge0$, $Gz\ge0$,
$z_i(Gz)_i=0$ is zero, that the local degree of
$z\mapsto\min(z,Gz)$ at zero is nonzero, and that each column has a
negative entry. For the positive conclusion assume also a weak blocker in
each row. These are necessary conditions on the [21-class
frontier](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
All other rewards are arbitrary. Fix a period $N\ge1$. At each phase $a$,
owner $i$ must use a stopping probability at least $\ell_i^a\ge0$.
Put $e=\sum_{i,a}\ell_i^a$; below, $e>0$. One realization checks a fresh
independent private compulsory-stop draw at each date, in addition to
voluntary stopping. Players have no advance information about future
compulsory draws. A constrained deviation may be nonperiodic.

For a periodic product array $q$ of prescribed hazards put
$z_i=\sum_a q_i^a$ and $L=\sum_i z_i$. There are $C,c,e_0>0$, depending
only on the table, such that for every period, every allocation with
$e<e_0$, and every phasewise Bellman Nash array,
$$
 L\le Ce\qquad\text{or}\qquad L\ge c.
$$
At least one array on the first branch exists for every such allocation.
Its full native regret after releasing the floors is bounded below by a
positive constant depending only on $G$, after reducing $e_0$ for the
fixed table. These selected arrays give genuine constrained equilibria
against arbitrary deviations respecting the floors.

To check the estimates define $S^a$ and $H_i^a$ to be prescribed and
deleted one-date survival. Let $B=1-\prod_a S^a$. At phase $a$, write
$E_i^a$ for the unconditional contribution from first exits at that date,
$P_i^a$ for the passive contribution conditional on the owner waiting,
and $Q_i^a$ for the expected reward conditional on the owner quitting.
Both $E$ and $P$ count a blank as zero. Let $D_i^{a+1}$ be the sum of the
next tour's $E$ values, each multiplied by the prescribed survival up to
that phase within the tour starting at $a+1$. Subscripts on phases wrap
around. The polynomial
$$
 F_i^a=B(P_i^a-Q_i^a)+H_i^a D_i^{a+1}
$$
is $B$ times the one-step Wait advantage over Quit. Bellman Nash means
that $F_i^a$ is nonnegative at the lower floor, zero above the floor and
below one, and nonpositive at one. Only distinct lower and upper bounds
occur here. For $L\le1/2$ one has
$$
 |F_i^a-(Gz)_i|\le K L^2
$$
with the same $K$ at every period. Indeed each one-date $P,Q$ is
$O(\sum_j q_j^a)$ since its own singleton is zero, and $B\le L$. Replacing
$E_i^a$ by $(Gq^a)_i$ costs at most a table constant times
$(\sum_j q_j^a)^2$ by the two-or-more-stops bound and the loss from the
singleton probabilities. The sum of these squares is at most $L^2$.
Every survival factor in the tour differs from one by at most $L$,
and $\sum_a |E_i^a|=O(L)$. This proves the claimed uniform remainder.

Let $d_i=\sum_a\ell_i^a$. At a Nash array of small exposure every row has
$(Gz)_i\ge-KL^2$; if $z_i>d_i$, some phase gives
$|(Gz)_i|\le KL^2$. Thus
$\|\min(z,Gz)\|_\infty\le e+KL^2$. By homogeneity and compactness of
the unit simplex there is $b>0$ with
$\|\min(z,Gz)\|_\infty\ge bL$ there and on its cone. For
$L\le c<\min(1/2,b/(2K))$ this gives $L\le 2e/b$.

## Degree in the space of all phase hazards

The same inequality holds while interpolating $F_i^a$ and $(Gz)_i$, and
while scaling all floors between zero and their assigned values. Use the
componentwise minimum of $q_i^a-\ell_i^a$ and the interpolated field on
the ambient open ball $\sum_{ia}|q_i^a|<c$. Every zero is nonnegative
and has inactive upper bound. Hence for $2e/b<c$ all these maps are
nonzero on the boundary, regardless of dimension. At the zero-floor
linear endpoint the local degree equals the four-dimensional singleton
degree. In detail first scale $Gz$ to $Gy$, $y=z/N$, by positive
factors, then add $s(q^a-y)$ to each phase field for $0\le s\le1$.
At $s=0$ complementarity sums to that of $z$. At $s>0$ the quiet phase
of a nonconstant row having a zero would require $(Gy)_i\ge sy_i$,
whereas a positive maximal phase would require $(Gy)_i<0$. In a fully
positive row equality at all phases gives equal hazards by subtraction.
Thus only zero solves the homotopy. Finally the minimum residual equals
$q^a-\max(0,y-Gy)$. In mean and difference coordinates it is the
four-dimensional residual on the mean, times the identity on the
differences. This proves the degree identity, also established for the
fixed-period blank in the [period index
note](ASTRA_PERIOD_INDEX__THE_BLANK_HAS_THE_SINGLETON_INDEX_AT_EVERY_FIXED_PERIOD.md).
Nonzero degree now supplies the claimed small-exposure array.

To verify its released regret, let $e\to0$ with arbitrary periods and
allocations and extract $z/L\to x$ on the unit simplex. The field signs
give $Gx\ge0$. A negative entry in every column excludes singleton
support, uniformly by compactness. Every owner therefore faces geometric
rival absorption per tour and every constrained deviation does too.
The Bellman inequalities telescope to full constrained optimality.
The prescribed payoff tends to $g_i=(Gx)_i$: the one-tour receipt is
$(Gz)_i+O(L^2)$ and $B=L+O(L^2)$. The Never offer tends to
$g_i/(1-x_i)$ by the identical deleted-tour expansion. Quitting
immediately pays $O(L)$. At every possible $x$, at least one
$x_i g_i>0$ by homogeneous complementarity. The maximum of
$g_i x_i/(1-x_i)$ has a positive minimum on the compact feasible
simplex section $Gx\ge0$, which proves the floor on unrestricted regret.
Positive rival absorption also makes original signed row shifts exact.
The [constant-rate deadline construction](ASTRA_SUPPORT_REVIEW__SMALL_GEOMETRIC_DEADLINES_HAVE_A_BAD_EQUILIBRIUM_BRANCH.md)
allows a personally known deadline for its stationary policies. The
unannounced date-specific floor above is a different information model.

## An equilibrium above the small branch suffices

Suppose a sequence of phasewise Bellman Nash arrays has $e\to0$ and
$L\ge c$. If two owners' tour exposures are uniformly bounded below by
$u>0$ after extraction, each possible deviator faces rival survival per
tour at most $\exp(-u)$. Implement any unrestricted deviation subject
to the floors by additionally stopping on an independent compulsory
draw. Until joint absorption, the chance that this changes the path is
at most $e/(1-\exp(-u))$, by summing over tours and using the union
bound within each. Thus every true deviation earns at most
$2M e/(1-\exp(-u))$ more than its constrained version, for a native
payoff bound $M$. Constrained optimality follows by Bellman iteration
and the same rival survival bound. All players already face finite
rivals in the indefinitely repeated calendar.

In the remaining case pass to a subsequence with one owner $k$ of
exposure at least $c/4$, and total rival exposure $v\to0$. Outsiders
still face uniform geometric rival absorption, so their original
native debts tend to zero by the preceding deviation coupling. Choose
integers $J\to\infty$ with $Jv\to0$ and retain the first $J$ tours.
On the following date let $k$ quit surely; on a later block of $J$
dates let one of its weak blockers $j$ quit at an independent uniformly
chosen time if it survived, and force the remaining clocks to quit still
later. All four clocks are individually finite. For each outsider, all
coupled prescriptions and pure offers change by at most
$2M\exp(-Jc/4)$, since $k$ is one of its rivals. For $k$, the chance
of any rival stopping during these tours is at most $Jv$. Outside that
event its prescription pays zero. A deadline before the block earns
zero, a deadline during the block can gain only on the one possible
tie (with probability at most $1/J$) or receive the blocker's
nonpositive passive singleton, and later deadlines including Never
receive the latter. Thus its full native debt tends to zero as well.
Original row shifts add constants to every prescription and unilateral
offer on the completed clocks. Compact payoff selection now gives a
fixed original uniform-equilibrium payoff by
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).

Consequently a counterexample would force $L\le Ce$ for **every** such
phasewise Nash array, uniformly over arbitrary choices of growing periods
and allocations at all sufficiently small $e$. The proof constructs
only a small-branch selection from the singleton degree. Whether the
same physical games force any large-branch selection on even one whole
surviving singleton sign class remains unresolved.

## A single uncontrolled owner in every small W12 equilibrium

Use the [hard W12
labeling](ASTRA_PRODUCT_STRATEGY__TWO_OWNERS_AND_A_COMMON_RIVAL_IN_W12.md)
$$
G=\begin{pmatrix}
0&-a&-b&c_0\\
-d&0&E&-f\\
-g&h&0&i\\
-j&k&l&0
\end{pmatrix},
$$
with positive letters and $G^{-1}e_2$ strictly negative. Put all the
floors on owner 2, in any distribution over the period. On the small
branch, at **every** sufficiently small $e$ and independently of period,
owner 1 waits at every date, owner 2 uses exactly its prescribed floor
at every date, and owners 0 and 3 each have positive voluntary exposure.
After release the only positive debt is owner 2's. Its limiting size,
uniformly over the complete small-branch equilibrium correspondence, is
$$
 \frac{bi/c_0-gl/j}{s(s-1)},\qquad s=1+l/j+b/c_0.
$$
In particular under failure of original UE these assertions hold for
**every phasewise Nash equilibrium** at all sufficiently small prices.

Indeed every subsequential limit $x=\lim z/e$ satisfies
$x\ge e_2$, $Gx\ge0$ and $(x_m-(e_2)_m)(Gx)_m=0$. If $(Gx)_2=0$,
ordinary homogeneous complementarity would force $x=0$. Thus
$(Gx)_2>0$ and $x_2=1$. Row 0 forces $x_3>0$, and then equality in
row 3 forces $x_0>0$. If $x_1>0$ all three other rows are equalities,
so $x=(Gx)_2G^{-1}e_2$ would be strictly negative. The same
contradiction excludes zero slack at row 1 even when $x_1=0$.
The two active equalities give $x=(l/j,0,1,b/c_0)$, independently of
any phase allocations. The quantity $bi/c_0-gl/j$ is its strictly
positive row-2 slack.

Uniform convergence follows by the subsequence argument, including
under rotation of the period. The uniform field expansion then forces
$F_1^a,F_2^a>0$ at every phase, giving the exact quiet and compulsory
actions. In fact $z_0=(l/j)e+O(e^2)$ and
$z_3=(b/c_0)e+O(e^2)$, by applying the two active equalities at one
date of each voluntary owner. Removing owner 2's requirement leaves the
other owners' full incentive comparisons intact. Its unrestricted cap
is attained by Never for all sufficiently small $e$. To see this
directly, the rotated deleted-tour expansion makes its Never payoff at
every phase uniformly close to $(bi/c_0-gl/j)/(s-1)>0$. Its immediate
Quit offer is uniformly $O(e)$. A pure deadline can only change the
Never return on reaching that deadline, where it substitutes this lower
immediate offer for the remaining Never payoff. Its prescribed payoff
tends to $(bi/c_0-gl/j)/s$. Their difference is the asserted limit.
An active owner always faces a finite rival. This calculation applies
also to the original signed payoff after the row shift.

Thus the small branch across **all selectable tempos** leaves two
voluntary strategic owners against one prescribed private clock on this
full singleton family. It cannot repay the owner's gain from refusing
that clock. The unresolved whole-class question for this particular
construction is the existence of a sequence outside this two-volunteer
branch at vanishing total floors.

## A privately known final tour and endogenous timing

There is also a slow equilibrium when the constrained player is told its
whole deadline in advance and chooses **any** physical date up to that
deadline. Fix an arbitrary period $N$. Before play, only owner 2 draws a
nonnegative geometric tour number $K$ with
$\Pr(K=m)=(1-\delta)^m\delta$. Its private stopping deadline is the
last date of tour $K$, counting tours from zero. Every other owner plays
the original game. For every sufficiently small $\delta>0$, uniformly
in $N$, there is a Bayesian equilibrium in which 2 stops in its final
tour, on an endogenously selected phase. Owners 0 and 3 play periodic
private hazards and 1 waits. The same positive released debt limit holds.
This statement allows 2's behavioral deviation to depend on the entire
observed value of $K$ from the first date.

For any probability vector $p$ over the $N$ phases, consider the floor
schedule concentrated in row 2 given by
$$
 \ell_2^a(p)=\frac{\delta p_a}{1-\delta\sum_{b<a}p_b}.
$$
Its tour sum is between $\delta$ and $\delta/(1-\delta)$, and the
complete law of an owner using exactly that hazard is the law of
quitting at phase $p$ of the geometric final tour. Write $Y^a(q)$ for
2's native payoff from a pure deadline at phase $a$ of the first tour
against the other owners' hazards $q$. It is the polynomial
$$
 \sum_{b<a}\left(\prod_{u<b}H_2^u\right)P_2^b+
   \left(\prod_{u<a}H_2^u\right)Q_2^a.
$$
One can select a small-branch Nash array and $p$ simultaneously so that
$p$ assigns mass only to maximizing phases for $Y$. Here ordinary
fixed-point degree matters because the correspondence of small Nash
arrays at a supplied $p$ need not have convex values.

Let $\Pi$ be Euclidean projection onto the phase probability simplex.
On the product of the hazard ball $\sum|q_i^a|<c$ and the open Euclidean
ball $\|p\|_2<2$, adjoin to the minimum residual from the degree proof
the residual $p-\Pi(p+Y(q))$. In the hazard equations use floors
$\ell(\Pi p)$ so all maps extend continuously to the ambient closure.
Homotope the projected output in the $p$ residual by straight
interpolation to any fixed probability vector $p^0$. At every joint zero
$p$ belongs to the simplex and is interior to its ambient ball. On the
other boundary the uniform scale-gap estimate applies to the floors at
this $p$. It excludes every zero for $\delta$ sufficiently small,
independently of $N$. At the constant endpoint $p=p^0$ is forced.
There the occurrence of $\Pi p$ in the hazard residual can likewise be
interpolated to $p^0$ without changing any zero. The resulting product
degree is the nonzero singleton degree times one. A zero at the desired
end follows. The projection identity says precisely that $p$ is
supported on maximizers of $Y$.

By the W12 support calculation above, 2 uses exactly these floors, both
0 and 3 act, and 1 waits. Let $H$ be the one-tour survival of 2's
rivals and $W$ its Never offer at the first phase. We have $0<H<1$,
$W$ uniformly bounded below by a positive constant, and
$\max_a|Y^a|=O(\delta)$ uniformly in $N$. The last estimate follows
because the rival exit probability in the first tour is $O(\delta)$,
and the own singleton pays zero. A deadline in tour $m$ at phase $a$
pays exactly
$$
 W+H^m(Y^a-W).
$$
For each phase this strictly increases with the tour number.
Consequently every type $K$ optimizes by waiting for its **last** tour
and choosing any phase maximizing $Y^a$. This proves that the selected
type-dependent clock is a full best response. Other players see the
literal periodic marginal hazard array computed above, so their
Bellman optimality certifies every unrestricted behavioral deviation.
This schedule gives the same released native debt after removing the
deadline and the same comparison at original signed levels: all players
face a finite rival even when testing a replacement.
