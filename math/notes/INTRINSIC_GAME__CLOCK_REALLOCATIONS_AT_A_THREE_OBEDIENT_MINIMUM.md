# Clock reallocations at a three-obedient minimum

Consider a counterexample on the positive matching W9, fix an owner
$h$, and minimize its terminal regret in the compact closure of
profiles on which the other three regrets tend to zero. Denote that
minimum by $m>0$. The target for the argument was to rule out this
minimum. The calculation below gives a finite linear program at every
bounded window of every realizing sequence. It applies even if the
three other players change support from one date to the next or have
tied best replies. It does not prove that W9 gives an improving window.

The strict-drop W9 source in
[the matched minimum law](ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW.md)
allows a choice of price and a sequence with positive mass on a grand
date and three obedient opponents. The stopping-time interpretation used
below is `sSup_range_quittingTerminalPayoff_update_eq_pureTime` in
[BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean).
The classwise target is recorded by `finFourUniformPayoff_iff_strictClasses` in
[FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean).
The calculation is ordinary mathematics without a Lean check.

## Moving the debtor's private date

Take any realizing sequence of independent clocks and a window of
$K$ consecutive physical dates, with $K$ fixed and its position
allowed to vary with the sequence. Fix all rival clocks, the total
*unconditional* probability $p$ that $h$ draws a date in the window,
and its full law off the window. Pass to a subsequence so that $p$
has a positive limit, also written $p$. The debtor can choose a new
conditional law $z$ anywhere in the simplex of probability laws on the $K$ dates in
this window. Write $z^0$ for its original conditional law in the
subsequential limit. There is no requirement that every date be used.

Let $v_i(k)$ be the assigned payoff when $h$ uses the pure date $k$
in the window and everyone else keeps the original clocks. For each
rival $i$, and each tested date $d$ of that rival (including Never),
let $f_i(d,k)$ be the payoff after both pure date replacements. All
these quantities are computed from the original table. Changes to the
actual prescription are exactly $p(z-z^0)\cdot v_i$. Changes to the
tested gain of $i$ are exactly
$p(z-z^0)\cdot(f_i(d,\cdot)-v_i)$. These identities hold on every
approximant using its own data. The full cap of $h$ is unchanged for
every reallocation since its opponents' law is fixed.

For $d$ strictly before the window, all $f_i(d,k)$ agree across
$k$. Thus every such test has the same gain change. For $d$ strictly
after the window, including Never, $f_i(d,k)$ is independent of $d$
for each $k$. On those trials $h$ is sure to have ended play by the
end of the window. Thus all late tests also have the same gain change,
although they can have quite different original gains. The only data
needed from the early and late tests are their respective original
suprema and one vector of differences within each group. Omit the early
group for a window beginning at the first date. This gives at most
$K+2$ groups per rival, independent of the length of the preceding
calendar and of the conditional tail. This includes the potentially
distinct original Never payout for arbitrary signed own singleton levels.

Take joint limits of these finitely many bounded coefficients and
original group gain suprema $s_{ia}\le0$. Choose a further subsequence
if needed. With $w_{ia}$ denoting the limiting gain-change vector in
a group (an additive constant is irrelevant), consider
the following linear program.

```
maximize     (z − z⁰) · v_h
subject to   z ≥ 0,   sum(z) = 1
             s_ia + p (z − z⁰) · w_ia ≤ 0    for all i ≠ h and groups a.
```

Its optimal value at a true constrained minimum is zero. Indeed $z^0$
is feasible. If a fixed feasible $z$ gave a strictly positive
objective, using it on the approximating calendars would preserve
vanishing complete rival regrets, group by group. The debtor's
unchanged cap and improved prescribed payoff would give strictly less
than $m$ in the limit. This uses actual independent private
reallocation and does not require convergence of full physical calendars.

Finite linear programming duality now gives nonnegative weights
$\lambda_{ia}$, supported on the groups with $s_{ia}=0$, and a
constant $c$, such that
$$
  v_h(k)-\sum_{i\ne h,a}\lambda_{ia}w_{ia}(k)\le c
$$
on all window dates, with equality on the support of $z^0$.
The factor $p$ has been absorbed into the weights. Indeed this is the
supporting normal to the finite intersection of the probability simplex
and the displayed half spaces at $z^0$. In particular a profit from
moving mass between two used window dates equals the weighted change of
the *same* initially binding rival tests, simultaneously for every such
pair. One may use at most $K-1$ binding rival tests, since in the
hyperplane of mass-preserving changes all test normals and the normals of
the zero probabilities live in dimension $K-1$. Conic Carathéodory
allows discarding generators. The weights may depend on the window and
on the convergent subsequence. There is no claim of a common bound on
them as $K$ grows.

At a material grand date, each rival's conditional quit test there is
binding globally in the limit because it has positive *unconditional*
clock mass there and its average pure shortfall tends to zero. This
provides actual binding tests in any containing window. It does not
determine their multipliers. On a one-date window mass conservation
leaves no control at all. If a second date is allowed, a single binding
rival test can already prevent the entire proposed profitable move.
The W9 sign comparisons constrain only singleton terms in its full
gain-change coefficients. I do not have a sign argument contradicting
these simultaneous equalities, or a way of ensuring regular multidate
follower adjustments at some window of the chosen global minimum.

## A nonstationary family on which every local word fails to reduce debt

At every W9 magnitude the following table has a neighborhood of the
constant four-hazard profile in which *all* calendars with three
obedient followers have debtor regret exactly one. All dates of all
these calendars have grand and every triple present, and the calendars
may be nonperiodic. A distant sure crossed pair is an equilibrium on
the same table. Hence the example checks precisely what can follow
from local optimality.

Use the printed W9 labels, with mates 03 and 12, and native centered
rewards. Owner 0 is the debtor. Write $G_{ij}$ for a centered singleton.
For each follower $i=1,2,3$, assign zero at every coalition in which
it participates. With odds $x_j=q_j/(1-q_j)$ and rival survival $H_i$,
its passive one-date receipt on nonempty rival exits is $H_i F_i(x)$,
where
$$
 F_i(x)=\sum_{j\ne i}G_{ij}x_j+
 \sum_{j<k,\ j,k\ne i}A^i_{jk}x_jx_k+
 B^i\prod_{j\ne i}x_j .
$$
Here the three pair coefficients and the triple coefficient are the
four freely specified passive higher receipts. The following choices
make the only solutions of $F_1=F_2=F_3=0$ near all odds one the
line $x_0=x_2=x_3=1$, with $x_1$ arbitrary.

For $i=1$ choose the four free coefficients to give $F_1=0$ with
gradient $(1,0,0)$ in the variables $(x_0,x_2,x_3)$ at their all-one
point. This is possible because the four value-and-gradient vectors
for the pair and triple monomials are $(1,e)$ with $e$ their exponent
vectors. Subtract the triple column from each pair column to get the
three distinct negative coordinate vectors in the gradient rows.
For $i=2,3$ write $k$ for the other element of $\{2,3\}$. Choose
$$
 A^i_{0k}=-G_{i0}-G_{ik},\qquad
 A^i_{01}=-G_{i0}-G_{i1}-1,\qquad A^i_{1k}=1,\qquad
 B^i=-G_{i1}-A^i_{01}-A^i_{1k}.
$$
The constant and linear coefficients in $x_1$ both vanish on the
line. At the all-one point $\partial F_i/\partial x_k=1$.
The follower-own derivative vanishes. Thus the minor in variables
$(x_0,x_2,x_3)$ has determinant $-1$. The implicit function theorem
gives uniqueness in an open box around the point, since the displayed
line already solves the equations throughout that box.

The debtor's participating higher receipts are zero except for
$Z_0(023)=-3$ and $Z_0(0123)=-4$. Set the passive pair receipts
$Z_0(23)=3-G_{02}-G_{03}$, $Z_0(13)=1$, $Z_0(12)=0$, and the passive
triple $Z_0(123)=3-G_{01}$. Along the line let $y=q_1$ and
$H=(1-y)/4$. The debtor's original immediate Quit offer equals
$Q=-(1-H)$, and its passive one-date receipt equals $P=1-H$.
Both identities follow by testing $y=0,1$ and affine interpolation.

In any calendar lying in a sufficiently small common box at every date,
each of the three obedient followers must have value zero at every date.
Indeed all dates have positive reach, and the positive conditional
probability of Quit requires its zero offer to attain the cap. Wait
has positive probability as well. Its continuation value at the next
date is zero, so its one-date passive receipt vanishes. Consequently
the three odds equations hold at every date, and the local uniqueness
just proved gives $q_0=q_2=q_3=1/2$. Conversely any sequence on the
line inside this box has perfectly obedient followers: every finite
deadline has value zero and the sure eventual rival absorption makes
Never the limit of these offers.

The debtor's assigned one-date receipt is $(Q+P)/2=0$ and its
prescription absorbs geometrically. Thus its assigned value is zero.
Waiting forever earns exactly one by telescoping $P=1-H$ against
successive rival survivals. Any finite deadline replaces continuation
one by the negative current Quit offer. The full cap is one. These
computations hold for *every* sequence of $y$ in the box. In
particular finite-window modifications of arbitrary lengths inside the
box can preserve the three followers' exact obedience only at this
same debtor regret, even with arbitrary changes to all four hazards
within the window. They apply also to completely nonstationary calendars
remaining in the box. The construction concerns a chosen, potentially
exceptional higher-reward table. The generic stationary exclusions do
not assert uniform regularity of the endpoint values at such a table.

Finally the original sure pair 13 gives terminal equilibrium. Both
members get zero on 13 and strictly negative centered receipts on the
other member's singleton. Outsiders 0 and 2 each receive one by waiting
and zero by joining. Every unilateral deviation still faces a sure
rival, so the comparisons survive arbitrary signed own levels and give
the signed pair target. The failing local search and the equilibrium
therefore coexist at every hard W9 magnitude. What remains missing is
a deduction of an improving reachable direction from **global**
minimality, or a way of reaching a distant equilibrium on arbitrary
higher rewards.
