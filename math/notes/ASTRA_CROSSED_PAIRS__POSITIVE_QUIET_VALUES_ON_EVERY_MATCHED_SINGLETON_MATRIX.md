# Positive quiet-phase payoffs on every matched singleton matrix

In strict W9 each player has exactly one positive foreign singleton, its mate in
a perfect matching, and the other two foreign singletons pay strictly negatively.
At every hard matrix of these signs, either of the other two perfect matchings
gives the following period-two construction. Its four passive rewards at the
opposite scheduled pairs can take arbitrary values, independently, before the
joining bounds are determined. The four scheduled participation rewards can
be negative. The other 24 higher rewards do not enter any comparison. This is
an ordinary mathematical result pending independent review. The case of
unrestricted higher rewards on W9 remains open.

The small-reward result below applies to seven strict singleton classes
and has a second construction using two triple dates. The separate
[review of the prescribed-debt result](../feedback/ASTRA_CROSSED_PAIRS__POSITIVE_QUIET_VALUES_ON_EVERY_MATCHED_SINGLETON_MATRIX__BY_ASTRA_COLUMN_PRESSURE.md)
checks its all-class argument and gives a solved W8 table realizing its
entire conclusion. The two original equilibrium constructions await review.

## The odds are positive in every coordinate

Write $Z_i(T)=r_i(T)-r_i(\{i\})$ for nonempty exits, and
$G_{ij}=Z_i(\{j\})$. Let $f(i)$ denote the true positive mate, $a(i)$ the
partner in a chosen crossed matching, and $k(i)$ the remaining owner.
Abbreviate $a=a(i), f=f(i), k=k(i)$ in row $i$. Fix arbitrary real
$K_i=Z_i(fk)$ and $\Pi_i=Z_i(ia)>G_{ia}$. Put $c_i=\Pi_i-G_{ia}>0$.
Assume $G$ is $R_0$ of nonzero minimum-map degree. This includes the
degree-one hard matrices. For every such choice of data the following system
has a nonempty compact set $D$ of nonzero solutions:
$$
 X\ge0,\quad e=GX-N(X)\ge0,\quad X_i e_i=0,qquad
 N_i(X)=c_iX_a(X_f+X_k+X_fX_k)+
      \Pi_i\frac{X_a^2}{1+X_a}-K_iX_fX_k.
$$
Existence, boundedness and isolation of the zero solution are exactly the
degree argument of the [complementary-odds theorem, Section 2](../exports/TWO_PAIR_JOIN_CAP_UNIFORM_EQUILIBRIUM.md).
Those steps use only $G,c,\Pi,K$. They precede its sign test for quiet
players. The displayed inequalities are closed, so removing the isolated
zero leaves a compact set.

**Every $X\in D$ is strictly positive.** If $X_f=0$, then row $i$ gives
$$
   G_{ik}X_k+
   \left(G_{ia}-\Pi_i\frac{X_a}{1+X_a}\right)X_a
       \ \ge\ c_i X_aX_k .
$$
The first coefficient is negative. For $\Pi_i\ge0$ the parenthesis is
negative by $G_{ia}<0$. For $\Pi_i<0$ it is at most
$G_{ia}-\Pi_i=-c_i<0$. Consequently $X_k=X_a=0$. The sole possible
remaining mover $i$ cannot be alone since any singleton support is excluded
by the complementary-odds theorem. Here one can also check directly at the
crossed recipient $k$: its feasible row has singleton contribution
$G_{ki}X_i<0$ and nonlinear term zero, since its scheduled partner is $f$.
Thus absence of any coordinate is impossible.

In particular all $e_i$ vanish, and every quiet-phase native value
$W_i=c_iX_a$ is strictly positive. These facts hold for **all** four passive
prices, including cases where a term $-K_iX_fX_k$ has arbitrary negative
size. The proof uses the placement of the missing positive supplier to make
precisely this monomial vanish in the relevant row.

## Positive joining allowances and the original equilibrium

For $X\in D$ write $q_i=X_i/(1+X_i)$. Define
$$
 \eta_i=\min_{X\in D}
   \frac{c_iX_a}{q_f+q_k-q_fq_k}>0.
$$
Each minimum is positive by the proved compactness and strict positivity.
The four numbers are determined by the singleton matrix and eight specified
higher rewards; they can be found by a finite real-algebraic optimization.
Suppose that the three native rewards for joining one or both active opponents
at the quiet phase satisfy
$$
 Z_i(if),\ Z_i(ik),\ Z_i(ifk)\ \le\ \eta_i\qquad (i=0,1,2,3).
$$
At a chosen solution $X$, the immediate quiet-phase Quit offer is the
corresponding probability-weighted sum of those three rewards, with zero
on rival survival. It is at most $\eta_i(q_f+q_k-q_fq_k)\le W_i$.
The scheduled-phase value $U_i=\Pi_i q_a$ is both the immediate Quit
offer and the Wait offer with child $W_i$. At the quiet phase the Wait
offer with child $U_i$ equals $W_i$ by $e_i=0$. These are the two
actual phase comparisons. The debt-free profile alternates the scheduled
pairs using these four positive proper hazards, and every owner's rivals
absorb geometrically within successive two-date cycles even after an
arbitrary unilateral replacement. Iterating the comparisons bounds every
deterministic stopping date and Never, hence every behavioral replacement.
This proves terminal Nash. The geometric bound also gives uniform convergence
of finite-average rewards for all those replacements at once. The original
target has initial native values plus the four signed own singleton levels.

The same conclusions hold when the three quiet bounds are replaced by the
exact affine comparison at a solution,
$$
 X_f Z_i(if)+X_k Z_i(ik)+X_fX_k Z_i(ifk)
       \le c_iX_a(1+X_f)(1+X_k).
$$
At fixed $G$, compact variations of $(\Pi,K)$ inside the strict $c_i>0$
domain have a common strictly positive lower bound on the four allowances.
For boundedness uniformly over such variations use the same contradiction
sequence as in the compactness argument of the cited theorem, extracting
convergent parameters first. To check isolation at zero uniformly, normalize
any candidate sequence $X\to0$ by its total mass. Its nonlinear term divided
by that mass tends to zero uniformly on the compact parameter set, giving a
nonzero homogeneous complementarity solution for $G$. Hence solutions over
these variations lie in one compact set disjoint from coordinate faces.

In particular **at each fixed strict W9 singleton matrix all sufficiently
small higher rewards of either sign give an original uniform-equilibrium
payoff**. When the needed $R_0$ and degree-one conditions hold, choose a
compact box about $\Pi=K=0$ still satisfying $c_i>0$ and use the uniform
allowances just proved. The 24 unconsulted rewards may in fact have arbitrary
size. If the matrix fails a necessary singleton condition, the earlier
singleton reduction already gives existence on every completion. The older
[positive-inverse construction](../exports/POSITIVE_INVERSE_AND_ASYMMETRIC_PAIR_UNIFORM_EQUILIBRIUM.md)
allows positive outsider premiums under its bounds $\Pi_i\ge0$ and upper
bounds on $K_i$. The original complementary-odds result allows negative
$\Pi_i$ and arbitrary $K_i$ with nonpositive quiet joining rewards. Here
the positivity of every root permits sign-indefinite scheduled rewards,
arbitrary passive prices and strictly positive quiet allowances simultaneously.

## Seven strict sign classes near the zero higher table

The neighborhood of zero higher rewards in fact extends beyond W9.
Suppose merely that $G$ is strict and has a perfect matching $a$ such that
$G_{i,a(i)}<0$ for every owner. The two opposite owners are denoted $e,f$ in
this argument. At $\Pi=K=0$ all $N_i$ are nonnegative. No nonzero root is
supported on a scheduled pair since, in each active row, feasibility would
require the negative partner singleton times its positive odds to be
nonnegative. A support consisting of two owners from opposite pairs would
force both cross singleton comparisons to vanish, against strictness. The
single-owner case is excluded by $R_0$ as in the source theorem.

On a putative triple let $i$ act alone in its scheduled pair, let
$j=a(i)$ be absent and let $e,f$ form the other scheduled pair.
Set $t=X_i/(1+X_i)$. The two opposite active equations give
$$
     X_e=t G_{fi}/(-G_{fe}),\qquad X_f=t G_{ei}/(-G_{ef}).
$$
The active $i$ equation is $G_{ie}X_e+G_{if}X_f=0$. Thus the nonnegative
vector $z$ with $z_i=1,z_j=0,z_e=X_e/t,z_f=X_f/t$ has $Gz=0$ on
these three active rows. Its omitted row satisfies
$$
     (Gz)_j=(GX)_j/t-G_{ji}(X_i/t-1)>0
$$
by $GX\ge N\ge0$, $G_{ji}<0$ and $X_i/t>1$. This is a nonzero
homogeneous complementarity solution, contradicting $R_0$. No principal
minor genericity is used.

Every nonzero root at the zero higher table is therefore strictly positive.
For all sufficiently small $\Pi,K$, the same compactness and uniform
isolation argument forces every nonzero root to stay in a compact subset
of the strictly positive orthant. Null limits and coordinate-boundary
limits would be the two cases already excluded. The strictly positive
allowances and the original period-two proof consequently apply, with
the same 24 unconsulted entries free. In particular all sufficiently small
higher rewards with arbitrary signs give original equilibrium at each
fixed strict singleton matrix admitting a mutually negative perfect
matching. As before, use the earlier matrix exit if $R_0$ or degree one
fails. Among the 21 witness arrays the qualifying numbers are
**2, 4, 7, 9, 10, 14, 20**. In their published order the programmed pairs
can be $01,23$ in all these cases except 10, which uses $02,13$.
Witness 9 permits either. These signs can be checked by reading the four
corresponding entries in each of the three pair partitions of each
[witness array](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).
The W4 triple-support restriction in the earlier
[two-period relaxation](CODEX_CENSUS_AUDIT__TWO_PERIOD_RELAXATION_AND_A_ONE_ENTRANT_SURE_BOUNDARY.md)
already isolates the two opposite positive donors at a triple root. The
rescaling to $z$ excludes **all** such roots at the zero center.

## A calibration outside the two opposite-pair bounds

Take positive mates $01,23$ with comparison 3, and all crossed comparisons
$-1$. Use the scheduled pairs $02,13$ and own singleton levels one. In each
row set $\Pi_i=-1/2$, $K_i=1/4$, and give the three nonscheduled joining
entries $if,ik,ifk$ the common native value $1/2$. Set other higher entries
to zero initially. Finally assign
$$
 Z_0(012)=Z_1(013)=1,\quad Z_1(123)=-2,\quad Z_0(123)=1,
 \quad Z_1(I)=Z_2(I)=Z_3(I)=1.
$$
These seven overrides concern unconsulted entries. The four odds $X_i=1$
give $GX=\mathbf1$, whereas $N_i=(1/2)3-1/4-1/4=1$. At the quiet date
waiting pays $1/2$ and joining pays $3/8$ in every row. The scheduled phase
pays $-1/4$ natively. Starting with $02$ therefore gives the original uniform
target $(3/4,3/2,3/4,3/2)$.

Every singleton is invaded by its scheduled partner. A true-mate pair loses
a member to its better singleton. Each scheduled pair is invaded for $1/2$
against $1/4$. Of the other crossed pairs, $03$ is invaded by 1 and $12$
by 0. At $123$, player 1 withdraws to $23$, receiving zero instead of $-2$.
At every other triple its missing player gains by joining. Player 0 withdraws
from the grand coalition; perpetual waiting loses to an own singleton. These
are strict comparisons, including the unilateral incumbent comparison when a
rival already quits.

The proportional opposite-pair criterion requires one number $\lambda_i\ge-1$
with $Z_i(iT)\le-\lambda_i Z_i(T)$ on all three nonempty opposing subsets,
as well as $c_i\ge0$. On $02,13$ the two opposing singleton entries have
opposite signs and both joins pay $1/2$, ruling out such a number. On the
alternative crossed pairing $03,12$, row 0 has passive reward zero on $12$
and receives one for joining. On $01,23$ the scheduled reward $1/2$ falls
below the partner singleton 3. The positive-inverse producer requires
nonnegative scheduled rewards, so it also fails on $02,13$. On $03,12$ its
upper bound $\kappa_0$ on the joining triple is less than one: its
$c_0=3/2$, and each of the two inverse-column ratio maxima is at least one
since this matrix has equal inverse row sums. This verifies separation from
those particular explicit tests under every pair partition. A mixed
stationary equilibrium or another sufficient theorem could still apply.
[Proportional opposite-pair criterion](../revisit/ALL_PROPORTIONAL_ADDITIVE_FOUR_PLAYER_UNIFORM_EQUILIBRIUM.md)

The finite-opponent normalization and terminal selection used in interpreting
the target are recorded by
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
The singleton-orbit endpoint is `finFourUniformPayoff_iff_strictClasses`
([FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)).
No Lean commands were run.

An arbitrary table may pay a quiet player enough to join both active
opponents. With $G,\Pi,K$ held fixed, $D$ is compact and the two positive
opponents' simultaneous quitting probability is bounded below on $D$.
Raising just the triple participation price in that quiet row therefore
defeats every root on this pair of dates. The three-player opening this
creates must be played or avoided by a different calendar to extend the
class result.

## Arbitrarily prescribed sequences of debt rays at sure dates

This section applies to an arbitrary putative counterexample in **any of
the 21 strict classes**. Let $n\ge1$ be any period, and prescribe $w_i^a>0$
independently at each phase $a$ and for every owner. Then there is an
$n$-periodic array of independent private hazards with a sure quitter at
**every** phase and strictly positive hazards for **all four** owners at
every phase. From each phase every owner's optimal reply is Never. Its
four unrestricted regrets are $\alpha_a w_i^a$ for some $\alpha_a>0$.
The continuation for the withdrawal of a sole sure player is the actual
next phase of this one array. Arbitrary independent choices of one-date
solutions need not have that property.

Work in native units at four-finite profiles. Let $g>0$ be a lower bound
on their maximum regret, supplied by hypothetical original failure since
every unilateral replacement faces eventual rival absorption. Let $M>0$
bound the absolute native rewards. The necessary matrix conditions are
$R_0$, nonzero minimum-map degree and a hostile foreign singleton in every
row and column, by the [strict singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
At a strictly positive periodic array $q$, let $A_i^a$ be the true
always-Wait offer against the rivals starting at phase $a$ and $Q_i^a$ the
immediate Quit offer. Both are continuous there by the geometric formula.
Write $T_i^a=q_i^a(A_i^a-Q_i^a)$. For fixed $\delta>0$ consider the
equations on the open cube with an auxiliary scale $\lambda>0$:
$$
 T_i^a=\lambda(1-\max_j q_j^a+\delta) w_i^a.                 \tag{1}
$$
At each solution every $A_i^a>Q_i^a$. Iterating the Wait recursions
therefore verifies that $A_i^a$ is the full behavioral cap at every phase.

For small $\lambda$ the total local degree of (1) near zero is nonzero.
Here are details. Set $z_i=\sum_a q_i^a,L=\sum_i z_i,x=z/L$.
As $L\to0$, on a compact subset with all $x_i<1$ the uniform expansion is
$$
 A_i^a=(Gx)_i/(1-x_i)+O(L),\qquad Q_i^a=O(L).
$$
The one-tour numerator for always waiting is $(Gz)_i+O(L^2)$, independently
of the starting phase, and the rival absorption denominator is
$L-z_i+O(L^2)$. The bound follows by summing double-quit probabilities and
accounting for earlier rival exits within the tour. When only a specified
$x_i$ stays away from one this expansion still holds in that row.

At any sequence of positive solutions with $L\to0$, no limiting $x$
can be concentrated on one owner $h$: a hostile recipient $i$ would have
$A_i^a\to G_{ih}<0$ while $Q_i^a\to0$. At all other limits the
expansion and (1) imply $Gx\ge0$. Since $x\ne0$, $R_0$ gives some
$i$ with $x_i(Gx)_i>0$. For that $i$ some phase has $q_i^a\ge z_i/n$.
Using (1) there bounds $L/\lambda$ above. Bounded monetary offers and the
strictly positive target on every phase give positive lower bounds on
every $q_i^a/\lambda$. These sequential bounds hold uniformly for all
sufficiently small solutions with the fixed $\delta,n,w$.

In the coordinates $y=q/\lambda$ the limiting equations have left side
$y_i^a(Gx)_i/(1-x_i)$, where $x$ is the normalized vector of the four
row sums of $y$, and target $(1+\delta)w_i^a$. To calculate their
degree near positive solutions, parameterize $y$ by its total mass $B$,
the vector $x$, and its four within-row phase distributions. The phase
distributions propagate identically to the output. On the projective
polytope $P=\{x\in\Delta:Gx\ge0\}$ the two nonnegative vectors
$$
       h(x)=\min(x,Gx),\qquad
       k_i(x)=x_i(Gx)_i/(1-x_i)
$$
have the same zero coordinates. The denominators are bounded from zero by
the hostile-column condition and compactness. The vectors always have a
positive coordinate by $R_0$. The nonzero local degree of $h$ implies that
some solution of $h(y)=v$ exists for positive $v$; all such solutions
satisfy $y,Gy\gg0$, so $P$ has a full-dimensional relative interior in
the simplex. Each boundary point has an active inequality $x_i=0$ or
$(Gx)_i=0$. Normalize the segment from $h(x)$ to $k(x)$ by its positive
coordinate sum. Its boundary image misses every interior target throughout.
The projectivization of $h$ has the nonzero ordinary local degree, up to
coordinate orientation: all preimages of a small positive target lie in
the open cone over the interior of $P$, and its radial factor sends $B$ to
$B\sum_i h_i(x)$ with strictly positive slope. The same projective degree
therefore holds for $k$. Its radial factor is again strictly increasing in
$B$, and the within-row phase coordinates are identities. All roots for
the fixed strictly positive target stay in a compact subset of the interior
of this coordinate chart. Uniform convergence on an isolating bounded
neighborhood containing them transfers the nonzero degree to
$q=\lambda y$.

There can be no competing nonzero limit along $\lambda\downarrow0$
on this putative counterexample. If at least two owners retain a positive
hazard in the period, every rival system absorbs geometrically in the
limit. Its values $A_i^a$ satisfy $A_i^a\ge Q_i^a$, with equality when
$q_i^a>0$. The array is then an original exact terminal equilibrium.
If only $h$ survives, every other $i$ has $A_i^a\to G_{ih}$ at every
phase and $Q_i^a\to q_h^a Z_i(ih)$. Choosing any phase with $q_h^a>0$
gives a single stationary $h$ hazard obeyed by all other owners.
After finitely many periods make $h$ sure at the cutoff, then use a
diffuse hostile rival to punish refusal of $h$; this gives the original
uniform payoff as in the [solo-clock completion](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md).
Thus the small-root localization accounts for the entire degree. The
same compactness argument for $y$ excludes additional small roots outside
the local degree neighborhood.

If no solution meets an upper cube face at any positive $\lambda$, degree
is constant for all $\lambda$ starting at a sufficiently small positive
one. On any compact positive interval of scales, every solution has all
$q_i^a\ge\lambda\delta w_i^a/(2M)>0$. Hence one uses an ordinary smaller
closed lower bound inside the cube in the homotopy, where the offers are
continuous. For $\lambda>2M/(\delta\min w_i^a)$ there is no solution,
contradicting nonzero degree. This proves that (1) has a positive solution
with a sure quitter at some phase $a$.

At that phase joint survival is zero, and root regret in row $i$ is
exactly $T_i^a$. Indeed the Wait option realizes the cap, and the only
possible residual debt from following both the prescribed action and a
subsequent prescribed tail has weight equal to joint survival. This
argument includes a sole sure owner whose replacement could see the next
phase. Thus $\lambda\delta\ge g/\max_{i,b}w_i^b$. At every phase $b$,
boundedness of $T_i^b$ now gives
$$
  1-\max_j q_j^b\le
     \frac{2M\delta\max_{i,a}w_i^a}{g\min_{i,a}w_i^a},\qquad
  q_i^b\ge \frac{g\min_{j,a}w_j^a}{2M\max_{j,a}w_j^a}.
$$
Take a subsequence as $\delta\downarrow0$. All limits have positive rival
absorption at every phase. The actual rival-only continuation values,
full caps and phase comparison equations pass to this single limit.
All dates are sure and their phase regrets are on the requested rays, as
claimed. The scalar $\alpha_a$ need not coincide between phases.

The [one-date price-degree test](ASTRA_COLUMN_PRESSURE__INDIFFERENT_RIVALS_AT_A_SURE_OPENING.md)
and the [local period index](ASTRA_PERIOD_INDEX__THE_BLANK_HAS_THE_SINGLETON_INDEX_AT_EVERY_FIXED_PERIOD.md)
are related. The proof above concerns conditional losses on a single
physical array. A sum of one-date losses at unattained later dates is
not an original unilateral gain. There are solved tables realizing every
word at every period with a uniform positive lower bound on the largest
debt. The [all-class calibration](ASTRA_COLUMN_PRESSURE__INDIFFERENT_RIVALS_AT_A_SURE_OPENING.md)
and the [stationary-free example](../feedback/ASTRA_CROSSED_PAIRS__POSITIVE_QUIET_VALUES_ON_EVERY_MATCHED_SINGLETON_MATRIX__BY_ASTRA_COLUMN_PRESSURE.md#a-stationary-free-example-with-every-period-and-a-uniform-sure-date-gap)
give solved cases with different available equilibria. A class proof
needs information that further distinguishes the
actual counterexample from these arrays.

### The stationary and sure-opening exclusions already force every word

The implication can be strengthened without assuming failure of uniform
equilibrium. Suppose the original upper punishment values satisfy
$\mu_i\le s_i$, there is no sustainable sure opening, and the stationary
minimum map has degree one on the padded hazard cube. The last condition
holds, for example, when the singleton minimum map is $R_0$ of degree one
and the ordinary stationary complementarity equations have no nonzero
root. The conclusion about every prescribed positive periodic word follows
solely from these assumptions, even when a nonstationary exact equilibrium
exists. The needed [full periodic-cube degree identity](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#32-why-the-degree-on-a-full-periodic-hazard-cube-adds-no-stationary-test)
already establishes the corresponding result for words specifying a single
exploiting owner at each date.

Write $D_i=1-\prod_a H_i^a$, where $H_i^a$ is the probability of rival
survival, and $S_a$ for joint survival on that date. The polynomial residual
$B_i^a$ equals $D_i(A_i^a-Q_i^a)$ at $D_i>0$ and is defined continuously
on the whole cube by the one-tour formula. By the degree identity the
$n$-phase map $\min(q,B)$ on the padded cube has degree one. For fixed
$0<\delta<1$ smooth each minimum to
$$
 \tfrac12\left(q_i^a+B_i^a-
 \sqrt{(q_i^a-B_i^a)^2+
 4\lambda(\delta+S_a)(D_i+\delta)w_i^a}\right).
$$
Compute physical probabilities at the nonnegative part of $q$ on the
padded cube. At $\lambda=0$ this is the original minimum. For positive
$\lambda$ each zero has positive hazards and positive residuals, with
$$
 q_i^a B_i^a=\lambda(\delta+S_a)(D_i+\delta)w_i^a.
$$
No solution is possible for sufficiently large $\lambda$ by boundedness.
Hence some positive solution meets an upper face; it has a sure date and
$A_i^a\ge Q_i^a$ on every date. The actual Never values are full caps.

There is a table-dependent $c>0$ bounding the second-largest hazard
away from zero at any such sure date, independently of the period. Otherwise
a sequence of these rows converges to a solitary sure owner $h$. Each
other owner faces a sure rival, so $A_i^a=P_i^a\ge Q_i^a$ implies in the
limit $G_{ih}\ge Z_i(ih)$. The pure opening $h$ with an approximate
original punishment for its refusal would be sustainable since
$\mu_h\le s_h$. Thus $D_i\ge c$ for all owners, as one date in
the period gives each owner rival absorption at least $c$.

The displayed degree reference also shows that at every sure head the
maximum one-date regret against the continuation $\mu$ is at least a
fixed $g_*>0$, by absence of a sustainable sure opening and compactness.
Against a sure rival the native continuation offer is exactly $P_i^a$.
A uniquely sure owner is prescribed to Quit and its actual Wait offer is
at least $P_i^a+H_i^a(\mu_i-s_i)$, as its next cap is at least
$\mu_i-s_i$. Consequently at the sure date $g_*\le
\max_i q_i^a(A_i^a-Q_i^a)$. At that date the priced equation now gives
$$
 \lambda\delta\ge
 \frac{g_*}{(1+\delta/c)\max_{i,a} w_i^a}.
$$
At the other dates the same equation and bounded offers force
$S_a=O(\delta)$ and bound every hazard positively below for the fixed
word. On a convergent subsequence as $\delta\to0$, every date is sure,
all four hazards are positive, and the factors $1+\delta/D_i$ tend
uniformly to one. The true debt vector at each phase is on its requested
ray. In particular no further existence test on the surviving original
tables can follow from the collection of these rays alone.

## Two triple dates with independently chosen passive exits

There is a different original construction on the same seven strict
classes. Let two core owners form a set $C$, with remaining owners $e,f$.
Write $L=\{e,f\}$ and suppose
$$
 B=-G_{CC}^{-1}G_{CL}>0,\qquad
 M=G_{LL}+G_{LC}B,\qquad M_{ee},M_{ff}<0<M_{ef},M_{fe},
 \quad \det M<0 .
$$
On the unresolved branch of each of the seven sign classes there exists
such a core, with the magnitude-independent conclusion following from the
[reciprocal core calculation](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior).

Alternate dates $C+e$ and $C+f$. For a core recipient, only the
nonsingleton rewards on coalitions contained in one of these two triples
are used. First set those entries to zero. The eight core rewards on
coalitions containing both leaves are entirely free. Write $b^j=B_{\cdot j}$
and give the core players odds $b^j s_j$ at date $C+j$, with odds $s_j$
for the active leaf $j$. Each core member then has native value zero
at both dates, its Quit offer zero, and its Wait offer zero since the two
other players' weighted singleton contributions cancel.

Initially set the three active-leaf joining rewards in each row to zero,
namely $Z_j(j+c),Z_j(j+d),Z_j(j+c+d)$ for $C=\{c,d\}$. At its active
date the required next-date native value of $j$ is
$$
      W_j(s)=-M_{jj}s-K_j b_c^j b_d^j s^2,\qquad K_j=Z_j(cd).
$$
Allow arbitrary $K_e,K_f\le0$. Then $W_j$ increases strictly from zero
to infinity. At the other date $C+k$ the quiet leaf $j$ sees passive
native offer $P_j^k(t)$ at $s_k=t$, with child value zero at $C+j$.
This smooth bounded function has $P_j^k(0)=0$, derivative
$M_{jk}>0$ at zero, and uses three further higher rewards
$Z_j(ck),Z_j(dk),Z_j(cdk)$ besides $K_j$. All six of these further
passive rewards are arbitrary, independently.

Define $H_j(t)=W_j^{-1}(\max(0,P_j^k(t)))$. Each function is continuous
and bounded, and $H_e\circ H_f$ has right derivative
$M_{ef}M_{fe}/(M_{ee}M_{ff})>1$ at zero. The intermediate value theorem
gives $s_e>0$ with $H_e(H_f(s_e))=s_e$. Necessarily $s_f=H_f(s_e)>0$.
Thus $W_j(s_j)=P_j^k(s_k)>0$ in each quiet row. All positive fixed
solutions form a nonempty compact set away from the axes, by boundedness
and the strict derivative at zero. Any upper bound on the four remaining
quiet joining rewards $Z_j(jk),Z_j(jck),Z_j(jdk),Z_j(jcdk)$ strictly
below the minimum of the two quiet values over these solutions gives strictly
obedient quiet dates. Those four rewards in each row may be arbitrarily
negative. The six scheduled mixing comparisons are equalities and every
owner faces geometric rival absorption. This proves an original uniform
equilibrium for all signed own singleton levels.

The conclusion persists under sufficiently small independent changes of all
consulted rewards about each such table with strict quiet guards. Here are
the degree details, including possibly multiple scalar roots. Choose
$0<u<v$ so that $H_e(H_f(s))-s$ is positive at $u$ and negative at $v$
and all positive roots lie in $(u,v)$. On the six odds variables, use
as equations the following scheduled indifferences. At each date assign
each of its three active players the immediate Quit offer. At the quiet
date assign the inactive player its one-step Wait offer using its active-date
Quit offer as child. Set each active player's Wait offer equal to its
assigned value. Multiply active equations by the reciprocals of their
strictly positive rival-survival probabilities. At the center the four
core equations are linear in the core odds with invertible block
$\operatorname{diag}(G_{CC},G_{CC})$. Elimination leaves
$W_e(s)-P_e^f(t)=W_f(t)-P_f^e(s)=0$. On the positive compact root set,
the positive-part truncations are locally inactive, and replacing these
equations with $s-H_e(t)=t-H_f(s)=0$ preserves local degree by positive
coordinatewise factors. The latter pair has nonzero total degree at its
positive roots. For example, take the rectangle
$(u,v)\times(-1,T)$ with $T>\sup H_f$, extending $H_e(t)$ constantly
for $t<0$. Homotope the first component to $s-H_e(H_f(s))$ by replacing
its argument with $(1-z)t+zH_f(s)$. Common roots have $t=H_f(s)$
throughout, and the scalar map after elimination has degree one by the
chosen endpoint signs. Excision localizes this calculation to the compact
positive root set. The original six equations thus have nonzero total
degree there, which persists under small changes of the consulted higher
rewards. Proper positive odds and both strict quiet comparisons persist
on a sufficiently small isolating neighborhood.

This construction consults rewards that differ from those consulted by the
two-pair construction. The quiet leaf can meet both core owners and the
other leaf simultaneously. An arbitrarily attractive grand outcome for
that quiet player can therefore violate its guard. The two constructions
do not yet cover all higher rewards in any sign class.
