# Arbitrary personal deadlines on a strict singleton class

At every hard matrix of the matched strict class, selecting any one owner
and any sequence of almost surely finite private compulsory deadlines
forces a strictly positive gain, determined by the matrix and owner, in every
vanishing-error selection after lifting the deadline, provided all four clocks have vanishing
largest finite-date atoms. The other three players may choose Never.
This holds for the original 44 higher rewards
with no bounds uniform over tables. For each owner separately, there also
exists one fixed completion with an exact example at *every* deadline law,
including a point mass. The statements concern selection among constrained
equilibria. Whole-class uniform-equilibrium existence remains open.
The ordinary mathematical proofs passed [independent review](../feedback/ASTRA_PRIVATE_CLOCK__ARBITRARY_PERSONAL_DEADLINES_ON_A_STRICT_SINGLETON_CLASS__BY_ASTRA_INTERIOR_CAP.md), including the scope with arbitrary deadline atoms and positive initial probabilities of Never. No Lean check was run.

## The private decision

Use four owners, a finite real first-quitter reward table, and zero on
perpetual play. In native units subtract each owner's singleton level
from that row on all nonempty coalitions. Let the resulting singleton
matrix be $G$, with zero diagonal. Fix $k$ and $x>0$ with
$Gx=e_k$. Write $X=\sum_i x_i$, $Y_i=X-x_i$, and $m=1/Y_k$.
The hard branch of the matched class has every inverse column strictly
positive. Hence each $k$ is eligible. The same arguments apply to any
eligible owner in any other class.
[Inverse-column census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

Owner $k$ privately observes an almost surely finite deadline $D$
before choosing when to quit. It may quit on or before $D$.
The other owners have no constraint and draw their clocks independently
of $D$ and of each other. The live history before every decision
consists of blanks. Thus an unrestricted replacement is a mixture of
pure dates and Never, with mixing allowed to depend on the owner's type
when one exists. The exact semantic endpoints inspected were
`sSup_range_quittingTerminalPayoff_update_eq_pureTime` in
[BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

## Every completion and every diffuse deadline shape

Let $\delta=\sup_n\Pr(D=n)$, $c_j=x_j/x_k$, and
$a=\max_j\max(1,c_j)\delta^{\min(1,c_j)}$. Use independent latent
exponentials of rates $x_i$, and partition $[0,\infty)$ into ordered
bins so that the $k$-exponential lies in bin $n$ with probability
$\Pr(D=n)$. Empty bins and a final unbounded bin are allowed. Owner $k$
uses $D$. Each other owner quits at the bin containing its exponential.
The coupling with a latent exponential for $k$ is only for evaluating
the independent product law. No common random draw is used.

Each physical date has probability at most $a$ for each clock. Indeed,
its survival through any bin is the $c_j$-th power of $k$'s survival.
On $[0,1]$ this power is $c_j$-Lipschitz for $c_j\ge1$ and
$c_j$-Hölder with constant one otherwise. The probability that any given
pair lands in the same bin is at most $a$, by independence and averaging
the atom probability of one clock over the other.

Let $M>0$ bound all absolute native rewards. Before binning, when an owner
$i$ uses the deterministic time $s\in[0,\infty]$, its offer equals
$$
   L_i(s)=\frac{(Gx)_i}{Y_i}(1-e^{-Y_i s}).
$$
This follows by integrating each rival's first-arrival density
$x_j e^{-Y_i t}$ up to $s$, with zero own singleton thereafter. Compare
a physical pure deadline $n$ to the beginning of bin $n$. A change of
the resulting payoff requires two rivals in one bin or a rival in the test
bin. These six events have total probability at most $6a$. Never uses only
the three pair events. It follows that every physical pure offer is within
$12Ma$ of its displayed latent offer, uniformly even in the far tail.
Empty bins after a final unbounded bin may be assigned endpoint $+\infty$.

For $i\ne k$ all the latent offers vanish. Thus every full behavioral
gain is at most $24Ma$. For $k$ the latent offers are nondecreasing.
Conditional on any positive-probability type $D=n$, quitting at that
date is within $24Ma$ of every allowed alternative $t\le n$.
This is an interim Nash bound even when owners may privately randomize
their replies.

In the unrestricted original with the same product law, $k$'s Never
pays at least $1/Y_k-12Ma$. The prescribed latent race gives $1/X$
since each position $j$ wins with probability $x_j/X$. A change under
binning requires one of six pairs to tie, so the actual prescription is
within $12Ma$ of $1/X$. The pure-offer upper bound proves that the
full released regret differs by at most $24Ma$ from
$$
             \frac{1}{Y_k}-\frac{1}{X}
               =\frac{x_k}{X Y_k}>0.
$$
All rivals are individually almost surely finite. Row translations
therefore cancel in each prescribed or replaced gain, for every original
own-singleton level. The estimates are independent of the number of
dates, the time gaps, monotonicity of the hazards, and their maximum
*conditional* hazard, which can equal one.

## Uniqueness among all diffuse selections in the matched class

Suppose $G$ has the matched signs, $G^{-1}e_k=x>0$, and $G$ is
invertible. Write $m_0$ for $k$'s mate and $a_0,b_0$ for the other
two mates. Every player receives a strictly positive foreign singleton
from its mate alone. Consider a compact real time interval, with Never
after all its dates.
Suppose $D$ is almost surely finite, allowing atoms.
Assume the four stopping times have atomless finite parts. The three
unconstrained owners may each place arbitrary mass at Never. Test all pure
times in the interval and Never, and allow
the constrained owner to use its private type. Pair ties have probability
zero even under any pure replacement. In every exact equilibrium of this
auxiliary game one has
$$
  T_k=D\quad\hbox{almost surely},\qquad
  \Pr(T_j>t)=\Pr(D>t)^{x_j/x_k}\quad\hbox{for all }j,t.
$$

To prove this, parametrize time by the cumulative sum of the four
prescribed finite clock laws, rescaled to
unit mass. Their four cumulative functions are Lipschitz in that
parameter. Flat intervals with no mass contribute the same
offers at both endpoints. Let $V_i(t)$ be owner $i$'s native offer
at time $t$, and $B_i=\max_s V_i(s)$, including Never. For the three
unconstrained owners write $d_i=B_i-V_i$. Their clock measures are
supported on $d_i=0$. Constrained optimality means
$V_k(T_k)=\max_{s\le D}V_k(s)$ almost surely. In particular $k$'s clock
is supported on the set where $V_k$ reaches its running maximum.

Before the first time that any individual survival $S_i$ reaches zero,
write $h_i=F_i'/S_i$ for its hazard density in the common time
parameter. The offers on the interval are absolutely continuous. For every unconstrained
owner, a rival ($k$) surely acts in finite time, so its Never offer equals
the offer at the right endpoint and the native row translation cancels
for all replies. For finite dates one has
$$
  V'_i(t)=\left(\prod_{j\ne i} S_j(t)\right)(Gh(t))_i .
$$
This follows by integrating the density of each first rival. A
differentiable function has derivative zero almost everywhere on
each level set. Its derivative at a differentiability point where it
is a running maximum is nonnegative, by comparison with times on its
left. Thus $(Gh)_i=0$ on $h_i>0$ for $i\ne k$, and $(Gh)_k\ge0$ on
$h_k>0$, almost everywhere.

Apart from zero intensity, the support of $h$ is therefore a singleton
or the full set. In a pair at least one unconstrained owner sees just
one nonzero foreign singleton. In a triple containing $k,m_0$, the third
owner sees two strictly negative singletons. In the triple $k,a_0,b_0$,
row $k$ sees two negative singletons, violating the running-maximum
condition. In the remaining triple $m_0$ sees two negative singletons.
At full support the three zero rows and invertibility give $h=\lambda x$
for some $\lambda>0$.

At every time before first exhaustion, at least one of $d_{a_0},d_{b_0}$
vanishes. Indeed, if both are positive at $t$, neither clock can put
mass before the first subsequent zero of either deficit. During that
wait their only possible incoming rewards come from $k,m_0$, and both
rows value these negatively. Both deficits are consequently nondecreasing.
This comparison remains valid even if another clock exhausts. There can
be no subsequent zero, including at Never, since the endpoint and
Never give the same offer to both unconstrained owners. Both owners had positive remaining mass
at $t$, contradicting their full optimality.

On the single-owner sets for $k$ or $m_0$, both $d_{a_0}'$ and
$d_{b_0}'$ would be strictly positive. Since one of the deficits is
always zero, the level-set derivative identity excludes these two
singleton sets up to null sets before exhaustion. What remains is
the full race or single-owner motion of $a_0,b_0$. In either case
$d_{m_0}$ is nondecreasing, strictly on the two singleton sets.
It must remain zero. If it became positive, $m_0$ could put no more
mass before first exhaustion. At exhaustion a different clock must
then run out, after which $V_{m_0}$ stays constant. This excludes
every date for its remaining positive mass. If exhaustion is reached
only at the right endpoint, the same contradiction follows by continuity
there. This excludes the last two singleton sets.

Integrating $h=\lambda x$ gives $S_j=\exp(-x_j L)$, where $L$ is the
cumulative integral of $\lambda$. All clocks exhaust together as
$L\to\infty$. The constrained offer $V_k(t)=(1-e^{-Y_k L(t)})/Y_k$
is strictly increasing in $L$. Exact private optimality requires
$L(T_k)=L(D)$. With positive probability $T_k<D$ this would give
positive $T_k$ mass to a nontrivial flat interval of $L$ or its
endpoints. The interiors carry zero such mass and the endpoints form
a countable set. This proves the stated law and uniqueness.

### Transfer to the original discrete payoffs

Take any sequence on the fixed original table with $D$ almost surely
finite, allowing any of the other three owners to use Never.
Presample $(T_k,D)$ jointly with
$T_k\le D$ and sample the other clocks independently. Suppose the
constrained Nash errors tend to zero and the largest unconditional
finite-date atom of each of the four prescribed clocks tends to zero.
The deadline law itself may have any shape. It suffices to use
ex ante constrained Nash error for $k$, allowing its reply to depend
on its type. Then the four prescribed native payoffs tend to $Gx/X$,
and the unrestricted regret of $k$ in the original game tends to
$x_k/(X Y_k)$. The other three full regrets tend to zero and each of
their literal Never masses tends to zero. The deadline law must then
also have vanishing largest atoms.

In each calendar map each occupied date to the right endpoint of its
interval under the cumulative sum of the four prescribed finite marginal
parts, divided by their total mass (between one and four). Map $D$ by
this same monotone cumulative function. Keep literal Never at a separate
isolated point. Vacant dates have the same cumulative coordinate as the
preceding
cut. Include the endpoints zero and one. The largest grid gap tends
to zero. Any prescribed marginal mass in a packed interval of length $b$ is at
most $4(b+\eta)$ when the largest grid gap is $\eta$. Extract weakly
convergent marginals on the compact space consisting of $[0,1]$ and
the isolated Never point, and a weakly convergent joint law of $(T_k,D)$.
Each of the four limiting prescribed finite marginals has a 4-Lipschitz
cumulative function, and $T_k\le D$ persists. Independence across owners persists under
this extraction.

For any sequence of tested dates tending to packed coordinate $s$,
its native offer tends to the limiting continuous offer at $s$.
One way to see this is to couple each independent rival by a uniform
quantile. The packed times converge almost surely to their respective
limiting times. Almost surely no two finite times tie and no rival
lands exactly at $s$. Every literal Never status eventually agrees, by
isolation. Hence the first finite ordering, or absence of any finite
exit, is eventually fixed. Bounded convergence applies to the actual
coalition rewards. The same argument works at zero and one, for Never, and for
the prescription. Sequential compactness and continuity of the limiting
offer give uniform convergence of the offers on the packed grids.
Vacant dates identified with an occupied endpoint have the same limit
by the same argument. Mesh convergence also gives uniform convergence
of their running maxima, including the maximum over dates through
the realized deadline. Thus the three unconstrained Nash inequalities
and the expected private shortfall
$\mathbb E[\max_{s\le D}V_k(s)-V_k(T_k)]$ pass to the limit.
The limiting private deadline may have atoms under this packing.
The uniqueness proof applies without limiting its law. In fact an atom
of its packed law is impossible, since it must agree with an atomless
chosen clock. Any persistent positive atom on an original deadline date
would yield such a packed atom by subselection.
All four limiting laws exhaust together, so all three
initially unconstrained Never masses tend to zero. In particular every
residual difference between the signed and native $k$-Never gains
vanishes. The limit's prescribed payoff and
released regret are the same on every extracted subsequence, giving
the claimed convergence for the full sequence.

Consequently on this sign class, changing the deadline's shape,
the constrained owner, and the equilibrium selection cannot give full
regret tending to zero while the four prescribed largest finite atoms
vanish. Macroscopic
atoms in the selected clocks remain available even on a diffuse deadline.
The conclusion concerns initial private atoms and allows arbitrary
probabilities of Never before taking the limit.

## One exact completion at every atomic or diffuse deadline

Keep the given $G$ and any original singleton levels. Assign zero to
every centered participating higher reward. Set all centered passive
higher rewards to zero except in row $k$, where they all equal $m$.
This specifies every reward before choosing the deadline law. At date
$n$ choose $z\in[0,\infty]$ so that the hazard
$q_k=x_kz/(1+x_kz)$ matches the deadline's conditional hazard.
Set $q_j=x_jz/(1+x_jz)$ for everyone else. At $z=\infty$ all
hazards are one. After a prescribed sure date each clock has already
stopped. All clocks are almost surely finite since
$q_j\ge\min(1,x_j/x_k)q_k$, and either a sure date occurs or
$\sum_n q_k(n)=\infty$.

Given rival survival to a finite-$z$ date, the probability that $j$
alone acts among the rivals of $i$ equals $x_j z H_i$, where
$H_i=\prod_{j\ne i}(1-q_j)$. For $i\ne k$ the passive expected receipt
at every date is consequently zero, because the passive higher rewards
vanish and $(Gx)_i=0$. At a sure date it is again zero. Every immediate
Quit pays zero. All replacements therefore tie exactly. For $k$,
conditional on a rival singleton its mean receipt is $1/Y_k=m$, and
every nonsingleton rival exit pays $m$. At any occupied first-rival
date the conditional mean is $m$, including a sure date. Every
participating outcome pays zero. Thus the pure offer at date $t$ equals
$m\Pr(N<t)$, with $N$ the first rival date. Waiting to the personal
deadline is exactly optimal for every type. This gives a constrained Nash
equilibrium for every almost surely finite law of $D$.

The released regret is exactly $m\Pr(D\le N)$. At each reached
nonblank date
$$
    \frac{q_k}{1-\prod_j(1-q_j)}\ge\frac{x_k}{X}.
$$
For finite $z>0$, multiply by $1+x_kz$ and use
$1-H_k\le\sum_{j\ne k}q_j\le Y_k z$. At a sure date the ratio is one.
Summing against the actual first-exit distribution gives the uniform
lower bound $x_k/(X Y_k)$. This bound tends to equality for increasingly
diffuse geometric clocks. The exact completion itself has a pure equilibrium
on the opposite triple at the first date. Its three participants each receive
zero whether they stay or quit, and the outside owner $k$ receives $m>0$
by staying compared with zero on joining.

## One owner with large clock atoms in the original game

Here there are no compulsory deadlines. Fix the same strict matched signs
and an invertible $G$. The following criterion concerns *original* terminal
Nash errors on unrestricted behavioral clocks, including every signed
higher reward and every behavioral replacement. Assume that some original
own singleton $s_a$ is positive. If every own singleton is nonpositive,
all-Never is an original equilibrium for any completion. Fix an owner $k$. There
are calendars whose unrestricted errors tend to zero and whose other three
largest individual finite-date atoms tend to zero if and only if
$$
   \exists q\in(0,1]\quad qZ_i(\{i,k\})\le G_{ik}\quad(i\ne k).
$$
Every such sequence has limiting first-exit law concentrated on singleton
$k$. The criterion thus produces the fixed original target $r(\{k\})$.
This section needs independent review.

For necessity let $p_i$ be the literal Never masses in one calendar. A finite
deadline tending to infinity improves owner $a$'s literal Never offer in the limit
by $s_a\prod_{j\ne a}p_j$. Indeed the two offers agree in the limit if any rival
stops, while a lone finite quit replaces a zero perpetual reward when all rivals
choose Never. The full cap dominates this limit. The prescribed clock uses Never
with probability $p_a$ and every supported action's cap shortfall is nonnegative.
Hence unrestricted terminal regret is at least $s_a\prod_jp_j$. Consequently
$\prod_jp_j\to0$. The same necessity proof works directly for any signed singleton
levels on sequences with absorption tending to one.

Place successive physical dates into consecutive intervals of $[0,1]$ with lengths
proportional to the sum of their four finite private atom masses, leaving literal
Never as an isolated point. The total finite mass over players has limit in
$[1,4]$ after extraction, since some limiting marginal has zero Never mass.
Independently spread each owner's atom uniformly over its own date interval. Cells
of length zero can be dropped for this interpolation; their actual tests still
count toward the original caps. Each interpolated density is at most four. Extract
uniformly convergent finite marginal CDFs, convergent Never masses, and convergent
original caps less the corresponding own levels, denoting their limits by $B_i$.
The four limiting finite parts are atomless, their densities sum to the positive
limiting total finite mass, and independence is retained. For the limiting laws
define $V_i(t)$ as the expected native singleton receipt from quitting at $t$, so
$d_i=B_i-V_i$ is Lipschitz. All pure-date offers in the interpolated games
converge uniformly to $V_i$. Indeed, for any converging test coordinates, quantile
coupling of the three independent rival clocks makes the first ordering eventually
constant almost surely; the limiting finite clocks do not tie each other or the
test. Extend $V_i$ to Never by its value at the endpoint. In the interpolated
native game this is the literal Never offer, because the native own singleton is
zero.

Let $\delta$ be the largest individual finite-date atom of the three owners other
than $k$, tending to zero. Every pair of prescribed clocks has probability at most
$\delta$ of landing in the same finite physical cell. Couple a chosen own date and
its within-date coordinate, and independently sample the rivals. Their actual and
interpolated receipts agree unless a pair among the four lands in the same finite
cell. Conditional expectation and the triangle inequality bound the mean absolute
discrepancy between the actual pure offer at the chosen own date and the
interpolated pure offer at its interpolated coordinate by $12M\delta$ in native
units. Replacing the signed pure offer less $s_i$ by the native offer changes a
finite test by zero. For the own Never test the absolute difference is
$|s_i|\prod_{j\ne i}p_j$, and the own clock assigns that test mass $p_i$. The full
mean correction is at most $|s_i|\prod_j p_j$, which vanishes. The mean
nonnegative original shortfall from its cap tends to zero by unrestricted
equilibrium. Thus $d_i=0$ almost everywhere for the limiting private clock measure
of each owner, including its Never mass. This statement uses absolute discrepancy
since a hypothetical interpolated test need not be capped by $B_i$.

Define $R$ to be the closed set of limits of left endpoints of physical positive
cells whose lengths tend to zero along subsequences. Equivalently intersect, over
$m$, the closed unions of left endpoints of cells of length below $1/m$ in
calendars of index at least $m$. For every $t\in R$ and owner $i$, $d_i(t)\ge0$.
On a cell of length $b$, a true pure-date test and its interpolated test at the
left endpoint disagree only on a rival pair tie or a rival in that cell, of total
probability at most $3\delta+4b$. Away from $R$ only $k$ has any limiting clock
measure. Indeed, each point there has a neighborhood where all intersecting cells
eventually have length bounded below. Otherwise a subsequence of shrinking cells
would approach the point. More precisely one first chooses a slightly larger
neighborhood free of shrinking left endpoints, then restricts to a smaller one so
a cell reaching it from outside has a positive minimum length. Only boundedly many
such cells can meet the smaller neighborhood. Each of the other three owners gives
each cell mass at most $\delta$.

Before first individual exhaustion put $h_i=F_i'/S_i$ as above. At almost every
point with $h_i>0$ one has $d_i=0$ and $d_i'=0$, so the active rows satisfy
$(Gh)_i=0$. This time even $k$ is unconstrained. Every principal submatrix of size
at least two is nonsingular. Pairs have strictly nonzero products. In every triple
the two three-cycle products in its determinant are positive, since each cycle
contains one matched edge and two crossed edges. The full matrix is invertible by
hypothesis. Thus exactly one owner acts almost everywhere before exhaustion. The
same conclusion holds on the interiors of retained large cells; the actor there is
$k$.

There is no point $t_0\in R$ before first exhaustion. Suppose there were. At $t_0$
both $d_{a_0},d_{b_0}$ are nonnegative, and they stay so until exhaustion. For
either deficit, every open interval on which it is negative lies outside $R$,
where only $k$ acts and hence its derivative is nonnegative. It cannot descend
below zero from its value at $t_0$. Nor can both deficits be strictly positive at
a later time. As long as both are positive neither $a_0$ nor $b_0$ can act, and
the other two owners make both deficits nondecreasing. Neither can then return to
zero. If a rival exhausts first, their interpolated offers freeze there. At least
one clock exhausts by the endpoint, as proved above; a clock with no further mass
before exhaustion cannot be the first to exhaust. If rivals exhaust only at the
endpoint, the two remaining clocks again cannot use Never since its interpolated
offer equals its endpoint offer. Both possibilities contradict concentration of
their clocks on their zero sets.

Consequently at least one of the two nonnegative deficits is zero throughout the
remaining interval. On either zero set its derivative vanishes almost everywhere.
On sole $k$ or sole $m_0$ motion both derivatives would be strictly positive,
excluding those two labels after $t_0$. This leaves only sole $a_0$ or $b_0$
motion. The deficit of $m_0$ is nonnegative at $t_0$ and strictly increases under
either. Once positive it never returns to zero before exhaustion, while a rival
exhausting first freezes its offer forever. This contradicts $m_0$'s positive
remaining mass. The horizon between $t_0$ and exhaustion has positive length by
continuity of the survival functions. This proves the assertion about $R$.

It follows that only $k$ acts up to first exhaustion, so that it exhausts alone
before the others accumulate any mass. The limiting continuous first exit is
therefore singleton $k$ almost surely. The original prescribed law has the same
limit because the probability of a finite tie between physical clocks is at most
$6\delta$ and perpetual play has vanishing probability. On a further subsequence
let $q$ be the actual first-date hazard of $k$ in the original calendars, in the
limit. Each other owner's first-date immediate offer tends to $qZ_i(\{i,k\})$, and
its prescription less its own singleton level tends to $G_{ik}$. Original
unrestricted regret gives the displayed inequalities. A negative recipient of $k$
excludes $q=0$.

For sufficiency use $k$'s geometric clock of hazard $q$ for $H$ dates, moving its
remaining mass to date $H+1$. All others wait until after date $H+1$. A hostile
donor $j$ of $k$ then chooses a uniform date in a block of $L$ dates, with
everyone else choosing independent uniform dates in subsequent blocks of length
$L$. The prescription pays $r(\{k\})$. For $i\ne k$, a deadline in the geometric
portion gives a convex combination of $G_{ik}$ and $qZ_i(\{i,k\})$ in native
units, and all later tests give at most $G_{ik}+2M(1-q)^H$. For $k$ its immediate
lone offer is zero and its hostile donor can be joined by a pure test only with
probability at most $1/L$. Its later passive receipt is negative. These bounds
cover Never and, by pure-time extremality, every behavioral deviation. Let $H,L$
grow. The three other largest atoms are at most $1/L$ and all deleted profiles
absorb. Terminal target selection, or uniform finite-horizon comparison after the
clocks' finite cutoff, gives the stated signed uniform payoff. This sufficiency
test previously appeared in the [matched collision-free
criterion](ASTRA_MATCHED_ORDER__A_FINITE_DECISION_FOR_VANISHING_COLLISIONS.md).
Here the necessity allows every joining reward and every arrangement of large
atoms of the distinguished owner. It leaves open original calendars having large
private atoms for at least two different players.

### When only the three unconstrained clocks are diffuse

Return to the almost surely finite private deadline for $k$, with the
positive inverse column $x=G^{-1}e_k$. Suppose only the *other three*
largest finite private atoms tend to zero along constrained approximate
equilibria. Assume the lone-owner inequality in the preceding section
fails for $k$. Then the largest finite atom of the chosen $k$ clock
also tends to zero. The diffuse selection theorem therefore applies
with its same positive released-regret limit. In particular if the law
of the private deadline retains a macroscopic date atom, at least one
unconstrained owner must retain one along a subsequence.

Use the interpolation and set $R$ of the preceding section, now for the
prescribed clocks of the constrained equilibria. The three unconstrained
measures are still supported on the zero sets of their deficits, and
each has nonnegative deficit on $R$. Since all three rivals of $k$
have cell atoms at most $\delta$, its own actual pure offers are uniformly
approximated by the interpolated offers throughout *every* cell, including
a large one. Rival ties or a rival in the given cell cost $O(M\delta)$
by a union bound. This includes the oscillation of the interpolated offer
inside that cell. Consequently the actual running maximum up through a
cell approximates the interpolated running maximum up through any of its
points with the same order of error. The constrained owner can always
take an earlier date than its own planned stopping date. More explicitly,
conditional on its type the best offer up through $D$ dominates the running
maximum up through the actual $T_k\le D$. Its ex ante Nash error therefore
bounds the mean running-maximum shortfall of its chosen clock. In the
limit this puts the $k$ clock on the running-maximum set of $V_k$.
All finite offers of $k$ include its original row shift, which cancels in
this comparison even if some rivals sometimes choose Never.

Thus active supports before first exhaustion are now singleton or full,
by the support enumeration in the uniqueness proof. Where full, the
hazards are $\lambda x$, and the derivatives of all three unconstrained
deficits vanish. Before any point of $R$ only $k$ can act if all earlier
points are outside $R$. After the *first* point of $R$ before exhaustion,
only full support is possible almost everywhere. Indeed the two deficits
of $a_0,b_0$ cannot descend through zero or become simultaneously positive,
by the preceding proof. This excludes singleton $k,m_0$ motion. The
remaining singleton $a_0,b_0$ motion would make the zero deficit of $m_0$
strictly increase with no possibility of recovery. Full-support motion
does not affect that deficit. Some owner exhausts since $k$ is finite,
so the exhaustion argument still excludes both remaining singleton labels.

If $R$ is not met before exhaustion, only $k$ has acted and put $A=1$.
Otherwise let $A\in[0,1)$ denote the mass of $k$ up to its first point.
All three free clocks have full survival at this cut. Conditional on
surviving it, all clocks then have proportional hazards, and some clock
exhausting forces all four conditional clocks to exhaust. The prescription
of each unconstrained $i$ tends in native units to
$A G_{ik}+(1-A)(Gx)_i/X=A G_{ik}$. This formula holds also when $A=1$.
The original prescribed laws and the interpolated prescriptions differ
with probability at most $6\delta$. Each free owner's cap therefore
also tends to $A G_{ik}$ by its constrained equilibrium inequality.

If $A>0$, extract the limiting first physical hazard $q$ of $k$. The
initial immediate offers force $qZ_i(\{i,k\})\le A G_{ik}$ for all
$i\ne k$, so a hostile recipient forces $q>0$. The corresponding first
cell then has limiting positive length, with only $k$ active throughout
its interior. No interior point of this initial cell can be approached
by shrinking cells. Thus $q\le A$ even if the first $R$ point is its
right endpoint. The resulting hazard $q/A$ passes the excluded
lone-owner test. Consequently $A=0$. Full-support motion then holds
from the beginning to exhaustion. A persistent atom of $k$ cannot
occur before exhaustion since a corresponding positive-length cell
would have only $k$ acting there. None can remain after exhaustion,
since all clocks exhaust together. The four-clock diffuse theorem
now gives the claimed conclusion. This subsection awaits independent
review.

The [geometric-deadline argument](ASTRA_SUPPORT_REVIEW__SMALL_GEOMETRIC_DEADLINES_HAVE_A_BAD_EQUILIBRIUM_BRANCH.md)
previously supplied exact bad selections at arbitrary completions for
small geometric rates. The [periodic-floor argument](ASTRA_ENDOGENOUS_SELECTION__PERIOD_UNIFORM_NASH_SELECTION_WITH_PRIVATE_STOPPING_FLOORS.md)
allowed multiple unannounced floors with small total hazard per period.
The unresolved selection question here is whether a deadline law and a
*different* constrained equilibrium can always be chosen to give arbitrarily
small full regret for the original game.
