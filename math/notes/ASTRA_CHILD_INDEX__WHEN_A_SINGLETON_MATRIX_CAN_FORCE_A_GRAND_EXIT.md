# When a singleton matrix can force a grand exit

Ordinary mathematics awaiting independent review. Fix all sixteen singleton
rewards of a four-player quitting game, with all four own levels positive.
There is a completion with an ordinary uniform-equilibrium payoff and numbers
$c,\varepsilon>0$ such that every behavioral profile of terminal regret at
most $\varepsilon$ has a date with grand first-exit probability at least $c$
if and only if the centered singleton matrix has no continuous singleton path.
This includes the calibrated matrix in each of the 21 residual strict sign
classes. It answers the completion question for compulsory grand exits. Each
of those sign classes still requires an existence argument for the other
completions. The completion can exclude every deterministic profile at small
regret. An explicit private mixed equilibrium attains the sharp order of the
minimum grand probability. [Census and matrix calibrations](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

An earlier argument raised two successive coalition sizes to force grand
exits on every calibrated residual matrix, using a pure grand equilibrium
and the degree-one fixed-singleton collision theorem. The characterization
here removes the degree-one condition. The mixed construction controls
fifteen higher entries, excludes deterministic calendars, and attains the
optimal order of the grand probability as its rewards grow.
[Earlier fixed-singleton construction](CODEX_CHRONOLOGY__FORCING_GRAND_EXITS_WITH_FIXED_SINGLETONS.md)

For arbitrary signed own levels the exact test uses one principal submatrix.
If every own level is nonpositive, perpetual continuation is an exact
equilibrium on every completion. Otherwise remove each strictly negative-own
player whose three foreign singleton comparisons are all strictly positive.
A compulsory grand exit is possible exactly when the remaining principal
submatrix has no continuous singleton path. A worked example below shows
why the removal can change the answer.

Players use independent stopping laws on positive integer dates and Never.
The first nonempty quitting coalition absorbs, and Never and live play pay
zero. Regret is the maximum gain from replacing one's entire law. A
continuous singleton path for $G_{ij}=r_i(\{j\})-r_i(\{i\})$ is a measurable
simplex control $x$ on $[0,1]$ with $W(t)=\int_t^1 Gx(u)\,du\ge0$ and
$x_i W_i=0$ almost everywhere. Its existence is decidable for every real
hollow four-by-four matrix by the finite support and cycle tests.
[All-matrix path criterion](../exports/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md)

## A bound on arbitrary private stopping laws

Fix any bounded original table $r$ with at least one positive own level and
let $M\ge1$ bound the absolute values of all its rewards. Add a bonus $B_k$
to every participant at exits of size $k$, taking
$(B_1,B_2,B_3,B_4)=(0,R,R^3,R^8)$ for $R\ge1$. Let $e_R$ denote terminal
regret for this modified table. Let $p_k$ be the probability of a first exit
of size $k$, and $d_k$ the supremum of its unconditional probability at any
individual date. Define

$$
V=2M+e_R+B_2p_2+B_3p_3+B_4p_4.
$$

For a proper nonempty coalition $A$ of size $k$, choose $i\notin A$ and a
date $t$. Under the replacement that waits until $t$ and then quits, the
baseline return is at least $-M$ on every outcome and bonuses are
nonnegative. Couple rival draws to the prescription. Whenever $A$ was
precisely the first quitting coalition at $t$, the replacement adds $i$ to
it. The replacement's expected payoff is consequently at least $-M$ plus
$B_{k+1}$ times this event's probability. The prescribed payoff is at most
$M+\sum_{j=2}^4 B_jp_j$. Thus

$$
d_k\le {4\choose k}V/B_{k+1},\qquad 1\le k\le3.
$$

For completeness, write $S_t$ for survival to $t$, $h_t$ for the total
unconditional first-exit probability there and $b_{k,t}$ for the portion
of size $k$. At positive reach every individual hazard is at most $h_t/S_t$.
Independence and a union bound give
$b_{k,t}\le {4\choose k} h_t^k S_t^{1-k}$. Combining this with
$b_{k,t}\le d_k$ and summing over positive reach gives

$$
p_k\le {4\choose k}^{1/k}d_k^{1-1/k}
       \sum_t h_t S_t^{-(1-1/k)}
    \le k{4\choose k}^{1/k}d_k^{1-1/k}.
$$

The last sum is bounded by integration on the disjoint intervals
$[S_t-h_t,S_t]$. For $k=4$ this gives $p_4\le4d_4^{3/4}$.
[Earlier grand-date bound](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md)

Suppose $G$ has no continuous singleton path. Then some $\delta>0$ and
$R_0$ have, for all $R\ge R_0$ and all original private profiles,

$$
e_R+R^8p_4\ge\delta.
$$

Otherwise choose $R\to\infty$ with left side tending to zero. The two
estimates imply, for a numerical constant $C$,

$$
 B_2p_2\le C R^{-1/2}V^{1/2},\qquad
 B_3p_3\le C R^{-7/3}V^{2/3}.
$$

Hence $V$ is bounded. Indeed along any unbounded subsequence division of its
defining equality by $V$ yields $1\le o(1)$. Both displayed expenditures
therefore tend to zero. All three estimates on $d_1,d_2,d_3$ tend to zero as
well, and $d_4\le p_4\to0$. The maximum first-exit atom at any date tends
to zero.

Return to the fixed original table $r$. The prescribed payoff in each row
changes by at most $\sum_{j=2}^4 B_jp_j=o(1)$, and removing bonuses weakly
decreases every deviating payoff. Regret on this fixed table tends to zero.
A sequence of vanishing regret and vanishing maximum first-exit atom, in the
presence of a positive own level, supplies a continuous singleton path. The
compactness argument establishing this implication uses the bounded
reference table only. Its necessity proof through the diffuse limit uses no
principal-minor assumption. Path absence already rules out a nonnegative
column by testing the constant control at its owner. This proves the claimed
inequality. [Diffuse-exit necessity](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md)

For each fixed sufficiently large $R$, regret at most $\delta/2$ now forces
$d_4\ge (\delta/(8R^8))^{4/3}$. A positive supremum here is a maximum since
the date masses are summable. At these same prices, everyone quitting on date
one is an exact equilibrium: with all three rivals quitting surely, joining
gives the original grand reward plus $R^8$, whereas waiting gives one's
original passive triple reward. The resulting fixed payoff is also a uniform
equilibrium, since everyone faces a first-date sure rival under every
replacement. This proof works starting at *every* fixed higher completion.
The constructed tables persist on open neighborhoods at any sufficiently
large fixed $R$ by Lipschitz continuity of regret in the rewards and the
strict first-date inequalities.

## A mixed equilibrium attaining the order of the lower bound

Fix a path-free $G$. Keep the original singleton levels and center every
finite exit in row $i$ by subtracting $s_i$. Write $C=\{0,1,2\}$. Set
every nonsingleton passive reward to zero. Every pair participant gets $R$
and every triple participant gets $R^3$, with the one exception that the
three participants at $C$ get $(1,1,-1)$ in that order. The four grand
rewards are $(R^8,R^8,R^8,-1)$. Every sufficiently large $R$ gives an
exact original uniform-equilibrium payoff. The first-date quit probabilities
are

$$
q_0=q_1=1,\qquad q_2=\frac{R^3}{1+R^3},\qquad q_3=\frac{1}{1+R^8}.
$$

Each mixer compares joining to waiting against the other mixer's two
possible actions. For player 2 the differences are $-1,R^8$ when 3 waits
and quits, respectively. For 3 they are $R^3,-1$ when 2 waits and quits.
The two stated probabilities give exact indifference. Each anchor strictly
prefers joining whichever actions the two mixers use. If just the other
anchor quits it receives $R$ in place of its foreign singleton; otherwise
it receives one, $R^3$, or $R^8$ in place of a zero passive payoff. Every
unilateral replacement still faces at least one sure rival. The first-date
expected reward is its fixed original uniform-equilibrium target, with the
finite-average payoff converging uniformly over the two first-date actions.

Every deterministic calendar with a first exit admits an improvement of at
least one for $R$ large. At a singleton any rival can join. At a pair choose
an omitted owner whose entry gives a triple other than $C$. At a triple
other than $C$ the omitted player gains by joining the grand coalition. At
$C$ player 2 withdraws; at the grand coalition player 3 withdraws. All these
deviations act at the original first-exit date. At perpetual continuation a
positive-own player can claim its singleton; thus the uniform positive regret
bound for deterministic profiles is $\min(1,\max_i s_i)$.

For these modified tables there are again $R_0,\delta>0$ such that
$e_R+R^8p_4\ge\delta$ on every profile whenever $R\ge R_0$. Use the
bounded reference table obtained by removing the three growing bonuses and
retaining the fixed entries at $C$ and at the grand coalition. In the
definition of $V$ replace $p_3$ by the total first-exit probability of
triples other than $C$. For an exit of size one every omitted player gets
the pair bonus by joining. For size two, at least one omitted player creates
a triple other than $C$. For a triple other than $C$, the omitted player
gets the grand bonus. The previous per-date estimates thus hold for all
singletons, all pairs and the three marked triples. Their corresponding
total-probability estimates also hold, since a union of selected $k$-player
outcomes satisfies the same product bound. Along a proposed violating
sequence all three expected bonus expenditures vanish. Reference regret
tends to zero, and every individual first-exit atom outside $C$ vanishes
uniformly across dates.

If some date has unconditional $C$ mass bounded below along a subsequence,
its reach and all three inside hazards are bounded below. Vanishing grand
mass forces player 3's hazard there to tend to zero. Vanishing mass of
each pair contained in $C$ now forces each of the three inside hazards to
tend to one. Conditional on survival to that date the reference payoff of
player 2 tends to $s_2-1$. If it follows the calendar until that date and
waits there, its reference payoff conditional on that earlier survival tends
to $s_2$, since the other anchors then quit with joint probability tending
to one. All exceptional continuations have bounded reference rewards. This
contradicts vanishing reference regret at a date of reach bounded below.
Thus the $C$ atoms vanish uniformly too, giving the same contradiction with
the diffuse-path necessity.

For the displayed exact equilibrium the grand probability is
$R^3/((1+R^3)(1+R^8))$. Hence the infimum of grand mass among profiles with
$e_R\le\delta/2$ is $\Theta(R^{-8})$, including when one instead minimizes
over exact terminal equilibria. The two sure anchors make the prescribed
first-date grand probability equal to its total probability. A fixed
sufficiently large finite table admits a neighborhood in all 60 coordinates
on which every sufficiently accurate profile must still realize a grand
exit. The positive pure gain margins and the mixed equilibrium persist
there as well. Indeed the two strict crossings determine the mix
probabilities continuously, and the two anchors maintain their strict
preference at every contingency.

## Fifteen controlled rewards over an arbitrary starting table

Fix any starting table $r$ with the same singletons. Keep 29 of its 44
higher entries fixed at their arbitrary starting values. Choose one outsider
to reward for joining each singleton; this marks four distinct participant
pair entries. Choose one outsider to reward for joining each pair, with the
resulting triple always different from $C$. This marks six distinct
participant triple entries. In particular pair $01$ must select player 3.
Finally mark the grand entries of 0, 1 and 2. Each marked entry gets the
respective *addition* $R,R^3,R^8$ to its starting value. The two further
entries under control are fixed independently of $R$. Set

$$
 r_2(C)=r_2(01)-D,\qquad r_3(I)=r_3(C)-1,
 \qquad
 D>\max\bigl(1,r_0(C-0)-r_0(C),r_1(C-1)-r_1(C)\bigr).
$$

In the last display $C-i$ means the coalition after $i$ withdraws. These
two adjustments affect neither the 13 marked entries nor the anchor
comparisons on its right. All $r$ symbols in the formulas below refer to
the fixed table after the two adjustments and before the growing additions.
For all large $R$, the same existence, pure-profile exclusion and sharp
grand bounds hold.

Against sure anchors let $a=r_2(I)-r_2(013)$ and
$b=r_3(013)-r_3(01)$. The mix probabilities become

$$
 q_3=\frac{D}{D+R^8+a},\qquad
 q_2=\frac{R^3+b}{1+R^3+b}.
$$

The two exact indifferences follow from the action differences
$(-D,R^8+a)$ and $(R^3+b,-1)$, respectively. For an anchor $i$, its
expected payoff difference from all the fixed entries tends to
$r_i(C)-r_i(C-i)$. The grand addition contributes
$R^8 q_2 q_3\to D$. Every other addition contributes nonnegatively to
its joining advantage, since the additions are paid only to participants.
Its expected advantage is therefore strictly positive for all sufficiently
large $R$. This checks both sure best responses even when some individual
contingencies favor withdrawal. These formulas also show that the grand
mass times $R^8$ tends to $D$.

The selected extension on each singleton, pair and triple other than $C$
gives both its pure opening's strict improvement and the same bound on
each date's corresponding mass. Withdrawal from $C$ gains $D$ and from
the grand gains one. The bound on the growing triple expenditure needs only
the total probability of triples other than $C$, even though some of their
participants now receive no bonus. The bounded-reference argument at a
surviving $C$ atom gives its withdrawer a limiting conditional gain $D$.
Thus all the preceding probabilistic estimates still apply with the
arbitrary fixed entries.

## Converse and the child boundary

Assume the four own levels are positive. At a matrix admitting a continuous
singleton path, every fixed higher completion admits profiles of arbitrarily
small regret with grand probability tending to zero. By the all-matrix test
there is either a homogeneous simplex solution $y$ or a finite contracting
triangle or quadrilateral. The latter has arbitrarily accurate solo-calendar
implementations and no grand probability. For a homogeneous $y$ with support
at least two, use stationary hazards $hy$ with $h\downarrow0$. Every player
faces a persistent rival. Against stationary opponents the response cap is
the maximum of the immediate quit return and the expected passive payoff
when waiting forever. The former tends to the own level $s_i$ and the latter
to $s_i+(Gy)_i/(1-y_i)$. They agree in the limit on supported players and
the passive return is weakly higher on the others. The grand probability
is $O(h^3)$ per realized exit. For a one-owner solution use small solo hazard
of that owner. Its own level is positive and everyone else can gain at most
$O(h)$ by attempting to join, since its singleton column is nonnegative.
These arguments also cover arbitrary signed own levels when no column is
nonnegative and at least one own level is positive.

## The exact test for all signed singleton levels

Suppose $\max_i s_i>0$. Put

$$
B=\{i:s_i<0\text{ and }G_{ij}>0\text{ for every }j\ne i\},
\qquad T=I\setminus B.
$$

Then $T$ is nonempty. A completion with an ordinary uniform-equilibrium
payoff and a compulsory grand first exit exists if and only if the
principal $G_{TT}$ has no continuous singleton path.

First suppose $G_{TT}$ has a path. To apply exactly the stated
four-dimensional finite path test, extend $G_{TT}$ to a hollow matrix by
giving each row in $B$ strictly positive off-diagonals and each row in $T$
entry $-1$ on every column in $B$. The original path extended by zero
control on $B$ is a path there. A homogeneous certificate for the extended
matrix cannot be supported in $B$ alone, since it would give every $T$ row
a strictly negative value. Nor can a homogeneous support meet both sets,
since a supported row in $B$ would then have strictly positive value. A
contracting cycle with a mover in $B$ would give that active row strictly
positive remaining value from a future different mover, contradicting its
contact. Thus the finite test supplies a homogeneous vector or a cycle
entirely in $T$. That same certificate meets the outside inequalities in the
original matrix, since every original $B$ row is strictly positive against
$T$.

Use the earlier solo or stationary constructions. The only extra case is a
homogeneous singleton $j\in T$ with $s_j<0$. There is then a distinct
weak blocker $k$ with $G_{jk}\le0$ by definition of $T$. Give $j$ stationary
hazard $h$ and $k$ stationary hazard $h^2$, leaving all others quiet. Every
replacement faces a persistent rival. Conditional on a first exit, player
$j$ alone quits with probability tending to one. Its immediate centered
offer tends to zero and waiting forever pays $G_{jk}\le0$. For every
other player $i$ the immediate centered offer tends to zero and permanent
waiting tends to $G_{ij}\ge0$. These are the correct two endpoints for its
entire stationary-opponent response cap. Each prescribed original payoff
converges to $r_i(\{j\})$, and all debts vanish. Grand probability vanishes
identically. The different hazard orders are the signed singleton
construction in the earlier stationary analysis.
[Signed homogeneous directions](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md)

Conversely suppose $G_{TT}$ has no path. Choose the bounded starting
rewards so each $i\in B$ gets strictly more than $s_i$ on every nonempty
passive exit. The singleton passive rewards already meet this condition.
Perpetual play pays $0>s_i$ too. The two fixed adjustments and all 13
growing marks in the preceding construction concern only participating
entries, so preserve these passive floors. We may use arbitrary fixed
values elsewhere. The first-date mixed equilibrium and pure-profile
exclusion still apply.

Along any proposed sequence violating the lower bound, we already produced
vanishing regret $e$ on the bounded starting table after its two
adjustments, with maximum date first-exit probability $m\to0$. We verify
that its diffuse limiting path uses only $T$. Fix $i\in B$. On the
reference table there is $\eta>0$ such that its payoff from the Never
decision after any reached date is always at least $s_i+\eta$ on each
outcome. At a date of reach $S_t\ge a>0$ each rival hazard is at most
$m/a$. The immediate quitting payoff is therefore at most
$s_i+6Mm/a$, enlarging $M$ to bound the absolute reference rewards.

Privately sample the original deadline of $i$. If that deadline is finite
and has deterministic prescribed reach $S_t\ge a$, replace it by Never.
The improvement conditional on reaching such a privately selected date is
at least $\eta-6Mm/a$. Earlier rival exits agree under both prescriptions.
Independence gives the probability of each such live attempt as
$S_t q_{it}$, where $q_{it}$ is the prescribed hazard. Hence

$$
e\ge (\eta-6Mm/a)\sum_{t:S_t\ge a} S_t q_{it}.
$$

The remaining low-reach dates contribute at most $a$ to $i$'s total
first-exit participation, since they form a tail. First let $e,m\to0$,
then $a\downarrow0$. Every $i\in B$ has vanishing participation. In the
diffuse compactness argument the amount of singleton control assigned
to $i$ is at most its first-exit participation plus the joint Never mass,
since exit mass at each date is assigned only to members of the exiting
coalition. The positive own level makes joint Never mass tend to zero by
the late-deadline bound in that argument. Its limiting
control therefore vanishes. Restricting the resulting continuous singleton
path to $T$ gives a path for $G_{TT}$, a contradiction.

For example take $s=(1,1,-1,-1)$ and all foreign comparisons $+1$ except
$G_{01}=G_{10}=-1$. The full matrix has nonnegative columns at 2 and 3.
Here $B=\{2,3\}$ and the remaining two-by-two principal maps every unit
nonnegative mixture to a vector with a negative coordinate, ruling out
even the initial path value. This signed singleton table therefore admits
the mixed, compulsory-grand completion despite having a constant path on
the full matrix. If instead all four $s_i$ are positive on the identical
$G$, neither nonnegative column can be removed and every completion admits
vanishing-regret solo play.

## Implication for three-player restrictions

In particular, a proof by lifting equilibria from literal three-player
restrictions with the omitted clock set to Never cannot cover any of the 21
entire strict classes. The obstruction also applies if the omitted identity
varies with the accuracy, if a more general calendar has no date with all
four hazards positive, or if the grand first-exit probability tends to zero.
Solan's three-player theorem and its repository counterpart supply equilibria
of each restriction. Grand impossibility concerns the omitted player's
original deviation menu when enforcing a quiet lift.
[Solan, Three-Player Absorbing Games](https://pubsonline.informs.org/doi/10.1287/moor.24.3.669)
· [Three-player declaration](../../UniformEquilibrium/Quitting/Classification/ThreePlayer/Existence.lean)

## Keeping every pair reward fixed on W8

Use the physical labeling
$G_{01},G_{10},G_{02},G_{12},G_{23},G_{31}<0$, with the other six
foreign comparisons positive. At a Nash race date with 2 quiet, let
$x,y,z$ be the finite odds of 0, 1 and 3, and $u_i$ the native child
continuation. Write $d_i(A)=Z_i(A+i)-Z_i(A)$ for nonempty rival sets.
Owner 0's two pure offers agree precisely at

$$
u_0=d_0(1)y+d_0(3)z+d_0(13)yz.
$$

Owner 1's equality is
$u_1=d_1(0)x+d_1(3)z+d_1(03)xz$. Thus each core odd is fixed by one
linear equation at a chosen $z$. The denominator and the positivity of
its solution now depend on the physical joining differences. For instance,
if $d_0(1),d_0(3),d_0(13)<0$, no nonblank proper contact of 0 is possible
at any $u_0\ge0$ when at least one of 1 and 3 acts. Such higher rewards
can be freely chosen with W8 singleton signs. Adding more $013$ race
dates does not change this row calculation.
[Additive W8 contacts](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md)

A different construction keeps all 40 original singleton and pair entries
fixed, with no restriction on any of the twelve joining differences at
singleton rivals. More precisely, fix all singletons and pairs on **any** matrix
where every negative-own player has a weak singleton blocker. This covers
every W8 matrix at arbitrary signed own levels. Write $E$ for the infimum
of maximum terminal regret over calendars with at most one active hazard
per date, including dates reached only by a unilateral replacement.
$E$ is intrinsic to the fixed data because any such prescription reaches
only singletons and any unilateral deviation additionally reaches at most
a pair. Indeed, the passive pair entries also drop out of this definition.

* If $E=0$, the same solo calendars give an original uniform-equilibrium
  target across every completion, by subselection of their payoffs.
* If $E>0$, fix arbitrary starting values of all other entries and change
  only eleven triple or grand entries. On the resulting tables there is
  an exact equilibrium using all four owners on one date, and the least
  grand mass at sufficiently small regret has sharp order $R^{-3}$.
  Every calendar prescribing fewer than four active clocks per date has
  a positive regret floor, even when its active sets change arbitrarily
  across time. This includes every possible extension retaining only
  $013$ race dates and solo or pair corrections.

For the second branch, use the same six triple marks and three grand marks,
with respective bonuses $R,R^3$. Keep the same two fixed withdrawals and
all remaining entries. The mix formulas are now
$q_3=D/(D+R^3+a)$ and $q_2=(R+b)/(1+R+b)$. The previous two exact
indifferences and both strict anchor margins apply verbatim. We claim that
$e_R+R^3p_4\ge\delta>0$ for all sufficiently large $R$.

Otherwise take a violating sequence. Write $p_H,d_H$ for the total mass
and largest one-date mass of triples other than $C$, and put
$V=2M+e_R+R p_H+R^3p_4$. The growing rewards bound $d_2\le6V/R$ and
$d_H\le3V/R^3$. Thus
$R p_H\le O(R^{-1}V^{2/3})$, implying bounded $V$ and vanishing total
expenditure on both growing bonuses. The fixed reference then has regret
tending to zero. The pair, marked-triple and grand one-date masses all tend
to zero uniformly. The same holds for $C$: a surviving $C$ atom would
force its three owners' hazards to approach one by the pair bounds and 3's
hazard to approach zero by the grand bound, giving the reference withdrawal
gain $D$ on a positively reached date. The aggregate probability of any
collision thus tends to zero by the bounds on $p_k$ in terms of $d_k$.
The fixed reference would have vanishing regret on calendars with vanishing
collisions. The weak-blocker hypothesis gives solo calendars with vanishing
regret, contradicting $E>0$. The exact solution attains
$R^3p_4\to D$. This argument makes no assertion about all higher
completions on the second branch. It decides exactly which original pair
data can have a completion requiring the grand date.
[Vanishing collisions and solo calendars](../revisit/VANISHING_COLLISIONS_AND_SOLO_CALENDARS.md)

## Selecting the two anchors for every signed grand reward

There is also a finite-price producer that uses the original joining
differences and allows the four grand rewards to take every vector in
$\mathbb R^4$. It applies to every W8 singleton magnitude and to other
singleton matrices. Choose $h$ and write $C=I-h$. For a nonempty rival set
$T$ put $g_i(T)=r_i(T+i)-r_i(T)$. Call a coalition internally stable when
each member weakly prefers staying to withdrawing while the others quit.
Only coalitions with at least two members occur in this test. All the
following conditions use proper coalitions:

1. Each of the three triples containing $h$ is internally stable.
2. For each $k\in C$ with $g_k(C-k)<0$, the pair $C-k$ is internally
   stable.

Then **every** choice of the four grand rewards has an exact original
uniform-equilibrium payoff. Assigning joining differences on proper
coalitions permits arbitrary values of all higher passive payoffs, by
setting the corresponding participating payoffs relative to them.

Indeed put $L_i=g_i(C-i)$ for $i\in C$ and $H_i=g_i(I-i)$ for all
players. If $H_i\le0$ for some $i\in C$, its complementary triple is
internally stable and its sole outsider waits, giving an exact opening.
Otherwise $H_i>0$ for the three core owners. If $H_h\ge0$ everyone joins
the grand coalition, while if $H_h<0$ and every $L_i\ge0$ the coalition
$C$ is a pure equilibrium. It remains that $H_h<0$ and some $L_i<0$.

For $L_i<0$ set $p_i=-L_i/(H_i-L_i)$ and otherwise set $p_i=0$.
Let $k$ attain $p=\max_{i\in C}p_i\in(0,1)$. The two members of
$C-k$ quit surely, $h$ quits with probability $p$, and $k$ quits with
probability

$$
q=\frac{g_h(C-k)}{g_h(C-k)-H_h}\in[0,1).
$$

Internal stability ensures $g_h(C-k)\ge0$, and when this value vanishes
the selected $k$ waits. The equations defining $p,q$ are the two
indifferences, including at that endpoint.
Given $k$ quits, each anchor $i$ has expected joining advantage
$(1-p)L_i+pH_i\ge0$ by maximality. Given $k$ waits, the anchor's
advantage if $h$ waits is nonnegative by internal stability of $C-k$;
its advantage if $h$ quits is nonnegative by internal stability of
$I-k$. Thus each anchor is obedient after averaging the actual independent
mix. All players face a first-date sure rival even after any unilateral
replacement. This proves the original terminal and fixed-target
sufficiently-long-horizon conclusions. Tied maximizing thresholds cause
only an extra weak indifference and do not affect this argument.

For an example at *any* prescribed singleton matrix, set every joining
difference against a singleton to $+1$. On each triple containing $h=3$
give every participant joining difference $+1$. At $012$ set these
differences to $(-1,-2,-3)$ in order. At the grand coalition set them to
$(1,1,1,-1)$. These assignments use distinct participating positions
and permit arbitrary nonsingleton passive payoffs. No nonempty pure
opening is an equilibrium: a singleton or pair can be joined profitably,
$012$ loses a member, each other triple loses its outsider to entry, and
the grand coalition loses 3. With positive own levels, perpetual play is
also unstable. No possible pair of anchors prefers joining at every pure
contingency of its other two rivals: for a pair in $012$ add the third
core owner and leave $h$ out, and for a pair containing $h$ take both
other owners to quit. The selected root has $0,1$ sure,
$q_2=1/2,q_3=3/4$. This example separates the construction from pointwise
dominance of both preassigned anchors.

The all-grand producer and the compulsory-grand lower bound can hold on
the same W8 tables. For instance use the physical matrix

$$
G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}
$$

with unit own levels. The finite path test fails. Indeed $5G$ has
determinant $9250$ and the complementary principal triple determinants
are $6000,5125,2100,12250$ in omitted-owner order. Each singleton column
has a negative entry, all principal pair blocks are nonsingular, and the
sign graph has no directed four-cycle. The only sign-compatible triangle
is $1,2,3$ in that order. The two active ratios in the census triangle
equations are $10/3,2/3$, with $\rho=1/3$. The outsider's initial
unnormalized value is $(10/3)(-2)-5+(2/3)4=-9$, ruling it out.
[Exact triangle computation](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

Set every centered participating pair reward
$J_{ij}=\max(0,G_{ij})+1$ and allow any fixed passive pair values.
This gives the raw protection $J_{ij}\ge0$ in every row. By the
protected path converse there is a positive solo regret floor.
For each participant at a triple containing $3$ initially set its
joining difference to $1$. At $012$ set their differences to $(-1,-2,-3)$.
Add the six triple marks of size $R$ above, always avoiding $012$.
All three triples containing $3$ remain internally stable; all three
pairs in $012$ are internally stable. For **every** four-dimensional
grand-reward vector there is an exact original equilibrium. Now prescribe
grand joining differences $(R^3,R^3,R^3,-1)$ at these same lower
rewards. The sharp lower bound applies with $D=3$ and the computed
mix is $q_3=3/(3+R^3)$ and $q_2=(1+R)/(2+R)$.
Every sufficiently accurate profile must have all four hazards positive
on one reached date, although every proposed pair of sure anchors has
some rival contingency at which an anchor would prefer to leave.
[Raw path protection and converse](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md)

## Implementing at most three simultaneous owners on arbitrary tables

For every signed four-player table and every fixed target, vanishing regret
with vanishing grand first-exit probability implies the same target can be
approached at vanishing regret with at most three active hazards at **each**
date, including dates reachable only after a unilateral deviation. The
converse follows from the product law. The proof allows all twelve
participating triple rewards, all four grand rewards and all singleton
signs to be arbitrary.

Fix a profile with grand probability $\tau$. Use a parameter $0<a<1/4$.
Stop after the first date at which any owner's individual survival falls
to at most $a$, or take the whole infinite calendar if that never happens.
Joint survival at the start of every included date exceeds or equals $a^4$.
The smallest of the four hazards on each such date is at most
$\delta=(\tau/a^4)^{1/4}$. The sum of all four hazards over the prefix
is at most $4(1+\log(1/a))$: before a finite last date use
$q\le-\log(1-q)$ on each clock, then add at most four at that date.

Choose $0<\eta<1$. At dates with maximum hazard at least $\eta$, drop
one smallest hazard and keep the remaining three together. The number of
these dates is at most $4(1+\log(1/a))/\eta$, so the probability of
any deleted successful trial before the cutoff is at most this number
times $\delta$. At other dates serialize the four original trials in a
fixed order. The probability that two such trials succeed at any of these
dates is at most $12\eta(1+\log(1/a))$, using the union bound on pairs
and the cumulative hazard estimate. Let $L$ be the sum of the two displayed
error bounds. These unconditional coupling estimates still apply with any
one owner's trials omitted. Earlier prescribed outcomes and all outcomes
under a player waiting through the prefix agree outside the coupled error
event. For a deadline on a retained large date compare with the original
date; on a split date the chance of any rival trial there is at most
$3\eta$, which covers the extra observation that earlier subdates
were blank. Absolute payoff errors in these comparisons are bounded by
$2M(L+3\eta)$. The old prescribed and new prescribed prefixes have the
same exit law up to this error, after identifying their physical dates.

In the finite case pick an owner $i$ whose original survival at the cut
is at most $a$. After the cut prescribe Never to $i$ and copy the *three
original rival tail schedules* on the new sequence of dates. This is an
allowed three-mover tail. For any pure response of $i$ after the cut, or
Never, its continuation comparison with the original is exact conditional
on the coupled rival prefix: only the other three clocks matter. For every
other player the reach of the continuation under a deadline past the cut,
including Never, is at most $a+L$, since $i$'s old clock lay among its
rivals. The same bound holds in prescribed play. Thus the continuation
replacement changes these payoffs by at most $2M(a+L)$ plus the prefix
coupling error. This step needs no comparison between the punishment value
and the own singleton. In the infinite-prefix case the preceding coupling
already covers every finite deadline and Never. Independent randomized
replacements are mixtures of these responses. Along a sequence with
$\tau\to0$ choose $a\downarrow0$ slowly, then
$\eta\downarrow0$ slowly enough that $L\to0$ (for example take
$a=\tau^{1/16}$ and $\eta=\tau^{1/16}$ at positive $\tau$). At
$\tau=0$ the same argument uses any $a,\eta\downarrow0$ with
$\eta\log(1/a)\to0$. This gives the claimed target and full-cap transfer.
The analogous two-mover cutoff may require punishing the crossing owner
with three rivals, which exceeds its permitted support.

## Keeping all 56 rewards on proper coalitions fixed

Fix any signed four-player table $r$, allowing arbitrary values on every
proper coalition. Write $E_2$ for the infimum of the maximum original
terminal regret on calendars with at most two active hazards at **every**
date. This number uses only the singleton and pair rewards and the twelve
participating triple rewards. Prescriptions read at most a pair, and a
replacement that creates a triple must itself participate. Thus neither the
four passive triple rewards nor the four grand rewards affect $E_2$.

* If $E_2=0$, one fixed uniform-equilibrium payoff is available on all
  completions of these eight entries. The same selected calendars and all
  their complete response payoffs work on them.
* If $E_2>0$, keep all 56 proper-coalition entries fixed and add $R$ to
  each owner's grand reward. For some $\delta>0,R_0$ and every $R\ge R_0$,
  every profile satisfies $e_R+R p_4\ge\delta$. At each fixed such
  $R$ every sufficiently accurate profile must use a grand exit on one
  date, and for all sufficiently large $R$ there is an exact original
  equilibrium in which all four quit immediately.

This gives a necessary and sufficient condition for a compulsory-grand
completion when only the grand rewards can be chosen. The criterion $E_2=0$
still ranges over arbitrary calendars with the specified constraint; no
finite algorithm for that quantity is asserted.

**The cost of a two-rival punishment.** For owner $i$ let $v_i(L)$
be its ordinary unrestricted punishment value when all grand entries of
$r$ have been raised by $L\ge0$. Let $v_i^{(2)}$ be the infimum of the
response cap against stationary rival rows with at most two positive
coordinates. The latter is independent of $L$ and of all passive triple
entries. Then

$$
v_i(L)\uparrow v_i^{(2)}\quad\text{as }L\to\infty .
$$

Indeed unrestricted punishment equals the infimum against stationary rival
rows by `quittingPunishmentValue_eq_stationaryPunishmentValue` in
[MinMax.lean](../../UniformEquilibrium/Quitting/Stationary/MinMax.lean).
Against a nonblank stationary rival row $q$ the cap is
$\max(Q_i(q),P_i(q)/(1-H_i(q)))$, with $Q_i$ the immediate offer, $P_i$
the passive one-date contribution and $H_i$ rival survival. Raising the
grand increases just the immediate offer here by $L\prod_{j\ne i}q_j$.
At the all-blank rival row the cap is $\max(0,s_i)$. Thus $v_i(L)$
is nondecreasing and bounded above by $v_i^{(2)}$. Choose approximate
minimizers as $L\to\infty$ and extract a convergent subsequence. Bounded
caps and bounded baseline $Q_i$ give $\prod_{j\ne i}q_j\to0$. At a
nonblank limit the baseline cap is continuous and the limiting row is
eligible for $v_i^{(2)}$. The raised cap is no smaller. A subsequence of
identically blank rows is also eligible. Along nonblank rows tending to
blank, the immediate baseline offer tends to $s_i$ and the conditional
passive payoff has lower limit at least $m_i=\min_{j\ne i}r_i(\{j\})$:
the odds of simultaneous rivals conditional on some rival exit tend to
zero. A single rival attaining $m_i$ at a constant vanishing hazard shows
$v_i^{(2)}\le\max(s_i,m_i)$. These cases give the reverse limiting
inequality, including when both numbers are negative.

**Removing expensive grand rewards.** Suppose there are $R\to\infty$
and profiles with $e_R+R p_4\to0$. With $M$ bounding the fixed baseline
rewards, the omitted owner who quits on a date bearing an exact triple
earns the grand bonus on that event. The same deadline comparison as
above gives $d_3\le4(2M+e_R+Rp_4)/R$. Thus $p_3+p_4\to0$ by the
product estimate. On the table with any *fixed* raise $L$ these profiles
still have vanishing regret: each deviating payoff weakly decreases for
$R\ge L$, and the prescribed loss is at most $(R-L)p_4$.

Apply the prefix editing argument on this bounded $L$ table, now using
$\tau=p_3+p_4$. Up to the marginal-survival cut, the third largest
hazard is at most $(\tau/a^4)^{1/3}$ because the event that the three
largest hazards succeed, with or without the fourth, is counted in
$\tau$. On large dates keep the two largest together and drop the other
two. On small dates serialize as before. The same bounds hold with a
factor two for the deleted trials. For fixed $L$ all prefix errors
tend to zero.

If the cutoff is finite, choose a crossing owner $i$. Past the cutoff
let $i$ play Never and supply a stationary punishment by at most two
rivals with cap at most $v_i^{(2)}+\xi$. Under any other player's
replacement and under the prescription, residual reach is at most $a$
on the old profile and at most $a$ plus the coupling error on the edited
one. For a deadline of $i$ past the cutoff, including Never, its old rival
prefix agrees with the edited waiting prefix outside the coupling error.
On survival it could then take a reply to the old tail with expected
payoff at least $v_i(L)-\xi$, by the definition of unrestricted
punishment and pasting a response after the public blank history. Thus
the excess of the new response over the old cap is at most
$v_i^{(2)}-v_i(L)+2\xi$ plus a vanishing prefix error. Earlier deadlines
were already controlled. If the prefix is infinite there is no
punishment cost. Every resulting calendar has at most two active clocks
on every date.

First take the profile limit on this **fixed** $L$ table and let $\xi$
decrease to zero. The table independence of $E_2$ gives
$E_2\le\max_i(v_i^{(2)}-v_i(L))$. Sending $L\to\infty$ now yields
$E_2=0$, proving the contrapositive of the second branch. For a fixed
large raise the global lower bound gives a one-date lower bound via
$p_4\le4d_4^{3/4}$. This proof neither compares varying tables by a
uniform fixed reward bound nor assumes that two rivals attain the
unrestricted punishment at an arbitrary finite price.

The semantic declarations inspected were
`quittingGame_exists_uniformEquilibriumPayoff_threePlayer` in that module and
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
No Lean command was run. The next question is whether a completion can force
the grand exit on each such matrix while also excluding every sure opening.
