# Four material singleton dates on the matched class

On an open family in this class a pair date followed by two solo dates
gives an exact terminal equilibrium, and every sufficiently accurate
profile has a fixed probability of simultaneous first exit at one date.
The rational example below has original target $(3,3,1,13/10)$ and no
nonempty pure equilibrium opening. A general test also forces a collision
on other completions where the equilibrium construction remains open.

Use W9, canonical masks $(2,1,8,4)$. Let $m(j)$ be the mate of $j$.
The only positive entry of row $i$ of the centered singleton matrix $G$ is
in column $m(i)$. Both crossed entries are negative. Work on the hard
branch $G^{-1}>0$ entrywise. Center each nonempty reward at the
recipient's own singleton and write $J_{ij}=Z_i(ij)$.
All other rewards and the original own levels are arbitrary.

Use independent, individually finite private clocks. Let $d$ be the
largest native terminal gain over all unilateral replacements, including
Never, and $C$ the probability of a simultaneous first quit. On these
clocks the gains agree at native and original rewards because a rival
quits almost surely even after changing one's clock.

**Claim.** Suppose there is no owner $j$ and $0<t\le1$ satisfying
$tJ_{ij}\le G_{ij}$ for every $i\ne j$. There exist $c,\eta>0$ such that
whenever $d+C\le\eta$, each of the four owners has a physical date with
unconditional probability at least $c$ of that owner's singleton first
exit. Furthermore, if any sequence has $d+C\to0$, then **every** owner
$j$ has a crossed recipient $i$ with $J_{ij}\le G_{ij}$. Neither result
requires any sign on matched joining rewards.

In particular, if the two crossed recipients of even one owner $j$
satisfy $J_{ij}>G_{ij}$, either the solo test above constructs an original
uniform-equilibrium payoff or every sufficiently accurate four-finite
calendar has a fixed positive probability of simultaneous first exit on
one physical date. If some original own singleton is positive, all these
conclusions hold for **arbitrary behavioral profiles at original rewards**,
including private clocks with a positive probability of Never. When all
own singletons are nonpositive, perpetual continuation is already an
original equilibrium. These are ordinary-mathematics claims. They do not
construct the equilibrium on the simultaneous-exit branch.

## Which actual date a negative residual requires

The cumulative-exit-time argument through the local finiteness paragraph
of the [matched order proof](ASTRA_MATCHED_ORDER__A_FINITE_DECISION_FOR_VANISHING_COLLISIONS.md)
does not use its positive matched joining hypothesis. For clarity, along a
subsequence with $d+C\to0$ interpolate each date on its interval of
unconditional first-exit mass. The limiting assigned receipt is
$W_i(x)=\int_x^1(Ga)_i$. The bounds on the reached losses of supported
stops give $a_i|W_i|=0$ almost everywhere. Differentiation on zero sets
and nonsingularity of the active principal blocks give a single label
almost everywhere. On each compact subinterval of $[0,1)$ there are
finitely many maximal label blocks. Indeed a nonzero $W_h$ locally
excludes $h$, since the remaining mass and $G$ are nonzero and invertible
respectively. Its mate's residual is then monotone, and outside the
mate's zero interval the two remaining labels have monotone residuals.
The same argument gives only finitely many future blocks if a label
disappears permanently. A final constant block gives the solo test by
the negative residual of a crossed recipient, as in the matched order
proof. Thus all four labels recur. Between consecutive occurrences of a
label its passive receipts sum to zero. At least one mate occurrence
must intervene, since all crossed receipts are strictly negative. The
projection onto either pair therefore alternates.

At a physical interval of length $p$, starting with reach $R$, the
immediate native Quit offer is at least $-Mp/R$ for a reward bound $M$.
The initial debt bounds $R$ times the conditional debt. The interpolated
assigned receipt throughout the interval is consequently at least
$-2Mp-d$. If $W_i$ is strictly negative on an open subinterval of a
limiting $j$-block, a fixed interior point there can only be covered by
physical intervals with lengths bounded below. Extract interval endpoints
and hazards. At their positive starting reach the two highest hazards
cannot both have positive limits, by independence and $C\to0$.
On an open overlap with the $j$-block the only possible mover is $j$.
One can take a point and subsequence in a smaller open negative interval
so that the overlap has positive length (or take either adjacent interval
at a limiting endpoint). The limiting row lies entirely in the closed
$j$-block, has singleton mass $p>0$, and at its start $x$ every outsider
test gives $W_i(x)\ge pJ_{ij}$. The single physical date and its start
matter for this last comparison.

Take a $j$-block of length $L>0$ with predecessor and successor. If its
successor $e$ is crossed, $W_e$ is zero at the end and equals $LG_{ej}<0$
at the start. A first material $j$ row exists there: the negative
neighborhood of the block start is covered by finitely many limiting
positive-length rows, and a row cannot straddle a change of label. Its
length $p\le L$ satisfies $pJ_{ej}\le LG_{ej}$, whence
$J_{ej}\le G_{ej}$.

Otherwise its successor is $m(j)$. Its predecessor cannot also be $m(j)$:
the receipt between those two mate blocks would consist only of the
strictly positive $j$ receipt. Let the crossed predecessor be $k$ and
put $i=m(k)$. Before the next $k$ there must be an $i$. From the end of
the $j$-block up to this next $i$ the only labels can be $j,m(j)$,
including the positive-length successor $m(j)$. They both pay $i$
strictly negatively. Thus $W_i$ is already strictly negative at the
end of the $j$-block. At the start it is strictly less than $LG_{ij}<0$.
The first material $j$ row now gives $pJ_{ij}<LG_{ij}$, hence
$J_{ij}<G_{ij}$. Each occurrence with two neighbors has supplied an
actual reached date of its owner. A contrary sequence for the uniform
four-owner bound would, after fixing the absent owner and extracting
this limit, contradict its positive singleton mass.

For the assertion about arbitrary original profiles, let $s_i$ be the own
singleton level and $n$ the probability of no exit ever. A player with
$s_i>0$ can replace its private clock by its minimum with a late date.
As that date tends to infinity this increases its original payoff by
$s_i n$, by bounded convergence. Hence $n\to0$ at vanishing regret.
Append an interval of length $n$ with zero exit densities to the
cumulative-exit parameterization; its length vanishes. At every reached
date, if $u_i$ is its original conditional assignment, the unnormalized
remaining native exit receipt is exactly $R(u_i-s_i)+s_i n$. The
centered conditional cap $b_i-s_i$ dominates the centered immediate
offer and exceeds $u_i-s_i$ by at most $d/R$. Also the reached losses
$\sum Rq_i[(b_i-s_i)-Q_i]$ are bounded by the original debt $d$, since
the same $s_i$ has been subtracted from cap and Quit offer. Thus the
own-support estimate in the matched order proof incurs at most
$|s_i|n$ more after weighting interval starts by singleton masses of
sum at most one. The negative-interval lower bound becomes
$-2Mp-d-|s_i|n$. The limiting labels, residuals, physical row starts
and tested inequalities are exactly those used above. This argument
does not identify the original Never payoff with a centered exit.

For the single-date collision conclusion it suffices to convert a total
collision floor into a date floor. On dates reached with probability at
least $b>0$ and with maximum hazard below $a$, the conditional chance of
a collision is at most $6a$ times the conditional chance of any exit,
by the six pair bounds. Their total unconditional collision probability
is at most $6a$. There are at most $1/(ab)$ other dates of reach at
least $b$, since each carries unconditional exit mass at least $ab$.
The remaining tail has mass at most $b$. Hence a vanishing largest
unconditional single-date collision probability forces $C\to0$ by first
fixing and then decreasing $a,b$. When the solo test passes, repeat its
owner's hazard and use a late diffuse hostile fallback after truncation
as in the [original-level solo completion](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md).

For example take all own levels one, all crossed singleton rewards
centered at $-1$, and mate singletons centered at $3$. After swapping
mate columns the matrix has diagonal $3$ and the two crossed entries
$-1$ in each row. Its inverse is strictly positive by the convergent
geometric series and connectedness of the crossed graph. Set all
crossed joining rewards to $-1/2$, all mate joining rewards to $-1$,
and all passive pairs, triples and grand entries to zero in native units.
No solo hazard passes. Every owner can be held strictly below zero
by a sure crossed rival, so the usual protection of all rows is absent.
The grand coalition is itself an exact equilibrium. The collision
conclusion also allows every triple, grand and passive pair to vary
independently, where that particular equilibrium can disappear.

## Diffuse parts of a backward Nash word with any successor

In unnormalized backward mass time an entirely diffuse Nash segment
has $y'=Gx$, $y\ge0$, $x\in\Delta$, $x_i y_i=0$ almost everywhere.
The terminal prize encoded by $y(0)$ may be any nonnegative vector.
Every positive-length such segment uses a single owner. Indeed
$\mathbf1^\top G^{-1}y$ increases at unit speed, precluding four
zeros in the interior. At a point with precisely two zeros the positive
coordinates exclude the other movers locally. For crossed zeros the two
rows are nonincreasing and cannot both remain nonnegative to its right.
For mate zeros the two rows are nondecreasing and cannot both have been
nonnegative to its left. At three zeros the mate of the remaining
positive owner is zero. This zero row cannot increase locally since its
mate is absent. Staying zero to the right requires both crossed owners to
be absent, whereupon its own motion immediately makes their two zero rows
negative. No point can have all coordinates positive, by complementarity
and continuity. There is exactly one zero throughout the interior, with
locally constant and hence constant label.

## A positive three-date equilibrium with a required collision

Let $a,b$ be mates, and let $j,h$ be the other pair. At the distinguished
date $a,b$ use proper independent hazards $q_a,q_b$. On the following
band only $j$ acts, with total attempt probability $t\in(0,1)$, then
the cycle repeats. Write $g_i=G_{i,m(i)}$ and $J_i=J_{i,m(i)}$.
For $i=a,b$ require $J_i>g_i$ and
$$
 t=f_i(q_{m(i)}),\qquad
 f_i(z)=\frac{z(g_i-zJ_i)}{(1-z)(zJ_i-G_{ij})}.
$$
At the pair date let $P_e,Q_e,H$ be, for each of $e=j,h$, the
unconditional passive exit receipt, forced Quit offer, and probability
$(1-q_a)(1-q_b)$ of no rival action. Require $P_j=0$, $Q_j\le0$, and
$$
 v_h=\frac{P_h+HtG_{hj}}{1-H(1-t)}>0,\qquad Q_h\le v_h .
$$
These tests at proper $q_a,q_b,t$ give an actual finite-period equilibrium
with a genuine two-player date. Its native values there are
$v_i=q_{m(i)}J_i$ for $i=a,b$, $v_j=0$, and $v_h$ as displayed.
Across the solo band the remaining values for an observer $e$ interpolate
between $v_e$ and $(1-t)v_e+tG_{ej}$. For $e=i\in\{a,b\}$ the latter
equals $q_{m(i)}(J_i-g_i)/(1-q_{m(i)})>0$ by the $f_i$ equation.
Both endpoints are also positive for $h$, since $G_{hj}>0$. Subdivide
the band so the largest hazard times any observer's positive joining
reward against $j$ is smaller than all these positive endpoints. The
three observers then prefer Wait at every subdate and $j$ is indifferent
at its zero continuation. The $f_i$ identities give the two indifferences
at the distinguished date. Every owner faces geometric rival absorption
over successive periods, so iteration prices every stopping law, including
Never, and transports the equilibrium to the original signed rewards.

There is a branch for every sufficiently large positive $Z_j(ab)$ with
the other tested entries fixed if
$$
 J_{ja}(-G_{bj})/g_b+J_{jb}(-G_{aj})/g_a<0 .
$$
Invert $t=f_i(z)$ near $z=0$, obtaining
$q_{m(i)}/t\to-G_{ij}/g_i>0$. The value of $Z_j(ab)$ making $P_j=0$
is $-G_{ja}(1-q_b)/q_b-G_{jb}(1-q_a)/q_a$. It tends to positive
infinity as $t\downarrow0$ and takes every sufficiently large value
by continuity. The strict inequality makes $Q_j<0$ there. In the vector
$w=(\lim q_a/t,\lim q_b/t,1,0)$ in order $a,b,j,h$, $(Gw)_a=(Gw)_b=0$
and $(Gw)_j<0$. Hence $(Gw)_h>0$ by $G^{-1}>0$, so $v_h$ has a
strictly positive limit and $Q_h=O(t)$. An existing stationary theorem
also gives the large-price conclusion if the other higher coordinates
stay bounded. The finite-price band test only reads entries attainable
on these dates under prescription or one owner's deviation.
[Dominant passive matched-pair rewards](../exports/STATIONARY_EQUILIBRIUM_FOR_DOMINANT_PASSIVE_MATCHED_PAIR_REWARDS.md)

Here is a finite-price open example. Set all original own levels to one.
In native coordinates set all mate singletons to $3$ and all crossed
ones to $-1$. Give every mate participant $4$ and set all
crossed participation rewards to $-1/2$ except $J_{ha}=J_{hb}=-1$.
Set $Z_j(ab)=Z_h(ab)=2$, $Z_j(abj)=0$ and $Z_h(abh)=3$. Set every
remaining passive pair reward to zero. Choose $q_a=q_b=1/2$ and $t=1/3$.
The band may consist of just two $j$ hazards $1/6,1/5$. The values at
the distinguished date are $(2,2,0,3/10)$. There $Q_j=-1/4$ and
$Q_h=1/4$. On the band the two $h$ values are $6/5$ and $21/25$,
strictly exceeding $4/6$ and $4/5$. Both matched participants have
positive values on the band and negative Quit offers there. This
verifies every date. It gives the original fixed target
$(3,3,1,13/10)$ in order $a,b,j,h$. Each solo candidate has a crossed
outsider violating its guard, and donor $j$ has two crossed joining
rewards strictly above their singleton comparisons. The general result
therefore forces a collision on a physical date of every sufficiently
accurate original calendar.

The example persists under arbitrary small perturbations of all rewards.
Here $f'_a(1/2)=f'_b(1/2)=-4/9$. After solving the two indifferences
locally for the hazards in terms of $t$, the remaining equation $P_j=0$
is transverse: on equal hazards $q$ it is $-2q+4q^2=0$ with derivative
$2$ at $1/2$. The implicit function theorem and the strict quiet margins
preserve the three-date construction, dividing the new $t$ into two
equal unconditional masses.

One completion excludes all pure equilibrium openings. In both triples
$abj,abh$ pay $a,b$ ten. In either triple containing both $j,h$ pay the
third participant ten and pay $j,h$ minus ten. All passive triple
rewards are zero. At the grand coalition pay $j$ ten and the others
minus ten. An outsider strictly invades every singleton. In any crossed
pair the mate of its $a$ or $b$ member joins. At $ab$ owner $h$ joins,
and at $jh$ owner $a$ joins. In $abj$ owner $j$ withdraws to $ab$;
at $abh$ it joins; in either triple containing $jh$ it withdraws.
At the grand coalition $a$ withdraws. These comparisons do not depend
on any off-path punishment, since every tested withdrawal leaves another
sure quitter; any invasion of a singleton also precedes the punishment.
The blank first date can of course be prepended to an equilibrium with a
positive original target. The claim about pure openings concerns
nonempty pure exit coalitions. Even stationary play on $ab$ alone fails:
two proper hazards require both $3/4$, where $h$'s Wait payoff is $4/5$
and immediate Quit is $21/16$. One sure member and a proper mate would
require the mate indifferent between $3$ and $4$. Other stationary
supports do occur in this completion: $a,b$ quit surely and $j,h$ mix
at $1/11,1/6$ respectively. Against a sure $ab$, the $j,h$ indifferences
are $2(1-q_h)=10q_h$ and $2(1-q_j)=3(1-q_j)-10q_j$.
Either sure owner's Wait payoff is $3(1-q_j)(1-q_h)=25/11$ and its Quit
payoff is $[4\cdot50+10\cdot15-10]/66=170/33$. The period-three
construction uses joint exits at just one phase.

The missing step is to select recurring genuine product jumps on arbitrary
completions when the crossed price test forces collision. The equations
above supply such a return under additional payoff conditions. The exact
semantic consumer is
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
The 21-class equivalence is
`finFourUniformPayoff_iff_strictClasses` in
[FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean).
