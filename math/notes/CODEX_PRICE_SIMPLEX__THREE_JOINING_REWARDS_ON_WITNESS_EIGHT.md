# A simplex of joining dates on the three-price W8 fiber

**Theorem in ordinary mathematics.** The finite-simplex construction below
either gives an original uniform equilibrium on the three-price fiber or
leaves a positive diagonal offer at a hazard smaller than $1/16$. A corrected
variable race covers the remaining slopes by a finite interval proof. Together
these arguments give an original uniform equilibrium throughout the three-price
fiber. An [independent review](../feedback/CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT__BY_ASTRA_TRIPLE_ARM.md)
checks the proof and the interval program. No Lean proof is claimed.

Use the exact four-player matrix, additive completion, original row shifts
and independent real changes $A,B,C$ in row 3 on $03,13,013$ defined in the
[W8 paper](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md).
Put $h=14/5+A+2B$, $k=C-A-B$; $Q(r)=(h+2kr)r$. The actual first exit pays
the original entry, Never pays zero, and all players choose independent
private stopping times. The intended conclusion is one fixed payoff for
all positive accuracies and sufficiently large finite horizons against all
unilateral behavioral replacements. The behavioral endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)
and the proposition was `quittingUniformEquilibriumPayoffConjecture` in
[Basic.lean](../../UniformEquilibrium/Quitting/Conjecture/Basic.lean).

## Free hazards on a finite race

In physical order use $N$ core dates, optionally diffuse solo 0, diffuse solo
2, then diffuse solo 3, and repeat. In reverse construction order start at
$T e_2$, $T=5p/(1-p)$, with $p\in[p_0,1/12]$ for a small fixed $p_0>0$.
Prepend solo 3 of probability $p$ and solo 2 of probability $s$. A parameter
$c\in[0,1]$ moves continuously through two segments. First increase $s$
from 0 to $s_m=4p/(5+4p)$ with the solo-0 probability $l=0$. In the second
segment keep $s=s_m$ and increase $l$ until core value 1 is exhausted. The
core values after the 2 and 3 prepends are
$$F_0=4p(1-s)-5s,\qquad G_0=6p(1-s)-4s.$$
The extra solo 0 is allowed when $F_0=0$, has endpoint
$l_m=G_0/(6+G_0)$, and gives the end-of-race values
$$F=(1-l)F_0,\quad G=(1-l)G_0-6l,\quad U_e=l,\quad Z_e=(1-l)4s+l.$$
Every mover on each diffuse block has zero native value and every quiet
owner has a nonnegative value there. At $c=1$ both cores vanish,
$l=7p/(15+19p)$ and $Z_e=55p/(15+19p)$.

Allocate $r_j=R t_j$ across the physical dates, $t$ in the $N$-simplex
of probability vectors, $R\in[0,2/5]$. If $F',G',U',Z'$ are the next
values, define the current values and hazards by
$$
 f={3\over4}F'(1-y)(1-r),\quad g={1\over2}G'(1-x)(1-r),
 \qquad x=r+g/6,\quad y=2r+f/6 .
$$
These equations solve separately with positive denominators. For example
$y=(2r+F'(1-r)/8)/(1+F'(1-r)/8)$. In particular $0\le x,y<1$;
$0,1$ are indifferent even at zero. Player 2 waits, its receipt
$P_2=2r+(g+3f)/6$ is nonnegative and its immediate offer is $-P_2$.
Set $H=(1-x)(1-y)$ and propagate
$$U=P_2+H(1-r)U',\qquad Z=g/6-f/5-(7/5)r+HZ'.$$
This last value accounts for waiting even at a date where 3 will mix.
Let $D_j$ be the actual Quit offer of 3 minus $Z$ on that date.
All these data depend continuously on the compact cube and simplex.
Write $U_b,Z_b$ for their initial values.

Take a fixed point of the following continuous map. Project each new scalar
to its prescribed interval and renormalize the displayed simplex vector:
$$p\mapsto p+U_b-T,\quad c\mapsto c+\lambda,\quad
 R\mapsto R+Z_b,\quad t_j\mapsto t_j+[D_j-\lambda]_+,
 \qquad \lambda=\sum t_j D_j.$$
At a fixed point $\lambda=\max D_j$ and each positive $t_j$ attains
it: if the sum of positive corrections were positive, each $t_j>0$ would
have $D_j>\lambda$, impossible for their average. Brouwer applies in
finite dimensions. In particular $0<R<2/5$ forces $Z_b=0$.

## Bounds independent of the allocation

Write $S_j$ for survival of 0 and 1 through earlier dates, $S_e$ for
their whole survival, and $L=\sum S_jr_j$. Direct summation gives
$$Z_b=S_e Z_e+\sum S_j(g_j/6-f_j/5)-(7/5)L.$$
Since $\sum g_j\le G$, $\sum f_j\le3F$ and player 2's survival is at
most $S_j$, eliminating $L$ gives
$$ U_b+{10\over7}Z_b\le U_e+{10\over7}Z_e+{17\over42}G+{9\over14}F
 =(1-l)\left[5p(1-s)+{37\over42}s\right]. \tag{1}$$
Also $1-S_e\le3L+G/6+F/2\le3L+3p$. If $Z_b\ge0$ we have
$1.4L\le S_e Z_e+G/6$. Here $Z_e\le55/199<0.28$ (the maximum occurs
at $p=1/12,c=1$), $G/6\le1/12$. Thus
$L\le S_e/5+5/84$, $S_e\ge 1-1/4-3L$, implying
$S_e\ge (3/4-15/84)/(8/5)>0.35$. Because $L\ge R S_e$,
these imply $R<2/5$. The upper $R$ face is impossible at every fixed point.

At $c=0$ we have $F=4p,G=6p,Z_e=0$. If $Z_b\ge0$, then
$L\le5p/7$, $S_e\ge1-3p-3L$. The exact core identity
$F'-f=f/3+F'(1-(1-y)(1-r))$ gives
$$
 {1\over5}\sum S_j f_j\ge {12p\over5}
 \left[(1-3p-3L)(1-2p)-3L-(3/4)^N\right].
$$
Indeed $\sum(y_j+r_j)\le3R+2p$ and $R S_e\le L$.
For $p\le1/12$ the right side is at least
$1.5p-1.2L-(12p/5)(3/4)^N>p-1.4L$ for large $N$.
This contradicts the displayed equation for $Z_b$. Thus $Z_b<0$, forcing
$R=0$ at a fixed point on this face. In fact for $R=0$ the same lower
bound on $\sum S_j f_j/5$ uses $S_e\ge1-3p$ independently of the sign
of $Z_b$, so $Z_b\le-p/4$ for large $N$. The earliest Quit offer is
$O(p(3/4)^N)$ since both cores there are that small at $R=0$; the constant
may depend on the fixed prices. Thus $\lambda>0$, excluding $c=0$.

At $c=1$ the whole race has $f=g=0$, every passive row of 3 pays
$-7r/5$, and the Quit offer equals $Q(r)$. $R=0$ is impossible since
$Z_b=Z_e>0$ there. Thus $Z_b=0$ at this boundary. At an interior $c$,
$\lambda=0$. Even if $R=0$, the earliest Quit inequality then implies
$Z_b\ge-O(p(3/4)^N)$, and the lower $R$ face requires $Z_b\le0$. In
all cases $|Z_b|=O(p(3/4)^N)$.

At $p=1/12$, (1) bounds $U_b$ strictly below $T$ for all sufficiently
large $N$: use $s\le1/16$ to get
$5/12+(37/42-5/12)/16<5/11$. This excludes the upper $p$ face.
For the lower face take $p_0$ sufficiently small and then $N$ sufficiently
large. The equation for $Z_b$ gives $L=O(p)$, hence $S_e=1-O(p)$ and
$R=O(p)$. The sums of all race hazards are $O(p)$, uniformly in $N$.
The exact equations for $f,g$ telescope to
$\sum g_j=G+O(p^2+p(3/4)^N)$,
$\sum f_j=3F+O(p^2+p(3/4)^N)$. Replacing each survival weight by one
costs $O(p^2)$ in the two passive sums. Hence (1) is sharp up to
$O(p^2+p(3/4)^N)$. Moreover $s/p$ stays bounded below for small $p$ and
large $N$. Otherwise along $p\to0,N\to\infty$ with $s/p\to0$ we
would have $l=0$, $F/p\to4,G/p\to6,Z_e/p\to0$. The equation for
$Z_b$ then gives $Z_b/p\le1-12/5+o(1)$, a contradiction.
The right side of (1) therefore exceeds $T=5p+O(p^2)$ strictly at the
small endpoint. The lower $p$ face is excluded. Consequently $U_b=T$.

If $c=1$, $Z_b=0$ gives $1.4L=S_e Z_e$. Here
$1-S_e=\sum S_j(3r_j-2r_j^2)\ge2L$. Thus
$$ T=U_b\le l+2L\le l+\frac{(10/7)Z_e}{1+(10/7)Z_e}.$$
After division by $p$ the right side is
$7/(15+19p)+550/(105+683p)$, decreasing. At $p=1/40$ it is
strictly below $5/(1-p)$, which increases. Thus $p<1/40$ at this boundary.
At the physically first positive $r$ the assigned Wait value is exactly
$Z_b=0$. The subsequent $Z'\le Z_e\le55/619$ since all native passive
receipts are nonpositive. Therefore $1.4r\le(1-r)(1-2r)(55/619)$,
which implies $r<1/16$. If $Q(r)\le0$, then
$\lambda=Q(r)-0\le0$, and the upper $c$ face forces $\lambda\ge0$.
If that condition fails, this fixed point instead supplies
$Q(r)>0$ at some $0<r<1/16$.

## Use of the finite fixed points

If the positive-offer alternative is impossible, we have $\lambda=0$.
Player 3 then waits optimally on each zero date and is indifferent on
each positive date. The two other mixers compare their true two offers and
player 2 waits optimally. The four seam mismatches tend to zero: the
cores are bounded by $O((3/4)^N)$, $Z_b=O((3/4)^N)$, and $U_b=T$.
To get a uniform strict deleted-survival bound, $p\ge p_0$ and $s$ is
bounded below along the sequence. Indeed if $s\to0$, compactness gives
$p\to p_*\ge p_0$, and the strict estimate at $c=0$ extends to
$s\to0$: with $|Z_b|\to0$ use $F=4p+o(1),G=6p+o(1),Z_e=o(1)$ in
the same lower bound, obtaining the same contradiction. Extract a subsequence
$p\to p_*$ for one target $\ell+[5p_* /(1-p_*)]e_2$.
Subdivide the two or three solo blocks with maximum microhazard tending
to zero. A pure deviating deadline has at most one exceptional microdate
and every full tour has rival survival at most $\max(1-p,1-s)<1$
uniformly. Iterating the true Bellman inequalities to the deadline or Never
therefore bounds the errors from the seams by their maximum divided by the
strict per-tour loss of survival. For each chosen finite period, geometric
absorption uniformly over deviations gives convergence of finite average
payoffs to the terminal comparisons. This is the original behavioral
uniform contract, including arbitrary row shifts.

## A diffuse correction of the one-positive-core race

Use the variable race from the W8 paper with its two diffuse terminal
anchors. In its parameter $t=p/(5+4p)$ one has
$$W_e=14t,\quad Z_e=16t,\quad U_e=0,\quad T=25t/(1-9t).$$
Keep core 0 at zero. Write $a=A-2$, $d_0=(a-1)/12$. With incoming
$W>0$ for core 1 and incoming $Z=Wd$ for 3, choose $e=r/w\ge0$,
$x=(e+1/6)w$, $y=2r$ and
$$
 w=\frac{2W}{2+W(2e+1/6)+\sqrt{4+4W(2e+1/6)+W^2/36}}.
$$
This is the positive solution of $w=W(1-x)(1-r)/2$. The row-3 tie
equation and its new payoff ratio $b$ are
$$ d=\Phi(e):=\frac{1-r}{1-2r}
 \big[d_0+(7/5+h+2kx)e/2\big],\qquad b=a/6+(h+2kx)e.$$
Row 2's update is $U_1=2r+w/6+(1-x)(1-2r)(1-r)U$.
The earlier proof demanded $b\ge d_0$. Here $b\ge0$ suffices. Immediately
before this race date, insert a diffuse solo-0 block with aggregate
$$l=\frac{w(d_0-b)_+}{1+6d_0+w(d_0-b)_+}.$$
Core 0 has zero through the block, the other values are nonnegative there
and the new data are
$$ W_{new}=(1-l)w-6l,\quad d_{new}=\max(b,d_0),\quad
 U_{new}=l+(1-l)U_1 .$$
Indeed if $b<d_0$, then $W_{new}=w(1+6b)/(1+6d_0+w(d_0-b))>0$
and $(1-l)wb+l=d_0W_{new}$. In either case $W_{new}\le W/2$.

The [edge checker](../experiments/CODEX_PRICE_SIMPLEX__W8_VARIABLE_EDGE.cpp)
certifies a finite cover by parameter boxes. On each variable-race box it
chooses $t_u=1/72$ or $1/144$ and starts at $d=8/7$ for every
$0<W\le14t_u$. Each interval step finds $E$ with
$$ r(E)<1/2,\qquad
 h+7/5+2\min(0,k)(x(E)+r(E))>0,\qquad \Phi(E)\ge d.$$
Together with $d\ge d_0>0$ this gives a unique solution on $[0,E]$.
In fact $x/(1-x)=r/(1-r)+W/12$, giving $0<dx/dr\le1$.
Both $r$ and $x$ increase with $e$ and $W$, and $w$ increases with $W$
and decreases with $e$, as follows from $w=W(1-x)(1-r)/2$ and $e=r/w$.
The derivative of $(h+7/5+2kx)r$ in $r$ is at least the displayed
positive bound. The numerator is nonnegative since it starts at zero.
The reciprocal $1/w$ and the exterior factor $(1-r)/(1-2r)$ increase,
with $d_0>0$. This proves strict increase of $\Phi$. Its smallest root
is continuous, including $e=0$ when $d=d_0$, and independent of the
choice of enclosing $E$. Compactness and uniqueness give one-sided
continuity at bracketing endpoints. The expression for $w/W$ also gives
the continuous field limit at $W=0$ used in the enclosures.

The checker bisects upper and lower bounds for $e$ using enclosures of
$\Phi$. If an interval straddles the required value, it retains the
previously proved outer endpoint on that side. It verifies $b\ge0$ over
the resulting interval and propagates the corrected state. After at most
eight steps on each initial $W$ subdivision, it certifies an invariant
region $W\le W_*$, $d_0\le d\le D$ by one more such step for the whole
region. The bound $W_{new}\le W/2$ supplies its $W$ invariance.
All hazard-ratio bounds are finite, so $\sum w,\sum r,\sum l=O(t)$, and
every tail after $n$ prepends has size $O(2^{-n}t)$ uniformly. This
makes the limiting passive payoff $R(t)$ of 2 continuous.

For completeness, the exact first-order sums, in reverse order over all
rows including the corrections, are
$$
 14t=\sum w+6\sum l+O(t^2),\quad
 16t=(7/5)\sum r-\sum w/6-\sum l+O(t^2),\quad
 R(t)=2\sum r+\sum w/6+\sum l+O(t^2).
$$
Telescoping $W$ and $Z$ costs $O(W^2)$ at each input, whose square
sum is $O(t^2)$. For the passive payoff all receipts total $O(t)$ and
survival through the whole small race differs from one by $O(t)$.
Thus its total error is also $O(t^2)$.
Eliminating the sums gives $R(t)/t\to599/21>25$.
For an upper bound on the as-yet-unprepended prefix at any state $(W,Z,U)$,
the same telescopes with nonnegative $Z$ give
$$
 \sum w+6\sum l\le W,\qquad (7/5)\sum r\le Z+\sum w/6+\sum l.
$$
Each race reduces $W$ by at least $w$ and each correction reduces it by
at least $6l$. In the $Z$ sum the deleted survival factors charge a
nonnegative loss, including at every correction. Thus the final passive
payoff is at most $U+(10/7)Z+(17/42)W$. Applied from the start this
bounds $R(t)$ by $(599/21)t$, strictly below $T$ at $t=1/72$. For a
box using $1/144$ the checker propagates at most ten rows at that endpoint
and verifies $U+(10/7)Wd+(17/42)W<T$. Continuity supplies a fixed
$t>0$ with $R(t)=T$. Truncation has a vanishing seam. The distinct terminal
solo owners 2 and 3 have fixed positive aggregate probabilities, and the
same uniform deadline, Never and finite-horizon argument gives an original
uniform equilibrium in this case.

## Cover of all remaining prices

By the reviewed W8 results it suffices to take $0<A<16$, $-8<B<0$,
$-3/5<C<3$, $B+C>-21/5$, and $h<2/5$. Equivalently the last
stationary lower bound gives $h+k+7/5>0$. If $h\ge0$, $k\ge0$, the
diagonal criterion in the [triple-arm paper](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md)
applies at $r=1/9$: $Q$ is nonnegative throughout and
$(7/5)r/[(1-r)(1-2r)]=9/40>2035/10183$. For $h<0$, the simplex
alternative $Q(r)>0$ at $r<1/16$ requires $k>0$, $h>-k/8$.
Using $C=k+(A+h-14/5)/2<3$ gives
$k<(16/15)(22/5-A/2)<47/10$ and $h>-3/5$.
For $0\le h<2/5$, $k<0$ gives $k>-9/5$. Hence it is enough to
cover the entire rational box
$$
 0\le A\le16,\qquad -3/5\le h\le2/5,\qquad -9/5\le k\le47/10.
$$
The checker bisects it using the exact coordinate change above.
Its other accepting tests are the previously proved stationary comparisons,
the simplex condition $h+\max(k,0)/8\le0$, the diagonal criteria
$h\ge2/5$ or $h\ge0$ and $h+2k/9\ge0$, and the limiting $01$-race
guard. For the last guard use $q_1/q_0\ge4/5$, $q_1<1/200$,
$B\le6/5$ in its exact divided offer. Its checked sufficient condition
is $(A-1)+(4/5)(B-6/5)+\max(0,k-42/25)/200\le0$.
An interval accepted on the $B\ge0$ face uses the reviewed W8 quadrant.
To reproduce both the subdivision and the race validation, run
```sh
c++ -std=c++17 -O2 math/experiments/CODEX_PRICE_SIMPLEX__W8_VARIABLE_EDGE.cpp -o /tmp/w8edge
/tmp/w8edge
```
It accepts 82 stationary or previously covered boxes, 50 by the simplex
condition, 23 by the diagonal, 62 by the $01$ guard, and respectively
134 and 43 by the corrected variable race at the two upper endpoints.
The accepted boxes cover their closed parent by recursion. All interval
endpoints are integer multiples of $10^{-9}$; products, divisions and
square-root endpoint checks use signed extended integer arithmetic.
Floating point seeds the integer square root, whose two bounding
comparisons are then checked in extended integer arithmetic.

This proves existence throughout the three-dimensional space at the
specified additive base, with arbitrary original own levels. The following
extension concerns further original higher rewards. Unrestricted W8 remains
open. No Lean build or formal proof was performed.

## Joint variation in six further higher rewards

Let $T$ range over $02,12,012$, in this order. In row 3 add a common
arbitrary real multiple of $(68,-41,27)$ to the three passive entries
$Z_3(T)$ and to the three participating entries $Z_3(T\cup\{3\})$.
In addition decrease the three passive entries and increase the three
participating entries independently by any finite nonnegative amounts.
These perturbations preserve the existence conclusion for *every*
$A,B,C$ at the additive base. The other 35 centered higher entries
and the singleton matrix remain fixed. This extension has a directly
checkable strategy-level reason.

On a stationary date with core hazards $x,y$ and player-2 hazard $z$,
the coordinated shift adds the same $u z(68x-41y)$ to the immediate
Quit offer and the unnormalized passive receipt. This vanishes on the
full stationary ray, whose ratio is $68x=41y$. On its continuation
with player 1 sure the denominator of the perpetual-Wait receipt is
one, so the shift cancels from the comparison. On the full path the
separate one-sided changes can only raise the sign of Quit minus perpetual
Wait. At each fixed finite modification the sign near blank still starts
strictly negative by the unchanged first-order passive singleton receipt;
the changes contain at least two rival hazards. Thus any former nonnegative
endpoint test on the full path still gives an equilibrium by continuity.
The remaining stationary and pure comparisons use $z=0$.

On every physical core race and $01$ arm player 2 waits. On a $23$ pair
date both core players wait. As a result none of the six entries affects
the payoff of player 3, even under a complete unilateral replacement.
The same holds on every diffuse solo block. The other recipients are
unchanged. This verifies the argument for both the earlier quadrant
proofs and the two constructions above.

## A limit of direct extension to every completion

There are W8 completions on the same singleton matrix for which stationarity
still fails but the core ties used in the simplex proof cannot carry positive
values backwards from the closing solos. For an exact example take original
own levels all one. Keep the additive passive rows. On every participating
coalition give each core recipient $i=0,1$ **one half** of the corresponding
passive sum $\sum_{j\in S}G_{ij}$. Retain the original participating factors
of 2 and 3 with $A=B=C=0$. For either core, when the immediate passive
numerator is $b$ and rival survival is $H$, a mixed tie requires
$f=b/2=b+Hf'$, equivalently $f=-Hf'$. No strictly positive successor
can give a nonnegative mixed value on a proper core date. At a nonblank
stationary equilibrium the sign comparisons remain precisely the old box
complementarity signs, since $1/(1-H)>1/2$ whenever there is a positive
rival. A sole quitter has a hostile outsider. The sign census in the
[nonmatching return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)
excludes such profiles. Blank is also unstable at own levels one.

This example itself admits an exact equilibrium. At the first date prescribe
the hazards
$$ (22/41,\ 1,\ 34/205,\ 29/41). $$
After any blank prescribe player 0 to quit surely on the next date and
all other players to wait. Direct substitution gives $b_0=b_2=b_3=0$,
so all three facing the sure 1 are indifferent regardless of their row's
participating factor. Row 1 has $b_1=74/205$ and $H_1=38988/344605$.
A withdrawing 1 obtains at most $-3$ in the punishment because waiting
or joining the sure 0 then pays respectively $-6$ or $-3$ in native units.
Thus waiting at the first date earns at most $b_1-3H_1<b_1/2$, its
prescribed Quit offer. All unilateral replacements absorb by date two.
The native payoff is the three indifferent values zero and $37/205$ for
1, plus the respective own levels for the original game. The same calculation
works when row 1's participating factor on the passive sum is any
$\theta\in[62197/179161,1]$: replace $-3$ by $-6\theta$ and
$b_1/2$ by $\theta b_1$. This shows why an argument on arbitrary higher
rewards needs to allow strategies beyond the positive-core races.

## A higher-reward sector at all singleton magnitudes

There is also a route through all twelve strict W8 singleton magnitudes.
Use the general labels of the [nonmatching return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md):
the two core diagonals vanish, mutual hostility entries are $-a,-b$,
the receipts of 0,1 from 3 are $A_*,B_*>0$, the receipts of 2 from
$0,1,3$ are $L,M,-K$, and those of 3 from $0,1,2$ are $E,-J,H$.
Assume passive rewards on each subset of $013$ available to a quiet
recipient are additive in its singleton receipts. For each core owner,
on $013$ use any fixed real multiple of that same sum for its participating
reward. Keep the seven participating rewards of 2 against nonempty
subsets of $013$ nonpositive and the three participating rewards of 3
against nonempty subsets of $01$ nonnegative. The remaining higher
rewards and all original own levels are arbitrary. These hypotheses imply
ordinary original equilibrium existence for every choice of strict W8
singleton magnitudes.

Indeed the cited necessity (N) permits assuming positive
$u=JA_*/a-EB_*/b$ and $v=LB_*/b+MA_*/a-K$; the latter follows from
its strict inverse-column test. On the ray
$$ (q_0,q_1,q_2,q_3)=((B_*/b)y,(A_*/a)y,0,y) $$
both offers of the two cores vanish when their continuations are zero.
The passive receipts of 2 and 3 are exactly $vy$ and $-uy$, and their
Quit offers have the prescribed opposite signs. If a core first reaches
one at $y_*\le1$, its deleted survival factor for recipient 3 tends to
zero. Hence at a proper $y<y_*$ sufficiently near this endpoint,
$Q_3(y)-P_3(y)>H_3(y)\max(E,H)$. The [arbitrary-magnitude two-zero
race](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#the-two-zero-arm-at-arbitrary-singleton-magnitudes)
now yields the stated original equilibrium.

Otherwise player 3 first reaches one. Prescribe that endpoint on date zero;
on any blank prescribe only 1 to quit uniformly over the next $n$ dates.
Every recipient other than 3 faces the sure 3. The two cores have equal
zero offers, and 2 prefers waiting since $v>0$. If 3 rejects its sure
opening, its native unconditional first-date receipt is $-u<0$.
On a blank its subsequent best payoff is at most
$\max(0,Z_3(13))/n$: a deterministic deadline earns zero upon beating
the solo 1, the negative singleton upon losing, and can tie with probability
at most $1/n$. Never also earns the negative singleton. Taking $n$
large makes the full Wait offer strictly negative, whereas joining gives
$Q_3(1)\ge0$. Every unilateral replacement absorbs within the common
finite window. This proves the sure-opening case directly without any
size bound on the three joining rewards of 3.

This all-magnitudes argument leaves the higher-reward sign and
proportionality conditions explicit. It has not received independent review.
