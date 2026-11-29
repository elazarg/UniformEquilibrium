# Two unrestricted joining rewards on the witness-eight return

**Theorem (ordinary mathematics).** On the witness-8 table below,
vary any of the three joining rewards received by player 3 against players 0 and 1.
If the changes at its two pair rewards have the same weak sign, its triple reward can
take any independent real value. This includes two complete price planes: fix either
pair reward at its base value and vary the other pair reward and the triple over all
of $\mathbb R^2$. The same statements hold on an open neighborhood in all 53 other
centered coordinates of the table. All four original own singleton levels may take
arbitrary real values.

At the literal additive base, a continuum of three- and seven-date calendars
also covers every $A\le0$, $B\ge0$ with unrestricted $C$. Only $0<A<16$,
$-8<B<0$, $-3/5<C<3$ remain possible failures in this three-price space. The additive center itself requires unbounded periods at positive own levels;
open families with the same requirement accumulate at this center. A variable three-player race also solves an open region in the three-price
space with opposite pair signs, including a point where every stationary profile,
every sure equilibrium opening and both specified earlier races fail. These
results leave the whole sign class open. A separate exact three-date equilibrium
persists on a full-dimensional open set around $(-8,3/2,-1/2)$, where the
nonnegative three-player races and the single positive-core date fail.

The [first independent review](../feedback/ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN__BY_ASTRA_TRIPLE_ARM.md)
checks the aligned price regions and the variable race.
The [second independent review](../feedback/ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN__BY_ASTRA_CONSENSUS_PAYOFF.md)
checks the additional full quadrant against the proof version identified there.
The final section reports a separate numerical search in the remaining region.

## Stationary comparisons on the original table

Four players use independent private stopping times; live and perpetual play pay
zero. Write $r_i(S)=\ell_i+Z_i(S)$ on finite nonempty exits, with $Z_i(i)=0$. Use
the matrix and factors of the [nonmatching return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md),
in its labeling:
$$
G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix},
\qquad v=(3,1,1,2).
$$
Passive rewards are $\sum_{j\in S}G_{ij}$; participating rewards are
$-v_i\sum_{j\in S}G_{ij}$. Change $Z_3(03),Z_3(13),Z_3(013)$ by $A,B,C$,
respectively. Write $b_i=(Gq)_i$ and $H_i=\prod_{j\ne i}(1-q_j)$ at stationary
hazards $q$. For players 0,1,2 the immediate Quit offer is $-v_i b_i$ and
perpetual Wait pays $b_i/(1-H_i)$ whenever $H_i<1$. The row-3 change of
its immediate Quit offer is
$$
 E=(1-q_2)[q_0(1-q_1)A+(1-q_0)q_1 B+q_0q_1 C].
$$
Its sign of Quit minus perpetual Wait is the sign of
$E-D$, where $D=b_3(2+1/(1-H_3))$.

If $C\le-3/5$, the sure pair $01$ is an exact equilibrium: the two
members strictly prefer joining, the passive receipt of 2 is 4 against its
joining offer $-4$, and the passive receipt of 3 is $-1/5$ against its
joining offer $2/5+C$. Otherwise $C>-3/5$.

Use first the full stationary ray $q=t(41/49,68/49,12/49,1)$ for
$0<t\le49/68$. The first three rows of $Gq$ vanish and $b_3=(37/245)t$.
For every fixed finite price triple, $E-D$ is strictly negative near
blank, since $E\to0$ while $D$ has a positive limit. Continue from this ray's
endpoint with player 1 sure:
$$
 q_3=z,\quad q_1=1,\quad q_0=5z-3,\quad q_2=(4z-2)/5,
 \qquad 49/68\le z\le4/5 .
$$
Here $b_0=b_2=0$, while $b_1$ begins at zero and decreases strictly, making
sure Quit optimal for 1. At the endpoint $q=(1,1,6/25,4/5)$ and $b_3=19/25$.
Reversal or equality of the row-3 comparison anywhere on the joined path gives
an exact stationary equilibrium. The pure actions used by a mixer then have equal
value, every sure or quiet owner uses an optimal action, and geometric rival
absorption makes the Bellman comparisons valid for every deadline and Never.

If this path fails, the endpoint gives $C<3$ since $E=(19/25)C$, $D=57/25$.
On the full ray at $t=1/5$, divide $E<D$ by $q_0(1-q_1)(1-q_2)$ and use
$C>-3/5$. This gives
$$
 A+\lambda B<M,\qquad
 \lambda=4624/2419>19/10,\qquad
 M=24292462465269/17734413647735<137/100.
$$
Indeed, the coefficient of $C$ before this substitution is $68/177$.

## Every date of the original growing-period return

The two solo blocks and the decaying $01$ arm of the cited return determine
their prescribed values independently of all three changes. The only new guard
is the one for player 3 on the arm. The following exact bounds handle every date.

Let $Y$ range from $1/100$ to $11/1000$ and put
$$
 X=1375Y/(810+98Y),\quad s=6(2Y-X)/7,\quad
 p=(Y+2s/3)/(1-s),\quad T=5p/(1-p).
$$
These are proper probabilities $s,p$ and positive values $X,Y,T$.
They give $X=(4p(1-s)-5s)/2$, $Y=p(1-s)-2s/3$ and
$4s+Y-(6/5)X-(14/25)XY=0$, precisely the player-3 seam.
With $K_2=14/5$, the remaining seam is
$$
 T=R=(Y+3X+(14/5)XY)/[(1+X)(1+Y)].
$$
At the two rational endpoints $T-R$ equals
$-1820558401/11097231792201$ and $274126087279/5291982714251421$.
Choose any zero between them. This same choice works on all price triples
using the return.

For $n=0,1,\ldots$ in reverse construction order, the two hazards are
$$
 q_1=\frac{(1/4)(3/4)^n X}{1+X(1-(3/4)^{n+1})},\qquad
 q_0=\frac{(1/2)(1/2)^n Y}{1+Y(1-(1/2)^{n+1})}.
$$
Thus $q_1<1/200$ and $r=q_1/q_0\ge(X/Y)/(2(1+X))>4/5$.
By the zero-3 seam, the assigned passive value less the *additive* immediate
Quit offer equals $q_0+(6/5)q_1+(42/25)q_0q_1$. With the price changes included,
the precise quiet inequality after division by $q_0$ is
$$
 (1-q_1)A+r(1-q_0)B+q_1 C\ \le\ 1+(6/5)r+(42/25)q_1.
$$
If $A,B\le0$, the left side is at most $3q_1$. If $A,B\ge0$, the bound
$A+\lambda B<M$ gives an upper bound of
$M\max(1,r/\lambda)+3q_1$. For $r\le\lambda$ this is at most
$1.37+3/200<1+(6/5)(4/5)$. For $r\ge\lambda$ it is at most
$(1.37/1.9)r+3/200<1+(6/5)r$. Both bounds are strict.

Player 2's passive pair and singleton receipts are positive and its three
joining rewards against $0,1,01$ are negative. The other indifferences, the
nonnegative solo-block interpolations and the two fixed solo aggregates
are those in the cited return. The section “Finite ordinary profiles and
complete unilateral responses” of that proof now applies: truncate the pair
arm, subdivide the solo aggregates and repeat in physical order. Every
deleted-player survival per period is at most $\max(1-p,1-s)<1$ uniformly in
the truncation and mesh. The seam defect tends to zero, and each pure
deadline incurs at most one solo microhazard error. Thus the fixed original
target on this branch is $\ell+T e_2$, with unrestricted behavioral
deviations and all sufficiently long finite horizons. Prices stay fixed while
the accuracy tends to zero.

## A bounded residual on all three prices

Still assuming the full path and pure opening fail, the additional three-player
ray $q=t(1,2,0,1)$, $0<t\le1/2$, has $b_0=b_1=0$, $b_2=2t>0$, and
$b_3=-(7/5)t$. Here $E-D>0$ near blank for every fixed finite price triple.
If the sign reverses or equality occurs, a stationary equilibrium follows as
before. Otherwise at $t=1/2$ we obtain $B+C>-21/5$; at $t=1/4$ we obtain
$A+3B+C>-252/25$. At the unextended full ray's endpoint the failed comparison
gives $27B+41C<77367/2870$ (the value is $41\cdot1887/2870$).
Together with $-3/5<C<3$ and $A+\lambda B<M$, these inequalities imply
$$
 -20<A<16,\qquad -8<B<2,\qquad -3/5<C<3 .
$$
For instance $B>-21/5-3=-36/5$, so $A<M+(36/5)\lambda<16$.
Together with the preceding construction, only opposite strictly signed
pair changes inside this box remain possible failures on the entire
three-price space. This bounds the unresolved set; it gives no infeasible
table.

## An explicit point still missed by these constructions

At the center take $(A,B,C)=(6,-3,0)$ and all $\ell_i=1$. On the initial
construction-order pair row of the displayed arm, $r<0.86$ since
$r=(X/Y)(2+Y)/(4+X)$ and $X/Y<1.7$. Its adjusted left side is at least
$6(1-1/200)-3(0.86)>3.3$ against a right side less than
$1+(6/5)(0.86)+(42/25)/200<2.1$. Thus the displayed arm fails at this point.

There is no exact stationary equilibrium or sustainable sure opening on this
table. Here is a direct census for the last assertion as well as the stationary
one. For the first three recipients, which still have their complete additive
rows, impose $b_i\ge0$ at $q_i=0$, $b_i=0$ at proper mixed hazards, and
$b_i\le0$ at $q_i=1$. At any stationary equilibrium with an acting rival
these are precisely their necessary comparisons. A sole acting player has
$b_i=0$ anyway. At any opening containing a sure quitter, each of these
recipients facing a sure rival must obey the same comparisons from its
one-date offers. A sole sure recipient among $0,1,2$ can earn at least
zero in native units following any blank after refusal: its constant hazard
$1/(1+v_i)$ gives zero expected native absorption receipt on each date,
against every continuation. Thus its necessary inequality
$-v_i b_i\ge b_i$ is again $b_i\le0$. That guarantee absorbs and restores
the original own level even after a deviation.

With player 3 unconstrained, the complete set allowed by these three rows
consists of blank and the following seven closed segments. In the first
column $*$ means impose the equality on that recipient, including endpoints.

| Status on $0,1,2$ | First endpoint | Second endpoint |
| --- | --- | --- |
| $*,*,0$ | $(0,0,0,0)$ | $(1/2,1,0,1/2)$ |
| $*,1,0$ | $(1/2,1,0,1/2)$ | $(1,1,0,1/2)$ |
| $1,1,0$ | $(1,1,0,1/2)$ | $(1,1,0,0)$ |
| $*,*,*$ | $(0,0,0,0)$ | $(41/68,1,3/17,49/68)$ |
| $*,1,*$ | $(41/68,1,3/17,49/68)$ | $(1,1,6/25,4/5)$ |
| $1,1,*$ | $(1,1,6/25,4/5)$ | $(1,1,1,4/5)$ |
| $1,1,1$ | $(1,1,1,4/5)$ | $(1,1,1,1)$ |

The table can be reproduced by this rational elimination. For each of the
$3^3$ choices of status, take three linear equalities, $q_i=0, q_i=1$ or
$G_i q=0$ as indicated. These have rank three: for one mixed owner use its
nonzero coefficient of $q_3$, for two use their reciprocal off-diagonal
entries, and with three use the minor 136 above. Intersect the affine line
with each $q_j=0,1$ and each $G_iq=0$, skipping dependent four-equation
systems. Keep only solutions in the unit cube obeying the displayed three
row comparisons according to the fixed status. The convex hull of the
retained points is the status segment. This gives exactly the two endpoints
listed in each row; every unlisted status has no solution or only blank.

On the first group of three segments $E-D$ is strictly positive away from
blank. In the open ray this follows from $E=-6t^2$ and
$D\le-(21/5)t$, $t\le1/2$. On the second and third segments
$E-D=3/5$ exactly. On the second group it is strictly negative away from
blank. In the full ray
$$
 E/t=(1-12t/49)[6/7-(8364/2401)t],\qquad
 D/t=(37/245)[2+1/(1-H_3)].
$$
For $t\le1/12$, the bound $1-H_3\le(121/49)t$ gives $D/t>6/7$.
For $1/12\le t\le1/8$, the same bound gives $D/t>0.79$ while $E/t<0.57$.
For $t\ge1/8$ the positive part of $E/t$ is less than $111/245\le D/t$.
On the remaining three segments $b_3>0$ and $E\le0$ (both pair-price
terms vanish once 0 and 1 are sure). Thus 3 strictly prefers quitting in
the first group and waiting in the second. Its prescribed action cannot
be optimal, because $q_3<1$ throughout the first group and $q_3>0$
on the nonblank second group. Blank gives a profitable own-singleton
deviation. At any sure opening in the table, 3 necessarily faces a sure
rival, so the same strict comparison already applies on the first date.

This point excludes the specific return, every stationary equilibrium, and
every sure equilibrium opening. Other joint-date constructions and
unbounded nonperiodic profiles have not been excluded.

## A variable three-player race in the mixed-sign interior

The [equal-hazard three-player return](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md)
gives equilibrium at $(6,-3,0)$. The following different construction handles a region
where the diagonal three-player offer is negative even at arbitrarily small hazards.
Its central example is $(A,B,C)=(7,-5,2)$.

Put $a=A-2$, $h=14/5+A+2B$, $k=C-A-B$, $d_0=(a-1)/12$ and
$D_0=\max(8/7,a/6)$. Assume the original additive base outside the three prices.
The following tests suffice:
$$
 a>1,\qquad d_0\le8/7,\qquad h+2|k|<0,\qquad h+7/5>3|k|,\qquad
 a/6+(h-2|k|)\frac{2(D_0-d_0)}{h+7/5-2|k|}\ge d_0.
$$
At $(7,-5,2)$, these give $a=5$, $h=-1/5$, $k=0$, $d_0=1/3$ and
$D_0=8/7$. The last left side is $5/6-17/63>1/3$, so a full open
neighborhood in the three prices satisfies the tests.

In reverse construction order start at $T e_2$, prepend solo 3 of probability
$p=T/(5+T)$, then solo 2 of probability $s=4p/(5+4p)$. Write
$t=p/(5+4p)$, so $T=25t/(1-9t)$. The resulting values are
$(0,W,0,z)$ with $W=14t$ and $z=16t$. We take $0<t\le1/14$.
In each preceding race row use $(x,2r,0,r)$, where $0<r<1/2$ and
$x=r+w/6$. Player 0 has both offers zero. For player 1 to be indifferent
with current value $w$ and child value $W$, set
$$
 w=\frac{6W(1-r)^2}{12+W(1-r)}=\frac{W(1-x)(1-r)}2.
$$
The two row-3 offers are $Q=h r+(a/6)w+2kxr$ on Quit, and
$P+(1-x)(1-2r)z$ on Wait, where $P=-(7/5)r+w/6$. Therefore with $d=z/W$,
its exact tie equation is
$$
 d=\frac{1-r}{1-2r}\left[d_0+\frac{h+7/5+2kx}{2}\frac r w\right].
$$
The new assigned ratio is $Q/w=a/6+(h+2kx)r/w$.

For each $W>0$, the right side of the tie equation increases continuously
from $d_0$ to infinity. Indeed $x/(1-x)=r/(1-r)+W/12$, so $0<x'(r)\le1$.
The derivative of $(h+7/5+2kx)r$ is at least $h+7/5-3|k|>0$.
Also $1/w$ and the outer factor increase. For $d\in[d_0,D_0]$ there
is a unique continuous solution, allowing $r=0$ at $d=d_0$, and
$$
 r/w\le2(D_0-d_0)/(h+7/5-2|k|).
$$
The tested inequalities put the new ratio in the same interval, since
$h+2kx<0$. The initial $d=8/7$ is admissible. Repeating gives genuine
nonnegative annotations with both $W$ and $z$ tending to zero in reverse order:
$w\le W/2$, $z\le D_0W$ at each input. Exact ties at $r=0$ still protect
unplayed actions. Player 2's passive numerator is $x+r=2r+w/6>0$, and its
Quit offer equals the negative of that receipt. Thus its assigned wait is
optimal with every nonnegative continuation. Every player participating on a
race date has the exact compared offer for the same physical continuation.

Let $R(t)$ denote the limiting passive payoff of 2 after all preceding
race rows. It exists and is continuous on $0<t\le1/14$. Each additional
row changes the value by at most a table-dependent constant times its
hazard sum, and $x+3r=O(W)$ with $W$ halving at every step. Thus the series
of errors converges uniformly. For its derivative at zero one only needs
the following first-order sums over the reverse-order rows, writing
$W_{\rm end}=14t$, $z_{\rm end}=16t$ for the values after all physical
race dates. The identities for $w$ give $W-w=w+O(W^2)$, so
$\sum w=W_{\rm end}+O(t^2)$. Telescoping the row-3 identities gives
$$
 (7/5)\sum r=z_{\rm end}+\tfrac16\sum w+O(t^2).
$$
Here $(1-(1-x)(1-2r))z=O(W^2)$ and the input sequence has square sum
$O(t^2)$. All conditional first-exit survival weights through this race
are $1+O(t)$ as $t\downarrow0$. Hence
$$
 R(t)/t\longrightarrow 2(16+14/6)/(7/5)+14/6=599/21>25.
$$
At $t=1/14$, $T=5$ and $R(t)\le4$ since player 2's largest passive reward
on the race is 4. There is a fixed $t>0$ with $R(t)=T$. Truncate the race
and repeat the resulting physical period with the two subdivided solo blocks.
Its mismatches in rows 1 and 3 tend to zero geometrically; the row-2 seam
converges by the same hazard bound. Distinct solo owners 2 and 3 give a common
strict deleted-survival bound below one. The terminal and uniform conclusions
follow by the deadline and Never argument above. A vanishing positive
initial annotation for player 3 is permitted at the truncation even though
the target coordinate is zero.

**Thirty-two further higher rewards can vary without size bounds.** In the
variable race theorem itself, all 21 nonsingleton entries of rows 0,1,3
on coalitions containing 2 are free in both directions. Its race rows
prescribe 2 to wait; an exceptional offer at a solo-2 microdate costs only
the single-date table bound times the mesh. Additionally one can independently
increase any or all four passive nonsingleton rewards of row 2 and decrease
any or all seven of its participating nonsingleton rewards from their
additive values, by arbitrary finite amounts. All three movers' recursions
remain exact. The new passive per-row contribution of 2 is at least
$2r+w/6>0$, while its new immediate offer is at most the original
$-(2r+w/6)$. Every passive adjustment concerns exits requiring at least
two simultaneous actions, so its total effect on $R(t)$ is $O(t^2)$
at the fixed table. The coefficient $599/21$ is unchanged.

For the upper crossing in this extension let $t$ increase to $1/9$:
the inequalities on $d$ and $r/w$ apply at every $W>0$, uniformly up to
$W=14/9$. Thus $R(t)$ remains continuous and bounded by the maximum
absolute passive reward at this table, while $T=25t/(1-9t)$ tends
to infinity. This proves the extended existence statement even when the
old cap 4 on the passive payoff is exceeded. The stationary and
sure-opening exclusions below concern the original specified completion.

The example $(7,-5,2)$ separates this construction from the earlier mechanisms.
The $01$ guard fails at $n=0$ since its left side exceeds
$7(1-1/200)-5(0.86)>2.6$. On the diagonal $013$ race $(r,2r,0,r)$
the immediate offer of 3 equals $-r/5$ whereas the required child value
for indifference is $(6/5)r/[(1-r)(1-2r)]>0$: no two nonblank
diagonal race dates can be adjacent with these indifferences.

The entire seven-segment census still excludes exact stationary profiles
and sustainable sure openings at this example. On the full ray
$E/t=-(53/49)(1-q_2)<0<D/t$. On its continuation with $q_1=1$
and $q_0$ proper the difference $D-E$ equals
$(28q_0^2-58q_0+49)/25>0$. When $q_0=q_1=1$ on the two remaining full
segments, $D-E=14q_2-13/5>0$ since $q_2\ge6/25$.
On the proper triple ray $E/t=-3$ while $D/t\le-21/5$.
On its extension with $q_1=1$ and $q_0$ proper the difference
$E-D=4q_0-7/5$ is strictly positive; at $q_0=q_1=1,q_2=0$ it is $13/5$.
The same first-date comparisons and positive-own exclusion of blank apply.

### A triple missed by both three-player races

At $(A,B,C)=(9,-13/2,5/2)$ both versions of this $013$ arm fail even
if the optional solo-0 block is allowed. Here $a=7$, $h=-6/5$, $k=0$.
At the end of the arm the solo-2 and solo-3 aggregates above, followed
in reverse construction order by an optional solo-0 aggregate of
probability $l$, leave $W=14t(1-l)-6l$ and $z=16t(1-l)+l$. In any
proposed such return $T\le4$ by player 2's largest passive reward and
the value $l$ left by these solo dates. Consequently $W\le14t\le1$
and $z/W\ge8/7$ whenever $W>0$.

Every proper reverse row with $W>0$ must satisfy the exact identities
$$
 d=\frac{1-r}{1-2r}\left(\frac12+\frac{r}{10 w}\right),\qquad
 d'=\frac76-\frac65\frac r w.
$$
A second preceding row requires $d'\ge1/2$, hence $r/w\le5/9$.
Then $w\le W/2$ gives $r\le5/18$, and the first identity gives
$d\le(13/8)(5/9)=65/72<8/7$, a contradiction. This rules out even two
such proper rows on the indicated solo close. If $W=0$, $q_0=r,q_1=2r$;
then the immediate offer $-6r/5$ is negative, whereas its required child
value $(r/5)/[(1-r)(1-2r)]$ is positive on each nonblank proper row.

The earlier $01$ arm also fails at $n=0$: its adjusted left side is at
least $9(1-1/200)-(13/2)(0.86)>3.3$. All stationary profiles and sure
equilibrium openings fail at positive own levels. Indeed $k=0$ gives the
adjustment $E=(1-q_2)(9q_0-(13/2)q_1)$. On the full ray its sign is
negative. The continuing proper-$q_0$ segment has
$25(D-E)=36q_0^2-110q_0+167/2>0$ on $[41/68,1]$. The remaining full
segments have $D-E=(29/2)q_2-31/10>0$ at every $q_2\ge6/25$.
On the proper triple ray $E/t=-4$ exceeds $D/t\le-21/5$.
On its next segment $E-D=6q_0-29/10>0$ for $q_0\ge1/2$; on its final
segment $E-D=31/10>0$. The seven-segment census therefore applies again.
A single $013$ date with both core payoffs positive gives equilibrium on an open
neighborhood of this point, by the [positive-core construction](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#a-single-three-player-date-with-two-positive-core-payoffs). The exclusion above
requires that 0 remains at zero during the $013$ race and that the end of that
race uses the stated solo close.

### Two pair dates and a necessary bound for the one-date repair

Take $(A,B,C)=(-8,3/2,-1/2)$ with all original own levels one.
The equal-hazard $013$ race has $Q(r)=-(11/5)r+12r^2<0$ near zero.
The $01$ arm fails sufficiently far along its reverse tail: its divided
offer has slope $B=3/2$ in $q_1/q_0$, exceeding $6/5$. Nor can a growing
$013$ race with player 0 held at zero, a positive player-1 value $w$ and
nonnegative player-3 annotations have proper rows tending to blank. Its
immediate offer is
$$
 Q=(-11/5+12x)r-(10/6)w,
$$
strictly negative when $x$ is small. This last exclusion needs the specified
nonnegative annotation for 3 and does not exclude a signed race or a race
with both core values varying.

No stationary equilibrium or sustainable sure opening exists. On the full
ray the positive part of $E/t$ is bounded by
$$
 \max\{0, -8(41/49)+(3/2)(68/49)+6(41/49)(68/49)(49/68)\}
 =20/49 <111/245\le D/t .
$$
On its continuing $q_1=1$ segment $E\le5/17<111/340\le D$,
and $E\le0<D$ once $q_0=q_1=1$. On the proper triple ray
$E/t=-5+12t$. For $t\ge1/15$ this is at least $-21/5\ge D/t$
(strictly above $D/t$ at $t=1/15$). For $t\le1/15$, $1-H_3\le3t$ gives
$D/t\le-49/5<-5$. On its $q_1=1$ segments $E-D\ge1/10$. The seven
segments therefore give the same strict stationary and sure-opening
exclusions as above.

The [positive-core one-date construction](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#a-single-three-player-date-with-two-positive-core-payoffs)
also fails. In fact, write $q=(x,y,0,r)$ at its single $013$ date.
Suppose 0,1,3 mix, with nonnegative core seam values
$w_0=6y-12r,w_1=6x-6r$, zero player-3 value and target $T=x+3y-5r>0$
at 2. The subsequent solo 2 and solo 3 force
$s=((6/5)y-x)/[4(1-x)(1-y)]$ and $p=T/(5+T)$. At the joint row the
two actual core Wait equations imply
$$
 w_0/3\le4(1-s)p-5s,\qquad w_1\le6(1-s)p-4s.
$$
Indeed their continuation requirements are $(4/3)w_0/H_0$ and $2w_1/H_1$,
and the carried core values on surviving both solos are at most $w_i$.
Write $s_0=((6/5)y-x)/4$, $H=(1-x)(1-y)$. Replacing $(1-s)p$ by its
strict upper bound $T/5$ and keeping the separate $s-s_0$ term gives
$$
 (41/20)x-(11/10)y>5(s-s_0),\qquad
 -(19/5)x+(12/5)y>4(s-s_0).
$$
Thus $19/12<y/x<41/22$. Adding the second inequality times $11/24$
to the first gives
$$
 (37/120)x>(41/6)s_0(H^{-1}-1)>(123/80)x(H^{-1}-1).
$$
It follows that $H>369/443$ and $x<888/8417<0.106$.
At the specified prices the row-3 Quit equation is
$y/x=10/(39/10+6x)>2$, contradicting $y/x<41/22$.
These necessary ratio and hazard bounds use the unchanged additive rows
0,1,2 and hold independently of the three prices.

The same table **has an exact three-date equilibrium**, persisting on an open
neighborhood in all 56 centered coordinates. Use the periodic word $23,013,23$.
The positive hazards, in physical date order and increasing player order within
each date, lie within $10^{-7}$ of
$$
 (0.016267461237,0.027241177323;\
 0.119178847520,0.215240548934,0.105282584778;\
 0.010728622524,0.013437561168).
$$
Every other hazard is zero. This puts a pair $23$ on either side of the
three-person date, with two consecutive $23$ rows across the periodic seam.
In particular 3 is willing to quit at negative native expected conditional
rewards on the pair rows: its native offer there is $-8q_2$.

Here is an exact rational certificate. For player $i$ and date $t$ write
$P_i^t,H_i^t,Q_i^t$ for passive receipt, rival survival and immediate Quit
offer. Let date indices wrap modulo three and define
$$
 F_i^t=P_i^t+H_i^t P_i^{t+1}+H_i^t H_i^{t+1}P_i^{t+2}
 -(1-H_i^0H_i^1H_i^2)Q_i^t.
$$
Write $F$ for the vector of the seven listed active residuals, in the hazard
order above. On the specified closed box the five omitted residuals exceed
$1/100$. For the rational preconditioner $M$ in the
[three-date checker](../experiments/ASTRA_RETURN_PLANE__THREE_DATE_PRICE_BOX.py),
its center $c$ and radius $\rho=10^{-7}$, exact interval arithmetic gives
$$
 \|MF(c)\|_\infty<\rho/50,\qquad
 \sup_{q\text{ in the box}}\|I-MDF(q)\|_\infty<1/50 .
$$
The matrix norm here is the maximum absolute row sum. The checker bounds
each derivative on the entire box via its central unit difference. This
is exact as an identity of polynomials: each one-date receipt or offer is
multilinear in one phase's hazards, the phases in each passive through-term
are all distinct, and only the product of all survivals with $Q_i^t$ can
use any individual hazard twice. Evaluation at formal arguments outside
the physical cube is used solely for this polynomial identity.
Reproduce the arithmetic with
`python3 math/experiments/ASTRA_RETURN_PLANE__THREE_DATE_PRICE_BOX.py`.

The contraction $q\mapsto q-MF(q)$ takes the box into its interior.
At its fixed point $F(q)=0$ since $MDF(c)$ is invertible, hence $M$ is
invertible. Every player faces a positive rival every tour. Dividing the
residual by $1-\prod_t H_i^t>0$ gives the difference of perpetual Wait and
immediate Quit at that date. Thus every used action is optimal against
all behavioral replacements. Rival absorption is geometric over tours,
giving the same fixed original target at all sufficiently long finite
horizons after every own-level translation. For arbitrary nearby centered
tables the full passive and Quit expressions are polynomials in the same
physical hazards with coefficients continuous in all the table entries.
Their values and first derivatives vary uniformly on the compact box;
the strict contraction, inward and quiet inequalities persist. This proves
the open-neighborhood conclusion. The table separates the specified
architectures without excluding other three-date or longer equilibria.

## Three complete sign regions in the three-price space

**Theorem (ordinary mathematics, with a rational certificate).** At the specified
additive base matrix and higher rewards, *every* price triple with $A\le0$
or $B\ge0$ admits an ordinary uniform-equilibrium payoff. The remaining
possible failures in this three-price model have $0<A<16$, $-8<B<0$,
$-3/5<C<3$. The previously proved aligned regions persist in a neighborhood
in the other centered entries. The additional quadrant in this theorem uses
the literal additive base for the other entries.

It remains to treat $A\le0$, $B\ge0$. The earlier stationary and pure
alternatives give $-20<A$, $-3/5<C<3$ and $B<2$. If $B\le6/5$, the old
$01$ return applies by its displayed raw guards: $A\le0$ is below its
allowed upper increment 1 and $C<3$ is below its allowed upper increment
$97/25$. Otherwise $6/5<B<2$. Write $h=14/5+A+2B$, $k=C-A-B$.
For $h\ge2/5$ the [two-zero race](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#a-second-arm-with-both-core-values-zero)
applies after its stationary alternative. For $0\le h<2/5$, one has
$A<-12/5-2B$, hence $k>9/5+B>0$. Then $Q(t)=t(h+2kt)\ge0$ and
$(7/5)t/[(1-t)(1-2t)]=9/40$ at $t=1/9$, strictly exceeding the same
two-zero race's required continuation $2035/10183$. Thus assume $h<0$.

### A continuum of physical calendars for each of two periods

Use one $013$ date with hazards $(x,y,0,r)$ followed by $m$ successive
$23$ dates, where $m=2$ or $6$. Let $u,v$ be the respective probabilities
of at least one private attempt by players 2 and 3 over the pair dates and put
$$
 a=((3/2)^m-1)^{-1},\quad b=(2^m-1)^{-1},\quad S=(1-u)(1-v).
$$
On the first pair date their hazards are $c_0=au/2$, $d_0=bv$, and the
successive pair hazards satisfy
$$
 c_{j+1}=\frac{(3/2)c_j}{1-c_j},\qquad
 d_{j+1}=\frac{2d_j}{1-d_j}.
$$
These recurrences make players 2 and 3 indifferent through the adjacent
pair dates. Indeed their immediate offers are $5d_j$ and $-8c_j$;
their passive receipts are $-5d_j$ and $4c_j$.
At the next $013$ date the required head values are
$5(1+b)v/(1-v)$ and $-4(1+a)u/(1-u)$, respectively, by iterating the two
fractions to $j=m$. These last ($j=m$) hazards only encode the required
head values; the physical pair hazards run from $0$ to $m-1$.

The unconditional attempt masses of the two clocks on date $j$ are
$u C_j$ and $v D_j$ with $C_j=a(3/2)^j/2$ and $D_j=b2^j$.
Both normalized lists sum to one. Put $s_c=\sum_j C_j\sum_{k<j}D_k$ and
$s_d=\sum_j D_j\sum_{k<j}C_k$. These are the conditional strict order
probabilities when both clocks attempt. Through the pair word, 2 participates
in the first exit with probability $u-s_cuv$, and 3 with probability
$v-s_duv$. Since both passive rows add the receipts in a simultaneous exit,
their unconditional passive contributions are
$$
 P_0=-5u+4v+(5s_c-4s_d)uv,\qquad
 P_1=-4u+6v+(4s_c-6s_d)uv.
$$
At the $013$ date set $w_0=6y-12r$, $w_1=6x-6r$,
$H_0=(1-y)(1-r)$, $H_1=(1-x)(1-r)$, $H_3=(1-x)(1-y)$.
The four price-independent equations are
$$
\begin{aligned}
 0&=w_0(4/3-H_0S)-H_0P_0,\\
 0&=w_1(2-H_1S)-H_1P_1,\\
 0&=[x+3y-5r+5bv(1-x)H_0](1-v)-5(1+b)v,\\
 0&=[x-(6/5)y-4au H_3](1-u)+4(1+a)u.
\end{aligned}
$$
The first two compare the core Quit values with waiting through all pair
dates. The last two match the required head values with waiting at $013$
and then taking the specified first pair-date values. It remains to check
that 0 and 1 wish to wait on every pair date and 2 wishes to wait on the
$013$ date. The checker propagates the genuine core values backward from
$w_0,w_1$ to each of those dates and compares them with their immediate
Quit offers. It also compares the third displayed equation's head value
with $-(x+3y-5r)$.

We have a continuous family of solutions to these four equations and all
the quiet inequalities for $x\in[8/1000,445/1000]$ at $m=2$ and for
$x\in[8/1000,140/1000]$ at $m=6$. For every such solution the only
unresolved Bellman comparison is player 3's tie at the $013$ date. Its
Quit less the required head value, divided by $x(1-y)>0$, is
$$
 L_m(x)=A+\lambda B+\mu C+\nu,\qquad
 (\lambda,\mu,\nu)=\frac{1}{x(1-y)}
 \left((1-x)y,xy,-2(x-(6/5)y)+\frac{4(1+a)u}{1-u}\right).
$$
All coefficients are continuous on the root family. The following open
rational bounds hold at the two ends.

| Pair dates and end | $\lambda$ | $\mu$ | $\nu$ |
| --- | --- | --- | --- |
| 2, low | $(1.66,1.68)$ | $(0.01,0.02)$ | $(3.79,3.82)$ |
| 2, high | $(8,8.4)$ | $(6.4,6.7)$ | $(30,32)$ |
| 6, low | $(1.66,1.67)$ | $(0.01,0.02)$ | $(3.08,3.11)$ |
| 6, high | $(2.07,2.10)$ | $(0.33,0.35)$ | $(4.77,4.80)$ |

The [rational curve checker](../experiments/ASTRA_RETURN_PLANE__PAIR_WORD_QUADRANT.py)
reproduces the continuum and endpoint claims with
`python3 math/experiments/ASTRA_RETURN_PLANE__PAIR_WORD_QUADRANT.py`.
It certifies 3,578 consecutive parameter slabs for the first word and 1,412
for the second. On each slab $J$ it constructs an affine center
$z(x)$ in the four remaining hazards/attempt coordinates, with the same
rational center at a shared endpoint. Write $F$ for the displayed four
polynomials. The box around each $z(x)$ has radius $10^{-6}$. With the
slab's rational matrix $M$, outward-rounded interval arithmetic proves
$\|I-MD_zF\|_\infty<1/3$ on the full slab tube and
$\|MF(x,z(x))\|_\infty<10^{-6}/2$ across the center line. For the latter
bound the implementation adds the residual at the left endpoint to the
derivative bound along the affine segment in all five coordinates. The
map $Z\mapsto Z-MF(x,Z)$ thus contracts the fixed-$x$ box into itself;
$M$ is invertible since $MD_zF$ is. The fixed point is continuous in $x$
by compactness and uniqueness. At a common endpoint both sides have the
same box and solve the same equations, so the two roots agree regardless
of the two preconditioners. The checker bounds every actual pair hazard
strictly between zero and one and verifies all quiet comparisons throughout
the slab tube. Its Newton iterates only choose candidate rational data;
every acceptance comparison and the final endpoint offers use integer
outward rounding.

### Closing the price case

On the remaining region $L_2$ is positive at the high end since
$A>-20$, $B>6/5$, $C>-3/5$ and
$-20+8(6/5)-6.7(3/5)+30>0$. If $L_2$ is nonpositive at the low end,
some point of this curve is an equilibrium. Otherwise the low-end
bounds give $A>-1.68B-3.88$. It follows that $L_6$ is positive at its
high end, since
$$
 -1.68B-3.88+2.07B-(0.35)(3/5)+4.77>0 .
$$
At its low end $h<0$ instead gives
$$
 L_6<-2.8-2B+1.67B+(0.02)3+3.11
      =0.37-0.33B<0 .
$$
The seven-date word has a point of exact indifference. In both words
every player's opponents force geometrically bounded absorption over
tours, including under a complete replacement by Never. Thus all the
tested Bellman comparisons give an original uniform-equilibrium payoff.
This covers the entire indicated crossed quadrant without discretizing
the three prices.

## Stability with all other centered entries varying

Parameterize the two stationary rays by $z=q_1\in[0,1]$. At the center solve
the stationary Wait-minus-Quit residuals of the mixers among $0,1,2$ in the form
$P_i-(1-H_i)Q_i=0$, where $P_i$ is the passive receipt from nonempty rival
exits and $Q_i$ the immediate offer. These smooth residuals equal
$(1+v_i(1-H_i))b_i$ at the center. The derivatives in the unknowns
$(q_0,q_2,q_3)$ on the full branch and $(q_0,q_3)$ on the triple branch
are therefore positive row scalings of the corresponding submatrices of
$G$. Both are invertible, with unscaled determinants $136$ and $24$.
The implicit function theorem on the compact parameter interval yields
nearby smooth branches, with patching by local uniqueness. Each starts at
blank. The moving hazards have strictly positive derivatives at zero and
are strictly below one off zero, including at $z=1$. The quiet player's
residual on the triple branch is positive on $z>0$, with positive derivative
at zero. None of these rows uses the three prices.

At the endpoint with player 1 sure, switch to parameter $q_3$. The equations
for rows 0 and 2 have derivatives in $(q_0,q_2)$ given by positive row scalings
of a matrix of determinant 5. The continuing branch intersects the first one
at its endpoint by uniqueness. Along it the row-1 residual decreases strictly
from zero at the intersection (its derivative there is a positive multiple
of $b_1'$); the sign stays strictly negative up to the endpoint. The transverse
intersection $q_0=1$ persists. Thus the extended stationary construction also
persists throughout a common open neighborhood.

At fixed finite prices the initial row-3 comparisons have their same
opposite signs since $Q_3\to0$ and $P_3/(1-H_3)$ has a nonzero limiting
sign prescribed by the perturbed singleton combinations. At $q_0=q_1=1$,
both pair-price coefficients still vanish; the coefficient of $C$ stays
positive. At the pure $01$ opening only $C$ enters, and the strict other
players' choices persist. They give perturbed lower and upper bounds on $C$
independent of $A,B$. At the remaining selected stationary points all
coefficients and bounds depend continuously on the other table coordinates,
with the exact vanished price coefficients still zero on the corresponding
faces. Thus the same stationary alternatives give the displayed coarse
bounds on $A,B$ with arbitrarily small changes in the bounds, uniformly
throughout the price space.

The return itself uses neither price on any prescribed outcome. In the
parameterization by $p$ in the cited proof, the zero-3 seam has a unique
solution $s(p)$ by its strictly positive derivative on the compact interval
between our two endpoint values. The opposite signs of the remaining seam
at its endpoints persist. Hence a return exists with parameters arbitrarily
near the central compact interval. The hazards still satisfy $q_1<1/200$
and $q_1/q_0>4/5$ by their formulas (the smaller uniform contribution factor
in the ratio stays bounded away from zero and $\theta_0/\theta_1>1$).
The coefficients of both $1$ and $q_1/q_0$ in the additive-baseline margin
after division by $q_0$ are now close to $1$ and $6/5$, respectively; the
coefficient of $q_1$ stays close to $42/25$. These coefficients follow
directly by subtracting the bilinear immediate offer from the zero-3 seam.
The coefficients of $A,B,C$ in the immediate offer retain exactly their
displayed nonnegative forms. The strict two-case inequalities above are
therefore uniform under these perturbations: their slack is bounded
below by a positive constant for bounded $r$ and grows linearly for large
$r$. All other strict signs needed for the return persist. Thus both full
planes, the two same-sign regions, and the boundedness assertion extend to
an open set in the other 53 native entries, with the three increments
measured from the displayed center. The four row translations are arbitrary.

The behavioral endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
The one-date comparison with the genuine tail cap appears as
`quittingContinuationBestResponseValue_rootThenContinuation_eq_max` in
[TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean).
The exact-profile and bounded-period exclusions at the additive center come
from the cited nonmatching return. No Lean build was run. Coverage of the entire mixed-sign interior of the bounded box remains open.

## A numerical cover of the remaining price grid

**Experiment.** The [standalone grid search](../experiments/ASTRA_RETURN_PLANE__MIXED_PRICE_CALENDARS.cpp)
uses binary floating point throughout. It found a candidate on every one
of 3,749,280 triples on the mesh of spacing $1/20$, with $0\le A\le16$,
$-8\le B<0$, and $-3/5\le C\le3$. The other centered entries have their
specified additive values. The grid search uses the stationary rays, the
limiting $01$ arm and the two kinds of $013$ race above. It also uses two
families of proper simultaneous dates whose equations are given below.

On a $013$ date write $f,g,z$ for the current values of recipients $0,1,3$.
Given $f,g>0$, their chosen hazards are $(x,y,0,r)$ with
$x=r+g/6$ and $y=2r+f/6$. Put $a=A-2$, $b=B+12/5$,
$h=a+2b$, and $k=C-A-B$. The first two players' forced offers then equal
$f,g$. Player 3's forced offer is the quadratic
$$ z=hr+(ag+bf)/6+2k(r+g/6)(r+f/12). $$
After selecting an interior root, the three equalities with the Wait offers
determine the successor values:
$$
 f'={4f\over3(1-y)(1-r)},\qquad
 g'={2g\over(1-x)(1-r)},\qquad
 z'={z-x+(6/5)y\over(1-x)(1-y)}.
$$
The passive contribution to 2 is $x+3y-5r=2r+(g+3f)/6>0$;
its forced offer is the negative of that number. For a finite consecutive
block of these dates, let $U$ be the sum of their passive contributions to
2 weighted by survival through the earlier dates. Write $f',g',z'$ for the
state after the last date.

* With a positive initial core $f_0,g_0$ and $z_0=0$, set
  $s=z'/4$, $p=U/(5+U)$ and $J=(1-p)(1-s)$. The two equations remaining are
  $f'=Jf_0+4p(1-s)-5s$ and $g'=Jg_0+6p(1-s)-4s$. The physical block is
  followed by diffuse solo 2 with aggregate $s$ and diffuse solo 3 with
  aggregate $p$. The initial payoff is $(f_0,g_0,U,0)$ in native units.
* With a limiting $01$ arm initially, write $X=f_0/2$, $Y=g_0/6$ for the
  core values at its right end in the coordinates used above. The required
  right-end value of 3 is $z_0=(6/5)X-Y+(14/25)XY$. Now
  $s=(2g'-3f')/7$, $p=(g'+4s)/(6(1-s))$, and the remaining equations are
  $z'=4s$ and
  $5p/(1-p)=(U+Y+3X+(14/5)XY)/[(1+X)(1+Y)]$. The same two solo blocks
  follow. The initial payoff is $[5p/(1-p)]e_2$ in native units. Player
  3's quiet guard uses the precise $01$ inequality above on every prior
  date. Here its first-date test and the lower bound on all later ratios
  $q_1/q_0$ suffice in the search.

The search requires strictly proper solo aggregates and interior hazards.
It tries blocks of one to four $013$ dates, using the root of the
quadratic continuous from its linear solution and a two-dimensional
Newton iteration for the two closing equations. Its acceptance requires
both residuals to sum to less than $10^{-12}$ in absolute value. This is a
tolerance test, without a root or interval certificate.

For the variable race, the program brackets $e=r/w$ directly. At incoming
value $W$, the exact equation for $w$ has smaller root
$$
 w(W,e)=\frac{2W}{c+\sqrt{c^2-4W^2e(e+1/6)}},
 \qquad c=2+W(2e+1/6).
$$
Over an input rectangle for $(W,d)$, the program seeks a bound $e\le E$
for the increasing tie function and encloses the successor
$d'=a/6+(h+2kx)e$. It checks a common invariant interval once the enclosure
is narrow enough, using $0\le W\le W_{\rm max}$ thereafter. In particular
the test checks $h+7/5+\min(0,2k(x_{\rm max}+r_{\rm max}))>0$ to give the
positive derivative, just as in the proof of the variable race. All these
enclosures are evaluated numerically.

The upper crossing is tested at $t=1/72$ or $1/144$. The earlier telescoping
identities, with all $z\ge0$, give
$\sum w\le W_{\rm end}$ and $(7/5)\sum r\le z_{\rm end}+\sum w/6$.
Hence the remaining contribution before an incoming state is bounded by
$(10/7)z_{\rm end}+(17/42)W_{\rm end}$.
At $1/72$ this bounds the entire race by $(599/21)t<25t/(1-9t)$.
At $1/144$ the program computes twelve backward rows and applies the same
bound to the remaining prefix. The invariant test covers the interval of $t$
from zero to the selected upper endpoint, using twelve subintervals.

Reproduce the floating-point experiment from the repository root with

```sh
c++ -std=c++17 -O3 math/experiments/ASTRA_RETURN_PLANE__MIXED_PRICE_CALENDARS.cpp -o /tmp/w8_price_grid
/tmp/w8_price_grid 20
```

The successful cases on this mesh, in first-match order, were 3,069,221
stationary, 431,659 limiting $01$, 201,374 diagonal $013$, and respectively
3,586, 19,518, 2,633 and 80 with one through four positive-core dates.
The limiting $01$ arm followed by one or two $013$ dates gave 13,106 and
1,110 more. The variable $013$ race gave the final 6,993. With denominator
25 the same search matched all 7,298,200 points on the finer mesh. The continuum
question is whether these families cover every real price triple in the
box, including parameters where a proper date disappears. The numerical
grid supplies no bound on the size of a missed open set. A solution of
this three-price question would still leave arbitrary W8 completions open.
