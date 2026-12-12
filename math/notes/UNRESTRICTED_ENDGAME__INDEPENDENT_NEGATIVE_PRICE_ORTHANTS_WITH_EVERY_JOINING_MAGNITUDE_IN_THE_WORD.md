# Independent negative price orthants with every joining magnitude in the word

Consider the strict word of the
[three-core no-sure theorem](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md).
For every core row $h$, $M_h=d_h(a)>0$,
$d_h(f)=-b_h<0$, $d_h(af)=-c_h<0$, and
$d_h(o),d_h(oa),d_h(of),d_h(oaf)>0$. All seven observer joins are
strictly negative. The positions $a,f$ follow the two opposite cyclic
permutations of the three core players. These signs alone exclude
every arbitrarily accurate sure opening on each fixed signed table,
as proved in the cited source. They give strict words 77372135 and
149217788 in the corresponding two printed placements.

The two statements below cover independent unbounded ranges in the
same word. All magnitudes of its 28 joining increments are allowed.
The first can place its ceiling before 22 of those magnitudes; the
second allows the nine observer-containing core passive receipts to
be completely arbitrary. Both give a genuine original signed
stationary equilibrium with all three core players proper and $o$
quiet or proper. All fifteen observer coordinates may be set after
the indicated ceilings, subject only to its seven negative joining
signs.

## Twelve prices, with the common ceiling before 22 joining magnitudes

Assume the supplied core singleton comparisons satisfy
$G_{ha}=-k_h<0$ and $G_{ho}\le0$. Its other core singleton
comparisons are unrestricted. This includes every W1 or W15 matrix
in the cyclic roles in question. Set
$H=\max(1,\max_h|G_{hf}|)$ and $B=\max_h(b_h+c_h)$.
Choose any $A>2H+6B+2$. **Every one of the twelve** core higher
passive prices can independently have any value in $(-\infty,-A]$.
The ceiling precedes all three $M_h$, all twelve joins containing
$o$ in core rows, and all seven observer joins: only $b_h,c_h$
were used. No relative magnitudes among the twelve prices or those
22 joins are restricted. Core own levels are arbitrary.

Here is an actual root proof that allows the prices and gains to be
unbalanced without a lower cutoff. For rival odds $x,y,t$ of $a,f,o$
write $D=x+y+xy+t(1+x)(1+y)$, $N_h$ for the odds numerator of
passive payments on nonempty rival sets, and $J_h$ for the
odds polynomial of joining increments. At positive rival absorption,
$F_h=J_h-N_h/D$ is the true stationary contact. Use the polynomial
$P_h=D J_h-N_h$ also when $D=0$.

On $1/2\le \max z\le1$ for the core odds $z$, choose the row with
adverse input $x=\max z$ and favorable input $y\le1$. At every
$t\ge0$ its true $F_h$ is strictly positive. In the absence of
$o$ the negative of its conditional passive mean is at least
$$
       [k_h/2+(A/2-H)y]/3.
$$
The denominator $x+y+xy$ is at most three and the displayed
numerator before division is positive. Conditional on $o$ quitting,
at least one core rival quits with probability at least one third.
The conditional mean is at most $-A/3$. Both negative means
therefore exceed $By$ in absolute value with the correct sign.
The possible joining loss is at most $(b_h+c_hx)y\le By$.
This proves the strict claim, including after clearing $D$.

At $y=0$ and $x+t>0$ the residual is strictly positive, using
$G_{ha}<0,G_{ho}\le0,P_h(oa)<0$ and positive observer-containing
joins. At $x=y=t=0$ the cleared residual equals zero. Choose
$T>0$ after the actual joins such that $T d_h(of)>b_h$,
$Td_h(oaf)>c_h$ and $T d_h(o)>H+1$ in every row. Then every
true residual at the top is positive (the maximum passive receipt
is at most $H$). At $t=0$ any sufficiently large favorable odds
give $P_h<-1$ uniformly in the adverse odds: the term
$M_hx-(b_h+c_hx)y$ tends to minus infinity uniformly once
$y>2M_h/c_h$, and the actual finite passive receipts are bounded.
Select $U>4$ large enough that this applies for $y\ge U/2$.
Also demand that $F_o<0$ when $\max z\ge U/2$, by the observer's
strictly negative singleton joins, nonpositive other terms and its
bounded actual passive mean. None of these choices requires a
uniform $U$ over the free prices.

Modify the cleared fields first near zero. Take a continuous cutoff
which is zero for $\max z\le1/2$ and one for $\max z\ge1$, and
interpolate with this weight from the constant vector of ones to
the true vector $(P_h)$. Throughout this inner region at least
one resulting coordinate is strictly positive: in the transition
use the row with $x=\max z$. These odds are below the upper
bound, so their projected updates cannot have a fixed point.
Outside the inner region, a zero core coordinate also excludes a
fixed point. In a nonzero cyclic tuple with a zero there is a zero
favorable coordinate immediately following a strictly positive
adverse coordinate, giving a strictly positive assigned update.

Next apply the upper-collar adjustment
$P\mapsto P-\beta(y)\max(0,1+P)$ from the
[projected rectangle proof](UNRESTRICTED_ENDGAME__THREE_SIGNED_SINGLETON_JOINS_AND_AN_ARBITRARY_OBSERVER_ROW.md#raw-finite-box-criterion)
to each adjusted core component, where $\beta$ is zero below $U/2$
and one at $U$. In the observer update use
$D_oJ_o-N_o$, so it too is continuous at the origin. On
$[0,U]^3\times[0,T]$ assign each core component to its favorable
coordinate and the observer component to $t$, adding then projecting.
At $t=0$ the upper adjustments never change an actual field; at
$t>0$ the observer's negative collar sign rules out any outer
artificial root. At $t=T$ outside both collars all true core
components are positive. All lower and upper core faces have
already been excluded. Brouwer therefore gives proper core odds
at which all three true equations hold with the true observer
guard. All unilateral deviations face stationary geometric
absorption and the fixed target is valid in original signed units.

## Only three prices, with every other monetary entry arbitrary

Here **even the core singleton signs are arbitrary**. Preassign
the core singleton entries, the fifteen core joining increments
other than the three $M_h$, the positive $M_h$ themselves, and
all nine core higher passive receipts having $o$ among their
rivals. There is a finite $A$ such that
$$
                       P_h(af)\le-A\qquad(h\in C)
$$
suffices, independently in all three coordinates. No entry in
the observer row is needed for this bound. The complete original
singleton matrix and all 28 joining magnitudes may equivalently
be given first. All thirteen remaining higher passive prices can
be arbitrary, with the four in the observer row still free after
the three ceilings. The following explicit inequalities are one
way to compute the actual cutoff.

Let $H\ge1$ bound the absolute values of all unmarked core passive
receipts, including foreign singletons. Set
$0<r<\min(1,\min_h M_h/(2c_h))$. Choose $T$ so that
$T d_h(o)>H+1$, $T d_h(of)>b_h$ and $T d_h(oaf)>c_h$ in every
row. Consider marked prices nonpositive; then all passive means
are at most $H$ and $F_h(x,y,T)>0$ on $x,y\ge r$. At a favorable
lower face $y=r$,
$$
 J_h(x,r,t)\ge (M_h-c_hr)x-b_hr .
$$
Choose a common $X_0>r$ with the right side greater than $H$ for
each $x\ge X_0$ in each row. On $r\le x\le X_0$, $0\le t\le T$
the conditional probability of exactly the rivals $af$ is
$xr/[x+r+xr+t(1+x)(1+r)]$, at least
$$
   p_*={r^2\over X_0+r+X_0r+T(1+X_0)(1+r)}>0 .
$$
It follows that $N_h/D\le H-A p_*$ when $P_h(af)\le-A$.
Choose $A>(H+\max_h b_h r)/p_*$. All three lower faces are
strictly positive. Each upper favorable face at $t=0$ is strictly
negative for a sufficiently large finite $U$, depending on actual
prices, and the observer strictly waits in the outer collar just
as above. The ordinary projected rectangle on
$[r,U]^3\times[0,T]$ completes the proof without an inner cutoff.

The [general one-extreme-price theorem](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md)
selects one price and its direction from a hard singleton matrix
and permits every joining word. Here the word and priced cyclic
triple are specified, all three marked prices may diverge negatively
at unrelated rates and any singleton matrix is eligible. The first
version additionally admits twelve independent unbounded prices
with the chosen ceiling preceding most joining magnitudes. Neither
statement covers the entire strict word at finite arbitrary core
prices: the same supplied word has tables excluding all stationary
equilibria, as shown by the two-date countertest in the companion
note. The no-sure comparison applies to every instance of both
orthants.

## Any designated single negative price, with two upper ceilings and an observer floor

There is also a core-only version with a different strong order
of inputs. Require $G_{ha}=-k_h<0<G_{hf}=f_h$ and the same three
core joins $M_h,-b_h,-c_h$. Put **no restrictions** on core
receipts or joins against any rival coalition involving $o$: they
will be invisible even after a child deviation. Give finite upper
bounds on the two core pair passives of any two rows $j,k$.
Choose the remaining row $i$ before any actual prices below those
ceilings. Choose $a>0$ and a finite lower bound $-B$ for all
observer centered passive receipts. Then one sufficiently negative
$P_i(af)$ works throughout both other lower half-lines, uniformly
over every observer monetary row obeying the floor and every
observer joining direction with its three singleton joins at most
$-a$ and its four remaining joins nonpositive. The core players
are all proper and the observer is quiet. The upper bounds may be
the actual other two prices if one wants an ordinary single-price
tail with every other original input held fixed. The twelve
core joins, nine higher passive receipts and three foreign singleton
comparisons involving $o$ may all be set *after* the threshold,
independently and with any signs.

Take $U>1+B/a$, so a stationary core root with maximum odds
larger than $U$ pays a permanently quiet observer. Use its three
unique positive responses $T_h$ from the
[cyclic stationary test](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#an-exact-stationary-test-at-arbitrary-core-prices-in-the-same-strict-word).
Order the core contacts as $(z,s),(s,x),(x,z)$ with $i$ last,
and fix $0<r<\min(1,M_i/(2c_i))$.
There are $s_*,x_*>0$ such that $z\ge r$ entails
$s=T_j(z)\ge s_*$, $x=T_k(s)\ge x_*$ for **all** indicated
pair prices in the first two rows. It suffices to consider their
finite upper ceilings, since decreasing a passive price makes the
unique positive contact root larger for the same adverse odds.
For a fixed ceiling and any input lower bound $r_0>0$ the responses
have positive infimum on $[r_0,\infty)$: the residual at
$y<M_h/(2c_h)$ is positive for sufficiently large input by its
positive linear term and the bounded passive mean, and on a
compact input interval use continuity of the positive root.
Applying this successively gives the claim without requiring
monotonicity in the adverse input.

At $y=r$, $F_i(x,r,0)\ge (M_i-c_i r)x-b_i r-H$ for a finite
upper bound $H$ on the marked row's passive mean whenever its
pair price is nonpositive. Hence this residual is positive for
all sufficiently large $x$. On the remaining compact
$x\in[x_*,X_0]$ it is made strictly positive by lowering
$P_i(af)$, since the marked coefficient
$xr/(x+r+xr)$ has positive minimum there. Apply the same
argument on the entire box $x_*\le x\le U$, $r\le y\le U$ to
make $F_i(x,y,0)>0$ there. Explicitly one can take $X_0>U$
large enough for the previous large-$x$ inequality, then use
$P_i(af)\le-A$ with
$A>(H+(b_i+c_i X_0)U)(X_0+U+X_0U)/(x_*r)$.
At $z=r$ the three-response composition consequently exceeds $r$.
For each fixed actual table it is bounded above globally and
therefore has a fixed point $z\ge r$. All three odds cannot be
at most $U$ at this point by the box inequality for $i$. This
proves the original signed equilibrium and the uniformities.

In particular on a fixed cyclic monetary line the large-$L$
dynamic sector $K<1$ cannot go to minus infinity in any one
of the three pair prices while the others stay bounded above.
This conclusion is simultaneous over the other two half-lines,
whereas separately solving tails after the other actual coordinates
are known alone would not bound their joint range. The proof also
covers arbitrary signs in all twelve deleted core joins, beyond
the no-sure word; in those other words it claims existence and
the three-core support, without the no-sure conclusion.
