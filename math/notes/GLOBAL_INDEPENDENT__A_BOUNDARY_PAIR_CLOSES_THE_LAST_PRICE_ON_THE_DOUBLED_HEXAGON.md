# A boundary pair closes the last price on the doubled hexagon

Use the strict doubled-hexagon joining word and its orientation
$A\to B\to C\to A$ as in the [three-core contact theorem](CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE.md).
In particular each successor joins its predecessor, each predecessor
refuses its successor, every core pair joining increment is negative,
and all seven observer increments are negative. Fix the original
signed levels and singleton matrix with
$$
G_{AB},G_{AC},G_{BA},G_{BC}<0<G_{CB}.
$$
The entry $G_{CA}$ is unrestricted. The printed hard matrices W1
through W8 have these signs in the literal order $(A,B,C,o)=(0,1,2,3)$,
as can be checked from the first eight rows of
[WITNESSES](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).
The assertion uses the signs alone throughout each placed chamber.
The same upper and lower orientations give the literal word 21954833:
in the repository's cube ordering an upward arrow adds a core owner
$i$ when the previous core subset is empty or consists of
$i-1$ modulo three. The opposite upper hexagon works as well, since
only its finite-odds Nash response is used. Checking all 24
permutations of each printed column gives no further placements in
W9 through W21. On one fixed word the eligible rotation is unique:
$A,B$ are double negative in the core whereas $C$ is not.

Fix 26 joining magnitudes arbitrarily in this word, leaving only
$d_A(B)<0$ and $d_C(B)>0$. There is a cutoff on $|d_A(B)|$, and
after it a cutoff on $d_C(B)$, such that all positive magnitudes
below their respective cutoffs give a uniform-equilibrium payoff
at **all sixteen** independently prescribed passive prices. The
same cutoff on $d_C(B)$ even works throughout the first interval.

Write $v$ for any finite-odds rival response to a sure observer,
whose existence in the doubled hexagon is recalled in the linked
proof. Put $k=-J_o(v)>0$, $H_i=k/|d_o(i)|$. Both marked joins are
absent from this response. For any stationary root of the three-core
game with finite odds $u$, $J_o(u)\le-k$ suffices for a solution:
the observer either waits in the stationary profile or can be sure
at the first date and punished upon refusal by repetition of exactly
this product. This gives the original signed, long finite-horizon
conclusion by geometric absorption as in the linked proof.

There is a nonblank three-core stationary root at every price vector:
the projected cube has degree one and the origin has local degree
zero by the same argument as in the linked proof. Indeed $G_Cq\ge0$
on the simplex is impossible: row $A$ forces support on $A$, then
row $B$ contradicts it. A sure core owner is excluded by the strict
hexagon. Singleton $A$ is invaded by $B$ and singleton $C$ by $A$,
since the respective singleton receipt is negative and the join
positive. These comparisons also preclude proper pairs $AB$ and $AC$.

Set $a=d_A(B)$ and require $|a|H_B<-G_{AB}$. At a sole proper $B$,
waiting $A$ requires $G_{AB}\ge a u_B$, so $u_B>H_B$ pays the
observer. If the observer waits at this sole-owner root, apply the
[signed finite solo completion](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md):
$B$ has hostile donor $A$ since $G_{BA}<0$. If the observer needs
punishment instead, $B$'s positive hazard already gives geometric
absorption against every observer deviation. At a proper pair $BC$ the odds of $B,C$ necessarily equal
$b=G_{CB}/d_C(B)$ and $c=G_{BC}/d_B(C)$, respectively. Require
$b>H_B$. This root too pays the observer, whenever it exists.

At any remaining unpaid proper root write $x=u_B,y=u_C$. Necessarily
$x<H_B,y<H_C$. Its exact price $P_A=T_A(x,y)$ is
$$
d_A(BC)(x+y+xy)+a(1+x)+(ax-G_{AB})/y+
d_A(C)(1+y+y/x)-G_{AC}/x.
$$
The last three terms are positive. Consequently $P_A>L$, where
$$
L=d_A(BC)(H_B+H_C+H_BH_C)+ (G_{AB}/H_B)(1+H_B).
$$
This bound is independent of both marked joins. Conversely the pair
$BC$ is a true core stationary root whenever $P_A\ge T_A(b,c)$:
its two active comparisons are equalities and precisely this last
inequality pays $A$'s waiting comparison. Its observer is paid as
above. Uniformly in the entire stated range of $a<0$,
$T_A(b,c)$ is bounded above by its value with $a=0$.
That value has slope $d_A(BC)(1+c)<0$ as $b\to\infty$.
Choose $d_C(B)$ sufficiently small that $b>H_B$ and
$T_A(b,c)<L$. Every $P_A$ is covered, including both endpoints.

The earlier negative-tail proof assumes the opposite sign $G_{CB}<0$,
so its properness inference would be invalid here. On this placement
the added stationary pair and singleton have their own observer
guarantee. No largeness restriction is imposed on a passive price or
on an unmarked joining magnitude. The two small-join restrictions
remain, so this does not settle every magnitude in the strict word.

When $b\ge G_{AB}/a$, sole $B$ at odds $G_{AB}/a$ already pays
both core rivals (and the observer transfer). In the remaining sector
$b<G_{AB}/a$ the two quiet core comparisons at any solo $B$ are
incompatible. This sector is nonempty even at arbitrarily small
values of both marked joins. The uniform rectangle established here
includes that sector as well.

In fact the same cutoff on $d_C(B)$ precedes **arbitrary**
$d_A(B)<0$. If $G_{AB}/a\le b$, take solo $B$ at odds $b$, so
$C$ is indifferent, $A$ waits, and $b>H_B$ pays the observer. If
$G_{AB}/a>b$, then $G_{AB}/a>H_B$ and hence $|a|H_B<-G_{AB}$,
exactly the hypothesis used above. Thus after fixing 26 joining
magnitudes the only restricted coordinate is $d_C(B)$; the remaining
joining magnitude and all sixteen passive receipts are jointly free.
