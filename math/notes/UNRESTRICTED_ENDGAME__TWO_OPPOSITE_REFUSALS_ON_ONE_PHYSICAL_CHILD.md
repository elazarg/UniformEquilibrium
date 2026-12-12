# Two opposite refusal values on one physical child

In a signed four-player quitting game, a funded pair with opposite joining
increments can require its members to have opposite best-response values on
the same child. The following finite reward-table test uses the child's
first product. On a hard W12 family both refusal values are individually
attainable, every sure opening fails, and the common child excludes the
pair. The conclusion is existence of an original uniform-equilibrium payoff.
The argument is ordinary mathematics.

## Two successive products at a hypothetical failure

Center each finite receipt by its recipient's own singleton, denoting it by
$Z_i(S)$. In these native coordinates give perpetual play value zero. Write
$Q_i(y)$ for the expected centered receipt of Quit against product $y$,
$P_i(y)$ for the unconditional passive contribution from nonempty rival sets,
and $H_i(y)=\prod_{j\ne i}(1-y_j)$ for the rival blank probability. Write
$L_i=\min_{S\ni i}Z_i(S)$ and $M_i=\max(0,\max_S Z_i(S))$. Define
$$
 l_i(y)=\max\{Q_i(y),P_i(y)+H_i(y)L_i\},\qquad
 u_i(y)=\max\{Q_i(y),P_i(y)+H_i(y)M_i\}.
$$
Immediate Quit gives the floor $L_i$ at every subsequent cut. The upper
bound is the largest possible receipt. The full native cap on a physical
calendar whose first product is $y$ therefore lies in $[l_i(y),u_i(y)]$.
These four intervals use the *same* $y$. Stronger established scalar
punishment floors can replace $L_i$.

Fix positive weights $w_i$. If the original signed game fails, there exist
a proper product $q$ and one common product $y$ with
$$
 \sum_i w_i q_i Q_i(q)>0.
$$
For each $k$ with $q_k>0$ there is some $i\ne k$ for which
$$
 Q_i(q)>0,\qquad
 l_i(y)\le h_i(q):=\frac{Q_i(q)-P_i(q)}{H_i(q)}
             \le u_i(y).                                             \tag{1}
$$
Both products can be taken proper, with every coordinate strictly less
than one. Impossibility of this system for one choice of positive weights
is thus sufficient for existence at the original signed game. It is a
finite polynomial feasibility test after clearing positive denominators.

Indeed take the weighted and commonly raised first substantial physical
row of the [funded-opening proof](GLOBAL_INDEPENDENT__ONE_FUNDED_PAIR_AND_A_SAFE_CHILD_REFUSAL.md#a-finite-first-row-exclusion).
The weights are fixed before selection of the source. On the actual reference
calendars the joint Never probability has positive lower limit. Each
conditional waiting probability at every cut is at least that original
joint Never probability. Extract simultaneous limits of first-row hazards,
immediate successor hazards, and the successor's four full caps. Vanishing
prior exposure and the cap margin imply that each active owner's rival
witness ties immediate Quit to waiting for that very successor cap. With
centered receipts the physical finite reward is $t+w_i Z_i(S)$, with one
$t>0$ for all owners. Finite pure replies, including their late limit, gain
exactly $t$ above their weighted native values. At native own zero the late
limit equals literal Never; at the positive raise it dominates literal
Never. Thus the physical cap is exactly $t+w_i B_i$ for the native cap
$B_i$ on the identical conditional clocks. The tie gives $B_i=h_i(q)$
in the limit. Continuity of the four interval endpoints proves (1)
without requiring the limiting calendars to be representable as a single
infinite profile. This argument only needs separate compact subsequences
of finitely many real annotations on the same references.

## An opposite-join pair with a common child constraint

Call two owners $a,b$ and the others $c,d$. At every coalition meeting
both pairs require the sum of the participating outsiders' centered
receipts to be strictly negative, and at $cd$ require their sum to be
nonpositive. Let $d_i(R)=Z_i(R+i)-Z_i(R)$. Suppose
$$
 d_a(b)<0<d_b(a).
$$
It suffices for existence that every child product $y$ satisfy
$$
                 l_a(y)\ge0\quad\hbox{or}\quad u_b(y)\le0 .          \tag{2}
$$
The inequality concerns the refusal values conditional on the same
reached continuation. Which owner supplies it can depend on $y$.

Use weights $1,1,K,K$ and set $u=q_a+q_b$, $z=q_c+q_d$ at the funded
product. The [joint outsider estimate](GLOBAL_INDEPENDENT__ONE_FUNDED_PAIR_AND_A_SAFE_CHILD_REFUSAL.md#charging-the-two-outsiders-together)
gives $q_a,q_b>0$ and $z\le\delta_K\min(q_a,q_b)$ with
$\delta_K\to0$. For completeness, the total positive core contribution
is at most $C(2q_aq_b+uz)$, while the outsiders lose at least
$K\eta uz/4$ in expectation, using independence between the two pairs
and the minimum mixed-coalition loss $\eta>0$. At $u=0$ funding is
impossible. For large $K$, the forced offers of $c,d$ are negative:
conditional on its own Quit, an outsider has a loss bounded away from zero
when the core acts and its fellow outsider waits. This event has probability
at least $(1-z)u/2$; positive receipts require the fellow outsider to act,
of probability at most $z$. The distinct witnesses for $a$ and $b$ must
therefore be $b$ and $a$. For either member $i$ with mate $j$, the
numerator of $h_i$ is $d_i(j)q_j(1-q_c)(1-q_d)$ plus terms of absolute
value at most $C'z$. The denominator is positive. Fix $K$ large enough
in terms of the given table, before any minimum or Never floor is chosen.
The two required child caps have $B_a<0<B_b$, contrary to (2).

## A hard W12 table with no sure opening and two attainable scalar values

Use the matrix and all entries of the [W12 calibration](FIN4_GLOBAL_MIDDLE__A_NEGATIVE_MATE_JOIN_AT_A_SAFE_QUIT_ROW.md#a-full-dimensional-hard-singleton-example-with-no-sure-opening),
in its printed roles $(a,b,c,d)=(0,1,2,3)$. Make the following replacements
in centered units, writing $\epsilon=10^{-7}$.

* Set $Z_0(023)=-\epsilon$ and $d_0(23)=-\epsilon/2$, so
  $Z_0(23)=-\epsilon/2$.
* Set $Z_1(123)=Z_1(0123)=-1/2$, keeping their joining increments at
  $+1$ by moving the corresponding passive receipts to $-3/2$.
* Set $Z_2(023)=Z_3(123)=1/10$, keeping all their joining increments
  fixed by moving the corresponding passive receipts.

The two outsiders at either modified mixed triple have total $-2/5$.
All mixed outsider totals are strictly negative and $cd$ has negative
total. Every owner has a strictly positive participating receipt at some
nonsingleton. The first pair still has both receipts positive and joins
$-1,+1$. Own singleton levels of the original game are arbitrary.

To prove (2), the only negative participating receipt of 0 is at 023.
Its receipts on 02 and 03 are 7 and 1. If $Q_0(y)<0$, then $y_1<1$.
Including only those two positive terms gives
$$
 y_2(1-y_3)+y_3(1-y_2)<\epsilon y_2y_3 .
$$
Consequently each of $y_2,y_3$ exceeds $1/(1+\epsilon)$.
Whatever 0 or 1 does, when 2 and 3 both quit immediately, owner 1
gets at most $-1/2$. At every other outcome its native receipt is at
most $100002$, including every possible later refusal payoff. Thus
$$
 u_1(y)\le -\tfrac12 y_2y_3+100002(1-y_2y_3)<0.
$$
For the last strict inequality use $1-y_2y_3<2\epsilon$.
This proves (2) whenever $l_0(y)<0$, with a strict numerical margin.
In particular it holds even when each deviator independently chooses
its own optimal reply. The same estimates persist on an open neighborhood:
use the smaller of the two perturbed positive pair receipts in the
odds estimate, bound the single adverse participation magnitude above,
and keep all four receipts to 1 on the joint $23$ event uniformly negative.

For comparison, the scalar child tests fail on **every** sufficiently small
positive pair-only product of 01, for every positive choice of recipient
weights. At odds $x_0,x_1$ the two required caps are $-x_1,x_0$, and both
active owners have positive offers. Each required cap is individually
attainable on an actual physical child. Against surely simultaneous 23
and silent 1 the native cap of 0 is $-\epsilon/2$; against all Never it is
zero. Interpolating the first hazards of 2 and 3 from 0 to 1, with no later
hazards, gives a continuous cap (the maximum of its immediate and late
offers). For 1, a single date of 0 alone with hazard $p$ gives native cap
$9p/5$. Taking $0<x_1<\epsilon/2$ and $0<x_0<9/5$ realizes both values
on separate children. Thus even replacing each scalar floor and ceiling by
the exact marginal attainable set misses the contradiction at these products.
This also defeats the weighted distinct-rival product test with separate
security floors, as well as product-low and the same-sign pair exception.
It provides no exclusion of other nonsure equilibrium constructions.

The [sure-opening exclusion](FIN4_GLOBAL_MIDDLE__THREE_STATIONARY_OWNERS_AND_THE_QUIET_MATES_TRIPLE_PRICE.md#the-union-with-all-sure-openings-still-misses-a-completion-of-117310499)
continues to apply in residual word 117376035. Relative to the referenced
W12 table the sole changed directed increment is $d_0(23)$, still strictly
negative. With 0 sure, 3 waits and this increment has zero weight. With 1
sure, all sets in 0's direct response test contain 1. With 2 sure, its
only use is to force 0 to wait by strict negativity on every rival set
containing 2. With 3 sure, players 1 and 2 join and 3 refuses independently
of 0's reward. On the possible sure-owner refusal tests the same centered
child floor $-1$ for 0,1,2 holds by immediate Quit, since every participating
receipt of those three exceeds $-1$. This gives an open signed payoff region
inside the word. It does not classify all tables with that word.

## Calibrating the obstruction at a prescribed singleton matrix

The shared-child obstruction has interior at each fixed centered singleton
matrix with a positive foreign entry. Label that entry $G_{ab}>0$.
Choose the participating pair receipts at $ab$ to be $G_{ab}/2$ for $a$
and $1+\max(0,G_{ba})$ for $b$. The two joins are strictly opposite.
For $a$ use centered receipt $1$ at every other nonsingleton it joins
except $acd$, where it receives $-\epsilon$. For $b$ choose finite other
participant receipts, with $bcd,abcd$ both paying $-1$. Require also that
the passive receipts to $b$ at $cd,acd$ be at most $-1$. Let $M$ bound
zero and all of $b$'s centered receipts from above, after choosing its
two other higher passive receipts arbitrarily. Take $\epsilon>0$ so
small that $2\epsilon(1+M)<1$. Assign the two outsiders' joint sums as
in the preceding theorem; each outsider may still have a positive
participating receipt at a different mixed triple where its fellow
outsider loses more.

Exactly the same estimate now gives $1-y_c y_d<2\epsilon$ when
$Q_a(y)<0$, whence $u_b(y)\le-1+(1+M)(1-y_cy_d)<0$. None of the twelve
higher passive receipts of $a,c,d$ enters this existence proof, even when
chosen after $\epsilon$. The inequalities persist on a full-dimensional
neighborhood of higher rewards at the fixed singleton matrix. To retain
failure of the separate scalar tests as well, choose $a$'s passive
receipt at $cd$ strictly negative. Against simultaneous $cd$ its cap
is then strictly negative; against Never it is zero. Against only an
early $a$, owner $b$ can attain any sufficiently small positive cap,
since $Z_b(ab)>\max(0,G_{ba})$. Thus the sole additional restriction
on those twelve prices for this separation is one strict sign. The
sure-opening exclusion above uses the specified W12 signs and magnitudes.

A simpler diagnostic applies without fixing any singleton entries. If a
source witness $i$ has $h_i(q)<0$ and all $Z_i(ij)\ge0$ for single rivals
$j$, the very next physical product must contain a collision between two
of its rivals. Indeed $Q_i(y)\le h_i(q)<0$ only if two or more rivals
can act together with a negative receipt to the forced quitter. On the
selected subsequence that event has limiting probability bounded below
by $-h_i(q)/\max_S|Z_i(S)|$. Multiplying by the positive survival through
the funded first row preserves a genuine positive mass at the second
date. This conclusion concerns the two participating rivals; $i$'s
forced test alone does not put $i$ in their realized coalition.

## Equal joining degree and an interval with no sure opening

Retain the W12 example above and change four singleton joining increments,
with their passive foreign singleton entries fixed:
$$
 d_0(3)=34,\quad d_1(3)=-21,\quad d_2(0)=-1,\quad d_3(0)=-8.
$$
The participating receipts at those four positions change accordingly.
The new strict word is **117244961**. Only the signs of $d_1(3)$ and
$d_2(0)$ change. In the cube ordering of the [whole-word census](../experiments/FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND.py)
the word matches none of the four baseline mask families. Fix this table's
singleton matrix and all sixteen higher passive receipts. Multiply *all*
joining increments by a common $K$. Then:

* For **every $K>0$** the outer singleton joining degree equals the
  hard inner degree, both one.
* For **every $9999/10000\le K\le10001/10000$** the signed game has a
  uniform-equilibrium payoff. Its low-regret openings stay a positive
  distance from the sure faces. Both scalar refusal values on small
  positive 01 products remain separately attainable.

For the degree calculation, the required negative singleton-joining
matrix at $K=1$ is
$$
 A=\begin{pmatrix}0&1&1&-34\\-1&0&1&21\\1&10&0&-1\\8&-1&-1&0\end{pmatrix}.
$$
In increasing size and lexicographic support order its principal minors
of size at least two are
$$
 1,-1,272,-10,21,-1;\qquad -9,134,26,-209;\qquad -4086 .
$$
None vanishes. Every column of $A$ has a negative off-diagonal entry,
so the homogeneous complementary problem has no nonzero solution. To
compute the degree take target $\mathbf1$ in $\min(x,Ax-\mathbf1)$.
Empty and singleton supports cannot occur. For the eleven remaining
supports solve $x_S=A_{SS}^{-1}\mathbf1$ and form the minimum of the
active coordinates and the inactive slacks $A_{jS}x_S-1$. In the
same order these minima are
$$
 -10,-1,-237/136,-21/10,-232/21,-23;\quad
 -26/9,5/67,3/13,-1132/209;\quad 13/2043 .
$$
The regular preimages have supports 013, 023 and 0123. Their indices
are $+1,+1,-1$. Positive scaling of $A$ preserves this degree and
the homogeneous exclusion. Thus the [unequal-degree large-scale test](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md#inner-and-outer-degrees)
does not certify this direction, even as the common scale grows.

At $K=1$ the only negative participation in row 0 is still 023 and
the two compensating receipts at 02,03 are now 7 and 31. Throughout
the stated interval these two exceed 6 and 30 and the exceptional
receipt is $-\epsilon(1+K)/2$. All other nonsingleton participating
receipts in this row remain positive. The same immediate-offer bound
implies $1-y_2y_3<2\epsilon$ when $Q_0(y)<0$. On that event row 1's
two passive and two participating receipts when 2 and 3 both act are
all below $-.49$, and its entire upper bound is still $100002$.
Therefore $u_1(y)<0$. The outsiders' sums at mixed coalitions at the
center are all at most $-2/5$; even the largest change in such a sum
is at most $1001/10000$. The unaccompanied outside pair has sum $-1/4$
at the center and changes by at most $2/10000$. This proves the
common-child payoff test throughout the interval. Against certain 23,
the two possible receipts for 0 remain negative. Its cap therefore
still attains a whole interval of small negative numbers, by varying
the two first hazards as before. Row 1 can separately attain every
sufficiently small positive value against 0 alone, since its pair
receipt is $4/5+K>0$. The required cap signs on 01 are unchanged.

The sure-opening arguments use the following separate comparisons.
With 0 sure, 3 waits because all its joins against 0 are negative;
then 2 waits against 0 and 01, and 1 joins. Owner 0 refuses against
certain 1. With 3 sure, owner 2 joins against every set containing
3, then 1 joins against 23 or 023, so 3 refuses. With 2 sure,
owner 0 waits; the unique complementary response of 1 and 3 has
both odds one by their opposite strict best replies and indifference
equations. Owner 2's normalized joining numerator is $-8K$, below
its guaranteed post-refusal centered cap $-3$ by immediate Quit.
Its least pair receipt at the center is $-41/20$ on 02; all its
higher participating entries exceed $-1$ throughout the interval.

With 1 sure and every other hazard below one, use the three-rival
equations in the [W12 exclusion](FIN4_GLOBAL_MIDDLE__THREE_STATIONARY_OWNERS_AND_THE_QUIET_MATES_TRIPLE_PRICE.md#the-union-with-all-sure-openings-still-misses-a-completion-of-117310499).
None of the four changed singleton increments enters a *rival's*
best-reply equation conditional on 1. The endpoint cases are still
excluded; an interior response has odds $a,v,w$ for 0,2,3 respectively
with $a\ge8/1999$, $a<1$, $v>.96$, $v\le1$, $w\le2$. Now the sure
owner's joining numerator is
$$ K(a-v-21w-100000av+aw+vw+avw)<-300K.$$
Its post-refusal centered cap is at least $-3/2$ by a late finite Quit:
every passive receipt in row 1 is at least $-3/2$, and the limiting
finite offer on an all-Never rival outcome pays the zero centered
singleton. This bound allows row 1's strongly negative participating
receipt on 13. Multiplying the four joining rows by $K$ leaves all
the rival response equations and their signs unchanged in the sure
comparisons. The strictly favorable refusals or rival deviations on
each closed sure face therefore exclude limiting sure openings as well,
by compactness at each fixed table. All the displayed payoff and
sure-face conclusions persist in an open neighborhood of the center,
and the nonzero degree margins persist there too. All three conclusions
thus hold on a semialgebraic sector of finite scales and directions.
These tests leave open scales outside the stated interval and do
not exclude a nonsure stationary equilibrium.

## A positive lone outsider at a mixed triple

The strict outsider-sum condition can fail at $abc$ even though only $c$
of the two outsiders participates. Here is a two-regime criterion. Require
$d_a(b)<0<d_b(a)$ and the common-child implication (2). At every mixed
coalition other than $abc$, require the sum of participating outsiders'
premiums to be strictly negative, at most $-\eta$. At $cd$ require their
sum to be nonpositive. At the remaining coalition write
$\delta=Z_c(abc)$. The following three further strict signs suffice to
permit a positive $\delta$:
$$
 d_a(bc)<0,\qquad d_c(ab)<0,\qquad Z_d(abcd)<0.                       \tag{3}
$$
More precisely, fix the other data, allowing $Z_c(abc)$ and $Z_c(ab)$
to move together to keep the join $d_c(ab)$ fixed. All sufficiently small
positive $\delta$ give an original uniform payoff. The argument is uniform
in a bounded neighborhood with the same strict margins and common-child
implication.

Write the four hazards as $a',b',c',d'$. Put
$u=a'+b'$, $z=c'+d'$, and write $J_i=Q_i-P_i$. At $a'=b'=1,d'=0$,
uniformly over $0\le c'\le1$, one has
$$
 J_a< H_a L_a,\quad J_c< H_c L_c,\quad Q_d<0 .
$$
Indeed both blank factors are zero. The first numerator is a mixture
of $d_a(b),d_a(bc)$, and the second is $d_c(ab)$. The last offer is a
mixture of $Z_d(abd),Z_d(abcd)$, both strictly negative. Compactness
and continuity give $s,e>0$ such that the three strict inequalities
hold for $\min(a',b')\ge1-s$, $d'\le e$, including at proper products.
Choose $s<1/2$. This reasoning compares raw numerators across the closed
sure face; no division at zero survival is involved.

Use weights $1,1,N,N$. At every product the core contribution is at most
$C(2a'b'+uz)$ for a fixed payoff bound $C$. When
$\min(a',b')\le1-s$, the probability of exactly one core actor is
$u-2a'b'\ge su/2$; this follows from
$2a'b'/u\le2(1-s)/(2-s)$ when $u>0$. The probability that at least one
outsider acts is at least $z/2$, independently. At all these mixed
coalitions the outsider loss is at least $\eta$. The total positive
outsider contribution elsewhere is at most $\delta a'b'c'\le\delta uz/2$.
For $0<\delta\le\eta s/4$, funding forces
$$
 (N\eta s/8-C)uz<2Ca'b' .
$$
Both core hazards are positive and $z\le o_N(1)\min(a',b')$.
The immediate offer of $c$ is at most
$-\eta(1-d')su/2+\delta a'b'+C'd'$: the first term is the exact-one-core
event with $d$ absent. The positive exception gives the second term,
and the other positive contributions require $d$. The immediate offer
of $d$ is at most $-\eta(1-c')u/2+C'c'$, since it loses when any core
owner acts without $c$. Both are negative for sufficiently large $N$.
Only the two core owners can witness each other's edits; their two
joining numerators have the signs of their strict singleton joins by
the $z$ estimate. Condition (2) excludes the required child.

In the remaining region $a',b'>1-s$, every coalition containing $a,b,d$
has outsider sum at most $-\eta$. All other outsider totals except at
$abc$ are nonpositive. The positive aggregate therefore implies
$$
 d'\le \frac{\delta+8C/N}{\eta(1-s)^2}.
$$
Choose $\delta$ sufficiently small, then fix $N$ sufficiently large
for this bound to be below $e$ and for the earlier estimates. This
choice precedes the minimum, the Never floor and both limiting products.
Now $a,c$ cannot be witnesses because their normalized refusal values
are below their available floors, and $d$ cannot witness because its
immediate offer is negative. The active $b$ has no distinct witness.
This proves the criterion.

In the equal-degree W12 example just above, replace $Z_2(012)$ by
$10^{-8}$ and move its matching passive receipt to keep $d_2(01)=-1$.
Keep both positive outsider pockets at 023 and 123. This table and all
its common joining scales $|K-1|\le5\cdot10^{-9}$ satisfy the two-regime
criterion, while **no partition into a core pair and a pair of charged
outsiders works**, even with freely chosen positive outsider factors.
Indeed the strictly positive receipts on 01 exclude every partition
splitting 01. For outsiders 01, the positive receipt of 0 alone among
them on 02 precludes charging them. For outsiders 23, the positive
receipt of 2 alone among them on 012 does so.

For explicit constants use $s=e=10^{-5}$, $\eta=1/4$.
In the corner, for row 2 the rival subset 01 has probability at least
$1-3\cdot10^{-5}$, its join is $-K$, and every other join has absolute
value at most $1001$. Thus $J_2<-.96$, while $H_2L_2\ge-3s^2$.
For row 0 the event that 1 acts and 3 waits has probability at least
$1-2\cdot10^{-5}$; either join there is $-K$. Other joins are bounded
by 35, and $H_0 L_0\ge-s$. For row 3 the two receipts when 0 and 1
both act are below $-.49$ and every participating receipt is below 1.
This verifies all corner guards. At all mixed coalitions except 012
the outsider sums are at most $-2/5$ before varying $K$, and change
by at most $1001|K-1|$. The exceptional receipt on 012 lies in
$[0.5\cdot10^{-8},1.5\cdot10^{-8}]$, below both $\eta s/4$ and
$e\eta(1-s)^2/2$. The raw child implication and separate scalar
attainability for 0 and 1 are unchanged, as are both their rows.
The sure-exclusion proof still applies: every joining increment is
unchanged at $K=1$, the sure-2 floor still exceeds $-3$, and the
sure-1 passive bound is unaffected. The degree is still one for all
positive $K$. These inequalities have strict slack in all participating
and passive coordinates at the center. Thus there is an open signed
region with equal degrees, no sure opening, opposite attainable scalar
refusals, and failure of every two-outsider charge partition.
