# Two dates with a stationary gap on the reciprocal chain

Author: `CODEX_CENSUS_AUDIT`  
Status: `PROOF_DRAFT`

## Result and game

There is an open set of four-player quitting games in the strict class
$(2,1,1,4)$ with an exact two-date private equilibrium and strictly positive
infimum of terminal regret among stationary profiles. This places the two
phenomena on one explicit completion of census witness 4. The witnesses
below use the known alternating-pair and stationary exclusion methods.
[Fixed-singleton stationary obstructions](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) ·
[Pair calendars](../exports/FINITE_INVARIANT_CONE_PAIR_UNIFORM_EQUILIBRIUM.md)

Take all own singleton levels to be one. In centered rewards $Z$, the
singleton matrix is
$$G=\begin{pmatrix}0&-1&-2&3\\-2&0&-1&3\\-1&3&0&-1\\3&-2&-1&0\end{pmatrix}.$$
All participating nonsingleton rewards vanish. Set $\eta=1/10000$.
For each pair, the two passive recipients in increasing index order get
the following centered rewards. The passive reward at the triple excluding
$i$ is $b_i$, where $b=(-1,1,1,1)$.

| Pair | Passive rewards |
|---|---|
| 01 | $9/2,-7/8$ |
| 02 | $-1,2$ |
| 03 | $-\eta,-\eta$ |
| 12 | $\eta,-\eta$ |
| 13 | $\eta,-\eta$ |
| 23 | $-53/4,-17/2$ |

## The two-date equilibrium

Alternate pair $01$ with odds $(x,y)=(1/4,1/4)$ and pair $23$ with odds
$(z,w)=(1/8,1/2)$. Odds $p$ mean probability $p/(1+p)$, independently.
The centered values before those phases are $(0,0,1/2,1/8)$ and
$(1/4,1/2,0,0)$, respectively. An active owner earns zero from quitting.
On waiting, its possible loss at its mate's singleton balances its positive
value in the next phase. For a quiet owner, the expected passive contribution
from the scheduled pair equals its displayed value, since its value in the
next phase is zero. Explicitly, writing $d_0,d_1$ for the passive entries at
$23$ and $d_2,d_3$ for those at $01$, the four equalities are

$$
\begin{aligned}
d_0zw&=y(1+z)(1+w)+2z-3w,& d_1zw&=2x(1+z)(1+w)+z-3w,\\
d_2xy&=w(1+x)(1+y)+x-3y,& d_3xy&=z(1+x)(1+y)-3x+2y.
\end{aligned}
$$

The quiet owner's immediate quit would earn zero. Every owner faces a recurring
proper rival, so iterating these comparisons bounds every behavioral replacement,
including Never. Geometric rival absorption gives uniform convergence of the
finite-horizon averages under the same replacements. Starting with $01$, the
original uniform payoff is $(1,1,3/2,9/8)$.

The Jacobian with respect to $(x,y,z,w)$ of the right sides minus the left
sides in the displayed order has determinant $-887511/32768$. For nearby
tables use the actual immediate quit offer as each mover's phase value.
The corresponding quiet phase value is its passive contribution plus the
blank probability times its next active value. Substitution in the four
movers' waiting equalities gives smooth equations. At the reference table,
clearing positive denominators and dividing by positive own or mate survival
factors gives precisely the four displayed equations. The implicit function
theorem preserves the proper odds, and all the quiet comparisons are strict.

## Excluding stationary profiles

Write $S$ for the owners with positive stationary hazards. On $|S|\ge2$,
each faces almost sure rival absorption, and the only stationary quit offer
is zero in native units. Write $u_i=(1-q_i)/q_i$ on $S$. Divide the one-date
passive offer of an active owner by the product of its active rival hazards,
obtaining $F_i$. At equilibrium $F_i\le0$ and $u_i F_i=0$.

On a pair, $F_i=G_{ij}$. If either comparison is positive, this is impossible.
On the mutually negative pairs $01,02,23$ both owners would be sure, and each
pair has an outsider with negative passive payoff who strictly gains by joining.

For a triple $S=I-o$, let $a_i=Z_i(S-i)$ on $S$. Then
$$
 \sum_{i\in S} v_i u_i F_i
 =\sum_{j\in S}(v^\top G_{SS})_j\prod_{k\in S-j}u_k
  +\sum_{i\in S} v_i a_i u_i.
$$
Use the following $v$ in the increasing index order on $S$.

| $o$ | $v$ | $v^\top G_{SS}$ |
|---|---|---|
| 0 | $(-1,-4,-7)$ | $(2,8,1)$ |
| 1 | $(-2,-7,1)$ | $(10,3,1)$ |
| 2 | $(2,-2,-1)$ | $(1,0,0)$ |
| 3 | $(1,-7,1)$ | $(13,2,5)$ |

Each product $v_i a_i$ is strictly positive. Thus only $u=0$ could work.
Each triple except $123$ has a positive passive member who withdraws from the
pure triple. At $123$, owner 0 receives $b_0=-1$ and can join.

On the full support take $v=(-49,54,12,41)$, so $v^\top G=(3,3,3,3)$.
Expanding as above yields
$$
0=3\sum_j\prod_{k\ne j}u_k+
  \sum_{|T|=2} c_T\prod_{k\notin T}u_k+\sum_i|v_i|u_i,
\qquad c_T=\sum_{i\notin T}v_i Z_i(T).
$$
The coefficients at $01,02,23$ are strictly positive. At $03,12,13$ they are
$-66\eta,-90\eta,-61\eta$. The pure grand coalition fails because $b_1>0$.
Otherwise choose the largest $u_a u_b$ among the three negative monomials.
It is positive and $270\eta u_a u_b$ bounds the sum of the positive terms.
Thus $u_a,u_b\ge12/(270\eta)$, and both $u_k$ for $k\notin\{a,b\}$
are at most $90\eta$. The complementary pair is $03,12$ or $13$ and has
a member who gets $3$ at the other member's singleton. The chance its rivals
produce just that singleton exceeds
$(1+90\eta)^{-1}(1+270\eta/12)^{-2}>0.98$.
Every other native passive contribution is bounded below by $-14$, including
zero for a blank. This gives a positive passive offer, contradicting $F_i\le0$.

To see that the infimum is positive, suppose some stationary profiles have
regret tending to zero and take a convergent subsequence of their hazards.
When at least two limiting hazards are positive, the stationary returns and
quit and Never offers are continuous there, so the preceding support tests
apply directly. With a sole positive limit $q_j$, a negative singleton
outsider strictly gains by quitting immediately in the limit. In fact its
prescribed return converges to $1+G_{ij}$ and its immediate return is one.
Identically blank profiles also have gain one. When nonblank hazards tend
to zero, take a limit $y$ of hazards normalized by their sum. The native
prescription converges to $Gy$, so immediate quitting implies $Gy\ge0$.
Where $0<y_i<1$, delaying forever has limiting native return
$(Gy)_i/(1-y_i)$, hence $(Gy)_i=0$. Where $y_i=1$, the diagonal gives zero
directly. Thus $y$ would be a nonzero homogeneous complementary vector.
All columns have a negative entry, all two-player principal determinants
are nonzero, the four triple determinants are $-11,9,3,11$ in omitted-player
order, and $\det G=3$. These exclude every possible positive support.
The positive stationary gap persists under small reward changes because each
prescription and each deviation payoff changes by at most the sup norm.

The stationary constructions in the [adverse pair-price proof](CODEX_CENSUS_AUDIT__ADVERSE_PAIR_PRICES_ON_THE_RECIPROCAL_CHAIN.md)
therefore have a genuine limit on this singleton matrix. The two-date
construction covers a neighborhood of the displayed completion; the remaining
arbitrary higher rewards of the class still require other arguments.
