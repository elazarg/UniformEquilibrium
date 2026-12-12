# A funded triple and a profitable withdrawal in the dynamic region

All comparisons below are on actual signed private calendars at
the supplied table. Write $s_i=r_i(i)$ and
$S(T)=\sum_{i\in T}(r_i(T)-s_i)$ for the raw participant sum.
Use the [first substantial date theorem](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md#1-the-source-coalition-and-its-physical-row),
which applies to any near-minimizer of a hypothetical failed
table, without changing its monetary entries or selecting a common
raise. Its total debt infimum is denoted by $m$. On an actual
near-minimizing sequence the selected date has original reach
tending to one and product $q$ with $\sum_T p_q(T)S(T)>0$.
The positive lower bound on this weighted sum supplied by that
theorem can depend on $m$.

## A raw upper bound on the debt and a same-date withdrawal test

For any nonnegative numbers $a_i$ with
$\sum_{i\in T}a_i\ge S(T)$ on every nonsingleton, put $D=\sum_i a_i$.
Then $m\le D$. To prove this, lower each participant's receipt on
each nonsingleton by $a_i$, preserving singletons, nonparticipant
receipts and Never. The modified table has all participant sums
nonpositive and therefore has a signed uniform-equilibrium payoff:
positive minimum debt would violate the first substantial date
theorem. Returning to the supplied table increases a given player's
gain from any fixed replacement by at most $a_i$ since both terminal
receipts shift by a quantity in $[0,a_i]$. The infimum bound follows
using the original terminal criterion. One may take the minimum of
$D$ under these finite inequalities or use any explicit feasible
upper bound.

For each row choose a finite lower bound $l_i$ on its attainable
continuation cap, centered at $s_i$. For instance the minimum of
its centered receipts upon quitting, including its own singleton,
is guaranteed by quitting at the first future date. Let
$$
 W_i(q)=q_i\left[-\sum_{\emptyset\ne A\subseteq-i}
              p_{q,-i}(A)d_i(A)+p_{q,-i}(\emptyset)l_i\right].
$$
This lower-bounds the improvement from withdrawing whenever its
private first action at the selected date would be Quit. Keep
its other private branch unchanged. If another player quits, the
difference is exactly $-d_i(A)$; if every rival waits, follow the
guaranteeing reply. Prefix imitation multiplies this gain by the
actual reach. Consequently
$$
     \inf_{q:\ \sum_T p_q(T)S(T)>0}\max_i W_i(q)>D             \tag{1}
$$
suffices for an original signed uniform-equilibrium payoff. Indeed
on a putatively failed table the same-calendar lower bound on total
debt on its first funded date would exceed its global upper bound
along a minimizing sequence. The criterion neither equates two
calendars nor assumes vanishing regret at a positive minimum.

A convenient special case has one positive coalition $C$ of size
three, with $S(C)=\tau>0$, and all other nonsingleton sums at most
$-\sigma<0$. A single price edit of size $\tau$ also proves
$m\le\tau$: subtract it from any one participant's receipt on $C$,
or subtract it from that row's $C$ receipt and the corresponding
nonparticipant receipt together. Write $o$ for the outsider and
$d_h(C-h)=-c_h<0$ for some $h\in C$. A positive weighted sum
implies $p_q(C)>0$ and
$$
   (1-q_k)/q_k\le\tau/\sigma\quad(k\in C),\qquad
    q_o/(1-q_o)\le\tau/\sigma ,
$$
by comparing the probabilities of $C-k$ and $C+o$ with $C$.
If every centered original terminal receipt of $h$, including
Never, has magnitude at most $H_h$, then with
$\epsilon=\tau/\sigma<1/3$ this yields
$$
      W_h(q)\ge (1-\epsilon)
                     [c_h-3\epsilon(c_h+2H_h)]                  \tag{2}
$$
whenever the bracket is positive. The two other members of $C$
quit and $o$ waits with probability at least $1-3\epsilon$,
where withdrawal gives $c_h$. A worst-case terminal bound covers
every other branch. If (2) exceeds $\tau$, the game is paid.
Only one row's monetary bound enters. Strict inequalities give
a nonempty open finite-price region whenever met with slack.
The [funded rival and safe child test](GLOBAL_INDEPENDENT__ONE_FUNDED_PAIR_AND_A_SAFE_CHILD_REFUSAL.md)
also studies physical funded products, using cap ties and child
security. Here a comparison with an actually solved neighbor
directly bounds the original minimum debt.

## A paid W1 table for which both high-L stationary and solo tests fail

Use printed W1, observer 0 and children in the cyclic order $123$,
with own levels one. In every child row give its favorable join
$-10$, its double-core join $-1/10$, its join against $o$ alone
$2$, and its three joins against larger rival sets containing $o$
the value $1$. Its adverse join is respectively
$(M_1,M_2,M_3)=(1/10,1/10,3/2)$. Give its passive receipt at its
two core rivals the value $1/10+\tau/3$; its three other higher
passive receipts are $-10$. Take $\tau=10^{-4}$. Observer higher
passive receipts are zero and its seven joins are all $-L$ with
any $L\ge10$.

On the core triple $S(C)=\tau$, and all six pair and all other
higher participant sums are at most $-1$: a core pair has one
receipt at most $1/2$ and the other $2-10=-8$; an observer pair
has core receipt one and observer receipt at most $3-L$; every
larger coalition involving $o$ gives its participating children
$-9$. All child centered receipts, including Never, are bounded
by ten. Formula (2) exceeds $.09$, whereas $m\le.0001$. The
original game therefore admits a uniform-equilibrium payoff for
**every** $L\ge10$ (no equilibrium construction is required by
this payoff proof).

At a three-proper stationary core product some row has favorable
odds $y\ge x$ for adverse odds $x$. Its joining polynomial
$M_hx-10y-xy/10$ is strictly negative and its conditional passive
mean $[-x+2y+(.1+\tau/3)xy]/(x+y+xy)$ is strictly positive.
The [whole-word stationary test](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#an-exact-stationary-test-at-arbitrary-core-prices-in-the-same-strict-word)
therefore has $K<1$ and excludes arbitrarily accurate stationary
play when $L$ is sufficiently large. No sure opening can approximate
equilibrium at any fixed one of these games by the strict joining
word 77372135. The negative observer value $V_1=-3/7$ and
$M_3=3/2>1$ violate the canonical solo-cycle test. The
[vanishing-collision analysis](CONSTRUCTIVE_FIN4__ONLY_THE_CYCLIC_CHILD_CAN_HAVE_VANISHING_COLLISIONS.md)
then forces material collision on every low-regret calendar, even
allowing arbitrary initial plans and off-path punishments. The three
observer-donor core joins are $2$, exceeding the hostile singleton
loss one, so the positive small-increment pulse test does not apply.

## Three hazards at the same funded date, uniformly at a solved boundary

More generally suppose all six pair participant sums are at most
$-\sigma<0$ and all higher participant sums at most $B>0$.
In descending order write $q_{(1)},\ldots,q_{(4)}$. At every
positive-weighted-surplus product, its top exact pair has
probability at least $q_{(1)}q_{(2)}(1-q_{(3)})^2$, while the
total probability of three or more is at most
$4q_{(1)}q_{(2)}q_{(3)}$ by the union bound over its four triples.
Therefore
$$
         q_{(3)}\ge\min(1/2,\sigma/(16B))=:b>0 .
$$
In particular at the first funded date of every sufficiently close
near-minimum, at least three actual hazards are bounded below by $b$
and the event of at least three quitters has probability at least
$b^3$. These lower bounds are independent of the possibly tiny
positive debt $m$. If each triple and grand sum is also either at
most $-\sigma$ or strictly positive, the probability of the union
of positive-sum coalitions is at least
$\sigma b^2/(B+\sigma)$, since the probability of two or more is
at least $q_{(1)}q_{(2)}\ge b^2$. One actual positive-sum triple
or grand then has at least one fifth this conditional mass: there
are five such possible coalitions. These are inequalities at the
same original product as the funded-source theorem. Three positive
hazards alone need not all be proper.

For example, consider a bounded sequence of original failed tables
in this sector converging to a solved table with the same pair
margin. By continuity of the infimum, their minimum total debts
go to zero. For each table choose an actual near-minimum sufficiently
close relative to its own first-date constants that the prescribed
reach of the source date tends to one. These selected calendars
have vanishing regret at the limit table itself by uniform payoff
comparison. By compactness their marked products and actual child
payoff vectors have limits. If the limit table excludes approximate
sure openings, as in the strict word here, every limiting marked
hazard is strictly below one: after the almost-certain prefix,
any sure limit with the near-best-reply comparisons would violate
the sign-only sure exclusion, independent of the bounded child.
Hence at least three are genuinely proper. Their local endpoint
changes imply indifference against that same unedited child's
payoff vector in the limit. This supplies an explicit meeting point
between the positive-minimum source on the approaching failed
tables and vanishing-regret product evidence at the boundary.
It neither assumes a failed table exists nor identifies a general
collision-forcing date with a funded one outside this stated sector.
