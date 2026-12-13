# Excursions with unvisited states

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can the game up to the next return supply the continuation
when travel back at the announced payoff is impossible?
We prove a result for a state $o$ that every live end
component contains. There can be many nested components.
The other states may be visited only after a deviation, or
with probabilities tending to zero at unrelated rates.

There are two results here.

* A derivative estimate for arbitrary menus and transitions
  under the return-time hypothesis. It uses the probability
  of actual termination during the whole excursion. Even a
  state never visited in the limit can determine this derivative.
* An existence theorem allowing several players each to
  initiate excursions. The test on the game away from $o$
  only concerns the initiator's payment, and only at prices
  above the solo quit thresholds. It permits equilibria
  there that end the game instead of returning.

## Setting

Use finite nonempty sets of players, states and actions.
Players act simultaneously with independent randomization
given the public history of realized states and actions.
There is no additional signal. At $s$ a pure joint action
$a$ gives a signed current payment $g(s,a)$ and a law of
the successor $t$. Designated terminals $z$ pay $r(z)$
forever with self-loops. Write $S$ for the remaining live
states, $o\in S$, and $M\ge1$ for an absolute payment bound.
Use [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
for the independent-opponent levels, uniform punishments
and identification. In particular
$$
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
    \mathbb E_{\alpha_i,u_{-i}}
          [d g_i(s,a)+(1-d)P_i^d(t)],\quad
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),\quad p_i=P_i(o),
$$
where $u_{-i}$ is a product. At a terminal $P(z)=r(z)$.

An excursion starts at any live state and stops on the
first transition to $o$ or a terminal. Thus from $o$ it
takes at least one step. Assume throughout that **no
nonempty subset of $S\setminus\{o\}$ admits a pure profile
at each of its states keeping play there surely**. This
is equivalent to every live end component containing $o$,
by taking a sink of a closed set. Under arbitrary play
excursion lengths have a common geometric tail in blocks.
Indeed successively delete states without a profile
keeping play in the remaining set, starting with
$S\setminus\{o\}$. From each deleted state every profile
gives a positive chance of stopping or moving to an
earlier deletion. Finiteness gives a common positive lower
bound for this chance. Include one extra step from $o$.

Pay $x$ on return and the terminal vector on termination,
ignoring current payments. For a stationary product rule
$q$ let $V_s(q,x)$ be the expected excursion payment
and $d_s(q)$ the probability of termination, starting at
$s$. Set $W=V_o$, $d=d_o$ and use branch values
$$
    U_o=x,\qquad U_z=r(z),\qquad U_t=V_t(q,x)
                         \quad(t\in S\setminus\{o\}).
$$
A root requires the product at each state to be Nash
for the payments $\mathbb E_a U_t$. An **outside root**
only imposes this away from $o$ and needs no rule at $o$.
All values are continuous in the data $q,x$ by uniform
tails and given by finite linear equations with unique
solutions. At roots each player is optimal against the
given opponents even among all unilateral behavioral
changes up to stopping. Iterate the one-step inequalities
and use the uniform tail. The same holds for outside
roots starting away from $o$.

## Existence theorem

At $o$ give each player one Wait action. All waiting
returns immediately. Classify the other actions as
moves and quits, subject to the following rules.

1. A solo move $\alpha$ by $i$, against the other Wait
   actions, stays live and has $\mathbb E_\alpha P_i(t)<p_i$.
2. A solo quit has positive probability of termination.
   Any remaining probability returns immediately to $o$.
3. Any profile with at least two non-Wait actions has
   positive probability of termination. Its other
   transitions may be arbitrary.

Write $S_i^*$ for the largest own conditional terminal
payment on a solo quit by $i$, using $-M-2$ for no quit.
For some $0<\eta<1$ require that for all prices
$$
 x\in\prod_i[p_i-\eta,M+1],\qquad x\ge S^*,
$$
every outside root and every solo move $\alpha$ by $i$ satisfy
$$
                  \mathbb E_\alpha U_{t,i}\le x_i.             \tag{1}
$$
This is a test on finite arrays with real quantifiers.
For example it holds if on every terminal reachable on
such a trip before return the initiator gets at most
$\max(p_i-\eta,S_i^*)$. The payoffs on a move meeting
another player's quit at $o$ are unrestricted.

**Theorem.** Under these conditions there are fixed
vectors $v(s)$ such that for every $\epsilon>0$ there
are a behavioral profile $\sigma$ and a threshold $N$
satisfying
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})
     \le g_{n,i}(s,\sigma)+\epsilon
$$
for every start, $n\ge N$, player and unilateral behavioral
replacement $\tau_i$. Here $g_n$ denotes expected average
payments over the first $n$ stages.

We prove existence first at $o$. This suffices. Price
return at the solution there and take any outside root,
which exists by Brouwer applied to the projection map
below. Use its values as targets elsewhere. Follow the
outside rule to stopping and reset to the solution upon
return. The expected length before stopping is uniformly
bounded even under deviations. The error in expected
totals due to the prefix, including a possible truncation
at the horizon, is bounded by a constant times that length
in expectation. With accuracy $\delta$ at $o$ and threshold
$N_\delta$, the remaining error in prescribed totals or
in the upper bound on deviating totals is at most
$2\delta n+2MN_\delta$. Condition on each history of
return and use optimality up to stopping. This gives
the assertion by taking $\delta$ small, then $n$ large.
Prescriptions combine by the public start.

## Height inequalities for excursions

In this section and the derivative lemma we use only
the setting and the return-time hypothesis. Suppose
$o$ has no solution. Use the construction in
[the stopped-game argument](CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md)
with the monitored trials of
[R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md).
We give the details specific to excursions.

At a cap $v\ge P(s)$ let $A_s(v)$ be the infimum,
over bounded public experiments from $s$ capping all
unilateral expected payments by $v$, of
$$
          \Pr(\text{failure})+\sum_i(v_i-\mathbb E R_i).
$$
Experiments stop on a terminal paying $r$ or on failure
while live paying $P$ there. The duration has a finite
deterministic bound for each experiment and $R$ denotes
its stopped payment under prescription. There are no
stage payments in this test.

At $o$ the cost has strictly positive infimum. Otherwise
take a sequence with vanishing costs and a convergent
subsequence of the necessarily bounded caps. On failure
identify and punish at the actual level with accuracy
tending to zero. Under any unilateral replacement the
unconditional probability of a wrong assignment is at
most $2(|I|-1)$ times the square root of the prescribed
failure mass by L. Under prescription the bounded change
on failures has vanishing expectation. For each experiment
its duration bound and all punishment thresholds are
negligible fractions of every sufficiently large horizon.
Thus the limiting cap solves $o$. No cost lower bound
is assumed at the other states.

Take $0<\xi<1$ small, a common smooth translation density
compactly supported in $(2\xi,3\xi)^I$ and a small positive
linear tilt $b$. Use
$$
 K_s=\prod_i[P_i(s)-\xi,M+1],\qquad K=K_o,\qquad
 H_s(w)=\mathbb E_h A_s(w+h)+b\cdot w,\qquad H=H_o.
$$
Terminal heights are $H_z(r(z))=\mathbb E_h\sum_i h_i+
b\cdot r(z)$. As in R the functions are smooth on
neighborhoods of their boxes. Indeed immediate failure
gives local boundedness and the finite-duration infima
are lower semicontinuous by finite-tree compactness.
Choose $\xi$ and then the tilt small enough for all
terminal heights to lie below $\min_K H$ by at least
$\gamma>0$. If there are no terminals take any $\gamma>0$.
Use a generic tilt so distinct relative local minima
of $H$ on $K$ have distinct heights, as in
[A](CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md).

At a root with $x\in K$ we have, for all $s\in S$,
$$
 V_s\in K_s,\qquad
 H_s(V_s)\le H(x)-\gamma d_s.                                 \tag{2}
$$
For the lower coordinate bound, a reply at each state
can keep the original level a submartingale by the
limiting Bellman equation. Stopping and replacing $p_i$
on return by $x_i$ loses at most $(p_i-x_i)_+$. Thus
$$
                 V_{s,i}\ge P_i(s)-(p_i-x_i)_+.               \tag{3}
$$
The upper bound is immediate. The argument applies also
to an outside root at all $s\ne o$.

To see the second inequality, run the excursion to a
large deadline, declaring failure on timeout. On return
append an experiment at $o$ of cap $x+h$ arbitrarily
close to optimal. Under every replacement this caps
the expected payment by $V_s+h$ up to a vanishing error,
by optimality to stopping and the uniform tail. Under
prescription the mean identity for $V_s$ gives a cost
upper bound of $(1-d_s)A_o(x+h)$ plus $d_s\sum_i h_i$
and a vanishing error, at the cap enlarged by the uniform
error. Integrate over $h$ before passing to the limit,
using continuity after smoothing. Only scalar inequalities
are integrated. Add the tilt by the same mean identity
to obtain (2). In particular $H_s(V_s)$ need not be
as high as the minimum at $o$.

## The derivative at vanishing termination probability

**Lemma.** Let $q^n\to q$ be stationary products and
$x^n\to x$ prices in $K$. Suppose $q$ is a root at $x$,
and every pure action supported along a subsequence
is a best reply at the corresponding state at the limit,
using $U$ there. Suppose
$$
 d^n=d_o(q^n)>0,\qquad d^n\to0,\qquad
 G^n=\mathbb E_{o,q^n}[r(z)\mid\text{termination}]
                           \longrightarrow G.
$$
Then
$$
                         DH(x)[G-x]\le-\gamma.                \tag{4}
$$
This concerns the unprojected direction. Feasibility on
the lower faces will be checked separately. The lemma
does not require $q^n$ itself to be a root.

### States returning surely

Use the limiting rule $q$ and let $B=\{s:d_s(q)=0\}$.
It contains $o$. The rule on $B$ stays in $B$ up to
return, and at every state in $B$ every unilateral action
has expected successor level at most $x_i+\xi$ for its
owner by (3) and the root inequalities. Also $P(s)\le
x+\xi\mathbf1$ there. At $s\in B$ allow a pure profile
$a$ when the product of the supports of $q_s$ enlarged
in each coordinate by $a_i$ keeps play in $B$ surely.
Let $C$ be the states accessible from $o$ along edges
of allowed profiles in $B$.

At states of $C$ all allowed profiles stay in $C$, since
every profile in an allowed enlargement is allowed.
For each allowed profile separately, mix its added
actions in with sufficiently small positive probabilities,
independently across players. The resulting
products stay in $C$ and every unilateral action has
expected successor level at most $x_i+3\xi/2$ for its
owner. These products give all the edges needed to
reach each state of $C$ from $o$, and $q$ supplies paths
back by the return-time hypothesis. R's travel argument
therefore makes the heights agree near $x$ throughout
$C$. Indeed travel to each chosen destination using
products with positive probability to decrease distance,
stop on an unsupported action at successor levels and
fail at a late timeout. The cap $x+h$ has strict room for
these stops, including near $x$, and the prescribed
timeout probability tends to zero. Comparing costs both
ways gives equality also on a full neighborhood where
the translated caps are defined.

### Cutting at the first departure from $B$

From a state $s\in C$ consider a nonempty set of players
switching to specified pure actions against the remaining
marginals of $q_s$, with positive probability of leaving
$B$ and zero such probability under each proper subset.
Each switched action is outside the support. Every proper
subchange stays in $C$ by the enlargement definition.
On the full change a surviving successor can be in
$B\setminus C$. For the monitored trials use **departure
from $C$**. Price every departing live successor by
$U_t$ from the limiting excursion and every terminal by
its payment. Write $D_t=d_t(q)$ on live successors and
$D_z=1$ on terminals. Thus $U_t=x$ and $D_t=0$ on
$B\setminus C$.

For a singleton switch require its action to be a best
reply. Its total expected payment then equals the owner's
coordinate of $x$, so this holds conditionally on leaving
$C$ too. For any of the changes just described R (5)
and (2) give
$$
 DH(x)\big[\mathbb E[U_t-x\mid t\notin C]\big]
                  \le -\gamma\,\mathbb E[D_t\mid t\notin C].
$$
Indeed the base product and the travel products have
the required level slack. All live departure prices
are in their own boxes by (3). The height of such a
branch is bounded by (2), with the terminal bound on
actual termination. The monitored inequality uses
independent rare attempts at $s$, travel back after
survival, and stops at successor levels on unauthorized
actions. Its estimates only use bounded payments and
the stated slack, so apply to these signed rewards.
Multiplying by the probability of departure, the
extra successors in $B\setminus C$ contribute zero
on both sides. Conditioning instead on leaving $B$
therefore gives
$$
 DH(x)\big[\mathbb E[U_t-x\mid t\notin B]\big]
                  \le -\gamma\,\mathbb E[D_t\mid t\notin B].  \tag{5}
$$

### Which states matter at first order?

Run $q^n$ to return or first departure from $B$ and
write $a_n$ for the probability of the latter. Then
$$
                   d^n\le a_n\le L d^n                       \tag{6}
$$
for some fixed $L$. Indeed on leaving $B$ the conditional
chance of eventual termination on each successor is
bounded below for all large $n$, by continuity and
finiteness. The statement is vacuous if departure
is impossible.

At a state in $C$, the probability under $q^n$ of
moving to $B\setminus C$ is at most a fixed constant
times that of leaving $B$. To see this, any pure
profile giving the former transition is disallowed.
Replace some of its entries by supported actions of
$q_s$ to obtain a profile leaving $B$ with positive
probability. The latter profile has probability at
least a fixed positive multiple of the former under
$q_s^n$, by independence and the lower bounds on
limiting support probabilities. Sum over finitely
many profiles, using their fixed transition laws.
Summing over visits before stopping, the probability
of entering $B\setminus C$ is $O(a_n)$. Once there
the chance of leaving $B$ before return is $o(1)$,
by continuity of the stopped law and certain return
from every state in $B$ in the limit. Hence departures
preceded by such an entry have mass $o(a_n)$.

At each remaining state of departure split the product
into actions in the limiting supports, conditionally
normalized, and each specified action outside these
supports. For a pattern of outside actions, a zero
limiting departure probability against the remaining
marginals means zero eventually because the remaining
supports are unchanged. A nonminimal positive pattern
has negligible probability compared with a minimal
positive subpattern, since each extra factor tends to
zero. The corresponding upper bounds also hold when
a probability vanishes. Expected visits multiply all
pattern probabilities at that state by the same factor.
Thus every limiting conditional first-departure law is
a convex combination of the laws in (5). Contributing
singletons are best replies by hypothesis.

Let $\mu$ be such a limiting law of the successor upon
departure from $B$. The decomposition at first departure
gives along this subsequence
$$
 \frac{d^n}{a_n}\to\sum_t\mu_t D_t>0,\qquad
 \frac{d^n}{a_n}(G^n-x^n)\to\sum_t\mu_t(U_t-x).
$$
For the second identity use the remaining excursion
under $q^n$ on each live successor, counting zero
excess on return. Apply (5) and divide by the first
limit to prove (4). This is why it suffices to monitor
only in $C$, even if most of the actual terminations
occur outside it.

## The root calculation at the reference state

Return to the assumptions of the theorem. Take $\xi<\eta$,
also smaller than every positive gap $p_i-S_i^*$.

If $S_i^*<p_i$, Wait is the unique action attaining
the highest expected original successor level $p_i$
against all others waiting. This follows from the
strict level loss for moves and the definition of
solo quits. Two consequences are
$$
 g_i(o,\text{all Wait})\ge p_i,\qquad
 \mathbb E P_i(t)\ge p_i
          \quad\text{on any other player's solo action}.     \tag{7}
$$
For the first, against waiting opponents the unique
maximizer in the discounted comparison is still Wait
for small $d$ by convergence. Thus $P_i^d(o)\le
d g_i(o,\text{all Wait})+(1-d)P_i^d(o)$. For the
second, if it failed, tremble by that opponent with
small positive probability. Every action of $i$ would
give less than $p_i$, impossible by the limiting
Bellman equation. On another player's solo quit this
protects $i$ conditionally on termination as well.

If all players satisfy $S_i^*<p_i$, use all Wait forever
at $o$. The first non-Wait action against this prescription
has expected successor level at most $p_i$ for its owner.
Punish that player upon the transition. By (7) a deviation
at any time can gain only the punishment error plus bounded
prefix and short-tail errors in totals divided by the
horizon, uniformly over the date of the deviation. This
solves $o$. Hence under failure $S_i^*\ge p_i$ for at
least one player.

### A perturbation only at $o$

On the product of all mixed action simplexes let $L(q,x)$
list the pure-action payments $\mathbb E U_{t,i}$ against
the other current marginals at the respective states.
Let $m$ be the indicator array of move actions at $o$,
zero elsewhere. With $\pi$ Euclidean projection to the
product, use the residual in ambient coordinates
$$
             y-\pi(q+L(q,x)-m/n),\qquad q=\pi(y).             \tag{8}
$$
Its roots are products with support maximizing the
adjusted scores at each state. Ordinary roots omit
$m/n$. Total degree on a sufficiently large ball is
one by contracting the projected term to zero. These
facts apply also to the outside residual, which is
independent of the rule at $o$. All limits as $n\to
\infty$ of roots with converging prices are ordinary
roots at the limit. An action supported infinitely often
along a converging sequence must maximize there.

A root of (8) with $d=0$ must use all Wait at $o$.
In fact no quit can occur, and at most one player can
use moves by independence and rule 3. Any such supported
move would pay exactly the return price to that player,
before the penalty. Wait against those opponents pays
the same without penalty. Consequently $x\ge S^*$.
Conversely for every $x\ge S^*$ in $K$, all Wait together
with **any** outside root solves (8), by (1).

For $x>S^*$ these zero-termination roots together have
degree one. Indeed at every such root Wait is strictly
best for each player after adjustment. Compactness
gives neighborhoods where all the $o$ coordinates of
the projected response equal all Wait, by the strict
cutoff for the projection at this pure product. The
other coordinates give exactly the outside residual.
Take a product of a small ball about all Wait with
an isolating neighborhood of the entire compact outside
zero set, shrinking the latter neighborhood if necessary.
The degree is the product of one with the total outside
degree, hence one. With no other state the second
factor is one by convention. The calculation never
selects a continuous outside equilibrium.

### The lower faces despite the penalty

For all sufficiently large $n$, every root of (8)
at every $x\in K$ satisfies
$$
              W_i(q,x)\ge x_i\quad\text{if }x_i\le p_i-\xi/2.
                                                                    \tag{9}
$$
Indeed choose at $o$ a pure reply against the given
opponents with expected original successor level at
least $p_i$. Such a reply exists by the limiting Bellman
equation. By (3) off $o$, if $h$ is its immediate
termination probability, the unadjusted payment is
at least
$$
           p_i-(1-h)(p_i-x_i)=x_i+h(p_i-x_i).
$$
If it is a move, the opponents have probability bounded
away from zero of at least one non-Wait action. Otherwise
the strict original level loss against waiting opponents
persists. By rule 3 and finiteness this bounds $h$ away
from zero uniformly for these replies. Thus even after
the penalty the score is at least $x_i$ for large $n$.
If the reply is not a move there is no penalty. The
maximal adjusted score is at most the prescribed
unadjusted value $W_i$, proving (9).

It follows that for any converging sequence of roots
of (8) at orders tending to infinity with $d>0$ tending
to zero, each limiting conditional terminal vector
$G$ gives feasible strict descent at the limiting
price $x$. Indeed (4) gives the derivative, while
$W=x^n+d(G^n-x^n)$ and (9) give $G_i\ge x_i$ at every
lower endpoint of $x$. At upper endpoints feasibility
is automatic. In particular (9) is exact even if $d$
is much smaller than $1/n$.

### Contact

Put $f(x)=\min_i(x_i-S_i^*)$. At any price with
$f(x)=0$, take a solo quit attaining a binding
threshold and write $G$ for its conditional terminal
vector. Then
$$
                  DH(x)[G-x]\le-\gamma.                       \tag{10}
$$
Indeed use R (5) on the singleton $\{o\}$ with all
Wait as the base. Every unilateral action has expected
successor level at most $x_i+\xi$ by the thresholds
and the level losses. On survival of an authorized
attempt play returns immediately to $o$. The quit is
tied for its owner. This proves (10). The direction
is feasible since it fixes that owner's coordinate
and every other player on a lower face is protected
by (7).

## Transport of the degree

Here is the sublevel argument of A in the form needed
when the roots giving degree one can be an entire
compact set. Let $Z$ consist of the contact set
$f=0$ and all limiting inputs at orders going to
infinity with positive termination probability tending
to zero at roots of (8). This is compact by a diagonal
subsequence. Every point admits feasible strict descent
by (9)–(10) and the derivative lemma. At distance at
least $\nu>0$ from $Z$, all positive termination
probabilities at roots of (8) are bounded below by
a common $\lambda>0$ for large $n$, by compactness.

At level $l$ let $U,V$ be components of the relatively
open sublevel $K_l=\{H<l\}$ in $K$. Define $D_l(U,V)$
by the degree of ordinary roots at an input in $U$
with output $W$ in $V$. By (2) every ordinary output
is in $K_l$, so these selections are open and closed
on the compact zero graph over any path in $U$.
Homotopy invariance and excision make the degree
independent of the input, since components are path
connected. At each fixed input we get the same degrees
for all sufficiently large $n$ in (8) with outputs
clipped to $K$. Indeed along the straight homotopy
removing the penalty every limiting root is ordinary,
so all clipped outputs stay in $K_l$ for large $n$.

Let $z_U$ minimize $H$ on $\overline U$. It belongs to
$U$, is unique by genericity and lies outside $Z$.
At that input ordinary outputs of positive termination
lie strictly below its height, hence outside $\overline U$.
The same holds for clipped positive-termination outputs
of (8) for large $n$, by the probability gap, compactness
and (2). The other roots have output $z_U$. Thus
$$
                D_l(U,U)=\mathbf1_{\{f(z_U)>0\}}.             \tag{11}
$$

**Persistence.** If $f(z_U)>0$, then $f>0$ throughout
$U$. We detail the argument to keep the one degree
contribution in (11) separate from the possible number
of outside equilibria.

There are constants $\alpha,c>0$ such that no relative
local minimum has $0\le f\le\alpha$, and from $f=\alpha$
one can reach contact, marking a point along the way,
with the following properties. Through the mark the
margin is at least $\alpha/2$ and height is nonincreasing.
From the mark to contact the height stays at least $c$
below the starting height. Indeed for small nonnegative
margin take a minimizing index and an exit attaining
its threshold. A threshold strictly below its floor
cannot be active at such margins. The segment toward
the exit vector stays in $K$ for a uniform short time,
since the owner's target is its threshold, other
coordinates with thresholds above the floor have fixed
room and the rest are protected by (7). By finiteness,
compactness and (10) the derivative along the segment
is at most $-\gamma/2$ for a common short time.
Travel to first contact or that time. In the latter
case lower just the owner's coordinate to its threshold,
costing at most $\alpha$ times a Lipschitz bound for
$H$. Take $\alpha$ small enough for this to cost less
than half the full drop. Mark at a fixed positive time
small enough to move less than $\alpha/2$ in sup norm.
These estimates give $c$ and exclude the indicated
local minima.

As in A there is a continuous deformation $J:K\to K$
moving less than $\alpha/4$ in sup norm, nonincreasing
in height along the segment to the image, fixing
relative local minima, with
$$
 \operatorname{dist}(Jx,Z)\le\nu
       \ \Longrightarrow\ H(Jx)\le H(x)-\kappa
$$
for some $\nu,\kappa>0$. Use a finite cover of $Z$
by neighborhoods on each of which the direction to
a fixed feasible endpoint has derivative bounded
strictly negatively. Average with a partition of unity
including the zero direction away from $Z$. If the
nonzero terms have total weight $a$, the derivative
is at most $-c'a$ and the norm at most $a$ times the
diameter of $K$. Uniform continuity permits a short
common step, chosen so an image near $Z$ requires
$a\ge1/2$ at the start.

Suppose persistence fails and take the infimum $t$
of failing levels. Level $t$ is good, since a compact
witnessing path from a minimum to contact fits in a
lower open sublevel retaining that minimum. With
$\lambda$ for the above $\nu$, choose a bad level
$$
       t<l<t+\min(c,\kappa,\gamma\lambda/2).
$$
In a violating $U$ follow a path from $z_U$ to first
margin $\alpha$, then append the passage to contact.
The mark and remainder lie in $K_t$, as does $z_U$
by minimality. The components $W_0,W_1$ there at
$z_U$ and the mark are distinct by goodness at $t$.

Deform the path through the mark by $J$. It stays in
$U$ with $f>0$, the endpoints remain in $W_0,W_1$,
and each point either is in $K_t$ or has distance
greater than $\nu$ from $Z$. Subdivide into finitely
many pieces subordinate to these open conditions,
merging consecutive pieces of the same kind and using
the first kind at the endpoints. Along pieces in
$K_t$, with $W'$ the component there, the integer
$$
          D_t(W',W_1)-\mathbf1_{\{W'=W_1\}}                   \tag{12}
$$
is constant. Its values agree also across each piece
of the second kind. For all sufficiently large orders
the positive-termination roots along this compact piece
have clipped outputs in $K_t$, by (2), the probability
gap and passage to an ordinary limit if necessary.
Their degree into $W_1$ transports, since the gap
separates them from the remaining roots. The latter
have combined degree one and output equal to the
input, since $f>0$. Subtract that contribution at both
endpoints, using the ordinary degree comparison at
these finitely many inputs. This gives (12).

At $z_U$ no ordinary output is in $W_1$, by (2) and
$W_1\subset U$. Thus (12) starts at zero and ends at
zero, giving $D_t(W_1,W_1)=1$. By (11) and goodness
at $t$ this forces $f>0$ throughout $W_1$, impossible
since it contains contact. Persistence follows.

Above the maximum of $H$ the only component is $K$
and its degree is one. Thus $f>0$ on all of $K$, in
contradiction to $S_i^*\ge p_i$ for some player. This
proves the theorem.

## A trip which cannot be replaced by travel

Take live states $o,t$. Player 1 chooses Wait or Move,
players 2 and 3 each choose Wait or Quit. At $o$ with
no quits, Wait by player 1 returns immediately with
current reward $(1,0,0)$ and Move goes to $t$. Any
quit ends the game. Player 1 then gets one for Wait
and two for Move. A sole quitter gets one, the other
opponent zero, and two quitters get minus one each.
At $t$ both actions of player 1 have the same effect.
With no quits return to $o$. Otherwise terminate with
zero to player 1 and the same payments to players
2 and 3 as at $o$ except that a sole quitter gets
two. All unspecified current rewards are zero.

The levels are $(1,0,0)$ at $o$ and zero at $t$.
For player 1 Wait guarantees one at $o$, opponents
waiting always cap the payoff there at one, and a
quit at $t$ caps it at zero. Each other player can
guarantee zero by waiting and can be capped at zero
by the other's immediate quit at either state.
Thus Move has the strict loss. Condition (1) holds
because any termination before return from $t$ pays
the initiator zero. Each opponent's solo quit harms
the other relative to that other's own quit payment.
The initiator also strictly prefers Move to Wait
on every simultaneous encounter with a quit.

In the [return test](CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md)
at $o$ the one-stage all-Wait product is Nash at
$x=(1,1,1)$ with Move also a best reply. At $t$ any
product staying live must have both opponents waiting,
exposing each to a unilateral quit worth two. The
required travel at $x$ is impossible. Even in the
test allowing a higher lower bound, each opponent's
bound is at most zero by testing against the other's
sure quit. Player 1's bound is at most two by testing
against a sure quit. Taking the first coordinate of
$x$ to be two leaves the same obstruction. Here a
direct check is possible too. At $o$ use Move and
just player 2 quitting, with player 3 quitting at $t$
after an unexpected continuation. This gives $(2,1,0)$
in the limit from $o$, and no player can improve the
terminal payment by deviating.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All results here are ordinary mathematics only.

**Next question.** Can the degree of outside roots
satisfying (1) be tracked as a price varies when some
other roots violate it? A transition through equality
on an excursion with positive termination gives a
monitored descent. A sequence of such transitions with
vanishing termination also needs control on lower faces.
