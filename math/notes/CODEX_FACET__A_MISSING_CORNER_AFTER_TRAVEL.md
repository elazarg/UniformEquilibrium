# A missing corner after travel

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
If a smallest failure permits travel from $u$ to $b$ at
the punishment levels of $b$, [V, reversal](CODEX_FACET__REVERSING_A_REDIRECTION.md)
requires some player to lose on the scale of discounted
differences. What can cause this loss to obstruct the
deletion of $u$?

We prove that there must be a **nonrectangular component
of actions preserving one player's level**. It must have
both an upward transition on the discounted scale and
a neighboring move lowering the expected limiting level.
The component must itself admit play at exactly the
original incentive bounds, with return paths. The result
allows arbitrary variation of the levels of all other
players along the path to this component.

## Model

Use finite nonempty player, state and action sets. Choices
are simultaneous and independently randomized given the
public history of realized states and actions. There is
no further signal. A profile $a$ at state $s$ pays a signed
current vector $g(s,a)$ and gives a law $K_s(a)$ on the
successor $t$. Terminals $z\in Z$ pay fixed $r(z)$ forever
by self-loops. The other states $S$ are live. Let $M\ge1$
bound all absolute current payments.

A solution at a start is a fixed vector $v$ such that for
each $\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and behavioral replacement
$\tau_i$. Payoffs are expected averages of the first $n$
payments. In a smallest failure we minimize the number of
live states among games failing at some start. The players
and state-independent menus may be fixed throughout.
No live start then has a solution, by the reset argument
of [E](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P^d(z)=P(z)=r(z)$,
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s),\qquad
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t).
 \end{aligned}
$$
The opponents use products, and $Q(s,q)\ge P(s)$ by
the limiting equation. Write $u\succ_i b$ if
$(P_i^d(u)-P_i^d(b))/d\to+\infty$. Scaled differences
and their fixed linear combinations have extended limits
by semialgebraicity as in
[R, redirection](CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md).
A tie means an $O(d)$ difference.

Travel from $u$ to $b$ at price $p$ means that for
each $\eta>0$ there is a live set containing both with
a product at each state $s$ other than $b$ staying
in the set surely, having $Q(s,q_s)\le p+\eta\mathbf1$,
and giving paths to $b$ from all these states along
positive probability edges. The choices may depend on
$\eta$. The prescribed hitting time has a geometric tail
in blocks by finiteness. Replacements need not permit arrival.

## The restriction

Suppose $u,b$ are distinct live states with travel
from $u$ to $b$ at $P(b)$. Then $P(u)\le P(b)$.
For each $i$ with $u\succ_i b$ put
$$
            l=P_i(u)=P_i(b),\qquad
            L_i=\{t\in S:P_i(t)=l\}.
$$
Call a pure profile internal for this player if all
successors belong to $L_i$. At each $s\in L_i$ join
internal profiles by unilateral adjacency. On these
profiles write
$$
      B_i(s,a)=\lim_{e\downarrow0}
        \frac{1-e}{e}\mathbb E_a[P_i^e(t)-P_i^e(s)].
$$
Define $D_i$ by starting at $b$ and following internal
profiles, using only states $s$ with $u\succ_i s$.
Paths of length zero are allowed.

**Theorem.** In a smallest failure there exist such a
player $i$, a state $s\in D_i$, and one component $C$
of internal profiles at $s$ with all four properties below.

1. $C$ is not a product of subsets of the action menus.
2. $B_i(s,a)=+\infty$ at some profile in $C$ and
   $B_i(s,a)<+\infty$ at another, allowing $-\infty$.
3. A unilateral change from a profile in $C$ gives
   $\mathbb E P_i(t)<l$.
4. There is a product $q$ supported in $C$ with
   $Q(s,q)=P(s)$. Every successor $t$ of $q$ has
   **the entire vector** $P(t)=P(s)$, differs from
   $u$, and permits travel back to $s$ at $P(s)$.

In particular there is a square with three vertices
in $C$ and the fourth outside the internal profiles.
Indeed if all such squares completed, an extra action
available at one vertex of the component could be
propagated along any path in it by completing squares.
This gives all combinations of the coordinate projections.
The harmful change in property 3 may occur elsewhere
on the component.

Thus even a divergent loss cannot permit such travel if,
for every losing player, the internal components along
the indicated paths are rectangular. The criterion uses
only one coordinate to decide which entries are internal.
For instance a move to a terminal paying exactly $l$
is exterior, as is a lottery with mean $l$ and outcomes
on both sides of $l$.

We prove the restriction by correcting the stage rewards
on components satisfying 1–3, then showing that one of
the corrections must be used. We first give the scalar
comparison justifying how few changes are needed.

## A scalar estimate at two scales

Fix $i$ as above, omit its subscript when unambiguous,
and take $s\in D_i$. At each entry let
$$
 h=\Pr(t\notin L_i),\quad A=\mathbb E[P_i(t)-l],\quad
 k_e=e/(1-e),\quad z_e(t)=(P_i^e(t)-P_i^e(u))/k_e
                                  \quad(t\in L_i).
$$
For the **whole pure entry** set
$$
 f_e(a)=
 \begin{cases}
  g_i(s,a)+\mathbb E_a z_e(t)-z_e(s)&\text{if internal},\\
  g_i(s,a)&\text{otherwise}.
 \end{cases}
$$
Extend by expectation. We have $k_e\max|f_e|\to0$.
For every product of opponents some pure reply gives
$A\ge0$. Also for each $e$ some pure reply gives
$$
             A+\rho_e h+k_e(f_e-P_i^e(s))\ge0,               \tag{1}
$$
where $\rho_e\ge0$ tends to zero uniformly. Indeed use
the original discounted equation. On internal entries
the discounted successor difference is included exactly.
On every other pure entry the error in using $A$ is
$o(1)$, and $h$ has a positive lower bound there when
such entries exist.

On components satisfying properties 1–3 put
$f_e^*=\max(f_e,l)$ entry by entry. Everywhere else
put $f_e^*=f_e$.

**Lemma.** For any $c,\eta>0$, for all sufficiently
small $e>0$ and then all sufficiently small $k>0$
depending on $e$, against every product of opponents
there is a pure reply giving
$$
                   A+c h+k(f_e^*-l+\eta)\ge0.                \tag{2}
$$

Here is the proof. We adapt the comparison of
[P, player discounts](CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
and [the rectangular case](CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md)
to the scalar level set and a strict allowance $c h$.

Suppose there is a sequence $e\downarrow0$ along
which, at each fixed $e$, there are products $x^k$
making (2) strictly negative for all pure replies along
$k\downarrow0$. Pass to $x^k\to x$ at fixed $e$.
Every reply has $A+c h\le0$ at $x$. Thus some reply
is internal against $x$, by taking $A\ge0$. All replies
internal against $x$, combined with its pure support,
lie in one internal component $C$, since this product
of menus is connected. Pass to the same $C$ along the
outer sequence.

### Components with the correction, or with only upward differences

At $x^k$ choose a reply with $A\ge0$, fixed on a
subsequence. It is internal against $x$. If the correction
applies on $C$, then $f_e^*\ge l$ on its support at $x$.
The same holds for small $e$ if $B_i=+\infty$ throughout
$C$. By convergence at fixed $e$ this contradicts the
strict reverse of (2).

### No upward divergence

Suppose $B_i<+\infty$ throughout $C$. At $x^k$ take
the reply from (1) with $k_{e'}=k$, passing again to
a fixed reply. Since $k_{e'}\max|f_{e'}|\to0$, its
limiting $A$ is nonnegative, so it is internal against
$x$. At sufficiently small $e$ and then small $e'$,
$$
                f_{e'}\le f_e+\eta/4\quad\text{on }C.
$$
This follows from convergence for finite limits and
by taking $e'$ sufficiently small after fixing $e$ for
limits $-\infty$.

For this reply the probability of a profile outside
$C$ is $O(h)$ as $k\to0$ at fixed $e$. Indeed restore
opponent coordinates successively to entries of positive
limiting probability. The end profile lies in $C$,
so on a path from outside $C$ some profile is exterior.
The probability of that profile is bounded below by
a positive constant times the starting probability,
by independence and convergence. Sum over finitely
many profiles using the least positive pure hazard.
If all entries are internal the bound is immediate.
Consequently
$$
                k\mathbb E(f_{e'}-f_e^*)\le k\eta/4+o(1)h .
$$
Comparing (1) at $e'$ with (2) now gives a contradiction
by $P_i^{e'}(s)\to l$ and $\rho_{e'}\to0$.

### No harmful neighbor

Suppose every unilateral neighbor of $C$ has $A\ge0$.
Against each pure opponent profile in the support of
$x$, every reply is in $C$ or a unilateral change from
it. Thus $A\ge0$ there. Since $A+c h\le0$ at $x$,
every reply has $h=0$ at $x$. Take a reply from (1)
at weight $e$ against $x$. It has $f_e\ge P_i^e(s)$ there.

For this fixed reply, $A+c h\ge0$ at $x^k$ for
sufficiently small $k$. Indeed a pure opponent profile
with $A<0$ can be restored to the support of $x$ by
changing just coordinates of zero limiting probability.
Read the path in reverse from the support. The first
exterior profile is adjacent to $C$ and has $A+c h>0$.
It precedes the negative profile strictly, so the latter's
probability is little-oh of the former's by independence,
whenever it is positive. Finiteness proves the inequality
after summation. Now $f_e^*$ at $x^k$ is at least
$l-\eta/2$ for small $e$ and then small $k$, again
a contradiction.

### Rectangular components

The only case left is $C=\prod_j U_j$. All opponent
marginals of $x$ are supported on these menus. Any
one action outside a menu against entries inside the
other menus has hazard at least $\kappa>0$, the least
positive pure hazard, by adjacency. Use $\kappa=1$
if there are no exterior entries. In particular the
replies internal against $x$ are exactly $U_i$.

Let $v^k_{j,a}$ be the mass of an outside opponent
action, and let $v^k$ sum these masses over opponents
and outside actions. At $x^k$ choose a reply with
$A\ge0$, fixed on a subsequence, hence in $U_i$.
The probability of exactly one outside opponent is
at least $v^k/2$ for small $k$. With $F_e=1+|l|+
\max|f_e|+\max|f_e^*|$ we obtain from the failed (2)
$$
              c\kappa v^k/2\le c h\le k F_e .
$$
Pass to limits $\beta_{j,a}=\lim v^k_{j,a}/k$ at
fixed $e$ and put $B=\sum\beta_{j,a}=O(F_e)$, with
uniform constant. For every reply $\alpha\in U_i$
divide the failed (2) by $k$ and take limits to get
$$
 f_e(\alpha,x)-l+\eta+
 \sum_{j,a}\beta_{j,a}(A+c h)(\alpha,a,x_{-j})\le0.           \tag{3}
$$
Here $x_{-j}$ omits opponent $j$. There is zero
contribution to $A,h$ from inside profiles and the
probability of two or more outside moves is $O((v^k)^2)$.

Now independently for each opponent replace the action
drawn from $x$ with each outside action $a$ with
probability $k_e\beta_{j,a}$, disjointly per opponent.
This is possible since $k_e B\to0$. Every reply
outside $U_i$ had $A\le-c\kappa$ at $x$, so fails
(1) against the changed product for small $e$. For
an inside reply expand the left side of (1). By (3)
it is bounded above by
$$
 k_e(l-P_i^e(s)-\eta)
 -(c-\rho_e)\kappa k_e B+
 O((k_e B)^2+k_e F_e\, k_e B).
$$
The error bounds multiple changes, the difference
between single and exactly single change probabilities,
and the change in the mean of $f_e$. It is $o(k_e B)$
if $B>0$, zero if $B=0$. This contradicts (1) and
proves the lemma.

## Comparing the levels after deleting a state

Delete $u$ and redirect all arrivals there to $b$.
Use the old menus everywhere. Write $\bar K$ for
the changed laws, retaining the old terminal rewards.
We will use a small number $0<\tau<1/(4M)$ and the
strictly increasing convex function on $[-M,M]$
$$
                 F(x)=x+\tau(x^2-2M^2).
$$
In particular $F(x)\le x-\tau M^2$ and $F$ approaches
the identity uniformly. At retained live states let
$P_*(s)=F(P(s))$ coordinatewise. Put $P_*(z)=r(z)$.
For $0<\alpha<1$ use the new current rewards
$$
 (1-\alpha)P_*(s)+\alpha H(s,a),\qquad
 H_i(s,a)=g_i(s,a)+m_i(s,a)+C_i K_s(a)(u).                   \tag{4}
$$
The nonnegative additions $m_i$ and finite constants
$C_i$ will be fixed before choosing $\alpha$. We claim
that the reduced limiting levels satisfy
$$
                     \bar P\ge P_* .                         \tag{5}
$$
Consequently for every retained product
$$
                      \bar Q_i(s,q)\ge F(Q_i(s,q)).           \tag{6}
$$
For (6) take a best original reply. Every successor
is priced at least at its transformed original level,
including $u$ because $P(b)\ge P(u)$. Use Jensen.

To prove (5) it suffices to give a discounted subsolution
$v^d\to P_*$ for the rewards $H$ for all small $d$.
Indeed, at weight $D=d/(\alpha+(1-\alpha)d)$ for (4),
each Bellman operator evaluated at $v^d$ gives at least
$$
  \rho v^d+(1-\rho)P_*=v^d+o(D),
  \qquad \rho=\alpha/(\alpha+(1-\alpha)d),
$$
since $1-\rho=D(1-\alpha)$, $D\alpha=\rho d$ and
$1-D=\rho(1-d)$. Monotonicity and contraction with
factor $1-D$ give (5) on taking limits at fixed $\alpha$.

### Coordinates without a loss

If $u\not\succ_i b$ use $m_i=0$ and $v_i^d=F(P_i^d)$
on retained live states, with real prices at terminals.
In the original game this transformation preserves
the subsolution inequality against each product, by
Jensen applied to the current reward and the random
successor level and by $F\le\mathrm{id}$. Take a fixed
$C_i$ large enough that
$$
        d C_i+(1-d)(F(P_i^d(b))-F(P_i^d(u)))\ge0
$$
for all small $d$, possible by bounded derivative
and the scaled comparison. If $b\succ_i u$, we may
use $C_i=-K$ for **any fixed** $K>0$, since $F'$ is
bounded below by $1/2$.

### Coordinates with a loss

Fix $i$ with $u\succ_i b$. A single reference near the
discounted value of $u$ will be used throughout $D_i$.
For any pure entry at $s\in D_i$, set
$$
      \lambda=F'(l),\qquad
      A=\mathbb E[P_i(t)-l],\qquad h=\Pr(t\notin L_i).
$$
Choose $c>0$ small enough that on every exterior entry
$$
          \mathbb E P_{*,i}(t)> F(l)+\lambda(A+c h),          \tag{7}
$$
using $P_{*,i}(u)=F(l)$ before redirection. Indeed
each live successor at a different level gives surplus
$\tau(P_i(t)-l)^2$ over the tangent, and a terminal
adds at least $\tau M^2$. Use finiteness. Take
$0<\eta<l-F(l)$ and fix $e>0$ small enough for the
lemma at every state of $D_i$. Set
$$
 m_i(s,a)=f_e^*(a)-f_e(a)\quad(s\in D_i),\qquad
 m_i(s,a)=0\quad(s\notin D_i).
$$
These are finite and vanish except on components
satisfying 1–3.

For a sufficiently large fixed $L_0>0$, define
$$
 \begin{aligned}
 r_d&=F(P_i^d(u))-d L_0,\\
 v_i^d(s)&=
 \begin{cases}
 r_d+d z_e(s)&s\in D_i,\\
 F(P_i^d(s))&s\in S\setminus(D_i\cup\{u\}),\\
 r_i(s)&s\in Z .
 \end{cases}
 \end{aligned}                                               \tag{8}
$$
At $s\in D_i$ this is eventually at least $F(P_i^d(s))$
because $u\succ_i s$. For an internal entry from $D_i$
each successor other than $u$ has
$v_i^d(t)\ge r_d+d z_e(t)$ for small $d$. Indeed every
strictly lower one belongs to $D_i$ by reachability.
For a tie choose $L_0$ large enough using the bounded
scaled differences and fixed $z_e$. Strictly higher
successors satisfy the inequality eventually.
Choose a fixed $C_i\ge L_0+|z_e(b)|$. Thus redirection
to $b$ together with $d C_i$ per redirected unit covers
both the transformed value $F(P_i^d(u))$ and the
reference $r_d+d z_e(u)=r_d$ in the discounted
comparison, where successor values have factor $1-d$.
This gives the subsolution off $D_i$ by Jensen as before.

At $s\in D_i$ the discounted excess over $v_i^d(s)$
on each pure entry is at least
$$
        (1-d)\lambda(A+c h)+d(f_e^*-l+\eta).                 \tag{9}
$$
On exterior entries use the strict limit inequality
(7), since all corrections are fixed. On internal
entries the first term is zero, and (8) gives a lower
bound on the excess of
$$
         d(f_e^*-r_d-d\,\mathbb E z_e(t)).
$$
This implies (9) by the choice of $\eta$. Apply the
lemma with $k=d/((1-d)\lambda)$ to find a reply with
nonnegative expected excess. This proves (5).

## What the smaller games must supply

By minimality every smaller game has solutions.
We use the dichotomy of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
in the form recalled in V. Each game uses its own levels.

* Bounded public experiments from one live start
  reach terminals paying their rewards or stop in
  failure paying the level of the current live state.
  Ignore current rewards. Each experiment has a
  deterministic duration bound. The prescribed failure
  probability and the best unilateral gains in expected
  stopped payment tend to zero.
* Alternatively at tolerances $\epsilon\downarrow0$ take
  a nonempty set $W$ of live states and a bounded target
  $w$. There are products staying surely in $W$ at
  one-step bounds at most $w+\epsilon\mathbf1$, some
  at each state, with strongly connected union of edges.
  There is a finite probability distribution $\mu$ on
  these state-product pairs satisfying balance
  $\int(\delta_s-K_s(q))\,d\mu(s,q)=0$ for the game's
  transition law, with mean current reward within
  $\epsilon$ of $w$ in sup norm. Call these live data.

Either alternative suffices for a solution at some
live state. As in V, extreme points of the balance
polytope on any fixed finite support use one product
per occupied state on one closed irreducible class.
Indeed on $k$ occupied states all positive pairs stay
on those states by balance, and the rank including
normalization is at most $k$. Two classes would permit
splitting. Thus the live data use LM's long blocks
with travel and monitoring, without a public draw.

### Experiments charge the change of level just once

For all sufficiently small $\tau$ none of our smaller
games can give the first alternative. Otherwise take
$\tau\downarrow0$ with such games, allowing their
other parameters to vary. Write $a_\tau=2\tau M^2$,
so $\bar P\ge P-a_\tau\mathbf1$ at retained states.
In each game select one experiment with gains and
failure probability tending to zero, making failure
probability times $1+\|\bar P\|_\infty$ tend to zero
as well.

Follow each reduced experiment in the original game.
On arrival at $u$ insert a trip to $b$ at $P(b)$ with
slack $\tau$, ignoring all trip observations on resuming
the prescriptions. On the first unsupported action
during travel stop at its actual successor, paying
the terminal reward or failing at the original level.
Also fail at the original level on a late trip timeout,
and use original levels for reduced failures.

For a player at every reduced history the best remaining
payment $V_i$ dominates the reduced level by backward
induction using the limiting Bellman equation. Bound
the original best payment by
$$
                         V_i+a_\tau+\tau .
$$
This is valid at reduced stops by (5). At a trip
the continuation bound at $b$ is at least
$P_i(b)+\tau$. An unsupported action gives its owner
at most this latter number in conditional expectation
before seeing simultaneous opponents, by the travel
bound. Timeouts also pay at most this number, and
supported actions stay on the route. Thus induction
back to the start of the trip preserves the same
bound as at completion. The reduced stages preserve
the additive allowance by taking expectations and
maxima. This includes replacements using all extra
observations. There is no factor of the experiment
length multiplying $a_\tau$.

After fixing each tree choose trip timeouts to make
the total prescribed timeout probability vanish by
the geometric tails. Until timeout the prescribed law
on the simulated tree is unchanged. The prescribed
payment error tends to zero by bounded original prices
and the choice on reduced failures. These would be
original bounded experiments after passage to a fixed
start, a contradiction.

### First take the shrinkage parameter to zero

Fix a sufficiently small $\tau$. Keep all scalar choices
above fixed. If $b\succ_j u$ for some $j$, take one
such $j$ and set $C_j=-K$, initially with $K$ fixed.
Otherwise keep all $C_i$ fixed. In either case take
$\alpha\downarrow0$ and live data in (4) at tolerances
$\epsilon=o(\alpha)$, using $\bar Q,\bar K$.
Write $f=\int K_s(q)(u)\,d\mu$ for the frequency of
redirection. By (5) and the one-step bounds,
$P_*(s)\le w+\epsilon\mathbf1$ on $W$. The mean
condition gives
$$
 \begin{aligned}
 \int H\,d\mu&\ge w-2(\epsilon/\alpha)\mathbf1,\\
 0\le w+\epsilon\mathbf1-\int P_*\,d\mu
                    &\le(2\epsilon+O(\alpha))\mathbf1 .
 \end{aligned}                                               \tag{10}
$$
The constant may depend on all the fixed choices.
Indeed the mean differs from $\int P_*\,d\mu$ by
$\alpha\int(H-P_*)\,d\mu$. Centering (4) at the same
$P_*$ as in (5) is essential for the first line.

Pass to fixed $W$ and a limiting target $w_0$.
The targets are bounded by (4). Use Carathéodory to
retain a bounded number of atoms preserving the means
of $P_*,g,m$, the frequency and reduced balance,
and pass to limits of weights and products at fixed
states. Keep the full graphs separately. The resulting
distribution $\mu_0$ with frequency $f_0$ satisfies
$$
 \begin{aligned}
 \int(\delta_s-K_s(q))\,d\mu_0&=f_0(\delta_b-\delta_u),\\
 \int(g+m)\,d\mu_0+f_0 C&\ge w_0 .
 \end{aligned}                                               \tag{11}
$$
Here $C$ in the second line denotes the vector of
constants in (4). By (10) every positive atom has
$P_*(s)=w_0$. Hence $w_0=F(p)$ for a single original
vector $p=P(s)$ at all these states. In particular
$p$ has only finitely many possible values.
By (6) each positive atom has $Q(s,q)=p$ and all products on
the graphs before the limit have $Q\le p+o(1)\mathbf1$,
using $F'\ge1/2$.

If a graph product can enter $u$ in the original game,
then $b\in W$ by reduced closure and $P(b)\le p$
by (5) on the fixed set. Restore all original laws and
adjoin routes from $u$ to $b$ at $P(b)$ with vanishing
slack, keeping only states reachable from $u$ before
arrival. Allow additional products at states already
in $W$. Every reduced edge can be followed directly or
via $u$ and the route. Each added state can be reached
and can reach $b$. This gives closed strongly connected
graphs with original bounds at most $p+o(1)\mathbf1$.
Without an edge to $u$ the original graphs suffice.
Thus all states of $W$ can travel to one another at
$p$, by choosing products with edges of decreasing
distance to a destination. This argument keeps paths
even when some edge probabilities tend to zero.

### Removing the frequency

If no player has $b\succ_j u$, then $P(u)=P(b)$
and some player has $u\succ_i b$ by V. Were $f_0>0$,
reduced balance would give $b$ mass at least $f_0$,
so $p=P(b)$. The enlarged graphs would contain $b,u$
and give travel from $b$ to $u$ at $P(u)$. By V
this requires some $b\succ_j u$, impossible. Thus
$f_0=0$ in this case.

If $C_j=-K$, the second line of (11) gives
$K f_0\le M-F(p_j)$ since $m_j=0$. Now send
$K\to\infty$, keeping $\tau$ fixed. Pass to fixed
$W,p$ and a further limit of the bounded lists of
atoms. All the other $C_i$ and all corrections $m_i$
are fixed. The negative term may be discarded in
the lower bound. The same travel conclusion on $W$
holds, since it was obtained at $p$ for each $K$
on the subsequence.

In either case we have a finite distribution $\nu$
on retained states with
$$
 \int(\delta_s-K_s(q))\,d\nu=0,\qquad
                  \int(g+m)\,d\nu\ge F(p).                   \tag{12}
$$
Every positive atom satisfies $P(s)=Q(s,q)=p$.
Its successors lie among the positive states by
balance and thus can travel back at $p$. In particular
they exclude $u$.

If every correction vanished on all positive atoms
for arbitrarily small $\tau$, the mean of $g$ in
(12) would be at least $p-2\tau M^2\mathbf1$.
Adjoin the atoms to the corresponding travel graphs
at slack tending to zero. With the actual mean of $g$
as target these are original live data, a contradiction.
Hence some positive atom uses an entry with $m_i>0$.
This requires $u\succ_i b$ and $s\in D_i$. Its entire
product support stays at vector $p$ and is connected
by unilateral changes, so it lies in the same internal
component as that entry. The definition of the
correction gives 1–3 and (12) gives 4. This proves
the theorem.

## Checks and scope

In property 4 any distinct successor $t$ permits travel
also from $s$ to $t$ at $P(s)$ by the construction.
Thus V forces different players to prefer the two
directions strictly on the scaled comparison. If
the scaled orders on states at this vector have no
opposed strict pair, the product in property 4 must
give a certain self-loop.

For a two-state check, adapt P's first example.
At $u$ player 1 chooses to remain or move to $b$,
earning one either way. At $b$ current rewards are
zero and the successor table is
$$
             \begin{array}{c|cc}
                & L & R\\ \hline
              \mathrm{Wait}& b & u\\
              \mathrm{Try}& u & z
             \end{array}
$$
with player 1 choosing the row. The terminal $z$
pays player 1 minus one. Player 2 gets zero throughout,
with no effect at $u$. Then $P_1^d(u)=1$ and
$X=P_1^d(b)\in[0,1)$ satisfies
$$
                 dX=(1-d)(1-X)^2/(3-X).
$$
Indeed the column player equalizes the two rows with
$R$ probability $(1-X)/(3-X)$. Hence $X\to1$ and
$(1-X)^2/d\to2$. Travel from $u$ to $b$ at $(1,0)$
is available. All four properties hold at $b$ for
player 1. The two moves to $u$ have infinite positive
scaled difference, the waiting loop has zero, and
$\mathrm{Try},R$ is harmful. The waiting loop meets
property 4. The game itself has a solution, by
remaining at $u$ and choosing $\mathrm{Try},L$ at $b$.
The conditions are necessary only.

Consider the redirected game with rewards $H$ before
centering in (4). Deleting $u$ without a correction
leaves the row player with limiting level zero at $b$.
Even adding an arbitrary fixed positive amount
on each redirected transition alone cannot restore the
limiting level one. Indeed against a column tremble of
probability $\sqrt d$ the waiting row has current
reward at most the fixed amount times $\sqrt d$ in
expectation. At any fixed positive test value the
trying row loses order $\sqrt d$ in continuation value,
dominating its order $d$ current contribution. Both
rows therefore give strictly less than that test value
in the discounted operator for small $d$. A correction
on the loop itself is allowed in (4).

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All reductions preserve the actual action menus.

**Next question.** Can the choice of which internal
entries receive corrections be restricted further by
testing only opponent supports admitting the product
in property 4? The scalar comparison uses all opponent
products, while the final occupation uses only products
with $Q=P(s)$.
