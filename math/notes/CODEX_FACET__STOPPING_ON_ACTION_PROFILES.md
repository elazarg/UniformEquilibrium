# Stopping on action profiles

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Suppose there is a finite stochastic game with no uniform
equilibrium payoff from some start. Minimize first the number
of live states, then the number of positive live transitions,
counting the source, pure action profile and destination.

We prove three restrictions on every such game.

* Each pure profile either stays live surely or terminates
  surely. This holds even if some actions have several possible
  successors.
* At a common continuation payoff every connected component
  of the pure staying profiles at **each** state contains a
  one-stage Nash product. In addition every pure staying
  profile can be put into the support of a product usable for
  travel, with all prescribed outcomes still live.
* Either a single rectangle gives **all** the staying profiles
  at every state, with every outside action strictly inferior
  against that rectangle at the common payoff, or some player
  has the same punishment level at all live states. In the
  second alternative we give a stronger restriction on who
  must be able to vary a staying action.

The argument extends [stopping at live states](CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md)
(**C**). A counterexample could have a pure action profile
whose equilibrium probability in a given period is arbitrarily
small. The proof must use ratios of probabilities to retain
such profiles.

## Conventions

Fix finitely many players with finite nonempty menus. One may
require state-independent menus throughout. Take a finite
state space with live states $S$ and designated terminals $Z$.
Terminals pay their fixed vectors $r(z)$ perpetually, with
self-loops. Given the current live state $s$ the players act
simultaneously and independently conditional on public history.
The pure profile $a$ gives current reward $g(s,a)$ and successor
law $K(t\mid s,a)$. Realized actions and states are public,
with no additional signal. All rewards may be signed, bounded
in absolute value by $M\ge1$.

A solution from a start is one vector $v$ such that for every
$\epsilon>0$ some behavioral profile $\sigma$ and threshold $N$
satisfy
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, all players and all behavioral replacements.
The payoffs are expectations of averages over the first $n$
stages. Suppose such a solution fails somewhere and take the
lexicographic minimum described above. The second count is
$$
           |\{(s,a,t):s,t\in S,\ K(t\mid s,a)>0\}|.
$$
We may assume at least one player. C shows that no live state
has a solution and that there is a common positive error below
which no live start admits an approximation. The
[nonnested proof](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
already excludes one live state.

Write $P_i(s)$ for the limiting normalized discounted minmax
with independent opponents as in [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md).
Use C's sufficiently small $\xi>0$, boxes
$K_s=\prod_i[P_i(s)-\xi,M+1]$, common box $K_*=\bigcap_s K_s$
over live states, common minimizing vector $y$, live potentials
$H_s$, minimum height $m$ and maximum real terminal height
$e<m$. The cost translated in $H_s$ is the infimum over bounded
public experiments with terminal rewards and failure payments
$P$, under a coordinatewise cap on all replies, of failure
probability plus the sum of prescribed shortfalls from the cap.
The translation $h$ lies in $(2\xi,3\xi)^I$. The tilt and
translation law are common. We use the following conclusions
of C on a relative neighborhood of $y$ in $K_*$.

1. All live $H_s$ coincide there.
2. At $y$ every lower face coordinate $i$ of $K_*$ has constant
   live level $p_i=y_i+\xi$. The derivative of each $H_s$
   at $y$ is nonnegative on those coordinates and zero elsewhere.
   No upper face occurs since $y_i\le M$.
3. The products that stay surely live and satisfy
   $$
        Q_i(s,q):=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)
                       \le y_i+\xi+\eta\quad(i\in I)
   $$
   permit travel between any two live states for every $\eta>0$.
   At each state every Nash product of the game paying $y$ on
   live successors and $r(z)$ at real terminals stays live.

## Arbitrary live transitions can be stopped

Choose any nonempty set $D$ of the counted triples. On observing
one of them, go instead to a fresh terminal paying $x\in K_*$
perpetually starting at the next stage. Keep all current rewards
and all other transitions. One can give each stopped destination
its own copy of the new terminal with the same payment, so the
original successor is public also when translating a history.
The modified game has fewer positive live transitions and the
same live states. It has a solution from every start by the
second minimality.

For sufficiently small $\xi$, in each such game and for each
fixed $x$, every sequence of approximations at errors tending to
zero from a live start reaches a terminal with probability tending
to one. Here and below reaching means **ever** under prescription.
To verify this, C's argument excluding live solutions works for
these stops as well. Otherwise along $\xi\downarrow0$ one can
find approximations with vanishing error and vanishing prescribed
chance of termination in the changed games. Follow them in the
original game until a stop. At the new stops identify a deviator
and punish at actual successor level to vanishing accuracy.
For prescribed stop probability $\alpha$, L bounds the probability
under each unilateral replacement of a wrong identification at a
stop by $2(|I|-1)\sqrt\alpha$. The upper loss on a correct stop
is at most $\xi$ per remaining stage plus punishment errors since
$P_i(t)\le x_i+\xi$. The common short punishment tail contributes
a bounded total for each approximation, absorbed in the horizon
threshold. Prescribed errors vanish by rarity. This contradicts
the original positive error gap. Thus there is a uniform small
range of $\xi$ in which no such live solution exists. Fix $\xi$
in this range before forming C's potentials. By
[the nonarrival implication](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
(**LM**), nonarrival of nonvanishing probability at fixed data
would give a live solution at some live state. This proves the
claim.

Let $P'$ denote the modified levels and put
$d_i=\max_{(s,a,t)\in D}(P_i(t)-x_i)_+$. On all live states
$$
                      P'_i(s)\ge P_i(s)-d_i.                  \tag{1}
$$
At positive discount use the analogous deficit for the original
discounted levels. Subtracting this deficit everywhere on the
live states gives a subsolution of the new Bellman equations,
since every stopping transition loses at most that much. Pass
to the limit as in C.

LM now gives bounded public experiments stopped at a real or
new terminal, or in failure, with failure price $P'$ and with
prescribed failure probability and maximal unilateral gain in
stopped payments tending to zero. They exist from every live
start. In particular any limit of the arrival laws of vanishing
error approximations can be obtained by such experiments, using
sufficiently late deadlines. Let $q$ be the limiting mass on
real terminals along any converging sequence of these experiments.
For $q>0$ write $G$ for the limiting conditional real payment.
The mean $w=(1-q)x+qG$ satisfies
$$
           w\in K_s,\qquad w_i\ge P'_i(s),\qquad
           H_s(w)\le(1-q)\max_{t\in S}H_t(x)+qe.              \tag{2}
$$
Use $w=x$ at $q=0$. The level bound follows by maximizing the
expected next modified level at each unstopped history, which
makes that coordinate a submartingale. The box follows by (1).
The averaging proof (4) of C appends original experiments of cap
$x+h$ at the actual live successor of each new stop. On failure
the change of level costs at most $\xi$ by (1). Thus the same
caps work with a vanishing enlargement at the start, and the
inequality follows by integrating before taking limits. This
uses only a bounded public stopping experiment. In particular
the same live state may have appeared many times without a stop.

Consequently for all $x$ sufficiently near $y$ in $K_*$ we have
$q=0$ for **every** such law, including all choices of $D$.
In fact near $y$ all heights in the maximum agree with $H_s(x)$,
so (2) gives $H_s(w)\le H_s(x)-(m-e)q$ and forces $q\to0$
as $x\to y$. At a lower face at $y$, $x_i<p_i$ nearby and
(1) gives $w_i\ge x_i$. Thus $DH_s(y)[G-x]\ge0$ when $q>0$.
Integrating along the segment gives
$H_s(w)\ge H_s(x)-o(1)q$, excluding any sequence of positive
$q$ as $x\to y$. There are only finitely many states and sets
of triples. This proves forced arrival at a new terminal.

**No partially terminating pure profile.** If a pure profile
has both live and real terminal successors, stop all of its
live branches. At the first occurrence of that state and
profile the chance of real termination is a fixed positive
number, conditional on reaching it. New terminal arrival
requires this occurrence. Thus its probability is bounded
strictly below one for every strategy profile, a contradiction.

## Every staying component has a Nash product

At state $s$ call a pure profile **staying** if it keeps play live
surely. There is at least one by C and finite Nash existence.
Connect the staying profiles by edges between vertices differing
only in one action. For a mixed product its support is the product
of the individual supports.

Fix $x$ in the neighborhood above and any nonempty subset $U$ of
the staying profiles at $s$. Stop all triples out of $U$ at $x$,
and no others. Write $Q'_i$ for the one-step bound using $P'$ at
uncut live successors, $x$ at new stops and real rewards otherwise.
In the bounded experiments above, with prescribed probability
tending to one, at every unstopped date
$$
                         Q'_i\le x_i+\eta\quad(i\in I)
$$
for any fixed $\eta>0$. Indeed player $i$ can follow until the
first violation of this bound for $i$, take the maximizing action
and secure expected successor level thereafter. The gain is at
least $\eta$ times the prescribed probability of such a violation
minus $\mathbb E|R'_i-x_i|$ for the prescribed stopped payment
$R'$. Both this error and the maximal gain tend to zero. Take
a union bound over players.

At $s$ write $b(a)$ for the probability of $U$ under product $a$
and $c(a)$ for the probability of real termination. We can select
products $a^n$ with
$$
       Q'_i(s,a^n)\le x_i+1/n,\quad b(a^n)>0,\quad
                       c(a^n)\le b(a^n)/n .                  \tag{3}
$$
Indeed sum the two hazards over histories at $s$ before any
violation with tolerance $1/n$, excluding the violating stage
and weighting by prescribed reach probabilities. For fixed $n$
the sum for $b$ tends to one and that for $c$ to zero.

Pass to a convergent subsequence with limit $q$, and a fixed
$u\in U$ of probability at least $b(a^n)/|U|$ in each product.
Then **every** combination of the entries of $u$ and actions
in the supports of $q$ stays. Its probability under $a^n$ is at
least a fixed positive multiple of that of $u$, by independence
and eventual positive lower bounds on the limiting supports.
So (3) excludes any real terminal. All these combinations lie
in the component of $u$. Also $Q'_i(s,q)\le x_i$ by continuity.

Two choices of $U$ have different consequences.

* Take just one prescribed vertex $u$. By (1) we have
  $Q_i(s,q)\le x_i+\xi$, since also at a new stop the original
  level exceeds its payment by at most $\xi$. Mixing each entry
  of $u$ into the respective marginal of $q$ with sufficiently
  small positive probability thus gives a staying product with
  $u$ in its support and $Q_i\le x_i+\xi+\eta$ for any
  $\eta>0$.
* Take a whole connected component. Every unilateral pure reply
  against the supports of $q$ either stays in this component or
  terminates surely, outcome by outcome. This follows by adjacency.
  Hence $Q'_i(s,q)$ is exactly the best reply payoff in the
  ordinary stage game paying $x$ on **all** live transitions and
  real rewards on termination. As $q$ itself pays $x$, it is a
  Nash product in this component.

For the first conclusion we need the probability comparison in
(3). For example, in a binary square where just $(1,1)$ terminates,
products with marginals $1/n,1/2$ have vanishing termination
probability. They put precisely the same mass on $(1,0)$ as on
termination. Their limit cannot mix the first player's action
$1$ back in while preserving sure stay.

## Who can be hurt by an exit?

Work at $x=y$. For a Nash product $q$ at $s$ as above, call an
action of $i$ staying against $q$ if $i$ can switch to it against
$q_{-i}$ with zero probability of termination. Call $i$ mobile
there if at least two actions of $i$ have this property.
Write $J$ for the lower face coordinates of $y$ in $K_*$.

Consider a nonempty set $B$ of players switching to specified
pure actions against $q_{-B}$ with positive probability of
termination, such that no proper subset switching has this
property. Let $G$ be the conditional mean of the real terminal
payment on termination. If $B=\{j\}$ require $G_j=y_j$.
For $|B|\ge2$ there is no such requirement.

**Claim.** Some $i\in J$ with
$\partial_i H_s(y)>0$ and $G_i<y_i$ must be mobile at $q$.

Indeed apply the monitored exit inequality (5) of
[R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
with the full live set. C supplies travel at $y$, and the product
$q$ satisfies $Q_i(s,q)\le y_i+\xi$ since replacing $y$ by live
levels increases each payment by at most $\xi$. These estimates
give the strict slack against the translated caps needed for
the monitored trials. The proof uses absolute bounds on payments
and applies with either sign. Thus
$$
 DH_s(y)[G-y]\le
  \mathbb E[H_z(r(z))\mid\text{termination}]-m\le e-m<0.       \tag{4}
$$
There is an $i\in J$ with positive derivative and $G_i<y_i$.
A sole mover cannot be this player. In a joint change every
mover is mobile, since the new action alone stays and lies
outside the support by minimality.

It remains to treat a nonmover $i$. Suppose $i$ is immobile.
Its prescription must be pure. Have each member of $B$ independently
use the specified switch with small probability $\beta>0$ and
otherwise play as at $q$. Against these opponents the unique
staying action of $i$ at $q$ now terminates with positive probability
and conditional mean $G_i<y_i<p_i$, since only the full set of
switches can terminate. Every other pure action of $i$ already
terminated with positive probability at $q$ with conditional
mean at most $y_i$, by the Nash inequality. Its conditional mean
therefore remains strictly below $p_i$ for sufficiently small
$\beta$. As all live successors have $P_i=p_i$, **every** action
has expected successor level strictly below $P_i(s)$. This
contradicts L's limiting Bellman equation and proves the claim.

## When the entire staying set is a rectangle

At a state $s$ suppose the claim's conclusion is impossible,
for example because every player whose level is constant on
$S$ is immobile at every Nash product there. At each Nash
product there is then no minimal joint termination and every
solo action with positive probability of termination pays its
owner strictly less than $y_i$ conditional on termination.

Within a connected component of the staying profiles, the products
supported there form a connected set. Each product connects to
any supported vertex through its product face and each unilateral
edge gives a segment. The Nash products form a nonempty closed
subset by the component result. This subset is also relatively
open, as in R. At a Nash product $q$ every strictly inferior solo
action remains inferior nearby. A solo action of $i$ with zero
termination probability cannot acquire positive probability at
arbitrarily close staying products. Indeed take such a nearby
product whose supports contain the original supports. Choose
opposing actions from its supports witnessing termination with
the given action of $i$. From $q$ take a minimal subset of these
changes, including the change by $i$ among the candidates, giving
positive termination probability. It must involve $i$ because
all the other changes stay within the nearby support face. But
$i$ alone could not terminate. This gives an excluded minimal
joint termination. Thus all products supported in the component
are Nash.

At each pure vertex all combinations of individually staying
changes stay, again by absence of minimal joint termination.
Adjacent vertices have identical menus of individually staying
actions, by combining any such change with the edge in each
direction. The common menus generate precisely the component.
Consequently each component is a rectangle, and any action
outside a player's menu terminates surely against that rectangle
by adjacency. Its expected payment to its owner is strictly
below $y_i$ against every product on the rectangle.

Finally there is only one rectangle. To see the count explicitly,
let $\pi$ be Euclidean projection onto the product of the mixed
action simplexes, and $L(a)$ the vector of pure-action payoffs
against the respective opponents at $a$. The map
$$
                      w\mapsto w-\pi(\pi(w)+L(\pi(w)))
$$
on the ambient space has exactly the Nash products as zeros,
by the variational inequality for projection. Its Brouwer degree
on a large ball centered at zero is one, by shrinking the projected
term to zero. Near each rectangle's mixed face the projected
term takes values in that face. Indeed on the face all inside
actions tie at $y_i$ while each outside action is strictly below
the projection cutoff $y_i$. The cutoff varies continuously.
Take disjoint small open neighborhoods of the finitely many
compact faces with this property. Homotoping the projected term
to a constant point of the respective face keeps all zeros in
the face. Each local degree is therefore one. C excludes any
other Nash products, so additivity gives exactly one face.

In particular if for each player there are two live states with
distinct levels for that player, the staying profiles at **every**
state form one rectangle with the strict outside inequalities.
The same statewise conclusion holds whenever no mobile player
at any Nash product there has both constant level and positive
derivative in (4).

## Scope

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All reductions preserve fixed menus if imposed. The conclusions
apply to a lexicographically smallest counterexample. They do
not assert a solution in every game having a partially terminating
profile, since a smaller game could still fail.

**Next question.** When all states have a single staying rectangle,
can the different live levels be reconciled without assuming
that their maxima are attained at a common state?
