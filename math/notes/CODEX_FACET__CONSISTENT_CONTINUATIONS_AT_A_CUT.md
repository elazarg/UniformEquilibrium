# Consistent continuations at a cut

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
The [local deviation test](CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md)
(**D**) prices surviving branches independently in intervals.
Can the prices be required to be equilibrium payoffs at their
own states? We prove this at the limit on all branches of
positive limiting probability. We also give a criterion for
vanishing probabilities, using neighborhoods of the payoff sets
and allowing failure of consistency on mass negligible compared
to the probability of the cut.

This gives a restriction on a smallest counterexample and a
way to remove moves to lower levels even when these moves pay
the controller **more** upon termination by opponents. In the
example at the end, for the proposed cut, D's test with the
full intervals fails at every choice of prices above the levels.

## Model and notation

Take a finite game with finite nonempty action menus. The
players randomize independently and simultaneously given
the public history of states and realized actions, with no
other signal. The profile $a$ at a state $s$ gives a signed
current payment $g(s,a)$ and a law for the successor $t$.
Terminals have self-loops and fixed perpetual reward vectors
$r(z)$. Call the remaining states live. Assume at least one
player, the other case being immediate.

A solution at $s$ is a fixed vector $w$ such that for each
$\epsilon>0$ a behavioral profile $\sigma$ and a threshold $N$
give
$$
  \|g_n(s,\sigma)-w\|_\infty\le\epsilon,\qquad
  g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. These payoffs are expected averages
of the first $n$ stage rewards. Solutions from all starts
combine by conditioning on the start. Use the levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
$$
 P_i(s)=\lim_{d\downarrow0} P_i^d(s),\qquad
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)]
$$
with independent opponents.

Cut any nonempty set of positive live triples $(s,a,t)$,
replacing each such transition by one to its own terminal
paying $u(s,a,t)\ge P(t)$ from the next stage on. Leave
the current payment unchanged. Denote the new levels by
$P'\ge P$ on the live states, by D (1). Bound all absolute
payments including prices by $M\ge1$. Write $b_s(q)$ and
$c_s(q)$ for the one-step probabilities of new and old
terminals respectively at a product $q$ in the cut game.

## A compact recursion

We use the finite tests of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
Fix a positive linear generalized limit of bounded sequences
of real numbers, extending ordinary convergence. For a
profile in the cut game write $V(h)$ for the conditional
mean at a positive-probability finite history $h$, applying
this functional to the sequence of conditional expected
averages. Bounded prefixes may be discarded. The means form
a bounded martingale by finite conditioning. Let $p(h)$ be
the conditional prescribed probability of ever reaching a
new terminal, including any arrival already made.

Define $X_s$ to consist of the limiting pairs $(V(s),p(s))$
along sequences of profiles from $s$ with vanishing finite
test errors. Here a test allows a unilateral change up to
a bounded stopping time, then the choice of $P'_i(t)$ at
the current state or of $V_i(h)$, the latter only at a
positive-probability history. The error is the maximum over
players of the supremum of test gains over the prescribed
initial coordinate. It is always nonnegative. These sets
are compact by boundedness and a diagonal argument. They
can be empty. At a terminal the pair is the payment and
the indicator of a new terminal.

By LM, the projection $E_s$ of $X_s$ on the first coordinate
(the vector) is **exactly the set of solutions** in the cut
game. Indeed long-horizon approximations pass the finite
tests by the continuation lower bound in LM. Conversely
LM constructs the uniform approximations from these tests
and the limiting mean. We do not assert that this conversion
preserves the second coordinate.

In a one-stage game at $s$, use the terminal payments on
terminal branches. For each uncut live branch choose a
vector $v(a,t)$ in the interval $[P'(t),M\mathbf1]$.
Use $W_s(q,v)$ for the expected vector with these payments
at product $q$, ignoring the current reward. The total regret
is
$$
 D_s(q,v)=\sum_i\big(\max_{\alpha_i}W_{s,i}(\alpha_i,q_{-i},v)
                                          -W_{s,i}(q,v)\big).
$$
A branch has positive prescribed probability if the profile
is in the product support and the transition has positive
probability.

**Recursion.** For a family of compact pair sets $Y_t$
at live states form $\mathcal T(Y)_s$ as follows.

* Choose a product $q$ and for each positive prescribed live
  branch a pair $(v(a,t),p(a,t))\in Y_t$. Use the terminal
  pairs at terminals.
* Pay $P'(t)$ on the unprescribed live branches. Require
  $q$ to be Nash in this one-stage game.
* Take the prescribed expectation of the pairs, with no
  contribution from unprescribed branches.

On subsets of $[P'(t),M\mathbf1]\times[0,1]$ this operation
is monotone for set inclusion, has compact values and
commutes with decreasing intersections of compact families
indexed by the positive integers. To check closedness take
a converging sequence of products, pass to fixed supports
and take limits on the supported branches. Any branch losing
support can have its payment lowered to $P'(t)$. This does
not change prescribed means and can only lower deviating
payments. The same proof works for membership in decreasing
intersections. The outputs respect the level bound by the
limiting Bellman inequality.

We claim
$$
                         X=\mathcal T(X).                       \tag{1}
$$
In particular use
$$
 Y^0_s=[P'(s),M\mathbf1]\times[0,1],\qquad
 Y^{k+1}=\mathcal T(Y^k),\qquad Y^\infty=\bigcap_k Y^k .
$$
Then $X\subseteq Y^\infty$, the greatest fixed point in
these boxes. Each finite step uses only real inequalities
and quantification on finite arrays. A fixed point alone
does not certify a solution, because indefinitely repeating
a one-stage continuation need not deliver its vector.
For instance a forced zero-reward live self-loop untouched
by the cut keeps every vector in $[0,1]^I$ in the recursion
when $M=1$, but its only solution is zero.

### Conditional errors

At any history let $B_i(h)$ be the supremum of the finite
test payment from there. At histories of prescribed probability
zero use just the level option at the end of the test, still
allowing arbitrary bounded unilateral prefixes against the given
opponents. At positive-probability histories $B_i\ge V_i$.
At all histories $M\ge B_i\ge P'_i$ and on terminals $B_i$
is the fixed payment. At a live history the recursion is
$$
          B_i(h)=\max_{\alpha_i}
                \mathbb E_{\alpha_i,q_{-i}(h)} B_i(h').        \tag{2}
$$
For the option of stopping immediately use the limiting
Bellman inequality and, where applicable, the martingale
identity. For continuation, finitely many children allow
combining arbitrarily close approximations to the suprema
with a common finite bound. On a positive-probability
history the conditional test is exactly the fresh test for
the continuation profile.

Write $e(h)=\sum_i(B_i(h)-V_i(h))$ on positive-probability
histories. It is a nonnegative supermartingale, and its
conditional expected decrease is exactly $D_s(q,v)$ at
the product there with $v(a,t)=B(h')$. For initial test
error at most $\epsilon$,
$$
 \sum_h\Pr(h) D_{s(h)}(q(h),v(h))\le |I|\epsilon,\qquad
 \Pr(\exists h\text{ along play with }e(h)>\eta)
                             \le |I|\epsilon/\eta .             \tag{3}
$$
Sum over all live histories before arrival. Both bounds
follow first up to any fixed depth by telescoping and
stopping at first violation respectively, then by taking
limits of increasing events or sums.

For $X\subseteq\mathcal T(X)$ pass to a converging sequence
as in the definition of $X$. At the first stage take limits
of the products and all child best values. At any branch
of positive limiting probability the conditional error
tends to zero by (3). Hence along a further subsequence
the child best values and probabilities converge to a
pair in $X_t$. The root regret tends to zero. Lower the
payments on branches losing support as above. The limit
satisfies the prescription in (1), since both $V$ and $p$
satisfy the prescribed averaging identity.

For the reverse inclusion use the given product and
approximate the selected pairs on its support by profiles
passing the tests at vanishing errors. On a unilateral
unsupported action punish the identified player in the
cut game at level $P'_i(t)$ up to vanishing error, using
L. This also caps the finite tests against this punishment.
Indeed any such test with only a level option at its end
can be followed by a strategy securing that level up to
arbitrarily small error against the given opponents over
all sufficiently long horizons, by LM. Several unsupported
actions cannot occur under a unilateral replacement.
The one-stage Nash bounds now cap every continuing test
up to vanishing error. Immediate stopping at the level is
also covered by the Bellman inequality. The expected means
and probabilities converge to the specified pair. This
proves (1).

## Testing the source of a cut

Here is the version for arbitrary hazards. For compact
sets $Z_t$ of possible child vectors use the following
sequence test at a source state $s$. Take products $q_n$
and one-stage vector arrays $v_n$ in the original intervals
$[P'(t),M\mathbf1]$. Require
$$
 \begin{split}
 b_n=b_s(q_n)>0,\qquad
 c_s(q_n)=O(b_n),\qquad D_s(q_n,v_n)=o(b_n),\\
 \Pr_{q_n}\{\text{uncut live branch }(a,t)
       \text{ with }\operatorname{dist}(v_n(a,t),Z_t)>\eta_n\}
                                 =o(b_n)                       \tag{4}
 \end{split}
$$
for some $\eta_n\downarrow0$. Use distance infinity to the
empty set. Only the final requirement is added to D (2).
For $Z_t$ one can use either $E_t$ or the vector projection
of $Y^\infty_t$. More generally, any compact superset of
$E_t$ within the interval suffices.

**Theorem.** If (4) is impossible at each source for some
such bounds, every solution at each original live start in
the cut game transfers to the original game with the same
target.

Indeed if along any sequence with test errors $\epsilon\to0$
the prescribed new arrival probability stays above a constant
$\rho>0$, take a fixed start. Use a positive tolerance
$\lambda\to0$ with $\epsilon/\lambda\to0$. Discard histories
from and including the first violation $e(h)>\lambda$.
On the remaining live histories the total weighted $b_s$
is at least $\rho-o(1)$ by (3). The total weighted $c_s$ is
at most one. Keep only histories with $c_s\le Kb_s$ and
$b_s>0$ for fixed $K>2/\rho$, retaining total weighted
$b_s$ bounded away from zero.

At these histories the sum of the weighted regrets tends
to zero by (3). So does the sum of the weighted conditional
probabilities of a child violating $e(h')\le\lambda$,
since those violations would be first ones. Thus we can
choose a history in each tree where the sum of regret and
this child probability divided by $b_s$ tends to zero.
Pass to a fixed source. On a positive-probability live
child with $e\le\lambda$ the vector $B(h')$ is within
$o(1)$ of $E_t$ uniformly by compactness. Otherwise take
a convergent subsequence of conditional means and
probabilities with errors tending to zero to get a pair
in $X_t$, and use $\|B-V\|_\infty\le\lambda$. This proves
(4) with $v_n=B(h')$, enlarging the distance tolerances
to a decreasing sequence if necessary.

Hence prescribed new arrival vanishes on approximations
of a solution. Transfer as in D by identification at the
first cut and punishment at the real successor level.
For prescribed new arrival probability $\alpha$, prescribed
averages change by at most $2M\alpha$. Each unilateral
replacement loses the upper bound by at most
$4M(|I|-1)\sqrt\alpha+\delta+2MN_\delta/n$ at horizon
$n$, by the assignment inequality in L and $u\ge P$,
where $N_\delta$ is a common punishment threshold at
accuracy $\delta$. This proves the theorem.

Two details about the test are useful.

* If (4) has $b_n$ bounded away from zero, there is an
  **exact** one-stage Nash product of positive new hazard
  with supported live continuations in $Z_t$ and unsupported
  payments $P'(t)$. Take limits and lower unused payments.
  For $Z_t=E_t$, (1) even realizes the resulting vector
  as a solution in the cut game.
* The sequence obtained from profiles with nonvanishing
  new arrival approaches each fixed finite outer bound
  from $Y^k$ in the sense of (4). Conversely if (4) is
  possible for the projected $Y^k$ for every $k$, with the
  **same** bound $K$ on $c_s/b_s$, it is possible for their
  intersection. The projections are nested compact sets,
  eventually in any neighborhood of their intersection,
  and are eventually empty if that intersection is empty.
  Choose one sufficiently late term for each $k$ and use
  the triangle inequality on the good branches. Thus for
  each given $K$ there is a finite-depth obstruction whenever
  the test with that bound fails at the intersection.
  The depth may depend on $K$. There is no replacement of
  a child vector by a nearby vector in the regret formula,
  which could cost more than $b_n$.

### A smallest counterexample

In a game minimizing the number of live states and then
the number of positive live triples among failures, every
nonempty cut as above has solutions from every live state,
while no original live state has a solution. This is the
minimality argument of
[the stopping proof](CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md).
So (4) must hold at some source with the actual $E_t$.

Moreover **every pair** in $X_s$ at every live state in
this cut game has second coordinate bounded below by a
common positive constant for the fixed cut and prices.
Indeed no cut-game live state can have a solution implemented
with vanishing probability of ever reaching any terminal,
by D's transfer. By the nonarrival implication in LM,
prescribed nonarrival therefore tends to zero along any
profiles with vanishing finite test errors. If the second
coordinate of a pair were zero, the profiles giving this
pair would reach original terminals with probability tending
to one. Stop on arrival or at a sufficiently late finite
deadline, using the level on unfinished histories. In the
original game count both new stops and unfinished histories
as failures, paying the original successor level on failure.
These payments are bounded above by the cut test payments
by (1) of D. Their prescribed means approach the vector of
the pair, since prescribed failure tends to zero and the
old terminal payment agrees with the conditional mean.
Thus these bounded experiments have vanishing failure and
regret. Identification and punishment as in L give an
original solution, a contradiction. Use compactness and
finiteness for the common bound.

In particular (1) never uses a product terminating surely
at old terminals in such a game. At positive limiting hazard
in (4) with the actual solution sets, every positive-probability
uncut live branch must itself admit consistent continuation
with this same positive lower bound on eventual new arrival.

## Removing choices that become attractive when opponents quit

Here is an application in which using the upper bounds
$Y^\infty$ suffices. It allows many opponents, simultaneous
quitting, signed rewards and changing controllers. It is
local to the states where we make cuts. Nothing is assumed
about the other states for the transfer.

Take a collection $H$ of live states. At each $s\in H$:

1. The profiles staying live are a product of nonempty
   continuing menus. All others terminate surely at old
   terminals. Call any action outside a continuing menu
   a quit. Use expected payments on terminal profiles.
2. Designate a controller $i=i(s)$ and mark a nonempty
   set of that player's continuing actions. Against every
   pure combination of continuing opponents, each marked
   action has $\mathbb E P_i(t)<P_i(s)$. Against **every**
   product of opponents, each controller quit has expected
   payment strictly below the best expected $P_i(t)$
   obtainable by an action. This last condition is vacuous
   without controller quits.
3. Against any opposing product with sure termination by
   the opponents, the maximizing continuing actions of the
   controller are either all marked or all unmarked. In
   particular it suffices that some marked choice strictly
   beats every unmarked choice on each such pure opposing
   profile, with the same choice across profiles.

For each $s\in H$ and noncontroller $j$ with a quit, give
a number $d_j(s)$. Use the following conditions against
continuing actions of the controller.

* Every quit of $j$ pays $j$ at most $d_j(s)$. Some quit
  ensures $d_j(s)$ against all unmarked continuing actions
  of the controller, regardless of the other opponents.
* If $j$ continues and someone else quits, $j$ receives
  at least $d_j(s)$.
* For each live successor $t$ under an unmarked continuing
  profile, either $P_j(t)\ge d_j(s)$ or $d_j(t)$ is defined
  as above and $d_j(t)\ge d_j(s)$.

Cut all live branches on marked actions. Pay the controller
$P_i(t)$ there. Pay the others at least $P_j(t)$ and
strictly above $d_j(s)$ whenever defined.

**Theorem.** Every solution of this cut game transfers
with the same target. In particular if the cut game excludes
the two patterns of
[the high-level theorem](CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md)
using its own levels, the original game has solutions from
all starts.

**Proof.** Write $Z_s$ for the vector projection of
$Y^\infty_s$. We first prove
$$
                  v_j\ge d_j(s)
             \qquad(v\in Z_s,\ d_j(s)\text{ defined}).         \tag{5}
$$
At each fixed point representation the controller cannot
quit by condition 2 and $P'\ge P$. Suppose the minimum of
$v_j-d_j(s)$ over the indicated states, vectors and players
is $m<0$, attained by compactness. Take a one-step
representation at a minimizing pair. If the controller
uses no mark, the guaranteed quit gives a contradiction.
So a mark has positive probability.

If $j$ always quits in this representation, the controller
faces sure termination by the opponents. Thus only marked
actions are played by condition 3. Switching $j$ to a
continuing action pays at least $d_j(s)$, since either
some other opponent quits or the branch is cut. This
again contradicts the choice of the pair.

Consequently $j$ has a supported continuing action. Against
the actual opponents this action gives at least $d_j(s)$
on every branch involving a mark or another player's quit,
in expectation over any terminal lottery. On an uncut live
branch the continuation is supported, so pays at least
$d_j(s)+m$ by the successor condition and minimality. By
independence the mark has strictly positive probability
conditional on the supported action of $j$. Thus the action's
expected payment is strictly above $d_j(s)+m$. This proves
(5). The use of a supported action is essential, since an
unsupported action may be priced only at the level.

Suppose (4) holds at some source. Along a subsequence a
fixed mark $\alpha$ of the controller has probability at
least $b_s(q)/k$ with $k$ the number of marks there. Hence
its pure-action regret tends to zero. Its expected payment
has limit inferior at least $P_i(s)$ by the limiting Bellman
bound. By condition 2 and bounded payments, some opponent
must quit with probability bounded away from zero in the
aggregate. Thus $c_s(q)$ and then $b_s(q)$ are bounded
away from zero. Pass to the exact Nash product in (4)
with supported continuations in $Z$.

Here the controller does not quit. Some noncontroller
$j$ quits with positive probability, and also has a
supported continuing action since $b_s>0$. The latter
action gets at least $d_j(s)$ on every uncut branch by
(5) and the hypotheses, and strictly more on cut branches.
The conditional cut probability is positive by independence
and the product form of the continuing menus. This strictly
beats every quit, a contradiction. Apply the transfer
theorem. $\square$

For a simple class with an automatic check after the cut,
let all states with live moves satisfy the rectangle
assumption and have deterministic live successor depending
only on the controller's choice. At the sources of cuts
require that all unmarked continuing actions have the
same destination, and at all other states with live
moves require just one live destination. In the cut game
each live state has at most one live successor. Every
live end component is therefore a directed cycle with no
proper live end component, independently of the new levels.
This proves existence under the stated payoff conditions
even with arbitrary nesting before the cuts.

## An example separating the tests

There are two live states $s,t$. Player 1 chooses Wait,
Switch or Burn, and player 2 chooses Stay or Quit. Burn
always terminates at $(-1,0)$. Against Stay the other
two actions implement the indicated self-loop or switch
to the other state. The only nonzero live reward is
$(1,0)$ on Wait against Stay at $s$. The other real
terminal payments on Quit are
$$
 \begin{array}{c|cc}
        &\text{Wait}&\text{Switch}\\ \hline
  s&(1,1)&(2,0)\\
  t&(0,0)&(0,0).
 \end{array}
$$
The original levels are $(1,0)$ at $s$ and $(0,0)$ at
$t$. Wait gives the first player's lower bounds, always
Stay caps this player at one, and immediate Quit at $t$
caps at zero there. The second player's level follows
from Burn and nonnegativity. Switch at $s$ realizes a
unilateral move from a high singleton to a lower state
in the larger end component. It is strictly better for
its owner upon Quit than the choice preserving the level.

Cut just Switch against Stay at $s$, at price $(0,2)$.
Use $H=\{s\}$ and $d_2(s)=1$. The controller's Burn is
strictly inferior, the unmarked continuing move leads
back to $s$ and there is only one noncontroller. All the
hypotheses hold. The cut game has separate singleton end
components. The proof forces the second player's consistent
continuation at $s$ to pay at least one, even though the
cut-game level is zero by Burn. A direct solution in the
original game prescribes Switch and Quit at $s$ and Wait
and Quit at $t$. After a deviation from Quit use Burn
from the next state. Player 2 then receives zero either
way. Against Quit the prescribed action already maximizes
player 1’s terminal reward. The current reward on the
first stage can change the averages by only $O(1/n)$.

For comparison, take **any** price $(l,r)\ge(0,0)$ on
this cut. The level of player 1 at $s$ is at most
$\max(1,l)$ by always Stay and the level of player 2 is
zero. In D's interval test pay $(\max(1,l),0)$ on Wait
against Stay at $s$.
For $l\ge1$ pure Switch against Stay is Nash. For $l<1$
let the Switch and Quit probabilities respectively be
$$
                    \frac{1}{1+r},\qquad \frac{1-l}{2-l},
$$
with remaining probabilities on Wait and Stay. The
controller is indifferent at one and the other player
is indifferent at $r/(1+r)$. Burn is inferior. In both
cases there is positive cut probability and zero regret,
so D's test cannot certify this cut at any of these prices.

For $(l,r)=(0,2)$ one can even see why an unbounded
sequence of depths can matter. In the projections of
$Y^k_s$ there are vectors $(1,z_k)$ with $z_0=0$ and
$z_{k+1}=2/(3-z_k)<1$. Indeed on the uncut branch use
$(1,z_k)$ and let the controller switch with probability
$(1-z_k)/(3-z_k)$ while the opponent quits with probability
$1/2$. Both are indifferent. The probabilities of a cut
are positive at every finite depth but tend to zero,
whereas the probability of an old terminal stays at
$1/2$. This is precisely the ratio excluded in (4).

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This work is ordinary mathematics only.

**Next question.** Can one handle states with no common
successor bound in (5) by using the joint restrictions
on continuation values and terminal probabilities in (1)?
