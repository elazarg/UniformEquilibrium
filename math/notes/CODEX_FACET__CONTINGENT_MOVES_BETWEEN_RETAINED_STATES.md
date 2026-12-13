# Contingent moves between retained states

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
A finite contingent plan can expose actions that the players
would never observe in the original game. We give a condition
under which players can submit a list of successive moves in
one simultaneous decision. Whenever the game continues at a
retained state, the lists are fully determined by the actual
public history. We also account for the information that a
player deviating in the original game sees *before* choosing
the next move on the list.

The result allows many paths of different lengths between
retained states. The final stage on a path can be an arbitrary
simultaneous game with random transitions to retained states
and to terminals. Even cycles among the intervening states are
permitted if each cycle risks real termination. We get a class
with uniform equilibrium payoffs and a restriction on a
smallest failure. The technique changes the menus in the
auxiliary games. It does not rely on any padding of actions.

## Model and results

Players, states and actions are finite and nonempty. Use
simultaneous independent behavioral randomization conditional
on the public history of realized actions and states, without
other signals. A pure action profile $a$ at $s$ gives a signed
current reward vector $g(s,a)$ and the law $K_s(a)$ of the
next state. Designate terminals $z\in Z$ with fixed perpetual
payments $r(z)$ and self-loops. Write $S$ for the live states
and take an absolute reward bound $M\ge1$.

A solution at a start is a fixed vector $v$ such that for each
$\epsilon>0$ some behavioral profile $\sigma$ and threshold $N$
give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and behavioral replacements
$\tau_i$. These are expected averages of the first $n$ rewards.
Solutions combine by conditioning on the observed start.

Partition $S=R\sqcup U$ into retained and intervening states.
Use the following two conditions.

1. **Recognition.** At each live state $s$, if $K_s(a)(U)>0$,
   there is just one possible live successor of $a$, a state
   $t\in U$. For each player $i$, every *other* profile at
   $s$ with the same $i$ action as $a$ leads surely to a
   terminal. In particular the player's own action identifies
   both $a$ and $t$ conditional on staying live.
2. **Cycles.** The graph on $U$ of transitions certain under
   some pure profile has no directed cycle, including no loop.

Call the profiles in condition 1 passes. They can also reach
terminals at arbitrary probabilities less than one. At a
state with no passes both the game and its transition
probabilities to $R\cup Z$ are unrestricted.

A live end component is a nonempty subset of $S$ having
at least one pure profile at each state keeping play in
the subset surely, with the union graph of all such profiles
strongly connected.

**Existence theorem.** Suppose that for any two live end
components $D\subsetneq F$,
$$
                         D\cap R=F\cap R.                     \tag{1}
$$
Then every start has a solution. In particular $R$ may be
a singleton with arbitrary nesting of end components.
More generally it suffices that every live end component
meet just one retained state.

**Local exclusion.** Minimize the number of live states
among games failing at some start, allowing all finite
state-dependent menus for fixed players. Then there is no
partition as above with $U\ne\varnothing$, even without (1). In
particular for any state $u$ without a certain self-loop
under any pure profile, some profile with a positive
chance of reaching $u$ must either have another possible
live successor or share an action of some player with
a different profile having a live successor.

The existence theorem covers original games with
state-independent menus. The local exclusion minimizes
over the larger class specified there. It applies to a
minimum over games with state-independent menus of
arbitrary finite sizes if the list
sizes in the construction below are independent of the
retained state for each player for arbitrarily large caps.

## The auxiliary stage

Suppose $R\ne\varnothing$. From a state $s\in R$ follow
a trip until the next visit to $R$ or entry to $Z$.
Fix a positive integer $H$ and truncate the trip after
$H$ stages if still in $U$. A truncation at $t\in U$
leads to an artificial terminal with payment $P(t)$, the
original limiting punishment level defined below.

Each player submits one finite list. At $s$, for every
own action occurring in a pass, append a choice at the
unique next live state of that pass, and iterate the
same instruction. Stop the list at an action occurring
in no pass, or when its length reaches $H$. A list is
a single pure action of the auxiliary game. At each
step of the trip use the next entries of the lists.
This is well defined. If another stage before the cap
is required, a pass has just reached its indicated
live successor, so every list has a next entry there.
The trip gives a duration $L\in[1,H]$, total original
current reward $G$ and endpoint $Y$ among retained
states, real terminals and artificial terminals.

Use exactly these list menus at their respective states.
Taking a product of lists over different retained starting
points would reveal unused labels on returning to a retained
state. Even within one starting point no player submits
a choice for a pass incompatible with their own action.

### Observation and deviations

For a product distribution of lists we can instead choose the
actions as the successive states are visited, each player
using the conditional distribution of their next entry
given their own prefix. At a feasible public prefix the
conditioning event on the lists is a product of prefix
events. The probabilities of the intervening nature moves
depend only on realized entries. Thus the conditional
distributions are independent and this gives the identical
path law. On a return to $R$ every submitted list is
observed in full. In fact the last profile was not a pass,
and no player there used an action occurring in a pass,
by recognition and the positive chance of this live outcome.
On a terminal branch unused entries do not affect the
terminal payment.

Fix the opponents' product of lists. Consider a unilateral
reply in the successive game, including replies after
prescribed probability zero prefixes. Fix an initial public
history and first take a deterministic reply. Its first
action either ends the trip surely or specifies a unique
joint profile and next state if there is to be another
stage. In the latter case the deterministic reply specifies
its next move at that unique public history. Continuing
this way gives a single list. When the path diverges from
the conjectured passes the trip has ended, with whatever
payment and endpoint that realized profile entails. The
law of reached histories is therefore the same against
the independent opponent lists. The opponents' own prefixes
have positive marginal probability almost surely even
against the reply. A behavioral reply is covered by mixing
deterministic choices on the finite trip tree.

This shows that a return to $R$ discloses the same
information in both descriptions. It also shows equality
of best payments against fixed opponent lists when the
payment may depend on the lists and endpoint on return,
and is fixed by the endpoint at a terminal.

### How often can a truncation occur?

For $U\ne\varnothing$ let $\rho$ be the least positive
probability of real termination among passes with this
risk. Use $\rho=1$ if there are none. A trip truncated
after $H$ stages has made $H$ successful passes. After
the first pass, in each block of $|U|$ successive passes
there was some risk of termination, by the cycle test.
Thus under **any** play, from a retained start,
$$
 \Pr(\text{ever needing a truncation})
 \le (1-\rho)^{\lfloor (H-1)/|U|\rfloor} =: b_H             \tag{2}
$$
with exponent zero giving bound one. Indeed before the
first truncation, that many risky passes must have been
attempted and survived in the whole game. Condition at
each successive risky profile, after seeing the actions
and before nature moves. Survival of the first $k$ such
attempts has probability at most $(1-\rho)^k$, counting
only paths that make all $k$ attempts. There is no
factor for the number of trips. For $U=\varnothing$
put $b_H=0$.

## Prices and current payments

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P^d(z)=P(z)=r(z)$,
$$
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],
 \quad P_i(s)=\lim_{d\downarrow0}P_i^d(s),
 \quad Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)
$$
for $0<d<1$. Opponents use products. Thus $Q\ge P$ by
the limiting equation. Extend the notation $P(Y)$ to
artificial terminals by their assigned prices.
For each retained state and pure list profile use the
endpoint law above and pay the current reward
$$
               \bar g=H^{-1}\mathbb E[G+(H-L)P(Y)] .         \tag{3}
$$
This is bounded by $M$ coordinatewise in absolute value.
Use the given perpetual prices at all terminals.
This choice follows [E, state elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).

**Claim.** For each fixed $H$ the reduced limiting levels
satisfy $\bar P\ge P$ on $R$.

Fix $s$, player $i$ and arbitrary independent opponent
lists. Under the sequential realization of the opponents,
at every stage choose a maximizing discounted reply given
the opponents' current independent conditional distributions.
Then by the Bellman comparison
$$
 \mathbb E\left[\sum_{j=1}^{L}d(1-d)^{j-1}g_{j,i}
            +(1-d)^L P_i^d(t_L)\right]\ge P_i^d(s),
$$
where $t_L$ is the actual final state, including the
state before any artificial stop. By recognition a list
gives this comparison. For $D=Hd<1$, evaluate the reduced
discounted equation at $P^d$ on $R$ with actual terminal
prices in the reduced game. With the same list the result
inside the maximum is at least
$$
           P_i^d(s)-o(d)-o(1)\Pr(Y\text{ artificial}).       \tag{4}
$$
Indeed the linear expansion of the displayed trip payment
is $\mathbb E[P_i^d(t_L)+d(G_i-LP_i^d(t_L))]+O_H(d^2)$.
With $P^d(t_L)$ as the endpoint price the correction in
(3) changes this expansion by
$d\mathbb E[(H-L)(P_i(Y)-P_i^d(t_L))]=o(d)$. At a
truncation we have also changed the discounted endpoint
price to $P_i(t_L)$. All errors are uniform for fixed $H$.

Bound the loss in (4) by $c_d(d+\Pr(Y\text{ terminal}))$
with $c_d\ge0$ tending to zero, counting both kinds of
terminal. Lower $P_i^d$ by $2c_d$ only on $R$. This
improves the comparison relative to the input by
$2c_d[D+(1-D)\Pr(Y\text{ terminal})]$, enough for small
$d$. Monotone contraction gives the claim on taking limits.

## Two lifts

Use the dichotomy of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
in the form of E. In each game use its own levels. A
solution at some live state gives at least one of these
inputs, and either suffices for a solution at some live
state.

* Bounded public experiments from a fixed live start have
  deterministic bounds on duration. Stop at terminals
  paying their rewards or declare failure at a live state
  paying its level. Ignore current payments. The prescribed
  failure probability and all best unilateral gains in
  expected stopped payment tend to zero.
* Live data at tolerances $e\downarrow0$ have a nonempty
  live set $W$, bounded target $w$, and products staying
  surely in $W$ with $Q\le w+e\mathbf1$, some product at
  each state, and strongly connected union of edges.
  A finite mixture of stationary class means using such
  products must lie within $e$ of $w$ in sup norm.
  Equivalently one may give a finite probability law on
  such state-product pairs with balanced state frequencies
  and the same mean, by the extreme point argument in
  [R, redirection](CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md).
  LM implements the mixture without an extra public signal.

Suppose the reduced game has a solution at some live state
for arbitrarily large $H$. We prove that the original game
has a solution at some live state.

### Bounded experiments for unbounded caps

Pass to a sequence with $H\to\infty$, a fixed retained
start and reduced experiments with errors tending to zero.
Implement each prescribed product of lists by the conditional
distributions above, trip by trip, with the reduced history
updated on returns. On a truncation use failure at the actual
state with payment $P(t_L)$, exactly the artificial price.
Use $P$ also on reduced live failures, which can only
lower these payments. The new experiment has a deterministic
duration bound of $H$ times the old one.

A unilateral replacement at any trip, conditional on the
reached history, has expected payment at most the reduced
best payment by backward induction. Use the comparison of
lists and actual choices with the reduced best remaining
payments on return, which may depend on the **entire**
list profile. At a stop the payment comparison already
holds. Prescribed path probabilities agree up to stops,
so the change in prescribed mean is bounded by $2M$ times
the reduced failure probability. The new failure probability
is at most that probability plus $b_H$ by (2). This gives
original bounded experiments.

### Live data at one fixed cap

It remains to handle live data at any one fixed $H$. Take
a reduced allowed product at $s\in W$. Under it every
trip ends in $W$ surely. At any reached prefix, if some
supported profile is a pass, that pass is certain. Indeed
an alternative supported action of any player, keeping
the other entries, would force a terminal by recognition
using a different player's unchanged action. This reasoning
uses at least two players. With one player the entire
existence question follows from a finite Markov decision
problem, treated below. The pass cannot have terminal risk
either. Thus until the last stage the prescribed joint
actions and states are deterministic. At the last stage
the conditional product goes to $W$ surely. In particular
there is no averaging over different possible prefixes
to reach that product.

At **each** of these actual stages the prescribed product
$q$ satisfies
$$
                        Q(s',q)\le w+e\mathbf1.               \tag{5}
$$
Indeed play the prescribed certain prefix and choose
any unilateral action at this stage. Against the original
opponents' conditional prescriptions the player can
subsequently guarantee the expected original level of
the successor by choosing replies maximizing expected
next level up to the trip end. This uses bounded stopping
and $Q\ge P$, including on branches outside prescribed
support. At the endpoint the reduced levels dominate
these original prices. The whole reply fits a single list
and so is bounded by the reduced $\bar Q_i$ at the trip
start, which proves (5). Histories on prescribed trips
have probability one up to this stage, so there is no
small entrance probability dividing the bound.

Adjoin the states and products along these trips for the
connecting products and the products of the class mixture.
One may first select finitely many edges witnessing
connectivity. Every added state is reached from $W$ and
can return to $W$, and all reduced edges lift to paths.
All the added products stay in this enlarged set.

Start a trip with the state-product law of the reduced
class mixture, using its stationary frequencies within
classes. Count every original state-product pair used
during it in expectation. Outgoing and incoming frequencies
balance by telescoping from the initial to the final law
on $W$. Divide by $\mathbb E L$ to obtain a finite balanced
probability law. Its mean $v$ satisfies
$$
 \begin{aligned}
 (\mathbb E L)v
   &=\mathbb E G
     =H\mathbb E\bar g-\mathbb E[(H-L)P(Y)]\\
   &\ge H(w-e\mathbf1)-(H-\mathbb E L)(w+e\mathbf1).
 \end{aligned}
$$
Here $P(Y)\le\bar P(Y)\le w+e\mathbf1$ on $W$ and
$H-L\ge0$. Hence $v\ge w-2He\mathbf1$. Use $v$ as
the actual target in the enlarged set. By (5) the
tolerance $(2H+1)e$ suffices, tending to zero at this
fixed cap. This proves the live lift.

## Completing the proofs

For one player take a stationary deterministic discounted
optimal rule common to all sufficiently small discounts.
Indeed the finitely many stationary deterministic rules
have rational discounted values by matrix inversion and
one is optimal at all states at each discount by the
Bellman equation. Their order stabilizes near zero.
Write the optimal vector as $v+d h+O(d^2)$, using
boundedness to exclude a pole. Every action satisfies
$\mathbb E v(t)\le v(s)$, and when equality holds,
$g+\mathbb E h(t)\le v(s)+h(s)$ by the discounted
comparison. The selected rule has both equalities.
By adding a sufficiently large multiple of $v$ to $h$
the second inequality holds also at the finitely many
strict drops. Telescoping and the supermartingale
inequality for $v$ bound any expected $n$-stage total
by $nv(s)+O(1)$, with equality up to bounded error
for the rule. This gives the required solution.

If $R=\varnothing$ and there are live states, all
nonterminal moves are passes and (2)'s proof gives a
uniformly vanishing survival bound under all play.
Take a Nash solution by backward induction of the finite
game paying terminal rewards on arrival and levels on
survival to stage $H$. Its bounded experiment has zero
regrets and vanishing failure probability, so every
start is solved by L. The same cycle test shows generally
that every live end component meets $R$. Otherwise one
can follow certain passes inside $U$ forever.

For the local exclusion in a smallest failure, no live
start is solved. Indeed E's reset argument permits making
a solved state terminal at its solution, then transferring
solutions back on first hit. The remaining live state
count would be smaller. If $U$ is nonempty and $R$ is
nonempty the reduced games also have fewer live states,
so supply solutions for all $H$ by minimality. The two
lifts yield a contradiction. When minimizing just among
games with state-independent menus of arbitrary finite
sizes, use caps with equal list sizes across retained
states and bijectively rename the lists for each state.
The observation argument then applies unchanged. If
$R$ is a singleton the size condition is automatic.

For the existence theorem consider a failure satisfying
all the assumptions with the least number of live states.
The class is preserved on making any one solved state
terminal and dropping it from its part of the partition.
Indeed pass constraints can only weaken, no certain cycle
is added and every remaining live end component was an
original one with exactly the same retained members.
Thus there is no solved live start.

We show that every reduced game has **no nested live
end components**. Given such a game and a live end
component $C$ in it, take pure list profiles keeping
the endpoint in $C$ surely and witnessing strong
connectivity. Along these trips every intermediate
pass has a certain live successor and at the final
stage all successors are in $C$. Adjoin the intervening
states on these paths. Every newly included state can
be reached from $C$ and has a path back. The actual
profiles keep play in this enlarged set, which is
therefore an original live end component meeting $R$
in exactly $C$. If $C\subsetneq C'$ are two reduced
components, the union of their enlargements is again
an original end component since they intersect. That
union and the enlargement of $C$ violate (1).
By [the nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
the reduced games have solutions. The lifts give an
original solved live start, a contradiction. This proof
also covers $U=\varnothing$.

## Tests of the restrictions

* At one retained state let each player name a project.
  On unanimity go to that project's state, otherwise
  reach a terminal with an arbitrary payment depending
  on the votes. At a project state allow any simultaneous
  game leading to the retained state or to terminals.
  All current rewards are arbitrary. Many project states
  may have a profile returning surely. Any nonempty subset
  of those states together with the retained state then
  gives a live end component. The recognition condition
  holds, so the conclusion covers arbitrary depths of
  this nesting.
* At a single intervening state one can add a designated
  unanimous profile giving a return there with probability
  $1-\rho$ and real termination otherwise, $0<\rho<1$.
  Require any other profile sharing an entry with it
  to terminate surely. The remaining profiles can go
  arbitrarily to retained states and terminals. On a trip
  reaching this intervening state the chance of $k$
  consecutive successful repetitions can be $(1-\rho)^k$.
  With $\rho=0$ it can be one for every $k$, so the
  truncation argument would fail.
* Suppose a player has the same first action on two
  profiles both going surely to an intervening state.
  There an opponent can repeat a fair bit publicly
  chosen by that opponent on the first move. If the
  player gets one for matching the second bit and zero
  otherwise, the player can always earn one on this
  test by observing the first action. A list with a
  single preselected second action gets only $1/2$.
  Allowing a contingent choice for each possible first
  bit would reveal an unused choice in the list game on
  a live return. This checks two different information
  requirements of the proof.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The existence theorem applies directly to its stated
subclass. This is ordinary mathematics and leaves the
general conjecture open.

**Next question.** If several profiles with a common
entry lead to the same intervening state, can a lottery
as in [the travel construction](CODEX_FACET__LOTTERIES_AFTER_TRAVEL_AND_DISCOUNTED_DIFFERENCES.md)
supply the missing public choices while respecting
incentives along the trip?
