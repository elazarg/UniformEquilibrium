# One player can force termination

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
In [the reward comparison](CODEX_FACET__WHICH_CURRENT_REWARDS_CAN_MATTER.md)
(**W**) the absence of traps for every player suffices
for uniform equilibrium. Here we require this only for
one player $j$. We obtain a further necessary condition
for failure, using stationary products and the action
tables on live end components. In particular we prove
existence in each of the following cases.

* On every live end component, given $j$'s action,
  whether the next state stays in that component
  **surely** is independent of the opposing profile.
  Probabilities and destinations may depend on the
  entire joint action.
* Each action of $j$ either keeps play live surely
  or ends play surely, against all opponents, and
  under every choice of pure stationary opponents
  the live moves of $j$ connect the live states
  strongly.

In the second case, even without connectivity we get a
solution at **some** live state. We also give a test
allowing other players to change whether play terminates.

The proof makes $j$ occasionally use every action.
All other players can optimize exactly until termination.
The difficulty is that $j$ may gain by waiting for a rare
move of the opponents. Two public checks reduce any
such gain to a single move by a minimal group of players
at a limiting Nash product. Every smaller change stays
inside the same end component, with the entire vector
of continuation payments unchanged.

## Game and conclusions

Take finite nonempty sets of players, states and actions,
independent simultaneous behavioral choices given public
history, and public states and realized actions without
any further signal. A pure profile $a$ at $s$ pays a
signed current reward vector $g(s,a)$ and gives a law
$K_s(a)$ on the next state $t$. Terminals $Z$ pay fixed
vectors $r(z)$ forever by self-loops. Write $S$ for the
remaining live states, assumed nonempty. Bound absolute
rewards by $M\ge1$.

A solution from a start is a vector $v$ such that for
each $\epsilon>0$ some profile $\sigma$ and threshold
$N$ give
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for every $T\ge N$, player $i$ and behavioral replacement
$\tau_i$. These are expected averages of the first $T$
stage rewards. Solutions from all starts combine by
conditioning on the observed start.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P^d(z)=P(z)=r(z)$,
$$
  P_i^d(s)=\min_{x_{-i}}\max_{\beta_i}
      \mathbb E_{\beta_i,x_{-i}}
              [d g_i(s,a)+(1-d)P_i^d(t)],\qquad
  P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
Opponents use products. The limiting equation replaces
the bracket by $P_i(t)$.

**Assumption.** Player $j$ has no trap. This means
there is no nonempty $D\subseteq S$ with $P_j=l$
constant on $D$ and, at every $s\in D$, some product
of opponents against which each pure reply by $j$
either keeps play in $D$ surely or gives
$\mathbb E P_j(t)<l$. No such condition is required
of the other players.

A live end component $C$ is a nonempty subset of $S$
with some pure profile at each of its states keeping
play in $C$ surely and with strongly connected union
of all these staying edges. We test arrays $v(s)$
in $[-M,M]^I$ with $v(z)=r(z)$ and $v\ge P$, and
products $q_s$ at all live states satisfying
$$
      v_i(s)=\mathbb E_{q_s}v_i(t)
            =\max_{\beta_i}\mathbb E_{\beta_i,q_{s,-i}} v_i(t)
                                  \qquad(s\in S,\ i\in I).    \tag{1}
$$
These are one-stage Nash and mean equations.

**Theorem.** If there is a start with no solution,
there exist such arrays, a live end component $C$ with
$v$ constant on $C$, a state $s\in C$, and a nonempty
set $B$ of players with specified pure actions
$\beta_i$ for $i\in B$ having all the following properties.

1. $B$ includes an opponent of $j$. Each $\beta_i$
   is outside the support of $q_{s,i}$ and is a best
   reply in (1).
2. When any proper subset of $B$ switches to the
   specified actions and the others keep their
   marginals at $q_s$, play stays in $C$ surely.
   This includes the empty subset.
3. When all of $B$ switch,
   $$
        \mathbb E_{\beta_B,q_{s,-B}} v_j(t)>v_j(s).           \tag{2}
   $$
   In particular this move has positive chance of
   leaving $C$.

All the data in this test use finite real variables and
finite choices. One can omit $v\ge P$ for a stronger
sufficient test. We will also use a sharper form where
one tests a limit obtained by a specific perturbation.

## Forcing play to end

For every nonempty $D\subseteq S$ there is a state in
$D$ where against each pure opposing profile some
action of $j$ gives a positive chance of leaving $D$.
Otherwise at each state choose opponents keeping play
in $D$ whatever $j$ does. At states maximizing $P_j$
on $D$, any reply against these opponents either stays
among the maximizers or has strictly lower expected
level. The maximizers would be a trap.

Consequently for any fixed $\rho>0$, if $j$ uses each
action with probability at least $\rho$ times its
uniform probability at every stage, absorption has a
geometric tail in blocks against arbitrary opponents.
Indeed delete one state at a time by the preceding
property, starting with $S$. At each state the chance
of a transition to an earlier deleted state or a
terminal has a common positive lower bound, using the
least positive pure transition probability. Thus from
every state there is a uniformly positive chance of
absorption within $|S|$ steps. In particular there is
at least one terminal.

Conversely in the special case that every live payment
to $j$ is a common constant $c$ strictly below every
terminal payment to $j$, this deletion property implies
the assumption. Against any opponents in the discounted
equation, uniform mixing gives a geometric bound as
above. Iterating the inequality against stationary
minimizing opponents gives $P_j(s)\ge\min_z r_j(z)$
on taking limits. A trap at level $l$ would then give
$\max_D P_j^d\le d c+(1-d)\max_D P_j^d$ for small $d$,
by the fixed holding products and the strict gaps on
the other replies, contradicting $l>c$.

## The stationary comparison

Fix $0<\rho<1$. At all live states restrict $j$'s
marginal to
$$
            (1-\rho)y+\rho\,\mathrm{Unif},
$$
where $y$ ranges over the simplex. Other marginals
are unrestricted. For stationary products let $v^\rho$
denote the vector of expected payments at termination
from each state. It is continuous on these compact
domains by uniform truncation using the geometric tail.
There are stationary products $q^\rho_s$ giving
$v^\rho$ for which, at every live state, each player
maximizes the one-step expectation of $v_i^\rho(t)$
over that player's domain against the other marginals.
Apply Kakutani to the product of these maximizing
correspondences, computing the values at the input
profile. The values of the correspondence are nonempty
compact convex sets with closed graph. At the fixed
point every prescribed expectation is $v_i^\rho(s)$
by conditioning on the first step.

For $i\ne j$ all unilateral moves therefore satisfy
the exact upper bound $v_i^\rho(s)$. For $j$ we have
$$
     \max_{\beta_j}\mathbb E_{\beta_j,q^\rho_{s,-j}}v_j^\rho(t)
                         \le v_j^\rho(s)+2M\rho.              \tag{3}
$$
Use a maximizing pure action for $y$. Let $\rho$
tend to zero and pass to a subsequence with limits
$v,q$. This gives (1). In addition, for $i\ne j$,
every action used with positive probability along
infinitely many indices is a best reply at the limit.

For $i\ne j$, $v_i^\rho(s)\ge P_i(s)$. At every state
respond instead by maximizing expected next $P_i$.
The levels then form a submartingale and absorption
is almost sure by $j$'s rule. The exact upper bound
on expected terminal payment follows by iteration of
the one-step bounds, proving the claim.

For $j$ suppose $\Delta=\max(P_j-v_j)>0$. Among
states attaining $\Delta$ let $D$ be those maximizing
$P_j$. These are live. At each $s\in D$ every pure
reply to $q_{s,-j}$ satisfies
$$
       \mathbb E P_j(t)\le \mathbb E v_j(t)+\Delta
                                      \le v_j(s)+\Delta=P_j(s).
$$
Equality forces the successor to attain $\Delta$
surely and then, by the choice of $D$, to lie in
$D$ surely. This gives a trap. Thus $v\ge P$.

The sharper form of the theorem uses **any** limit
$v,q$ just obtained. In a failure we will find the
required $C,s,B$ for that very limit.

## Two public checks

Work along this subsequence, with index $n$ and
notation $v^n,q^n$. Keep the limiting arrays $v,q$
fixed throughout. A jump is a transition from a live
state to a terminal or to a live state with different
vector $v$. Under the prescription the expected total
number of jumps is bounded independently of large $n$.
Indeed $v^n(X_k)$ at the states visited is a bounded
vector martingale, so the expected sum of squared
Euclidean increments is bounded by $|I|M^2$. The
different limiting live vectors, if any, have a fixed
positive minimum distance, and termination occurs once.

Partition each class of live states with equal $v$ further
until we have a partition $\mathcal D$ with this property.
On each part the graph of the pure profiles keeping play
in the part surely is strongly connected. We allow a
singleton with no such profile. To obtain the partition,
split any part with a graph that is not strongly connected
into the strongly connected components of that graph
and repeat.

Call a pure entry at $s$ an exit if it gives positive
probability to a successor outside the part containing
$s$. We count playing the entry even when the realized
successor is inside. For the final partition the expected
total number of exit entries played under the prescription
is bounded by a constant $A$ independent of large $n$.
For the initial partition use the jump bound divided
by the minimum positive pure transition probability.
At a split, between consecutive old exit entries the
state stays in its old part and the walk on the graph
of components never returns to a component after leaving
it. In such a stretch at most $|S|$ actual transitions
cross components. The expected number of newly counted
entries is at most this bound times the expected number
of stretches divided by the minimum positive transition
probability, by conditioning on the pure profile.
The bound follows by finite induction.

We use bounded experiments as in W. They pay the
terminal vector at termination and $P$ at failure at
a live state, ignoring current rewards. Each experiment
has a deterministic duration bound. By L, vanishing
prescribed failure probability and vanishing maximal
unilateral gains in expected stopped payment suffice
for a solution at the given start. Indeed on failure
identify a player and use that player's uniform
punishment at the actual successor. The probability
of reaching failure and assigning another player
under a unilateral replacement is at most
$2(|I|-1)$ times the square root of the prescribed
failure probability. Bounded prefixes and the finite
punishment thresholds are negligible for all sufficiently
long averages. Take a subsequential limit of the bounded
prescribed means before choosing accuracies.

Suppose some start has no solution. Thus for some
$\gamma>0$ no bounded experiment there has both failure
probability and maximal gain at most $\gamma$.
Use the stationary prescriptions with a deterministic
deadline making the prescribed probability of remaining
live at most $1/n$. In addition impose the following
two stops, always giving real termination priority.
On stopping while live declare failure.

* Stop on the $R$th exit entry, for a sufficiently
  large **fixed** positive integer $R$.
* At each state check the empirical frequencies of
  $j$'s actions on visits to that state. Put
  $$
   b_n=\rho_n+\max_{s\in S}\sum_i\|q^n_{s,i}-q_{s,i}\|_1,
             \qquad k_n=\lceil b_n^{-1/2}\rceil .
  $$
  For every local count $m\ge k_n$ stop if any
  frequency differs from its prescribed probability
  in $q^n_{s,j}$ by more than $k_n^{-1/4}$.

The prescribed failure probability is at most
$A/R+o(1)$. For the frequency check one may draw
independent lists in advance for each state to analyze
the prescribed law. A union bound over states, actions
and counts uses
$\sum_{m\ge k_n} 2\exp(-2m k_n^{-1/2})=o(1)$
by Hoeffding's inequality. The actual decisions use
only behavioral randomization, and both checks depend
on public observations.

The prescribed stopped mean differs from $v^n$ at
the start by at most $2M(A/R+o(1))$ by the martingale
identity. Under arbitrary replacements by any $i\ne j$
the one-step upper bounds and $P_i\le v_i^n$ give
expected stopped payment at most $v_i^n$ at that
start. Choose $R$ so large that both $A/R$ and
$2MA/R$ are below $\gamma/8$. For all large $n$
there must therefore be a replacement by $j$ with
expected stopped payment exceeding the initial
$v_j$ by at least $\gamma/2$. Since $P_j\le v_j$,
this also holds when we use $v_j$ instead of $P_j$
at failure.

## Extracting the profitable move

For a chosen such replacement let $N_s$ and
$N_{s,\alpha}$ be expected numbers of visits for play
and of uses of action $\alpha$ of $j$ at $s$ through
the last step. In particular
$$
   |N_{s,\alpha}-q^n_{s,j}(\alpha)N_s|
            \le k_n^{-1/4}N_s+k_n+2.                         \tag{4}
$$
The corresponding sample count inequality holds
through the penultimate visit, allowing $k_n$ for
short lists, and adding one action costs at most one.
This includes stops caused by the deviation itself.

Let $H_n(s,a)$ denote expected occurrences of the
pure profile $a$ at $s$. Conditional independence at
each visited history gives
$$
         H_n(s,a)=N_{s,a_j}\prod_{i\ne j}q^n_{s,i}(a_i).
$$
Write $G(s,a)=\mathbb E_a[v_j(t)-v_j(s)]$. This
vanishes on entries other than exits. Counting the
actual expected increments up to the bounded stop
gives
$$
   \sum_{s,a} H_n(s,a)G(s,a)\ge\gamma/2,\qquad
                    \sum_{(s,a)\ {\rm exit}} H_n(s,a)\le R.  \tag{5}
$$
The first bound uses $v_j$ also at failure. The second
holds pathwise for the counts.

First, states with $N_s b_n\to0$ contribute at most
$o(1)$ to the first sum. Indeed against the limiting
opponents each action of $j$ gives expected increment
at most zero by (1). Against the actual opponents
this increases by at most $M b_n$ times a fixed
constant, by the product bound. Pass to a subsequence
with each $N_s b_n$ converging in $[0,\infty]$.
We need only the states where the limit is positive.
At each of these states $N_s\to\infty$ and
$k_n/N_s\to0$. By (4), $N_{s,\alpha}/N_s\to
q_{s,j}(\alpha)$ for every $\alpha$.

Fix one such state. The normalized counts there are
exactly a product $p^n$, with $j$'s marginal given by
the normalized expected counts and all other marginals
as prescribed. We have $p^n\to q_s$. Every vertex of
the support of $q_s$ stays in the current part $C$
surely, since otherwise the second bound of (5) fails.
In particular $C$ is a live end component.

Group the profiles by their set $B$ of actions outside
the limiting supports and the specific actions $\beta_B$
there. The remaining marginals are conditioned on
the limiting supports and converge to those of $q_s$.
If the group contains any exit, its total expected
count is bounded, because that exit is a fixed positive
fraction of the group whenever the group has positive
count for large $n$. Take limits of all these bounded
counts over the finitely many groups and states under
consideration. By (5) some group containing an exit
has positive limiting count and
$$
                   \mathbb E_{\beta_B,q_{s,-B}}G(s,a)>0 .
$$
This is (2). If a proper subset of its switches could
already cause an exit, restoring the other entries
to the limiting supports would give another exit
group with diverging expected count. Indeed the
restored factors in the product change from probabilities
tending to zero to probabilities tending to one.
This contradicts (5). Hence all proper subchanges
stay in $C$.

The group is nonempty in switches, and cannot consist
of $j$ alone by (1). Every switching opponent uses
an action played at positive probability for all
large indices, hence a best reply at the limit. If
$j$ switches too, the change by $j$ alone stays
in $C$, so gives $v_j(s)$ and is a best reply as
well. This proves the theorem.

## Consequences

### Staying depends only on one action

Suppose at each state of each live end component $C$,
whenever a pure action of $j$ stays in $C$ surely
against one pure opposing profile, it does so against
every pure opposing profile. Then there are solutions
at all starts. Indeed remove one switching opponent
in (2). With the remaining switches every supported
action of $j$ in that product stays in $C$ against
at least one pure opposing profile. Restoring the
opponent's switch cannot cause an exit.

The test permits arbitrary dependence on the other
players of which successor in $C$ is chosen. For
example a continuing action of $j$ may prescribe a
fixed nonempty support of live successors with
probabilities depending arbitrarily on all actions
provided each indicated probability is positive.
One can also use actions of $j$ having positive
termination probability against every pure opposing
profile, allowing that probability and all the
conditional distributions to depend on all players.
The assumption on traps still applies.

### A player decides whether to terminate

Suppose each pure action of $j$ either keeps play
live surely against every opposing profile, or
terminates surely against every opposing profile.
Use the limit $v,q$ of the stationary comparison.

There is a solution from any start maximizing $v_j$
over $S$. In fact from **any live** start and against
the prescribed opponents, every replacement of $j$
has stopped expectation at most
$$
                 \max_{s\in S} v_j(s)+o(1).
$$
On each terminating action this bound holds in
conditional expectation by (3), even for a reply
chosen according to the whole history. All other
actions keep play live, and failure at any live
state pays at most that same maximum. One may use
the deterministic deadlines alone in these experiments.
The other players' bounds and convergence of
prescribed means are as before.

If every pure stationary choice of opponents gives
a strongly connected union of the live edges from
$j$'s continuing actions, then $v_j$ is constant
on $S$. At a live minimizer of $v_j$, each continuing
action against $q_{s,-j}$ must keep play in the
minimizing set, by (1). Take a pure opposing profile
in the support at each state and use connectivity.
Thus all starts have solutions.

For instance give $j$ a quit and two continuing actions
at each vertex of a directed cycle. One action goes to
the next vertex and the other lets the opponents select
any lottery on the live states by an arbitrary joint
table. The latter may give self-loops and exits from
smaller live end components, violating the preceding
staying test. The quit payoff vector may depend on all
actions. It suffices here that $j$'s live reward be a
common constant strictly below all of this player's
terminal rewards. The other players' current rewards
are arbitrary.

### A price test for some live start with mixed terminal risks

More generally write $m=\max_{s\in S} v_j(s)$. At a
live state and against the limiting opponents let $h$
be a pure reply's terminal probability. If $h>0$
require the conditional terminal mean for $j$ to be
at most $m$. If $h=0$, require that every pure
opposing profile giving positive terminal probability
against that reply have conditional terminal mean at
most $m$. The second condition can be restricted to
profiles obtained by minimal sets of switches from
the opposing supports, in the sense below.

Under this test the same solution from a maximizing
start follows. Indeed when $h>0$ use continuity of
the conditional mean. For $h=0$ group the opponents'
actions as in (5) by switches outside the limiting
supports. Among groups causing termination against
the given reply, consider only those minimal by
inclusion of the specified switches. It suffices
that each such switch against the remaining limiting
marginals have conditional terminal mean at most $m$.
Every nonminimal group's terminal probability is
little-oh of that of a contributing proper subchange
whenever positive, since the latter has positive
limiting hazard conditional on its switches. Hence
the conditional mean is at most $m+o(1)$ whenever
defined, uniformly over the finite list of states
and replies. Condition on the first terminal transition
or failure as above. This argument allows the deviator
to cause an arbitrarily large change in the duration
of play.

## A disappearing opportunity

Here is a check on the obstruction for a **given limit**
of the stationary comparison. There are two live states
$s,t$ and two players. Player $j$ can quit for one at
$s$ and two at $t$. Otherwise play stays at $t$ from
$t$, and from $s$ the opponent chooses between Wait
at $s$ and Move to $t$. Give the opponent zero always,
and $j$ zero while live. Both menus are binary
throughout. Player $j$ has no trap by the deletion test.

Put $a=\rho/2$. At $s$ let the opponent Move with
probability $a$, and let $j$ quit with probability $a$.
At $t$ use any admissible marginal for $j$. Then
$v_j^\rho(t)=2$ and
$$
      v_j^\rho(s)=a+(1-a)(2a+(1-a)v_j^\rho(s))
                           =\frac{3-2a}{2-a}.
$$
Continuing at $s$ is strictly better than quitting,
so these products solve the constrained comparisons.
The limit is $3/2$ at $s$. Without the constraint
$j$ can wait for Move and then quit, obtaining two.
Even with the two checks the gain persists for $R>2$
and deadlines much larger than $1/a$. Before reaching
$t$ always continuing differs in frequency from the
prescription by $a<k_n^{-1/4}$ for large $n$.
The opponent's Move is exactly the switch in (2)
on $C=\{s\}$. This is a limitation of the construction.
The game has a solution from both starts by prescribing
Move at $s$, continuing there and quitting at $t$.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The constraint on $j$ is used only to select prescriptions.
The experiments test all behavioral replacements in the
actual menus.

**Next question.** When every limiting selection has
a switch as in (2), can one bring forward the switches
that improve $j$'s payoff, without losing the switching
opponents' own continuation bounds?
