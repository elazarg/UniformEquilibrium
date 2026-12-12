# Terminal experiments and signed rewards

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
When can a game with arbitrary signed live and terminal rewards
be solved by reaching a terminal with probability tending to one?
We give a sufficient test by a separate monotone iteration on each
end component. In particular this strengthens the
[nonnegative recursive result](CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md)
(**N**) to give such absorption whenever there is a path to a
terminal from every state. We also use its predecessor,
[the reduction to deterministic games](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
(**R**), and the uniform punishments in
[the live payoff note](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
(**L**).

## A test on the game

Take a finite stochastic game with nonempty finite player set and
action menus, simultaneous independent behavioral choices given
public history, and public states and realized actions. There are
no additional signals. Allow arbitrary real stage rewards and a
specified set of terminal states with fixed perpetual vector rewards
$r(t)$. From every live state assume some path of positive probability
under some pure profiles reaches a terminal. Write $p(t\mid s,q)$
for the transition probabilities under a product at state $s$.
Use $\mathbb E$ for expectation over actions and transitions.
Fix a vector $U(s)$ at each state, equal to $r(s)$ at terminals,
such that

1. at each state the independent opponents can cap player $i$'s
   expected average at $U_i(s)+\epsilon$ against every behavioral
   replacement over all sufficiently long horizons, for every
   $i$ and $\epsilon>0$, and
2. for each live state $s$,
   $$
       U_i(s)\le \min_{q_{-i}}\max_{a_i}
                       \mathbb E_{a_i,q_{-i}}U_i(t).         \tag{1}
   $$

The first requirement uses separate opponents for each $i$ and
accuracy. The limit of the discounted minmax vectors in (1) of L
supplies both hypotheses for every game. The first follows from
its uniform punishment proof and the second holds with equality
by passage to the limit. Other choices are allowed.

An end component $C$ is a nonempty set of live states admitting at
each state some pure profiles that keep the next state in $C$ surely
and whose combined edges connect $C$ strongly. Test every such $C$.
Let
$$
 b_i(C)=\min_{s\in C,\ a:\Pr_a(t\notin C)>0}
                  \mathbb E_a[U_i(t)\mid t\notin C].
$$
Use pure profiles in the minimum. The list is nonempty by terminal
reachability. Mixed profiles give conditional averages of these
quantities. For fixed $i,C$ write $b=b_i(C)$ and
$$
 T_C w(s)=\min_{q_{-i}}\max_{a_i}
    \mathbb E_{a_i,q_{-i}}
     [\mathbf1_{t\in C} w(t)+\mathbf1_{t\notin C} U_i(t)].
$$
Here and below a function on $C$ inside an indicator is evaluated
only on $C$. Start at $w_0(s)=\min(U_i(s),b)$ and iterate
$$
 w_{n+1}(s)=\min\big(U_i(s),\max(b,T_Cw_n(s))\big).          \tag{2}
$$
The **test** is
$$
                \lim_n w_n(s)=U_i(s)\qquad(s\in C)           \tag{3}
$$
for every $i,C$. The sequence increases weakly and is bounded above
by $U_i$. By monotonicity and continuity its limit is the least
fixed point in $[w_0,U_i]$. Thus one can equivalently exclude a
fixed point different from $U_i$ there, a finite real quantifier
test for given $U$. The auxiliary floor $b$ in (2) does not
represent an action players must have in the original game.

**Theorem.** Under (1), the uniform punishment hypothesis and (3),
each state $s$ has a fixed target $v(s)$. For every $\epsilon>0$
there are one profile $\sigma$ and one threshold $N_0$ with
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for all initial states, players, behavioral replacements and
$T\ge N_0$. Here $g_T$ denotes the expected average over the first
$T$ stages. Under prescription a terminal is reached by $N_0$
with probability at least $1-\epsilon$ from every initial state.

In a game with a single live state and at least one staying profile,
the test has a simple interpretation. For each $i$ either all
conditional exit payments to $i$ are at least $U_i$, or against
**every** product of the opponents there is an action with positive
chance of exit paying $i$ at least $U_i$ conditional on exit.
To check this when $b<U_i$, if such actions always exist then
$T_C w>w$ for every scalar $w<U_i$ by compact attainment of the
minimum. Conversely if some product lacks such an action, choose
$w\in[b,U_i)$ above all its positive-hazard conditional payments.
Then $T_C w\le w$, so (2) cannot exceed $w$ starting at $b$.

## An experiment with small failure and small regret

Use R's finite experiments paying the actual $r$ at terminals
and $U$ on failure at a live deadline, including early public
deadlines. The cost $A_s(v)$ at cap $v\ge U(s)$ is the infimum
of prescribed failure probability plus the sum of coordinate
shortfalls of prescribed mean payment from $v$, subject to every
unilateral replacement earning at most its cap. There are no
stage payments in this calculation.

If these costs can be made arbitrarily small at each live state
the theorem follows. For cost at most $\lambda$, identify a player
on each failure by the public identification bound in R, with
probability of failure and wrong blame at most
$2(|I|-1)\sqrt\lambda$ under each unilateral replacement. Append
that player's punishment of accuracy $\lambda$. For a common
absolute bound $M\ge1$ on the rewards and $U$, experiment duration
bound $D$ and punishment threshold $D'$, the prescribed averages
for $T>D$ differ from the cap by at most
$\lambda+2M\lambda+2MD/T$ per coordinate. Every replacement earns
at most its cap plus
$$
    \lambda+4M(|I|-1)\sqrt\lambda+2M(D+D')/T .
$$
The duration terms cover the finite prefix and any short remaining
horizon. The caps are bounded along a sequence of vanishing costs,
so pass to a convergent subsequence before choosing accuracies.
The failure bound gives the extra absorption assertion. Combine
initial profiles by the observed starting state.

We first record a consequence of N. In any deterministic game
of its reduced form, with a nonempty live rectangle at each live
state, at most one player with a choice on it, zero live payments,
and all other profiles paying strictly positive terminal vectors,
**the costs with N's terminal punishment levels are arbitrarily
small at every state**, provided every live state has a path to
a terminal. In particular, there are profiles with arbitrarily
small regret for the terminal evaluation (zero on nonarrival)
and arbitrarily small probability of nonarrival. Indeed append the
terminal punishments to the experiments using identification as
above, now with no duration errors.

Here is the minor change to N proving the cost assertion.
Start directly at “Potentials and components” for that deterministic
game. If one state has costs bounded below by a positive constant,
take the parameters small enough that the **largest** live minimum
strictly exceeds every terminal height. In the final application
of “Finding a set at the highest minimum” at the level above all
boxes, only the maximizing states need that separation. All have
Nash products with output in their whole boxes. All other live
states admit interior-above-floor assignments with height below
the largest minimum. The sink obtained has common minimum strictly
above every reachable outside height, as required for the persistence
lemma. All subsequent applications of (4) of N inside that lemma
retain its full strict hypothesis. Every nonempty internally
connected set used in the argument has an exit by reachability,
including the set in the last contradiction. This proves the
cost assertion without using N's preliminary reduction.

## Applying the potentials to signed payments

Suppose some original state has costs bounded away from zero.
Use R's smoothing on $K_s=\prod_i[U_i(s)-\xi,M+1]$ with the same
translation density supported in $(2\xi,3\xi)^I$ and the small
generic positive linear tilt. Use $H_s$ for the resulting potentials
and $H_z(r(z))$ for terminal heights. The measurability and generic
minimum arguments use boundedness and compactness, irrespective
of signs. Choose the parameters so that the largest live minimum
$m$ exceeds all terminal heights. Denote its states by $D$, their
common unique minimizer by $y$, and assign $u_t=y$ on $D$.
Assign outside live promises $u_t$ strictly above their floors
with $H_t(u_t)<m$, and terminal payments unchanged. All can be
taken at most $M+1$.

R's one-stage averaging inequality (2) holds verbatim with $U$
in place of its $P$. For the lower box bound use (1), since the
assigned promises on successors are at least $U-\xi$. Appending
the translated experiments gives the height inequality as before.
Hence every Nash product at $s\in D$ stays surely in $D$ and
pays $y$. Travel and the monitored derivative inequality (5) of R
likewise hold with $U$ in the failure and usability conditions.
Their proofs use the assigned failure payments, the slack of the
translated caps and bounded absolute payments. They do not use
a sign restriction or a comparison of actual stage averages
during the experiments.

Here is the first use of (3). For any end component $A$ and a
fixed staying product rule on it suppose that every unilateral
action of player $i$ leaving $A$ with positive probability gives
conditional mean of $U_i$ at most $c$. Then
$$
               \max_{s\in A} U_i(s)\le\max(b_i(A),c).         \tag{4}
$$
With no such action the bound is $b_i(A)$. Indeed in (2) use the
fixed opponents. If $w_n$ is at most the asserted bound, every
action gives at most that bound by splitting into departure and
survival. Induction and (3) prove the claim.

On $D$ take the sink $B$ of R's graph using products staying
in $D$ with strict usability inequalities
$\mathbb E U_i(t)<y_i+3\xi/2$ for every unilateral action.
All Nash products for $u$ at those states are among them.
Such products stay in $B$ there. This gives an end component,
since their supported pure profiles stay. At any such Nash product,
any unilateral change staying in $D$ stays also in $B$ by putting
small positive mass on it and using the strict inequalities.
Therefore every unilateral departure from $B$ at such a product
includes positive mass outside $D$. Its owner's conditional payment
of $u$ on leaving $B$ is at most $y_i$, and that of $U$ is strictly
below $y_i+\xi$. Fix one Nash product per state, so the latter
strict bounds have a common positive gap for the finitely many
pure moves with positive departure probability. By (4),
$$
 y_i=U_i(s)-\xi\text{ at some }s\in B
          \quad\Longrightarrow\quad b_i(B)\ge y_i+\xi.       \tag{5}
$$
Consequently at any such lower face **every** conditional exit
from $B$ has mean assigned coordinate at least $y_i$, by definition
of $b_i(B)$ and $u\ge U-\xi$. All short exit directions in R's
argument on $B$ are thus feasible. This is the first replacement
for nonnegativity.

As in “Finding a communicating set” in R, a minimal change from
a Nash product causing departure from $D$ also has all proper
subchanges staying in $B$, by simultaneously giving the relevant
moves small positive probabilities. Hence a joint exit or tied
solo exit from $D$ contradicts the monitored derivative inequality
at the minimum, by (5) and positive mass on lower heights. The
adjacency argument of R now gives whole rectangular components of
staying profiles, with strictly inferior outside solo moves.
Take a sink $C$ of the Nash transitions on $B$. It is an end
component. At its states the selected rectangles stay in $C$.
An outside solo move has positive probability of leaving $D$
and strictly inferior conditional assigned payment to the mover
on leaving $C$. These are all Nash products for $u$ there, and
there is exactly one such rectangle $Q_s$ per state by the total
degree and local face degree in R.

We detail why R's public randomization argument still applies.
For this paragraph alone raise outside live promises slightly as
needed to be strictly above their floors. The strict margins
at $y$ persist, and the height increases can be arbitrarily small.
Let $S_i$ denote the largest conditional assigned payment on a
solo exit by $i$ from these rectangles, or $-M-2$ if absent.
Every nonsentinel $S_i$ strictly exceeds $b_i(C)-\xi$ by strict
room and the definition of $b_i(C)$. On these rectangles the
conditional $U_i$ on each such exit is at most
$S_i+\xi-\delta$ with some common $\delta>0$. Applying (4)
gives
$$
       \max_{s\in C} U_i(s)
               \le \max(b_i(C),S_i+\xi-\delta)
$$
or just $b_i(C)$ in the sentinel case. Hence every nonsentinel
threshold is strictly above the common lower endpoint
$\max_{s\in C} U_i(s)-\xi$. In a sentinel coordinate every
conditional exit vector has coordinate at least that endpoint.
So on the region of common promises $x\ge S$ short segments
toward any **conditional exit vector from $C$** are feasible.
These are the only directions needed in the public draw argument.

Indeed the contact set where $\min_i(x_i-S_i)=0$ in this region
is nonempty by reachability and the threshold bounds. Its distance
from $y$ stays positive as the increases vanish. Uniqueness of
the minima makes the common height on that set strictly above all
outside heights for sufficiently small increases. A random public
successor from an internal pure profile, or two players with choices
on one rectangle, would give convexity along short-neighborhood
segments by R's travel and public draw construction. At a contact
minimum take the solo exit attaining the active threshold. The
derivative inequality gives a short motion of strict descent with
the active coordinate fixed. The segment from $y$ to the resulting
point would meet contact at a smaller height by convexity, exactly
as in R. Consequently the internal pure profiles give deterministic
destinations and at most one player has a choice on each $Q_s$.

## Comparing the reply caps after the reduction

Restore the original assignments $u$. For each $i$ put
$$
              a_i=\min(b_i(C),y_i+\xi).
$$
At a state of $C$ call an action profile outside $Q_s$ a cut.
Make a reduced game on $C$ with the uncut live transitions
unchanged and zero live payoffs. At each cut profile $A$ pay
the deterministic vector
$$
           R^k(s,A)=\mathbb E_A u_t-a+k\mathbf1,
                      \qquad \xi<k<2\xi .                   \tag{6}
$$
Each coordinate is at least $k-\xi>0$. For successors in $C$
use $y_i\ge a_i-\xi$, and on departure from $C$ use the
conditional mean bound $b_i(C)-\xi\ge a_i-\xi$. This argument
allows cuts whose original transition had no chance of departure.
There is a path to a cut from every state by strong connectivity
and original reachability. Thus the deterministic cost assertion
applies.

Write $B_i$ for the supremum of player $i$'s expected reduced
terminal payment against fixed reduced opponents at **any** live
history currently at $d$, with zero on infinite survival. The estimate we use is
$$
                           U_i(d)\le B_i+a_i.                \tag{7}
$$
To prove it, do induction on (2) for this $C$, simultaneously
over all histories. Initially $w_0(d)\le U_i(d)\le y_i+\xi$
and $w_0(d)\le b_i(C)$, so $w_0(d)\le a_i$. If
$b_i(C)>y_i+\xi$, (7) already holds by $B_i\ge0$.
Otherwise $b_i(C)=a_i$. In $T_C w_n$ choose the current reduced
opponents. For any pure reply, on an uncut profile the successor
term is bounded by its remaining supremum plus $a_i$ by induction.
On a cut profile the conditional expectation of the evaluation
with $w_n$ inside $C$ and $U_i$ elsewhere is at most
$$
            \mathbb E_A U_i(t)
               \le R_i^k(s,A)+a_i-(k-\xi).
$$
The first inequality uses $w_n\le U_i$. Conditional optimization
after the observed uncut actions therefore bounds $T_C w_n(d)$
by $B_i+a_i$. The maximum with $b_i(C)$ and the clipping in (2)
preserve this upper bound. This proves (7) by (3). It covers
arbitrary history dependence and does not require any bound on
the time to cut under a replacement.

Fix an initial state $s\in C$ and take $k\downarrow\xi$.
Use the deterministic cost assertion to obtain reduced profiles
with terminal regret and nonarrival probability at most
$\eta\downarrow0$. Take deadlines with prescribed no-cut probability
at most $2\eta$. Write $B$ for the initial reply suprema and
$x^k=B+a-k\mathbf1$. By (7) any limiting $x$ lies above the
lower faces weakly. If $\pi_t^k$ denotes the prescribed probability
of a cut by the deadline followed by original successor $t$, then
$$
                 x^k=\sum_t\pi_t^k u_t+O(\eta)
$$
by (6), the regret bound and bounded payments. Thus we can take a
subsequence with $x^k\to x\in K_s$ and $\pi^k\to\pi$ a probability
law.

For every translation $h$ in the smoothing follow this profile
in the original game until a cut or the deadline. At a cut append
experiments of caps $u_t+h$ at live successors and pay real rewards
at terminals. At an unfinished deadline fail with $U$. The shifted
initial cap $x^k+h$ is feasible. On a cut profile the conditional
cap is at most $R^k+a+h-k\mathbf1$. At an unfinished history
(7) bounds the failure payment by the remaining supremum plus
$a$, which is no larger than that supremum plus
$a+h-k\mathbf1$. Following any replacement until the deadline
and then optimizing in the reduced game proves the assertion.
The derivation of the cost estimate in “Pulling the caps back”
in R now gives
$$
                     m\le H_s(x)\le\sum_t\pi_t H_t(u_t)\le m.
$$
In detail, take appended experiments within $\eta$ of their infima.
The difference of initial and averaged branch caps is $O(\eta)$,
including the rare unfinished paths and counting the translation
as shortfall at terminals. The extra failure probability is at
most $2\eta$. Integrate the resulting cost inequality, add the
linear tilt and use continuity. Equation (7) gives
$x^k\ge U(s)-k\mathbf1$, so smoothing is within its domain even
before taking the limit.

Thus cuts have probability tending to one and the probability
that their original successor lies outside $D$ tends to zero.
This is impossible by the final argument of R. Indeed an exactly
one-player departure from $Q_s$ has a fixed positive chance of
leaving $D$ by adjacency. At a product with positive cut probability
but no probability of leaving $D$, at least two players therefore
act outside their menus surely. Every unilateral change still cuts.
The assigned game pays $y$ there and the product is outside its
Nash rectangle. A pure change gives a strict immediate gain over
$y_i-a_i+k$. These are exactly the comparisons in R with the
constant vector shift $k\mathbf1-a$ in place of $k\mathbf1$.
Compactness gives a uniform gain over this shifted coordinate
whenever the probability of leaving $D$ divided by cut probability
is sufficiently small. The ratio cannot tend to zero with cut
probability tending to zero, by the exactly-one estimate in R.
At the first such low-ratio history, reached with probability
tending to one, some fixed player along a subsequence has positive
mass bounded away from zero of assigned profitable changes.
Subsequent rewards are nonnegative in the reduced game. On those
histories the weighted prescribed continuation payment is at most
the shifted coordinate times their mass plus $o(1)$ since cuts
leading outside $D$ are rare and $y_i-a_i+k>0$.
This contradicts vanishing terminal regret and completes the proof.

## Consequences and boundary

For nonnegative terminal rewards let $U$ be the infimum over
opponents of the supremum of expected terminal payment, with zero
on nonarrival, as in R. This is the increasing limit of the
finite-horizon Bellman iterations starting with zero at live
states. Indeed finite truncations give these values by backward
induction. Take a converging subsequence of minimizing behavioral
opponents for increasing horizons in the compact product of their
history simplexes. Against the limiting opponents any fixed reply's
payment through each fixed finite deadline is bounded by the
limiting values by continuity and nonnegativity. Monotone convergence
proves the reverse bound as well. This gives equality in (1).
For every $C$ the iterates (2) dominate the global finite-horizon
iterates on $C$, by induction using $b_i(C)\ge0$ and the upper
bound $U$ on those global iterates. Thus (3) holds. Whenever live
rewards are nonpositive, the terminal evaluation bounds all realized
averages from above pathwise, so the uniform punishment hypothesis
holds. This proves the stronger absorption assertion for that class
provided every live state has a path to a terminal.

More generally one can first subtract **any** player-specific
constant from all that player's rewards throughout the game,
including terminal payments. For example take the minimum terminal
reward for each player, so the transformed terminal table is
nonnegative. With such nonnegative transformed terminal rewards
and arbitrary live rewards, it suffices that the corresponding
terminal infimum of best replies dominate the
discounted minmax limit of L for the transformed game. The preceding
iteration argument verifies the test and L gives the punishments.
In a one-state game one can sometimes do better by using the
minimum **conditional** exit means in (2), since a random successor
can give a higher conditional mean than the worst individual
terminal.

Two checks for the one-state criterion follow.

* Take at least two players, each with actions Wait and Exit.
  If nobody exits,
  remain live and give arbitrary rewards in $[-3,3]$. Otherwise
  pay each exiting player one and each remaining player minus
  two forever from the next stage. Against any opponents each
  player can obtain one on exit and immediate exit by an opponent
  caps that player at one in the long run. Take $U_i=1$. The conditional floor is $-2$,
  yet every player has the required exit against all opponents.
  The all-Exit equilibrium checks the conclusion directly.
* In a one-player game Wait gives one and stays, Exit gives zero
  and terminates at zero. Every uniform punishment cap must
  be at least one. Iteration (2) remains zero, so the test fails.
  Indeed no approximate equilibrium at small accuracy can have
  high absorption probability. Waiting forever solves the original
  problem. Thus even terminal reachability does not make the
  stronger conclusion universal.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The discounted calculation is the one in L. This argument does
not identify it with the finite-horizon `punishmentLevel` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Welfare/PunishmentLevel.lean`.

**Next question.** When (3) fails, can one extract a smaller
set of states in which some players can maintain their levels by
staying, and combine that information with L's live and exit
dichotomy to obtain a uniform payoff? The example shows why the
general conclusion need not include high absorption probability.
