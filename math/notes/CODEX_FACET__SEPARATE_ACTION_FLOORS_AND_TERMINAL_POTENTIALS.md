# Separate action floors and terminal potentials

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Suppose all terminal payments are affine functions of one
number, with coefficients of either sign or zero. A single
player without a trap suffices for uniform equilibrium in
this class. We also allow **every player to have a trap**.
It suffices that the players outside their traps at each
state can together force termination, in a precise graph
sense given below.

[D, differentiating stationary comparisons](CODEX_FACET__DIFFERENTIATING_STATIONARY_COMPARISONS.md)
required absence of traps for an entire side of the
comparison. The change is to differentiate with respect
to minimum action probabilities. The derivative measures
the accumulated incentive to deviate. Opposite preferences
can cancel in this derivative if their probabilities are
varied together. Two independent parameters suffice to
prevent the cancellation. An example shows the problem
with a common parameter.

## Setup and existence theorem

Players, states and action menus are finite and nonempty.
Players choose simultaneously and independently conditional
on public history. Realized actions and states are public.
There is no further signal. At $s$ a pure profile $a$ pays
a signed current vector $g(s,a)$ and gives the law $K_s(a)$
on the next state $t$. Designated terminals $z\in Z$ pay
$r(z)$ forever by self-loops. Write $S$ for the live states,
assumed nonempty, and $M\ge1$ for an absolute reward bound.

A solution at a start means a fixed $v$ such that for
every $\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and unilateral behavioral
replacements $\tau_i$. Payoffs are expected averages
of the first $n$ rewards.

Use [L, live payoffs](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
and the independent-opponent levels
$$
  P_i^d(s)=\min_{q_{-i}}\max_{\beta_i}
       \mathbb E_{\beta_i,q_{-i}}
           [d g_i(s,a)+(1-d)P_i^d(t)],\qquad
  P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
At terminals use $P^d=P=r$. A **trap** for $i$ is a
nonempty $A\subseteq S$ on which $P_i$ is constant,
say $l$, such that at each $s\in A$ some product of
opponents makes every pure reply either stay in $A$
surely or give $\mathbb E P_i(t)<l$.

At $s$ let $J_s$ contain exactly the players $i$ for
whom $s$ belongs to no trap of $i$. Use the following
test.

> In each nonempty $B\subseteq S$ there is an $s\in B$
> where, against every pure action combination of players
> outside $J_s$, some pure combination of the players
> in $J_s$ gives positive probability of leaving $B$.

The empty combination is allowed on either side. This
is equivalent to successively deleting all states using
the indicated rule for the set still present. In fact
if the test fails on $B$ no member can be the first
of $B$ deleted. The test holds whenever some one player
has no trap. Otherwise at every state of a failing $B$
one could fix opponents keeping play there regardless
of that player's action. The maximizers of that player's
level in $B$ would form a trap.

**Theorem 1.** Suppose the test holds. Assume that at every
live state and pure profile with positive probability of
going to a terminal, for some number $R(s,a)$ we have
$$
           \mathbb E[r_i(t)\mid s,a,t\in Z]
                          =b_i+c_iR(s,a) \qquad(i\in I) .     \tag{1}
$$
The constants $b_i,c_i$ are independent of the state and
profile. Then every start has a solution. This includes
arbitrary rewards on just two terminals, as one can use
the conditional probability of reaching the second.
There is no restriction on nesting or live rewards.

## A local potential condition

A stationary product array $q$ is proper when it terminates
almost surely from every live state. At proper arrays write
$u_i(s,q)$ for the expected terminal payment, extended by $r$
on terminals. Use a strictly positive probability row
$\alpha$ on $S$ and put $U_i(q)=\sum_s\alpha_s u_i(s,q)$.
Let $F_s(q)$ be the expected number of visits to $s$ from
$\alpha$, so $F=\alpha(I-K(q))^{-1}$ with $K(q)$ the live
transition submatrix. The distribution $\alpha$ is only
for analysis. These functions are rational on the relatively
open proper domain.

For any marginal $(s,i)$ denote by $\partial_{s,i;b}$ the
derivative in the direction $b$ with entries summing to zero
there and no change elsewhere. For a one-sided feasible
direction one can use the right derivative. By D, or
differentiating the first-step system,
$$
 \partial_{s,i;b} U_i
       =F_s\sum_{\beta_i} b(\beta_i)
                  \mathbb E_{\beta_i,q_{s,-i}} u_i(t,q).
                                                               \tag{2}
$$
In particular its vanishing for all changes towards pure
actions is equivalent to indifference among all pure
replies, since $F_s\ge\alpha_s>0$.

Here is a more general version of the theorem. One can
use any subsets $J_s$ of those specified above which
still pass the test. Call the pairs $(s,i)$ with
$i\in J_s$ marked. One can fix some marginals at the
uniform distribution, provided at each such pair (2)
vanishes for all changes at every proper array with
these fixings. Call the other pairs free.

**Theorem 2.** Replace (1) by the following conditions
for some $\alpha$ and fixings as above. On the proper
domain with the fixings let $\Phi$ be bounded and
continuously differentiable, locally extendible with
this regularity across faces. Assign each free marked
pair a sign $\sigma_{s,i}\in\{+1,-1\}$. For some $\lambda>0$,
at every proper array with the fixings require the
following derivative comparisons, with $b$ the difference
of any two pure actions at the pair.

* At every free pair, if $\partial_{s,i;b}U_i=0$ then
  $\partial_{s,i;b}\Phi=0$.
* At a free marked pair, whenever $\partial_{s,i;b}U_i>0$
  require
  $$
      \sigma_{s,i}\,\partial_{s,i;b}\Phi
                               \ge\lambda\,\partial_{s,i;b}U_i. \tag{3}
  $$

For a difference not itself feasible, use the difference
of the derivatives towards the two pure actions.
Then every start has a solution.

Indeed Theorem 1 follows by fixing the marginals of
the players with $c_i=0$. Under any proper array (1)
gives $U_i=b_i+c_i\Phi$ with $\Phi$ the expectation
from $\alpha$ of $R$ at the last live state and profile.
This is bounded and rational by the same inverse.
Thus use the sign of $c_i$ and any positive $\lambda$
at most $1/|c_i|$ for all the nonzero coefficients.
If all coefficients vanish, use a constant potential
with all policies fixed. The potentials of D also
work whenever their derivative identities hold with
the chosen fixings. At unmarked pairs only ties matter.

## Stationary selection and levels

For a vector $\rho=(\rho_+,\rho_-)\in(0,1)^2$, each free
marked marginal of sign $\sigma$ is required to be
$$
           q_{s,i}=(1-\rho_\sigma)y_{s,i}
                           +\rho_\sigma e_{s,i},              \tag{4}
$$
where $e_{s,i}$ is uniform and $y_{s,i}$ any probability.
Free unmarked marginals are unrestricted. Fixed marginals
remain uniform throughout.

Every such profile gives termination with a common
geometric tail at these parameters, even for history
dependent choices subject to the constraints. Indeed
in the deletion order each state has probability
bounded below of going to an earlier deleted state
or a terminal. Condition on unmarked actions and use
independent marked randomizations with their positive
lower bounds. A block of $|S|$ stages then suffices
with uniformly positive probability.

Choose stationary profiles maximizing at each free
marginal the expected next $u_i(t,q)$ over its domain
against the current opponents. Kakutani gives a fixed
point on the product of the domains, since $u_i$ are
continuous there and the maximizers have closed graphs
and nonempty compact convex values. Fixed marginals
automatically maximize even over all actions by (2).
Use semialgebraic choice of one such $q(\rho)$ on the
open square. Only the rational continuation values
and the optimality conditions enter the selection.
There is no regularity requirement on how the choices
connect across different regions of the square.

Set
$$
 H_{s,i}(a_i)=\mathbb E_{a_i,q_{s,-i}}u_i(t,q),\qquad
 m_{s,i}=\max_{a_i} H_{s,i}(a_i),\qquad
 e^*_{s,i}=m_{s,i}-u_i(s,q).
$$
The last number is zero except possibly at free marked
pairs, where
$$
 e^*_{s,i}=\rho_\sigma(m_{s,i}-e_{s,i}\cdot H_{s,i})
                                  \le 2M\rho_\sigma.          \tag{5}
$$
The residual distribution $y_{s,i}$ is supported on
maximizers.

**Level bound.** Whenever both parameters tend to zero
and $q,u$ converge, the limits $q^0,u^0$ satisfy
$u^0\ge P$. Indeed the limiting one-step inequalities
hold against every pure reply by (5). If
$\Delta=\max_s(P_i(s)-u_i^0(s))>0$ for some player $i$,
take the set $A$ of states attaining this maximum
with highest $P_i$. For all replies at its states
$$
           \mathbb E P_i(t)
                      \le\mathbb E u_i^0(t)+\Delta\le P_i(s)
$$
against the limiting opponents. Equality forces every
successor to have the same gap and then the same level.
Thus $A$ is a trap. In particular **none** of the pairs
$(s,i)$ on $A$ is marked.

At the positive parameters, starting in $A$, let $i$
maximize expected next $P_i$ up to first leaving $A$.
The prescribed opponents stay unchanged. This reply
has expected next $P_i$ at least the current $P_i$ by
the limiting minmax equation. Expected next $u_i$ is
at most the current $u_i$ since the pair is unmarked,
also for a fixed marginal by indifference. Exit is
almost sure since the reply preserves all marked
probability floors, which alone ensure the geometric
bound. This last point applies even if $i$ replaces
a fixed but unmarked distribution. Bounded stopping
and passage to the exit give
$$
             P_i(s)-u_i(s,q)\le
                       \max_{t\notin A}(P_i(t)-u_i(t,q)).
                                                               \tag{6}
$$
It is possible that other states outside $A$ have the
same limiting gap at a lower level. To exclude this,
use exactly the same argument with
$(1+\theta)P_i-u_i$ for a fixed sufficiently small
$\theta>0$. Its limiting maximizers are precisely $A$,
by finiteness and the choice of highest level. It is
still a submartingale until exit. The modified (6)
now contradicts the strict limiting gap off $A$.

## Two derivatives

At a parameter in an open cell where $q$ is continuously
differentiable with constant supports of all residual
distributions and unmarked marginals, define
$$
        G_\sigma(\rho)=
           \sum_{\substack{(s,i)\ {\rm free,\ marked}\\
                           \sigma_{s,i}=\sigma}}
                        F_s(q)e^*_{s,i}.
$$
These expressions also define nonnegative semialgebraic
functions elsewhere. We claim on the open cells that
$$
       -\sigma\,\rho_\sigma\,
                   \partial_{\rho_\sigma}\Phi(q(\rho))
                                  \ge \lambda G_\sigma(\rho).
                                                               \tag{7}
$$

Indeed a velocity supported on best replies with sum
zero contributes zero to the derivative of $\Phi$,
by the tie condition and (2). All free unmarked changes
are of this type. In (4) the term from changing $y$
also has this property. For a pair of the differentiated
sign there remains the term $e_{s,i}-y_{s,i}$. Apply (3)
and the tie condition to each difference between a
best reply in $y$ and any action in the uniform distribution.
Averaging gives
$$
 -\sigma\,\partial_{s,i;e_{s,i}-y_{s,i}}\Phi
      \ge \lambda F_s(q)
                 (m_{s,i}-e_{s,i}\cdot H_{s,i}).
$$
Use (5) and sum. This proves (7). In particular a
variation of the other sign's *best replies* has no
effect on the derivative being calculated.

### Selecting small losses simultaneously

Take $A_0$ with $|\Phi|\le A_0$. For almost every fixed
parameter of the other sign, the line in the varying
coordinate is covered except for finitely many points
by at most $B_0$ open intervals of the above regularity,
where $B_0$ is independent of the fixed parameter.
Indeed use finite semialgebraic $C^1$ cell decomposition
of the selection and supports, with the fixed parameter
as first coordinate. Only finitely many exceptional
first coordinates can support a vertical interval
of a lower dimensional cell. Do this in both orders.

On each interval integrate (7) using measure
$d\rho_\sigma/\rho_\sigma$. The integral of $G_\sigma$
is at most $2A_0/\lambda$, first on closed subintervals
and then by increasing limits. No agreement of values
at the endpoints of different intervals is needed.
On the square
$$
                       [\exp(-2n),\exp(-n)]^2
$$
take normalized product measure in the two log coordinates.
By the line bounds the average of $G_++G_-$ is at most
$4A_0 B_0/(\lambda n)$. These integrals concern the
semialgebraic losses, so there is no issue with selections
on the boundaries. Choose parameters in these squares
with $G_++G_-\to0$ and pass to limits $q^0,u^0$.
Since $\alpha$ is positive at every start, under each
prescription from each start,
$$
        \mathbb E\sum_{\text{live steps }k}
                          \sum_i e^*_{X_k,i}\longrightarrow0. \tag{8}
$$
Here $X_k$ is the state before acting at step $k$.
The parameter choice is deterministic. It supplies
no additional signal to the game.

## Uniform implementation

Write $a_n$ for the maximum of the expectations in (8)
over starts, and take $b_n=\sqrt{a_n}+1/n$. Use the
stationary prescription until a real terminal or a
finite deadline long enough that prescribed survival
through the deadline has probability at most $1/n$
from every state. In addition, **before** taking each
live step stop if including that step would make the
sum of all $e^*$ exceed $b_n$. This is public since
the numbers depend just on the state. Declare failure
at a live stop. In the bounded experiment ignore the
current rewards and pay $P$ on failure, $r$ on arrival.

The prescribed probability of failure is at most
$1/n+a_n/b_n$ by Markov's inequality. Thus the
prescribed payment from $s$ tends to $u^0(s)$ by
boundedness. Under any behavioral replacement by $i$
the conditional expected increment of $u_i$ at a step
taken is at most $e^*_{X_k,i}$. The sum of these upper
bounds is at most $b_n$ on **every** history. Therefore
the expected stopped payment is at most
$$
              u_i(s,q)+b_n+\|u-u^0\|_\infty ,
$$
using the level bound at failure. This proves vanishing
gain in the experiments.

As in [F, forcing termination](CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md)
use L's identification and punishment on failure.
If prescribed failure probability is $p$, the unconditional
probability of failure with a wrong assignment under a
replacement is at most $2(|I|-1)\sqrt p$. On correct
assignments the uniform punishment at the observed
state caps the remaining expected average at the level
plus an arbitrarily small error for all sufficiently
long tails. For each fixed experiment take the total
horizon large compared with the deadline and the
punishment thresholds to absorb short tails and the
prefix. This proves that $u^0(s)$ is a solution at
every start. The prescriptions and thresholds combine
using the public initial state.

## Two checks

**Every player has a trap.** Take two live states $s,t$,
two players, terminal vectors $(R,-R)$ for $R=0,1$ and
constant live payments $(0,-1)$. At $s$ player 1 is the
controller and at $t$ player 2 is the controller. Use
the following table, where $s'$ denotes the other live
state and $d$ is zero at $s$ and one at $t$.

$$
 \begin{array}{c|cc}
          &\text{Pass}&\text{Block}\\ \hline
 \text{Wait}&\text{same state}&\text{same state}\\
 \text{Move}&s'& R=1-d\\
 \text{Cash}&R=d&R=d
 \end{array}
$$

The other player chooses the column. The levels are
$(0,-1)$ at both live states. These are lower bounds on all
payments. Against player 1, player 2 can Pass at $s$
and Wait at $t$, giving player 1 zero. Against player 2
use Wait at $s$ and Pass at $t$. Neither controller
has a trap containing the controlled state by Cash.
Each noncontroller has a singleton trap by Wait.
Thus one may mark just the controller at each state,
and Cash gives the deletion property. Both singletons
are end components inside the larger pair. Theorem 1
applies. For a direct check prescribe Cash and Pass
after any number of Wait steps. After a Move use the opposing
Wait policy at the new state forever. A deviating
controller then gets the same long-run payment as
from Cash. A column change against Cash has no effect.

**Why two scales help.** Keep the same rewards and
controllers but give the controller only Cash and Move
to the other state, with no column influence. Both
players now have no trap. For example at $s$ Cash
precludes a trap for player 1, and at $t$ Move by
the other player goes to $s$ while Cash there gives
player 1 one. The levels are still $(0,-1)$ since
player 2 can always Move at $t$ and player 1 can
always Move at $s$.

Mark only the controllers. Give each controller the
minimum Cash probability $p=\rho/2$ and otherwise
Move, using a **common** floor parameter. The probabilities
of terminal $R=1$ are $(1-p)/(2-p)$ at $s$ and $1/(2-p)$
at $t$, by conditioning on one step. Thus both controllers
strictly prefer Move and these are exact constrained
comparisons. At either state the controller's one-step
loss is $p/(2-p)$, and expected duration is $1/p$.
The sum of expected losses is $1/(2-p)$, bounded away
from zero. Indeed player 1 can refuse Cash and secure
$R=1$ almost surely against that stationary opponent.
This example concerns the common-floor prescription,
without any monitoring or punishment. It illustrates
the cancellation that (7) separates.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The tables can use identical menus across states by
letting duplicate actions stand for the same move,
with the controller's two actions distinct in the
common-floor calculation. All arguments use the public
history in the actual game.

**Next question.** When the deletion test fails, can
the remaining live set support its own equilibrium?
At a surviving state some opponents can prevent the
players marked there from leaving it. These opponents
need not be the products holding the individual traps.
