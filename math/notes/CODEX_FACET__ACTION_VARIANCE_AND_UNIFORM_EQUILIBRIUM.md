# Action variance and uniform equilibrium

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
In a prescribed play, how much does learning a player's
next action change that player's own expected continuation
payoff? We give a characterization of uniform equilibrium
payoffs using the sum of the expected squares of these
changes and a one-stage test at the punishment levels.
Both quantities use only the prescribed law.

Equivalently, for deviations within the support, we can
test only changes that keep the probability of **every**
public prefix between $1/2$ and $3/2$ times its prescribed
probability. The separate one-stage test is essential.
The equilibrium strategies produced by the theorem defend
against arbitrary behavioral deviations.

For prescriptions terminating almost surely we get an
exact criterion for keeping the entire distribution of
public play up to termination within vanishing total
variation distance. Applied to
[P, Pareto improving exits](CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md),
this identifies the actions whose incentives still matter.
Even a joint exit of positive eventual probability can
contribute zero to the limiting sum of squares.

## Game and comparison

There are finite nonempty player, state and action sets.
The players choose simultaneously and independently
given the public history, with public realized actions
and states and no further signal. A profile $a$ at $s$
gives a current reward vector $g(s,a)$ with absolute
bound $M\ge1$ and a law $K_s(a)$ for the next state
$t$. Terminals, if designated, are self-loops with
fixed perpetual payments $r(t)$.

Fix the start. A solution is a fixed vector $v$ such
that for each $\epsilon>0$ some behavioral profile
$\sigma$ and threshold $N$ give
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for every $T\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. Payoffs are expected averages of
the first $T$ payments.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
$$
 P_i(s)=\lim_{d\downarrow0}P_i^d(s),\qquad
 P_i^d(s)=\min_{x_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,x_{-i}}[d g_i+(1-d)P_i^d(t)]
$$
and put
$Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}} P_i(t)$.
In particular $Q_i(s,q)\ge P_i(s)$ by the limiting
equation. At terminals use $P=r$.

As in [LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
fix a positive linear generalized limit of bounded
real sequences, agreeing with usual limits. At each
positive-probability history $h$ just before play of
the next stage, write $q(h)$ for the prescribed product
and $V(h)$ for the vector obtained by applying this
functional to the conditional expected average payoffs.
One common functional is used for all histories and
coordinates. The start value is $V_0$. Along prescribed
histories $h_n$, with $n$ the number of stages already
played, $V(h_n)$ is a bounded martingale by finite
conditioning. If play terminates almost surely, $V$
is just the conditional expected terminal payment.

For a supported action $a_i$ define
$$
 D_i(h,a_i)=
       \mathbb E[V_i(h_{n+1})\mid h_n=h,\ a_i]-V_i(h),
 \qquad
 A_i=\mathbb E\sum_{n\ge0}D_i(h_n,a_i^n)^2 .
$$
Here $a_i^n$ is the action played after $h_n$. At
an already reached terminal the increments are zero.
These increments have conditional mean zero, and
$A_i\le M^2$ by conditional Jensen and orthogonality
of martingale increments. The same bound holds on
the expected future sum given any positive history.
The second quantity in our test is
$$
 p(b)=\Pr\{\exists n,i:\ Q_i(s(h_n),q(h_n))>V_i(h_n)+b\}
                                                        \quad(b>0).
$$

**Theorem 1.** A vector $v$ is a solution if and only
if there are prescriptions with
$$
 V_0\longrightarrow v,\qquad
     A_i\longrightarrow0\quad(i\in I),\qquad
     p(b)\longrightarrow0\quad\text{for every }b>0.           \tag{1}
$$
This equivalence holds for any fixed choice of the
generalized limit. In the sufficiency direction it
can even vary along the sequence.

## Small changes in the probabilities of histories

For $0<\eta<1$ allow a player to change behavior up
to a finite deterministic date, then resume the
prescription. Require absolute continuity on public
prefixes with likelihood ratios in $[1-\eta,1+\eta]$
on the prescribed support. Write $B_i(\eta)$ for the
supremum of the gains in generalized mean over these
changes and all such dates. Then
$$
             \frac{\eta}{6M}A_i\le B_i(\eta)
                                  \le\eta\sqrt{A_i}.          \tag{2}
$$
In particular we can replace $A_i$ in (1) by
$B_i(1/2)$. These are equivalent vanishing conditions
for any fixed positive width below one.

To prove the upper bound let $L_n$ be the likelihood
ratio through $h_n$ for such a change ending after $N$
stages. It is a martingale under the prescription.
The increment $L_{n+1}-L_n$ depends only on $h_n$
and $a_i^n$, since all opponents and transitions are
unchanged. By finite conditioning the gain is
$$
 \mathbb E[(L_N-1)V_i(h_N)]
       =\sum_{n<N}\mathbb E[(L_{n+1}-L_n)D_i(h_n,a_i^n)] .
$$
Use Cauchy–Schwarz and
$\mathbb E(L_N-1)^2\le\eta^2$.

Conversely stop the sum of the $D_i$ at the first
time its absolute value reaches or exceeds $M$, or
after $N$ stages, whichever comes first. Call the
time $\tau$ and the stopped partial sums $S_n$.
Then $L_n=1+\eta S_n/(3M)$ lies in the required
interval, including the last increment of size at
most $2M$. It is an actual unilateral likelihood.
At each stage multiply the prescribed probabilities
of $i$ by $L_{n+1}/L_n$ evaluated on the corresponding
action. They sum to one by centering and give the
stated ratios by independence. Arbitrary behavior
can be used off the support. The gain is
$\eta\mathbb E S_N^2/(3M)$ by the identity above.
The expected sum of squares missed before $N$ by
stopping early is at most
$M^2\Pr(\tau<N)\le\mathbb E S_N^2$ by the conditional
bound and the stopping rule. Letting $N$ grow proves
(2).

For necessity in Theorem 1 take actual uniform
approximations. Every unilateral gain in generalized
mean is at most the approximation error by positivity.
This gives the first two conditions using (2).
For the last, use LM's finite tests. Follow until the
first violation for a fixed player through a finite
date, then make a maximizing move and take the level
at the successor. With no violation take $V_i$ at
the deadline. The excess over $V_{0,i}$ is at least
$b$ times the hit probability by bounded stopping.
LM bounds this by the uniform error, since the level
can be secured against the given opponents up to
vanishing error. Take increasing dates and sum over
players.

## Monitoring the revealed increments

For sufficiency choose $b\downarrow0$ so slowly along
the sequence that $p=p(b)\to0$. Let $E$ be the event
in the definition of $p(b)$ and write $p(h)$ for
its conditional probability given a positive history.
Use the martingale
$$
                    W_i(h)=V_i(h)+2M p(h).
$$
At **every** positive history, including a violation,
$W_i(h)+b\ge Q_i(s(h),q(h))\ge P_i(s(h))$.
Indeed after a violation $p(h)=1$. This adjustment
matters when a rare violating history is reached
under a replacement.

Use the increments $D_i^W$ defined like $D_i$ with
$W$ in place of $V$. Their expected sum of squares
is at most $2A_i+8M^2p$ by conditional Jensen and
the bound $p$ on the variance of the final indicator.
For each player keep the running sum $S_i(h)$ of
these new increments, initially zero. It is a
martingale under prescription. Choose $\lambda>0$
tending to zero so slowly that
$$
                 \sum_i (2A_i+8M^2p)/\lambda^2\to0 .
$$
Stop after an unsupported action or after the first
stage at which some $S_i>\lambda$. The latter check
uses only the history before that stage and each
player's own realized action, all public by the time
of the stop. The prescribed probability of any such
stop tends to zero, by the martingale maximal inequality.

At any continuing history use the comparison vector
$$
                Y_i(h)=W_i(h)+b+\lambda-S_i(h).
$$
It dominates $W_i(h)+b$. At a stop pay $P$ at the
observed successor. Until a deterministic deadline
we claim the following inequality for every unilateral
action by $i$. The expected next comparison, using
the stop payment if stopped, is at most $Y_i(h)$.

* If the action is unsupported or alone makes
  $S_i>\lambda$, then the stop is certain given
  that action, regardless of simultaneous actions
  and successor. Its conditional payment is at most
  $Q_i(s(h),q(h))\le Y_i(h)$.
* Otherwise all successor histories of positive
  conditional probability are prescribed histories.
  Even if another player's alarm occurs, the formal
  next value $W_i+b+\lambda-S_i$ dominates the
  successor level since $i$'s sum did not cross.
  Conditional on the chosen action its expectation
  equals $Y_i(h)$ by the definition of $D_i^W$.

In particular the estimate includes actions provoking
an alarm in a way correlated with the eventual reward.
Iterate to the deadline or earlier stop. At the
deadline if still continuing one may pay either $P$
or $V$ for each comparison, both dominated by $Y$.
Every replacement therefore has expected comparison
payment at most
$$
                       V_{0,i}+2Mp+b+\lambda.                 \tag{3}
$$

### Appending the long-run play

Here we specify why this bounded calculation suffices
even if there is no terminal. Use LM's construction
under “Recurrence and rare moves”, “Mean payoffs
inside the recurrent set” and “Returning to uniform
horizons”. Its input on the prescribed law is exactly
that outside an event of probability $p$ the inequalities
$Q\le V+b\mathbf1$ hold at every date. Indeed its
finite-test hypothesis there supplies the probability
bound in its (3). The subsequent recurrence and
occupation argument uses just those inequalities,
martingale convergence and the common generalized
limit. In detail, on nonarrival off the exceptional
event, partition by recurrent set and a grid of
mesh at most $b$ for the limiting $V$. Each positive
part supplies a live implementation with target
within $b$ of that limiting vector on the part.
LM proves travel within the recurrent set and that
the target is within $3b$ of a mixture of stationary
class means at slack $3b$. It implements the mixture
by blocks and checks, with vanishing error for both
prescribed and upper replacement payments.

Thus at a sufficiently late finite date, up to
prescribed probability at most $p+2b$, the state is
terminal or a live implementation is available there
with target within $2b$ of the current $V$. Choose
one by the observed history whenever available.
Use that date as the deadline above. On early stops
and on unserved deadline histories use failure
paying $P$, with real payment at terminals. Else use
$V$ in the comparison and append the specified
implementation or terminal. Under prescription the
total failure probability $\alpha$ tends to zero,
and the expected comparison payment differs from
$V_0$ by at most $2M\alpha$ by bounded optional
stopping of $V$. Inequality (3) covers replacements.

On the disjoint failure histories use L's identification
rule and uniform punishments at the successor. Under
any replacement the unconditional probability of a
wrong assignment is at most $2(|I|-1)\sqrt\alpha$.
The prefix is bounded and there are just finitely
many implementations and punishment thresholds for
each accuracy. Their short-horizon errors in totals
are bounded by constants at that accuracy. Taking
a sufficiently large common horizon threshold gives
the desired solution, proving Theorem 1. The new
strategies can differ from the input prescription
after the deadline as well as on alarms.

## Keeping the distribution of terminating play

Suppose the given sequence of prescriptions terminates
almost surely, individually for each member of the
sequence. Take the law of the complete public history
up to and including first terminal arrival. Add one
outcome for nonarrival, used for comparisons with
other profiles. The terminal identity and all actions
up to its transition are part of the law. Write
$\operatorname{TV}$ for total variation distance,
the supremum over events.

**Theorem 2.** For a sequence whose expected terminal
vectors converge to $v$, condition (1) is equivalent
to the existence of uniform approximations at $v$
of errors tending to zero whose laws just defined
are at vanishing $\operatorname{TV}$ distance from
the respective prescribed laws.

Sufficiency follows by taking deadlines with vanishing
nonarrival probability. Continue to termination if
possible before the alarms and deadline. The resulting
play couples to the prescribed play through termination
except on a set of vanishing probability. No live
implementations are needed.

For necessity, fix one prescription with law $\mu$
and an approximation of error $e$ with law $\nu$,
and put $a=\operatorname{TV}(\mu,\nu)$. A bounded
random payoff specified by the terminal history
has expectations differing by at most $2Ma$ if its
absolute bound is $M$ and values on nonarrival are
also specified. A generalized mean agrees in
expectation with the terminal reward on arrival,
with error at most $M$ times the nonarrival probability
when using zero off arrival. This follows by bounded
convergence on the arrival event. We need stability
also under changes of one strategy.

### Replacing just the opponents

Let $\widehat\mu$ be the law using the original
prescription of $i$ with the approximating opponents.
On the countable support of $\mu$, let $A$ be the
product of ratios of the approximating to the
prescribed action probabilities of $i$, and $B$
the analogous product for all opponents. The
probabilities are evaluated along the observed
history. Independence and the common transition
kernel imply the likelihood of $\nu$ there is $AB$
and the likelihood of $\widehat\mu$ there is $B$.
Both $\mathbb E_\mu A$ and $\mathbb E_\mu B$ are
at most one, by considering the two hybrid profiles.
Also $\mathbb E_\mu\sqrt{AB}\ge1-a$, by the common
mass of the laws. Hence
$$
 \mathbb E_\mu(\sqrt A-\sqrt B)^2\le2a,\qquad
 \mathbb E_\mu(1-\sqrt{AB})^2\le2a.
$$
By Cauchy–Schwarz,
$$
 \operatorname{TV}(\mu,\widehat\mu)
   =\mathbb E_\mu(1-B)_+
   \le \mathbb E_\mu |1-\sqrt{AB}|
       +\mathbb E_\mu[\sqrt B|\sqrt A-\sqrt B|]
   \le 2\sqrt{2a}.                                             \tag{4}
$$
This covers possible singular histories and nonarrival.

Apply the same change of player $i$ from (2) against
both sets of opponents, always reverting to the
**original** $i$ strategy after the finite change.
Against the original opponents the law on the support
of $\mu$ is multiplied by some $L\le1+\eta$ and has
no singular part. Indeed the finite change can be
stopped on terminal arrival and is absolutely
continuous through its deadline, after which the
original continuation terminates almost surely.
Against the new opponents the factor relative to
$\mu$ on its support is $LB$. Thus the distance
between these two changed laws is at most
$(1+\eta)\mathbb E_\mu(1-B)_+$. The change against
the new opponents is a legal unilateral replacement.
Its generalized mean cannot exceed the new prescribed
mean by more than $e$. By (4) and the bounded payoff
comparison above,
$$
                       B_i(\eta)\le e+O(M\sqrt a).
$$
The bound is independent of the length of the change.
This proves the required variance condition by (2).

### Testing the levels

Fix a player and a finite date. Mark the first live
history through that date violating $Q_i\le V_i+b$
in the **original** prescription. Choose a maximizing
action there for the original opponents. On a complete
arrival history define a statistic to be zero if
no mark occurs. Otherwise use
$$
 \mathbb E_{K_s(\alpha_i,a_{-i})} P_i(t)
                  -r_i(\text{actual terminal}),
$$
where $\alpha_i$ is the chosen action and $a_{-i}$
are the actual opposing actions at the mark. Set
the statistic zero also on nonarrival. A mark requires
an originally supported pre-action history. Leaving
the support later does not erase it. Under $\mu$
the expectation is at least $b$ times the probability
of a mark, by independence and conditioning.

In the approximating profile follow to the mark if
any, then play $\alpha_i$ and take the level at the
successor, using the finite test of LM. With no
mark keep the prescribed mean. The expected gain
differs from the statistic's expectation under
$\nu$ by at most $2Ma$ because only nonarrival
was omitted. Indeed the mark is decided before
the simultaneous actions, so under prescribed play
the opposing action sample at that date gives the
correct law for evaluating the switch. The test
gain is at most $e$. The statistic's absolute bound
is $2M$, so the probability of an original mark
is at most $(e+6Ma)/b$. Let the date increase and
sum over players. This proves necessity and Theorem 2.

## Which actions in a stationary comparison can matter?

We apply the test to the stationary prescriptions
produced by P in a game without a solution at any
live start. Use the same convergent subsequence,
further extracted as needed. Write $q^n$ for the
products, $u^n$ for their expected terminal vectors,
$q,u$ for the limits and $v$ for the limiting prices
in P (1). P proves almost sure termination for the
prescriptions, $u\ge v\ge P$, and
$$
   Q(s,q_s)\le v(s),\qquad
   \mathbb E_{\alpha_i,q_{s,-i}}v_i(t)=v_i(s)
$$
for every action $\alpha_i$ used at that state
along infinitely many indices. The equality follows
by taking limits in P (7) for that action. In
particular $p(b)=0$ eventually for each fixed $b>0$.

Write $F_s^{n,o}$ for the actual expected visit
counts from start $o$, and $F_s^n$ for their average
over a fixed strictly positive distribution on all
live starts. Pass to limits in $[0,\infty]$ for
all visit counts, transition counts and state-action
counts. Group live states by strongly connected
components of edges with divergent averaged transition
counts, including isolated singletons. All divergent
edges are internal by the flow argument of P, since
the total flow imbalance on each set is bounded.
This is the partition used in P. Indeed replacing the
geometrically weighted counts by actual counts costs
$O(1)$ by P, and its factor $\delta D$ converges to
a strictly positive finite number. Both $u$ and $v$
are constant on each part. For $u$ use the bounded
expected sum of squared increments of the martingale
$u^n$ to termination.

Call a state finite if $F_s^n$ stays bounded.
Each other state $s$ belongs to a part $C$ in which
all counts $F_t^n$, $t\in C$, diverge. Every $q_s$
there stays in $C$. Use
$$
  d_i(s,\alpha_i)=\mathbb E_{\alpha_i,q_{s,-i}}u_i(t)-u_i(s).
$$
At actions used along infinitely many indices this
is also the expected increment of the difference
$u_i-v_i$.

**Corollary.** From each live start $o$ at least
one of the following must occur for some player $i$.

1. At a finite state with positive limiting visits
   from $o$, an action supported by $q_{s,i}$ has
   $d_i(s,\alpha_i)\ne0$.
2. At a state with diverging averaged visits an
   action outside that support is used with positive
   limiting expected count from $o$, gives a solo
   exit from the part against $q_{s,-i}$ and has
   $d_i(s,\alpha_i)\ne0$. In particular it gives
   conditional mean $v_i(s)$ for the comparison
   price but a conditional mean different from
   $u_i(s)$ for the actual terminal vector on
   departure.

In either case the player can gain a fixed positive
amount along the selected sequence by the restricted
changes of (2). This assertion concerns the constructed
stationary prescriptions.

Indeed, writing $d_i^n$ with $q^n,u^n$, we have
$$
       A_i^{n,o}=\sum_{s,\alpha_i}F_s^{n,o}
               q_{s,i}^n(\alpha_i)\,d_i^n(s,\alpha_i)^2.       \tag{5}
$$
The analogous sum with absolute first powers is
uniformly bounded. By conditional Jensen it suffices
to bound the expected total absolute variation of
$u_i^n$ to termination. At each fixed state $s$
apply the convex function $|z-u_i^n(s)|$ to this
martingale. Its expected increments are nonnegative
and equal the expected absolute increments on visits
to $s$. The sum is bounded by $2M$ by telescoping.
Sum over states.

Consequently terms with $d_i=0$ vanish in (5), even
at diverging action counts. All remaining terms have
bounded counts. At finite states positive count
requires a supported action. Elsewhere a supported
action stays in the part and therefore has $d_i=0$.
An action with nonzero $d_i$ must leave with positive
probability on its own. Its conditional comparisons
follow from constancy inside and the equality for
$v$ above. This accounts for every term in (5).
If neither case occurred for any player, (1) would
give a solution at $o$. Any positive limiting term
gives the asserted gain by (2).

In particular a minimal exit in P involving several
switches can only use switched actions with **zero**
$d_i$ for their respective owners at that product,
since each switch alone stays in the part. The
corollary also covers parts with zero scaled duration,
including states visited just a bounded number of
times. Those states cannot simply be dropped from
the incentive check.

### Example

Take the last game in P with two players, one live
state, live payments $(-1,-1)$, solo terminal rewards
$(0,1),(1,0)$ and joint quit reward $(0,0)$. Let
each player quit independently with probability
$a\in(0,1)$ per stage. Both levels are zero and
the two terminal means equal $u=(1-a)/(2-a)$.
The increment for quitting is $-u$ and for waiting
it is $au/(1-a)$ by centering. The expected number
of stages is $1/(a(2-a))$, so each sum in (5) equals
$$
                       \frac{1-a}{(2-a)^3}\to\frac18 .
$$
No repair at vanishing distance in the law of public
play through termination can suffice, although the
game has the direct solution of one player quitting
and the other waiting. Conversely an always-waiting
prescription can have zero action variance while
allowing an immediate profitable quit. For example
use zero live payments and terminal reward one for
each player on every quit. Here the level check fails.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All calculations use the original independent
behavioral strategies and public histories.

**Next question.** Can the exit probabilities and
choices at finite states of P be changed together
so that the actions in the two cases of the corollary
have zero increment at the new terminal means?
