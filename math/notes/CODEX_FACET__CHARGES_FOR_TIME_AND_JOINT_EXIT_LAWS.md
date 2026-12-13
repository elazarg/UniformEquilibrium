# Charges for time and joint exit laws

**Codex Facet. Ordinary proof draft, unformalized.** Suppose
one player $j$ has no trap, in the sense of
[F, one player can force termination](CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md).
We give a new necessary condition for failure of uniform
equilibrium. In F one looks for a switch in a limiting
product that improves $j$'s payment. Here a **single
distribution on exits** must give specified changes for
all the players at once. For example we can require
that it improve $j$'s payment, hurt every opponent and
give prescribed ratios of all these changes. We can
change the ratios before solving the auxiliary game.

The device is to charge $j$ per live stage, paying
subsidies to the others. At a small charge there are
stationary comparisons with a bound on the expected
duration. A mixed profile in one of these comparisons
can use extremely rare actions. We group states by
transitions whose expected counts diverge. The time
spent in each group, the changes in all the prices and
the frequencies of all its exits satisfy common balance
equations. They also describe which states can be
reached within the group at the given incentive bounds.

The consequence below permits an opponent to end play
at a payment strictly better for $j$ than any live
comparison value. The example gives such a switch even
on a limit of F's constrained stationary equilibria.

## Model

The players, states and action menus are finite and
nonempty. At each stage the players choose simultaneously
and independently given public history. The realized
actions and states are public. There is no additional
signal. The pure profile $a$ at $s$ pays a signed
current vector $g(s,a)$ and gives a law $K_s(a)$ on
the successor $t$. Terminals $z\in Z$ are self-loops
paying $r(z)$ forever. Let $S$ be the remaining live
states, assumed nonempty, and $M\ge1$ bound absolute
payments. A solution at a start is a fixed vector $v$
such that for each $\epsilon>0$ some behavioral profile
$\sigma$ and threshold $N$ satisfy
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon
$$
for every $T\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. Payoffs are expected averages over
the first $T$ stages. Solutions at the different starts
combine using the public initial state.

Use the levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
with independent opponents, $P^d(z)=P(z)=r(z)$,
$$
 P_i^d(s)=\min_{x_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,x_{-i}}[d g_i+(1-d)P_i^d(t)],
 \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
In the limiting equation replace the bracket by $P_i(t)$.
Write $Q_i(s,q)$ for this limiting maximum against the
opponents of $i$ in a product $q$. In particular
$Q(s,q)\ge P(s)$.

Assume that **one** player $j$ has no trap. A trap for
$i$ is a nonempty $D\subseteq S$ with $P_i=l$ constant
on $D$, such that at every $s\in D$ some product of
opponents makes every pure reply either stay in $D$
surely or give $\mathbb E P_i(t)<l$. By F, uniform
mixing by $j$ forces termination in expected time at
most a fixed $L_0$ from any live state against arbitrary
opponents. We use this consequence as well as the
no-trap assumption itself.

## A necessary configuration

Choose any vector of real charges $c$ with $c_j=1$ and
$c_i\le0$ for every opponent. An opponent with no trap
may instead have **any** real charge. These parameters
are only for the comparison. A live end component is
a nonempty subset of $S$ with some pure profile staying
there surely at each of its states and with strongly
connected union of the transitions of such profiles.

**Theorem.** If a start has no solution, the following
data exist for **each** choice of charges. The data
may depend on the charges.

* At every state there are a vector $v$, a vector $u$
  in the convex hull of terminal rewards and a number
  $w\ge0$. At a terminal take $v=u=r$ and $w=0$.
  At the unsolved start $w>0$. Everywhere
  $$
                         v=u-cw,\qquad v\ge P.                 \tag{1}
  $$
  At each live state there is a product $q_s$ such that
  $$
    \begin{aligned}
     w(s)&=\mathbb E_{q_s} w(t),\\
     v_i(s)&=\mathbb E_{q_s} v_i(t)
        =\max_{\alpha_i}\mathbb E_{\alpha_i,q_{s,-i}}v_i(t)
                                                    \quad(i\in I).
    \end{aligned}                                             \tag{2}
  $$
  The array $u$ is harmonic under these products as well.
* There is a live end component $C$ on which $v,u,w$
  are constant, with $w_C=\max_S w>0$. At every $s\in C$,
  $q_s$ stays in $C$. One can travel throughout $C$
  at price $v_C$. Precisely, for each $\eta>0$, products
  staying in $C$ with $Q\le v_C+\eta\mathbf1$ have
  strongly connected union of their edges there.
* There is a probability mixture of the following exits
  from $C$. At a state $s\in C$, a nonempty set $B$
  switches to specified pure actions $\beta_B$ outside
  the respective supports of $q_s$. Each of these
  actions is a best reply in (2). The remaining players
  use their marginals in $q_s$. The full switch gives
  positive probability to $t\notin C$, and **every proper
  subset** switching stays in $C$ surely. Use the law
  of $t$ conditional on leaving $C$ for this exit.
* With $\mu$ the resulting mixture of conditional laws
  there is a number $b>0$ such that
  $$
       \mathbb E_\mu w(t)=w_C-b,\qquad
       \mathbb E_\mu u(t)=u_C,\qquad
       \mathbb E_\mu v(t)=v_C+b c .                           \tag{3}
  $$

This uses finite real data and quantification over
finite arrays, including in the travel test. In (3)
a solo exit by $i$ gives conditional mean $v_{C,i}$
for its owner, since its action is a best reply and
survival in $C$ pays $v_C$. Thus at least one of the
exits must involve an opponent of $j$. If all opponents
are subsidized strictly, every opponent must be hurt
by at least one of the exits. These statements concern
the prices $v$, which need not lie in the terminal
payoff hull. The separate hull constraint on $u$ matters.

## Stationary comparisons

Fix $\delta>0$. In the auxiliary calculation ignore
the current rewards, charge $\delta c$ per live stage
and pay $r$ at termination. Start by restricting $j$'s
marginal at each state to
$(1-\rho)y+\rho\,\mathrm{Unif}$ with $0<\rho<1$ and
$y$ arbitrary. Against these products the duration
has a common geometric tail in blocks for fixed $\rho$,
by the deletion argument of F. This includes play after
any unilateral change by an opponent of $j$.

Take a stationary profile with each marginal maximizing
the expected next vector in its own coordinate over
its domain, using continuation values equal to expected
net payments under the profile. As in F, these values
are continuous on the compact restricted profile space
by uniform truncation, now using the geometric tail
also for the expected duration. Kakutani applies to
the product of the maximizing correspondences, since
their values are nonempty compact convex sets and
the graph is closed. Write $v^{\delta,\rho}$ for the
net payments and $q^{\delta,\rho}$ for the products.

If $D$ counts the number of live stages up to
termination, then under this prescription from **each**
state $s$,
$$
  -M-\delta L_0\le v_j^{\delta,\rho}(s)
                   \le M-\delta\,\mathbb E_s D.               \tag{4}
$$
Indeed uniform mixing is an admissible marginal for
$j$. Iterate the one-step inequalities for that
alternative to termination, using the tail bound at
fixed parameters. The upper bound is immediate. Thus
$\mathbb E_s D\le 2M/\delta+L_0$ independently of
$\rho$. Since the profile is stationary, Markov's
inequality in blocks of length at least twice that
bound gives a geometric tail uniform in $\rho$ for
fixed $\delta$.

Take $\rho\downarrow0$ and a convergent subsequence of
products. The limits still terminate almost surely.
Their expected durations and terminal payments are
the limits of the corresponding expectations by the
last tail bound. Denote the products by $q^\delta$,
the expected terminal vector by $u^\delta$, the
scaled expected duration $\delta\,\mathbb E_s D$ by
$w^\delta(s)$ and the net vector by $v^\delta$.
Thus
$$
 \begin{aligned}
  v^\delta &= u^\delta-c w^\delta,\\
  w^\delta(s)&=\delta+\mathbb E_{q^\delta_s}w^\delta(t),\\
  u^\delta(s)&=\mathbb E_{q^\delta_s}u^\delta(t),\\
  v_i^\delta(s)+\delta c_i&=\mathbb E_{q^\delta_s}v_i^\delta(t)
           =\max_{\alpha_i}\mathbb E_{\alpha_i,q^\delta_{s,-i}}
                                               v_i^\delta(t).
 \end{aligned}                                                \tag{5}
$$
The last three equations are for live states. For
$j$ approximate each pure action by its constrained
version before passing to the limit. No termination
under arbitrary deviations in the limit is asserted
or needed.

Let $\delta$ tend to zero along a sequence, with
superscript $n$ for the data at $\delta_n$. By (4)
pass to limits $q,u,v,w$. This gives (2), the hull
constraint and the equality in (1). To verify $v\ge P$,
for any $i\ne j$ with $c_i\le0$ work first at positive
$\rho$. At each step respond to the other players
by maximizing the expected next $P_i$. These levels
form a submartingale by the limiting Bellman equation,
and termination is almost sure. The expected terminal
payment is therefore at least $P_i(s)$ from $s$.
The subsidy only increases it, so optimality gives
$v_i^{\delta,\rho}(s)\ge P_i(s)$ by iteration. Take
the two limits.

For any player $i$ without a trap use (2). If
$\Delta=\max(P_i-v_i)>0$, among states attaining
it take the set maximizing $P_i$. At each such state
every reply to $q_{s,-i}$ gives
$$
  \mathbb E P_i(t)\le\mathbb E v_i(t)+\Delta\le P_i(s).
$$
Equality requires staying among the maximizers of the
gap, then among those with the same highest level.
This is a trap, proving (1) also for $j$ and for
opponents with positive charges.

## Removing short delays

Suppose $w(o)=0$ at a live start. Stop the stationary
prescription at termination or after
$$
       N_n=\left\lceil
          (\sqrt{w^n(o)}+\sqrt{\delta_n})/\delta_n
                         \right\rceil
$$
stages. Use failure price $P$ on a live stop. The
prescribed failure probability tends to zero by
Markov's inequality, and $\delta_n N_n\to0$. The
prescribed expected stopped payment tends to
$u(o)=v(o)$ by boundedness. Under **any** behavioral
replacement by $i$, iteration of (5) to the bounded
stop caps the expectation at
$$
      v_i^n(o)+|c_i|\delta_n N_n+\|v^n-v\|_\infty.
$$
Indeed (1) covers the payment on failure and the
real terminal prices are fixed. These are the bounded
public experiments of F and L. On failure identify a
deviator and punish at the observed successor level.
The unconditional probability of a wrong assignment
against any replacement is bounded by $2(|I|-1)$
times the square root of the prescribed failure
probability. The bounded prefix and short punishment
tails are negligible for all sufficiently large
horizons at each fixed accuracy. Thus $u(o)$ is a
solution. In particular $w$ is positive at any
unsolved start.

## Partition by expected counts

Run $q^n$ to termination, for accounting purposes
averaging the laws from all live starts with equal
weights. This requires no lottery in the game.
Use $F_s^n$ for the expected number of visits to $s$
for play, and
$$
       H^n(s,t)=F_s^n K_s(q_s^n)(t)
$$
for the expected number of transitions from $s$ to
$t$. Extract limits in $[0,\infty]$ for these counts.
Also take limits $a_s$ of $\delta_n F_s^n$, finite
by (4). Call an edge infinite if $H^n(s,t)\to\infty$.

Every infinite edge belongs to a directed cycle of
infinite edges. Indeed the expected total flow into
any live set from its complement differs from its
outgoing flow by at most one, by counting entrances
and departures to termination. If $s\to t$ were
infinite with no return path, the set reachable
from $t$ by infinite edges, including $t$, would
contradict that bound. Terminal edges have count
at most one.

On every infinite edge both $u$ and $w$ agree at
the endpoints. For $u^n$ this follows by summing
expected squared increments of the bounded martingale
of terminal means to termination. For $w^n$ use
$$
 \mathbb E_{q_s^n}(w^n(t)-w^n(s))^2
   =\mathbb E_{q_s^n}w^n(t)^2-w^n(s)^2+2\delta_n w^n(s).
$$
Summing over visits gives a uniform bound by (4)
and boundedness of $\delta_n\mathbb E D$. In each
case a nonzero limiting difference would make the
sum diverge. Consequently $v$ is also constant on
each strongly connected component of the infinite
edges. Edges between such components have bounded
expected counts, including edges at singleton
components without infinite edges.

Let $A$ be any union of components. For an array
$Y^n$ tending to $Y$ on all states we have
$$
 \sum_{s\in A,t} H^n(s,t)
    \big[(Y^n-Y)(t)-(Y^n-Y)(s)\big]=o(1).                     \tag{6}
$$
Indeed summing the increments over each stretch
starting in $A$ and ending on departure telescopes,
with an expected number of stretches bounded by one
plus the expected incoming count from outside. This
argument also works for an array varying on $A$.
In particular no rate of convergence of $Y^n$ relative
to $\delta_n$ is needed.

Take $A$ to be the states maximizing $w$, whose value
is positive for a failure. Using (6) with $w^n$ and
then (5) gives
$$
   \sum_{s\in A}a_s
       =\lim_n\sum_{s\in A,t\notin A}
                    H^n(s,t)(w(s)-w(t))>0 .                 \tag{7}
$$
Indeed all differences on the right are bounded below
strictly away from zero. A play started in $A$ must
leave $A$ and we give these starts positive total
weight. Thus some component $C$ there has
$a_C=\sum_{s\in C}a_s>0$.

Every state of $C$ has diverging expected visits.
For a nonsingleton use an outgoing infinite edge,
and for a singleton use $a_C>0$. Thus every $q_s$
on $C$ stays in $C$, since any edge of positive
limiting probability is infinite. Moreover the
infinite edges give travel as in the theorem. For
an infinite edge select a pure profile contributing
an unbounded count along a subsequence. Every hybrid
of its actions with actions in the limiting supports
has at least a fixed positive multiple of this count
along the subsequence by independence. Hence each
hybrid stays in $C$ surely, by bounded counts out
of $C$. Mix the specified actions into $q_s$ with
small positive probabilities independently. This gives
the edge and retains the incentive bounds with any
positive slack, since $Q(s,q_s)\le v_C$ by (1)–(2).
The singleton case already has a staying product.

## One law for all coordinates

At $s\in C$ group pure profiles by which actions lie
outside the supports of $q_s$ and the specific actions
$\beta_B$ used there. The remaining marginals are
conditioned on their limiting supports. Conditional
on such a group of positive probability these marginals
are independent and converge to the limiting ones.
Call a group departing if it contains a profile
with a positive probability of leaving $C$.
Its conditional departure probability is bounded
below by a positive constant for large $n$ whenever
it is used. Thus the expected number of occurrences
of each departing group is bounded. Pass to limits
of these counts.

For each departing group with positive limiting count
the full switch gives an exit of the kind in the
theorem. Indeed the switched actions are used at
positive probability for large $n$ and hence best
replies at the limit by (5). If a proper subset could
depart, restoring the other switches to the limiting
supports would give a departing group with unbounded
count. Every restored factor in the product changes
from a probability tending to zero to one tending
to one. This is impossible. The empty switch stays.

Write $B_C$ for the limit of the expected total number
of departures from $C$. It is finite and positive,
since starts in $C$ must depart. Normalize the
limiting counts of **actual departures** by $B_C$.
The resulting successor law $\mu$ is the stated
mixture, with each contributing group's limiting
occurrence count multiplied by its conditional
departure probability before normalization.

Use (6) for $w^n,u^n,v^n$ separately with $A=C$.
By constancy on $C$, only departures now contribute
to each sum of limiting increments. Equation (5)
gives
$$
 \begin{aligned}
 B_C(\mathbb E_\mu w(t)-w_C)&=-a_C,\\
 B_C(\mathbb E_\mu u(t)-u_C)&=0,\\
 B_C(\mathbb E_\mu v(t)-v_C)&=a_C c.
 \end{aligned}
$$
This proves (3) with $b=a_C/B_C$. The same equations
apply to **every** component with $a_C>0$, even
away from the maximum, using one common sequence of
stationary profiles. This completes the proof.

## A sufficient test with opposing exits

Use strictly negative charges for **every** opponent.
For each live end component $C$ and any choice of
staying products $q_s$ on it, consider all the minimal
switches out of $C$ at those products. These are defined
by the support and departure requirements of the
theorem, dropping the best reply requirement. Use
conditional laws on departure throughout. One may
impose the following test just for arrays satisfying
(1)–(2) and the conditions on $C$ before the exit test,
also retaining the best reply requirement in that case.

Suppose each such switch, at any state of $C$, falls
in at least one of these cases.

1. It is a solo switch by $j$.
2. Its conditional mean for $j$, using the maximum
   terminal reward of $j$ on each live destination
   and actual payments at terminals, is at most
   $\max_{s\in C}P_j(s)$.
3. It is a solo switch by some $k\ne j$, ending at
   a terminal surely conditional on departure. Let
   $d$ be this switch's conditional payment to $k$.
   Every minimal switch out of $C$ at any of these
   products, except solo switches by $k$, has
   conditional mean of $P_k(t)$ at least $d$.

Then **every start has a solution**. Indeed an exit
with conditional mean of $v_j(t)$ strictly above
$v_{C,j}$ is required by (3). It cannot be of type
1 by indifference or of type 2 by (1) and the hull
bound on $u_j$. In type 3, indifference gives
$v_{C,k}=d$. Every solo switch of $k$ in the mixture
then leaves this coordinate unchanged in conditional
expectation. All other switches give at least $d$
by (1). This contradicts (3) for $k$.

In particular the test allows different opponents
to have the advantageous move for $j$ at different
states. It allows simultaneous departures by several
opponents to hurt $j$. The latter switches need not
preserve any one mover's price.

### A nested example

Take two live states $s,t$ and players $j,k,l,m$.
All live payments are zero. Player $j$ has actions
Wait, Move and Cash, player $k$ has Stay and Stop,
and each of $l,m$ has No and Yes. Use the first
applicable rule below, with terminal rewards in
the displayed player order.

* Cash ends play at $(1,1,1,1)$.
* Stop ends play at $(3,1,0,0)$.
* Two Yes choices end play at $(0,2,2,2)$.
* Otherwise Wait stays put and Move goes to the
  other live state.

The levels of $j$ are one by Cash and the two Yes
opponents. There is no trap for $j$, since Cash
never stays and gives exactly that level. The levels
of $k$ are one by Stop and Cash. Each singleton
and the pair are live end components. At any staying
product $j$ never uses Cash and $k$ never uses Stop.
The solo switches of $j$ satisfy 1. Apart from Stop,
all other minimal switches involving an opponent
cause the two Yes outcome on departure, satisfying
2. Indeed any simultaneous change involving a change
of $j$ that alone departs is nonminimal, and any
change of $j$ that alone stays cannot be needed for
Stop or the two Yes event. Stop is a solo switch
as in 3 with $d=1$, since even a live destination
pays one at $P_k$. This verifies the new test.

In F restrict $j$ to use each action with probability
at least $a=\rho/3$. Use probability $a$ for Cash
and Move at both states, with the rest on Wait.
Use probability $a$ for Stop at both states and
prescribe No for both remaining players. The two
live values for $j$ coincide and equal
$$
                \frac{a+3(1-a)a}{a+(1-a)a}
                      =\frac{4-3a}{2-a}.
$$
Wait and Move are tied and strictly preferable to
Cash. Player $k$ always gets one and a unilateral
Yes cannot affect play, so these are exact constrained
comparisons. Their limit has both live values equal
to two for $j$. The singleton switch to Stop on
the full component improves this value to three.
Against these stationary opponents $j$ can omit Cash
and get three eventually. In this example there is
also a direct solution by Wait, Stop and two No
choices. The comparison illustrates why the new
joint restriction can rule out failure even when
the favorable switch itself is present.

## Choosing charges as functions of the prices

There is a further version of the obstruction. It
allows the charge of an opponent to be positive even
if that player has traps. The sign restriction applies
only near a possible deficit in that player's level.

For each state take a bounded continuous vector
$c_s(v,u,w,q)$ of the entire finite arrays. Require
$c_{s,j}=1$. For each opponent $i$ having a trap
require
$$
              v_i(s)\le P_i(s)
                    \quad\Longrightarrow\quad c_{s,i}\le0.   \tag{8}
$$
Keep the conclusions of the theorem with these changes.

* Replace $v=u-cw$ in (1) by
  $|v_i(s)-u_i(s)|\le K_i w(s)$, where $K_i$ is a
  uniform bound on $|c_{s,i}|$. Keep $v_j=u_j-w$
  and $v\ge P$. Keep harmonicity of $u$, and take
  $C$ with all three arrays constant on it.
* Replace $c$ in (3) by
  $\sum_{s\in C}\lambda_s c_s(v,u,w,q)$ with a probability
  vector $\lambda$ on $C$ invariant for $q$ there.

To see this, take the fixed point at $(\delta,\rho)$
on products and a box of candidate charges, using
the stated bounds and fixing the coordinate of $j$.
Compute the three arrays from the input products
and charges by expected net payments, expected terminal
payments and scaled expected duration. The new charge
is the indicated continuous function, and marginal
updates maximize next net payments as before. Continuity
of the arrays again follows from the fixed geometric
bound. The estimates of (4) are unchanged. Subsequence
limits now include the charges. In (5) use
$v_i^\delta(s)+\delta c_{s,i}^\delta$ on the left
of the last line, and replace the first line by the
bounds just stated, obtained by summing the charges
up to termination.

For (8) suppose at positive $\rho$ there is a state
where $P_i-v_i^{\delta,\rho}>0$. Starting there, play
the maximizing response for the expected next $P_i$
until first leaving this strict deficit set. The
expected next $P_i$ is at least the current one and
the expected next net value is at most the current
one, by (8) and the one-step inequalities. The
difference is therefore a submartingale until that
exit. The exit is almost sure since $j$ still uses
the floor, and at fixed parameters the arrays are
bounded. Its nonpositive final difference contradicts
the initial positive difference. This proves the
level inequality for these players. The other players
use the same no-trap argument at the limit.

The short deadline still works with $K_i$ in place
of $|c_i|$. Constancy of $v$ on infinite edges now
needs a check. As for $w^n$, the one-step mean
increment is uniformly $O(\delta_n)$ by (5), so
summing expected squared increments costs a bounded
endpoint term plus $O(\delta_n\mathbb E D)$ by the
uniform bound on the arrays. Thus the proof of
constancy applies. The drift in the last balance
equation becomes $\sum_{s\in C}a_s c_s(v,u,w,q)$.
Finally multiply the visit flow equations by
$\delta_n$ and take limits. Initial mass and all
cross-component flows disappear after scaling, giving
$a_t=\sum_{s\in C}a_s K_s(q_s)(t)$ for $t\in C$.
Thus $\lambda_s=a_s/a_C$ has the stated invariance.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
Charges are only used to select strategies for the
original menus. There is no restriction on deviation
times or on behavior after a deviation.

**Next question.** Can one choose the continuous charges
in (8) to exclude the balance equations simultaneously
on all the components with positive scaled occupation?
With constant charges the same selection must work
for all of them, including the ones below the highest
expected duration.
