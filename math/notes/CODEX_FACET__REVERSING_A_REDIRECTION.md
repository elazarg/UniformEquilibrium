# Reversing a redirection

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We prove that in a smallest failure, whenever play can
travel from a live state $u$ to a distinct live state
$b$ at the punishment levels of $b$, some player must
strictly lose on this move on the scale of discounted
level differences divided by the current weight.

The case left by
[R, redirection](CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
is a tie for every player. Redirecting arrivals at $u$
to $b$ then requires a correction to current payments.
The correction can be positive for some players and
negative for others. We show that if the smaller
game's solution uses the correction, it supplies
travel **in the reverse direction**. A second reduction
then cancels both the payment error and the imbalance
of state visits. Only the first route is assumed.

As a consequence, a one-stage product satisfying a
condition on supported changes and a discounted
lower bound must return to its own state surely.
In particular the consequence applies to pure profiles.

## Model and theorem

Consider finite nonempty sets of players, states and
action menus. At each stage the players choose actions
simultaneously and independently given the public
history of realized states and actions, with no
other signal. The profile $a$ at $s$ gives a signed
current reward vector $g(s,a)$ and a distribution
$K_s(a)$ of the next state $t$. Designate terminals
$z\in Z$ with self-loops and perpetual payments $r(z)$.
The other states $S$ are live.

A solution at a start is a vector $v$ such that for
every $\epsilon>0$ some behavioral profile $\sigma$
and threshold $N$ satisfy
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and behavioral replacements
$\tau_i$ at that start. These are expected averages
of the first $n$ rewards. A smallest failure has the
fewest live states among games failing at some start.
One may fix the players and state-independent action
menus throughout. No live state is then solved, by
the reset argument of
[E, state elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).
A solved state could be made terminal at its solution
and the play reset on the first hit.

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s),\qquad
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t).
 \end{aligned}
$$
The opponents use products and $P^d(z)=P(z)=r(z)$.
In particular $Q(s,q)\ge P(s)$ by the limiting
equation. Scaled differences of discounted levels
have extended limits by semialgebraicity as in R.

There is travel from $u$ to $b$ at $p$ if for every
$\eta>0$ there is a live set containing both with
a product at each state $s$ other than $b$ staying
therein surely, with $Q(s,q_s)\le p+\eta\mathbf1$,
and with a path to $b$ from every such state using
the edges of these products. The set and products
may depend on $\eta$. Under the prescriptions, for
each such choice the hitting time has a geometric
tail in blocks, by the positive chance of following
a simple path. Arbitrary replacements need not allow
arrival.

**Theorem.** In a smallest failure, if $u\ne b$ are
live and there is travel from $u$ to $b$ at $P(b)$,
then for some player $i$
$$
            \lim_{d\downarrow0}
                    \frac{P_i^d(u)-P_i^d(b)}{d}=+\infty.      \tag{1}
$$
In fact $P_i(u)=P_i(b)$ for that player, since travel
implies $P(u)\le P(b)$. Equality of limiting levels
alone does not determine the scaled comparison in (1).
If two states with the same limiting vector permit
travel both ways at this vector, different players
must have strict scaled preferences in the two
directions.

We use R, part 2, in just the following form. If
(1) fails for every $i$, each difference in (1)
is bounded above for small $d$. If one tends to
minus infinity R can charge an arbitrary fixed
negative current payment in that coordinate upon
redirection and excludes a smallest failure. It
therefore remains to exclude
$$
    P(u)=P(b)=p,\qquad
    c_i=\lim_{d\downarrow0}
           \frac{(1-d)(P_i^d(u)-P_i^d(b))}{d}\in\mathbb R
                     \quad\text{for every }i.                \tag{2}
$$

## The two kinds of input

We use the dichotomy of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
as in E and R. A solution at a live state gives at
least one of the two inputs below. Either input
suffices for a solution at some live state. Each
game uses its own levels.

* Bounded public experiments stop at real terminals
  with their payments or declare failure at a live
  state paying its level. Ignore current rewards.
  Each experiment has a deterministic duration bound.
  From a fixed live start the failure probability
  and the best unilateral gains in expected stopped
  payment tend to zero. L's identification on rare
  failures and uniform punishment then allow the
  passage to long horizons.
* At tolerances $\epsilon\downarrow0$, take a
  nonempty live set $C$, a bounded target $w$ and
  products staying in $C$ surely, with
  $Q\le w+\epsilon\mathbf1$. Require some product
  at each state and strong connectivity of the union
  of the selected edges. A finite mixture of stationary
  class means must be within $\epsilon$ of $w$ in
  sup norm. Each class uses one stationary product
  per state on a closed irreducible class, and its
  mean uses the invariant probabilities and current
  rewards. Call these live data. LM implements the
  mixtures by long blocks with travel and monitoring.

It will be convenient to use a finite probability
distribution $\mu$ on state-product pairs with
successors in $C$. Denote unit mass at a state by
$\delta_s$. Balance is the equation
$$
              \int(\delta_s-K_s(q))\,d\mu(s,q)=0 .           \tag{3}
$$
With the products allowed above, a balanced
distribution gives a finite mixture of stationary
class means. Indeed consider the polytope of balanced
probability weights on its finite support. At an
extreme point with mass on $k$ states all positive
pairs stay on those states by balance. On these
columns balance has rank at most $k-1$, so with
normalization at most $k$ columns are positive, or a
two-sided perturbation is possible. This gives one
product per state and one closed irreducible class
by extremality. Decompose the original weights into
extreme points. Conversely any mixture of class
laws is balanced. No public lottery is needed.

## First direction

Assume (2) and travel from $u$ to $b$ at $p$. Delete
$u$ and replace each arrival there by $b$. At a
retained live state the new law and the corrected
reward are
$$
 \bar K_s(a)=K_s(a)+K_s(a)(u)(\delta_b-\delta_u),\qquad
 h(s,a)=g(s,a)+K_s(a)(u)c,                                  \tag{4}
$$
writing zero mass on the deleted state. Use $h=r$ at
terminals. Use the original menus. Following
[B, the mixture proof](CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md),
for each $0<\alpha<1$ use current rewards
$$
                 (1-\alpha)P(s)+\alpha h(s,a).               \tag{5}
$$

### The levels on retained states are unchanged

Evaluate the reduced discounted Bellman operators
with rewards $h$ at the restriction of $P^d$, at
weight $d$. Relative to the original comparisons,
on each pure entry the change for player $i$ is
$$
 K_s(a)(u)\big[d c_i+(1-d)(P_i^d(b)-P_i^d(u))\big]=o(d)
$$
uniformly, by (2). Thus the operators return $P^d+o(d)$.
For rewards (5) let
$$
     D=\frac{d}{\alpha+(1-\alpha)d},\qquad
     \rho=\frac{\alpha}{\alpha+(1-\alpha)d}.
$$
At weight $D$ the operators evaluated there give
$\rho(P^d+o(d))+(1-\rho)P$ since
$D\alpha=\rho d$, $1-D=\rho(1-d)$ and
$1-\rho=D(1-\alpha)$. This differs from $P^d$ by
$o(D)$ at fixed $\alpha$. The operators contract
by $1-D$, so their fixed points differ from $P^d$
by $o(1)$. Letting $d$ tend to zero gives the claim.
In particular the reduced one-step bounds for **all**
retained products equal the original $Q$, by
$P(u)=P(b)$.

### Bounded experiments would transfer

Every game (4)–(5) has solutions by minimality. At
any fixed $\alpha$, if bounded experiments are
available, follow them in the original game, inserting
a trip from $u$ to $b$ on each arrival at $u$.
Use travel at $p$ with slack $\eta$. Upon arrival
at $b$ feed $b$ to the reduced history and ignore the
intermediate actions and states in future prescriptions.
On the first unsupported action during travel stop at
the actual successor with the terminal payment or
failure at its original level. Impose the latter stop
also at a late trip timeout.

For each player the best remaining payment in the
reduced experiment dominates that state's level at
every history, by backward induction using (1) of
L at the limit. Thus at $b$ it is at least $p$.
A supported change during the trip stays in the
route set. At every non-target state there the level
is at most $p+\eta\mathbf1$, and an unsupported action
gives its owner at most this bound in conditional
expectation at the stop, before observing simultaneous
opponents. Induction to the timeout therefore costs
at most $\eta$ extra per inserted trip compared with
the remaining best payment at $b$, in addition to
any already budgeted subsequent error. This covers
arbitrary replies, including those conditioning on
the extra observations. For each bounded tree of
depth $N$ choose $\eta$ with $N\eta$ vanishing along
the sequence and timeouts with vanishing total
prescribed timeout probability by the geometric tails.
Until a timeout the prescribed simulated law is the
reduced one. This gives bounded experiments in the
original game, which is impossible.

### The correction forces flow in the opposite direction

We are left with reduced live data at every $\alpha$.
Take $\alpha\downarrow0$, choosing tolerances
$\epsilon=\epsilon_\alpha=o(\alpha)$. Use $C,w,\mu$
for the sets, targets and balanced class mixtures of
these data, omitting the dependence on $\alpha$.
The targets are uniformly bounded by (5) and the
approximation property. Define
$$
           f=\int K_s(q)(u)\,d\mu(s,q),\qquad
           v=\int g(s,q)\,d\mu(s,q).
$$
The state-product pairs are used at the same states
with the same products. When read with the original
transition law they satisfy
$$
 \begin{aligned}
 \int(\delta_s-K_s(q))\,d\mu &= f(\delta_b-\delta_u),\\
 v &\ge w-fc-2(\epsilon/\alpha)\mathbf1.                     \tag{6}
 \end{aligned}
$$
The first line follows by substituting (4) in reduced
balance. For the second use $P(s)\le w+\epsilon\mathbf1$
throughout $C$ and
$$
 w-\epsilon\mathbf1\le (1-\alpha)\int P(s)\,d\mu
                                       +\alpha(v+fc).
$$

All the reduced products on $C$, including those for
travel, have original $Q\le w+\epsilon\mathbf1$.
If none can reach $u$ in one original step, the
same graph works unchanged. If any can, $b\in C$
by reduced closure and thus $p\le w+\epsilon\mathbf1$.
Include $u$ and routes to $b$ at $p$ with slack $\alpha$.
Use only route states reachable from $u$ before arrival
at $b$, allowing extra products also at states already
in $C$. This gives a closed strongly connected graph
of products in the original game. Every reduced
edge can be followed either directly or by way of
$u$ and the route to $b$, and every added state can
be reached and can reach $b$. All bounds are at
most $w+(\epsilon+\alpha)\mathbf1$.

Now $f$ must be bounded away from zero. Otherwise
on a subsequence with $f\to0$ take limits in (6).
To justify the limit pass to a fixed $C$ and
$w\to w_0$, and by Carathéodory keep a bounded number
of pairs in each $\mu$ preserving the two integrals
in (6), $v$ and $f$. Pass to convergent weights and
products at fixed states. Every positive limiting
atom stays in $C$ in the original game, since it
has zero chance of reaching $u$. Its $Q$ is at most
$w_0$. The limiting distribution is balanced and
has mean at least $w_0$. Use it with the enlarged
travel graphs above, adding its products to each
graph. With its actual mean as target these are
original live data at vanishing tolerances. This
would give a solution.

In particular $b\in C$ eventually. Its stationary
mass is at least $f$ by reduced balance. Therefore
$$
 \begin{aligned}
 0&\le f(w+\epsilon\mathbf1-p)\\
  &\le w+\epsilon\mathbf1-\int P(s)\,d\mu
     \le (2\epsilon+O(\alpha))\mathbf1 .
 \end{aligned}
$$
The last inequality follows from (5) and boundedness.
It proves $w\to p$. The enlarged graphs now have
$Q\le p+o(1)\mathbf1$ and contain $b,u$. By choosing
products giving edges of decreasing distance to $u$
we obtain travel from $b$ to $u$ at $p$.

## Reversal

Run the same argument deleting $b$ and redirecting
to $u$, using this new travel. The correction is
$-c$. Use the same sequence of $\alpha$'s and denote
the resulting distributions, frequencies and means
by $\mu',f',v'$. For all sufficiently small $\alpha$
both enlarged graphs contain $b,u$. Their union is
strongly connected, all its products stay inside the
union and all satisfy $Q\le p+o(1)\mathbf1$.

At each such $\alpha$ form the distribution
$$
                  \frac{f'\mu+f\mu'}{f+f'} .
$$
It satisfies (3) **exactly** in the original game
by the first identity of (6) in the two directions.
The second inequality gives the mean bound
$$
           \frac{f'v+f v'}{f+f'}
          \ge \frac{f'(p-fc)+f(p+f'c)}{f+f'}-o(1)\mathbf1
          =p-o(1)\mathbf1 .
$$
Decompose by (3) and use the actual mean as target.
This gives live data with vanishing tolerances in
the original game. The route products are needed
for connectivity only. No weight is charged for
making a trip on every redirected transition.
This contradiction proves the theorem.

## Consequences for single decisions

Let $q$ at a live state $s$ in a smallest failure
satisfy all the following conditions.

* It is Nash for expected payments $P(t)$.
* Against the others' marginals, each supported
  action of each player preserves the probabilities
  of all individual live successors.
* For some finite $A$ and all small $d$,
  $$
            \mathbb E_q P_i^d(t)\ge P_i^d(s)-Ad
                                      \qquad(i\in I).
  $$

**Corollary.** $K_s(q)(s)=1$.

Indeed the first comparison of
[the additive proof](CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md)
gives only live successors, all satisfying
$P_i^d(t)-P_i^d(s)=O(d)$ for all $i$. This uses E
for positive terminal probability and the convex
comparison of
[T, discounted spread](CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md)
for any remaining spread. In particular $Q(s,q)=P(s)$.

Suppose some successor $t\ne s$ has positive probability.
Apply the first part of B's mixture proof to $q$ alone
at $s$, through its equation (7). Its three hypotheses
now hold. More explicitly, fixing the transition there
to $K_s(q)$ for all profiles and using B's corrected
payment preserves the limiting levels after shrinking
the rewards as in (5). A bounded experiment from the
constant-state reduction would transfer by the
supported-action condition. Thus original travel and
class products are obtained with $q$ at $s$ and targets
tending to $P(s)$. The frequency of $s$ is bounded
away from zero, since if it vanished the original
mean would be adequate even after dropping the
correction. Hence for arbitrarily small slack the
travel set contains $s$ and all successors of $q$,
with $Q\le P(s)$ up to that slack and strong
connectivity. It gives travel from $s$ to $t$ at
$P(t)=P(s)$. The tie contradicts (1).

In particular at any pure profile achieving successor
prices within $O(d)$ of the best available by each
unilateral change, the successor must be the current
state. Indeed the limiting Nash condition follows by
convergence, the second condition is automatic, and
the discounted Bellman equation with bounded current
rewards gives the last condition. Even if the profile
has many possible destinations, no comparison of
individual destinations has to be assumed.

## Checks

* For $f=1/2$ and $f'=1/4$, the first distribution
  receives weight $1/3$ and the second $2/3$. Both
  opposing flows then have mass $1/6$. The calculation
  works just as well for a correction with signs
  $(+,-)$ as for one with two positive coordinates.
* Consider two states $u,b$ and a single profile.
  The chain alternates between them with current
  payments $(2,0)$ at $u$ and $(0,2)$ at $b$.
  Both levels converge to $(1,1)$, with
  $P^d(u)-P^d(b)=d(2,-2)/(2-d)$. Thus $c=(1,-1)$.
  Deleting $u$ leaves $b$ with reward $(1,1)$ in
  (4), and reversing the deletion leaves $u$ with
  the same reward. Read with the original laws the
  two unit masses are individually unbalanced.
  Equal weights recover the actual stationary
  distribution. Either uncorrected one-state reward
  misses a coordinate of the target.
* The proof requires the more precise tie (2).
  In the first example under “Checks of the scales”
  in R, the two limiting levels agree while a
  difference has magnitude $\sqrt d/(1+\sqrt d)$.
  Add a live predecessor going surely to $u$ with
  zero current rewards, leaving both levels unchanged
  at $u,b$. No finite correction in (4) can give the
  $o(d)$ residual on this predecessor's entry.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The two smaller games retain the original menus.

**Next question.** Can a collection of redirects with
opposed, unbounded scaled differences be balanced
before taking the limit of the discounted equations?
The two reductions here each use a finite correction
for every player before they are combined.
