# Discounted visits and recurrent class counts

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Take all pure stationary policies in a finite stochastic
game. For each, record its expected long-run average vector
from the initial state. If these finitely many vectors lie
on one affine line, the initial state has a uniform equilibrium
payoff. This allows several players on either side of a
scalar comparison, with independent randomization, and
players whose mean is constant. There need be no terminals,
no player able to force an exit and no restriction on the
nesting of end components.

We give a separate transition-only test. If the **number of
recurrent classes** is the same for every pure stationary
policy, all starts have solutions with arbitrary rewards.
More generally failure requires a distribution on pure
policies under which some player's long-run payment is
correlated with the number of classes but unchanged in
conditional mean given **that player's entire policy**. We
specify the weights and a test by finite linear algebra
on possible supports.

Two ideas link these facts. First, we prove a sufficient
condition on stationary discounted equilibria by averaging
their continuation values at the same discount a second
time. Second, the discrepancy in this test is exactly a
covariance in the limit. This follows by differentiating
a determinant with the stationary profile held fixed.

## Model

There are finite nonempty sets of players $I$, states $S$
and action menus. At $s$ players choose simultaneously,
randomizing independently given the public history.
Realized actions and states are public. No additional
signal is available. The pure profile $a$ gives signed
stage payment $g(s,a)$ and law $K_s(a)$ on the successor
$t$. Let $M\ge1$ bound the absolute payments. A solution
at a start is a fixed vector $v$ such that for each
$\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ satisfy
$$
  \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
  g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for every $n\ge N$, $i\in I$ and unilateral behavioral
replacement $\tau_i$. Payoffs are expected averages of
the first $n$ payments. Solutions from different starts
combine by the public initial state.

Use [L, live payoffs](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
and [LM, long-run means](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
The independent-opponent levels and one-step bounds are
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\beta_i}
    \mathbb E_{\beta_i,q_{-i}}
       [d g_i(s,a)+(1-d)P_i^d(t)],\qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s),\\
 Q_i(s,q)&=\max_{\beta_i}\mathbb E_{\beta_i,q_{-i}}P_i(t).
 \end{aligned}
$$
We use LM's implementation of live means with all
states treated as live. In particular suppose $C$ is
a nonempty set, and for each $\eta>0$ the union of
transitions at products staying there surely with
$Q\le x+\eta\mathbf1$ connects $C$ strongly. Suppose
also that at each state of $C$ we have such a product
at zero slack and an invariant distribution on $C$
for these products with mean payment $x$. Then $x$
is a solution at every state there. Indeed decompose
the distribution into irreducible class distributions
and use LM's time sharing with travel and monitoring.
The invariant distribution need not have full support.

## Averaging the values twice

For a stationary product array $q$ write $K(q)$ for the
full transition matrix and $G(q)$ for the expected
stage payment matrix. With current discount weight
$0<d<1$, write
$$
       B_d(q)=d(I-(1-d)K(q))^{-1},\qquad
       V_d(q)=B_d(q)G(q).
$$
The rows of $B_d$ are probabilities. Consider stationary
discounted comparisons, meaning
$$
 V_{d,i}(s,q)=\max_{\beta_i}
     \mathbb E_{\beta_i,q_{s,-i}}
            [d g_i(s,a)+(1-d)V_{d,i}(t,q)].                  \tag{1}
$$
By the value equation the prescribed marginal attains
the maximum. These comparisons exist by Kakutani on
the product of all marginal simplexes. Update each
marginal to the maximizers with the input values frozen.
The values depend continuously on the input, giving
closed graph and nonempty compact convex images.
Also $V_d(q)\ge P^d$ by discounted comparison against
the fixed opponents, or by iterating the minmax
contraction from this supersolution.

**Theorem 1.** Suppose along some $d\downarrow0$ and
solutions $q^d$ of (1) we have, writing $V^d=V_d(q^d)$
and $B^d=B_d(q^d)$,
$$
            V^d\longrightarrow v,\qquad
                 B^d V^d-V^d\longrightarrow0.                \tag{2}
$$
Then $v(s)$ is a solution at every state $s$.

The hypothesis only tests a discounted average of
continuation values. For context, the
[constant payoff result of Catoni, Oliu-Barton and Ziliotto](https://arxiv.org/abs/1811.04518)
concerns optimal play in two-player zero-sum games.
Here we prove the implementation from (2) for any number
of players. We use no zero-sum result.

### States with appreciable discounted visits

Fix a strictly positive probability row $\alpha$ on
all states for accounting. Pass to subsequences with
$q^d\to q^0$ and $m^d=\alpha B^d\to m$. Suppress $d$
in $K=K(q^d)$ and $G=G(q^d)$. Then
$$
 m^d=d\alpha+(1-d)m^d K,\qquad
 KV^d-V^d=\frac d{1-d}(V^d-G).
                                                               \tag{3}
$$
Set $Z^d=B^d V^d$. The point of (2) is the simultaneous
estimate
$$
        Z^d-V^d=o(1),\qquad
        K Z^d-Z^d=\frac d{1-d}(Z^d-V^d)=o(d).                \tag{4}
$$

Pass further to limits in $[0,\infty]$ of
$m_s^d K_{st}/d$ for every edge. Draw the edges whose
limit is infinite. As in
[T, charges for time](CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md)
each drawn edge belongs to a cycle of drawn edges.
Indeed $\|m^d K-m^d\|_1=O(d)$, so incoming and outgoing
flows of every set differ by $O(d)$. If an infinite
edge had no return path, the set reachable from its
head by drawn edges including its head would violate
this bound. Thus all flows across the strongly connected
components of the drawn edges are $O(d)$.

On each such component $C$, the limit $v$ is constant.
For each coordinate $Y$ of $V^d$, we have
$$
 \sum_{s,t}m_s^d K_{st}(Y(t)-Y(s))^2
   =(m^d K-m^d)Y^2
           -2\sum_s m_s^d Y(s)(KY-Y)(s)=O(d)
$$
by (3), with entrywise square. A nonvanishing difference
on a drawn edge is impossible.

Suppose $m(C)>0$ and put $x=v|_C$, identifying this
constant with a vector. All states of $C$ have
$m_s^d/d\to\infty$, by a drawn outgoing edge or by
positive mass at a singleton. Hence all $q_s^0$ in $C$
stay there surely. They satisfy $Q(s,q_s^0)\le x$
by $v\ge P$ and the limiting inequalities of (1).
Travel on $C$ is available with arbitrarily small
positive slack. In fact for a drawn edge choose a pure
profile contributing divergent scaled flow on a
subsequence. Each hybrid replacing any of its actions
by ones supported at $q_s^0$ has at least a fixed
positive multiple of its profile probability on the
subsequence by independence. Hence all these hybrids
stay in $C$ surely by the bound across components.
Mix in the specified actions with small independent
probabilities at $q_s^0$ to get the edge while keeping
the required slack by continuity.

The restriction of $m$ to $C$ is invariant for $q^0$
there by (3) and the cross-flow bounds. For any
array $Y^d=o(1)$,
$$
                \sum_{s\in C}m_s^d(KY^d-Y^d)(s)=o(d).
$$
Indeed after collecting coefficients inside $C$ their
absolute sum is bounded by the total flow imbalance
plus incoming flow, both $O(d)$. Outside $C$ the sum
is bounded by outgoing flow. Apply this to $V^d-Z^d$.
By (4) the same estimate then holds for $V^d$ itself.
Equation (3) now gives
$$
            \sum_{s\in C}m_s G_s(q^0)=m(C)x.                 \tag{5}
$$
After normalization this is the invariant mean required
by LM. Thus every state in these components has a
solution at its own price $v(s)$.

### All other starts

Let $E$ be the union of these positive-mass components.
It is nonempty. Write $b_d=m^d(S\setminus E)=o(1)$
and take
$$
                 N_d=\lceil(\sqrt{b_d}+\sqrt d)/d\rceil.
$$
From any start, the probability that the first $N_d$
stages all begin outside $E$ tends to zero under $q^d$.
Indeed from $s$ this event's probability times
$\alpha_s N_d d(1-d)^{N_d}$ is at most $b_d$, and
$dN_d\to0$.

Stop at the first visit to $E$ or after $N_d$ steps.
Use $v$ at a hit and $P$ on a miss, ignoring current
payments in the stopped experiment. Under every
behavioral replacement, expected one-step increments
of $V_i^d$ are at most $2Md/(1-d)$ by (1), and under
the prescription they are bounded in absolute value
by that quantity. Since $v\ge P$, the expected stopped
payment under any replacement is at most
$$
           V_i^d(s)+2MdN_d/(1-d)+\|V^d-v\|_\infty .
$$
Under prescribed play the expected stopped payment
tends to $v(s)$ by the bound on misses.

At hits use the solutions proved at (5). On a miss
use L's identification and punishment at the observed
level. If prescribed miss probability is $p$, unconditional
probability of a miss with wrong assignment against
a replacement is at most $2(|I|-1)\sqrt p$. For fixed
experiment and continuation accuracy take all horizons
large compared with $N_d$ and the finitely many continuation
thresholds. Then the bounded prefix is negligible, and
the hit continuations give both the prescribed estimates
and the upper bounds against all replacements. On misses
use boundedness for prescribed play or wrong assignments,
and the upper punishment bounds on correct assignments.
Sending the errors to zero proves Theorem 1.

## Counting classes in pure policies

A pure stationary policy $p$ specifies a joint action
$p(s)$ at **every** state. It gives a matrix $K_p$ and
a stage vector for each player. Write $R_i(s,p)$ for the
expected long-run average from $s$, equivalently the
Cesàro limit of expected stage rewards. Denote by $k(p)$
the number of closed irreducible classes of $K_p$, counting
all of them irrespective of reachability from $s$. Set
$$
              A_p(d)=\det(I-(1-d)K_p).
$$
Then for some $a_p>0$,
$$
 A_p(d)\sim a_p d^{k(p)},\qquad
 V_d(p)\longrightarrow R(\cdot,p),\qquad
                    d\,V_d'(p)\longrightarrow0.              \tag{6}
$$
Indeed the eigenvalue one is semisimple by boundedness
of the powers. Its multiplicity is $k(p)$ by the
transient and irreducible block decomposition. Other
eigenvalues give a positive product in the determinant
at zero, pairing complex conjugates. The Cesàro and
normalized discounted matrices converge to the same
projection onto the fixed space, for example by Jordan
form. The entries of the discounted values are bounded
rational functions of $d$, hence have removable
singularities and bounded derivatives there.

**Theorem 2.** If some state has no solution, there
exist the following finite data.

* Retain nonempty sets of actions at each pair $(s,i)$.
  For each retained action $a_i$ specify $h_{s,i}(a_i)>0$
  and $l_{s,i}(a_i)\ge0$. At each pair the $h$ on
  actions with $l=0$ sum to one.
* On policies using only retained actions put
  $$
   L_i(p)=\sum_s l_{s,i}(p_i(s)),\qquad
                   H(p)=k(p)+\sum_i L_i(p).
  $$
  Take $\mathcal A$ to be all minimizers of $H$. On
  $\mathcal A$ use the probability law $\nu$ with
  weights proportional to
  $$
                      a_p\prod_{s,i}h_{s,i}(p_i(s)).
  $$
* For every $i$, all starts $s$, all states $t$ and
  all retained actions $a_i$ at $(t,i)$,
  $$
       \operatorname{Cov}_\nu(R_i(s,p),
                              \mathbf1_{p_i(t)=a_i})=0.       \tag{7}
  $$
  In fact conditioning on the whole pure policy $p_i$
  of that player leaves each of these means unchanged
  on every fiber of positive mass. Yet for at least one $i,s$,
  $$
                 \operatorname{Cov}_\nu(R_i(s,p),k(p))\ne0.   \tag{8}
  $$
  The start here need not be the original unsolved one.

In addition $v_i(s)=\mathbb E_\nu R_i(s,p)\ge P_i(s)$.
Against the limiting opponents given by the $h$ on
actions of exponent zero, **every retained action**
maximizes expected next $v_i$ and gives $v_i$ at
its own state. These tests only involve finite arrays
and real conditions. The laws here are analytical and
are never sampled by the players.

### A determinant identity

For fixed $q$ put
$$
  w_p(q,d)=\frac{A_p(d)\prod_{s,i}q_{s,i}(p_i(s))}
                  {\det(I-(1-d)K(q))}.
$$
These are probability weights and
$$
                    V_d(q)=\sum_p w_p(q,d)V_d(p).             \tag{9}
$$
Expand the determinant by row multilinearity, using
independent draws of the statewise profiles. Expand
also each Cramer numerator with the relevant column
replaced by $dG_i(q)$. In each row the entire row,
including the replaced entry, is the expectation
of its pure counterpart. Each pure numerator is
$A_p(d)$ times its pure value. This proves (9).

Choose a semialgebraic selection $q^d$ of (1) for
$0<d<1$, by semialgebraic choice since the constraints
are rational with nonvanishing denominators. On a small
interval next to zero the supports are fixed and
the positive probabilities have leading terms
$h_{s,i}(a_i)d^{l_{s,i}(a_i)}$ by one-variable
semialgebraic growth. These give the retained actions
and numbers in the theorem. By (6) the limit of $w$
is exactly the indicated law, extended by zero.
Thus $V^d\to v$ as stated, with the level and best
reply requirements by (1) and its limit.

Fix a pure policy $b_i$ for player $i$ at **all**
states. With the others still using $q^d$, the
resulting discounted payment to $i$ from each start
is at most $V_i^d$, with equality if $b_i$ uses
only retained actions. Indeed (1) gives the Bellman
inequalities, with equalities in the latter case,
and the fixed-policy evaluation is a contraction.
For retained $b_i$, the weights in (9) for the new
profile are exactly the conditional weights given
$p_i=b_i$. The common factor of probabilities of
the fixed policy cancels. Passing to limits on fibers
of positive limiting mass proves the conditional
claim, hence (7).

There is an additional finite test even on fibers
of zero mass. Fix **any** $b_i$, possibly using
unretained actions. Among policies with $p_i=b_i$
and others using retained actions, minimize
$k(p)+\sum_{j\ne i}L_j(p)$ and weight the minimizers
in proportion to $a_p\prod_{s,j\ne i}h_{s,j}(p_j(s))$.
The mean of $R_i(s,p)$ in this law is at most $v_i(s)$
for each start $s$, with equality for retained $b_i$.
Indeed these are exactly the limiting weights from
(9) after fixing the pure policy before taking limits.

### An independent derivative

Now differentiate (9) in $d$ with **all policies frozen**
and only afterwards evaluate at $q=q^d$. From the
discounted value equation we obtain
$$
          d(1-d)\partial_d V_d(q)=V_d(q)-B_d(q)V_d(q).
                                                               \tag{10}
$$
Indeed $(I-(1-d)K)\partial_d V=G-KV=(V-KV)/d$,
which gives (10) upon inversion. The right side of
(9) after the same scaled differentiation is
$$
   \sum_p w_p d(1-d)V_d'(p)
       +\operatorname{Cov}_{w}
                    \left(V_d(p),d(1-d)\frac{A_p'(d)}{A_p(d)}\right)
$$
entrywise. By (6) the first term vanishes in the limit
and the logarithmic factor tends to $k(p)$ by the
polynomial expansion. Consequently
$$
           \lim_{d\downarrow0}(V^d-B^d V^d)
                        =\operatorname{Cov}_\nu(R,k).        \tag{11}
$$
If (8) failed, Theorem 1 would give solutions everywhere.
This proves Theorem 2. In particular when $k$ is constant
on all pure policies there are solutions for arbitrary
rewards, even if the classes themselves vary.

## From the finite test to payoff restrictions

Here is a sufficient condition using linear algebra
and no probability weights. For each possible support
$\mathcal A$ in Theorem 2 and each $i$ for which
$L_i$ can be nonconstant on that support, require
$$
 \{ R_j(s,\cdot):s\in S,\ j\in I\}
       \subseteq\operatorname{span}
           \{1,R_i(t,\cdot):t\in S\}\quad\text{on }\mathcal A. \tag{12}
$$
The supports and possible nonconstancy can be tested
by finite enumeration and linear equalities and strict
inequalities on the exponents. Indeed choose retained
and zero exponent sets, specify the minimizers by
comparisons of $H$ and test the two possible orders
at a pair for nonconstancy. If (12) holds, every
start has a solution. In fact (7) gives
$\operatorname{Cov}_\nu(R_i(t,p),L_i(p))=0$.
By (12) this then holds for every payoff coordinate
against this $L_i$. It is automatic for constant $L_i$.
Sum over $i$ and use constancy of $H$ on $\mathcal A$
to contradict (8).

### A scalar stage game with either sign

Suppose at every stage, including any terminal stages,
$g_i=b_i+c_i f$ with $f$ a single real stage payment
function. When $c_i\ne0$ for all players, (12) holds
on every set since each player's means from each
start determine those of every other player by an
affine formula. When some $c_i=0$, fix those players
at pure policies throughout and apply the result to
the remaining game. This can be done by restricting
each of their menus to a singleton and omitting those
players. If all coefficients vanish there is nothing
to prove. Reinstall the fixed actions. The players
reinstated have constant payments under any unilateral
replacement and the others face exactly the reduced
game, with the fixed actions recoverable from the
public state. This proves existence for arbitrary
numbers of players on either side of the comparison.
Only unilateral deviations are tested.

### Only one start and only pure stationary means

**Theorem 3.** Fix a state $o$. If the set of vectors
$\{R(o,p):p\text{ pure stationary}\}$ has affine
dimension at most one, then $o$ has a solution.

We first verify a transfer fact. Let $h$ be any scalar
stage payment with mean zero from $o$ under every
pure stationary policy. There is a constant $C$ such
that under **any** play from $o$,
$$
                 \left|\mathbb E\sum_{m=1}^n h(s_m,a_m)\right|
                        \le C \qquad(n\ge1).                 \tag{13}
$$
For this estimate give all joint actions to one
decision maker maximizing $h$. For all small $d$
one pure stationary policy optimizes the discounted
problem simultaneously from all states. Indeed
the discounted Bellman contraction has such a policy
at each $d$ by pure maximization. The finitely many
candidate value functions are rational and signs
in the optimality inequalities stabilize. Expand
the normalized optimal values at zero as
$w^d=w+d z+O(d^2)$ by (6), so $w(o)=0$.
For every joint action at $s$,
$$
   w(s)\ge \mathbb E w(t),\qquad
   h(s,a)\le w(s)+z(s)-\mathbb E z(t)
                \quad\text{if }w(s)=\mathbb E w(t).
$$
These follow from the constant and first-order
coefficients of the Bellman inequalities. By finiteness
one can add $A(w(s)-\mathbb E w(t))$ to the second
right side to make it valid everywhere with one finite
$A\ge0$. Under any play $w$ is a supermartingale
starting at zero, so summing the inequalities gives
an upper bound $2\|z+A w\|_\infty$ on the expected
total. Apply the argument also to $-h$ to obtain (13).
The use of one decision maker here is only an upper
estimate.

If the vectors in Theorem 3 coincide, (13) in each
coordinate after subtracting that common payment
already suffices. Otherwise choose a player $j$
whose mean varies at $o$. Write
$$
           R_i(o,p)=b_i+c_i R_j(o,p)\qquad\text{for all }p.
$$
On the same state and action tables replace $g_i$
by $b_i+c_i g_j$. The scalar stage result applies.
By (13) with $h=g_i-b_i-c_i g_j$, the change in
expected averages from $o$ is $O(1/n)$ uniformly
over all play, in particular under every replacement.
Use the same strategies, with the original public
histories, and absorb this error and twice this error
for gains by increasing the threshold. This proves
Theorem 3. No restriction at starts other than $o$
was needed.

## Checks and limitations

* At a state $o$ suppose every action sends play
  with equal probabilities to two distinct absorbing
  states with payments $(0,0)$ and $(2,0)$, or sends
  it surely to a third with payment $(1,1)$, as
  specified by the action. The three terminal vectors
  span a plane. The pure means at $o$ lie on the
  vertical line through $(1,0)$ even with arbitrary
  payments at $o$. This is the distinction between
  mean restrictions from a start and stage restrictions
  throughout the game.

* Consider two players with one live state, live
  payments $(-1,-1)$, actions Wait and Quit, and
  three terminals. Two Wait choices stay live.
  A solo quit pays the quitter zero and the other
  player one, while two quits pay zero to both.
  Let each quit with probability $p_d=d/(1+d)$.
  This is an exact stationary discounted comparison
  at live values $(-d,-d)$ since for each player the
  expected next value from Wait is
  $p_d-(1-p_d)d=0$, also the value from Quit before
  counting the current payment.

  In (9) fix pure actions on terminals, where they
  have no effect. Two Wait choices have $k=4$,
  and each other live profile has $k=3$, all with
  $a_p=1$. Thus the limiting law gives mass $1/3$
  each to both waiting and the two solo quits. The
  respective live mean vectors are $(-1,-1),(0,1)$
  and $(1,0)$. Each player's own quit indicator is
  uncorrelated with that player's payment, whereas
  covariance with $k$ is $-1/3$ for each. This
  checks the sign in (11) and shows that (2) can
  fail on an equilibrium selection. Yet prescribing
  player 1 to quit immediately and player 2 always
  to wait gives a solution. Player 1 cannot earn
  more than zero against perpetual waiting and
  player 2 already gets one in the limit. The
  obstruction is necessary only.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The pure policies in the determinant calculation are
auxiliary. The final uniform comparison concerns all
behavioral deviations.

**Next question.** Can (7)–(8) be excluded for some
selection by changing how individual stationary policies
are weighted? In the example the same game admits both
a selection with class covariance and an immediate
absorbing equilibrium. The derivative at one mixed
selection alone cannot distinguish the two.
