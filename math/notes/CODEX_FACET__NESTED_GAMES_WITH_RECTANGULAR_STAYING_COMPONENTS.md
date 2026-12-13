# Nested games with rectangular staying components

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We remove the discounted spread bound of
[the individual state tests](CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md)
(**A**) when the staying profiles at each state have rectangular
components. There can be arbitrarily many nested end components.
The proof still assumes common punishment levels and travel at
those levels.

Two changes are needed when the bias vectors in A diverge.
First, we adjust the probabilities of rare opponent actions
to compare different discount scales. Second, we use a single
state selected by a separating linear functional. There only
a weighted upper bound on the adjusted live rewards is needed.

## Statement

Take finitely many players, states and nonempty action menus.
Given the public history of states and realized actions, the
players randomize independently and simultaneously, without
extra signals or observation of private mixes. Write $S$ for
the live states, $Z$ for designated terminals paying fixed
vectors $r(z)$ forever, $g(s,a)$ for the reward at the current
stage, and $t$ for the random successor. All rewards may be
signed. Take the player and live state sets nonempty.

As in A, use the independent-opponent discounted minmax levels
$P_i^d(s)$ at current weight $0<d<1$, their limits $P_i(s)$
and $Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)$.
A product $q$ stays at $s$ if it gives probability one to
$t\in S$. At each state separately join the **pure** staying
profiles by unilateral adjacency.

**Theorem.** Assume the following.

1. $P(s)=p$ on $S$.
2. For each $\eta>0$, the union of the transition graphs of
   staying products satisfying $Q(s,q)\le p+\eta\mathbf1$
   connects $S$ strongly.
3. At every live state each connected component of pure staying
   profiles is the product of subsets of the individual menus.

Then there is one vector $v$ such that for every $\epsilon>0$
there are a profile $\sigma$ and a threshold $N$ with
$$
 \|g_T(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon
$$
for every live start $s$, every $T\ge N$, every player $i$
and every unilateral behavioral replacement $\tau_i$. The
payoffs are expectations of finite-horizon averages. Terminal
starts have their own fixed vectors.

## Auxiliary games with possibly unbounded adjustments

Use an arbitrary $o\in S$ and put
$$
 b^d(s)=\frac{1-d}{d}(P^d(s)-P^d(o)),\qquad
 f^d(s,a)=g(s,a)+
     \mathbb E_a[\mathbf1_{\{t\in S\}}(b^d(t)-b^d(s))].
$$
For $0<\delta\le1$ use A's absorbing game at $s$ with live
reward $p+\delta(f^d-p)$, also on the departure stage. Keep
the actual terminal probabilities and rewards. Write
$\widehat P_i(s,d,\delta)$ for its limiting discounted minmax.
Put $F_d=1+\max_{s,a,i}|f_i^d(s,a)|$. The common level gives
$d F_d\to0$. We need no bound on $F_d$ itself.

**Scale comparison.** For every fixed $\delta>0$ in this range
and every $\eta>0$, for all sufficiently small $d$,
$$
                 \widehat P_i(s,d,\delta)\ge p_i-\delta\eta
                              \qquad(s\in S,\ i\in I).         \tag{1}
$$

Fix $s,i$ and abbreviate $c=p_i-\delta\eta$, $v=P_i^d(s)$.
For a pure or mixed profile let $h$ be its terminal probability
and put
$$
 D_x=\mathbb E[\mathbf1_{\{t\in Z\}}(r_i(t)-x)] .
$$
Write $f$ for the expectation of $f_i^d(s,a)$ at whichever
profile is in use. At every product of opponents some pure
reply gives $D_{p_i}\ge0$ by the limiting Bellman equation.
Also some pure reply gives
$$
                 D_v+\frac{d}{1-d}(f-v)\ge0                 \tag{2}
$$
by the discounted equation. The replies may differ.

Suppose (1) fails for arbitrarily small $d$. For each such
fixed $d$, take auxiliary discount weights $\lambda\downarrow0$
and products of opponents $u^\lambda$ with
$$
         D_c(\alpha_i,u^\lambda)
             +\tau(f(\alpha_i,u^\lambda)-p_i+\eta)<0,
              \qquad \tau=\frac{\lambda\delta}{1-\lambda},   \tag{3}
$$
for all pure $\alpha_i$. Indeed for small $\lambda$ the scalar
auxiliary Bellman fixed point is below $c$. At $c$ its contraction
therefore gives strictly less than $c$, and minimizing opponents
exist. Take a subsequence with $u^\lambda\to u$.

Every action against $u$ has $D_c\le0$. A reply attaining
$D_{p_i}\ge0$ must stay. All actions of $i$ that stay against
$u$, paired with the pure support of $u$, belong to the same
rectangular component $\prod_j B_j$. This follows from
connectedness of that product of menus. Conversely every action
in $B_i$ stays against $u$. Any one action outside a menu
$B_j$ against pure opponents inside the other menus has
terminal probability at least $\kappa>0$, since otherwise
adjacency would put that profile in the rectangle. Take a
common $\kappa$ over all positive pure terminal probabilities,
or one if none exist.

For each opponent $j$ and outside action $a_j\notin B_j$ denote
its probability in $u^\lambda$ by $e^\lambda_{j,a_j}$ and sum
these probabilities to $e^\lambda$. They tend to zero.
For small $\lambda$, a reply with $D_{p_i}\ge0$ against
$u^\lambda$ must be inside $B_i$, since outside replies against
$u$ have $D_{p_i}\le-\kappa\delta\eta$. With any inside reply
the probability of exactly one outside opponent is at least
$e^\lambda/2$ for small $\lambda$ by independence. Hence at
the indicated reply
$$
       \kappa\delta\eta\, e^\lambda/2
           \le D_c\le \tau(F_d+|p_i|+\eta).
$$
In particular along a further subsequence the ratios
$e^\lambda_{j,a_j}/\tau$ converge to finite nonnegative
$\beta_{j,a_j}$ with sum $B\le C F_d$. Constants in this
argument can depend on $\delta,\eta$ and the original game
but are uniform in $d$. Divide (3) for any inside reply by
$\tau$ and take the limit. Terms with no outside opponent
have zero terminal probability, and at this fixed $d$ the
terms with two or more outside opponents contribute
$O((e^\lambda)^2/\tau)=o(1)$. Thus
$$
   f(\alpha_i,u)-p_i+\eta+
      \sum_{j,a_j}\beta_{j,a_j}
         D_c(\alpha_i,a_j,u_{-j})\le0
                         \qquad(\alpha_i\in B_i),             \tag{4}
$$
where $u_{-j}$ omits $j$ from the opponents.

Now return to the original discount $d$. Put $k=d/(1-d)$.
Independently for each opponent replace its action under $u$
by each indicated outside action with probability
$k\beta_{j,a_j}$, keeping its distribution otherwise. These
alternatives are disjoint per player. Write $\widetilde u$
for the resulting product. It is defined for small $d$, since
$kB\le CkF_d\to0$ even along the alleged failures. In (2)
every outside reply now has strictly negative left side,
uniformly for small $d$. Indeed at $u$ its $D_c$ is nonpositive
and $D_v\le D_c-\kappa\delta\eta/2$ since $v\to p_i$.
The change costs $O(kB)$ in $D_v$ and $O(kF_d)$ bounds the
whole live term.

For an inside reply expand the left side of (2) at $\widetilde u$.
Every one-opponent change has hazard at least $\kappa$, so
$$
 \begin{aligned}
 D_v(\alpha_i,\widetilde u)+k(f(\alpha_i,\widetilde u)-v)
 &\le k\left(\sum_{j,a_j}\beta_{j,a_j}
              D_c(\alpha_i,a_j,u_{-j})+f(\alpha_i,u)-v\right)\\
 &\quad-kB\kappa\delta\eta/2
           +O((kB)^2+k F_d\, kB)\\
 &\le k(p_i-v-\eta)-kB\kappa\delta\eta/2+o(kB).
 \end{aligned}
$$
The first error bounds multiple changes and the corrections
to the single-change probabilities. The second bounds the
change of the expected adjusted reward. Both vanish identically
if $B=0$. We used (4) in the last line. For small $d$ the
result is strictly negative, contradicting (2). This proves
(1). The strict loss proportional to $kB$ is essential here.
The quadratic error need not be $o(k)$.

## A single state selected by separation

Call a product admissible at $s$ if it stays and $Q(s,q)\le p$.
If the set of stationary live occupation means of admissible
products, allowing convex mixtures, contains a vector at least
$p$, the staying proof of [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
gives the conclusion by condition 2. Here are precise details
of the alternative if that argument does not apply.

For each admissible $s,q$ form the pair
$$
    \big(\mathbb E_q g(s,a)-p,\ \Pr_q(t=\cdot)-\mathbf e_s\big)
           \in\mathbb R^I\times\mathbb R^S
$$
where $\mathbf e_s$ is unit mass at $s$. Their convex hull is
compact by continuity, compactness and finite dimension. If
it meets $\mathbb R^I_+\times\{0\}$, take a finite convex
representation of a point of intersection. The second block
is flow balance. As in A, decompose this occupation array
into extreme points on the finite list of chosen products,
one stationary product per state on a recurrent class for
each extreme point. Thus the first block gives exactly the
live solution just described after adding $p$.

Otherwise strict separation gives weights $l_i>0$, a vector $z$
on $S$ and $\gamma>0$ with
$$
  l\cdot(\mathbb E_q g(s,a)-p)
                +\mathbb E_q z(t)-z(s)\le-\gamma              \tag{5}
$$
at every admissible product. The separating weights are
nonnegative by the unbounded orthant and can be made strictly
positive by compactness. An empty hull allows arbitrary such
weights and $z$. By compactness (5) with $-\gamma/2$ still
holds at every staying product with
$Q(s,q)\le p+\epsilon_0\mathbf1$ for some $\epsilon_0>0$.

Choose $\delta_n,\eta_n\downarrow0$ positive, bounded above
by one. Take $d_n\downarrow0$ sufficiently small for (1)
at each pair and every state and player. At each index
select a state maximizing
$$
                       l\cdot b^{d_n}(s)-z(s).
$$
Pass to one common such state $s$ on a subsequence. At this
state every staying product satisfies
$$
 l\cdot(\mathbb E_q f^{d_n}(s,a)-p)
       \le l\cdot(\mathbb E_q g(s,a)-p)+\mathbb E_q z(t)-z(s).
                                                               \tag{6}
$$
In particular the right side has an upper bound $C_0$ independent
of $n$ and $q$, even when some individual coordinates of $f^{d_n}$
are unbounded.

Apply the two alternatives under “What one absorbing game
supplies” in A at this state with the chosen parameters. Each
is a separate finite game with bounded rewards for that index.

If the finite experiment conclusion holds infinitely often,
use A's transfer argument to solve the original game. The
only level comparison it needs on interruption is
$(p_i-\widehat P_i)_+\le\delta_n\eta_n$, by (1). To account
for possibly large auxiliary failure payments, at each index
choose the experiment with regret at most $1/n$ and failure
probability at most $1/(n(1+\|\widehat P\|_\infty))$. Thus
the prescribed effect of replacing the failure payment still
vanishes and the simulated prescribed means remain bounded.
The trip timeout error can be taken as small as needed after
fixing that experiment. The actual uniform horizons only
average original bounded stage rewards.

Otherwise use the live conclusion in A for all sufficiently
large indices. We obtain a finite mixture of staying products
at $s$ with mean auxiliary reward
$$
     w_n=p+\delta_n(m_n-p),\qquad
     m_n=\text{mixture mean of }f^{d_n}(s,a).
$$
It satisfies $w_n\ge\widehat P\ge p-\delta_n\eta_n\mathbf1$.
By (6),
$$
       m_n\ge p-\eta_n\mathbf1,\qquad
       l\cdot(m_n-p)\le C_0 .
$$
Strict positivity of **every** $l_i$ bounds $m_n$ in all
coordinates. Hence $w_n\to p$. For every product used at this
index A's (5) gives
$$
              Q_i(s,q)\le w_{n,i}+\delta_n\eta_n,
$$
by replacing the auxiliary level on live successors with $p_i$.
Consequently for large $n$ each used product meets the relaxed
bound in (5) here. Averaging (6) now gives
$$
        -\eta_n\sum_i l_i\le l\cdot(m_n-p)\le-\gamma/2,
$$
a contradiction. This proves the theorem. The proof uses no
independent random device to select a product of the mixture.

## Checking the boundary of the result

Consider A's two-player example with live states $s,t$.
At $s$, player one earns zero this stage. Wait against L
returns to $s$, Wait against R moves to $t$, Try against L
moves to $t$, and Try against R terminates at $-1$. At $t$
the stage reward is one and the player can stay or return to
$s$. Player two always earns zero. The first player's levels
are one at both live states. The graph permits travel at these
levels. The staying set at $s$ has a missing corner.

As noted in the [review of A](../feedback/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES__BY_CODEX_MERIDIAN.md),
its fixed-bias test (4) fails in this example.
Against a fixed R probability $q>0$ in the
one-state test the limiting pure stationary reply values are
$1-\delta+\delta q(b_1(t)-b_1(s))$ and $-1$. Take the maximum
by discounted optimality and let $q\downarrow0$ after sending
the auxiliary discount to zero. This bounds the auxiliary
level by $1-\delta$ for **each** finite bias, even one chosen
after $\delta$. Thus the scale comparison (1) itself fails
without some additional hypothesis.

Now change **only** Try against L to a real terminal paying
one to player one and zero to player two. The staying profiles
at $s$ are exactly Wait against either opponent action, a
rectangle. Travel is unchanged. The discounted equation in
the original game is unchanged too, since $P^d_1(t)=1$.
As in A, $D=1-P^d_1(s)$ solves $D^2+dD=2d$, so the spread
has order $\sqrt d$. For a fixed bias choose R probability
$q=\delta$ in the auxiliary game. The limiting stationary
values are now
$$
       1-\delta+\delta^2(b_1(t)-b_1(s)),\qquad 1-2\delta .
$$
Their maximum still rules out A's fixed-bias test. The theorem
here applies. This example checks that both tests in A can
fail on its domain. The original game also has a direct
solution by moving to $t$ and staying.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The result concerns ordinary mathematics only.

**Next question.** When a one-state test fails because of a
missing corner, can we retain the live successor of one of
the two unilateral changes instead of turning both changes
into automatic returns?
