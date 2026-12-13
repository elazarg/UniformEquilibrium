# Uniform equilibrium with two successors

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We prove existence for finite stochastic games in which
each state has at most two possible successors in total.
There is no restriction on who can change the odds,
on simultaneous actions, on the signs of the rewards
or on the current reward table. The theorem below
allows more general transition laws as well.

The key step addresses the tied case of
[T, two destinations](CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md).
In T's final example no single exit probability works
for both parts of that proof. Here we use different
auxiliary games for the different probabilities. We
make their long-run targets converge to the same price,
then combine the stationary means they supply. The
weights must take account of the frequency of visits
to the state in each game.

## Model and theorems

Take finite nonempty player, state and action sets.
At every stage the players choose actions simultaneously
and independently conditional on the public history of
states and realized action profiles. There is no other
signal. A pure profile $a$ at $s$ pays a real vector
$g(s,a)$ and gives the law of the successor $t$.
Designate any terminals $z\in Z$ with self-loops and
fixed perpetual rewards $r(z)$. Write $S$ for the
remaining live states.

A solution from a start is a fixed vector $v$ such
that for every $\epsilon>0$ some behavioral profile
$\sigma$ and threshold $N$ give
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})
             \le g_{n,i}(\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. These are expected averages of
the first $n$ payments from that start. Solutions
combine over all starts by the public initial state.

For a pure profile at $s$, form the outcome vector
$$
 X_s(a)=\left((\Pr(t=y\mid s,a))_{y\in S},
              \sum_{z\in Z}\Pr(t=z\mid s,a)r(z)\right).
$$
The last coordinates are the unconditional expected
contributions from terminals. Say the outcomes at
$s$ are collinear if their affine dimension is at most
one, allowing a constant vector. In particular this
holds if there are at most two states $t$ that can
occur with positive probability over **all** $a$ at
$s$, since the outcomes are then mixtures of two
fixed vectors.

A live end component is a nonempty set of live states
with some pure profile at each state keeping play there
surely, such that the combined graph of **all** such
profiles is strongly connected.

**Existence theorem.** Mark any subset $B\subseteq S$.
At every unmarked live state assume either that its
outcomes are collinear or that one player's action
determines the successor law. Players controlling
different states may be different. Suppose
$$
 D\subsetneq F\ \text{live end components},\quad
 D\cap B\ne\varnothing
           \quad\Longrightarrow\quad D\cap B=F\cap B .
$$
Then every start has a solution. In particular one
can leave a completely unrestricted state in each
live end component. With no marks the graph imposes
no constraint.

**Local theorem.** In a game failing somewhere with
the fewest live states, at every live state the outcome
vectors have affine dimension at least two. In particular
each such state has at least three possible successors.
We also obtain a restriction on mixtures of products
at a state with no assumption on affine dimension.

These statements hold also when working throughout
with a fixed player set and the same action menus
at all states.

## Inputs

Use the levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P^d(z)=P(z)=r(z)$,
$$
 P_i^d(s)=\min_{p_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,p_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],
 \qquad P_i(s)=\lim_{d\downarrow0} P_i^d(s).
$$
Here $p_{-i}$ is a product of opponents. Put
$$
       Q_i(s,x)=\max_{\alpha_i}\mathbb E_{\alpha_i,x_{-i}} P_i(t)
$$
for any product $x$. Then $Q(s,x)\ge P(s)$ by the
limiting equation. All scaled differences of linear
combinations of the $P^d$ divided by $d$ have extended
limits by semialgebraicity as used in T.

We use the dichotomy from
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
in the form stated in [E, elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).
In each game use its own levels. A solution at some
live start implies at least one of the following,
and either suffices for a solution at some live start.

* There are bounded public experiments from one
  live start with vanishing failure probability and
  vanishing best unilateral gains in expected stopped
  payment. Each experiment has a deterministic
  time bound. It stops at a terminal paying its reward
  or declares failure at a live state paying its level.
  Ignore current payments.
* There are live data for tolerances $\epsilon\downarrow0$
  with bounded targets $w$. At each tolerance take
  a nonempty live set $C$. Use products staying in
  $C$ surely with $Q\le w+\epsilon\mathbf1$, with some
  product at each state and the union of the edges
  strongly connected. A finite mixture of stationary
  class means of such products must be within
  $\epsilon$ of $w$ in sup norm. Each mean uses a
  stationary choice of products on a closed irreducible
  class in $C$.

LM implements the latter mixtures by long blocks with
travel and monitoring. Neither the mixture of class
means nor any mixture in the proof below presupposes
a public random signal.

By E's reset argument, in a smallest failure no live
state has a solution. Indeed a solved state could
be made terminal at its solution and play reset on
first arrival. We first work in the unrestricted
minimum and then check the same reductions within
the class of the existence theorem.

## A restriction on mixtures at one state

Fix a live state $u$ with $p=P(u)$. Consider any
product $q$ there satisfying the following conditions.

1. Its successors are live, and replacing the action
   of any player by any one of that player's supported
   actions leaves the entire successor law $\nu_q$
   unchanged against the other marginals.
2. $Q(u,q)\le p$.
3. For every $i$, $\mathbb E_{\nu_q} P_i^d(t)-P_i^d(u)
   =O(d)$.

In particular $\mathbb E_{\nu_q} P(t)=p=Q(u,q)$.
Define
$$
 c_i(q)=\lim_{d\downarrow0}
        \frac{P_i^d(u)-(1-d)\mathbb E_{\nu_q}P_i^d(t)}{d},
 \qquad
 e(q)=\mathbb E_q g(u,a)-c(q).                               \tag{1}
$$
The limits are finite by condition 3 and semialgebraicity.

**Mixture lemma.** In a smallest failure, for every finite
list $q^1,\ldots,q^k$ satisfying conditions 1–3 at $u$
and every vector of probability weights $\lambda$,
$$
                      \sum_j\lambda_j e(q^j)
                       \notin \mathbb R_{\ge0}^I.             \tag{2}
$$
The laws $\nu_{q^j}$ need not agree. The condition on
supported actions is imposed only within each product.

### Fixing one product and changing the rewards

Fix one such $q$. Keep the same states and menus.
At $u$ give **every** action profile the law $\nu_q$
and current reward $c(q)$. Keep all other transitions
and denote the resulting current rewards by $h^q$, so
$h^q(s,a)=g(s,a)$ for $s\ne u$. For $0<\alpha<1$
now use current rewards
$$
         g^{q,\alpha}(s,a)
                  =(1-\alpha)P(s)+\alpha h^q(s,a)             \tag{3}
$$
at every state. This preserves all terminal payments.
The limiting levels in this auxiliary game satisfy
$$
                          P^{q,\alpha}=P.                    \tag{4}
$$

To prove it, evaluate the discounted Bellman operators
of the game with current rewards $h^q$ at $P^d$ with
weight $d$. The residual is zero off $u$ and $o(d)$
at $u$ by (1). In the game (3) take weight
$$
                D=\frac{d}{\alpha+(1-\alpha)d},
                \qquad \rho=\frac{\alpha}{\alpha+(1-\alpha)d}.
$$
Then $D\alpha=\rho d$, $1-D=\rho(1-d)$ and
$D(1-\alpha)=1-\rho$. Thus at $P^d$ the new Bellman
output is
$$
                  \rho(P^d+o(d))+(1-\rho)P .
$$
Its difference from $P^d$ is $o(D)$ for fixed $\alpha$,
since $P^d\to P$. The Bellman operator contracts by
$1-D$, so its fixed point differs from $P^d$ by
$o(1)$. Taking $d\downarrow0$ proves (4). We take
this limit before varying $\alpha$.

For each $\alpha$ the auxiliary game has a solution
at some live start. Otherwise it too would be a
smallest failure, even though the transition at $u$
is now constant, contrary to E's local exclusion.
Equivalently, E either obtains a solution directly
or removes $u$ and lifts from a strictly smaller game.

### Bounded experiments transfer directly

For each bounded experiment in this game keep the
prescriptions elsewhere, but whenever a decision
is called for at $u$ prescribe the original product
$q$. On an unsupported move there stop at the actual
successor, with the terminal payment or failure at the
original live level. To use the reduced tree's future
prescriptions we must handle the public action labels
at $u$, which might have served as random signals.

We specify the choice of auxiliary experiments to
avoid this issue. Apply E **at the constant state**
$u$ of the auxiliary game. If $\nu_q(u)=1$, the
singleton gives live data directly, since (1) then
gives $c(q)=p$ and (4) holds. Otherwise E always
uses the fixed rule at $u$ on a trip until departure.
Its game of trips has fewer live states. Take the
dichotomy in that smaller game. For the bounded input,
E's lift to the auxiliary game prescribes a single
fixed pure profile at every visit to $u$ and ignores
the intermediate action labels there. This is
legitimate since both the transition and the payment
at $u$ are constant over actions. In the live case
E's lift gives live data in the auxiliary game. Thus
it suffices throughout to consider bounded experiments
with that fixed convention or live data. In particular
we have not assumed the ability to draw any auxiliary
action profile independently of the original moves.

In the first case feed the fixed profile to the
auxiliary history whenever the original $q$ is used
without an unsupported move. The prescribed law of
the simulated history is exact. At all histories the
auxiliary best remaining payments dominate $P$ by
(4) and backward induction using the limiting Bellman
equation. A supported original action at $u$ preserves
the law, hence also the comparison with these best
payments. An unsupported one gives expected stopped
payment at most $p_i$ for its author by condition 2.
This is at most the auxiliary best payment there.
All comparisons are before observing simultaneous
opponents. Backward induction therefore bounds every
original reply by the corresponding auxiliary best
payment, even after conditioning on the extra original
labels. Failure prices coincide by (4). Such a sequence
of experiments would solve an original live state.

### Recovering frequencies and a common target

We are left with live data in the auxiliary game
for every $\alpha$. Take $\alpha\downarrow0$ and
choose data at tolerances $\epsilon_\alpha=o(\alpha)$.
Write $C_\alpha$ for the set, $w^\alpha$ for the
target, and $\mu_\alpha$ for the distribution on
state-product pairs obtained from the finite mixture
of classes using the invariant law inside each class.
The targets are bounded uniformly since the rewards
in (3) are bounded uniformly for fixed $q$.
Let $f_\alpha$ be the $\mu_\alpha$ mass of state $u$.

In all the products, both for travel and for the
classes, replace the auxiliary prescription at $u$
by $q$. This preserves every transition probability,
hence the graph, the classes and their stationary
state probabilities. It also preserves the $Q$
bounds. Away from $u$ use (4), and at $u$ the
auxiliary $Q$ and the actual $Q$ at $q$ both equal
$p$. In particular
$$
           P(s)\le w^\alpha+\epsilon_\alpha\mathbf1
                                 \qquad(s\in C_\alpha).       \tag{5}
$$
Denote the same mixture's **actual** mean in the
original game by $v^\alpha$. We have
$$
 \begin{aligned}
 w^\alpha-\epsilon_\alpha\mathbf1
    &\le (1-\alpha)\int P(s)\,d\mu_\alpha
                       +\alpha\int h^q(s,a)\,d\mu_\alpha,\\
 v^\alpha&=\int h^q(s,a)\,d\mu_\alpha + f_\alpha e(q).
 \end{aligned}
$$
In the integrals over products use the corresponding
expectation of the current payment. By (5) the first
line gives
$$
           v^\alpha\ge w^\alpha+f_\alpha e(q)
                         -2(\epsilon_\alpha/\alpha)\mathbf1. \tag{6}
$$

If $f_\alpha$ tends to zero along a subsequence,
(6) gives original live data at the actual target
$v^\alpha$ with vanishing errors. Indeed the original
$Q$ bounds are at most $w^\alpha+\epsilon_\alpha\mathbf1$,
and the target itself is the actual class mixture mean.
This would give a solution. Hence $f_\alpha$ is bounded
away from zero. In particular $u\in C_\alpha$ eventually.

We now have
$$
                            w^\alpha\longrightarrow p .      \tag{7}
$$
To see this, the displayed mean comparison and (5)
give
$$
  0\le f_\alpha(w^\alpha+\epsilon_\alpha\mathbf1-p)
    \le w^\alpha+\epsilon_\alpha\mathbf1-\int P(s)\,d\mu_\alpha
    \le (2\epsilon_\alpha+O(\alpha))\mathbf1,
$$
using boundedness of $h^q$ and $P$. This proves (7).
Thus the sets obtained for different choices of $q$
contain the same state and permit travel at the
same limiting price.

### Combining the different laws

Suppose (2) fails, discarding any zero weights.
Use the preceding constructions at a common sequence
$\alpha\downarrow0$ for each $q^j$. Add subscript
$j$ to the sets, frequencies, targets and means.
The union of their live sets is strongly connected
by the selected products because all sets contain
$u$. All products stay in the union, with original
$Q\le p+o(1)\mathbf1$ by (7). Different products
at $u$ can be used for different paths and blocks.

Mix the class mixtures with weights
$$
               z_j^\alpha=\frac{\lambda_j/f_{j,\alpha}}
                              {\sum_l\lambda_l/f_{l,\alpha}}.
$$
The resulting mean satisfies by (6)–(7)
$$
    \sum_j z_j^\alpha v_j^\alpha
       \ge p+\frac{\sum_j\lambda_j e(q^j)}
                       {\sum_l\lambda_l/f_{l,\alpha}}
                -o(1)\mathbf1
       \ge p-o(1)\mathbf1 .
$$
Take the actual left side as the target of the
original live data. These data have vanishing
tolerances, so LM gives a solution. This proves
the mixture lemma. The division by frequency
ensures that the weights **at visits to $u$**
are the ones needed in (2).

## Eliminating a state with tied successors

In a smallest failure suppose some live state $u$
has only live successors, and for all its possible
successors and all players
$$
                 P_i^d(t)-P_i^d(u)=O(d).                     \tag{8}
$$
No restriction on their number or on their laws
is needed. Every pure profile at $u$ satisfies
conditions 1–3, since $P(t)=p$ even after a
unilateral change. View $e_i(a)$ from (1) for
pure profiles as a finite game. For each player
$$
                  \min_{x_{-i}}\max_{\alpha_i}
                          e_i(\alpha_i,x_{-i})=0.             \tag{9}
$$
Indeed the arrays
$$
      \frac{\mathbb E_a[d g_i(u,a)+(1-d)P_i^d(t)]-P_i^d(u)}{d}
$$
converge entrywise to $e_i(a)$ by (1). Their minmax
is zero by the discounted equation, and the value
is Lipschitz in the uniform norm. Take a Nash product
of the game $e$. Its distribution over pure profiles
gives mean $e_i$ at least zero for every player by
(9), contradicting (2). The products used in (2)
are the separate pure profiles. No claim about
preservation of the successor law under a supported
move at the Nash product of $e$ is needed.

This excludes **every** state satisfying (8) with
all successors live. T's local theorem says that
any live state with collinear outcomes in a smallest
failure must have exactly those properties. Together
the two results prove the local theorem here.

## Preservation for the existence theorem

Suppose there is a failure in the stated class with
the least number of live states. As in T, changing
a solved state to a terminal at its solution preserves
the class. Drop its mark if present. At the remaining
states the outcome vectors undergo a linear map, moving
one probability into the terminal contribution with
the given payment. Single control of the transition
is preserved. End components on the remaining live
states were already end components. Thus no live state
is solved.

If all live states are marked there are no properly
nested live end components. The
[nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
gives solutions in this case. Otherwise fix an unmarked
live state $u$.

We recall why the reductions at $u$ used in T and
[the controlled-state proof](CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md)
apply with the present class. When they remove
$u$, each transition into it is replaced by a fixed
distribution of trip endpoints. Hence the outcome
vectors at all other states undergo a linear map,
and the transition laws at single-controller states
remain controlled by the same player. No restriction
on their new current rewards is needed. Each reduced
live end component lifts to an original one by adjoining
$u$ if any of its staying profiles could go to $u$.
In that case the fixed rule at $u$ exits into the
component surely. All supporting profiles stay in
the enlargement, and paths lift. Taking all staying
profiles preserves inclusions. The marked intersections
are unchanged. These facts apply to E's trip games
and also to every fixed penalty game in T. Thus the
smaller games have solutions by minimality.

Consequently single control at $u$ is impossible by
the controlled-state proof. If its outcomes are
collinear, T's argument up through the local theorem
gives (8) and no terminal branch. Indeed before
the tied case it uses only the reset argument, direct
solutions and the reductions just checked.

Finally, for the mixture lemma every auxiliary game
(3) formed with a pure profile at this unmarked $u$
still belongs to the class. All profiles now use
one of the original transition laws there, so every
live end component of the auxiliary game was one
originally. All other transitions are unchanged and
the rewards are unrestricted. In the case $\nu_q(u)<1$
the E reduction at this constant state again gives
a strictly smaller game in the class. For
$\nu_q(u)=1$ the singleton argument applies directly.
These are precisely the existence inputs used in
the mixture lemma. Applying (9) therefore gives the
same contradiction. This proves the existence theorem.

## Checks and scope

* In the final table of T the successor $b$ occurs
  just at $11$ and $c$ otherwise. Both discounted
  endpoint prices are zero, the two minmax levels at
  $u$ are zero and $c_i(a)$ in (1) is zero for each
  pure profile. In the game $e$ the Nash product has
  probabilities $1/3$ and $2/3$ of playing 1 for
  the row and column players, respectively. The
  two expected rewards are zero. The probability
  $2/9$ of $11$ cannot be enforced by any product
  preserving that probability on supported changes.
  Here only the four pure profiles are fixed in
  separate games. The $2/9$ enters the weighting
  of visits in the live case. In the particular
  table of T, the endpoints lead to a zero terminal,
  so the bounded case already suffices.
* For a direct check on the normalization, consider
  two stationary rules with equal desired weights at
  $u$ and frequencies $1/2,1/4$ there. These occur,
  for example, when two deterministic trips back to
  $u$ have lengths two and four. The block weights
  above are $1/3,2/3$, yielding equal visit masses
  $1/6$ each. Equal block weights would give twice
  as many visits from the first rule.
* The two-successor assertion counts the union over
  profiles. Three different deterministic destinations
  can already give three affinely independent outcomes.
  The proof does not reduce arbitrary finite branching
  to binary branching. Splitting a simultaneous choice
  across public stages would require an incentive and
  information argument.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
No action padding is used.

**Next question.** If a one-stage Nash product for
successor payments changes the law on supported
moves, which such changes can be neutralized by
travel between continuation states at their own
levels? The mixture lemma only needs the ability
to implement each selected law in a separate bounded
experiment.
