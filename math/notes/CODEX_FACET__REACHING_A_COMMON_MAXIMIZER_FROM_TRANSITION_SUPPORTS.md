# Reaching a common maximizer from transition supports

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Here is a class with uniform equilibrium. Single out one
live state $b$ with completely arbitrary play. At each
other state the players can wait or switch. Fewer than
$k$ switches give a self-loop, exactly $k$ give a live
transition with a positive chance of reaching $b$, and
more than $k$ have arbitrary consequences, including
termination. The threshold can vary by state between
one and the number of players minus one. The current
rewards are arbitrary. The result allows arbitrary
nested live end components. One can replace direct
access to $b$ by paths as specified below.

We prove a more general sufficient test using **only
the supports of the transition probabilities**. It
works by locating the sets where each player's limiting
punishment level can be highest, then proving travel
to a common maximizer. It uses
[R, returns at the promised payoff](CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md).
The common maximizing states need not communicate
with one another. We also give a finite real test
that is exact for the availability of this route
uniformly over current rewards.

## Model

Take finite nonempty sets of players, states and action
menus. Players randomize independently and simultaneously
conditional on the public history of realized states and
action profiles. There is no additional signal. At state
$s$ a pure profile $a$ gives a real reward vector
$g(s,a)$ and a law on the next state $t$. Designate as
terminals $z\in Z$ any self-loops with fixed perpetual
rewards $r(z)$. Call the remaining states $S$ live and
suppose $S$ is nonempty.

A solution assigns fixed vectors $v(s)$ such that for
each $\epsilon>0$ there are a behavioral profile $\sigma$
and a threshold $N$ with
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for every start $s$, $n\ge N$, player $i$ and behavioral
replacement $\tau_i$. Here $g_n$ is the expected average
of the first $n$ rewards.

Use the independent-opponent levels from
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
with $P^d(z)=P(z)=r(z)$,
$$
 \begin{aligned}
 P_i^d(s)&=\min_{q_{-i}}\max_{\alpha_i}
    \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],\\
 P_i(s)&=\lim_{d\downarrow0}P_i^d(s)
        =\min_{q_{-i}}\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t),
 \qquad p_i=\max_{s\in S} P_i(s).
 \end{aligned}                                                \tag{1}
$$
Opponents always use products. Write $Q_i(s,q)$ for the
maximum in the limiting equation against $q_{-i}$.

## Two finite tests on supports

At a state $s$ say a profile stays if all its successors
are live. Make a directed graph on $S$. Draw $s\to t$
if there are two pure profiles $a,c$ at $s$ such that

* $a$ and every unilateral change from it stay,
* every combination of entries of $a$ and $c$ stays,
* $c$ gives positive probability to $t$.

Allow $a=c$. Let $D$ be the states reachable in this graph
from every live state, using paths of length zero too.

For each player $i$ make a list $\mathcal C_i$ of candidate
sets. Start with every nonempty $C\subseteq S$. Delete
$C$ from the list of $i$ if there is a state $s\in C$
at which the following test succeeds.

Assign a nonnegative integer $h_j(\beta)$ to each label
$\beta$ of each opponent $j\ne i$. Give each pure
opposing profile $a_{-i}$ the sum of its label integers.
For every pure reply $\alpha$ of $i$ take the two minima
of this sum over opposing profiles with the indicated
property at $(\alpha,a_{-i})$.
$$
 \begin{array}{ll}
 m_\alpha &\text{some successor belongs to }S\setminus C,\\
 n_\alpha &\text{some successor belongs to }Z.
 \end{array}
$$
The empty minimum is $+\infty$. The test succeeds if a
single assignment has
$$
                    m_\alpha<n_\alpha
                      \quad\text{for every }\alpha .          \tag{2}
$$
Here $m_\alpha$ must be finite. This is a finite linear
feasibility test. For each $\alpha$ choose a witness for
a successor in $S\setminus C$ and require its sum to be
at least one smaller than the sum on every opposing
profile giving positive terminal probability for that
reply. Enumerate witness choices. A feasible real system
has a rational solution by rational linear elimination,
and clearing denominators gives integers.

**Theorem.** Suppose
$$
            D\cap\bigcap_i C_i\ne\varnothing
                  \qquad\text{for every } C_i\in\mathcal C_i
                  \text{ chosen independently for all }i.     \tag{3}
$$
Then for **all** transition probabilities with the specified
supports and all real current and terminal rewards there is
a solution, with a common vector $v\ge p$ at all live states.
This vector can depend on the game. There is no nesting
restriction or requirement on play at a state $b$ if the
given tests already put $b$ in $D$ and force it into every
candidate set using the other states.

## Why these tests work

For $s\in C$ write $L_\alpha(q_{-i})$ for the probability
of $S\setminus C$ and $Z_\alpha(q_{-i})$ for the probability
of a terminal against reply $\alpha$. We first show that
(2) is equivalent to the existence of products with
$$
 L_\alpha>0\text{ for all }\alpha,\qquad
                 \max_\alpha Z_\alpha/L_\alpha\to0.          \tag{4}
$$
With (2), let each opponent use probabilities proportional
to $\theta^{h_j(\beta)}$ as $\theta\downarrow0$. The
normalizing factors cancel in each ratio. All coefficients
are nonnegative and the leading powers give (4).

Conversely perturb each product in (4) to full support,
preserving the strict positivity and changing every
ratio by a vanishing amount, by continuity at that
particular product. The largest opposing profile mass
giving a live successor outside $C$ for a reply $\alpha$
is at least $L_\alpha$ divided by the number of opposing
profiles. Every opposing mass giving a terminal for that
reply is at most $Z_\alpha$ divided by the smallest
positive pure terminal probability, when any exist.
Thus at one product sufficiently far along the sequence
each reply has a witness with mass strictly larger
than every corresponding terminal-producing mass.
Negative logarithms of individual label probabilities
give additive nonnegative weights by independence.
Scale to make every strict gap at least one, taking
zero weights if there are no comparisons. The rational
linear argument gives (2).

The true set $C_i^*=\{s\in S:P_i(s)=p_i\}$ survives
the deletion test. Indeed if (4) held there at $s$,
the gap $\gamma$ from $p_i$ to the largest level on
$S\setminus C_i^*$ would be strictly positive. The
complement must be nonempty by $L_\alpha>0$. Give
terminal gains above $p_i$ any finite nonnegative upper
bound $K$. For every reply the expected successor level
is at most
$$
                     p_i-\gamma L_\alpha+K Z_\alpha<p_i
$$
at a sufficiently late product. This contradicts (1).
With (3) we can choose $b\in D$ at which $P(b)=p$.

Next, every graph edge can be used with products staying
surely and $Q\le p+\eta\mathbf1$ for any $\eta>0$.
At $a$ the inequality holds with zero slack since even
unilateral changes stay. Independently perturb each
marginal toward $c$ with a sufficiently small positive
probability. Continuity gives the inequality, the second
support requirement gives sure stay, and the edge has
positive probability. For a fixed destination $b\in D$,
use at each other state a product giving an edge of
decreasing shortest distance to $b$. All other outcomes
stay live, and the products give a path to $b$ from
every state. This gives travel to $b$ at $p$ in R.
There is no uniform lower bound on the probability of
an edge as $\eta$ decreases.

### One common maximizer is enough

Here is the implication of R used here and in the real
test below. Suppose $P(b)=p$ and every live state can
reach $b$ at $p$. In R's terminology, travel from $u$
to $v$ at $x$ means that at every slack $\eta>0$ there
is a live set containing both and products at all its
states other than $v$ staying there surely, with
$Q\le x+\eta\mathbf1$ and a path to $v$ from each state.
Travel at a common price is transitive by taking unions
of the sets and choosing at each state a product giving
an edge of decreasing distance.

Take as trial states
$$
         T=\{s:P(s)=p,\ b\text{ can reach }s
                                      \text{ at }p\}
                         \quad\text{within }S.
$$
It contains $b$. Every live state can reach every member
of $T$ at $p$, and any common maximizer mutually reachable
at $p$ with a member of $T$ belongs to $T$ by transitivity.
For every $x\ge p$ the same returns are available at $x$.
Thus both return conditions of R hold even for all live
successors of all profiles at trial states. The level bound
there holds by definition of $p$. R, Theorem A, gives a
common solution at least $p$ at all live starts. Terminal
targets are their fixed rewards. This proves the theorem.

## Exact test with specified probabilities

Fix the transition kernel and terminal rewards. Allow
all real current reward arrays on live states. For
a vector array $w$ with $w(z)=r(z)$ impose only
$$
               w_i(s)=\min_{q_{-i}}\max_{\alpha_i}
                        \mathbb E_{\alpha_i,q_{-i}} w_i(t)
                    \qquad(s\in S,\ i\in I).                 \tag{5}
$$
For such an array put $p_i(w)=\max_{s\in S}w_i(s)$ and
use $Q^w$ defined with $w$ in place of $P$.

Make a directed graph $\Gamma(w)$ on $S$. Include an edge
$s\to t$ if some nonempty product of subsets of the action
menus at $s$ has all three properties below.

* All pure profiles of the rectangle stay.
* Some such profile gives positive probability to $t$.
* Some product $q$ supported in the rectangle satisfies
  $Q^w(s,q)\le p(w)$. This product can have smaller support.

Then the following statements are equivalent.

1. For every assignment of current rewards there is
   a live $b$ maximizing all actual $P_i$ on $S$ that
   all live states can reach at $p$.
2. For every solution $w$ of (5) there is a live $b$
   with $w(b)=p(w)$ reachable from every live state
   in $\Gamma(w)$.

Indeed each actual array satisfies (5). Conversely for
any such $w$ set $g(s,a)=w(s)$ on all live profiles.
Then $w$ solves the discounted equations at **every**
positive discount weight below one. Contraction gives
$P^d=P=w$. Thus (5) describes exactly the possible arrays,
including when it has more than one solution.

For any one array, each graph edge can be used with
arbitrarily small slack by mixing each marginal slightly
toward full support on the rectangle. As above, paths
to $b$ from all states give travel to $b$. Conversely,
if every state can reach $b$, take routes with slack
tending to zero. For each start choose a simple path to
$b$ along those routes. Pass to fixed paths and fixed
product support rectangles along a subsequence, and
then to limiting products. The rectangles still have
the first two properties, even if the limiting products
lose edges. The limits give the third. Thus all these
paths lie in $\Gamma(w)$, proving the equivalence.

Statement 2 uses finitely many real quantifiers with
polynomial conditions. For instance, (5) asks for some
opposing product keeping all replies at most $w_i(s)$
and for at least one reply giving at least $w_i(s)$ at
each opposing product. Reachability uses only simple
paths. One can quantify additionally over terminal
rewards and even over all kernels of given supports.
This gives a further sufficient test for existence by
R. Exactness concerns the common maximizer and travel
criterion. Failure of that criterion need not preclude
a solution.

## Applications and limits

**Thresholds.** In the example at the start, suppose
there are $m\ge2$ players with a Wait and a Switch
action at each state except $b$. One can allow several
actions of each type. At state $s\ne b$ use a threshold
$1\le k_s\le m-1$. With fewer switches return to $s$.
With exactly $k_s$ switches stay live. All outcomes
with more switches are arbitrary. Assume that from
each $s\ne b$ there is a path to $b$ using edges
$s\to t$ for which **every** profile of exactly $k_s$
switches gives positive probability to $t$.

Such an edge belongs to the graph for $D$ by using
all Wait and one profile with the exact threshold.
Fix $C$ missing $b$ and nonempty. Take an edge out
of $C$ on a path to $b$. At its source give opposing
Wait labels cost zero and Switch labels cost one.
For a Wait reply at threshold $k$, $m_\alpha=k$
and $n_\alpha\ge k+1$. For a Switch reply,
$m_\alpha=k-1$ and $n_\alpha\ge k$. In both cases
the indicated live exit is possible. This deletes
$C$ for every player. Thus $b$ belongs to $D$ and
to every surviving set and (3) holds.

For instance with three players and threshold two
send play to $b$ at the threshold and to a terminal
above it. With two opponents each switching with
probability $\theta$, a Wait reply reaches $b$ with
probability $\theta^2$ and never terminates.
A Switch reply reaches $b$ with probability
$2\theta(1-\theta)$ and terminates with probability
$\theta^2$. No pure pair forces positive probability
of reaching $b$ on both replies without risking
termination. Only the relative comparison in (4)
is needed.

The case $k=1$ includes the two-voter table at $s$
$$
                  \begin{pmatrix}s&b\\b&z\end{pmatrix}
$$
with arbitrary play at $b$ and $z$ terminal. It also
permits different lotteries for the two unilateral
moves and an arbitrary law on the joint move. Thus a
certain return on one agreement is allowed with a
different default on disagreement, beyond the
self-loop default in
[the agreement proof](CODEX_FACET__AGREEMENT_ON_SUCCESSOR_LOTTERIES.md).

**A limitation.**
At two live states let player 1 alone
choose whether to stay or switch states, except
that at the second state both actions keep play there.
There are no terminals. Player 1's level at the
first state is at least that at the second, and
each other player's is at most that at the second.
With current rewards $(1,0)$ at the first and
$(0,1)$ at the second for two players, the highest
sets are disjoint. Still, always staying gives a
solution.

**Separate regions.** One can apply the support theorem
separately on every maximal live end component, regarding
all transitions out as terminal. It suffices to do so
on those containing a proper live end component. Here
a live end component is a nonempty set admitting a
profile at each state keeping play there surely, with
the union of the transitions of all such profiles
strongly connected. Intersecting end components have
an end component as union, so maximal ones are
disjoint. Use these regions and the leftover singletons
in the reduction of
[M](CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md).
Indeed the expected number of switches of region has
a uniform bound over all policies. An optimal policy
for the discounted count of switches by a joint
controller can be taken deterministic and stationary.
For each of the finitely many such rules every recurrent
class lies in one region, giving finite expected total
switches. Take the maximum of these bounds and let
discounting vanish. Terminals can be singleton regions.

Truncate after a prescribed number of switches with
zero continuation. Induct on that number, using the
downstream solutions as perpetual exit payments.
The support tests apply to arbitrary such payments.
On components without proper nesting use
[the nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md).
For a leftover singleton every profile has a positive
chance of leaving it, so M's transient case applies.
Resetting with $k$ stages remaining, accuracy $\lambda$
and common downstream threshold $N_0$ gives total
error at most $2\lambda k+2MN_0$ in prescribed payments
and in the deviation upper bound against the assigned
target, for a common absolute reward bound $M$.
The uniform expected switch bound makes the truncation
error vanish for prescriptions and replacements alike.
Taking a convergent subsequence of the bounded targets
fixes targets before the requested accuracy as in M.
Different regions need not have the same target.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
No action labels are added.

**Next question.** If the highest sets can be disjoint,
can the test for small relative probability of termination
be used on a proper region with its own vector of prices?
The present proof uses one common maximizing state
inside each region to which the test is applied.
