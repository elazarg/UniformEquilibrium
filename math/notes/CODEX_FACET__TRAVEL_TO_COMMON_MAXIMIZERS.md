# Travel to common maximizers

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Players may have different punishment levels at different live
states. Suppose their maxima occur together. We can run the
absorbing tests at a set of maximizing states and use other
states for travel. Travel need only lead **to** the selected
states. The proof allows arbitrary signs, simultaneous exits
and nested live end components.

For example the conclusion holds without any restriction on
the shape of the staying profiles if there is a common highest
class of live states for the discounted values up to $O(d)$
and the travel condition holds to that class. If all staying
components at the common maximizers of the limiting levels
are rectangular, it suffices to use those maximizers, with no
condition on discounted differences.

## Data and statement

Use finite nonempty player and state sets and finite nonempty
action menus. Each joint action $a$ at $s$ pays $g(s,a)$
and has a successor law for $t$. Actions are simultaneous
and independent given public history. Realized actions and states
are public with no further signal. Designate terminals $z\in Z$
with self-loops and fixed perpetual rewards $r(z)$. Write $S$
for the other states and assume $S\ne\varnothing$.

Use [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
for the scalar discounted minmax, its limit and uniform
punishments. Explicitly
$$
 P_i^d(s)=\min_{u_{-i}}\max_{\alpha_i}
    \mathbb E_{\alpha_i,u_{-i}}
         [d g_i(s,a)+(1-d)P_i^d(t)],\qquad
 P_i(s)=\lim_{d\downarrow0}P_i^d(s)
$$
with opponents using products. Let
$$
 p_i=\max_{s\in S}P_i(s),\qquad
 D=\{s\in S:P(s)=p\},\qquad
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t).
$$
Require $D\ne\varnothing$. Staying means giving probability
one to $t\in S$. Connect pure staying profiles at each state
by unilateral adjacency, calling a component rectangular when
it is a product of subsets of the menus.

We use the definitions of
[the player discount proof](CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
(**P**), now allowing different levels. At $s\in D$ mark
$(s,i)$ when some nonrectangular component there has both a
profile with
$$
           \lim_{d\downarrow0}\frac{1-d}{d}
                    \mathbb E_a[P_i^d(t)-P_i^d(s)]=+\infty     \tag{1}
$$
and a profile for which (1) fails. As in P all these limits
exist in the extended reals. For a player, order the live
states by $P_i^d$ up to $O(d)$ ties. A strict preference means
the difference divided by $d$ tends to positive infinity.

Select a nonempty $T\subseteq D$ in either way.

* Use $T=D$.
* Start with **all** of $S$ and successively retain the highest
  remaining states for each player in some ordered list, as
  in P. Use the resulting set if it lies in $D$.

Require every state in $T$ to be unmarked for all players.
For every $\eta>0$ use the graph on $S$ of all transitions
of staying products with $Q(s,q)\le p+\eta\mathbf1$.
Require that every state of $S$ has a path in this graph to
**each** state of $T$. Paths of length zero are allowed.

**Theorem.** Under these assumptions there is a common vector
$v$ from the live states such that for every $\epsilon>0$
a profile $\sigma$ and a threshold $N$ satisfy
$$
 \|g_n(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})
           \le g_{n,i}(s,\sigma)+\epsilon
$$
simultaneously for every live start $s$, horizon $n\ge N$,
player $i$ and unilateral behavioral replacement $\tau_i$.
Here $g_n$ is the expected average of the first $n$ payoffs.
Terminal starts have their own fixed vectors.

For the first example in the opening paragraph, take $T$ to
be the nonempty intersection of the players' highest classes.
Listing all players gives this set. At these states all live
successor differences divided by $d$ are bounded above, so
(1) is impossible. For the second example take $T=D$.

## Comparing discounted values with lower outside levels

We also use
[the rectangular proof](CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md)
(**R**) and [the individual state tests](CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md)
(**A**). The important change is to **raise** low continuation
values in a lower bound obtained from the discounted Bellman
equation. The resulting bound retains an arbitrarily large
loss in the adjusted reward on visiting a lower state.

For each player put
$$
 E_i(d)=d+\max_{t\in S}|P_i^d(t)-P_i(t)|,\qquad
 U_i^d(t)=\max(P_i^d(t),p_i-\sqrt{E_i(d)})\quad(t\in S).
$$
At terminals keep $U_i^d=P_i^d=r_i$. On live states $U_i^d$
converges uniformly to $p_i$. For sufficiently small $d$,
at every state with $P_i(t)=p_i$ it equals $P_i^d(t)$, and
at every state with $P_i(t)<p_i$ it equals
$p_i-\sqrt{E_i(d)}$. Use any $o\in D$ and put
$$
 b_i^d(t)=\frac{1-d}{d}(U_i^d(t)-U_i^d(o)),\qquad
 f_i^d(s,a)=g_i(s,a)+
    \mathbb E_a[\mathbf1_{\{t\in S\}}(b_i^d(t)-b_i^d(s))].
$$
The difference in the expectation is used only on live
transitions. Now $d\max_{s,a}|f_i^d(s,a)|\to0$. For $s\in D$
the extended limit of the expected scaled difference on
any pure staying profile is unchanged from (1), including
when the limit is negative infinity. Indeed if the successor
can have a lower level in this coordinate, a fixed positive
probability times $\sqrt{E_i(d)}$ dominates every $O(E_i(d))$
term, and $\sqrt{E_i(d)}/d\to\infty$. Otherwise there was
no change.

For the absorbing game at $s\in T$, retain actual terminal
probabilities and perpetual payments, return to $s$ on every
live branch and pay the current stage vector with coordinates
$p_i+\delta(f_i^d(s,a)-p_i)$. Write $\widehat P_i(s,d,\delta)$
for its limiting minmax. At fixed $0<\delta\le1$, $\eta>0$,
we claim
$$
              \widehat P_i(s,d,\delta)\ge p_i-\delta\eta
                    \quad\text{for all sufficiently small }d. \tag{2}
$$

Here is the verification of the inputs to P's pairwise lemma.
At $s$ with $P_i(s)=p_i$, for all sufficiently small $d$
and at **any** product of opponents, some pure reply gives
$$
 \mathbb E[\mathbf1_{\{t\in Z\}}(r_i(t)-P_i^d(s))]
               +\frac{d}{1-d}(\mathbb E f_i^d-P_i^d(s))\ge0. \tag{3}
$$
Indeed take a best reply in the original discounted equation.
The expression uses the same current value and only increases
the live successor values. At the limit some pure reply
has nonnegative terminal excess over $p_i$, by replacing
$P_i(t)$ on live branches by the larger $p_i$.

These two scalar inequalities, the bound
$d\max|f_i^d|\to0$ and the unchanged classification in (1)
suffice. In a rectangular component of the limiting staying
replies R uses (3) against independently rescaled outside
opponent probabilities. Its error proportional to the total
replacement probability has coefficient tending to zero by
the bound just proved. On a nonrectangular component with (1)
throughout, $f_i^d$ tends uniformly to positive infinity
there and a reply with nonnegative terminal excess rules out
the adverse auxiliary inequality. On a component without
(1), $f_i^e\le f_i^d+\eta/4$ there for small $d$ and then
sufficiently small $e$ at fixed $d$. The restoration estimate
(5) of P concerns the action supports and terminal hazards
alone. It controls the remaining profiles when (3) is used
at weight $e$. Thus precisely P's proof gives (2). The
discount chosen for another player's adjustment does not
enter this scalar comparison.

## Selecting the state

Call a product at $s\in T$ eligible if it stays in $T$ surely
and $Q(s,q)\le p$. Consider convex combinations of the vectors
$$
       (\mathbb E_q g(s,a)-p,\ \Pr_q(t=\cdot)-\mathbf e_s)
                   \in\mathbb R^I\times\mathbb R^S             \tag{4}
$$
over eligible products, using unit mass $\mathbf e_s$.
If the resulting compact hull meets
$\mathbb R^I_+\times\{0\}$, the balance equations decompose
a finite representation into stationary class means as in A.
These classes use only states in $T$. Their mixture mean is
at least $p$.

The implementation in L still applies. Travel from any state
to any required starting state in $T$ along the assumed graph.
For fixed tolerance, choose at every other state a product with
positive probability of reducing distance. This has a geometric
prescribed hitting tail. A timeout leaves a state with
$P_i(t)\le p_i$. On a first unsupported move the expected
successor level is at most $p_i+\eta$, conditional on the
history and deviator's action before the other moves. This
works during travel and the class stages. The latter never
leave $T$ on supported play. Thus blocks in rational proportions
with repeated travel, empirical average checks, summable trip
timeouts and public identification at alarms give precisely
the staying implementation of L. The upper bounds used during
travel do not require equality of the levels outside $T$.
An initial trip from each live start has vanishing average cost.

In the remaining case strict separation as in R gives $l_i>0$,
a vector $z$ on $S$ and $\gamma>0$ with
$$
       l\cdot(\mathbb E_q g(s,a)-p)+\mathbb E_q z(t)-z(s)
                            \le-\gamma                        \tag{5}
$$
for every eligible product. The empty hull poses no restriction.
Take positive $\delta_n,\eta_n\downarrow0$ at most one.
Choose $d_{n,i}\downarrow0$ so that (2) holds at these
parameters throughout $T$. We can ensure that
$$
       W_n(t)=\sum_i l_i b_i^{d_{n,i}}(t)-z(t)
$$
satisfies
$$
       \min_{s\in T} W_n(s)-\max_{t\in S\setminus T}W_n(t)
                                \longrightarrow+\infty       \tag{6}
$$
when there are outside states.

For $T=D$ take equal discounts $d$. Indeed $E_i(d)$ can
here be replaced in the whole construction by the common
$E(d)=\max_i E_i(d)$, which we do in this case. All estimates
above remain valid. For any outside state at least one coordinate
loses $\sqrt{E(d)}$ up to $O(E(d))$ and all possible gains
are $O(E(d))$, before scaling by $(1-d)/d$. Strict positivity
of all weights proves (6).

For the list selection, use the reverse order of P. For
each pair $s\in T,t\notin T$, at the first player discarding
$t$ the difference of their adjusted biases tends to positive
infinity. Indeed if $P_i(t)<p_i$ this was just proved for
that coordinate, and otherwise the biases have the original
difference. At every earlier player their difference is
bounded, since they tie with $s$ at the highest limiting
level for that coordinate. Choose unlisted discounts first,
then those on the list backwards. For the pairs discarded
at each step make the weighted difference larger than $n$
plus the oscillations of the already fixed terms and $z$,
and the uniform bounds for earlier weighted ties. This gives
(6) at all pairs. All discounts can also meet arbitrary
smallness requirements at each index.

Choose $s$ maximizing $W_n$ and pass to a fixed such $s\in T$
on a subsequence. Write $f^n_i=f_i^{d_{n,i}}$.
For every product $q$ at $s$ staying in $S$ we have the identity
$$
 \begin{aligned}
 l\cdot(\mathbb E_q f^n-p)
    &= l\cdot(\mathbb E_q g(s,a)-p)+\mathbb E_q z(t)-z(s)\\
    &\quad-\mathbb E_q[W_n(s)-W_n(t)] .                        \tag{7}
 \end{aligned}
$$
The subtracted term is nonnegative and by (6) is at least
$K_n\Pr_q(t\notin T)$ for some $K_n\to+\infty$.
For $T=S$ the latter bound is automatic.

## The two absorbing alternatives

Apply A at $s$ with current payoffs $p+\delta_n(f^n-p)$.
At each index this is a finite game, though the bounds can
depend on the index. Its limiting minmax vector satisfies
$\widehat P\ge p-\delta_n\eta_n\mathbf1$ by (2).

If bounded terminal experiments are obtained infinitely often,
take regret at most $1/n$ and failure probability at most
$1/(n(1+\|\widehat P\|_\infty))$. Transfer each as in A.
Travel to $s$ from any start and after each simulated live
transition. Travel only has to reach this one destination.
The simulated record collapses every live outcome to a return
and ignores all intermediate travel observations. Stop on the
first unsupported move in travel, paying original levels at
the successor, including the real reward at a terminal. At
a timeout or simulated failure use original levels at the
current state. The first kind of interruption has conditional
expected payment at most $p_i+\eta_n$ by the travel rule,
and the others pay at most $p_i$. At each simulated live
history the best reply value in the auxiliary experiment is
at least $\widehat P_i$ by its Bellman equation. Consequently
the backward induction of A incurs a single upper error
$\eta_n+\delta_n\eta_n$ across the entire experiment, including
under adaptive replies. The prescribed probability of all
timeouts can be made arbitrarily small after fixing the
bounded experiment. The prescribed difference due to the
changed failure payment vanishes by the choice of its mass.
Append L's identified punishments at original failure, take
sufficiently long horizons for each index and pass to a
convergent subsequence of the bounded simulated means. This
gives the asserted common target.

Otherwise for all sufficiently large indices take A's mixtures
of staying products with mean adjusted reward $m_n$ before
scaling and auxiliary mean $w_n=p+\delta_n(m_n-p)\ge\widehat P$.
Thus $m_n\ge p-\eta_n\mathbf1$. Averaging (7) bounds
$l\cdot(m_n-p)$ above uniformly, so positivity of $l$ bounds
each coordinate and $w_n\to p$. Each product used satisfies
$Q(s,q)\le w_n+\delta_n\eta_n\mathbf1$ by A's (5), since
on a live successor $P_i(t)\le p_i\le\widehat P_i+\delta_n\eta_n$.

The same average of (7) bounds the expected subtracted term
above uniformly. By (6) the mixture probability of a successor
outside $T$ tends to zero. Take mixtures of at most $|I|+1$
terms as in A, and a converging subsequence of weights and
products. Every term of positive limiting weight is eligible.
Therefore the limit of the mixture average of the first line
on the right of (7) is at most $-\gamma$ by (5). But its
left side after averaging is at least $-\eta_n\sum_i l_i$,
a contradiction. This proves the theorem.

## One-way travel in a nested game

There are two live states $s,t$, two players with actions
Wait, Go and L, R respectively, and the following successor
tables. Vector entries are terminals.
$$
\begin{array}{c|cc}
 s &\mathrm L&\mathrm R\\\hline
 \mathrm{Wait}&s&(1,0)\\
 \mathrm{Go}&(0,1)&t
\end{array}
\qquad
\begin{array}{c|cc}
 t &\mathrm L&\mathrm R\\\hline
 \mathrm{Wait}&t&(-1,0)\\
 \mathrm{Go}&s&(-1,0)
\end{array}
$$
Current payoffs are $(1,0)$ at $s$ and $(0,0)$ at $t$.
The first player can hold one by waiting at $s$, and R
forces the terminal $(-1,0)$ from $t$. Always waiting caps
the second player at zero. Thus $P(s)=(1,0)$ and $P(t)=(-1,0)$.
The target set is $T=D=\{s\}$. Go against L at $t$ gives
travel to $s$ at the required bounds. The only staying
product giving a transition from $s$ to $t$ is pure Go
against R. There $Q_2=1$, so reverse travel fails at every
tolerance below one. Both singletons are end components
inside the two-state end component. The game also admits a
direct solution by traveling to $s$ and then using Wait
against L. The example checks that the graph and level
conditions have genuinely changed.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All auxiliary games use the menus at the state under test.
The theorem does not require any public lottery.

**Next question.** Can the higher travel prices available
in [a smallest counterexample](CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md)
substitute for the common maxima when the players' highest
limiting levels occur at disjoint sets of states?
