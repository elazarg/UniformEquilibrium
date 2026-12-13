# Differentiating stationary comparisons

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
In a finite stochastic game suppose terminal payments have the
form $b_i+c_i R$ for a common scalar $R$. The coefficients can
have either sign or vanish. Suppose each player with $c_i>0$
has no trap as defined below, and there is at least one such
player. Then **every start has a uniform equilibrium payoff**.
In particular one player can prefer higher $R$ and arbitrarily
many others lower $R$, with the trap assumption only on the
first player. Live payments may be signed. The terminal
restriction concerns rewards alone. The transition laws can
have any dimension and the end components can be nested.

The proof also applies to a potential on stationary profiles.
It only has to work for **one** strictly positive distribution
of starting states. We give a finite test using unilateral
changes. At the end we derive an obstruction for games
without this potential.

The idea comes from [T, charges for time](CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md).
At charge $\delta$ use stationary comparisons that price the
expected duration $D$ at $\delta D$. Even though $D$ can
diverge, on a differentiable selection the derivative of a
bounded quantity is exactly $-D$. This rules out a persistent
loss from the charge.

## Game

There are finite nonempty sets of players, states and action
menus. Conditional on public history players randomize
independently and choose simultaneously. Realized actions
and states are public with no other signal. At $s$ a pure
profile $a$ pays a signed current vector $g(s,a)$ and gives
a law $K_s(a)$ on the next state $t$. Terminals $z\in Z$
pay $r(z)$ forever by self-loops. Let $S$ be the other
states, called live, assumed nonempty, and $M\ge1$ bound
absolute payments.

A solution from a state is a fixed vector $v$ such that for
each $\epsilon>0$ some behavioral profile $\sigma$ and
threshold $N$ satisfy
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(\tau_i,\sigma_{-i})\le g_{n,i}(\sigma)+\epsilon
$$
for every $n\ge N$, player $i$ and unilateral behavioral
replacement $\tau_i$. These are expected averages of the
first $n$ payments. Solutions combine by the public initial
state.

Use the levels of
[L, live payoffs](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
with products for the opponents and $P_i^d(z)=P_i(z)=r_i(z)$,
$$
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
   \mathbb E_{\alpha_i,q_{-i}}
       [d g_i(s,a)+(1-d)P_i^d(t)],\qquad
 P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
A trap for $i$ is a nonempty $A\subseteq S$ with $P_i$
constant there, say $l$, such that at each $s\in A$ some
product of opponents makes every pure reply either stay
in $A$ surely or give $\mathbb E P_i(t)<l$.

Choose constants $c_i$ with $c_j=1$ for some player $j$.
Require absence of traps for each $i$ with $c_i>0$.
In the scalar case we can rescale $R$ and all coefficients
to make $c_j=1$. By
[F, forcing termination](CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md),
uniform mixing by $j$ forces arrival in $Z$ in bounded
expected time against arbitrary opponents. This follows
by deleting states successively. In every nonempty live
set there must be a state where against each pure opposing
profile some move of $j$ can leave the set. Otherwise pick
opponents holding the set and restrict to states of maximal
$P_j$ in it to get a trap. Thus even giving each action of
$j$ a fixed positive probability floor gives geometric tails
in blocks of $|S|$ stages.

## A potential on stationary products

A stationary product array $q$ is **proper** if from each
live state it reaches $Z$ almost surely. Let $D_s(q)$
be its expected number of live stages from $s$, and
$U_i(s,q)$ its expected terminal payment. For a strictly
positive probability row $\alpha$ on $S$ write $D(q)$
and $U_i(q)$ for their averages with these weights.
They are rational functions on the proper domain, by
inverting $I-K(q)$ with $K(q)$ the live submatrix.
Properness is equivalent to invertibility here by the
finite chain decomposition. All derivatives below vary
probabilities within the corresponding simplexes.

For a player with $c_i=0$, assume $U_i(q)$ is unchanged
by any change of that player's stationary policy with
both endpoints proper. Fix this player at any pure
stationary policy. Let $\mathcal Q$ denote the proper
domain after these fixings. It includes all remaining
profiles where $j$ uses full support. For $c_i\ne0$ put
$W_i=U_i/c_i$. Suppose there is a bounded function
$\Phi$ on $\mathcal Q$ such that
$$
 \Phi(q')-\Phi(q)=W_i(q')-W_i(q)                             \tag{1}
$$
whenever $q,q'\in\mathcal Q$ differ only in the stationary
policy of player $i$ with $c_i\ne0$.

**Theorem.** These conditions for some $\alpha$ imply a
solution at every start. In the scalar case use the expected
terminal $R$ for $\Phi$, so (1) follows at once. It suffices
even that on each pure profile with positive probability of
reaching a terminal in one step the **conditional expected**
terminal payments have the given affine form, with $R$ a
number for that profile and state. Indeed under any proper
array average over the last live state and profile.

### A finite test

Take a reference array $p\in\mathcal Q$ fully mixed for
all unfixed players. For each pair of unfixed players test
whether the sum of changes of $W_i$, each using the player
$i$ making the change, vanishes around every four-step
rectangle. Vary first one player's whole stationary policy,
then the other's, then undo the changes in the same order.
It suffices to test fully mixed arrays of the unfixed
players. This amounts to polynomial identities after
clearing the denominators and eliminating one probability
per simplex.

Necessity follows by (1). For sufficiency move from $p$
to a fully mixed $q$ one player at a time and sum the
changes. Interchanging adjacent players does not affect
the sum by the tests. To compare arrays differing in
one player put that player last. This proves (1) there.
For arbitrary $q\in\mathcal Q$ put $j$ last in the formula
for the sum. All intermediate arrays before this last
change are proper by the full support at $p_j$. Thus the
formula gives a bounded rational function smooth locally
on the proper domain, including relative to the simplex
faces. Taking limits from fully mixed arrays proves (1)
everywhere, using common approximations for the unchanged
policies. The requirement on the zero coefficients is
also a rational identity test by the same approximation
in the domain before fixings. In particular we may use
this smooth version of $\Phi$ whenever (1) holds.

## Comparisons at positive charges

For each $\delta>0$ take a proper $q$ as in T with
net values $v_i(s)=U_i(s,q)-\delta c_iD_s(q)$, extended
by $r_i$ on terminals. Thus at live states
$$
 v_i(s)+\delta c_i=\mathbb E_{q_s}v_i(t)
       =\max_{\beta_i}\mathbb E_{\beta_i,q_{s,-i}}v_i(t).
                                                               \tag{2}
$$
We explain why we can keep the zero coefficient policies
fixed and choose comparisons satisfying
$$
 \delta D_s(q)\le 2M+\delta L_0,\qquad
 v_i(s)\ge P_i(s)\quad(c_i\le0),                              \tag{3}
$$
where $L_0$ bounds expected duration under uniform mixing
by $j$ against arbitrary opponents.

At a proper array let $F_s(q)$ be the expected visits to
$s$ from $\alpha$, the $s$ entry of $\alpha(I-K(q))^{-1}$.
For a variation $b$ of player $i$ at state $s$ only,
with entries summing to zero, differentiation of the
prescribed first-step identity gives
$$
 \partial_{s,i,b}(U_i-\delta c_iD)
    =F_s(q)\sum_{\beta_i}b(\beta_i)
                       \mathbb E_{\beta_i,q_{s,-i}}v_i(t).
                                                               \tag{4}
$$
Indeed only the row at $s$ has an explicit variation
with the next values frozen. Propagating this row's
effect through the inverse gives (4). The same formula
holds for one-sided feasible directions. For $c_i=0$
the left side vanishes by hypothesis even for a small
move toward any pure action, since properness is open.
As $F_s(q)\ge\alpha_s>0$, every reply ties. This applies
also before imposing optimality on any other player.

For completeness restrict $j$ at first to mix a fraction
$\rho>0$ of the uniform policy into each marginal, with
$0<\rho<1$. With the fixed policies left alone, update
all other marginals to maximizers of expected next net
values over their respective domains. Values are continuous
by properness. Kakutani applies on these products of
compact convex sets, since maximizing correspondences
have nonempty compact convex values and closed graphs.
At a fixed point the first-step bounds hold with the
restricted maximum for $j$. Iterating them for the uniform
alternative of $j$ gives
$$
          -M-\delta L_0\le v_j(s)\le M-\delta D_s(q).
$$
For any $i$ with $c_i\le0$ respond at each history by
maximizing expected next $P_i$. These levels form a
submartingale by the limiting Bellman equation. Arrival
is almost sure under this response because $j$ uses
the floor. The expected terminal reward is at least
$P_i(s)$, and any subsidy only adds to it. Iterating
the one-step bounds proves the other inequality in (3).
At fixed parameters all these iterations have geometric
tails and bounded values.

Take a subsequential limit as $\rho\downarrow0$ at
fixed $\delta$. The uniform expected duration bound
for the prescriptions gives a common geometric tail
by Markov's inequality in blocks, using the bound from
every state and stationarity. Hence the limit is proper
and (3) passes to it. Approximating each pure action of
$j$ by its constrained version gives (2).

## Removing the charge

For $0<\delta<1$ select such arrays $q(\delta)$
semialgebraically. The proper domain, the fixed policies
and (2)–(3) are finite real conditions with the constants
held fixed. Use semialgebraic choice and one-variable
regularity as in L, restricting to a sufficiently small
interval $(0,\delta_0)$ so the selection is continuously
differentiable with constant supports. All the $v_i(s)$
are bounded by (3) and have limits $v_i^0(s)$ there.

At every such $\delta$ and each unfixed player $i$, the
derivative in the direction of that player's policy
velocity alone satisfies
$$
       \partial_i W_i(q)[q'_i]=\delta\,\partial_i D(q)[q'_i].
                                                               \tag{5}
$$
Indeed (4) is zero for each row velocity by (2), since
only supported actions vary and they tie. Divide by
$c_i$, of either sign. Equation (1) replaces the left
side by the derivative of $\Phi$ in the same direction.
Sum (5) over players, using zero velocity for fixed
policies, to obtain
$$
 \frac{d}{d\delta}\big(\Phi(q(\delta))-\delta D(q(\delta))\big)
                      =-D(q(\delta)).                         \tag{6}
$$
This calculation uses only stationarity of the objective
in the directions of supported actions. There is no
assumption that the selected profiles optimize $\Phi$.

The function differentiated in (6) is bounded by
boundedness of $\Phi$ and (3). Thus $D(q(\delta))$ is
integrable at zero. In particular
$\liminf_{\delta\downarrow0}\delta D(q(\delta))=0$,
since a positive lower bound would give a divergent
logarithmic integral. Semialgebraicity gives the limit,
so strict positivity of $\alpha$ yields
$$
                       \delta D_s(q(\delta))\to0
                                  \qquad(s\in S).              \tag{7}
$$

We have $v^0\ge P$. For $c_i\le0$ use (3). For $c_i>0$
let $q^0$ be the limiting products and use (2) in the
limit. If $\Delta=\max(P_i-v_i^0)>0$, take the states
of this gap with highest $P_i$. For every pure reply
against $q^0_{s,-i}$ there,
$$
            \mathbb E P_i(t)\le\mathbb E v_i^0(t)+\Delta
                                  \le P_i(s).
$$
Equality forces all successors to have the same gap
and then the same highest level. These live states
would be a trap.

Put $d_*=\max_s D_s(q(\delta))$. Run the stationary
prescription to termination or until
$N=\lceil\sqrt{d_*/\delta}\rceil$ stages, declaring
failure on a live stop. Ignore current rewards in
this experiment and pay $r$ on termination or $P$
on failure. Prescribed failure probability is at most
$d_*/N\to0$ by (7). The prescribed payment from $s$
tends to $v^0(s)$ by boundedness and (7). Under any
behavioral replacement by $i$, (2) iterated to this
bounded stop gives upper bound
$$
           v_i(s)+|c_i|\delta N+\|v-v^0\|_\infty ,
$$
since $P\le v^0$ and terminal payments are unchanged.
This tends to the same target. L's identification
and punishment argument as applied in T now gives
the solutions. In brief, assign a deviator on failures,
with unconditional probability of wrong assignment
against any replacement bounded by $2(|I|-1)$ times
the square root of prescribed failure probability.
On a correct assignment use the uniform punishment
at the state reached. For each experiment take all
horizons sufficiently large compared with its duration
bound and the punishment thresholds. The short tails
and the initial prefix then have vanishing weight.
This proves the theorem.

## An obstruction from the same derivative

Drop (1). Keep the charge hypotheses and take all $c_i$
nonzero for simplicity. Fix a game with an unsolved start
$o$. We give a finite set of necessary conditions involving
pure stationary policies and their possible successor maps.
In this section take $D_o,U_i(o,\cdot)$ from $o$ alone.
The construction of (2)–(3) does not require (1) and
the same semialgebraic selection works. Write
$$
                w=\lim_{\delta\downarrow0}\delta D_o(q(\delta)).
$$
We have $w>0$. Otherwise the proof of $v^0\ge P$ and the
deadline proof with $D_o$ in place of $d_*$ solve $o$.

At every state and player retain the eventually supported
actions. Give each retained action a positive coefficient
$h_{s,i}(a_i)$ and a rational exponent $l_{s,i}(a_i)\ge0$
by the leading terms
$$
 q_{s,i}(a_i)=h_{s,i}(a_i)\delta^{l_{s,i}(a_i)}(1+o(1)),
 \qquad
 \delta q'_{s,i}(a_i)/q_{s,i}(a_i)\longrightarrow l_{s,i}(a_i).
                                                               \tag{8}
$$
These are the usual one-variable semialgebraic asymptotics.
For the logarithmic derivative one can also use existence
of its extended limit and integrate on $[\delta,2\delta]$
to identify it from the leading term. In each marginal
the coefficients at exponent zero sum to one.

Draw independently at each live state a pure profile with
these stationary probabilities and a successor with its
specified law. A forest is a realization with no directed
cycle among live states. In it $o$ leads to a definite
terminal, paying $R_i$ to $i$. For any realization put
$$
  L_i=\sum_{s\in S} l_{s,i}(a_i(s)),\qquad L=\sum_i L_i.
$$
On the forests of minimum $L$ put probabilities proportional
to the product of all the selected $h$ and all the transition
probabilities. Consider only positive transition probabilities.
Use $\mathbb E_*$ and $\operatorname{Cov}_*$ for this law.

Also use a second collection. Choose one live state $b$ as
an extra root. Draw the same data **except** at $b$ and
require no cycle and that $o$ lead to $b$, allowing $o=b$.
Omit the missing row from $L_i,L$ and the product.
Minimize $L$ over the entire second collection including
the choice of $b$, again normalizing the corresponding
products on the minimizers. Denote this expectation by
$\mathbb E_\dagger$.

**Necessary conditions.** The minimum exponent of the
second collection is the first minimum minus one. The
ratio of their normalizing sums, second over first,
is $w$. Moreover
$$
 \operatorname{Cov}_*(R_i,L_i)
       =c_i w(\mathbb E_\dagger L_i-\mathbb E_* L_i),
 \qquad
 \sum_i\frac{\operatorname{Cov}_*(R_i,L_i)}{c_i}=-w<0.          \tag{9}
$$
In particular the minimum forests carry different terminal
payments from $o$. If all terminal payments have the given
affine form, the sum on the left is the covariance of $R$
with a constant $L$, providing a second proof of the
scalar conclusion when no coefficient vanishes.

### Forest formulas and proof

Let $A$ be the sum of the actual probability products over
all forests and $A_i$ the same sum weighted by $R_i$.
Let $B$ be the sum of the products with a missing row
over the second collection. Then
$$
          A=\det(I-K(q)),\qquad
          U_i(o,q)=A_i/A,\qquad D_o(q)=B/A.                   \tag{10}
$$
For the first equality expand the determinant by row
multilinearity over the independent choices. A realization
with a cycle has dependent rows since the corresponding
rows sum to zero. For an acyclic realization ordering
the states by distance to termination gives determinant
one. For the terminal mean use Cramer's rule replacing
column $o$ by the expected one-step terminal contributions.
Again expand in the rows, using the realized payment on
an edge to a terminal and zero otherwise in the replaced
column. Cycle rows still sum to zero. On a forest the
deterministic system gives the terminal payment reached
from $o$. This proves the numerator formula.

For duration the right hand side is the all-ones column.
Split it into unit columns indexed by $b$, then expand
in all rows except $b$, whose entries outside the replaced
column are immaterial in that determinant. Equivalently
treat $b$ as immediately going to a terminal with reward
one and every other terminal reward as zero. The previous
calculation gives exactly the test of reaching $b$ without
a cycle anywhere. This proves (10).

Since $\delta B/A\to w>0$, the assertions on powers
and coefficients follow by (8) and positivity. Let
$\mathcal D_i$ differentiate in player $i$'s policy
direction $\delta q_i'$, all other policies frozen.
By (8) the logarithmic derivative in this direction
of each probability product tends to the corresponding
$L_i$. Differentiating the finite sums and ratios gives
$$
 \begin{aligned}
 \mathcal D_i U_i(o,q)&\longrightarrow
                                   \operatorname{Cov}_*(R_i,L_i),\\
 \delta\mathcal D_i D_o(q)&\longrightarrow
                         w(\mathbb E_\dagger L_i-\mathbb E_* L_i).
 \end{aligned}
$$
Here the factor $\delta$ outside the derivative is held
fixed. By (4) applied from $o$ and indifference in (2),
the first expression equals $c_i$ times the second
before taking limits. This proves the first identity
in (9). Sum after dividing by $c_i$ and use the difference
of the two minimum exponents to obtain the second.
These are necessary tests. In particular the leading
terms alone need not produce the Nash comparisons.

## Checks and scope

Take two live states and three players $j,k,m$. Player $j$
can Wait, Move to the other state or Cash. The other
two players each choose No or Yes. Cash has priority and
terminates at $(0,0,0)$. Otherwise two Yes choices together
terminate at $(1,-1,-1)$. In all other cases follow Wait
or Move. Live rewards are $(0,-1,-1)$. The levels are
$(0,-1,-1)$ at both states. For $j$ use Cash and opponents
always saying No. For either opponent the other two players
can keep play live forever at payoff $-1$ by Wait and No.
There is no trap for $j$ by Cash, whereas each opponent
has a trap on the live pair. Both singletons and the pair
are end components. The scalar theorem applies.

In T's necessary configuration at charges $(1,-1,-1)$
one can take both live prices zero, $w=1$, terminal mean
$(1,-1,-1)$ at both states, and Move with two No choices.
The joint switch to two Yes choices supplies the whole
exit law. Both changes alone stay and tie. Thus the balance
and travel tests alone permit these data even though
(9) excludes a positive scaled duration on any such
branch of actual comparisons. In this example Cash
immediately with both opponents saying No also solves
both starts.

For a potential beyond affine terminal rewards, first
let $j$ choose which of two disjoint copies of this
game to enter at an extra live state, with no influence
of the other players there. Add a constant two to $k$'s
payments throughout the second copy, leaving all other
payments unchanged. Keep the original live payments
at the extra state. The extra state cannot belong to
a trap for $j$ unless there is a trap within the copies,
and Cash there excludes one. Under every proper policy
the additional expected terminal payment to $k$ from
$\alpha$ is twice the probability of starting in or
entering the second copy. This is independent of $k$'s
policy. Thus the expected terminal payment of $j$ is
still a potential in (1) with the same charges. The
terminal vectors now have affine dimension two.

The fixed-menu target inspected is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The comparisons change the auxiliary objectives only.
All implementations use the given action menus.

**Next question.** Can the exponents and coefficients in
(9) be forced to be incompatible with the one-step
comparisons when the terminal payoffs have two independent
directions? In (9) only the sum of the exponents is fixed
on the minimum forests. Cancellation for one common scalar
uses this fact essentially.
