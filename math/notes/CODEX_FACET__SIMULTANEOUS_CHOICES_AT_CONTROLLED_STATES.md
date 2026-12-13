# Simultaneous choices at controlled states

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Suppose one player determines the transition law at a state,
but **every** player may choose an action affecting every
current reward, including the controller's. Can we still
remove the state? We prove that we can. The controller
can vary from state to state. The proof also allows some
states with joint control.

The key is to have each of the other players protect a
discounted lower bound against **every** action of the
controller at once. This permits choosing a pure action
for the controller even when all Nash equilibria of the
discounted one-stage comparison require mixing between
different transition laws.

## Setting and first consequence

Take finite nonempty sets of players, states and actions.
At each stage the players act simultaneously, randomizing
independently conditional on the public history of states
and realized action profiles. There is no other signal.
A pure profile $a$ at state $s$ gives a signed reward vector
$g(s,a)$ and a successor law on $t$. Terminals $z\in Z$
have self-loops and fixed perpetual payments $r(z)$.
Write $S$ for the remaining live states.

A live end component is a nonempty subset of $S$ with
some pure profile at each of its states keeping play there
surely, such that the combined transition graph of **all**
these profiles is strongly connected. A state has a single
controller if some player $c$ determines the entire successor
law by their action alone.

**Theorem.** Mark any subset $B$ of the live states. Suppose
each unmarked live state has a single controller. Suppose
also that whenever $C\subsetneq F$ are live end components
and $C\cap B\ne\varnothing$, we have $C\cap B=F\cap B$.
Then there exist fixed vectors $v(s)$ such that for every
$\epsilon>0$ some behavioral profile $\sigma$ and threshold
$N$ satisfy
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})
              \le g_{n,i}(s,\sigma)+\epsilon
$$
for every start $s$, horizon $n\ge N$, player $i$ and
unilateral behavioral replacement $\tau_i$. The payoffs
are expected averages of the first $n$ stage rewards.

Thus one can allow **one completely unrestricted state in
each live end component**, with arbitrary simultaneous
stage games at the other states subject only to single
control of the transition. We will give a more general
test for the unmarked states as well.

## A finite game observation

Take any finite one-stage game with expected payoffs $U_i$.
Fix a player $c$. Write
$$
       m_i=\min_{p_{-i}}\max_{a_i} U_i(a_i,p_{-i}),
$$
where the minimization uses independent opponents.
There is a product $q$ of the players other than $c$ such
that
$$
      U_i(a_c,q)\ge m_i
                   \quad(i\ne c,\ \text{every pure }a_c).    \tag{1}
$$
In particular, choosing a pure best reply of $c$ to $q$
makes the expected payoff at least $m_i$ for **every**
player, with $c$ pure.

To prove (1), fix $i\ne c$ and the marginals $p$ of all
players except $c,i$. Form the matrix with entries
$U_i(a_i,a_c,p)$. Against each mixed action of $c$ some
row gives at least $m_i$ because these opponents are a
product. By the finite minimax theorem a mixture of rows
gives at least $m_i$ against **all** columns. The set
of such mixtures is nonempty, convex and compact. Its
graph is closed as $p$ varies, by the finitely many
continuous weak inequalities. Take the product of these
correspondences on the product of the noncontrollers'
simplexes. Kakutani's fixed point theorem gives (1).
With no other players (1) is empty.

The choice to hold out just one player matters. With
two held out, a joint mixture of their columns could
correlate their actions and invalidate the comparison
with $m_i$. We give a strict example below.

## The rule needed at one state

Use the levels from
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P_i^d(z)=P_i(z)=r_i(z)$,
$$
 P_i^d(s)=\min_{p_{-i}}\max_{a_i}
  \mathbb E_{a_i,p_{-i}}\big[d g_i(s,a)+(1-d)P_i^d(t)\big],
 \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
Let $A^d$ be the one-stage game in these brackets at
the state under consideration and $A^0$ the game paying
$P(t)$, with current rewards ignored.

We use [the elimination proof](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
(**E**). After the selection of its rules the proof
requires just the following properties of a fixed product
$x$ at each state being removed, on a common sequence
$d\downarrow0$. Write $h_x$ for its probability of
a terminal.

* The product is Nash for $A^0$ and every supported
  unilateral action preserves each live successor
  probability against the opposing marginals.
* For every player
  $$
          A_i^d(x)\ge P_i^d(s)-o(d+h_x).                     \tag{2}
  $$

Indeed the first property yields E (2) by the limiting
Bellman equation, and every supported action preserves
the owner's expected contribution from terminals by
subtracting the identical live contributions. The
second property is E (3), uniformly over finitely many
states and players. E uses these properties in its
closed-class argument, the discount comparison for the
game of trips and the two ways of lifting a solution.
The Nash condition at **positive** $d$ in E is used to
produce these properties. We now produce them directly.

At $s$ fix $c$. Let $H$ be a nonempty set of pure actions
of $c$ such that for each $a_c\in H$ both conditions hold.

1. The probabilities of the individual live successors
   are independent of all the other players' actions.
2. For every $i\ne c$ the expected terminal contribution
   $$
         \sum_{z\in Z}\Pr(z\mid s,a)r_i(z)
   $$
   is independent of $i$'s own action with everyone
   else's actions fixed.

For a single controller the whole menu qualifies.
The restrictions need only hold on the specified actions
in $H$.

Take products $q^d$ satisfying (1) for $U=A^d$. Thus
$m_i=P_i^d(s)$. Suppose along a sequence tending to zero
there are choices $a_c^d\in H$ with
$$
 \begin{aligned}
  A_c^d(a_c^d,q^d)&\ge P_c^d(s),\\
  \max_{\alpha_c}A_c^0(\alpha_c,q^d)-A_c^0(a_c^d,q^d)
                   &\longrightarrow 0 .                    \tag{3}
 \end{aligned}
$$
Pass to a subsequence with $a_c^d=a_c$ fixed and
$q^d\to q$. Then $x=(a_c,q)$ satisfies both properties
needed in E. In fact (3) gives optimality of $c$ in
$A^0$, and all other players are indifferent in $A^0$
by the two conditions on $H$. The live probabilities
are fixed throughout, also under any supported
unilateral change. By (1) and (3) the products
$(a_c,q^d)$ give every player at least $P_i^d(s)$ in
$A^d$. Replacing $q^d$ by $q$ changes the current
term by $o(d)$, the live term by zero and the terminal
term by $o(1)$ if $h_x>0$ or zero otherwise. This
proves (2).

In particular for a single controller choose a pure
best reply in $A^d$ to $q^d$. It satisfies (3) by the
definition of $P_c^d(s)$ and uniform convergence to
$A^0$. The other players need not be best replying
to this pure choice in $A^d$.

## Local exclusion and proof of existence

In a game failing somewhere with the fewest live states,
**no live state has a single controller**. More precisely,
for each live state and choice of $c,H$ as above there is a
$\rho>0$ such that for all sufficiently small $d>0$,
all $q^d$ satisfying (1) for $A^d$, and all $a_c\in H$,
$$
 A_c^d(a_c,q^d)<P_c^d(s)
 \quad\text{or}\quad
 \max_{\alpha_c} A_c^0(\alpha_c,q^d)-A_c^0(a_c,q^d)
                         \ge\rho .                          \tag{4}
$$
Otherwise use the sequence in (3) at this one state.
By E, either some live state is solved directly, or
a solution at a live start in a strictly smaller game
yields a solution at a live start in the original.
Minimality supplies the smaller game's solutions and
excludes even one solved live state, since that state
could be made terminal at its solution and play reset
there on first arrival.

There is a further restriction for an action in $H$
with positive terminal probability. Such an action
cannot be optimal for $c$ in $A^0$ against **any**
product of the other players. Indeed if it were,
the first property for E would hold immediately.
The limiting payoff would dominate $P(s)$ by Nash,
so uniform convergence and $h_x>0$ give (2) directly.

For the existence theorem we give a condition involving
only the game arrays. At an unmarked state choose
$c,H$ as above. For a vector $v$ of arbitrary **scalar**
prices at the live states put $v(z)=r_c(z)$ and write
$$
        U_v^d(a_c,q)
            =\mathbb E_{a_c,q}[d g_c(s,a)+(1-d)v(t)] .
$$
Require for every $v$ and every product $q$ of players
other than $c$
$$
 \begin{aligned}
 \max_{a_c\in H}U_v^0(a_c,q)
        &=\max_{a_c}U_v^0(a_c,q),\\
 \max_{a_c\in H}U_v^d(a_c,q)
        &\ge \min_{p}\max_{a_c} U_v^d(a_c,p)
                                   \quad(0<d<1),             \tag{5}
 \end{aligned}
$$
where $p$ ranges over independent opponents. The last
test is equality of the two minmax values with and
without restricting $c$ to $H$, since the left side
is tested for all $q$. It suffices to use all sufficiently
small $d$ uniformly in $v$. A single controller always
passes (5) using the whole menu.

**Extended theorem.** The existence theorem holds if
each unmarked live state passes this test for some
$c,H$, also allowing different choices at different
states.

To see this, take $q^d$ from (1) and maximize $A_c^d$
over $H$ against $q^d$. The second line of (5) at
$v=P_c^d$ gives the first line of (3). The first line
of (5) at $v=P_c$ and uniform convergence give the
second line of (3). Pass to a common subsequence
at all unmarked states.

Now suppose a failure in this class has the least
possible number of live states. It has no solved live
state. Indeed when converting such a state to a terminal
at its fixed solution, the conditions on $H$ at the
other unmarked states persist. The additional terminal
contribution on each specified action is independent
of the other players' actions by the old live law
condition. Every new price assignment in (5) extends
to the old set by giving the removed state its solution
coordinate. Restrict the marks to the remaining states.
Every remaining live end component was an old one,
so the graph condition persists too. The reset argument
of E applies.

Use E with the fixed rules just obtained at all
unmarked live states. If they have a closed class or
if there are no marks, E gives a solved live start
directly. Otherwise the game of trips retains the
marks. Its live end components cannot be properly
nested. As proved in E, adjoining all the intermediate
states visited with positive probability on all staying
profiles lifts each component to an original one,
preserving inclusion and recovering the reduced
component on intersection with $B$. Proper nesting
would violate the graph condition on marks. The
[nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
gives solutions in the reduced game. E lifts a solution
to some original live start, again a contradiction.
This proves both theorems.

## Examples and limits

**The earlier Nash test can fail at every state.**
Take two players and two live states $s,t$. At each
state both players choose 0 or 1. Player 1 gets one
on a match and minus one otherwise. Player 2 gets the
opposite amount. The next state is $s$ on player 1's
action 0 and $t$ on action 1. The discounted levels
are zero since the zero vector solves the discounted
equations. In $A^d$ at either state the unique Nash
product has both players fair. Player 1 can change
the successor law within support. Thus E's one-stage
Nash test fails at both states, and marking both
violates the graph condition since $\{s\}$ and
$\{s,t\}$ are end components. In (1) take player 2
fair. Player 1 can be prescribed 0 with both lower
bounds met exactly. At $d=0$ both are indifferent.
The new theorem needs no marks here.

**Joint control.** Suppose $c$ can send play to either
$s$ or $t$ with respective actions Left and Right,
each giving $c$ zero currently. A third action Propose
lets player 2 (distinct from $c$) determine whether
play goes to $s$ or $t$. On rejection go to $s$ and
give $c$ minus one. On acceptance go to $t$ and give
$c$ one. All other current payoffs are arbitrary.
Neither player controls this transition alone. Take
$H$ to consist of Left and Right. Their maximum at
zero discount weight dominates every mixture of
the two prices. At positive weight their maximum is
$(1-d)\max(v(s),v(t))$. Against rejection the full
maximum is exactly this, proving (5). Against acceptance
with equal prices, Propose strictly improves the
discounted payoff over both actions in $H$. Thus this
example allows a strictly profitable excluded action
in the discounted comparison.

**Why (1) protects against a single player.** Let two
other players choose bits, and let $i$ choose a bit
as well. Pay $i$ one unless all three bits agree,
in which case pay zero. At independent opposing
probabilities $p,q$ of one, the best expected reward
is $1-\min(pq,(1-p)(1-q))$. The smaller product is
at most $1/4$ by bounding it by the geometric mean,
with equality at two fair bits. Thus $m_i=3/4$.
No mixture of $i$ gives more than $1/2$ against both
diagonal pure opposing pairs, as the two payments
sum to one. Requiring protection against both other
players simultaneously fails even for this table.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proof uses the actual menus throughout.

**Next question.** Can the protected product be chosen
while also allowing a second player to change the live
law, by requiring protection against just the combinations
of their actions that are needed for the two level
comparisons? The diagonal example rules out using all
combinations in general.
