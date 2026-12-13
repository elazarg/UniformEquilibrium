# Uniform equilibrium with additive transition laws

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
A state can have many possible successors, and several
players may control their probabilities simultaneously.
Here is one class with uniform equilibrium. Each player
makes a list of choices in one action. Nature then
selects one entry of the lists with fixed probabilities.
That entry determines a lottery between two distributions
on successor states, with odds depending arbitrarily on
all the players' choices in that entry. Alternatively an
entry can give one player a choice among any number of
distributions. The players need never learn which entry
was selected. The current rewards can depend on all
choices together.

We prove a more general additive version. It uses
[B, the two-successor proof](CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md)
to combine different pure transition laws on a restricted
product of menus. The restriction must still allow
each **actual player** to achieve a discounted comparison,
including when a player affects many entries of the sum.

## Model and condition

Take finite nonempty player, state and action sets.
The players choose simultaneous independent behavioral
actions conditional on public histories of realized states
and action profiles, with no other signal. At $s$ a pure
profile $a$ gives a signed current reward vector $g(s,a)$
and a law on the next state $t$. Designate terminals
$z\in Z$ with self-loops and constant perpetual rewards
$r(z)$. Let $S$ consist of the other, live states.
Use the outcome vectors
$$
 X_s(a)=\left((\Pr(t=y\mid s,a))_{y\in S},
                \sum_{z\in Z}\Pr(t=z\mid s,a)r(z)\right).
$$

At one live state, omitting $s$ from the notation, use
the following condition. There is a finite list of
indices $\ell$ and finite nonempty label sets $B_{i\ell}$,
allowing singletons. In the simplest form player $i$'s
menu is the Cartesian product of these sets with
$a_i=(b_{i\ell})_\ell$. Require
$$
                   X(a)=X_*+\sum_\ell Y_\ell(b_\ell),       \tag{1}
$$
where $b_\ell$ is the profile of labels at index $\ell$.
Each $Y_\ell$ is of one of two types.

* It depends only on the label of one designated player
  and can be vector valued without restriction. Take
  all other label sets here to be singletons, or ignore
  their labels.
* It has the form $D_\ell k_\ell(b_\ell)$ for a fixed
  vector $D_\ell$ and a scalar table $0\le k_\ell\le1$
  attaining both zero and one. Constant terms can be
  put into $X_*$.

Only the sum has to describe actual outcomes. One can
use different representations at different states.

We allow the following generality in the menus. Each
actual action $a_i$ specifies for each $\ell$ a
distribution $\tau_{i\ell}(a_i)$ on $B_{i\ell}$.
Require that every tuple of pure labels of $i$ can
be selected simultaneously by an actual action
that gives the corresponding point masses. Choose
one such representative for each tuple. Require
(1) with each summand averaged over the product
of the specified distributions at that index. Thus
duplicate actions and other actions represented by
mixtures are allowed with arbitrary current rewards.
These distributions only describe the arrays.
The actual action labels remain public, and the
game draws no extra public labels. In expectations
under independent actions the same formula holds
using each player's marginal distribution of labels
at each index, even if one player's choices across
indices are correlated.

## Conclusions

A live end component is a nonempty live set with
at least one pure profile keeping play in the set
surely at every state, such that the combined graph
of **all** such profiles is strongly connected.
Mark any set $H\subseteq S$. Suppose (1) holds
at each unmarked live state and
$$
 C\subsetneq F\text{ live end components},\quad
 C\cap H\ne\varnothing\quad\Longrightarrow\quad
                         C\cap H=F\cap H .
$$

**Theorem.** There are fixed vectors $v(s)$ such
that for each $\epsilon>0$ some behavioral profile
$\sigma$ and threshold $N$ satisfy
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for all starts $s$, horizons $n\ge N$, players $i$
and unilateral behavioral replacements $\tau_i$.
The payoffs are expected averages of the first
$n$ rewards. In particular all states may satisfy
(1), with no condition on nesting.

In addition, in any game failing somewhere with
the fewest live states, **no** live state satisfies
(1). Even without a given factorization, this forces
at every live state a player whose unilateral changes
span at least two independent directions of outcome
differences and whose effect depends on other players'
actions. We prove this last consequence below.

## Comparisons at the state

Call the stated payoff property from one start a
solution there. First work in an unrestricted game
with the fewest live states among failures somewhere.
There is no solved live state, since otherwise one
can make it terminal at its solution and reset on
first arrival as in
[E, elimination](CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md).

Use the independent-opponent levels of
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
including $P^d(z)=P(z)=r(z)$,
$$
  P_i^d(s)=\min_{p_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,p_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],
  \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s).
$$
The opponents use products. All linear combinations
of discounted levels and constants, divided by $d$,
have extended limits by semialgebraicity as in
[T, discounted spread](CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md).

Suppose $u$ satisfies (1). Say a successor ties with
$u$ when $P_i^d(t)-P_i^d(u)=O(d)$ for every player.
We need the following two facts.

**First.** Suppose a product $q$ at $u$ is Nash for
payments $P(t)$, and against the others' marginals
every supported action of each player preserves the
probabilities of all individual live successors.
Suppose also, for some finite $C$, that
$$
       \mathbb E_q P_i^d(t)\ge P_i^d(u)-Cd
                      \quad(i\in I,\ d\text{ small}).         \tag{2}
$$
Then all its successors of positive probability are
live and tie with $u$. Indeed if it has positive
terminal probability, E applies by the positive
terminal case of T (3). If all successors are live
but one fails to tie, then T (4)–(5) hold because
the expected absolute difference divided by $d$
diverges for some player. T's convex comparison and
redirection give a contradiction. These facts in
E and T do not require collinearity.

**Second.** Consider a product of nonempty subsets
of the actual action menus at $u$. Suppose every
pure profile $a$ in this rectangle gives only
live successors tied with $u$ and is Nash for $P(t)$
even allowing changes outside the rectangle. Put
$$
 e_i(a)=\lim_{d\downarrow0}
        \frac{\mathbb E_a[d g_i(u,a)+(1-d)P_i^d(t)]-P_i^d(u)}d.
                                                               \tag{3}
$$
These limits are finite. There cannot be a probability
distribution on the rectangle with nonnegative mean
$e$ in all coordinates. This is B's mixture lemma,
applied to the separate pure profiles, which meet
its three conditions.

## Selecting labels

For each $i$ apply to the outcome vector the linear
functional taking a scalar product of the live
probabilities with the live prices $P_i^d(y)$ and
adding the $i$th terminal contribution. Its value
is the expected successor price for $i$. Denote its
values on $Y_\ell$ by $V_{i\ell}^d$ and on $D_\ell$
by $\Delta_{i\ell}^d$. At a scalar index the
contribution is thus $\Delta_{i\ell}^d k_\ell$.

At an index controlled by one player $i$, retain
all labels of that player for which
$$
       \max_b V_{i\ell}^d(b)-V_{i\ell}^d(b_{i\ell})=O(d).
$$
Here only the designated label matters. There is
at least one such label by finiteness and existence
of the extended limits. On every omitted label the
loss divided by $d$ tends to positive infinity.
Select any retained pure label.

At a scalar index call a player strict there if
$\Delta_{i\ell}^d/d$ tends to positive or negative
infinity, using the corresponding sign.

* With no strict player select any pure profile
  of labels there.
* With strict players of just one sign select a
  pure profile attaining their preferred endpoint.
* With strict players of both signs take a Nash
  product in the label game in which each player
  maximizes or minimizes $k_\ell$ according to sign,
  giving either sign to each remaining player.

Take all selected label choices independently across
players and indices and use the representatives of
the resulting tuples. This yields an actual product
$q$. Consider every such selection, allowing all
the indicated choices at the indices controlled by
one player and those with no strict player. At the
other scalar indices we may hold one selection fixed.

For every $i$, any change of that player's whole
action improves expected successor price by at most
$O(d)$. At indices controlled by $i$ this follows by
selection. At scalar indices where $i$ is strict,
$i$ maximizes the contribution exactly for small
$d$, and elsewhere the entire range of the
contribution is $O(d)$. Summing gives the assertion
even for changes affecting many indices, including
actions represented by mixtures of labels. Thus
$q$ is Nash for limiting successor payments and
satisfies (2) by the discounted equation and bounded
current rewards.

Each supported action preserves the expected outcome
vector. At an index with mixed labels each supported
label gives exactly the same expected $k_\ell$ by
indifference in the signed game. All other selections
are pure. Hence the first fact above applies. Every
successor at any of our selections is live and ties
with $u$.

### Strict scalar indices use endpoints

Fix a scalar index $\ell$ with a strict player.
If the selected expectation of $k_\ell$ were
interior, fix all other selections and consider
the outcome vectors obtained by changing this
index alone to its two endpoints. Both are
actual expected outcome vectors since the required
tuples have representatives. The selected vector
is a strictly positive mixture of them. Thus both
give only live successors tied with $u$, by
nonnegativity of successor probabilities and
affinity of total terminal mass. Their expected
prices for every player differ by $O(d)$, whereas
the difference is $\Delta_{i\ell}^d$. This is
impossible. So the selected expectation is an
endpoint.

Orient the table so this endpoint is zero, replacing
$k_\ell$ by $1-k_\ell$, $D_\ell$ by $-D_\ell$ and
adjusting the constant if necessary. Some strict
player $j$ there prefers zero. That is,
$\Delta_{j\ell}^d/d\to-\infty$ in the new orientation.
We claim that this player has a label forcing zero
against every other label profile at this index.

If not, replace just the opposing marginals at this
index by uniform marginals. Leave all their other
selections unchanged, using independent labels and
representatives as before. This is a legitimate
product of the actual opponents. Now every label of
$j$ gives expected $k_\ell$ at least some fixed
$\eta>0$. For every possible reply by $j$ the expected
price contribution at this index is therefore at
most $\eta\Delta_{j\ell}^d$, down from zero. The
total improvement available at the other indices
is only $O(d)$ by their unchanged marginals and
the label comparisons. Since the original selection
has expected price $P_j^d(u)+O(d)$, the entire
discounted best payment would be at most
$$
          P_j^d(u)+O(d)+(1-d)\eta\Delta_{j\ell}^d
                                    < P_j^d(u)
$$
for all sufficiently small $d$. This contradicts
the discounted equation. Choose one such forcing
player at each strict scalar index.

## The restricted current game

Use the retained labels at indices controlled by a
single player. At each strict scalar index restrict
the chosen forcing player to all that player's
forcing labels, leaving every other label available.
Leave all labels available at scalar indices without
strict players. Let $R_i$ be all actual actions whose
specified distributions are supported on the resulting
menus in every index. All combinations of retained
pure labels still have representatives in $R_i$.

Every pure profile in $R=\prod_i R_i$ has only live
successors tied with $u$. Indeed at the strict scalar
indices the outcome contribution is the previously
selected endpoint. At the other indices expand the
label distributions into pure choices. By additivity
the resulting outcome vector is a convex combination
of the expected outcome vectors of the selections
above. This reasoning uses only separate marginals
at the indices. In particular no correlation between
labels of the same actual player can change the
conclusion.

Every such profile is also Nash for $P(t)$ against
all actual changes. At a strict scalar index a change
by the designated forcing player can only increase
$k_\ell$ from zero and its limiting coefficient
for that player is nonpositive. No other player
can move this endpoint alone. A chosen single-player
label maximizes its owner's limiting comparison.
At the remaining indices all relevant limiting
coefficients vanish. Thus the second fact above
applies to the array (3) on $R$.

We show nonetheless that for every $i$ and every
product $p_{-i}$ on the restricted opponents' menus
$$
                 \max_{a_i\in R_i} e_i(a_i,p_{-i})\ge0 .     \tag{4}
$$
First fix a product with full support on these menus.
Any reply outside $R_i$ loses, compared with a suitable
reply in $R_i$, an amount whose ratio to $d$ tends to
positive infinity in expected successor price.

To check this, at the singly controlled indices of
$i$ use maximizing labels in the comparison reply.
When the outside action gives positive probability
to an omitted label the scaled loss diverges. At
every strict scalar index where $i$ is the designated
forcing player, use a forcing label. If the outside
action assigns positive probability to a nonforcing
label there, its expected $k_\ell$ is strictly positive.
Indeed all the opponents' labels at that index remain
available as part of restricted pure tuples. Each
opponent assigns them positive marginal probabilities
by full support on $R_{-i}$ and the representative
property, and the opponents are independent. The
strictly positive expectation is fixed before $d$
varies. Its negative coefficient divided by $d$
diverges in magnitude. Where another player forces
the endpoint, $i$ cannot change it. All remaining
effects of $i$ at scalar indices are $O(d)$.
These comparisons can be made together since a
single actual action represents the required tuple.
At least one of the strict losses occurs for an
outside action.

By bounded current rewards and finiteness a discounted
best reply therefore belongs to $R_i$ for all small
enough $d$ at this fixed opposing product. The
discounted equation gives a best payment at least
$P_i^d(u)$. Subtract it as a floor, divide by $d$
and pass to (3) to get (4). Extend by continuity
to every restricted opposing product. The choice
of small $d$ need not be uniform over products.

A Nash product of the finite game $e$ on $R$ now
has nonnegative expected $e_i$ for every $i$ by
(4). Its distribution on the actual pure profiles
contradicts the second fact. This proves the local
exclusion.

## Existence and preservation

Suppose a failure within the stated class has the
fewest live states. The reductions used above also
apply to any unmarked state satisfying (1) in this
class. We check this explicitly.

* Making a solved state terminal at its solution
  applies a linear map to each remaining outcome
  vector. It preserves (1) by applying that map to
  every term. The labels and representatives are
  unchanged. End components still present were
  already present, and we discard the removed mark
  if any. As in E, reset then rules out a solved
  live state.
* E and T at an unmarked state replace transitions
  into it by a fixed distribution on retained states
  and terminals. This again maps the other outcome
  vectors linearly, including the terminal contributions.
  The new current rewards are unrestricted. Each
  reduced live end component lifts by adjoining the
  removed state if any pure profile staying in that
  component could enter the removed state. In that
  case the fixed rule exits there into the component
  surely. Its positive support profiles stay in the
  enlargement. Thus paths lift, and using all staying
  profiles preserves inclusions. The marked intersections
  are unchanged. This applies also to every fixed penalty
  in T.
* In the mixture lemma of B we use only separate
  **pure** profiles at the unmarked state. Replacing
  the law there on all profiles by one such law
  preserves (1) by constancy, and all live end
  components of that auxiliary game were original
  ones. Changing the current rewards has no effect
  on (1). Its constant-state E reduction is again
  covered by the preceding check.

Thus the smaller games used in the two facts have
solutions by minimality. If an unmarked state exists
we have just obtained a contradiction. If all are
marked, proper nesting is impossible and
[the nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
gives solutions. This proves existence.

## A test without auxiliary labels

For each player $i$ let $W_i$ be the span of all
unilateral differences
$$
              X(a_i,a_{-i})-X(a'_i,a_{-i}).
$$
Say players $i,j$ interact in the outcome vector
if some mixed second difference is nonzero. That is,
for some fixed remaining actions and some choices
of $a_i,a'_i,a_j,a'_j$,
$$
 X(a_i,a_j)-X(a'_i,a_j)-X(a_i,a'_j)+X(a'_i,a'_j)\ne0.
$$
If every player interacting with anyone has
$\dim W_i\le1$, then (1) holds.

Indeed make the graph of these interactions and
take its connected components. A unilateral difference
of a player is independent of every coordinate
outside that player's component, by vanishing of
the mixed second differences. Starting at a fixed
base profile, change the components one at a time.
The total change is the sum of the changes of each
component with all others at the base profile.
Singleton components give singly controlled terms.
Each interaction gives a nonzero vector in
$W_i\cap W_j$, so in each nonsingleton component
all the spans coincide and are one-dimensional.
Its change is in this line, by varying the players
one by one. Shift and rescale the scalar coefficient
to have range in $[0,1]$ with both endpoints reached,
absorbing the constant into $X_*$. Each player
needs labels in just its own component. This proves
(1) and hence the necessary interaction stated
after the theorem.

## Examples and limits

* With one entry for each player and only that
  player deciding it, (1) permits a random choice
  of controller with prescribed probabilities.
  Each can specify any action-dependent successor
  law. The transition kernel is the corresponding
  weighted sum. The action profile is public and
  only the next state is drawn. The proof does not
  condition play on a separately observed controller.
* Take two players, each choosing two bits at $s$.
  On the first pair of bits use $t$ when both are
  one and $s$ otherwise. On the second pair use a
  terminal $z$ when both are one and $s$ otherwise.
  Use the average of the two indicated distributions.
  Both players affect both terms and may change
  both bits at once. The outcomes include a point
  mass at $s$ and the two half mixtures of $s$ with
  $t$ and with $z$. Their live probabilities are
  affinely independent. Neither player controls
  transitions alone. With $s,t$ live and $t$ the
  only mark the theorem allows arbitrary play at
  $t$ and arbitrary signed current payments at both
  states.
* Joint availability of pure tuples matters. Give
  each player just one bit and take the table of
  certain successors
  $$
           \begin{pmatrix}s&t\\ z&s\end{pmatrix}
  $$
  with the same live and terminal designations.
  It has a nonzero mixed second difference and three
  affinely independent outcomes. In (1) a player
  with two actions can have at most one index with
  more than one label, by joint availability. If
  these indices are different, there is no mixed
  second difference. If they agree, the interaction
  would have to be in one scalar term with all other
  terms constant, contradicting affine independence.
  Thus arbitrarily splitting the same action into
  several indicators does not put a table in the class.
  This is a limitation of the decomposition only.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
We have used the actual action menus, with no extra
players or action padding.

**Next question.** When the labels are linked, can
a change at one index be offset by changes at others
in a way that preserves the discounted comparison?
Even the last table permits two independent directions
of change for the same binary choice as the opponent
varies.
