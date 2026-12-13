# Agreement on successor lotteries

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
A single vote can control many different outcomes, even
when it cannot be separated into independent choices.
For example, at each state let three or more players
each name one project. On unanimity use the chosen
project's distribution on successors. Otherwise use a
default distribution. The number of projects and the
distributions are arbitrary, as are the signed current
rewards on all profiles. We prove uniform equilibrium
for these games. We allow overlapping groups of voters,
different voting rules at different states and sums of
rules. With a self-loop as default, two voters suffice.

The proof answers the question about the last table of
[A, additive transition laws](CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md).
Its mixture argument requires a rectangle of actual actions.
We obtain it by assigning one voter to block each project
that would change a discounted comparison by more than
the order of current rewards.

## Games and conclusions

There are finitely many players, states and actions, with
nonempty menus. Each stage the players choose simultaneously
and independently given the public history of realized
states and actions, with no other signal. The current reward
vector $g(s,a)$ at state $s$ and pure profile $a$ is real.
The next state $t$ is random. Designate some self-loops with
fixed perpetual payments $r(z)$ as terminals $z\in Z$.
Other states $S$ are live. Use A's outcome vector
$$
 X_s(a)=\left((\Pr(t=y\mid s,a))_{y\in S},
               \sum_{z\in Z}\Pr(t=z\mid s,a)r(z)\right).
$$

At a live state $s$ allow the following condition. Take
the additive representation from A
$$
                    X_s(a)=X_*+\sum_\ell Y_\ell(b_\ell),       \tag{1}
$$
with its full label convention. At index $\ell$ each
player $i$ has a finite nonempty set of labels. An actual
action specifies a distribution of labels at each index.
In (1) average each term over the product of the specified
distributions at that index. Every tuple of pure labels of
a player must have an actual representative specifying all
those point masses. Neither extra signals nor extra moves
are introduced. Each term can be singly controlled or
scalar as in A, or can be an agreement rule defined below.
Only the sum including $X_*$ has to give actual outcome
vectors.

### One agreement rule

Omit the index. A finite nonempty list of projects $j$
has voter sets $J_j$, each with at least two members.
For any two different projects, even if their
voter sets coincide, require
$$
                   |J_j\cap J_k|\ge2\qquad(j\ne k).
$$
A label of $i$ can vote for just one project $j$ having
$i\in J_j$, or abstain. For each $i\in J_j$ there must
be a label voting for $j$ and a label not voting for $j$.
Several labels can vote for the same project. Use
$$
                  Y(b)=\sum_j D_j k_j(b_{J_j}),              \tag{2}
$$
where the $D_j$ are fixed vectors. The scalar $k_j$ is
in $[0,1]$, attains one and is zero unless every member
of $J_j$ votes for $j$. Thus it permits dependence on
the particular labels giving unanimous approval. At most
one $k_j$ can be positive. Call this activation of $j$.
We can and do call a label an abstention if it never
occurs in a positive entry of its project's table.
This reclassification preserves all requirements.

Impose either of these conditions on the rule.

* At most one project has just two voters.
* Every voter has an abstention label.

There is also a **self-loop case** for the whole state.
Allow (1) with a single agreement rule, dropping both
bullet conditions, when $X_*$ is the outcome vector
of the certain return to $s$. In this case any number
of projects can use the same two voters. No current
payment restriction is imposed on returns.

### Theorem

A live end component is a nonempty set of live states
with a pure profile at each state keeping play in the
set surely, such that the union graph of all such
profiles is strongly connected. Mark any live states
$H$ with
$$
 C\subsetneq F\text{ live end components},\quad
 C\cap H\ne\varnothing\quad\Longrightarrow\quad
 C\cap H=F\cap H .
$$
Require (1) in one of the stated forms at each unmarked
live state. In particular one may take no marks and
allow arbitrary nesting.

Then there are fixed vectors $v(s)$ such that for every
$\epsilon>0$ some behavioral profile $\sigma$ and threshold
$N$ give
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for all starts $s$, $n\ge N$, players $i$ and behavioral
replacements $\tau_i$. Here $g_n$ is the expected average
of the first $n$ rewards.

Moreover in a game with the fewest live states among
all games failing somewhere, **no live state** has
any of the representations just allowed. One can work
throughout with fixed players and fixed menus.

## Two ways to block projects

In a rule satisfying a bullet condition we have the
following pure label choices.

1. For each player $i$ the opponents have a profile
   blocking all activations regardless of $i$'s label.
2. If every project $j$ has a designated voter $l_j$,
   there is a profile activating nothing at which
   any unilateral activation of any $j$ must be by
   $l_j$.

With abstentions throughout, all voters can abstain,
giving both facts since approval needs at least two
voters. Otherwise choose $h$ to be the unique project
of size two if present, and any project if none exists.
Every other project has at least three voters.

For 1 have all voters of $h$ vote for it except one
$v\ne i$ who refuses. Independently of $i$'s choice,
$h$ cannot activate. In every other voter set, at least
two members also vote on $h$. To avoid being blocked by
a fixed vote for $h$, this pair would have to consist
of $i$ and $v$, with $v$ voting for that other project,
say $k$. There is at most one such $k$. If this case
arises and no fixed vote for $h$ blocks $k$, then $k$
has a third voter outside $J_h$. Have that voter refuse
$k$. All unspecified choices can be arbitrary.

For 2 use the same arrangement with $v=l_h$, now
specifying **all** voters of $h$ other than $v$ to vote
for $h$. Only $v$ could activate $h$ by changing.
Every other $k$ is blocked by two votes for $h$ or by
one vote for $h$ and a refusal from $v$, except
possibly the one $k$ for which $v$ votes and
$J_k\cap J_h$ has just two members including $v$.
Then again use a voter outside $J_h$ to refuse $k$.
Thus no unilateral change can activate a different
project.

## Comparisons in a smallest failure

Suppose we have a failure with the fewest live states
and let $s$ be a live state with (1). Use the
independent-opponent levels from
[L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
$$
 P_i^d(s)=\min_{p_{-i}}\max_{\alpha_i}
       \mathbb E_{\alpha_i,p_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)],
 \qquad P_i(s)=\lim_{d\downarrow0}P_i^d(s),
$$
including $P^d(z)=P(z)=r(z)$. Here the opponents
use products. Write $L_i^d$ for the linear functional
on outcome vectors giving the expected successor
price $\mathbb E P_i^d(t)$. All linear combinations
of discounted levels and constants divided by $d$ have
extended limits, by semialgebraicity as in
[T](CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md).
Throughout, a strict loss means a loss divided by $d$
tending to positive infinity as $d\downarrow0$.
A tie means difference $O(d)$.

Recall two consequences of A's section on comparisons,
which use no decomposition of $X$.

* Suppose a fixed product $q$ admits gains at most $O(d)$
  in expected successor price for each player changing
  unilaterally, and each supported action against
  the other marginals preserves all live successor
  probabilities. Then every successor of $q$ is live
  and ties with $s$ for all players. Indeed $q$ is Nash
  for payments $P(t)$, and the discounted equation and
  bounded current payments give
  $\mathbb E_q P_i^d(t)\ge P_i^d(s)-O(d)$ as required
  in A's first fact.
* On a rectangle of actual pure profiles all giving
  only live successors tied with $s$, all Nash for
  payments $P(t)$ against unrestricted changes, define
  $$
    e_i(a)=\lim_{d\downarrow0}
     \frac{d g_i(s,a)+(1-d)L_i^d X_s(a)-P_i^d(s)}d .          \tag{3}
  $$
  These limits are finite. No distribution on this
  rectangle gives nonnegative mean $e$ to every player,
  by [the mixture lemma](CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md)
  applied to the separate pure profiles.

## Choosing a product at all indices

We first consider the rules with the bullet conditions.
For each player $i$ and project $j$ at one such index put
$\Delta_{ij}^d=L_i^d D_j$. Call $j$ opposed if some
**voter** $i\in J_j$ has $\Delta_{ij}^d/d\to-\infty$.
Designate one such voter for each opposed project.

* If any project is unopposed, choose one of them
  and take a pure label profile attaining $k_j=1$.
  A unilateral change cannot activate any other
  project because the two voter sets share at least
  two members. A nonvoter cannot change $k_j$.
  No voter gains more than $O(d)$ by decreasing it.
* If all projects are opposed, use choice 2 of the
  blocking argument. Only designated voters can
  activate their projects unilaterally, and such
  activation gives a strict loss.

These choices allow gains at most $O(d)$ at the index.
At the other types of indices use A's selections.
We give the details needed for combining the arguments.

* At a singly controlled index retain all labels tying
  with the maximum price contribution for the owner.
  Select any one. At a scalar index $D k$ with
  $0\le k\le1$ attaining both endpoints, a player is
  strict if $L_i^d D/d$ tends to either infinity.
  Without strict players choose any pure profile.
  With strict players of only one sign use a profile
  giving their preferred endpoint.
* With both signs, use a Nash product for the game
  in which each player maximizes $k$ or $-k$ according
  to sign, assigning either sign to the others.
  Every supported label preserves expected $k$ by
  indifference, hence the entire expected term.
  In all the cases above the gain available at the
  index is at most $O(d)$ for every player.

Take all choices independently across players and
indices and use pure tuple representatives. This
actual product $q$ satisfies the first comparison.
Indeed each supported action preserves the expected
outcome vector, and any unilateral change gains only
$O(d)$ summed over indices, also for actions specifying
distributions. In particular
$$
                  L_i^d\mathbb E_q X_s=P_i^d(s)+O(d).         \tag{4}
$$

### Testing one index against arbitrary opponents

Fix an index, player $i$ and any **fixed product** of
opposing labels at this index. Against this product
some pure label of $i$ must give at least the selected
expected contribution to $i$ minus $O(d)$. Otherwise
the best label gives a strict loss by finiteness and
the extended limits. Change just the opposing choices
at this index, keeping their other choices in $q$,
again using independent draws and representatives.
Every actual reply gives at most the best label
contribution here. At the other indices its possible
total gain is $O(d)$. By (4) even the best discounted
payment, including bounded current rewards, is then
strictly below $P_i^d(s)$ for small $d$. This is
impossible. The constant in $O(d)$ may depend on the
fixed opposing product.

At an agreement index, choice 1 of the blocking argument
therefore bounds each selected contribution from above
by $O(d)$. In particular for every unopposed $j$,
$\Delta_{ij}^d\le O(d)$ for **every** player, since
we could have selected that $j$. For its voters the
reverse bound holds by definition. For a nonvoter, fix
all voters at a profile giving $k_j=1$. If $j$ was
selected we still need a comparison from below with
zero. To get it, first observe that there is now also a
selection of contribution zero at the index.

Indeed use choice 2, designating any voter on each
unopposed project, keeping the designated voters on
opposed ones. Unilateral activation on an unopposed
project gains at most $O(d)$ by the upper bound just
proved. Thus this profile can replace the selection
in $q$ and again gives (4). Applying the one-index
test to this selection, with the voters fixed at
$k_j=1$ against a nonvoter $i$, gives
$\Delta_{ij}^d\ge -O(d)$. We have proved
$$
 \text{each unopposed }j\text{ satisfies }
                \Delta_{ij}^d=O(d)\quad\text{for all }i.        \tag{5}
$$
Use the zero selection at all agreement indices
from now on.

In the separate self-loop case we need neither
blocking choice. A pure label profile with $k_j=1$
for an unopposed $j$ still allows only $O(d)$ gains.
The first comparison gives (4), so (5) follows at
once since $L_i^d X_*=P_i^d(s)$. The one-index test
against the reference contribution zero also holds
directly by the discounted equation, whether or not
there is any unopposed project. It simply says the
best successor price against fixed opponents is at
least $P_i^d(s)-O(d)$.

At a scalar index with a strict player, the selected
expectation of $k$ is an endpoint as in A. Otherwise
the selected outcome vector is a strictly positive
mixture of those from replacing just this index by
its two endpoints. Both replacements must give only
live successors tied with $s$, since the selected
vector does. Their price difference $L_i^d D$ would
then be $O(d)$ for all $i$. Orient the selected endpoint
as zero, absorbing constants into $X_*$. Some strict
player prefers zero by the selection rule. Such a
player has a label forcing zero against all opponents,
since otherwise uniform independent opponents give
every label a fixed positive expectation of $k$,
contradicting the one-index test. Designate one such
player and retain only that player's forcing labels,
leaving all other players unrestricted there.

## Removing votes for opposed projects

At each agreement index, for each opposed $j$, delete
all votes for $j$ **only from its designated voter**.
At an index without opposed projects keep all labels.

We claim that each player retains a label. Otherwise
every label of some $i$ votes for a project in a
nonempty set $B$ of opposed projects assigned to $i$.
Use the following independent opposing choices. For
each opponent who votes on any project in $B$, put
full support on the labels voting for members of $B$
available to that opponent, and zero elsewhere.
All other opponents can use any fixed labels. No
project outside $B$ can activate. Indeed it shares
at least two voters with any fixed project in $B$,
hence at least one opponent who votes within $B$.
For each label of $i$ its project can activate with
positive probability, since the label occurs in a
positive entry and the other required voters give
positive mass to every label for that entry. Every
label thus gives a strict loss from zero. This
contradicts the one-index test. The restriction of the
opposing supports to votes within $B$ prevents a gain
on an unrelated project from offsetting these losses.

Take the resulting restrictions together with those
at scalar and singly controlled indices. At scalar
indices without strict players keep all labels.
At singly controlled indices only the owner was
restricted. At each index a pure profile of retained
labels allows gains in successor price contribution of
at most $O(d)$ against all changes. For agreement
rules, no opposed project can activate unless its
designated voter changes, in which case the effect on
that player is nonpositive for small $d$. Every other
project has (5). At scalar indices with strict players
only the forcing player can change the endpoint,
which cannot improve that player's contribution.

Let $R_i$ be the actual actions specifying distributions
supported on the retained menus at every index.
The rectangle $R=\prod_i R_i$ is nonempty by the
representative property. The same $O(d)$ gain bound
holds at each pure profile of $R$ by averaging and
summing. Each is Nash for limiting successor payments.
The first comparison applied separately to each such
pure profile ensures all its successors are live and
tie with $s$.

## The current payments

For every product $p_{-i}$ on the actual retained
opponents' menus we have
$$
                \max_{a_i\in R_i}e_i(a_i,p_{-i})\ge0.         \tag{6}
$$
First fix such a product with full support. If $i$
plays outside $R_i$, compare with one representative
of a retained tuple, using maximizing labels on the
indices controlled by $i$. At each index the outside
action can gain only $O(d)$, and at any index where
it puts positive mass on deleted labels the loss is
strict.

* At an index controlled by $i$ each omitted label
  loses strictly. At a scalar index with $i$ forcing
  zero, a nonforcing label gives positive expected
  $k$ because every other player's labels there
  remain available.
* At an agreement index each deleted vote for $j$
  has positive probability of activating $j$ against
  these opponents. Every other voter in $J_j$ retained
  every label voting for $j$ since a label votes
  for only one project. All required labels have
  positive marginal probability by the tuple
  representatives and full support. Different voters'
  choices are independent. The coefficient for $i$
  gives a strict loss. No project assigned to a
  different voter can activate, and all unopposed
  ones change the comparison by only $O(d)$.

The probabilities just used are fixed before $d$ varies.
Thus on every outside action the total loss divided
by $d$ tends to infinity. The comparison is for the
whole action of $i$, including any links among its
indices. Bounded current rewards cannot offset this
loss. A discounted best reply therefore belongs to
$R_i$ for sufficiently small $d$. Its payment is at
least $P_i^d(s)$ by the discounted equation. Subtract
this floor, divide by $d$ and take limits over the
finite menu as in (3) to obtain (6). Continuity extends
it to products without full support.

A Nash product in the finite game $e$ on $R$ gives
each player nonnegative expected $e_i$ by (6). Its
distribution on pure profiles contradicts the second
comparison, proving the local exclusion.

## Preservation for existence

Take a smallest failure within the stated class.
We use the same reductions as in A at an unmarked
state. Making a solved state terminal at its solution
acts linearly on every remaining outcome vector,
discarding a mark if needed. End components on the
remaining states existed before, so the marked condition
persists. This gives the reset argument excluding any
solved live state. The other reductions for the first
comparison replace entries into the removed state by
a fixed distribution of endpoints. Again the map on
each remaining outcome vector is linear. Applying it
to $X_*$, all vector coefficients and all singly
controlled terms preserves (1) and (2). In particular
a certain self-loop at a remaining state is unchanged.
Rewards need no preservation. As in A each reduced
live end component lifts by adjoining the removed
state if any staying profile there could enter it.
The fixed rule then exits into that component surely,
so the paths lift. This preserves strict inclusions
and marked intersections.

In the second comparison the mixture lemma uses only
separate pure profiles here. Replacing all profiles
at the selected state by one of its laws preserves
the class by constancy and cannot introduce an end
component. Its elimination uses the same reductions.
Thus every smaller game needed at an unmarked state
has solutions by minimality. The local contradiction
applies there. If all states are marked there is no
proper nesting, so
[the nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
applies. This proves existence.

## Examples and boundary

* The table of certain successors
  $$
        \begin{pmatrix}s&t\\ z&s\end{pmatrix}
  $$
  at $s$ is the self-loop case. Reverse the columns
  to make agreement select $t$ or $z$. With $s,t$
  live and $z$ terminal, the theorem permits completely
  unrestricted play at $t$ by marking only $t$.
  A explains why its original representation fails
  at $s$ for these binary menus.
* With four voters, give each three-person subset
  a project. Each voter names one project containing
  that voter. Use the distribution of a unanimously
  approved project, if any, and an arbitrary default
  distribution otherwise. Each pair of voter sets
  intersects in two members. No abstention or
  self-loop is needed. One can take separate such
  choices in several entries of a fixed weighted
  average, with different groups and any current
  payments on the full tuples.
* To see why the argument distinguishes two voters,
  use two projects, no abstentions and disagreement
  leading to a live state $b$ with zero payments
  forever. Agreements lead respectively to terminals
  paying $(2,-1)$ and $(1,-2)$. All current payments
  at $s$ are zero. The limiting successor game has
  no pure Nash product. The row player prefers to
  match, the column player to mismatch. In the unique
  Nash product the column player uses the first label
  with probability $1/3$ and the row player with
  probability $2/3$, by indifference. Either supported
  row choice changes the chance of reaching $b$
  relative to that product. Neither player faces
  opponents able to block all agreements. The limiting
  levels at $s$ are $(2/3,-2/3)$, different from the
  default. This example only obstructs the comparison.
  Playing this Nash product once already solves it.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All representations use the actual menus.

**Next question.** With two voters and an arbitrary
default, can one use the dependence of the mixing
probabilities on the default continuation payment
to lift bounded experiments? Even in the last example
a fixed product at the original levels need not be
Nash when the default becomes more valuable.
