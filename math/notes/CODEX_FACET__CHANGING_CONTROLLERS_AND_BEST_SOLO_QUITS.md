# Changing controllers and best solo quits

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
We prove existence under a condition on the best solo
quits in a region. The controllers may vary by state,
including players who can quit at other states.
The main issue is that the large payment used to
discipline one controller can raise the value of
another's continuation. We use two payment scales and
a bound on the time needed to revisit a state.

## The result

Consider a finite stochastic game as in
[the solo exit proof](CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md)
(**S**). All player, state and action sets are finite
and nonempty. Actions are simultaneous and independently
randomized given the public history of states and realized
actions, with no further signal. There are signed current
payments $g(s,a)$ and a random successor $t$. Designated
terminals are self-loops with fixed perpetual payments
$r(z)$. The other states are live. Use the original
independent-opponent levels
$$
 P_i(s)=\lim_{d\downarrow0} P_i^d(s),\qquad
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
    \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)].
$$

Let $H$ be a nonempty collection of live states. At
each state of $H$ use one of two specifications.

* At a **passive** state every profile stays within $H$
  surely. All profiles are retained.
* At an **active** state the profiles staying live are
  exactly a product of nonempty continuing menus. All
  other profiles terminate surely. An action outside
  a continuing menu is a quit. Choose a controller $i=i(s)$
  and mark a nonempty proper subset of this controller's
  continuing actions. Against every pure combination of
  continuing opponents, each mark and each controller
  quit, if any, gives $\mathbb E P_i(t)<P_i(s)$.
  Retain all continuing profiles without marks. They
  must stay in $H$ surely.

Assume no proper nonempty subset of $H$ admits a
retained profile at each of its states keeping play
in that subset surely. For example the retained profiles
can all induce the same irreducible chain, or implement
a tour through the states with different waiting times.
No restriction is imposed on where the marks go.

Consider only solo quits obtained by changing a retained
profile at an active state to a quit of a **noncontroller**.
Use the expected terminal vector for each such pure profile.
Let $J$ be the players who can make such a quit somewhere
in $H$. For each $j\in J$ let $D_j$ be the largest own
payment in this list of $j$'s solo quits over all of $H$.
Assume there is a state and a quit of $j$ as a noncontroller
there giving $D_j$ against **every** combination of
the others' retained actions at that state. This is
automatic when there is only one retained profile at
each active state. Other quits may have variable payments.

On $J$ draw an arrow $j\to k$ for $k\ne j$ if a solo
quit of $k$ in the list gives $k$ exactly $D_k$ and
gives $j$ strictly less than $D_j$.

**Theorem.** If this graph is acyclic, each $s\in H$
has a fixed vector $v(s)$ such that for every $\epsilon>0$
there are a behavioral profile $\sigma$ and a threshold
$N$ satisfying
$$
 \|g_n(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{n,j}(s,\tau_j,\sigma_{-j})\le g_{n,j}(s,\sigma)+\epsilon
$$
for all $s\in H$, $n\ge N$, players $j$ and unilateral
behavioral replacements $\tau_j$. Here $g_n$ is the
expected average of the first $n$ payments. Profiles
combine by the observed start. The game outside $H$
can be arbitrary. In particular after solving $H$ one
can substitute its solutions as terminal payments as
in [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md).
There is no comparison on simultaneous quits or on
the payoffs when a mark meets a quit.

## Strict inequalities and prices

Suppose a state $o\in H$ has no solution. If there are
no active states the theorem follows directly from
[the nonnested theorem](CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
(**F**) on $H$. Otherwise we can suppose that for every
listed best solo quit of $k$ and every $j\in J$ different
from $k$ with no arrow $j\to k$, the payment to $j$ is
**strictly above** $D_j$.

Indeed increase all nonquitters' terminal payments on the
listed solo quits by the same small $\delta>0$. Use a
copy of the terminal for each affected triple. This
adds no information before termination and the actions
at terminals are immaterial. Under any profiles or
replacements the expected averages change by at most
$\delta$ and each level changes by at most $\delta$,
by discounted comparison. The strict level gaps persist,
the $D_j$ and best profiles are unchanged and no arrow
is added. Choose $\delta$ small enough to preserve every
strict loss and failure at $o$. If the latter were
impossible, solutions along $\delta\downarrow0$ would
give original approximations with vanishing errors and
a convergent subsequence of targets, hence a solution.

Use this perturbed game as the original for the rest of
the proof. Fix $M\ge1$ bounding absolute payments and
$\Delta>0$ bounding the strict gaps from below. For
integers $K>2M$ change only the successor on marks at
active states to a new terminal recording the triple.
At a mark by controller $i$ give

* $P_i(t)$ to $i$ if no opponent quits, and $K^2$ to $i$
  if some opponent quits,
* $K$ to each continuing opponent and the original
  payment to each quitting opponent.

Keep the current reward. These payments dominate the
original successor levels. The new levels $P^K$ on $H$
are therefore at least $P$, by the comparison in S.
Restrict the modified game to $H$ and terminals. It
has solutions by F since the only possible live end
component is $H$.

## Experiments

The bounded hitting estimate in case 2 of S holds for
**every** target state in $H$. Under arbitrary play one
hits the target or terminates in a bounded number of
steps with probability at least $1/2$, by successive
deletion of states unable to stay outside the target.
Repetition gives a uniform bound $L$ on expected time,
independent also of $K$.

Use S's transfer at fixed $K$. A modified solution
implemented with vanishing probability of ever terminating
would transfer at its start. Indeed at the first mark
with a live original successor identify and punish using
L, and at a coincident quit pay only the original amount.
The prescribed change vanishes at fixed price. The
unconditional probability of wrong identification under
any replacement vanishes, and correct punishment costs
at most vanishing excess over the modified payment on
all sufficiently long horizons. In the transferred
profiles a fixed bounded first-hit history of $o$ has
probability bounded below along a subsequence by the
hitting estimate. The conditional finite tests there
have vanishing errors by C (3) as used in S, giving
a solution at $o$ by
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
This is impossible. Thus LM supplies S's bounded
experiments at every start in $H$.

We recall the exact properties used below. At each fixed
$K$ stop on termination or at a finite deadline with
failure payment $P^K$ while still live. Ignore stage
payments. Write $U$ for the prescribed conditional mean,
$B_j$ for the best unilateral payment, and $e$ for failure
probability plus $\sum_j(B_j-U_j)$, all conditional on
the current history. Let $X_s^K$ be the nonempty compact
set of limiting pairs $(w,\nu)$ of prescribed means
and terminating triple laws along experiments from $s$
with initial errors $e_0\to0$. Then $\nu$ is a probability
law with the original successor kernel conditional on
the terminating state and profile, and
$w\ge P^K(s)$ is its mean modified payment.

At internal nodes use $B$ on the children and write $D$
for total one-stage regret at the prescribed product.
The error decreases in conditional expectation by $D$,
so
$$
 \sum_u\Pr(u)D(u)\le e_0,\qquad
 \Pr(\text{ever }e>\eta)\le e_0/\eta .                         \tag{1}
$$
Here $u$ ranges over internal nodes. At live nodes with
$e\to0$ take limits at fixed $K$ as in S. The resulting
**exact representation** consists of a root pair in
$X_s^K$, a Nash product at the limiting child payments
and, on each supported retained branch, a child pair at
its state giving those payments. Indeed child errors
vanish on branches of positive limiting probability.
On unsupported branches the best values still dominate
the levels. All terminal payments are fixed even off
support. The product averages the supported child means
and laws to the root pair. Every pair has such a
representation by the defining experiments.

These facts allow two operations.

* A continuous weak inequality at all exact representations
  holds up to arbitrary positive error at nodes of small
  enough $e$, by compactness at fixed $K$. This also
  applies to any finite list of inequalities and closed
  conditions on the nodes by taking subsequences. When
  summing hazards we discard play at and after the first
  violation of the error threshold using (1), then let
  $e_0\to0$ before changing $K$.
* Starting from any pair, iterate representations on
  supported live branches to any finite depth. Prescribed
  expectations of the pair, including the terminal law,
  are preserved. One may stop at a target state or
  termination by the hitting estimate and boundedness
  at fixed $K$. No claim about the probability of ultimate
  termination under infinite iteration is needed.

## Bounding both kinds of large payment

At an active state let $m$ be the product probability
of a mark and $h$ that of at least one opposing quit.
Use $m=h=0$ at passive states. Write $\mu_i$ for the
mass in $\nu$ on marks by controller $i$ and $\mu$ for
their sum. Write $p$ for the mass on a mark with some
opposing quit. All order bounds below are uniform over
states, pairs and exact representations as $K\to\infty$.

At any internal active node, if
$$
                 h\le b=\Delta/(2(K^2+M)),
$$
each mark has regret at least $\Delta/2$ since
$B_i\ge P_i(s)$ and the expected payment against
continuing opponents is at most $P_i(s)-\Delta$.
Thus in an exact representation $m>0$ requires $h>b$.
Some opponent then has a supported quit giving at most
$M$, while continuing would give at least $Km-M$.
Consequently $m\le 2M/K$ in every representation.

By (1) use $m\le 3M/K$ at small-error nodes. Since
the simultaneous hazard is $mh$ by independence and
the total hazard $h$ sums with reach weights to at
most one, we get $p\le 3M/K$. Only those simultaneous
events can pay more than $K$, hence every $w_j=O(K)$.
Deviation by the controller to a mark gives at least
$K^2 h-M$, so $h=O(1/K)$ at all exact representations.
For large $K$ controller quits have pure regret at least
$\Delta/2$ there. They therefore have mass zero in
every $\nu$ by (1), using regret at least $\Delta/3$
at small-error nodes.

We claim that for **every** law
$$
                       \mu=O(1/K).                            \tag{2}
$$
Fix $i$. In an exact representation at a state controlled
by $i$ with $h\ge b$, some opponent $k$ gets $w_k\le M$
from a supported quit. On every terminal triple in its
law involving a mark by $i$ without opposing quits,
$k$ gets $K$. All other payments are at least $-M$.
Hence $\mu_i\le 2M/K+p\le5M/K$ for this pair.

In actual approximating experiments stop at the first
node controlled by $i$ with $h\ge b$. At small enough
conditional error the conditional probability of a
future or current mark by $i$ is at most $6M/K$ there
by the fixed-price compactness just described. The
probability of any earlier such mark is at most
$2e_0/\Delta$ by (1). Discard error violations by (1)
as well. Letting $e_0\to0$ and summing over $i$ proves
(2). The first occurrence matters because different
opponents can supply the upper bound at different nodes.

Now sum $mh$ as at most $O(1/K)m$, giving
$p=O(\mu/K)=O(K^{-2})$. Thus every coordinate is bounded
by $M+K\mu+K^2p=O(1)$ in absolute value. Apply deviation
to a mark and then sum $mh$ once more to get
$$
        h=O(K^{-2}),\qquad p=O(K^{-2}\mu)=O(K^{-3}).           \tag{3}
$$
In particular the $K^2$ payments make a vanishing total
contribution even though they bound the probability of
opposing quits.

## Charging marks to other players' quits

Let $\nu_j$ denote the mass on listed solo quits of
$j$, zero for players outside $J$. We prove
$$
                 K\mu_i\le C\sum_{j\ne i}\nu_j                \tag{4}
$$
with a constant independent of $K$ for all sufficiently
large $K$. We first show that $m=O(K^{-3})$ at exact
representations.

Write $\bar m$ for the supremum of $m$ in these
representations, and $a_K=\bar m+K^{-2}$. For each
$j\in J$ at the state giving its guaranteed best quit
one has $w_j\ge D_j-O(a_K)$ by deviating to this quit.
Indeed all opposing actions are retained except with
probability $O(a_K)$ by (3), and the quit keeps the
original payment. The same inequality holds at every
other state of $H$. Iterate representations until
hitting that state or terminating. Each step terminates
with probability $O(a_K)$ since the controller does not
quit. The expected number of steps is at most $L$,
so early termination has probability $O(a_K)$, and all
payments are at least $-M$.

If $m>0$, a supported opposing quit of some $j$ pays at
most $D_j+O(a_K)$ since against retained actions its
payment is at most $D_j$. There is also a supported
continuing action of $j$ since $h<1$. It pays $K$ on
a mark, and otherwise receives at least $D_j-O(a_K)$
in expectation. Indeed another opposing quit has
conditional probability $O(K^{-2})$ by independence,
and on every supported retained continuation the
preceding lower bound applies. Thus
$$
        m(K-D_j)\le C_1 a_K,\qquad
        (K-M)\bar m\le C_1(\bar m+K^{-2}).
$$
The constants are uniform since $J$ is finite. If
$J$ is empty no mark is supported and the latter bound
is automatic. Absorption of the $\bar m$ term gives
$\bar m=O(K^{-3})$.

Since $m>0$ requires $h>b$, we have $Km\le C_2 h$
at exact representations. For summation use the
following version. At actual nodes with small enough
error at fixed $K$ one has $m\le C_3 K^{-3}$. If
$h\ge b$ this gives $Km\le C_4 h$ with constants
independent of $K$. If $h<b$ use the total regret bound
in (1), at cost $2Ke_0/\Delta$ after summation. On
the same small-error nodes with controller $i$ the
probability of a listed solo quit is at least $h/2$
for large $K$. Indeed the controller uses a retained
action with probability tending uniformly to one,
independent of the opposing quits, and two or more
opponent quits have probability at most $|I|^2 h^2$
by independence, where $I$ is the player set.
Use (3) with an enlarged constant at these nodes.
Summing before the first error violation and letting
$e_0\to0$ proves (4).

### Which solo quits can occur?

The laws concentrate on listed solo quits as $K\to\infty$.
Marks have mass $O(1/K)$ and controller quits have
mass zero. The multiple opposing quit probability
is $O(K^{-2})$ after summation, using $h^2=O(K^{-2})h$
at the small-error nodes.

In fact they concentrate on listed **best** solo quits.
To verify the rate at a fixed state of a noncontroller
$j$, for each quit action $\beta$ let $L_\beta$ be
the expected shortfall $D_j-r_j$ on that pure quit
against the prescribed others, counting only combinations
of retained actions by the others. Here $r_j$ denotes
the expected terminal payment at the full profile,
so this is a nonnegative sum weighted by the others'
product probabilities. At an exact representation the
pure regret of $\beta$ is at least
$L_\beta-O(K^{-2})$ by the bound $w_j\ge D_j-O(K^{-2})$
and the probability of nonretained opposing actions.
At fixed $K$ this inequality with an enlarged constant
holds at small-error nodes by compactness. Multiply
by the probability of $\beta$ and sum with reach
weights. The total weighted regret vanishes by (1)
and the sum of the probabilities of using this quit
is at most one. Thus the total shortfall on listed solo
quits in any law is $O(K^{-2})$ by finiteness. Each
positive shortfall in the finite list has a fixed size,
proving the assertion.

## The contradiction

Uniformly for the pairs at all starts of $H$ we have
$$
                      K\mu\ge\gamma>0                         \tag{5}
$$
for all sufficiently large $K$. If not, take pairs
with $K\mu\to0$. Iterate to first hit of $o$ or
termination. By (3), the bound on $\bar m$ and the
expected hitting bound, $o$ is reached with probability
tending to one. By averaging the laws there are pairs
at $o$ still satisfying $K\mu\to0$. In these pairs
$K^2p\to0$ as well. Approximate at each fixed price
by an experiment with vanishing initial error, failure
probability $o(K^{-2})$ and terminal law within
$o(K^{-2})$ in total variation. In the original game
count live successors on marks as failures, paying
the original level there and on other live failures.
Use the actual payments upon real termination. No
unilateral best payment increases, and the prescribed
loss is at most a constant times $K\mu+K^2p+o(1)$.
Failure probability also vanishes. As in the proof
of S (2), identify and punish on live failures to
obtain a solution at $o$. This contradiction proves (5).

Let $A\subseteq J$ consist of those $j$ with $\nu_j$
bounded away from zero along some sequence of pairs
as $K\to\infty$. This set is nonempty by concentration
on best solo quits. If the graph is acyclic, take a
sink $j$ in the induced graph on $A$. By the best-reply
selection in S, there are pairs along a sequence with
$w_j\le D_j+O(K^{-2})$. Indeed at each fixed price in
a witnessing sequence some quit of $j$ has positive
mass. At nodes of its use select vanishing conditional
error and vanishing pure regret using (1) as in S.
The resulting exact representation has the quit as
a best reply, even if no longer supported. Against
retained opponents it pays at most $D_j$, and exceptional
opposing profiles have probability $O(K^{-2})$.

Pass to a subsequence of these new laws with convergent
laws and $K\mu_i\to\lambda_i$ for every player, possible
by (2). In the limiting law all probability is on best
solo quits by members of $A$. Let $G$ be its expected
original terminal vector. Then
$$
       D_j\ \ge\ \lim w_j
                  =G_j+\sum_{i\ne j}\lambda_i .
$$
Indeed simultaneous marks and quits have negligible
expected contribution by (3), while marks alone pay
$K$ to everyone except their controller. By the sink
condition and the initial perturbation, $G_j\ge D_j$
with strict inequality if any other player quits with
positive limiting probability. Thus only $j$ quits
in this limit and every $\lambda_i$ for $i\ne j$ is
zero. But then $\lambda_j=0$ by (4), contradicting (5).
This proves the theorem.

## Check with overlapping roles

Take two players and active states $s,t$, controlled by
players 1 and 2 respectively. Each controller can Advance
or Drop, the latter marked. If the other player stays,
Advance gives $(1,1)$ for the stage and moves to the
other active state, while Drop goes to a live fixed
self-loop paying zero to this controller and one to
the other player. Use separate self-loops for the two
controllers. The noncontroller can instead use either
of two quits. Against Advance they pay $(2,2)$ and
$(1,1)$ respectively. Against Drop either quit pays
the controller three and the quitter minus one.
Unspecified stage payments are zero.

Both players have level one at both active states.
Always Advance or Stay as appropriate gives the lower
bound in the limit. To cap a player, Stay when that
player controls, and Drop when the opponent controls.
This gives the upper bound, including against immediate
quits. Hence Drop gives a strict fall for its owner.
The retained transition is a two-cycle and $D_1=D_2=2$.
Both inferior quits hurt the other player relative to
two, but the graph using best quits has no arrows.
There is no fixed controller for both marks.

A direct solution prescribes Advance and an independent
probability $1/2$ of the better quit on each visit by
the noncontroller, otherwise Stay. The expected averages
approach $(2,2)$ by the geometric tail. The continuation
bound of two is preserved in expectation by any one-step
reply, since Drop yields $3/2$ in expected successor
payments and all other replies give at most two.
More explicitly use potential two at active states
and the perpetual payments elsewhere. Its expected value
cannot increase under any unilateral replacement, and
current payments are at most the current potential.
This caps every finite-horizon expected average at two.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The proof is ordinary mathematics only.

**Next question.** Can the estimate (4) be recovered
when some retained choices allow indefinite avoidance
of another state, so that a guaranteed best quit
there may be inaccessible?
