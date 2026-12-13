# Removing live transitions by local deviations

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can we eliminate a move from a high level region even
when the game permits it? We show that a one-stage test
allows simultaneous removal of live transitions. The
test compares a sum of one-stage regrets with the chance
of taking a removed transition. It works for products
arbitrarily close to never using that transition.

As an application, consider games in which at each state
the profiles keeping play live form one product of menus
and one controller chooses the live successor. If the
other players end play, suppose the controller's terminal
payoff is independent of which continuing action the
controller chose. We obtain uniform equilibrium for these
games, allowing arbitrary signed stage rewards, simultaneous
exits, changing controllers, different levels at every
state and nested end components. Other players' terminal
payoffs may depend on the controller's action.

## Model and conclusion

Take finitely many players, states and nonempty action
menus. Actions are simultaneous and conditionally independent
given the public history of states and realized actions.
There is no further signal. Each profile $a$ at a live
state $s$ gives a signed stage payment $g(s,a)$ and a
random successor $t$. Terminals $z$ pay $r(z)$ forever
with a self-loop. One can designate any such states as
terminals. The zero-player case is immediate.

A solution at $s$ means a fixed vector $v$ such that
for every $\epsilon>0$ one behavioral profile $\sigma$
and one threshold $N$ satisfy
$$
 \|g_n(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
for all $n\ge N$, players $i$ and unilateral behavioral
replacements $\tau_i$. Payoffs here are expected averages
of the first $n$ payments. Solutions combine by conditioning
on the observed start. Write
$$
 P_i(s)=\lim_{d\downarrow0} P_i^d(s),\qquad
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
     \mathbb E_{\alpha_i,q_{-i}}[d g_i(s,a)+(1-d)P_i^d(t)]
$$
with independent opponents, including $P_i^d(z)=r_i(z)$.
We use [L](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
for these levels, uniform punishment and identification,
and the finite tests of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).

## A local test for a cut

Select any nonempty set of triples $(s,a,t)$ of positive
probability with both states live. Replace each selected
transition by a transition to a fresh terminal paying
$u(s,a,t)\ge P(t)$ from the next period on. Keep the stage
reward and all other transitions. The terminal identifies
the triple, so all history information through the cut
is available. Let $M\ge1$ bound absolute payments, including
the new prices. Write $P'$ for the cut game's levels.

On the original live states we have
$$
                P'\ge P,\qquad P'=P\ \text{if }u(s,a,t)=P(t)
                                   \text{ on every cut}.       \tag{1}
$$
Indeed at discount $d$, keeping the new terminals but
using prices $P^d(t)$ there gives the original discounted
levels on live states by uniqueness of the discounted
fixed point. Changing terminal payments changes these
levels by at most the largest absolute change, by coupling
up to the first new stop or by constant upper and lower
barriers in the Bellman equations. Increasing payments
only increases the levels weakly. Now take limits.

For a product $q$ at a live state $s$ let $b_s(q)$ be
its probability of a new terminal and $c_s(q)$ that of
an original terminal on this step. Use the following family
of one-stage games at $s$.

* Pay the fixed terminal vector on every terminal branch.
* Independently for each uncut live branch $(s,a,t)$
  choose a vector $v(a,t)$ with $P'(t)\le v(a,t)\le M\mathbf1$.

Here the choices are parameters of the test, without any
random signal. Call the resulting expected payment vector
$W(q,v)$. Put
$$
  D_s(q,v)=\sum_i\left(\max_{\alpha_i}W_i(\alpha_i,q_{-i},v)
                                       -W_i(q,v)\right).
$$
Our condition is that at each source of a cut there be
**no** sequence of products and parameters with
$$
           b_s(q)>0,\qquad \frac{D_s(q,v)}{b_s(q)}\to0,
                 \qquad \frac{c_s(q)}{b_s(q)}=O(1).           \tag{2}
$$
Equivalently, for each finite $K\ge1$ there is $\delta_K>0$
such that at every state and all parameters
$$
         c_s(q)\le K b_s(q)\quad\Longrightarrow\quad
                        D_s(q,v)\ge\delta_K b_s(q).
$$
This equivalence uses finiteness of the states. The
condition uses only real inequalities in finite arrays,
including quantification over $K,\delta_K$. One can test
a larger range of parameters by replacing $P'$ with $P$
by (1). No positive lower bound on $b_s$ is required.

**Theorem.** If (2) is excluded, every solution of the
cut game from an original live state is a solution at
that state in the original game, with the same target.

### Summing the regrets

Fix one cut-game approximation at error $\epsilon$ and
a finite deadline $m$, with any initial live state. We
prove
$$
  \Pr(\text{reach a new terminal by step }m)
                   \le |I|\epsilon/\delta_K+1/K .             \tag{3}
$$
Use a common generalized limit of expected averages
as in LM. At each positive-probability public history $h$
write $V_i(h)$ for the prescribed conditional mean in
this evaluation, and at terminals use the fixed payments.
Thus the prescribed expectation of $V_i$ stopped at
arrival or at $m$ equals $V_i$ at the root, by finite
conditioning. All estimates below hold with one such
functional fixed.

In the finite tree stopped at arrival or $m$, let $B_i(h)$
be the best reply value against the given opponents,
with the following leaf rules. At terminals pay the
terminal vector. At a live leaf pay the better of $V_i(h)$
and $P'_i(t)$, allowing the first only at positive
prescribed probability. This gives
$$
       P'_i(t)\le B_i(h)\le M,\qquad
       B_i(\text{root})\le V_i(\text{root})+\epsilon .         \tag{4}
$$
The lower bound follows by backward induction using the
limiting Bellman inequality at every history, also off
the prescribed path. The upper bound at the root is LM's
finite test. Indeed one can follow any given deviation
through the deadline, then resume prescribed play on
the chosen positive-probability histories and on the
others secure the level up to arbitrarily small error
against the specified opponents. There are only finitely
many leaves, so the long-horizon Nash bound passes to
this finite test. This argument does not assume equilibrium
of the continuations.

At a preterminal history use its product $q$ and set
$v(a,t)$ equal to the vector of $B_i$ at the child on
each uncut live branch. This is allowed by (4). The
one-stage best value for $i$ equals $B_i(h)$ exactly.
Hence $D_s(q,v)$ is the sum over players of the differences
between this value and the prescribed conditional mean
of their respective child values. Telescoping over the
tree gives
$$
       \sum_h \Pr(h)D_{s(h)}(q(h),v(h))\le |I|\epsilon ,
$$
summing over internal histories, since prescribed leaf
values dominate the respective $V_i$. At histories where
$c_s\le Kb_s$ this pays for the new terminal probabilities
times $\delta_K$. Elsewhere $b_s<c_s/K$, and the total
weighted old terminal probability is at most one. This
proves (3). The argument charges regret even if play
returns to the same state an unbounded number of times
as accuracy increases.

### Transfer

Send $m$ to infinity in (3). Along approximations at
vanishing error the probability $\rho$ of **ever**
reaching a new terminal tends to zero, first fixing $K$
and then taking it large. In the original game play
as prescribed up to the first cut. Identify a deviator
on the countable disjoint histories of this first cut
by L and punish at the actual successor with uniform
error $\eta\downarrow0$. The prescribed expected average
changes by at most $2M\rho$. Under each replacement the
unconditional probability of a wrong assignment at a cut
is at most $2(|I|-1)\sqrt\rho$. A correct assignment
with $k$ stages left costs at most
$\eta k+2MN_\eta$ above the total cut payment since
$P(t)\le u(s,a,t)$, where $N_\eta$ is a common punishment
threshold. Thus the additional upper error on a horizon
$n$ is at most
$$
                 4M(|I|-1)\sqrt\rho+\eta+2MN_\eta/n .
$$
For each required accuracy take the approximation and
punishments first, then one sufficiently large threshold.
This proves the theorem.

## Removing individual actions from live play

Here is a test using only the original levels. At any
states mark individual actions of individual players.
Cut all live branches on any profile using at least one
mark, paying $P(t)$. Keep the menus themselves, with
the original terminal consequences of all profiles.

For an action $\alpha$ of player $i$ against a product
$v_{-i}$ at $s$, let $L(\alpha,v_{-i})$ be its **original**
probability of a live successor and put
$$
        J_i(\alpha,v_{-i})=\mathbb E_{\alpha,v_{-i}} P_i(t).
$$
**Corollary.** A sufficient condition for transfer is
that for every marked action and every product of opponents
$$
          L(\alpha,v_{-i})>0\quad\Longrightarrow\quad
          J_i(\alpha,v_{-i})<
                     \max_\beta J_i(\beta,v_{-i}).             \tag{5}
$$

Indeed suppose (2) holds at $s$ with $c_s\le Kb_s$ and
$k\ge1$ marks there. For at least one fixed mark $(i,\alpha)$
along a subsequence we have, writing $L=L(\alpha,q_{-i})$,
$$
      q_i(\alpha)L\ge b_s/k,\qquad
      q_i(\alpha)(1-L)\le c_s,\qquad L\ge1/(1+kK).
$$
The first inequality uses a union bound, allowing overlapping
marks. The marked action pays exactly $J_i$ while the best
reply pays at least the right side of (5), by (1).
The regret $D_s$ is at least $q_i(\alpha)$ times their
gap. By compactness (5) gives a uniformly positive gap
at $L\ge1/(1+kK)$, contradicting (2). This test permits
ties at products with zero chance of live play.

In particular, in a counterexample minimizing the number
of live states and then the number of positive live triples,
**every individual action with some live outcome must be
a best reply for successor levels at some independent
opponents giving that action positive live probability**.
Otherwise mark just that action. The smaller game has
solutions from all starts, so the theorem contradicts
failure. More generally (2) must be possible at some
source for every nonempty cut with every choice of its
prices at least $P(t)$. This strengthens
[the stopping test](CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md)
in a different direction from using common prices near
a minimizing vector.

### When a fall requires real termination

Suppose at $s$ all profiles either stay live surely or
terminate surely and the staying profiles form one
rectangle. Let a continuing action $\alpha$ of $i$ give
expected original level at most $P_i(s)-\Delta$ for
some $\Delta>0$ against every pure combination of
opposing continuing actions. Cut its live branches,
using $P_i(t)$ for $i$ and arbitrary fixed prices
$u_j\ge P_j(t)$ for the others.

In a smallest counterexample there must be an **exact**
Nash product in one of the local games of the test with
$b_s>0$ and $c_s>0$. Indeed along (2) the action $\alpha$
has vanishing pure-action regret since $b_s\le q_i(\alpha)$.
Its payment therefore has limit inferior at least $P_i(s)$
by (1) and the Bellman bound. The probability that some
opponent leaves the rectangle must be bounded away from
zero, by the gap $\Delta$ and boundedness. Each such event
terminates at an old terminal regardless of $i$'s action.
Thus $c_s$ and then $b_s$ stay bounded away from zero.
Pass to a convergent subsequence in the compact arrays.
The limit is the required product. This check uses all
players' incentives, even when (5) fails.

## Controllers of the live successor

**Theorem.** Suppose at each live state with a possible
live successor the following hold.

1. A product of nonempty menus gives exactly the profiles
   staying live surely. Every other profile terminates
   surely.
2. There is a player $i$ at that state such that on that
   product the next state is a deterministic function
   $t(\alpha)$ of $i$'s action alone.
3. For any fixed opposing profile outside its continuing
   menus the expected real terminal reward of $i$ is
   independent of $i$'s choice within the continuing menu.

Then there is a solution at every state. No assumptions
are made on current rewards. One can even replace condition
3 by the requirement that some action maximizing
$P_i(t(\beta))$ on the continuing menu gives its owner
at least as high an expected real reward as every
nonmaximizer against every such opposing profile.

**Proof.** At each such state mark the controller's
nonmaximizing continuing actions. At any opposing product
against which a marked action can keep play live, switching
to the stated maximizer gives a strict gain in expected
successor level on the event that opponents continue, and
no loss otherwise. Thus (5) holds. Cut these actions as
in the corollary, or keep the original game if there are
no marks. Levels on original states remain unchanged by (1).

Apply [the two-pattern theorem](CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md)
to the resulting game. At any state, profiles staying
in any specified set of live states still form a rectangle
if nonempty, since one merely restricts the controller's
menu by destination. This excludes the square in pattern 2.
In pattern 1 a unilateral switch must change the successor's
level for its owner from the constant level on a smaller
component to a strictly lower one. Only the controller
can change the successor, and all retained choices give
that player the same successor level. This excludes
pattern 1. The solutions therefore exist and transfer
by the corollary. All menus and the public information
through the cut are preserved. $\square$

## Checks

In two live states $s,t$ player 1 chooses Wait or Switch
and player 2 chooses Stay or Quit. Stay implements the
first player's decision, with live reward $(1,0)$ on
Wait at $s$ and zero elsewhere. At $t$ Quit pays zero
forever. At $s$ Quit pays $(1,0)$ forever against Wait
and $(a,0)$ against Switch.

* With $a=1$ the controller theorem applies. The levels
  of player 1 are one at $s$ and zero at $t$, by Wait
  and the option of Quit at $t$. The move Switch at $s$
  realizes pattern 1 before the cut. The two-pattern test
  alone would not certify this game.
* With $a=2$ the levels are unchanged. Against Stay always
  the first player cannot exceed one and Wait at $s$
  guarantees one. At $s$ the Switch action can now be
  best for successor levels against an opponent quitting
  with probability $3/4$, so (5) fails for it. Cut just
  Switch against Stay at $s$, paying $(0,1)$ at the new
  terminal. With positive Switch probability, player 2
  strictly prefers Stay since even the uncut continuation
  pays at least zero to player 2. With Stay certain,
  player 1 strictly prefers Wait since its continuation
  pays at least one. Thus the exact product required
  above is impossible. The proof of that requirement
  excludes (2) for this cut without any minimality
  assumption. The two live states in the cut game are
  no longer in a common end component, so the two-pattern
  theorem applies and the solutions transfer.
* In both cases a direct solution from either start prescribes
  Wait everywhere, Stay at $s$ and Quit at $t$. Thus player 1
  cannot gain by switching back from $t$ to $s$. Player 2's
  payments in the original game are always zero.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This proof concerns ordinary mathematics only.

**Next question.** When the exact product with positive
probabilities of both kinds of termination exists for
every allowed price, can the uncut continuation bounds
be tightened by requiring consistency with the same
local tests at future states? The individual intervals
here allow arbitrary and unrelated best reply values on
the different uncut branches.
