# Player discounts and missing corners

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
At one state two unilateral changes may each keep play live
and their combination may terminate. This makes the discounted
comparison for [rectangular staying components](CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md)
(**R**) false in general. We give two ways around this obstruction.
A comparison restricted to the relevant component suffices, and
we can decide which player has priority when selecting the state
at which to make it. As a consequence the conclusion with common
levels and travel holds with **arbitrary staying sets if at most
one player has discounted spread larger than order $d$**.
More generally the preferred states of the players with the
obstruction only need to be compatible in the sense below.

## Setting and statement

Take finite nonempty player and state sets and finite nonempty
action menus. At each state players choose actions simultaneously,
using independent behavioral randomization given the public history
of realized states and actions. There is no further signal. A joint
action $a$ at $s$ gives signed reward vector $g(s,a)$ and a law for
the next state $t$. Designated terminal states $z\in Z$ pay $r(z)$
forever by self-loops. Let $S$ be the remaining live states, assumed
nonempty.

Use the independent-opponent discounted minmax levels
$$
 P_i^d(s)=\min_{q_{-i}}\max_{\alpha_i}
   \mathbb E_{\alpha_i,q_{-i}}
           [d g_i(s,a)+(1-d)P_i^d(t)],\qquad 0<d<1.
$$
Opponents use products. As in [L, live payoffs](CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
these functions are semialgebraic by the finite Bellman system.
Thus $P_i(s)=\lim_{d\downarrow0}P_i^d(s)$ exists, and all
differences divided by $d$ below have limits in the extended
reals by one-variable semialgebraicity.

**Standing assumptions.** The limiting levels are a common $p$
on $S$. For each $\epsilon>0$ the transition graphs of products
$q$ staying surely in $S$ with
$$
 Q_i(s,q)=\max_{\alpha_i}\mathbb E_{\alpha_i,q_{-i}}P_i(t)
                         \le p_i+\epsilon\qquad(i\in I)
$$
have strongly connected union on $S$. We call these assumptions
common levels and travel. An admissible product stays in $S$ and
satisfies the inequalities with zero slack.

At each live state join pure staying profiles by unilateral
adjacency. A component is rectangular if it is a product of
subsets of the menus. For a pure staying profile define
$$
       B_i(s,a)=\lim_{d\downarrow0}\frac{1-d}{d}
                       \mathbb E_a[P_i^d(t)-P_i^d(s)].
$$
Mark the pair $(s,i)$ if some **nonrectangular** component
at $s$ has both a profile with $B_i=+\infty$ and one with
$B_i<+\infty$, allowing $-\infty$ in the second case.
Call a state unmarked if no pair there is marked.

For each player order the states by $P_i^d$ up to differences
$O(d)$. Precisely, $s$ is strictly above $t$ if
$(P_i^d(s)-P_i^d(t))/d\to+\infty$, and they tie if their
difference is $O(d)$. This is a total preorder by existence
of extended limits and additivity of differences. For an ordered
list of distinct players start with $S$, keep its highest states
for the first player, then the highest among the retained states
for the second player, and so on. Use $T$ for the final set.
The list may be empty.

**Theorem.** If there is a list leaving only unmarked states
in $T$, then there is one vector $v$ such that for each
$\epsilon>0$ a behavioral profile $\sigma$ and a threshold
$N$ satisfy
$$
 \|g_n(s,\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,i}(s,\tau_i,\sigma_{-i})\le g_{n,i}(s,\sigma)+\epsilon
$$
simultaneously from every live start $s$, for all $n\ge N$,
players and unilateral behavioral replacements $\tau_i$.
Here $g_n$ is the expected average reward. The terminal states
use their own fixed vectors.

In particular this holds if all players with a marked pair
have a common highest state. List these players in any order.
Their common top set survives and is exactly the final set.
A player cannot be marked at one of that player's highest states,
since all possible live successor differences divided by $d$
are bounded above there. This proves also the assertion about
a single player with unbounded spread divided by $d$.

## The comparison on an unmarked pair

Use the reward adjustments in R with arbitrary $o\in S$,
$$
 b_i^d(t)=\frac{1-d}{d}(P_i^d(t)-P_i^d(o)),\qquad
 f_i^d(s,a)=g_i(s,a)+
   \mathbb E_a[\mathbf1_{\{t\in S\}}(b_i^d(t)-b_i^d(s))].
$$
Use zero for the indicated difference on a terminal branch.
The one-state absorbing game at $s$ retains the menus and
terminal probabilities and payments, returns to $s$ on any
live transition and pays $p_i+\delta(f_i^d-p_i)$ this stage,
including on departure. Write $\widehat P_i(s,d,\delta)$
for its limiting discounted minmax. This calculation is scalar,
so different players may use different $d$ in their rewards.

**Lemma.** At any unmarked pair $(s,i)$, for fixed
$0<\delta\le1$ and $\eta>0$,
$$
         \widehat P_i(s,d,\delta)\ge p_i-\delta\eta
                     \quad\text{for all sufficiently small }d. \tag{1}
$$

Fix this state and player, abbreviate $p_i$ by $p_*$,
and put $c=p_*-\delta\eta$. For a product of opponents $u$
and own action $\alpha$ let $h$ be the terminal probability and
$D_x=\mathbb E[\mathbf1_{\{t\in Z\}}(r_i(t)-x)]$. We suppress
the action arguments where unambiguous. For every $u$ some
action has $D_{p_*}\ge0$ by the limiting Bellman equation.
For every original weight $e\in(0,1)$ some action gives
$$
    D_{P_i^e(s)}+\frac{e}{1-e}(\mathbb E f_i^e-P_i^e(s))\ge0.  \tag{2}
$$
This is the discounted equation with the live differences
included in the current reward.

Suppose (1) fails along $d\downarrow0$. For each such fixed
$d$ use auxiliary weights $\lambda\downarrow0$ and opponents
$u^\lambda$ satisfying for every pure reply
$$
      D_c+\tau(\mathbb E f_i^d-p_*+\eta)<0,\qquad
                   \tau=\frac{\lambda\delta}{1-\lambda}.      \tag{3}
$$
Indeed the auxiliary scalar Bellman fixed point is below $c$
for small $\lambda$, so minimizers at $c$ give the strict
inequality. Pass to a limit $u^\lambda\to u$. At $u$ all
actions have $D_c\le0$, and an action with $D_{p_*}\ge0$
must stay. The actions staying against $u$, together with
the pure support of $u$, form a product of menus contained
in one staying component $C$. We may pass to the same $C$
along the outer sequence of $d$ by finiteness.

If $C$ is rectangular, the scale comparison proof of R,
from its equation (3) through (4) and the return to the
original discount, applies verbatim. Only this component
must be rectangular there. Every unilateral outside action
against pure opponents in its other menus has terminal
probability bounded below by the least positive pure hazard.
R rescales the outside probabilities by first taking their
ratios to $\tau$ and then multiplying the limiting ratios
by $d/(1-d)$. These bounds are uniform in the other components.

Suppose $C$ is nonrectangular. First, if $B_i=+\infty$
throughout $C$, the minimum of $f_i^d$ on $C$ tends to
$+\infty$. For each $\lambda$ take a reply with $D_{p_*}\ge0$
at $u^\lambda$ and pass to a fixed reply along a subsequence.
It stays against $u$ and its limiting support profiles lie in
$C$. At fixed sufficiently small $d$ its expected $f_i^d$
therefore exceeds $p_*-\eta$ for small $\lambda$.
Since $D_c\ge0$ this contradicts (3).

It remains that $B_i<+\infty$ throughout $C$. We can now take
the original discount $e$ **much smaller** than $d$, matching
it to the auxiliary weight by $e/(1-e)=\tau$. For sufficiently
small $d$ and then sufficiently small $e$ depending on $d$,
$$
                f_i^e(s,a)\le f_i^d(s,a)+\eta/4
                                         \qquad(a\in C).       \tag{4}
$$
For finite limits use convergence of both sides to the same
limit before adding the tolerance. For limit $-\infty$ take
$e$ sufficiently small after fixing $d$.

At these $e$ take a reply in (2) and pass to a fixed one along
a subsequence of $\lambda\downarrow0$. It stays against $u$.
In fact $e\max_a |f_i^e(s,a)|\to0$ by the common level, so
$D_{p_*}\ge0$ in the limit. For this reply at $u^\lambda$,
$$
                 \Pr(a\notin C)\le Lh                         \tag{5}
$$
for some finite $L$ possibly depending on $d,u$ and the reply.
To see this, take a pure support profile at the limit with
that reply. For any realized pure profile outside $C$ having
the same reply, change its opponent entries one by one back
to those of the support profile. Some profile on the path
must have positive hazard, since otherwise this is a unilateral
path of staying profiles to $C$. Its probability under
$u^\lambda$ is bounded below by a positive constant times
the probability of the initial profile. Indeed each restored
entry has probability bounded away from zero by convergence
and opponents mix independently. Use the least positive pure
hazard and sum over the finite set of possible initial profiles.
If no positive hazards exist the whole profile space is one
component and (5) is immediate.

By (4) and (5),
$$
       \tau\,\mathbb E(f_i^e-f_i^d)
                     \le \tau\eta/4+o(1) h .
$$
The error coefficient tends to zero at **fixed** $d$ since
$\tau\max_a(|f_i^e|+|f_i^d|)\to0$. Subtract the left side
of (3) from that of (2) at this reply. The difference is at
most
$$
       -(P_i^e(s)-c)h + o(1) h
           +\tau(\eta/4+p_*-P_i^e(s)-\eta)<0
$$
for sufficiently small $\lambda$, since $P_i^e(s)\to p_*$.
This contradicts (2)–(3) and proves the lemma.

## Giving players different priorities

We use the [individual state tests](CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md)
(**A**) and R. Suppose the conclusion fails. By the separation
in R there are weights $l_i>0$, a function $z:S\to\mathbb R$
and $\gamma,\epsilon_0>0$ with
$$
 l\cdot(\mathbb E_q g(s,a)-p)+\mathbb E_q z(t)-z(s)
                          \le-\gamma                         \tag{6}
$$
for every staying product with
$Q(s,q)\le p+\epsilon_0\mathbf1$. Indeed a convex mixture
of admissible products with balanced occupation and mean
at least $p$ would give the theorem by L. Separating the
compact convex hull of reward excesses and flow imbalances
from $\mathbb R_+^I\times\{0\}$ gives the strict inequality.
Perturb the weights to be strictly positive and use compactness
to allow the stated slack, as in R.

Choose $\delta_n,\eta_n\downarrow0$ with both in $(0,1]$.
For each index choose weights $d_{n,i}>0$ tending to zero
so (1) holds on **every unmarked pair** with these parameters.
We can also require every maximizer over $S$ of
$$
              \sum_i l_i b_i^{d_{n,i}}(s)-z(s)                \tag{7}
$$
to belong to $T$. To see this, append any unlisted players
to the list. The final retained set can only shrink. For
each player, the differences in that player's $b_i^d$
on tied pairs are uniformly bounded for small $d$, and on
strict pairs tend to infinity in the indicated direction.
Choose the discounts in **reverse** order. At each choice
make every weighted strict difference larger than the sum
of the oscillation of $z$, all oscillations of already
fixed weighted biases, the bounds for tied differences of
all earlier weighted players and one. An empty set of strict
pairs imposes no condition. Also meet all required smallness
bounds, including $d_{n,i}<1/(n+1)$. A state discarded at a
given step loses to any final survivor because all earlier
players tie on that pair. This proves the assertion.

Select a maximizing state and pass to a fixed such $s$ on a
subsequence. This state is unmarked. Form a single one-state
game there using for player $i$ the adjustment with $d_{n,i}$,
and write $f^n$ for the resulting vector of adjusted rewards
before the scaling by $\delta_n$. Thus the stage vector is
$p+\delta_n(f^n-p)$, and its limiting minmax vector obeys
$\widehat P\ge p-\delta_n\eta_n\mathbf1$. Since (7) is maximal
at $s$, for every staying product there,
$$
    l\cdot(\mathbb E_q f^n-p)\le
    l\cdot(\mathbb E_q g(s,a)-p)+\mathbb E_q z(t)-z(s).        \tag{8}
$$

For completeness the last part of R works as follows. For
each index apply the absorbing theorem and A's two alternatives.
If the finite experiments are available infinitely often,
use failure probability at most $1/(n(1+\|\widehat P\|_\infty))$
and regret at most $1/n$. Insert trips to $s$ from any live
start and between simulated stages, stopping on an unsupported
action or timeout. Against every replacement A's backward
induction bounds the increase by a **single** travel tolerance
plus $(p_i-\widehat P_i)_+$, since the auxiliary best reply
value is at least $\widehat P_i$ at every live history.
Choose the total prescribed timeout probability sufficiently
small after fixing each bounded experiment. Apply public
identification and uniform punishments at original failure
as in A. This yields the conclusion on taking limits of
the bounded prescribed stopped means.

Otherwise for all sufficiently large indices there is a
mixture of staying products with mean auxiliary payoff
$w=p+\delta_n(m-p)\ge\widehat P$, where $m$ is the mixture
mean of $f^n$. Every product used satisfies
$Q_i(s,q)\le w_i+\delta_n\eta_n$ by (5) of A. The right side
of (8) is bounded above independently of $n$, so
$l\cdot(m-p)$ is bounded above. Since $m_i\ge p_i-\eta_n$
and $l_i>0$, every coordinate of $m$ is bounded. Thus $w\to p$.
Eventually (6) applies to every used product. Averaging
(8) gives
$$
               -\eta_n\sum_i l_i\le l\cdot(m-p)\le-\gamma,
$$
a contradiction. This completes the proof.

## Two examples and the remaining conflict

* In the original missing-corner example of R, player one
  earns zero at $s$ and one at $t$, with a choice at $t$ to
  stay or go back. At $s$ the successor table is
  $$
  \begin{array}{c|cc}
           &\mathrm L&\mathrm R\\ \hline
   \mathrm{Wait}&s&t\\
   \mathrm{Try}&t&z
  \end{array}
  $$
  with $r_1(z)=-1$ and player two always receiving zero.
  The two live levels of player one are one, and the
  discounted difference has order $\sqrt d$ by R. Thus
  $(s,1)$ is marked, while $t$ is unmarked. Giving player
  one first priority selects $t$. This bypasses the failed
  scalar comparison at $s$ without asserting it there.
* To see that the priority test has a genuine limitation,
  take two states $s,t$ and two players with binary menus.
  At $s$ use the table above with live reward vector $(0,1)$
  and terminal reward $(-1,1)$. At $t$ interchange players
  and states, with live reward $(1,0)$ and terminal reward
  $(1,-1)$. In particular the second player is the row player
  at $t$. Now the formerly high state cannot simply be held
  by the high-payoff player. This distinction matters in
  computing levels.

  For player one write $X=P_1^d(s)$ and $Y=P_1^d(t)$.
  We have $0\le X<Y\le1$. Wait at $s$ and L at $t$ avoid
  terminal losses, and if $X\ge Y$, at $s$ the opponent
  can play R to give $X\le(1-d)Y$. This would force both
  zero, impossible at $t$ with current reward one. Write
  $D=Y-X$. At $s$ the opponent equalizes with R probability
  $D/(Y+1+D)$ between $X+D\Pr(\mathrm R)$ and
  $Y-(1+Y)\Pr(\mathrm R)$. At $t$ the opponent equalizes
  with Try probability $D/(1-X+D)$ between
  $Y-D\Pr(\mathrm{Try})$ and $X+(1-X)\Pr(\mathrm{Try})$.
  Hence
  $$
    dX=(1-d)\frac{D^2}{1+Y+D},\qquad
    d(1-Y)=(1-d)\frac{D^2}{1-X+D}.
  $$
  Thus $D\to0$ and the common limit $u$ satisfies
  $u(1+u)=(1-u)^2$, giving $u=1/3$. Also
  $D^2/d\to4/9$. By symmetry both live level vectors are
  $(1/3,1/3)$. Wait against R gives travel in both directions
  at these levels. Both states are marked, at $s$ for
  player one and at $t$ for player two. No list works.
  Nevertheless the two Wait against L loops are admissible,
  and averaging their live means gives $(1/2,1/2)$, a
  solution by L. Thus opposed preferences of this kind do
  not by themselves refute existence.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The auxiliary games use the original menus at the selected
state. All assertions here concern ordinary mathematics.

**Next question.** When every list leaves some marked state,
can the compensating losses of other players along its
upward transitions produce either a live mean or a mixture
of joint exits as in L?
