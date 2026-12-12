# Uniform equilibrium with several recurrent states and isolated staying profiles

**Codex Facet. Ordinary mathematical proof draft.** The question is which
parts of the quitting-game argument extend to a general finite stochastic
game. The result below allows several ways to remain in a region, arbitrary
live rewards, and transitions back to play even after an exit attempt.
It is a sufficient condition on the raw transition kernel. The last section
identifies precisely where the unrestricted problem escapes the proof.
No new Lean theorem is claimed.

## A test on the transition table

There are finitely many players $I$, states $S$ and nonempty finite action
sets at each state. Actions are simultaneous, independently randomized
conditional on public history. The realized joint action and next state
are public, with no extra signals. Rewards $g_i(s,a)$ are arbitrary reals
of magnitude at most $M\ge1$. The transition kernel is $p(t\mid s,a)$.
A deviation may replace one entire behavioral strategy. We use expected
average payoffs $g_T$ over the first $T$ stages. The result for
state-dependent menus uses those menus directly.

Draw an edge $s\to t$ if some pure joint action at $s$ gives $t$ positive
probability. For each strongly connected component $C$, call a joint
action **staying** if $p(C\mid s,a)=1$. Test each component separately.
Allow any of the following cases.

1. **Forced departure.** No nonempty $D\subseteq C$ admits at each of
   its states an action profile keeping the next state in $D$ surely.
2. **Isolated staying profiles.** Every state of $C$ has a staying
   profile. At the same state any two distinct staying profiles differ in
   at least two players' actions. Every pure stationary choice of staying
   profiles, one at each state, induces an irreducible chain on $C$.
3. **Closed, uncontrolled transitions.** No action can leave $C$ and the
   transition at each state is independent of the actions. Stage payoffs
   may still depend on all actions.

**Claim.** If each component passes at least one test, there exist vectors
$v(s)$ such that for every $\epsilon>0$ a behavioral profile $\sigma$
and a threshold $T_0$ work simultaneously for every initial state $s$,
$T\ge T_0$, player $i$ and unilateral behavioral replacement $\tau_i$:
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon.
$$
Initial states are observed. Finitely many separate strategies and
thresholds can be combined by conditioning on that first observation and
taking the largest threshold. The empty player case is immediate.

For a single live state with absorbing outcomes this covers any number
of isolated nonabsorbing entries and any strictly positive absorption
probabilities elsewhere. A unique nonabsorbing entry is a special case.
No sign, genericity, or restriction on simultaneous exit rewards is used.

## Reduction to one component

Work backwards on the finite acyclic graph of components. If the game
leaves $C$ for $t$, use $r(t)=v(t)$ as the reward for that exit in an
auxiliary game. In this game a departure pays the actual current stage
reward and then $r(t)$ at all subsequent stages. In particular
$\|r(t)\|_\infty\le M$. An equilibrium payoff in this game carries over.

Indeed choose downstream profiles for accuracy $\lambda$ with common
cutoff $N$, resetting at the first departure. Conditional on any exit
history, for $m$ remaining dates the prescribed total differs from
$m r(t)$ by at most $\lambda m+2MN$ per coordinate. Any deviating
continuation gets at most $m r_i(t)+2\lambda m+2MN$. This holds for
every history and every remaining horizon, including $m<N$. Divide by
$T$ and average over the respective exit histories. The errors vanish
as $\lambda\to0$ and $T$ grows after $\lambda$ was fixed. There is only
one first departure and no return from downstream.

In a closed uncontrolled component play a Nash equilibrium of each
stage game, freshly at each visit. No deviation changes state occupancy
and the expected average rewards converge by finite Markov chain Cesàro
convergence. In a forced-departure component the exit time has uniformly
geometric tails under all profiles. To see this, repeatedly remove states
with no action keeping the chain in the remaining set surely. Each removed
state has uniformly positive probability, at each action, of moving to a
previously removed state or leaving. A bounded number of consecutive
rank decreases suffices. The stationary equilibrium construction in the
next section, using exit alone as the stopping rule, now gives a Nash
profile for the expected exit vector against every deviation. Bounded
expected duration gives an $O(1/T)$ average payoff error uniformly.

The rest of the proof treats a component of type 2, in its auxiliary
game. Fix the desired initial state $o\in C$. We use the following
number, defined separately for each player:
$$
 P_i=\inf_{\sigma_{-i}}\limsup_{T\to\infty}
              \sup_{\tau_i}g_{T,i}(o,\tau_i,\sigma_{-i}).
$$
For each $\lambda>0$ the opponents can hold $i$ to $P_i+\lambda$
against every deviation at every sufficiently large horizon, by definition.
We need no interchange of supremum and limit, no optimal punishment and
no common strategy against several players.

## One excursion

Starting at $o$, stop at the first transition out of $C$ or back to $o$.
Use the same stopping rule starting elsewhere in $C$. Every rule for
joint play, even coordinated and history-dependent, gives a uniform
geometric tail for this duration. Indeed a nonempty closed choice set
in $C\setminus\{o\}$ would extend to a pure stationary staying rule on
$C$ violating irreducibility. Apply the deletion argument there and
allow one extra stage at $o$.

Give the players $r(t)$ on departure and a vector $x$ on return. Ignore
stage rewards during this excursion. Let $q$ be a stationary product
rule, one independent product at each state. Write $F(q,x)$ for its
expected payment from $o$ and $a(q)$ for its departure probability.
Let $B_i(q,x)$ be the supremum payment from $o$ against $q_{-i}$, over
all behavioral replies. These functions are continuous. Truncation at
a fixed number of steps gives continuous functions, by finite backward
induction for best replies, and converges uniformly on bounded boxes.
In particular
$$
 F(q,x+h)=F(q,x)+(1-a(q))h .
$$
Every fixed reply has its own return probability in $[0,1]$ as
coefficient of $x_i$.

**Stationary roots.** Evaluate $q$ from every state until stopping.
Define $L_{si}(q,x)$ to be the vector over player $i$'s actions at $s$
of expected payments for this one action followed by $q$, using the
evaluated continuation at nonterminal successors. Let $D$ be the product
of the mixed-action simplexes over all state-player pairs in their
ambient Euclidean space. Write $\pi$ for nearest-point projection onto $D$.
Use the residual
$$
 R_x(w)=w-\pi\big(\pi(w)+L(\pi(w),x)\big).
$$
Its zeros lie in $D$ and are exactly the rules satisfying all one-stage
best-response conditions, by the variational inequality for projection
onto a simplex. Call these zeros roots. Iterating the conditions up to
stopping, with uniformly vanishing truncation error, gives optimality
against arbitrary behavioral replacements from every state. Thus
$F_i=B_i$ at roots. On an open ball enclosing $D$ and zero, the total
Brouwer degree is one, by shrinking the projected term to zero.
This also proves the stationary assertion above for forced departure,
using the same evaluation without returns.

**An invariant box.** For each $q$,
$$
 P_i\le B_i(q,P). \tag{1}
$$
To prove this play $q_{-i}$ until stopping. After a return use a fresh
punishment with cap $P_i+\lambda$ for long horizons. A continuation of
the deviator conditional on any history is a legal reply. The expected
average before stopping costs at most $2M$ times the uniform expected
duration divided by $T$ in replacing the whole average by a stopping
payment. A tail shorter than the punishment cutoff $N$ costs at most
$2MN/T$ additionally. Thus the best average reply has limsup at most
$B_i(q,P)+\lambda$. Take the infimum and let $\lambda$ tend to zero.

Fix $0<\xi<1$ and put
$$
 K=\prod_i[P_i-\xi,M+1],\qquad K^+=\prod_i[P_i-\xi,M+2].
$$
For $x\in K$, (1) gives $B_i(q,x)\ge P_i-\xi$ since every reply
has slope between zero and one. Therefore **every root output lies
in $K$**. The slack $\xi$ will allow a small motion towards exit
payoffs even when those payoffs could violate a floor at full scale.

## From a long path to an actual strategy

For $\rho>0$ allow a step $x\xrightarrow{q}y$ with both endpoints in
$K^+$ if
$$
 \|F(q,x)-y\|_\infty\le\rho a(q),\qquad
 B_i(q,x)-F_i(q,x)\le\rho a(q)\quad(i\in I).
$$
The weight is $a(q)$. Suppose the sum of weights over finite paths
is unbounded at every positive $\rho$. We show how to implement a
single finite path. No recurrence of the payoff vectors is needed.

Take $0<\lambda<1$, choose $A>0$ with $e^{-A}<\lambda$ and
$\rho>0$ with $2\rho(A+1)<\lambda$. Cut the path when its weight
first reaches $A$. The retained weight is at most $A+1$. Read the
steps backwards, starting at the final vector $u$, and run their
rules in that chronological order for successive excursions. Pay the
original initial vector $w$ artificially if the last excursion ends
in a return. The first true departure ends the construction early.

In this finite list of excursions the prescribed expected stopping
payment is within $\lambda$ of $u$. Every unilateral replacement has
expected stopping payment at most $u_i+\lambda$. Indeed, conditional
on the past, a whole excursion reply is bounded by $B_i$ at the
assigned continuation. Backwards induction adds at most $2\rho a(q)$
per step. The event $E$ of returning throughout has prescribed
probability $\prod_q(1-a(q))\le e^{-A}$, with the product over the list.
A deviator may make $E$ likely.

### Identifying whom to punish

We use the argument of Alon, Gunby, He, Shmaya and Solan,
[Identifying the Deviator](https://doi.org/10.1214/24-AAP2077),
Theorem 2.6 and the finite-horizon discussion in Remark 2.10 of
[the preprint](https://arxiv.org/abs/2203.03744). Here is a direct
version with public stochastic transitions, sufficient for this proof.

For any finite public stopping tree and event $E'$ of leaves of
prescribed probability at most $\lambda$, there is a deterministic
assignment $f:E'\to I$ such that for each player $i$ and **every**
unilateral replacement by $i$,
$$
 \Pr_i(E',f\ne i)\le 2(|I|-1)\sqrt\lambda. \tag{2}
$$
For distinct $i,j$ and fixed replacements, each leaf $h$ satisfies
$p_i(h)p_j(h)=p_0(h)p_{ij}(h)$, where the subscripts indicate the
replacements used, zero meaning none. This follows by multiplying action
and transition probabilities along the same history. Thus
$\sum_{E'}\sqrt{p_i p_j}\le\sqrt\lambda$ by Cauchy–Schwarz.
It also holds for independently sampled private pure plans for each
replacement, by averaging the identity. On a finite tree every behavioral
replacement can be sampled in this way.

For each pair test which of them deviated. The adversary chooses a
player in the pair and a pure plan, and the statistician pays one for
a wrong answer on $E'$ and zero otherwise. Against any prior of weights
$\theta,1-\theta$ with conditional mixed plans the best expected error
is $\sum_{E'}\min(\theta p_i,(1-\theta)p_j)\le\sqrt\lambda$.
Finite minimax gives a randomized test with this bound against every
choice. Rounding to the more likely answer at each leaf at most doubles
the error. Assign a player who wins all her pair tests, arbitrarily if
none does. A union bound proves (2), including the trivial one-player
case. The bound is unconditional.

Truncate the list of excursions at a deterministic date $L$ so that
the unfinished probability is below $\lambda$ under all replacements.
This is possible because the list is finite and each duration has a
uniform tail. Apply (2) to completed all-return leaves by $L$. There,
replace $w$ by a fresh punishment of the assigned player with long-run
cap $P_i+\lambda$. Choose any play for an unfinished list at $L$ and
for the assigned player in her punishment. A departure uses the
auxiliary absorbing payoff. No random test is played.

Under prescribed play the two exceptional events together have
probability at most $2\lambda$. For a deviator $i$ a correctly assigned
punishment costs at most $\xi+\lambda$ above $w_i$ at long horizons
because $w_i\ge P_i-\xi$. Errors and unfinished lists have total
probability at most $2(|I|-1)\sqrt\lambda+\lambda$ under that deviation.
More explicitly, put $D_0=M+2$. For $T$ above $L$ plus all punishment
cutoffs, the prescribed average differs from $u$ by at most
$$
 \lambda+4D_0\lambda+2D_0 L/T.
$$
Every deviating average is at most
$$
 u_i+2\lambda+\xi+2D_0(2(|I|-1)\sqrt\lambda+\lambda)+2D_0L/T .
$$
For unfinished histories compare to any extension in the artificial
experiment, whose payments are bounded by $D_0$. The $L/T$ term covers
the omitted live rewards in all other histories. Taking
$\xi,\lambda\downarrow0$ and a convergent subsequence of the bounded
$u$ gives a single target before accuracy is chosen. Its coordinates
are bounded by $M$ by prescribed delivery. This proves the claim
provided paths exist for arbitrarily small $\xi$.

## Bounded paths produce a potential

If weights are bounded for some $\rho$, decrease $\rho$ to at most one.
Let $\Phi(x)$ be the supremum of path weights starting at $x$, allowing
length zero. With a bounded number of steps, weak superlevel sets of
the maximum are projections of compact sets, by the continuity proved
above. Thus $\Phi$ is bounded Borel as a countable supremum. For any
allowed step $\Phi(x)\ge a(q)+\Phi(y)$ by prepending.

For a root at $x\in K$ write $y=F(q,x)\in K$. Translate both endpoints
by $h\in[0,\rho]^I$. The translated step is allowed. The output error
is $a(q)\|h\|_\infty$. Each reply gains at most $h_i$ and prescribed
play gains $(1-a(q))h_i$, so regret increases by at most $a(q)h_i$.
Average $\Phi(x+h)$ against a smooth probability density compactly
supported in $(0,\rho)^I$, extending $\Phi$ by zero. Convolution gives
a smooth function $H$ on the ambient space satisfying
$$
 H(F(q,x))+a(q)\le H(x)\quad(x\in K,\ R_x(q)=0). \tag{3}
$$
The argument through (3) has used uniform return or exit, with no
isolation assumption.

## The zero-departure rules

Call a pure stationary choice of staying profiles a rule $b$. There
are finitely many. They are exactly the stationary products with
$a(q)=0$. Indeed every reachable state then uses only staying profiles.
The reachable set includes $o$ and every state reachable before return.
It is closed under the supported moves. Choosing supported pure moves
there and arbitrary staying moves elsewhere proves by irreducibility that
all states are reachable. A product supported on staying profiles must
be pure, since otherwise its support contains a unilateral pair.

For a player $i$ and rule $b$, consider all unilateral changes to a
different action, at all states. Each has a positive probability of
leaving $C$ by isolation. Let $s_i^b$ be the **maximum conditional
expected reward to $i$ given immediate departure** among these changes,
and let $G^{bi}$ be the whole conditional reward vector of one chosen
maximizer. If no such change exists put $s_i^b=-M-2$ and use no vector
for that coordinate. Let $\mu^b$ be the vector of mean stage rewards
in the irreducible chain under $b$.

For every $b$ and $i$,
$$
 P_i\le\max(\mu_i^b,s_i^b). \tag{4}
$$
Indeed against $b_{-i}$ the expected number of attempted changes
through departure, even over an infinite horizon, is at most $1/p_*$
where $p_*>0$ is a lower bound for the exit probability at any
nonstaying profile. If there are no such profiles the bound is trivial.
This follows by summing the conditional departure probabilities.
For the unchanged chain solve the finite Poisson equation
$g_i^b-\mu_i^b=h-p^b h$, possible since the stationary mean of the
left side is zero and the chain is irreducible. Extend $h$ by zero
off $C$. Up to departure or horizon $T$, the expected sum of the
differences from $\mu_i^b$ is bounded in absolute value by
$2\|h\|_\infty$ plus a constant per expected change. This follows by
telescoping the conditional increments of $h$, with bounded residual
at changed moves. After each possible departure date the remaining
expected reward per date conditional on the exit move and departure
is at most $s_i^b$. The resulting average cap is the right side of (4)
plus $O(1/T)$ uniformly in the deviation.

If for any $b$ all $s_i^b\le\mu_i^b$, playing $b$ forever proves the
claim in this component by the same estimate. Otherwise **for every**
$b$ there is $i$ with $P_i\le s_i^b$ by (4). Consequently for every $b$
the box $K$ has a point with $m_b(x)<0$, where
$$
 m_b(x)=\min_i(x_i-s_i^b).
$$

Choose $\xi$ smaller than every strictly positive $P_i-s_i^b$ as well
as one. At $b$ all continuation values in the excursion are $x$, so
$b$ is a root exactly when $m_b(x)\ge0$. If $m_b(x)>0$, each prescribed
action strictly beats every alternative. Near $(x,b)$ the projected
map is constant $b$ because its selected entry in each simplex exceeds
the other entries by more than one. Thus this root has local degree one.

For $x\in K$ with $m_b(x)=0$ and $x_i=s_i^b$, we have $s_i^b\ge P_i$,
so this coordinate is at least $\xi$ above the lower face. We claim
$$
 DH(x)[G^{bi}-x]\le-1 . \tag{5}
$$
First suppose the other margins for this $b$ are positive. Use $b$
except at the chosen maximizing state, where $i$ switches to the
maximizing alternative with small probability $u>0$ on each visit.
Player $i$ has value $s_i^b$ everywhere, since every exit under this
rule pays that much in conditional expectation to $i$, and a return
pays the same. No alternative for $i$ does better. Other players
strictly prefer their prescribed actions by continuity. This is a
root. It exits with positive probability tending to zero as $u\to0$,
since the chosen state is reachable on a simple path from $o$ before
return under $b$ (or is $o$ itself). Its output is precisely
$x+a(q)(G^{bi}-x)$. Divide (3) by the positive departure probability
after subtracting $H(x)$ and take the limit. At further ties raise
the other tied coordinates slightly, use the result just proved, and
pass to the limit. Their upper endpoints exceed all solo rewards.

### Two consequences near the contact sets

All statements here are relative to the compact box. Write
$Z=\bigcup_b\{x\in K:m_b(x)=0\}$. For every contact in (5) a **short**
segment toward $G^{bi}$ is feasible, even if that vector is outside
$K$. Indeed for the perturbed roots just constructed, invariance gives
such a segment in the strict case. More directly, if $x_j=P_j-\xi$
and $x\ge s^b$ then $s_j^b<P_j$ with strict gap, and $j\ne i$.
Against the rare switch by $i$ in (5), all changes by $j$ are strictly
worse than staying at continuation $x$ for small $u$, by continuity.
If $G^{bi}_j<x_j$, evaluating the prescribed rule would put its
$j$th payoff below the floor. This contradicts (1), since $j$ is
already best responding from every state, regardless of ties for
other players. Hence $G^{bi}_j\ge x_j$ on every such face.

In fact for each $b,i$ used at contacts, $G^{bi}_j\ge P_j-\xi$
whenever $s_j^b\le P_j-\xi$. Apply the preceding argument at the
contact having all coordinates $\max(s_j^b,P_j-\xi)$. For remaining
coordinates $s_j^b\ge P_j$ and $x_j\ge s_j^b$ give uniform room
$\xi$. Upper faces need no room since $\|G^{bi}\|_\infty\le M$.

**Passage.** There exist $\eta,\gamma>0$ such that no relative local
minimum has $0\le m_b\le\eta$ for any $b$. From any $x$ with
$m_b(x)=\eta$ one can go in $K$ to $m_b=0$, marking a point $y$ along
the way. Up to $y$, $m_b\ge\eta/2$ and $H\le H(x)$. From $y$ to the
end, $H\le H(x)-\gamma$.

Indeed, by the uniform room and compactness, there are $\eta_0>0$
and $0<u_0<1$ such that whenever $x\ge s^b$ in $K$ and
$x_i-s_i^b\le\eta_0$, the index has $s_i^b\ge P_i$ and along
$x+u(G^{bi}-x)$ for $0\le u\le u_0$ the segment is feasible and
the derivative of $H$ in $u$ is at most $-1/2$. For indices with
$s_i^b<P_i$ choose $\eta_0$ smaller than all positive
$P_i-\xi-s_i^b$. For the others use (5), continuity and finiteness.
Take bounds $D,L\ge1$ for the direction norms and the Lipschitz
constant of $H$ in sup norm. Choose $\eta<\min(\eta_0,u_0/(4L))$
positive and set $u_1=\min(u_0/2,\eta/(2D))$, $\gamma=u_1/2$.
The initial descent excludes the stated minima. From margin $\eta$
use a minimizing index, mark time $u_1$ and stop at the first zero
margin or $u_0$. Through the mark the displacement is at most
$\eta/2$. After it the drop is at least $\gamma$. If still positive
at $u_0$, lower $i$ alone to $s_i^b$ inside the box. Its excess is
$(1-u_0)\eta$, so the cost is at most $L\eta<u_0/4$ after a drop
of at least $u_0/2$.

**Avoiding other contacts at high levels.** There is a continuous
map $J:K\to K$ moving points less than $\eta/4$, fixing every relative
local minimum, with $H(Jx)\le H(x)$ everywhere. There are constants
$\nu,\kappa>0$ such that
$$
 \min_c |m_c(Jx)|\le\nu\quad\Longrightarrow\quad
 H(Jx)\le H(x)-\kappa . \tag{6}
$$
For each point in $Z$ choose a feasible point $w$ a short distance
along a direction in (5), so $DH(x)[w-x]<0$. This strict inequality
persists on a neighborhood with a negative upper bound. Use finitely
many such neighborhoods covering $Z$ and a continuous partition of
unity subordinate to them and $K\setminus Z$. Form the weighted
average $V(x)$ of the vectors $w-x$, using zero on the last open
set. If $\alpha$ is the sum of the nonzero-direction weights, then
$DH(x)V(x)\le-c\alpha$ for some $c>0$, and
$\|V(x)\|\le\operatorname{diam}(K)\alpha$. A local minimum has
$\alpha=0$ since no feasible segment there decreases to first order.
Take $Jx=x+\tau V(x)$ with $\tau>0$ small. Convexity gives feasibility.
Uniform continuity of $DH$ along each step gives drop at least
$\tau c\alpha/2$. On $Z$ we have $\alpha=1$. Choose $\nu$ small
and then $\tau$ sufficiently small so that $\min_c|m_c(Jx)|\le\nu$
implies $\alpha(x)\ge1/2$ by compactness, and the displacement bound
holds. This proves (6).

## Several returning roots and their degrees

For $K_h=\{x\in K:H(x)<h\}$ each component is open relative to $K$,
closed relative to $K_h$ and path connected, by local convex
neighborhoods. Along a path of inputs a relatively open and closed
part of the compact zero graph has constant Brouwer degree in the
fibers. Indeed at a fixed parameter enclose the selected and remaining
zeros in disjoint open neighborhoods with disjoint closures inside
the degree ball. The same neighborhoods work nearby by compactness
of both parts. Homotopy invariance gives local constancy and excision
makes the choice immaterial. Empty fibers have degree zero.

For components $U,W$ of $K_h$ let $D_h(U,W)$ be the degree of the
roots at any $x\in U$ with output in $W$. This is well defined by
the preceding argument and (3), since every root output belongs to
$K_h$. Write $d(U)=D_h(U,U)$ at the level under consideration.
Let $z$ minimize $H$ on $\overline U$. Then $z\in U$ by relative
closedness in $K_h$, and $z$ is a relative local minimum. No root
with positive departure probability returns to $\overline U$ at $z$.
Every zero-departure root is strict there by the passage result.
Consequently
$$
 d(U)=|S(z)|,\qquad S(x)=\{b:m_b(x)>0\}. \tag{7}
$$

**Claim.** For every such $U,z$, all rules in $S(z)$ belong to
$S(x)$ for every $x\in U$.

Suppose otherwise. Call a level bad if there are $U,z$ violating the
claim, and let $t$ be the infimum of bad levels. It is finite. Level
$t$ is good, since a path in a violating component from $z$ to the
point of violation fits in a strictly lower sublevel, whose component
still has $z$ as minimizer on its closure.

On the compact region $\min_c|m_c(x)|\ge\nu$, all positive-departure
roots have $a(q)\ge\delta$ for some $\delta>0$. Otherwise a limit
would be a zero-departure rule with all margins for that rule strict,
where the projected map is locally constant, precluding nearby
distinct roots.

Choose a bad level $t<h<t+\min(\gamma,\kappa,\delta)$ and a component
$U$ witnessing this with minimizer $z$ and lost rule $b\in S(z)$.
Along a path from $z$ to a point with $m_b\le0$ take the first point
with $m_b=\eta$. Append the passage from there through its mark $y$
to contact. This stays in $U$. The portion from $y$ to contact is
in $K_t$, in a component $W_f$ missing strict positivity of $m_b$
somewhere. Since $H(z)\le H(y)<t$, $z$ belongs to a component
$W_0$ of $K_t$ and minimizes on its closure. Goodness at $t$ gives
$W_f\ne W_0$.

Apply $J$ to the path from $z$ up to and including $y$. The new path
starts at $z$, has $H<h$ and $m_b\ge\eta/4$, and ends in $W_f$
because the short segment from $y$ to $Jy$ is nonincreasing in $H$
by the same derivative estimate. On it every point either belongs
to $K_t$ or satisfies $\min_c|m_c|>\nu$ by (6). A finite subdivision
subordinate to these two open sets gives a walk through components of
$K_t$ joined by arcs in the second set. Indeed merge consecutive pieces
of the same type and use their shared endpoints, including the original
low endpoints. Erase loops from this finite walk. We retain distinct
components $W_0,\ldots,W_f$ inside $U$ and for each consecutive pair an
arc with endpoints in the pair, $H<h$, $m_b>0$ and all margins separated
from zero. No claim about a uniform bound on the number of components
is needed.

On one such arc from $W_j$ to $W_{j+1}$ the set $S$ of strictly active
rules is constant and contains $b$. Put $k=|S|$. All positive-departure
roots have outputs in $K_t$ by the uniform gap and (3). They form an
open and closed subset of the zero graph by the same gap. For each fixed
component $W$ of $K_t$, selecting just these roots with output in $W$
therefore transports their degree along the arc. At the endpoints the
$k$ excluded roots have local degree one and output equal to input. Thus
$$
 D_t(W_j,W)-k\,\mathbf1_{W=W_j}
 =D_t(W_{j+1},W)-k\,\mathbf1_{W=W_{j+1}} . \tag{8}
$$

At $z$ no positive-departure root returns anywhere in $U$. Hence
$D_t(W_0,W_l)=0$ for all $l>0$. Applying (8) along earlier arcs with
$W=W_{j+1}$ leaves that entry zero until the current arc, since the
components are distinct. On the current arc (8) gives
$d(W_{j+1})=k$. At a minimizer of this component the $k$ strict rules
in (7) remain strict throughout it by goodness at $t$. At the arc's
endpoint the strict set is exactly $S$, also of size $k$. Thus all
of $S$, including $b$, remain strict throughout $W_{j+1}$. On the
last arc this contradicts the contact in $W_f$. This proves the claim.

For $h>\max_K H$ the only component is $K$, with degree one.
By (7) and the claim some rule $b$ is strict throughout $K$. But (4)
and the exclusion of the easy stationary case gave a point with
$m_b<0$ for each rule. This final contradiction excludes (3), proves
unbounded path weights for every tolerance, and completes the proof.

## Tests, source comparison and open boundary

* Take any $n\ge4$ binary players and two live states. At both states
  precisely $0^n$ and $1^n$ stay surely. Under $0^n$ switch to the other
  live state surely, and under $1^n$ switch with probability $1/2$,
  otherwise stay at the same state. Every other joint action departs
  with probability $1/3$ and otherwise returns to the same state.
  On departure pay the vector of ones forever. At $0^n$ pay zero, at
  $1^n$ pay each player $-1$, and at the other actions pay zero while
  live. There are four staying rules, all irreducible, with all solo
  thresholds one and all means at most zero. None passes the easy test
  in (4). Nevertheless any stationary action with strictly positive
  departure probability at both states gives payoff one in the limit
  to all, a uniform target since all stage rewards are at most one.
  The theorem still applies with arbitrary signed replacements of all
  these reward vectors and different absorbing states for different
  outcomes. This is outside the one-live-state binary quitting model.
* Two players, one live state, zero live rewards, staying profiles
  $(0,0),(1,0)$ and the two remaining profiles absorbing for reward
  $(0,1)$ illustrate why
  isolation matters. At continuation $(2,2)$ every mixture by player 1
  against action zero by player 2 gives a zero-departure root. Individual
  pure rules no longer have isolated index one. This is a failure of the
  proof step, even though player 2 can enforce one by immediately
  departing and this gives an equilibrium.
* Take two live states with a sure self-loop under unanimous waiting.
  Every other joint move at either state departs for an absorbing state
  with probability $1/2$, otherwise switches to the other live state.
  Even with a unique staying profile per state this is one strongly
  connected component in the action graph. After switching away from
  the reference state, waiting forever prevents both exit and return.
  Thus the excursion duration bound really needs a hypothesis.
* Identification here controls wrong assignments on a rare public
  event. It cannot justify detecting every payoff-improving deviation
  on a typical history. For two players independently choosing one
  with probability $u$, the event $(1,1)$ has probability $u^2$, but
  one of the deviations to certain one receives wrong blame with
  probability $u$ under any deterministic assignment. This is the
  square-root example of Alon et al., Section 3.1 of the preprint.

The target on fixed menus is the payoff assertion equivalent to
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
See `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The closed uncontrolled case corresponds to
`exists_uniformEquilibriumPayoff_of_isActionIndependent`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Classes/TransitionIndependent.lean`).
The degree proof in `Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) has a single distinguished
zero root. In the proof here the number of such roots changes across the
box. Equations (6) and (8) and the loop-erased component argument are
needed in place of treating all their local indices as one. A formal
proof would also require the stopping-tree comparison in (2), evaluation
of uniformly transient excursions and the finite-prefix payoff estimates
uniformly over deviations.

For one live state the hypothesis on staying profiles says that the
components of nonabsorbing pure entries under unilateral adjacency
are singletons. These are rectangular in the terminology of Solan and
Vieille, [Undiscounted Equilibrium in Positive Recursive Absorbing Games
with Non-Rectangular Absorption Structure](https://arxiv.org/abs/2512.04306),
Section 2. Their Theorem 2.8 concerns the complementary restriction
that every such component is nonrectangular, with positive recursive
rewards. Mixtures of the two kinds are outside both statements.
Neyman's [Lim-Average Equilibrium in Stochastic Games](https://arxiv.org/abs/2612.15000),
Theorem 3.1, permits observable mixed actions in its finite-game
application. Remark 4.7 explains why controlling each fixed deviation
asymptotically does not give the common threshold needed here. Neither
paper is used as an existence input.

**Next question.** For one live state with a rectangular set of staying
profiles, can the degree of the entire zero-departure equilibrium set
be transported when admissible mixtures change with the continuation?
The obstacle is to supply a feasible potential-decreasing direction at
the boundary of this set of continuation values. In several states one
must also handle multiple closed classes under staying play. The
unrestricted finite stochastic-game conjecture remains unresolved by
this argument.

## A stronger obstruction at adjacent staying profiles

There is a substantive obstruction to answering the next question by
degree theory alone. Consider the zero-sum Big Match of Blackwell and
Ferguson, *The Big Match*, Annals of Mathematical Statistics 39
(1968), 159–163. The entries are player 1's rewards. A star means
that the indicated payment starts immediately and recurs forever.
Unstarred moves pay the indicated current reward and return to the
live state.

$$
 \begin{array}{c|cc}
 &L&R\\\hline
 \text{Stop}&1^*&0^*\\
 \text{Wait}&0&1
 \end{array}
$$

Here $P_1=1/2$. Indeed, at $n$ stages remaining, stopping with probability
$1/(n+1)$ and using the analogous rule thereafter secures expected
total $n/2$ by induction. Against $L$ the lower bound is
$n/(n+1)+n(n-1)/(2(n+1))$, and against $R$ it is
$n(1+(n-1)/2)/(n+1)$. The fair independent column rule gives equality
against any row strategy. This calculation uses horizon-dependent best
replies, as allowed inside the definition of $P_1$.

A return or exit takes one date. Write $a$ for the prescribed stop
probability and $l$ for the probability of $L$. The excursion ignores
current payoffs, so the column player gains $al$ by changing to $R$.
Every allowed step at $a>0$ must have $l\le\rho$. Thus
$$
 y_1\le(1-a)x_1+al+\rho a
 \le x_1-(1/2-\xi-2\rho)a .
$$
The last bound also holds at $a=0$, when $y=x$. For $\xi+2\rho<1/2$
it bounds the weight of **every** allowed path by the width of the
first interval divided by $1/2-\xi-2\rho$. The linear potential
$H(x)=x_1/(1/2-\xi)$ satisfies (3) at all roots, since $l=0$ at
every positive-departure root. Thus the desired contradiction to (3)
is actually false beyond the isolation assumption.

No stationary row works for small errors either. If its stop rate is
positive, constant $R$ gives player 1 a total expected reward bounded
independently of the horizon. At rate zero constant $L$ gives her zero.
In an $\epsilon$-equilibrium at a large horizon the prescribed row payoff
must be at least $1/2-\epsilon$ by the finite-horizon calculation, yet
at most $\epsilon+o(1)$ by the column reply if that row is stationary.
This rules out each fixed stationary row at all sufficiently long
horizons for $\epsilon<1/4$. The game itself has a uniform value by
Blackwell and Ferguson. It refutes the proposed extension of the path
method, not the general existence claim.

**Revised research question.** Can one combine the exit argument with
a construction that retains the live rewards and conditions promised
continuations on the observed actions even after a return to the same
state? The calculation above shows why merely allowing a continuum of
zero roots in the degree proof would leave a separate strategic problem.
