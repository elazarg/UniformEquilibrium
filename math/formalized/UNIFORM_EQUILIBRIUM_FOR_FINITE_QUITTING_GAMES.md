# Uniform equilibrium payoffs in finite quitting games

## Exact statement

Let $I$ be finite. For each nonempty $S\subseteq I$ fix an arbitrary
$r(S)\in\mathbb R^I$, with $\|r(S)\|_\infty\le M$ for a common $M\ge1$.
Play begins live. At each live date the players simultaneously choose
Continue or Quit and the stage payoff is zero. If the set $S$ of quitters
is nonempty, all subsequent stages pay $r(S)$. Otherwise play stays live.
Past actions are observed. Perpetual continuation pays zero.

Write $g_T$ for the expected average of the first $T$ stage payoffs and
$U$ for the expected terminal reward, equal to the expectation of $r(S)$
at the first exit with zero on no exit. The claim is that some fixed
$v\in\mathbb R^I$ satisfies the following. For every $\epsilon>0$ there
exist an independent behavioral profile $\sigma$ and an integer $T_0\ge1$
such that simultaneously for every $T\ge T_0$, every $i$ and every
behavioral deviation $\tau_i$,
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\tau_i,\sigma_{-i})\le g_{T,i}(\sigma)+\epsilon.
$$

## Conjecture-facing change

The four-player reduction to a game of normal players uses a count of
singleton signs. With arbitrary player counts one must in particular
handle games with at least four normal players and additional abnormal
players. A path with a single persistent quitter can assign her less
than her minmax, in which case a threat after prolonged waiting may be
impossible. We exclude precisely that outcome by enforcing minmax lower
bounds on abnormal players throughout the path construction. This gives
a direct proof for every table and bypasses the sign count.

## Strategic inputs

The only input is the reward table. Each punishment used below comes
from a separate infimum over independent behavioral opponents. No
simultaneous punishment profile, public randomness, equilibrium selection,
or stationary continuation is assumed.

There is only one live history per date. Thus a profile specifies a sequence
of products of independent quit probabilities. Equivalently, draw each
player's first attempted quit date privately and independently, allowing
infinity. The corresponding behavioral probabilities are the conditional
probabilities of quitting at each date given no earlier own attempt.
Behavior at zero-probability histories is specified as well. A deviation
can replace one player's entire date law.

## Proof

### Terminal approximation

It suffices to obtain terminal approximate Nash profiles at every positive
error. Indeed, $g_T\to U$ for each fixed profile by bounded convergence.
For fixed opponents write $D$ for their earliest attempt, possibly infinite,
and $b_i$ for the supremum of terminal payoffs to $i$ over deviations.
At stage $k$, change the deviator's date to infinity if it is at least $k$.
This is a feasible private change. Its terminal payoff agrees with the
original stage-$k$ payoff if exit occurred before $k$. Otherwise the stage
payoff is zero and the modified terminal payoff can be nonzero only if
$k\le D<\infty$. Thus uniformly in deviations
$$
 g_{T,i}(\tau_i,\sigma_{-i})
 \le b_i+\frac{M}{T}\sum_{k=1}^T\Pr(k\le D<\infty)=b_i+o(1).
$$
Take a convergent subsequence of prescribed terminal payoffs as the Nash
errors tend to zero, and let $v$ be its limit. Choose one profile with
error and distance to $v$ each below $\epsilon/3$. For this profile take
a common threshold above which both the displayed remainder for every
player and the prescribed average's distance to $U$ are below
$\epsilon/3$. This proves the stated quantifiers.

### Definitions and the restricted box

Write $r^j=r(\{j\})$, $s_i=r_i^i$, and define
$$
 P_i=\inf_{\sigma_{-i}}\sup_{\tau_i}U_i(\tau_i,\sigma_{-i}),\qquad
 A=\{i:P_i>s_i\},\qquad N=I\setminus A .
$$
The opponents in the infimum play independent behavioral strategies.
The reward bound gives $-M\le P_i\le M$.
Call members of $A$ abnormal and members of $N$ normal.
If every $s_i\le0$, perpetual continuation is an exact equilibrium at
every horizon, covering also the empty game. Otherwise some $s_j>0$.
Opponents who never quit give $P_j\le\max(0,s_j)=s_j$, so $N$ is nonempty.

For a product $q\in[0,1]^I$ let $S$ be the random quitting set,
$c=\prod_i(1-q_i)$, $a=1-c$ and $c_{-i}=\prod_{j\ne i}(1-q_j)$.
With continuation $v$ after a unanimous Continue, write
$$
 F(q,v)=\sum_{S\ne\varnothing}\Pr_q(S)r(S)+c(q)v .
$$
Let $Q_i(q)$ and $C_i(q,v)$ be the $i$th payoffs with $q_i$ replaced
by one and zero respectively. The regret
$e_i(q,v)=\max(Q_i(q),C_i(q,v))-F_i(q,v)$ vanishes for every $i$
exactly at a Nash product, called a root at $v$.

For every product and every player,
$$
 P_i\le\max\{Q_i(q),C_i(q,P)\}. \tag{1}
$$
Fix $i$ and $\lambda>0$. Have the opponents play $q_{-i}$ for one date
and after unanimous continuation use a profile holding $i$ to at most
$P_i+\lambda$ against every deviation. Immediate quitting gives $Q_i$.
Waiting gives at most $C_i(q,P)+c_{-i}\lambda$ even allowing arbitrary
subsequent play. The maximum bounds the best reply, hence bounds $P_i$
from above. Let $\lambda$ decrease to zero. This argument chooses the
opponents separately for each $i$.

Use the compact convex boxes
$$
 B_k=[-M-k,M+k]^I\cap\{v:v_i\ge P_i\text{ for all }i\in A\},
 \qquad k=1,2 .
$$
Two consequences of (1) are crucial.

1. **Root outputs stay in the box.** If $v\in B_k$ and $q$ is a root
   there, then $F(q,v)\in B_k$. The absolute bounds follow by convexity.
   For $i\in A$, the wait offer is nondecreasing in $v_i$ and independent
   of other coordinates of $v$. Thus (1) and optimality give $F_i\ge P_i$.
2. **Normal players' solo vectors stay in the box.** For $i\in A$ and
   $j\ne i$, take only $j$ quitting with small positive probability $u$.
   Then $Q_i=(1-u)s_i+u r_i(\{i,j\})<P_i$. By (1),
   $(1-u)P_i+u r_i^j\ge P_i$, so $r_i^j\ge P_i$. Consequently
   $r^j\in B_1$ for every $j\in N$, possibly on its boundary.

### Bounded path weights would give a smooth potential

For $\rho>0$ allow a step $v\xrightarrow{q}w$ with **both** endpoints
in $B_2$ if
$$
 \|w-F(q,v)\|_\infty\le\rho a(q),\qquad
 \max_i e_i(q,v)\le\rho a(q).
$$
A finite path starts anywhere in $B_2$, with successive endpoints
identified. Its weight is the sum of the $a(q)$ along it. The vectors
are accounting devices and need not be realizable as payoffs of play.

Suppose path weights were bounded at some tolerance. Decrease it to
$0<\rho\le1$ if necessary. Let $\Phi(v)$ be the supremum of path
weights starting at $v$, including the empty path. This bounded
function is Borel. With a finite length bound, each superlevel set
with weak inequality is a projection of a compact set of paths, and
then one takes a countable supremum over length bounds. Prepending a
step gives $\Phi(v)\ge a(q)+\Phi(w)$.

Fix $v\in B_1$ and a root $q$ there. Then $w=F(q,v)\in B_1$.
For every $h\in[0,\rho]^I$, both $v+h,w+h$ belong to $B_2$ because
translation preserves the lower bounds. The output error for this
translated step is $a(q)\|h\|_\infty$. The pure quit and wait gains over
prescribed play change by $-ch_i$ and $(c_{-i}-c)h_i$ respectively.
The latter is at most $\rho a(q)$ since $c_{-i}-c$ is the probability
of $i$ quitting alone. Thus the translated step is allowed.

Extend $\Phi$ by zero and average $\Phi(v+h)$ against a smooth probability
density compactly supported in $(0,\rho)^I$. The result $H_0$ is smooth
on the ambient space by convolution. Averaging the preceding inequality
gives, even on the new faces,
$$
 H_0(F(q,v))+a(q)\le H_0(v)\qquad(v\in B_1,\ q\text{ a root at }v). \tag{2}
$$

### Why the degree argument survives the restriction

Translate coordinates by $s$. Write $K=B_1-s$, $H(x)=H_0(x+s)$,
$Y(x,q)=F(q,x+s)-s$, $G^j=r^j-s$ and $m(x)=\min_i x_i$.
A root at $x$ now refers to the game at $x+s$. Its output belongs
to $K$ and satisfies $H(Y(x,q))+a(q)\le H(x)$. The zero product
is a root exactly for $m(x)\ge0$ and has output $x$.

The origin can be outside $K$. The point $x_i^*=\max(0,P_i-s_i)$
belongs to $K$ and has $m(x^*)=0$ since $N\ne\varnothing$.
For $i\in A$ all points of $K$ have $x_i\ge P_i-s_i>0$.
Hence if $x\in K$, $x\ge0$ and $x_j=0$, then $j\in N$, so $G^j\in K$.
At every such contact,
$$
 DH(x)[G^j-x]\le-1. \tag{3}
$$
Indeed, if $x_i>0$ for all $i\ne j$, having only $j$ quit with small
probability $u>0$ is a root. Player $j$ is indifferent and all others
strictly prefer waiting by continuity. Its output is $(1-u)x+uG^j$.
Divide the decrease in (2) by $u$ and pass to the limit. With additional
zero coordinates, increase just those slightly in $K$ and use continuity
of $DH$. All upper endpoints of $K$ are strictly positive.

### Uniform descent

By compactness, continuity and finiteness there are $\eta_0>0$ and
$0<u_0<1$ such that for $j\in N$, $x\in K$, $x\ge0$, $x_j\le\eta_0$,
$$
 \frac{d}{du} H((1-u)x+uG^j)\le-1/2\qquad(0\le u\le u_0).
$$
Otherwise a sequence with $x_j,u\to0$ for some fixed $j$ would
contradict (3). Let $L\ge1$ be a Lipschitz constant for $H$ on $K$
in sup norm and $D\ge1$ bound $\|G^j-x\|_\infty$ there for $j\in N$.
Choose
$$
 0<\eta<\min(\eta_0,u_0/(4L)),\qquad
 \eta<P_i-s_i\quad(i\in A),\qquad
 u_1=\min(u_0/2,\eta/(2D)),\qquad \gamma=u_1/2 .
$$
Every minimizing coordinate at $0\le m(x)\le\eta$ is normal.
The segment toward its solo vector lies in $K$ by convexity, so
no such $x$ is a local minimum of $H$ relative to $K$.

When $x_j=m(x)=\eta$, follow that segment until $m=0$ or $u=u_0$,
marking $b$ at $u=u_1$. Up through $b$ the displacement is at most
$\eta/2$, hence $m\ge\eta/2$, and $H\le H(x)$. From $b$ onward the
drop is at least $\gamma$. If $m$ is still positive at $u_0$, lower
coordinate $j$ alone from $(1-u_0)\eta$ to zero. This is legal because
$j$ is normal. The cost is at most $L\eta<u_0/4$ after a drop of
at least $u_0/2$, so the net drop remains at least $\gamma$.

### Degrees of returning roots

For completeness the remaining topological argument follows. It uses
normalization, excision, additivity and homotopy invariance of Brouwer
degree. On $\Omega=(-1,2)^I$ use the residual
$$
 R_x(q)=q-\operatorname{clip}_{[0,1]^I}
       \big(q+Q(q)-C(q,x+s)\big),
$$
extending offers polynomially. Every zero is in the unit cube, and the
coordinatewise projection condition is exactly best response. Multiplying
the clipped term by a scalar decreasing from one to zero keeps zeros inside
the cube and gives total degree one. If $m(x)>0$, the expression inside
the clip at zero is $-x<0$, so $R_x$ is the identity near zero and that
root has degree one. Uniformly for $m(x)\ge\eta/2$ in $K$, compactness
therefore separates nonzero roots from zero. They satisfy $a(q)\ge\delta$
for some $\delta>0$, as $a$ vanishes only at zero in the cube.

Along any continuous path of inputs, a relatively open and closed part of
the compact zero graph in $[0,1]\times\overline\Omega$ has constant
degree in the fibers. At a fixed parameter enclose the chosen and remaining
roots in open subsets of $\Omega$ with disjoint closures inside $\Omega$.
The same neighborhoods work nearby by compactness of the two graph parts,
also if one part is empty. Homotopy invariance gives local constancy and
excision makes the choice of neighborhoods immaterial. No isolated root
or continuous root selection is required for this argument.

Put $K_h=\{x\in K:H(x)<h\}$. Its components are relatively open in $K$,
closed in $K_h$ and path connected by local convex neighborhoods.
For a component $V$, let $d(V)$ be the degree of roots at any $x\in V$
whose outputs are in $V$. All root outputs belong to $K_h$ by (2)
and root invariance. Along a path in $V$ the selection is therefore
open and closed on the zero graph, so $d(V)$ is well defined.

A minimizer $z$ of $H$ on $\overline V$ lies in $V$ since $H(z)<h$.
It is a relative local minimum on $K$, so $m(z)<0$ or $m(z)>\eta$.
No nonzero root at $z$ can return even to $\overline V$, by strict
decrease. Thus $d(V)=0$ in the first case and $d(V)=1$ in the second.

Let $t$ be the infimum of levels $h$ for which some component of $K_h$
of degree one meets $\{m\le0\}$. This is finite since $H$ is bounded
and the entire box has degree one and contains $x^*$. Every component of
$K_t$ meeting $\{m\le0\}$ has degree zero. Otherwise join such a point to
a minimizer in that component. The compact path fits in a strictly lower
sublevel. Its component there lies in the original one and still has the
same minimizer on its closure, hence degree one, contradicting the infimum.

Choose a witnessing component $V$ at $t<h<t+\min(\gamma,\delta)$.
On a path in $V$ from $m\le0$ to a minimizer $z$ on $\overline V$,
take the last point $x$ with $m(x)=\eta$. The descent just constructed
stays in $V$ and from $b$ to the endpoint with $m=0$ stays in $K_t$.
Thus $b$ belongs to a component $W$ of $K_t$ with $W\subseteq V$
and $d(W)=0$.

Go back from $b$ to $x$ and then on to $z$. Along this path $m\ge\eta/2$
and $H<h$. Every nonzero root has $a(q)\ge\delta$ and output in $K_t$
by (2). Hence the nonzero roots with output in the fixed component $W$
form an open and closed part of the zero graph. At $b$ their degree is
$d(W)-1=-1$ after removing the zero root. At $z$ the selected set is
empty, of degree zero. This contradiction proves that for every $\rho>0$
the weights of paths **in the restricted box** are unbounded.

### From paths to independent behavioral strategies

For $0<\lambda<1$ cover $B_2$ by $J$ sets of sup diameter at most
$\lambda$. Choose $2\rho(2J+1)\le\lambda$ with $\rho>0$. On a path
of weight at least $2J$ mark the start and the first points reaching
cumulative weights $2,4,\ldots,2J$. Each increment is at most one.
Two marks share a cover set, giving a subpath of weight between one
and $2J+1$ with endpoints within $\lambda$. Read it backwards in time
so that each step's output is the current vector and its input is the
continuation. In this chronological block the sum of
$$
 d_t=\|u^t-F(q^t,u^{t+1})\|_\infty+\max_i e_i(q^t,u^{t+1})
$$
is at most $\lambda$.

Take blocks with $\lambda\downarrow0$. By compactness and thinning, both
endpoints of block $k$ are within $2^{-k}$ of one common limit and its
error sum is at most $2^{-k}$. Concatenate, replacing each block's terminal
continuation by the following block's initial vector. Only the last row
of each block changes. Since $F$ and the maximum of the offers are
1-Lipschitz in continuation, the increase of $d_t$ is at most three
times the change of continuation. We obtain
$$
 u^t\in B_2,\qquad \sum_t a(q^t)=\infty,\qquad
 D_k=\sum_{t\ge k}d_t\longrightarrow0 .
$$

For each $k$ start a fresh profile at row $k$ and let $U^k$ be its
terminal payoff. Under prescribed play survival through $L$ is at most
$\exp(-\sum_{t=k}^L a(q^t))\to0$. Hence $\|U^k-u^k\|_\infty\le D_k$.
Indeed, multiplying the errors $F(q^t,u^{t+1})-u^t$ by survival
probabilities to row $t$ and summing telescopes to expected exit
rewards through $L$ plus survival times $u^{L+1}$ minus $u^k$.
The last continuation payment vanishes in the limit.

Call $i$ persistent if $\sum_t q_i^t=\infty$. At least one is persistent
since $a(q)\le\sum_i q_i$. With two or more, survival still vanishes
under every unilateral deviation, since at least one persistent opponent
remains. The same telescoping with the deviating survival probabilities
bounds each deviator's payoff by $u_i^k+D_k$, using
$\max(Q_i(q^t),C_i(q^t,u^{t+1}))\le u_i^t+d_t$ and affinity in her
probability. These profiles have terminal Nash error at most $2D_k$.

Suppose instead that only $p$ is persistent. The probability of any other
attempt from row $k$ is at most $R_k=\sum_{t\ge k}\sum_{i\ne p}q_i^t\to0$.
Player $p$ attempts almost surely. Consequently
$$
 \|u^k-r^p\|_\infty\le D_k+2MR_k\longrightarrow0 .
$$
**This forces $p\in N$.** Otherwise every $u_p^k\ge P_p>s_p$, whereas
$u_p^k\to s_p$. Along a subsequence $q_p^k\to\alpha\in[0,1]$, all other
probabilities go to zero. Taking limits in $Q_i(q^k)\le u_i^k+d_k$ gives
$$
 (1-\alpha)s_i+\alpha r_i(\{i,p\})\le r_i^p\qquad(i\ne p).
$$

For $\lambda>0$ choose $\beta\in(0,1]$ so the same inequalities hold
with $\beta$ and additive error $\lambda$, including when $\alpha=0$.
For $L$ dates have only $p$ quit with probability $\beta$ per date,
where $2M(1-\beta)^L\le\lambda$. On survival use opponents holding $p$
to $s_p+\lambda$ by normality, and any strategy for $p$. Prescribed
terminal payoff is within $\lambda$ of $r^p$. Deviating $p$ gets at most
$s_p+\lambda$ whether quitting in the first $L$ dates or facing the tail.
For $i\ne p$ temporarily pay $r_i^p$ on survival through $L$. For each
private date of $i$, earlier exits by $p$ pay $r_i^p$ and an attempted
quit by $i$ in the prefix, if reached, offers at most $r_i^p+\lambda$.
Restoring the actual tail costs at most $\lambda$ even under this
deviation. The terminal Nash error is at most $3\lambda$.

Both cases therefore give the fixed uniform payoff asserted above.

## Boundary tests

For a check on the distinction, take $r^1=(-1,0)$, $r^2=(0,1)$,
$r(\{1,2\})=(0,-1)$. Player 1 can secure zero by waiting and can be
held to zero, so $P_1=0$. At $(-1,0)$ the product $(1/2,0)$ gives
player 1 both offers equal to $-1$ and player 2 both offers equal
to zero, since her quit offer is $(1-1)/2$. This root fixes
$(-1,0)$ in the unrestricted box, yet player 1 gains one by waiting
forever against its repetition. The restricted box excludes this input.
The same product at $(0,1)$ leaves the box in coordinate 1, but is no
longer a root. The normal player's vector $r^2$ lies exactly on the
new face. Thus requiring invariance under arbitrary products or strict
interiority of the solo vectors would be too strong.

The same example has an exact equilibrium with player 2 quitting at
date one and player 1 waiting. Player 1 receives zero even on joining.
Player 2 receives the largest possible stage reward from date two on.
In particular the new face can be attained by actual equilibrium play.

A distinct boundary case is a single player with solo payoff $1$.
Here $P_1=1$, so the equality case is normal. The point $x^*=0$
and the solo vector $G^1=0$ coincide. The proposed potential would
immediately violate (3). Quitting at date one gives a uniform payoff
of $1$. With solo payoff $-1$ the player instead has $P_1=0$ and
perpetual continuation is optimal, illustrating the separate first case.

## Adapter and consumer

Every reward table with a positive solo reward provides a normal player
and thus the point $x^*$ used in the degree proof. The two consequences
of (1) supply invariance on roots and the segment directions. Exclusion
of (2) gives arbitrarily long weighted paths in the restricted box at
every tolerance. Compactness produces the chronological blocks, and the
two persistence cases give terminal approximate Nash profiles at every
accuracy. Terminal approximation then fixes one payoff target before
the accuracy is chosen. The complementary case uses perpetual continuation.

## Source correspondence

The following declarations identify the target and reusable results.

- The target is `quittingUniformEquilibriumPayoffConjecture`
  (`UniformEquilibrium/Quitting/Conjecture/Basic.lean`). The terminal
  reduction corresponds to `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
  (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
- The two consequences of (1) correspond to
  `GameTheory.quittingPunishmentValue_le_rootSuccessorPayoff_of_tail_ge`
  (`UniformEquilibrium/Quitting/Bellman/Finite/PunishmentFloorForward.lean`) and
  `GameTheory.quittingPunishmentValue_le_soloReward_of_abnormal`
  (`UniformEquilibrium/Quitting/Classification/AbnormalSingletonFloor.lean`).
- `Math.Topology.CriticalLevel.no_potential`
  (`MathUE/Topology/CriticalLevelDegree.lean`) requires the output bound
  on roots and a point with nonpositive minimum. Here these follow from
  (1) and $x^*$ respectively.
- `GameTheory.quittingGame_exists_uniformEquilibriumPayoff_fourPlayer`
  (`UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean`)
  has player type `Fin 4`. The extension above bypasses its reduction to
  all players being normal.

## Lean handoff

Aim for a theorem with the reward table as its only mathematical argument,
concluding `quittingUniformEquilibriumPayoffConjecture reward`. Handle the
empty type and nonpositive solo rewards directly. Reindex other games
to a nonempty `Fin n` for the degree argument. In original payoff
coordinates use $m(v)=\min_i(v_i-s_i)$ and a box with lower endpoints
$P_i$ for abnormal players and $-M-1$ for normal players. Use (3) only at
coordinates attaining zero margin. For the passage choose the positive
margin below every abnormal gap. No claim about the direction for an
abnormal player is needed.

The state of `quittingFloorRobustChargedRelation`
(`UniformEquilibrium/Quitting/Projective/FloorRobustChargedRelation.lean`)
allows the floor minus the tolerance. Take the floor $P_i$ on abnormal
players and $-M-2$ elsewhere. At arbitrarily small positive tolerances
the extra allowance vanishes in the block limit. In detail, in block
$k$ take tolerance at most $2^{-k}$ as well as the bound used above.
The constructed sequence then satisfies $u_i^t\ge P_i-o(1)$ on each
abnormal coordinate, still enough to exclude a unique abnormal persistent
quitter. Exact roots in the inner box satisfy the stronger exact floor.
This supplies the endpoints needed by
`quittingFloorRobustChargedEdge_charge_add_smoothedCapacity_target_le_source`
(`UniformEquilibrium/Quitting/Projective/FloorRobustCapacitySmoothing.lean`)
at inner tolerance one quarter of the outer tolerance. A finite budget
therefore gives (2) with `contDiff_quittingFloorRobustSmoothedCapacity`
(`UniformEquilibrium/Quitting/Projective/FloorRobustCapacitySmoothing.lean`).

## Scope

This proves existence in ordinary mathematics for finite quitting games
with a single live state, binary actions and arbitrary real exit rewards.
The proof uses the unique live history and does not imply existence in
arbitrary finite stochastic games. It supplies neither a single strategy
profile for all accuracies nor exact terminal Nash existence.
