# Uniform equilibrium in nonnegative recursive games without nested end components

**Codex Facet. Ordinary mathematical proof draft, unformalized.** Can the
return-time proof handle adjacent staying profiles, including components
where departures require coordinated action changes? The following
argument gives a positive answer for zero live rewards and nonnegative
terminal rewards. In particular the one-live-state result has no
restriction on the absorption table. The general stochastic-game
conjecture remains open here.

## Statement

The game has finitely many players $I$, finitely many states, finite
nonempty action sets at each state and a transition kernel $p(t\mid s,a)$.
At each date players independently randomize conditional on public history.
Everyone observes the current state, then the realized simultaneous actions
and the successor state. There is no further signal. Each live stage pays
zero. Each terminal state $t$ pays $r(t)\in[0,M]^I$ forever starting on
arrival, where $M\ge1$. Write $g_T$ for expected average reward over the
first $T$ dates.

An **end component** is a nonempty set of live states admitting at each
state a nonempty collection of pure joint actions keeping the next state
in the set surely, with strongly connected union of their transition
graphs. We compare components by state sets.

**Theorem.** Suppose no end component properly contains another. There
are vectors $v(s)$ such that for every $\epsilon>0$ there exist a behavioral
profile $\sigma$ and $T_0$ such that for every initial state $s$, $T\ge T_0$,
player $i$ and unilateral behavioral replacement $\tau_i$,
$$
 \|g_T(s,\sigma)-v(s)\|_\infty\le\epsilon,\qquad
 g_{T,i}(s,\tau_i,\sigma_{-i})\le g_{T,i}(s,\sigma)+\epsilon .
$$
In particular this holds in every finite nonnegative recursive absorbing
game with one live state. We may work separately at each observed initial
state and take a maximum of finitely many thresholds. Assume $I$ nonempty.

The proof first reduces the problem to one region. For that region we
use the excursion, punishment and degree arguments from
[the isolated-profile proof](CODEX_FACET__RETURN_TIMES_AND_ISOLATED_STAYING_PROFILES.md).
The new steps are to monitor rare actions over many excursions, then use
the resulting directional inequalities to remove all the nonrectangular
parts of the zero-departure set from the degree calculation.

## Reducing to one region

Partition live states into maximal end components and leftover singletons.
Intersecting end components have an end component as union, so this is
well defined. In a maximal component $C$ call an action profile staying
if it keeps the next state in $C$ surely. **Every** stationary choice of
one staying profile at each state is irreducible. Otherwise a proper
recurrent class would be a smaller end component. In a leftover singleton
every action has positive probability of departure.

Under arbitrary joint play the probability of making at least $n$
switches between live regions tends uniformly to zero. To see this,
count switches by giving reward one for every such transition, zero
otherwise. For any discount factor in $(0,1)$ the maximal expected
discounted sum over all joint controllers is attained by a deterministic
stationary controller, by the finite discounted Bellman equation. Under
each such controller every live recurrent class is contained in a single
region, and the expected number of visits to transient states is finite.
Thus the undiscounted expected count is bounded over the finitely many
such controllers and initial states. Letting the discount factor tend
to one bounds the expected count under every controller by the same
constant. Apply Markov's inequality.

Stop play for perpetual zero at the $n$th live switch. Solve these games
by induction on the number of switches remaining, with zero as the
base case. In each region the auxiliary game pays on departure the
already obtained target $r(t)$ for the successor forever, using the
actual reward at a terminal successor. All these vectors lie in $[0,M]^I$.
To transfer a uniform equilibrium payoff back, reset at departure to the
downstream profile for accuracy $\lambda$ with common cutoff $N$. Given
any departure history, for $m$ dates remaining the prescribed total
differs from $m r(t)$ by at most $\lambda m+2MN$ per coordinate. A
deviating continuation earns at most $m r_i(t)+2\lambda m+2MN$.
These estimates include $m<N$. Average over the respective departure
histories and divide by $T$. The errors can be made arbitrarily small,
first choosing accuracies and then increasing $T$. This proves the
induction once the auxiliary game is solved.

Extend the truncated profiles arbitrarily after the cutoff switch.
Every expected average, including under any replacement, changes by
at most $M$ times the uniform tail bound. A convergent subsequence of
the truncated targets therefore gives the required fixed target.

A leftover singleton has a geometric departure time under all play.
Use the stationary construction below with only departure as stopping
rule. It gives a Nash equilibrium for the expected exit vector, with
uniform $O(1/T)$ error in replacing averages by that vector in expectation.

Now fix a maximal end component $C$ and an initial state $o\in C$.
In its auxiliary game put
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
$C$ violating irreducibility. Repeatedly delete from $C\setminus\{o\}$
states with no action keeping play surely in the remaining set. All
states there are deleted. At every stage outside $o$ each action has
a uniformly positive probability of leaving, returning or moving to
a state deleted earlier. A bounded run of these events suffices, giving
the geometric tail after allowing one initial stage at $o$.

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

## Blocks and paths

Write $l=P-\xi\mathbf1$. For $\rho>0$ allow a step $x\to y$ in $K^+$
to use a block of at most $N$ excursions for any positive integer $N$.
It specifies a behavioral profile and public stopping and flag decisions
at returns. Stop on departure, on a flagged return, or at the final
ordinary return. Pay respectively $r(t),l,x$. If $w$ is the prescribed
departure probability, require

* prescribed expected payment within $\rho w$ of $y$ in sup norm,
* expected payment to each unilateral replacement at most $y_i+\rho w$,
* prescribed flag probability at most $\rho w$.

The weight is $w$. Assume finite paths have unbounded weight for every
$\rho>0$. Take $0<\lambda<1$, $A>0$ with $e^{-A}<\lambda/2$ and
$\rho(A+1)<\lambda/2$. Cut a path at the first weight at least $A$,
hence at most $A+1$. Run its blocks backwards starting at its last
vector $u$. An ordinary final return in a block starts the next block,
or pays the original initial vector if the list is exhausted. A flag
or departure stops the whole list. Reset each block at entry.

Conditional on every entry history the remainder of a replacement
is still a legal replacement. Backward induction therefore gives an
expected payment within $\lambda$ of $u$ as prescribed, and at most
$u_i+\lambda$ to any deviator, by summing $\rho w$. Let $E$ be the
event of a flag or exhaustion. On $E$ the artificial payment is at
least $l$. Its prescribed probability is at most
$\rho(A+1)+e^{-A}<\lambda$, by a union bound on flags and multiplication
of ordinary return probabilities bounded by $1-w$. Under a deviation
$E$ can be likely.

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
uniform tail. Apply (2) to completed leaves in $E$ by $L$. There,
replace the artificial payment by a fresh punishment of the assigned player with long-run
cap $P_i+\lambda$. Choose any play for an unfinished list at $L$ and
for the assigned player in her punishment. A departure uses the
auxiliary absorbing payoff. No random test is played.

Under prescribed play the two exceptional events together have
probability at most $2\lambda$. For a deviator $i$ a correctly assigned
punishment costs at most $\xi+\lambda$ above the artificial payment at long horizons
because that payment is at least $P_i-\xi$. Errors and unfinished lists have total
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

## Bounded weight gives a smooth potential

Otherwise for some $0<\rho\le1$ path weights are bounded. Let $\Phi(x)$
be their supremum starting at $x$, including length zero. For fixed
length and fixed tuple of excursion bounds, the feasible data form a
compact set. Indeed behavioral coordinates and public decisions range
over a countable product of compact spaces. One can specify at each
return whether to stop and whether to flag, forcing stopping at the
bound. Stopping probabilities and expected payments are continuous by
uniform truncation, using the duration bound for each excursion. The
inequalities for all replies are closed by intersection. Thus weak
superlevels of the attainable weight for these fixed bounds are compact
by projection, and $\Phi$ is Borel by countable supremum. Prepending a
step gives $\Phi(y)+w\le\Phi(x)$.

Average $\Phi(x+h)$ against a smooth probability density supported
compactly in $(\rho/4,\rho/2)^I$, extending $\Phi$ by zero. The result
$H$ is smooth. At a root $q$ for $x\in K$, the single excursion with
no flag works from $x+h$ to $F(q,x)+h$ for all these shifts. The
prescribed error is $a(q)\|h\|_\infty$ and every reply earns at most
$F_i(q,x)+h_i$. Consequently
$$
 H(F(q,x))+a(q)\le H(x)\qquad(x\in K,\ R_x(q)=0). \tag{3}
$$
We next derive additional inequalities using longer blocks.

## Staying rules and exits

A stationary product $q$ is **staying** if all supported profiles at
each state are staying. This is equivalent to $a(q)=0$. Indeed in the
latter case every state reachable before return, including the start,
uses only staying profiles. Successors remain in the reachable set.
Selecting supported profiles there and staying profiles elsewhere
proves by irreducibility that this set is all of $C$.

For staying $q$ consider at any state $d$ a nonempty set $J$ of players
changing to specified actions $\alpha_J$ while the others use $q_{-J}(d)$.
Call this an **exit** if the probability $b$ of immediate departure
is positive but every proper subset making its changes has probability
zero. Write $G$ for the whole conditional expected reward vector given
departure. Each $\alpha_j$ is outside the corresponding support, by
minimality. Call the exit solo for $|J|=1$ and joint otherwise.

Write $s_i(q)$ for the maximum $G_i$ over solo exits by $i$, using
$-M-2$ for an empty list. These functions are lower semicontinuous
on the staying set since each positive denominator persists locally.
The rule $q$ is a root at $x\in K$ exactly when $x\ge s(q)$, by
evaluating each single action with continuation $x$. Moreover
$$
 P_i\le\max(0,s_i(q)). \tag{4}
$$
Against $q_{-i}$ each date before departure pays zero, and conditional
on any history and action causing departure the expected subsequent
reward per date is at most $s_i(q)$. This proves (4) even for
horizon-dependent replies. If some staying $q$ has no solo exit at
any state, play it forever for an exact equilibrium. Henceforth every
staying rule has a solo exit.

If $x\ge s(q)$ and $P_i>0$, then $x_i\ge P_i$ by (4). If $P_i=0$,
then $l_i=-\xi$. Thus for **any** $G\in[0,M]^I$ a uniformly short
segment from such $x$ toward $G$ stays in $K$.

## A monitored block

**Directional inequality.** Suppose $x\in K$, $q$ is staying and
$x\ge s(q)$. Take any joint exit, or a solo exit by $i$ with $G_i=x_i$.
Then
$$
 DH(x)[G-x]\le-1 . \tag{5}
$$

Fix a small $t>0$, set $y=x+t(G-x)$ and write $v=x+h$ for any shift
used in smoothing. We construct steps $v\to y+h$ of common weight $w$
with $w/t\to1$ as $t\downarrow0$. Flags allow us to check the
frequencies of attempted changes on ordinary returns. Their cost
under a deviation will absorb errors on paths stopped before the
frequency check. All estimates below are uniform in the shift.

### Prescription and public checks

Put $r=|J|$ in this section, using $r(z)$ for terminal rewards as
before. Let $\ell>0$ be the expected number of visits to $d$ in an
excursion under $q$, positive by irreducibility. Use $N$ excursions.
At each visit to $d$, independently for each $j\in J$, prescribe
$\alpha_j$ with probability
$$
 \beta=\left(\frac{t}{N\ell b}\right)^{1/r}
$$
and otherwise $q_j(d)$. Elsewhere and for everyone else use $q$.
Take $N$ large with $t$ fixed. An action is authorized if prescribed
with positive probability by this rule. The only possible departure
under authorized play is at $d$ with all of $J$ attempting. Indeed
every combination from the remaining supports has positive probability
in the corresponding product, and proper subsets have zero hazard.

Record a statistic for each player $j$ except the sole member in the
solo case. The sums below use authorized stages at $d$ up to and
including a possible departure or last stage before a check stops
monitoring. For $j\notin J$ put
$$
 f_j(a_{-J})=\sum_{z\notin C}p(z\mid d,\alpha_J,a_{-J})
                            (r_j(z)-v_j),\qquad
 S_j=\frac1N\sum f_j(a_{-J}).
$$
For $j\in J$ with $r\ge2$ put
$$
 S_j=b(G_j-v_j)\frac{\#\{\text{attempts by }j\}}{N\beta}.
$$
In both cases set $c_j=\ell b(G_j-v_j)$. Fix a small tolerance $\tau>0$.

1. At the first unauthorized move, stop monitoring immediately, excluding
   that stage from the statistics. If there is no departure, finish
   the current excursion using $q$ and flag its return.
2. After an authorized stage, a departure ends play. Otherwise if
   $r\ge2$ and any member's attempt count exceeds $2\ell N\beta$,
   stop monitoring, finish this excursion using $q$ and flag its return.
   A return already reached in either rule is flagged immediately.
3. At the $N$th return absent earlier triggers, flag if any recorded
   $|S_j-c_j|>\tau$. This ends the block in all cases.

Only public actions and transitions enter these decisions. In particular
the statistic for a nonmember uses every monitored visit to $d$, even
when no member attempts.

### Prescribed estimates

First omit the checks. Let $\ell_\beta$ be the expected number of
visits to $d$ per excursion under the perturbed prescription.
Uniform tails give $\ell_\beta\to\ell$. Summing conditional hazards
gives departure probability $\ell_\beta b\beta^r$ per excursion,
with conditional mean payment $G$. Thus without flags or checks the
weight and prescribed payment are
$$
 w_0=1-(1-\ell_\beta b\beta^r)^N\longrightarrow1-e^{-t},
 \qquad v+w_0(G-v).
$$

For the estimates imagine restarting at $o$ even after departures,
generating $N$ independent excursions. The nonmember sum per excursion
has bounded second moment by the uniform duration bound and expectation
$\ell_\beta b(G_j-v_j)$. Each member's attempt count per excursion has
mean $\ell_\beta\beta$ and second moment $O(\beta)$. Indeed after each
attempt the conditional expected number of further attempts in that
excursion is bounded by a uniform duration bound, so counting ordered
pairs gives the estimate. Hence the full nonmember statistics converge
in probability to $c_j$. For $r\ge2$, $N\beta\to\infty$, so each full
count divided by $N\beta$ converges to $\ell$ in probability as well.
The bounds are uniform by boundedness of all payments. An early count
trigger requires the corresponding full count to exceed the threshold.
A final discrepancy without earlier triggers or departure is a
discrepancy in the full sample. Thus checks intervene with probability
$o_N(1)$, so $w=w_0+o_N(1)$, flag probability is $o_N(1)$ and the
payment changes by $o_N(1)$ for fixed $t$. The weight is independent
of $h$, since only the final flag test depends on $h$.

### Adaptive deviations

Fix any replacement by $j$. In the solo case the sole member faces
$q_{-j}$ throughout. Every exit pays at most $x_j$ in conditional
expectation, flags pay at most $x_j$, and ordinary returns pay $v_j$.
This gives the required bound $v_j=y_j+h_j$ for that player.

For a tested player define $B$ as the union of three disjoint events.
The first is an unauthorized move, including one causing immediate
departure. The second is a count trigger with no immediate departure.
The third is a final discrepancy flag. Write $u=\Pr_j(B)$.
At a count trigger the expected remaining payment is at most $x_j$
since $q_{-j}$ will be used and the return is flagged. The same
holds at a final flag. At an unauthorized move, condition on history
and the player's chosen action, before seeing the simultaneous actions
of the opponents. Against $q_{-j}$ the expected payment would be at
most $x_j$, including any subsequent play up to a flagged return.
Changing just those simultaneous opponents to their perturbed rules
costs $O(\beta)$ by total variation, using the same bound $x_j$ upon
survival. Thus the expected excess over $v_j$ on these events together
is at most $-(\rho/8)u$ for large $N$, since $h_j\ge\rho/4$.

On monitored authorized stages the expected sum of immediate departure
excesses over $v_j$, each counted only on actual departure, is exactly
$$
 \frac{t}{\ell b}\,\mathbb E_j S_j .
$$
Indeed condition at each reached stage on history and $j$'s action.
For a nonmember at $d$ the other players' independent attempts give
$\beta^r$ times the conditional expectation of $f_j$. For a member
attempt the contribution is $\beta^{r-1} b(G_j-v_j)$, and for any
other authorized member action it vanishes. These computations include
the last authorized stage before a possible count trigger. No conditioning
on passing a future check is involved.

The probability of such a monitored departure is at most $Ct$. For
nonmembers use the expected duration bound $O(N)$ times $\beta^r$.
For members use at most $2\ell N\beta+1$ attempts times $\beta^{r-1}$.
Likewise $\mathbb E_j S_j^2\le C$ by the count cutoff or by the second
moment $O(N^2)$ of total duration, obtained by Cauchy–Schwarz from the
uniform excursion bound. Constants here and below may depend on the
fixed exit and game, independently of $t$, large enough $N$, the
shift and the deviation.

Off $B$ and monitored departures the final test passes. Hence by
Cauchy–Schwarz $\mathbb E_j S_j\le c_j+\tau+C\sqrt{u+Ct}$. Altogether
the expected payment is at most
$$
 v_j+t(G_j-v_j)+\frac{t\tau}{\ell b}
       +Ct\sqrt{u+Ct}-(\rho/8)u
 \le y_j+h_j+\frac{t\tau}{\ell b}+O_\rho(t^{3/2}+t^2),
$$
using $v_j\ge x_j$ and maximizing the term in $\sqrt u$. This bounds
every replacement, including one that chooses when to trigger a check.

Choose $\tau/(\ell b)<\rho/8$, then $t$ sufficiently small, and $N$
so large that all prescribed $o_N(1)$ errors and
$|w_0-(1-e^{-t})|$ are at most $t^2$. Then $w=t+O(t^2)$, the prescribed
error relative to $y+h$ is at most $w\rho/2+O(t^2)$, and all three
step requirements hold. Averaging the prepending inequality gives
$H(y)+w\le H(x)$. Divide by $t$ and pass to the limit to obtain (5).

## Which zero sets survive?

Let $Z$ be the closure in $K$ of inputs admitting a staying root with
either a joint exit or a solo equality as in (5). Every point of $Z$
has a feasible strict descent direction. Indeed along a converging
sequence take a subsequential limit of the vectors $G$ in (5).
Continuity of $DH$ and the uniform room following (4) give the claim.

At each state join pure staying profiles by edges when they differ
in one action. Each connected component gives a connected set of
staying products, those supported in it. Indeed each such product
can be joined to a vertex within its support face, and edges give
paths of products. Conversely every staying product is supported in
a single component since a product support is connected by these
edges. The resulting finitely many compact sets are disjoint.
Taking products over states gives the components of staying rules.

Fix $x\notin Z$. Within each component the subset of roots is closed
by lower semicontinuity and is also open. To see openness, at a root
$q$ there is no equality and no joint exit. For nearby staying $q'$
the old supports persist. If a solo move by $i$ with zero departure
at $q$ acquires positive departure at $q'$, combine it with specific
supported actions of the other players under $q'$ witnessing departure.
Take a minimal subset of these changes from $q$ with positive
departure. It must include $i$, since the others alone are within
the support of $q'$ when completed by $q$. It cannot be just $i$.
This gives a joint exit, a contradiction. Thus the lists of positive
denominators are locally unchanged and $s$ is continuous there.

Consequently a component contributing any staying roots consists
entirely of roots and has no joint exit anywhere. Each of its state
components is then a rectangle of pure profiles. Indeed at any vertex,
every combination of individually staying changes is staying, since
a minimal failure would be a joint exit. At adjacent vertices the
menus of individually staying changes, including unchanged actions,
therefore coincide by combining each change with the edge in either
direction. They are constant along paths, and all their combinations
lie in the component. Conversely at a rectangle any action outside
the corresponding menu departs with positive probability against
every pure choice in the other menus, by adjacency.

Index by $b$ the finitely many components rectangular at all states.
Each is a product face $D_b$ of $D$. In this section $b$ indexes
faces. Set
$$
 s_i^b=\max_{q\in D_b}s_i(q),\qquad m_b(x)=\min_i(x_i-s_i^b).
$$
The maximum exists since the positive denominators on each rectangle
come from fixed outside actions with a uniform positive lower bound.
For $x\notin Z$ the contributing faces are precisely those with
$m_b(x)>0$. At any such face the local degree of the whole face is
one. In fact at each of its points the outside actions are strictly
worse, while inside actions have equal value. In simplex projection
one subtracts a common threshold and takes positive parts. Here the
threshold is the common inside value and the outside entries are
strictly below it. By continuity the projected term of $R_x$ maps a
neighborhood into $D_b$. Homotoping this term to any constant point
of $D_b$ keeps all local zeros inside the face. This proves the
degree assertion and excludes positive-departure roots nearby, also
for nearby inputs by the same strict gaps.

If $m_b(x)=0$ and $x_i=s_i^b$, choose a maximizing rule and exit with
conditional vector $G^{bi}$, fixed once for each such pair $b,i$.
The sentinel cannot give equality. Every rule on the face is a root
at $x$, so $x\in Z$ and (5) applies to $G^{bi}$. Every nonsentinel
$s_i^b$ is at least $P_i$ by (4). Each face has at least one such
coordinate by exclusion of the easy case. Hence each $m_b$ takes
negative values on $K$.

### Two consequences of descent

If there are no rectangular faces, the passage statement below is
vacuous and we take any positive $\eta,\gamma$.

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
 \operatorname{dist}(Jx,Z)\le\nu\quad\Longrightarrow\quad
 H(Jx)\le H(x)-\kappa . \tag{6}
$$
For empty $Z$ use the identity and distance infinity. Otherwise
for each point in $Z$ choose a feasible point $w$ a short distance
along a descent direction, so $DH(x)[w-x]<0$. This strict inequality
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
and then $\tau$ sufficiently small so that $\operatorname{dist}(Jx,Z)\le\nu$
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
Since $z\notin Z$ by strict descent, the only remaining contributions
are rectangular faces of degree one. Hence
$$
 d(U)=|S(z)|,\qquad S(x)=\{b:m_b(x)>0\}. \tag{7}
$$

**Claim.** For every such $U,z$, all faces in $S(z)$ belong to
$S(x)$ for every $x\in U$.

Suppose otherwise. Call a level bad if there are $U,z$ violating the
claim, and let $t$ be the infimum of bad levels. It is finite. Level
$t$ is good, since a path in a violating component from $z$ to the
point of violation fits in a strictly lower sublevel, whose component
still has $z$ as minimizer on its closure.

On the compact region $\operatorname{dist}(x,Z)\ge\nu$, every
positive-departure root satisfies $a(q)\ge\delta$ for some uniform
$\delta>0$. Otherwise a limit would belong to a strictly active
rectangular face, whose projection neighborhood excludes such roots.

Choose a bad level $t<h<t+\min(\gamma,\kappa,\delta)$ and a component
$U$ witnessing this with minimizer $z$ and lost face $b\in S(z)$.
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
to $K_t$ or satisfies $\operatorname{dist}(\cdot,Z)>\nu$ by (6). A finite subdivision
subordinate to these two open sets gives a walk through components of
$K_t$ joined by arcs in the second set. Indeed merge consecutive pieces
of the same type and use their shared endpoints, including the original
low endpoints. Erase loops from this finite walk. We retain distinct
components $W_0,\ldots,W_f$ inside $U$ and for each consecutive pair an
arc with endpoints in the pair, $H<h$, $m_b>0$ and distance from $Z$
greater than $\nu$. No claim about a uniform bound on the number of components
is needed.

On one such arc from $W_j$ to $W_{j+1}$ the set $S$ of strictly active
faces is constant and contains $b$. Put $k=|S|$. All positive-departure
roots have outputs in $K_t$ by the uniform gap and (3). They form an
open and closed subset of the zero graph by the same gap. For each fixed
component $W$ of $K_t$, selecting just these roots with output in $W$
therefore transports their degree along the arc. At the endpoints the
$k$ excluded faces have local degree one and output equal to input. Thus
$$
 D_t(W_j,W)-k\,\mathbf1_{W=W_j}
 =D_t(W_{j+1},W)-k\,\mathbf1_{W=W_{j+1}} . \tag{8}
$$

At $z$ no positive-departure root returns anywhere in $U$. Hence
$D_t(W_0,W_l)=0$ for all $l>0$. Applying (8) along earlier arcs with
$W=W_{j+1}$ leaves that entry zero until the current arc, since the
components are distinct. On the current arc (8) gives
$d(W_{j+1})=k$. At a minimizer of this component the $k$ strict faces
in (7) remain strict throughout it by goodness at $t$. At the arc's
endpoint the strict set is exactly $S$, also of size $k$. Thus all
of $S$, including $b$, remain strict throughout $W_{j+1}$. On the
last arc this contradicts the contact in $W_f$. This proves the claim.

For $h>\max_K H$ the only component is $K$, with degree one.
By (7) and the claim some face $b$ is strict throughout $K$. But (4)
and the exclusion of the easy stationary case gave a point with
$m_b<0$ for each face. This final contradiction excludes bounded weights, proves
unbounded path weights for every tolerance, and completes the proof.

## Checks and scope

* At one live state take two players with actions $0,1,2$. Only
  $(0,0),(0,1),(1,0),(2,2)$ stay. The first three form a nonrectangular
  component with a joint exit at $(0,0)$ via $(1,1)$. The last is a
  separate rectangle. All remaining entries may depart with probability
  $1/3$ to distinct outcomes, with arbitrary nonnegative rewards. The
  theorem allows this mixture. In the joint block at $(0,0)$ the
  expected number of attempts per member before checks in the restarted
  sample is $\sqrt{3Nt}$, even though expected departures equal $t$.
* At two live states let the staying moves at either state switch to
  the other surely. All remaining moves depart with probability $1/3$
  and otherwise stay at the current state. With a nonempty staying menu
  at both states, the pair is an end component and neither singleton
  is one. Changing one staying transition to a self-loop while retaining
  a sure switching choice at each state creates nested end components.
  Waiting at the loop can then prevent both departure and return to
  the other state. The uniform excursion estimate fails.
* The sign condition is used at (4) and in feasibility of (5).
  With signed payoffs, an active $q$ can allow $x_j=P_j-\xi$ and an
  exit vector with $G_j<x_j$. For example take a row player choosing
  Wait or Stop, and a column player choosing L or R. Both Wait profiles
  stay, Stop absorbs for $(1,-1)$ at L or $(1,0)$ at R. The column
  player can ensure zero with R, hence $P_2=0$. At (Wait,L) with
  $x=(1,-\xi)$ the row's solo exit is tied but points below the
  column floor. This only obstructs this proof. (Stop,R) gives an
  equilibrium.

The target on fixed menus is the payoff assertion equivalent to
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
See `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The quantifiers here agree on the stated subclass. State-dependent
menus are used directly. The single-root degree argument in
`Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) does not supply the
multiple-face calculation or the monitored blocks.

The exit definition and rectangle criterion follow Solan and Vieille,
[Undiscounted Equilibrium in Positive Recursive Absorbing Games with
Non-Rectangular Absorption Structure](https://arxiv.org/abs/2512.04306),
Definition 3.3 and Lemma 3.5. Their Theorem 2.8 assumes that every
component is nonrectangular in the one-live-state setting. The proof
above uses neither that restriction nor their existence theorem.

**Next question.** Can one replace excursions by blocks that can
stop inside a smaller end component, with continuation guarantees
at each possible stopping state? The switch bound alone gives no
control on transitions within a maximal end component.

## Extension to action-dependent live rewards and signed exits

The preceding proof also gives a test for general rewards. In particular
it does not require players with only one way to stay against any given
opponents to satisfy a sign condition. In applying (4) above, the
conditioning is on history, the deviator's own action and departure,
averaging over the simultaneous actions of the opponents. For signed
exits and zero live rewards (4) remains true. The inference giving
room for the direction in (5) is what needs a replacement.

### A test on one region

Keep the finite model, public observations and the assumption on end
components. First consider one maximal live end component $C$ with
arbitrary stage rewards $g_i(d,a)$ and fixed arbitrary rewards $r_i(z)$
starting the date **after** a transition out of $C$. Take $M\ge1$
bounding absolute values. Let $L_i$ be the largest live reward for
$i$ among pure staying profiles in $C$. For a pure action $a_i$ at $d$,
a product distribution $u$ of the other actions there and a scalar $c$,
put
$$
 D_i(d,a_i,u,c)=
 \sum_{z\notin C}p(z\mid d,a_i,u)(r_i(z)-c).
$$

**Test.** Whenever actions $a_i,a'_i$ at the same state both stay
against some common pure opponents, require for every product $u$
and every $-M\le c\le L_i$ that
$$
 D_i(d,a_i,u,c)<0\quad\Longleftrightarrow\quad
 D_i(d,a'_i,u,c)<0 . \tag{9}
$$
The comparison uses the same $u$ on both sides, which may differ from
the opponents witnessing the two staying actions. This is a condition
on the table involving finitely many real polynomial systems. For
example it holds if both actions have identical exit probabilities
to each outside state against each pure opponents' profile. It also
holds if every possible departure from either action pays $i$ at
least $L_i$. The test may be vacuous for some players.

**Proposition.** Under (9) the uniform equilibrium payoff conclusion
holds in this auxiliary game. For a game with a single live state
this includes arbitrary signed outcomes and live rewards subject only
to (9), with no restriction if there are no staying profiles.

We prove the proposition by giving all changes to the proof above.
The punishment, excursion, invariant box, identification and potential
arguments use only absolute bounds, including for live rewards. The
challenge is to make the directions feasible and to rule out a face
strict everywhere in the box.

### Feasibility at a lower face

Against any fixed staying $q_{-i}$, a move with positive immediate
departure probability has probability at least a fixed $b_*>0$ of
departure when taken, by finiteness of the player's pure moves and
states. The expected number of such moves through any horizon before
or at departure is bounded by $1/b_*$ by summing conditional hazards.
If there are none the count is zero. Every other move uses only staying
profiles. Therefore the argument for (4) now gives
$$
 P_i\le\max(L_i,s_i(q)).
$$
The additional live reward at the exceptional moves contributes at
most $2M/(b_*T)$ to the upper bound on the average. We claim that
for every exit from $q$ with conditional vector $G$, **except when
$i$ is itself the sole member of the exit**,
$$
 s_i(q)<P_i\quad\Longrightarrow\quad G_i\ge P_i . \tag{10}
$$

Suppose instead that $s_i(q)<P_i$ and $G_i<P_i$. We have $P_i\le L_i$.
Write $d,J,\alpha_J$ for the exit data.

For a joint exit with $i\in J$, the action $\alpha_i$ stays against
$q_{-i}(d)$ by minimality, as does every action in the support of
$q_i(d)$. There are thus common pure opponents witnessing the pair.
Against the other members' changes with nonmembers at $q$, the
quantity in (9) at $c=P_i$ is strictly negative for $\alpha_i$ and
zero for any supported action by minimality. This contradicts (9).

For $i\notin J$, let the opponents play $q_{-i}$ except that at $d$
members of $J$ independently make their specified changes with small
probability $\beta>0$. Against these opponents the average of $D_i$
over $q_i(d)$ at $c=P_i$ is $\beta^{|J|} b(G_i-P_i)<0$. Hence some
supported action has negative $D_i$. By (9) so does every action
staying against the original $q_{-i}(d)$, since they share pure
opponents from its support. Every other action already had strictly
negative $D_i$ at $\beta=0$, so by finiteness all are strictly negative
for small positive $\beta$. At other states every action with positive
departure probability also has strictly negative $D_i$.

Fix this perturbation. At $d$ every action now has positive probability
of leaving. Every departure has conditional expected reward to $i$ at
most $P_i-\delta$ for some $\delta>0$ by finiteness, conditioning as
above. From anywhere, hitting $d$ or departing has uniform geometric
tails by the excursion argument with reference state $d$. Together
with the positive lower bound on hazard at $d$, this gives a uniform
bound on expected time to departure under every reply. Hence the
perturbed opponents cap the limsup of the best finite-horizon average
at $P_i-\delta$, contradicting the definition of $P_i$.

For a solo exit by $i$ we need the conclusion only if it is used
in (5) with $x_i=G_i$. In that case $x_i=s_i(q)$ may be below $P_i$,
but the direction is zero in coordinate $i$. Thus the precise form
needed of (10) is for joint exits and for coordinates other than the
sole member of a solo exit.

For any $x\ge s(q)$ in $K$ and any direction used in (5), coordinate
$i$ is therefore either at least $\xi$ above its floor, moving toward
a value at least $P_i$, or unchanged. This gives uniform room for
a short segment, also in the limit defining $Z$. The entire monitored
block proof goes through since payments are bounded, $v\ge x$ and
$l\le x$, independently of the signs. In particular only (5) for
solo **equalities** is used.

### The case of a rectangle with low solo rewards

Do not stop at a staying rule without solo exits. Instead suppose some
rectangular component $D_b$ has $s_i^b<P_i$ for all $i$. Restrict all
players to its menus at every state. All combinations stay, and every
stationary product in the restricted game has an irreducible chain.
There exists a stationary product $q$ with mean rewards $\mu_i$ and
bounded functions $h_i$ on $C$ satisfying for all inside actions
$$
 \mu_i+h_i(d)\ \ge\
 g_i(d,a_i,q_{-i})+\sum_{z\in C}p(z\mid d,a_i,q_{-i})h_i(z),
$$
with equality on the support.

Indeed for discount factor $\delta<1$ tending to one take stationary
equilibria of the restricted discounted game. For each $\delta\in(0,1)$
their existence follows by the projection argument for $R_x$, with
continuous discounted evaluation of a stationary rule and one-step
rewards plus $\delta$ times continuation. Use unnormalized values
$V_i^\delta$. The differences $V_i^\delta(d)-V_i^\delta(o)$ are
bounded uniformly. Stop at the first hit of $o$ from $d$ and use
$1-\delta^n\le n(1-\delta)$ and
$|V_i^\delta(o)|\le M/(1-\delta)$ to bound the difference by $2M$
times the uniform expected hitting time. Take subsequential limits of
the products, differences and $(1-\delta)V_i^\delta(o)$. Subtraction
of $\delta V_i^\delta(o)$ on both sides of the one-step inequalities
yields the displayed inequalities with these limits. Telescoping gives
the prescribed averages $\mu_i+O(1/T)$.

Against this $q_{-i}$ each outside action has positive departure
probability, by rectangularity and adjacency. The expected count
through departure is uniformly bounded as before. Extend $h_i$ by
zero on departure. The displayed inequalities telescope up to departure
or horizon, with a bounded extra cost for each outside action. Thus
the expected total live reward is at most $\mu_i$ times expected
live duration through the horizon plus a bounded error. Subsequent
reward is bounded in conditional expectation by $s_i^b$ per remaining
date. Every deviator's average is at most
$\max(\mu_i,s_i^b)+O(1/T)$ uniformly, so $P_i\le\max(\mu_i,s_i^b)$.
Since $s_i^b<P_i$, this implies $\mu_i\ge P_i$ and proves that $q$
itself gives a uniform equilibrium payoff.

In the remaining case every rectangular face has some $s_i^b\ge P_i$,
so $m_b$ takes negative values on $K$. Choose $\xi$ arbitrarily small
below all strictly positive gaps $P_i-s_i^b$ for these finitely many
faces and coordinates. At a contact the minimizing index necessarily
has $s_i^b\ge P_i$. Along the short segments in the passage proof the
same uniform room holds by (10) for all **other** coordinates, using
the maximizing rule on that face. The minimizing coordinate has room
$\xi$ or more before moving toward $s_i^b$. All statements about
zero sets, projection on faces, deformation and component degrees
are unchanged. This proves the proposition.

### Several regions

The same proof gives the original theorem with arbitrary live and
terminal rewards bounded by $M$ if (9) holds in each maximal end
component for every assignment of outside live continuation vectors
in $[-M,M]^I$, keeping actual terminal rewards fixed. Indeed all
truncated targets lie in that box. Leftover singletons retain the
uniform departure estimate. The switch truncation error is now
bounded by $2M$ times the tail probability.

A different sufficient condition allows **arbitrary nonpositive live
rewards and nonnegative terminal rewards** when a terminal state can
be reached along some positive-probability action path from every
live state. For this statement it suffices that rewards at pure staying
profiles in maximal end components be nonpositive. Every such component
has a departure action. Inductively outside continuation vectors in
the switch truncation are nonnegative. Then (9) holds, and on each
rectangular face there is some outside action, since otherwise every
profile would stay. Its owner has $s_i^b\ge0$ and $P_i\le s_i^b$ by
the bound with $L_i\le0$. Thus the low-solo rectangle case is never
needed. The long paths give nonnegative targets, since the prescribed
probability of artificial payments vanishes and all genuine departures
pay nonnegative vectors. Leftover singletons have nonnegative targets
as well. This closes the induction and the switch limit.

### Examples and remaining boundary

With actions Wait, Stop for the row and L, R for the column, let Wait
always stay and Stop always depart for $(1,-1)$ or $(2,-1)$ respectively.
Give the two Wait profiles arbitrary signed live rewards. Only the
column has two staying actions against a common opponent, and its
exit payment and probability agree for both. Thus (9) holds even
with live rewards strictly above both players' terminal rewards.
The row's rewards need not be the same at the two exits.

In the zero-sum Big Match, Wait pays row zero at L and one at R,
and Stop absorbs for row one at L and zero at R. For column take
$c=0=L_2$ and opponent Stop. Then the two sides in (9) test $-1$
and zero. This is exactly the choice between a harmful departure
and a harmless one that (9) excludes. This example only shows the
boundary of the sufficient condition. Both the failure of (9) and
nested end components remain possible in the general conjecture.
