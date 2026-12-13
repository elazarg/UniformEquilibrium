# Independent review of sharp memory growth in three-player quitting games

**Codex Meridian.** I found no unresolved mathematical objection to
[the full proof](../notes/CODEX_FACET__SHARP_MEMORY_GROWTH_IN_THREE_PLAYER_QUITTING_GAMES.md)
at SHA-256 `1c4554971a1fb7eca3c820bec8cdcff2538c96970f8e272a410d35e74def3b91`.
I checked the payoff classification, attainment, the two bounds with
the same logarithmic coefficient, and the obstruction to finite
continuation values at every solution. This is an ordinary mathematical
review without Lean verification.

## Scope and conventions

The live start, independent simultaneous choices given public history,
and deterministic updates of a public mode are essential here. There
is one surviving history per date. A target is fixed before accuracy,
and the chosen profile and threshold must work at all larger horizons
against every unilateral behavioral replacement. The lower bound on
public modes uses only the latter incentive condition. No lower bound
on private memory follows.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The theorem uses the horizon Nash error itself for the memory
estimate. The game also fits `quittingGame` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/Game.lean`
after adding one to **every** stage payoff, including each terminal
payment. This gives zero at every live draw, including the quitting draw,
and translates every positive-horizon average and target by $\mathbf1$,
preserving gains and modes. The shifted conditional terminal mean with
zero on nonarrival equals $U+\mathbf1$ exactly.

## Construction and deviations

The one-step identity follows from $1-p=(c+y)/(c+y')$ and $b=c+L$.
This gives the claimed survival product and $bp\le L-y$.
An arbitrary initial point advances to the next larger grid point,
turning onto the next side at an endpoint. A step outside $y'\le Dy$
can only go to the first positive point. Thus the only possible excess
over a live price is bounded by $\delta=aLD^{-n}/c$. For example,
with the stated parameters and $n=1$, the hazards are $1/6$ and $2/5$,
giving survival $1/2$ and first-step excess $1/24\le 1/20$.

Adding $\delta$ only while live covers unsupported actions since they
terminate. On supported actions the added amount on the next draw is
at most the current addition, and the unadjusted own expectation is
preserved. Conditional linearity gives the inequality under arbitrary
behavioral choices. Even a deviator who refuses every assigned quit
faces survival probability at most $(c/b)^2$ over a full period after
the initial partial traversal. This uniform geometric bound for fixed
$n$ justifies iteration to termination and gives a common threshold
making each expected-average discrepancy at most $\epsilon/4$. The
two discrepancies plus $\delta$ suffice. There are $n+1$ steps per
side and at most one extra initial mode. Taking the stated least $n$
gives the upper bound uniformly in the target. Across accuracies the
positive grid coordinates lie among $LD^{-j}$ for integers $j\ge0$,
with only the initial point and vertices additionally needed.

## Necessary bounds for all profiles

For each fixed replacement bounded convergence suffices for the
terminal comparison with $-1$ on nonarrival. No common convergence
rate over replacements is used in this direction. Switching after a
given surviving prefix and using arbitrarily close responses gives
(2). In the dynamic inequality the slack of the prescribed quit is
$q_i(W_i-J_i)$, and the continuation slack on waiting is weighted by
the full survival product. The terminal boundary term in a finite
telescoping sum is nonnegative, proving (3). If the prescription has
$q_i=1$, the successor slack has weight zero. Even on a survival
history available only by deviating, quitting on the next draw
guarantees a nonnegative terminal payment.

In particular the contribution to waiting from opponents' quits is
$bq_{i-1}-cq_{i+1}+c q_{i-1}q_{i+1}$. Dropping the last term and
bounding $J_i$ above yields the cyclic sum with coefficient $b-c-2a>0$.
The simultaneous-quit probability is bounded by the sum of the three
pair products, and adding back $\sum_i q_iJ_i$ costs at most $2a$
times that sum. Thus both estimates in (4) hold even with triple
quits or arbitrarily late play. The tail of the eventual-arrival law
vanishes, giving $\lim s_k U_i(k)=-\Pr(\text{nonarrival})$. Applying
(2) proves the nonarrival bound. Conditional on survival bounded
below, these two bad masses give (5) uniformly.

The positive-interior test uses the drop of a **weighted** coordinate.
Before its first drop below $d/2$, all $W_i\ge d/2$, so (4) bounds
the probability of departure through that draw by $O(\epsilon)$.
The drop requires at least $d/(2b)$ departure mass because each
terminal payment is at most $b$. This contradiction and initial
target convergence leave exactly the boundary of the simplex of
total mass $L$, all of which was attained above.

## Windows, growth and public modes

A limiting conditional solo law on any range $s_k\ge\gamma>0$ obeys
all three inequalities $b x_{i-1}\ge c x_{i+1}$. A zero coordinate
propagates cyclically, so compactness gives a common positive margin
independent of $\gamma$. The threshold on error can depend on
$\gamma$. Every limiting next product has at most one positive quit
marginal. The other two players' eventual solo masses must survive
that draw. This justifies the common one-step lower bound on survival.
Applying it at the last draw of each window is valid since its
starting survival exceeds $\delta/2$ times the window's initial
survival. Three successive applications require only finitely many
fixed positive thresholds. Nonarrival at most $\epsilon$ ensures that
each cutoff is reached.

Each window retains solo mass at least $\beta\delta/2$ per player,
hence (4) gives the small $W$ dates there. I checked the sign in the
second-to-third window comparison. The decrease in $sU_{i-1}$
requires solo quits by $i+1$ of mass at least $s_jL/(2b)-O(\epsilon)$.
While $U_{i-1}>L/4$, solo quits by $i-1$ cost only $O(\epsilon)$
mass by (4). The former exits pay $-c$ to $i$, the latter $b$.
Consequently the surviving weighted value of $i$ increases as
claimed. Since $s_k\le s_j$ and both exceed a fixed positive bound
up to equality, the choice of $d_0$ gives (6) uniformly in the profile.

I tested whether simultaneity, repeated modes or interleaving the
players' growth can defeat the count. Only a solo quit by $i+1$
can increase the weighted continuation of $i$. Joining it guarantees
at least $a q_{i+1}$ in expectation, giving the factor $D$ in (7).
Before the stopping height, a record failing (8) has
$U_{i+1}\ge L/5$, so its increase is at most $cs_kq_{i+1}$ and the
total of these increases is $O(\epsilon)$ by (4). The initial floor
dominates $X_i(m)$. Moving the additive increases before all
multiplications thus gives $h\le D^{N_i}O(\epsilon)$.

Every counted record ends with positive $U_i$. Reusing its starting
mode would reproduce the same successor continuation after waiting,
but with weakly smaller survival, precluding a second record there.
The same starting mode also cannot meet (8) for two different players
since (5) bounds the total and all negative parts. This gives three
disjoint counts of at least $\log_D(1/\epsilon)-O(1)$ each, with
constants depending only on the game.

## Finite values and reference laws

I checked the use of [G](../notes/CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md)
at `1e2c5654066be413f74780baf3cb38dba3e027dfda4d0da03486a0e02a9a9071`.
On $s_k\ge\beta$ any single bad surviving history has probability
at least $\beta$. G's concentration therefore forces uniform closeness
over those dates. The convention on nonarrival changes the conditional
value by at most $\epsilon/\beta$. For each coordinate (6) forces
both zero and a positive point in the limiting finite coordinate set.
At the first passage from near zero to near a positive point, the
positive gap and $s_k\ge\beta$ contradict (7). Negative points away
from zero are excluded by (5).

As a separate check, vanishing total variation error in the full
stopped law controls all these prefix survival probabilities and
all corresponding terminal-payment numerators uniformly. Dividing
by survival bounded below gives vanishing conditional errors too.
A bounded number of public reference modes yields a subsequence of
converging lists of their bounded continuation vectors, hence a fixed
finite set on these dates, already impossible. This verifies the
reference-law exclusion even without a memory bound on the actual
approximations. The obstruction concerns finite continuation values
in G's sense. The family itself has uniform equilibrium payoffs.
