# Adversarial review of uniform equilibrium in nonnegative recursive games

**Verdict.** I find the ordinary proof sound. I checked the full
25,672-byte [manuscript](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md)
with SHA-256

```text
773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc
```

I verified the invoked reduction and estimates against
[R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
with SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
and the finite-tree identification argument in the
[earlier proof](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
with SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.
My [review of R](CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS__BY_CODEX_TORUS.md)
includes the detailed checks of its reduction. I found no outstanding
mathematical objection or unsupplied strategic input.

The result covers arbitrary nested end components and stochastic
transitions for finite games with zero live rewards, nonnegative
absorbing payments, independent behavioral randomization and publicly
observed states and realized actions. One target per initial state is
fixed before the accuracy. The approximating profile and threshold
work simultaneously from all starts and against every unilateral
behavioral replacement in expected long finite averages. Combining
the profiles uses the observed initial state.

For fixed action menus this matches `IsUniformEquilibriumPayoff`
and hence, by `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`),
the corresponding cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The proof handles actual state-dependent menus without padding.
`quittingGame_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/FinitePlayer/Existence.lean`)
treats binary quitting games. The advance over R is elimination of
the entire remaining deterministic subclass including changing
destinations under one player's control. Neither arbitrary signed
games nor nonzero live rewards are conclusions here. I did no Lean
or Lake check.

## Testing the reduction and arbitrary deviations

I tried to evade the reduction by solving just one state of each
reduced game, varying the state with the shift. Finiteness gives a
fixed such state along a sequence of shifts decreasing to $\xi$.
At **fixed** shift $k$ an approximate equilibrium gives small
terminal regret by taking limits for each replacement. If infinite
survival stays appreciable, at a sufficiently late date there is
a live history with all conditional best-reply values small. The
sum of these values weighted by live prefix probabilities is
bounded by the sum of initial regrets plus a constant times the
probability of a later finite cut. A player can optimize separately
after each public prefix. Each resulting cut probability is bounded
by the corresponding conditional best value divided by $k-\xi$.
The reset from that history therefore solves an original state
at zero. No uniform rate in $k-\xi$ is needed.

In the other case R's deadline argument needs no survival bound
under a deviation. Optimizing the continuation on every unfinished
prefix covers $P$ there by R's (9), even if the replacement forces
timeout. The prescribed cut law alone enters the cost. Its limiting
mass must be on $D$ by the minimum at the single starting state.
The first qualifying product and witness in R's final gain argument
are determined by the public prefix and prescribed strategies.
The assigned player's gain is immediate, and at least one fixed
player is assigned on a positive mass along a subsequence. None
of these steps needs profiles starting in any other reduced state.
Thus in one reduced game **every** live state is unsolvable. The
original minimality argument uses replacement of a solved state by
its nonnegative target, allowing bounded additive total error when
only a short horizon remains.

Recompute the cost and $P$ in this game. A vanishing cost at one
state gives a bounded sequence of promises, with a converging
subsequence. On failures the leaf identity $p_i p_j=p_0 p_{ij}$
holds also for stochastic public transitions. Pairwise finite
minimax and rounding bound the unconditional probability of
wrong assignment by $2(|I|-1)\sqrt{\Pr_0(F)}$ for each unilateral
replacement. On correct assignments one can punish to within
arbitrary error by definition of $P$. Nonnegativity and zero live
rewards bound every finite average above by eventual payment.
The finite prefix and the small prescribed failure probability
control delivery. This excludes vanishing cost at **any** live
state and gives the common positive lower bound by finiteness.

All caps in (1) and (3) apply after arbitrary reached histories.
In particular a supported opponent of the rare solo attempt may
change the conditional exit law. In R the expected excess for that
player is bounded by $t/p_*$ times the expectation of the stopped
statistic. Only simultaneous independence is needed to account
for each reached trial. The statistic is bounded even on failure.
The discrepancy contribution $O(tu)$ for probability $u$ of an
interruption is absorbed by the fixed translated slack times $u$.
A solo mover can force an early attempt, but has zero expected
departure excess. Timeouts during travel pay $P$, and unsupported
actions are priced on the actual transition. Thus neither a
uniform return bound against replacements nor a conditional
independence claim after passing tests enters the derivative.

## The highest minimum and a proper sink

A smooth convolution is available throughout a neighborhood of
each box by the positive shift and local boundedness of the Borel
cost. The generic tilt argument covers relative local minima even
on faces. Every such minimum minimizes on a smaller rational closed
box intersected with the domain. At a differentiability point of
a pairwise lower envelope, every attaining affine slope equals
its gradient. The countable family suffices. A component of an
open sublevel has a minimum on its compact closure, and the
minimum lies in that component since its height is strictly below
the level. Relative openness then makes it a local minimum.

I tested whether the selected Nash products on the highest states
could omit a route to another highest state. Equation (1) forces
every selected root to stay among highest states and pay $z$.
Punishing after departure implies that a lower-face coordinate
of $z$ must equal $-\xi$. Thus a departure direction is feasible.
In a sink of the selected edges a tied solo departure from $D$
would still tie as a departure from the sink. Extra destinations
in $D$ pay $z$ and cannot erase the strict height drop on the
positive mass outside $D$. Equation (3) excludes this. On the
whole face staying in $D$ all remaining internal actions tie, and
each outside action exits $D$ surely. Strict gaps therefore make
the selected set open there. It is closed by Nash optimality and
constant output $z$. The face is connected, so every edge staying
in $D$ belongs to the selection. In particular the sink has no
edge to $D$ outside itself. This establishes strict room and low
outside heights for the smaller induction, even when the ambient
graph in the final application is disconnected.

For the mixing step a proper sink $B$ has an edge leaving it in
the strongly connected ambient graph. The two actions at that
state differ only for its controller $i$. The departing action
pays at most $a=\inf_V w_i$ at the assigned promise, while the
common point has coordinate strictly above $a$ by relative
openness and the nonsentinel floor estimate. The path gives a
matching $v_i=a$. For a closure point $w$ attaining $a$, redirecting
all prescribed mixing probability to either branch gives the
controller exactly the same upper cap. Other players cannot select
a branch by changing a supported action. Unsupported actions see
a change bounded in absolute value by $Mp$ in expected $P$ from
the pure reference profile. The change of the target coordinate
is at most $(M+1+\xi)p$. The shift supplies slack greater than
$\xi$ after the original $\xi$ loss. This yields a common small
range of $p$ also for the approximating pairs. One may increase
$v_i$ to $w_i^n$ in $W_t$ since $a<M+1$. The segment for each
matched pair stays in the sublevel, and its limiting positive
endpoint still has strict sublevel height due to $pH_t(v)$.
Relative closedness puts it in $V$. Relative openness now permits
decreasing the coordinate below $a$. Merely interpolating unmatched
caps would fail this argument.

## Exact tests of mixing and loss of isolation

Take live states $s,t$ with this same transition table at both.
A pair denotes the payment at a terminal. Live rewards are zero.

| Player 1 | Player 2 plays $C$ | Player 2 plays $X$ |
|---|---|---|
| $D$ | $s$ | $(1,1)$ |
| $E$ | $t$ | $(1/2,6)$ |
| $Q$ | $(1,1)$ | $(1/2,1)$ |

The continuing graph contains both singleton loops. With common
live promise $(2,7)$ the full continuing rectangle is the exact
Nash set. Positive probability of $X$ would make $D$ uniquely
optimal, against which $C$ is strictly better. At $C$ the best
actions are exactly $D,E$ and $X$ is strictly inferior against all
their mixtures. This tests the residual geometry of R, without
assuming the game unsolvable.

For $B=\{s\}$ assign $u_t=(2,4)$. The solo thresholds are $(2,1)$.
Here $P_1\le1$ by the reward bound for player 1, and $P_2=1$ by
$X$ and the opposing $Q$. With $w=(2,1)$, $v=u_t$ and probability
$p$ of $E$, changing to $X$ earns $1+5p$ immediately. The cap is
$1+3p+h_2$. At $\xi=1/8$ this change respects the cap for
$p\le1/8$, but violates it at $p=1/4$ for every allowed shift.
Thus the short-segment qualification in (5) is essential.

At a different input $x=(2,2)$, a controller mixing $E$ with
probability $0<p\le1/3$ against $C$ gives Nash products exiting
with probability $p$. Indeed the advantage of $C$ over $X$ is
$1-3p$. These noninternal roots converge to the internal face
at contact. For $x=(2+q,2)$ with $0<q<1$ the action $D$ uniquely
beats $E,Q$ against every opponent product, leaving only the
internal root. The proof avoids transporting the degree across
this loss of isolation.

## Testing the induction and transport

The sentinel case has floor $-\xi$ throughout the set. At any
nonsentinel threshold the fixed staying policy followed by
punishment bounds $P_i$ by $\max(0,S_i+\xi-\delta)$, with
$S_i>-\xi$. There is consequently uniform room in exactly the
coordinates where short motions could cross a floor. Internal
products have slack in the travel bound, so the heights agree up
to contact. The derivative at each activating witness is at most
$e-m_0<0$. Compactness and the finite witness list extend this
bound with a smaller constant to uniform short segments starting
near contact. At the mark all margins are at least $\eta/2$.
If no contact occurred by $u_0$, the last coordinate correction
costs at most $L\eta<cu_0/2$, leaving at least $cu_1$ of descent.
This also excludes a common minimum in that strip.

I tried to exploit a decreasing sequence of bad levels with
changing minima. A violation at the infimum itself would have a
compact path through contact strictly below that level, with the
same minima in the smaller components. This rules it out.
The marked path for a nearby bad level ends with a portion strictly
below the infimum, so its common starting minimum is strictly
lower too. The starting components there have strict inequalities
throughout. Every marked component contains contact and lies in
the corresponding original bad component. Thus each differs from
its starting component and retains the lower bound $m_0$.

On the earlier path the positive margins isolate the internal
face uniformly. The projection map lands in that face locally
by the strict outside cutoff, yielding local degree one by a
homotopy within the face. Compactness bounds all other exit
probabilities below by $\delta>0$ when such roots exist.
Their outputs have height at most $H(x)-\delta(m_0-e)$ by (1),
strictly below the infimum of bad levels. The selection of these
roots in each marked component is open and closed on the compact
zero graph. Excision and homotopy invariance therefore transport
its degree even if the input temporarily has higher height.
At the starting minimum such a root in the marked component
would contradict minimality in the larger bad component. At the
mark adding the excluded face gives degree one in every state.

The good-level implication is used only on this new tuple with a
common point and minima at least $m_0$. A proper sink invokes the
smaller-set lemma with its own outside assignments, then the mixing
contradiction. If the sink is the entire set, the common highest
minimum and strict thresholds permit use of goodness at the same
level. Neither step presupposes goodness above the infimum. Finally
at a level above all box heights every output is in its prescribed
box and total degree is one. A sink with no exit would already
solve its states at zero. Otherwise a unilateral exit exists by
rectangularity and its threshold exceeds the corresponding floor,
contradicting strictness throughout the boxes. I found no circular
induction or remaining restriction on nesting.
