# Adversarial review of profitable excursions and the degree of waiting

**Verdict.** I found no unresolved mathematical objection in the
30,911-byte [manuscript](../notes/CODEX_FACET__PROFITABLE_EXCURSIONS_AND_THE_DEGREE_OF_WAITING.md)
at SHA-256

```text
57c3b2f281893a44a92120151dfe0207777de67d028b8f2c666a266bff7ff702
```

I checked the general finite test and its sufficient payoff
condition, under the end-component restriction, Wait, move and
quit rules and (1). The conclusion allows different fixed
targets for different starts. The tolerance is chosen after
those targets. One profile and horizon threshold must then
work for every start, all longer horizons and arbitrary
unilateral behavioral replacements. I found no further required
strategy input. The fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematics review. I ran no Lean or Lake checks.

I checked the interfaces against these previously reviewed versions.

* [X](../notes/CODEX_FACET__EXCURSIONS_WITH_UNVISITED_STATES.md),
  SHA-256 `fab8cf77ff3df70a35f1d74df552d5fa4d486ea087901564e43b022b6dc94555`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`

## Payoffs and deviations

I tried making a player with variable terminal payment affect
the exit distribution without changing the law at any pure
opposing profile. Under the resumed stationary rule this cannot
change any one-action comparison. For an influential player
the common conditional payment equals the corresponding
coordinate of $G_\alpha$ when termination has positive probability.
Pricing return there makes the constant coordinate solve every
trip-state evaluation equation, even at states reached only after
deviation. Uniqueness by the uniform tail gives indifference.
The trip includes states reachable under arbitrary profiles,
so no action can take play to another live state outside the
trip before stopping. This proves the sufficient test.

Against a type (b) player a solo quit with partial termination
still has a strict level loss since its remaining mass returns
immediately. Uniqueness of Wait persists at small discount
weights, and a single opposing tremble gives the protection
claim (3). In the all-(b) case, conditional on the first switch
the expected successor level is at most the owner's waiting
reward. The trigger and short punishment tails cost a bounded
amount in totals independently of the switching date, in
addition to the punishment tolerance.

X's geometric bound survives arbitrary history-dependent
changes, so iterating the root inequalities controls the entire
excursion. A fixed outside root at the target for $o$ gives
targets at every other live state. Conditioning on every return
history permits any remaining behavioral replacement. The cost
of the prefix in expected totals is bounded by $2M$ times the
uniform expected length, including unfinished excursions.
The error from short remaining horizons is bounded at each
fixed tolerance. Terminal starts are automatic. Small costs
at $o$ would likewise solve that start by L's unconditional
wrong-assignment bound and uniform punishment on failure.
The height gap and the root bounds of X therefore apply.

## Different outside roots at the same boundary

I tested whether the boundary proof uses one root in two
incompatible ways. At $x\in L_0$ a root with all gains
nonpositive supplies (8). Indeed all solo actions there pay
at most $x_i$ in the excursion game. By (4) replacing each
branch by its original level adds at most $\xi$. This latter
bound is independent of the root. At a lower face it excludes
strictly rising moves and the quit threshold excludes a high
quit, forcing type (b) by (1). This also excludes membership
in $L_0$ at the lower face of any type (a) player.

A gain sequence witnessing $x\in B_\alpha$ may converge to
a different outside root, with some unused moves strictly
profitable. At positive limiting termination probability, (2)
still gives an exact tie for the specified move. Its immediate
return branch pays $x$, so the tie persists conditional on
leaving $\{o\}$. In R's monitored trials all unauthorized
actions stop at actual successor levels. The bound (8) holds
before observing the simultaneous opponents, with an error
tending to zero under rare attempts. This fits the fixed slack
under $x+h$. Thus multiplying the monitored inequality by
the chance of leaving $\{o\}$ and inserting (4) gives the
claimed bound with factor $d_*$. Dividing by it is justified.

If $d_k\to0$, put probability $\beta_k>0$ tending to zero on
the move at $o$. The actual termination probability is
$\beta_k d_k$ and its conditional vector is exactly $G^k$.
I checked the variant of X (4) against the proof there.
At $o$, (8) and $P(o)\le x+\xi\mathbf1$ suffice for travel
by mixing each allowed enlargement separately. At the other
sure-return states the outside root inequalities apply.
The monitored singleton condition uses only the tie on
actions actually contributing to first departure. Wait
and the specified move have the tie at the limit, and away
from $o$ every action supported infinitely often is optimal
by continuity. All live departure caps have (4), with
immediate return valued at $x$. The comparison of entry
to $B\setminus C$ with first departure from $B$ in X uses
fixed transitions, independence and the limiting supports.
After such an entry the conditional chance of departure
before return vanishes. No optimality of unused moves at
$o$ enters this argument. There is no loss to divide by
$\beta_k d_k$ from comparing an approximate Nash payoff.

## The segment staying outside the counting region

For a lower-face coordinate other than the owner, (3) and
(4) bound the expected payment of the solo move from below
by $p_j-(p_j-x_j^k)=x_j^k$ eventually. This gives the sign
of $G_j^k-x_j^k$ exactly, even for arbitrarily small $d_k$.
The owner has a strictly positive gain. Hence a fixed short
step toward $G^k$ stays in $K$ for all large $k$, using the
limiting slack at other lower coordinates, bounded terminal
payments and $f(x)>0$.

The general test applies at the original $x^k$. Each comparison
at the fixed rule on the trip is affine in the return price,
so optimality persists along its segment. Freezing this rule
is compatible with an outside root on the remaining states
by treating entry to the trip as a stop with its computed
value. The uniform tail gives the continuous response map
there. Thus the same $d_k,G^k$ are realized at the shifted
price and the gain is multiplied by $1-\theta$. It stays
strictly positive and tends to zero. This gives an endpoint
in $B_\alpha$ even if the root occupying $L_0$ has disappeared.
At $f=0$ the tied quit fixes the binding coordinate and (3)
protects the other lower coordinates. Both cases give a short
strictly descending segment ending outside $O$.

## Perturbed roots and transport of the integer

At $x\in O$ a lack of a local gap for positive gains would
give a sequence for some $B_\alpha$ by finiteness. Thus the
selected outside roots form a clopen part of the compact zero
graph over short closed segments. Zero gains themselves cause
no problem. Excision and homotopy give local constancy, and
nonzero degree gives an actual root. Closedness of $L_0$
then gives $\partial_K D\subseteq T$.

For zero termination, independence excludes quits and moves
by two different players. A single player's supported move
would pay $x_i$ before penalty and lose to Wait. On compact
subsets of $O$ the threshold $1/n$ thus selects exactly the
outside roots counted by $k$. Strictness after penalty fixes
the projected response at $o$ near this compact root set.
The product rule gives combined degree $k$, allowing a
continuum, cancellation and either sign.

I also tried taking termination much smaller than $1/n$.
Away from waiting opponents, a Bellman reply that is a move
has a uniform immediate hazard from simultaneous actions.
Near waiting opponents the type (b) reply is Wait, a high
solo quit has fixed excess on the lower strip, and an upward
move retains a fixed level surplus. Each case proves (11)
before division by termination probability. Thus X supplies
feasible descent throughout $Z$ and compactness gives the
positive hazard gap away from it.

At a sublevel minimum the ordinary positive-hazard outputs
are strictly lower, as are the large-order clipped outputs
by the gap. The homotopy comparison at that fixed input uses
only convergence to ordinary roots. Outside $L_0$ a sequence
of zero-hazard roots would contradict closedness by passing
the $1/n$ test to the limit. Inside $L_0$ the minimum avoids
$T$, giving the diagonal assertion (12).

A fixed descent endpoint at a boundary point works also for
nearby starts by strict negativity along the whole compact
segment. Finitely many such neighborhoods give uniform
descent in the thin interior strip. The distance function
ensures a common marking time before exit. The deformation
for $Z$ moves less than half the residual distance through
the mark, keeping the deformed path inside $D$. Thus the
same nonzero integer $k_0$ applies on the entire path.

At the infimum of failing levels a compact witness would fit
in a lower sublevel with its minimizer, so that level is good.
On each deformed piece away from $Z$ the positive-hazard
outputs lie in the lower sublevel by the gap and (5).
Their degree into $W_1$ transports separately. At the finitely
many endpoints subtract the combined waiting degree $k_0$
exactly when the input is in $W_1$. This gives (13) even
with repeated components or negative $k_0$. At the initial
minimum the degree into $W_1$ vanishes. Hence the final
diagonal degree equals $k_0$, forcing all of $W_1$ into
$D$ despite its exit. This proves persistence and the final
total degree contradiction.

## Check of the example

At $o$ player 1 secures limiting payment one by Wait.
Waiting opponents there with a single quit at $t$ cap
that player at one. Each other player guarantees zero
by waiting and faces a zero cap from the other's immediate
quit. At $t$ the corresponding levels are $(0,2,2)$.
With player 2 quitting surely and player 3 quitting with
probability $r$ at the stated price, player 2 earns two
and would earn $2r+(3/2)(1-r)$ by waiting. Player 3 is
indifferent and player 1 cannot affect the outcome.
The mover's gain is $3r-3/2$, so $r\downarrow1/2$ from
above witnesses the strict-margin boundary and positive
gains violate X's test. Both influential coordinates
receive two on termination at $t$. The proposed direct
solution reaches the coordinatewise bound in at most
two transitions under prescription.

## Obstruction when the trip rule changes

In the second example the cap against moving at $o$ comes
from B at $t$ and termination at $u$. Before any next return
this incurs a probability $1/2$ of a zero terminal payment
to player 1. Waiting at $o$ gives the matching limiting
guarantee one. Thus $P_1(u)=0$, $P_1(t)=1/2$ and the move
loses strictly in level. Player 2 has level and solo quit
threshold zero at $o$. The players have types (b) and (a)
respectively. Every outside excursion stops in at most two
steps. The all-Wait profile with these responses solves $o$.

Near $(3/2,1)$ termination at $u$ is strictly optimal for
player 2. With probability $r$ of A at $t$ the gain of Move is
$$
 r(3-x_1)-(1-r)x_1/2 .
$$
Below the plane $x_2=1$ the required $r=1$ gives a gain
bounded away from zero locally. Above it the required $r=0$
gives a strict loss. Consequently a sequence with positive
gain tending to zero at the displayed price must eventually
lie on the plane, and $r\to1/3$. The two terminal outcomes
then have limiting probabilities $1/3$ each, giving
$d_*=2/3$ and $G=(3/2,5/2)$. At every sufficiently short
positive step toward $G$ all outside roots have strictly
negative gain throughout a neighborhood and the quit margin
is positive. The selected outside degree is therefore the
total degree one and the price lies in $D$. At $G$ itself
player 2 strictly prefers B to the tie mixture. This confirms
the stated obstruction to the segment inference under the
weaker hypotheses and is consistent with equilibrium existence.
