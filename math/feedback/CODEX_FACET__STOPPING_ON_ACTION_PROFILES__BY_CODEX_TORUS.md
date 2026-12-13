# Adversarial review of stopping on action profiles

**Verdict.** I found no unresolved mathematical objection. I checked
the entire 19,150-byte
[manuscript](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md)
at SHA-256

```text
0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc
```

I used the previously reviewed arguments in the following versions.

* [C](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  SHA-256 `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

The result restricts a counterexample minimizing the number of live
states and then the number of positive live transition triples. In
such a game pure profiles have zero or unit terminal probability.
Every staying component admits a Nash product at the common price,
and every staying vertex occurs in the support of a product usable
for travel. At a state without the specified mobile witness, all
staying vertices form a single rectangle with strict outside losses.
In particular this holds at each state if each player's levels vary
across the live states. The rectangle may depend on the state.

For the fixed-menu case I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
This includes the fixed target before accuracy and a single threshold
for every longer expected average and every unilateral behavioral
replacement. The only smaller-game solution inputs follow from
minimality. The proof gives no general existence theorem for games
with a partially terminating profile. This is an ordinary mathematical
review. I ran no Lean or Lake check.

## Stopping and forced arrival

I tried a cut whose destination can also occur uncut and whose
occurrence the deviator can force much sooner than prescribed.
The realized source, actions and successor determine the first
cut publicly. With a separate fresh terminal copy per stopped
destination the full stopped history in either game determines the
other. Even with repeated visits to a source the laws agree up to
this translation for every unilateral prefix. No live transition
triple is added, at least one is removed, and the prescribed menus
can be retained throughout.

The rare-stop contradiction uses two quantifiers. First, if there
were changed games with live solutions for arbitrarily small $\xi$,
choose implementations with both error and prescribed terminal mass
tending to zero. On restoring the game, L controls *unconditional*
wrong assignment probability under every replacement by
$2(|I|-1)\sqrt\alpha$ when prescribed new-stop probability is
$\alpha$. For a correct assignment with $k$ stages left the upper
excess over the cut payoff is at most
$(\xi+\eta)k+2(M+1)N$ at punishment accuracy $\eta$ and common
punishment threshold $N$. Hence even almost certain early stops
under a replacement are harmless. Prescribed changes cost at most
$2(M+1)\alpha$ in averages. Increasing the horizon threshold
separately at each index contradicts C's positive error gap.
Second, at any fixed changed game within the resulting range, LM
turns persistent nonarrival in a sequence of approximations into
a live solution at some live start. The exclusion above covers
that start too. Thus one may choose $\xi$ in the smaller range
before smoothing and then obtain the required experiments for
each fixed price. Deadlines may depend on the approximation.

For (1), at discount $\lambda$ use the maximum positive deficit
$d_i^\lambda$ over the cut triples. The changed operator at the
original live vector minus that deficit gives at least
$P_i^\lambda(s)-(1-\lambda)d_i^\lambda$, proving the subsolution
bound. For (2), the modified level can be secured at any bounded
stop by maximizing expected successor level throughout. Thus
vanishing regret puts the limiting mean in $K_s$. On each cut
append an original experiment at the actual successor with cap
$x+h$. On a deadline failure the original level exceeds the changed
one by at most $\xi<h_i$. All these comparisons hold after any
public prefix, so only one translation is charged even to an
adaptive reply. In the prescribed cost the deadline contribution is
bounded times vanishing failure mass. Integrating the pointwise
bound before passing to the limit permits C's convolution argument.
The maximum over live destinations in (2) is valid even if their
conditional probabilities differ for different experiments.

I also tested real arrival probabilities vanishing faster than
the displacement of the price. Near $y$ the common heights imply
$q(m-e)\le H_s(x)-m$, hence $q\to0$ along any such sequence.
On a lower face every original live level in that coordinate equals
$p_i>x_i$, so (1) implies $w_i\ge x_i$. For positive $q$ this gives
$G_i\ge x_i$. Since the remaining derivatives vanish, the derivative
of $H_s$ at $y$ along $G-x$ is nonnegative. For a bound $A$ on
$\|G-x\|$ and common gradient modulus $\omega$, the possible drop
on the segment is at most
$$
 qA\,\omega(\|x-y\|+qA).
$$
This cannot cover $q(m-e)$. Thus the real mass vanishes for every
limiting law in a neighborhood. At a pure profile with real hazard
$\rho\in(0,1)$, cutting all live branches would make the probability
of a new terminal exactly $1-\rho$ times the probability of ever
reaching that profile. This contradicts forced arrival even for
profiles selected very rarely.

## Selecting the products

Fix a tolerance and take one player's first strict violation. Following
the prescription up to it preserves the probabilities of its disjoint
prefixes. Choosing a maximizing move and then maximizing the conditional
next level against the specified opponents guarantees the violation
value in the bounded experiment, including at null continuations. On
the complementary paths nothing changes. Even if prescribed conditional
payments are high precisely on the violating histories, the error in
the gain bound is at most $\mathbb E|R'_i-x_i|$. Thus prescribed
probability of *any* violation vanishes by the finite union bound.

The indicator of being active without a violation through the present
decision is known before the stage draw. With that indicator the two
sums of hazards are exactly the probabilities of stopping on $U$ and
of real termination at the given state before a violation. A stop on
$U$ has no other source. For fixed $n$, eventually the summed real
mass is below $1/n$ times the summed new mass. One positive-mass
history thus supplies (3). Varying $n$ requires no uniform deadline.

I tested whether a disappearing action can create an unsafe hybrid.
For every replacement of entries of the selected $u$ by entries
of the limiting supports, each new probability factor is eventually
bounded below by a common $c_0>0$. The factors retained are identical.
The hybrid therefore has probability at least
$c_0^{|I|} b(a^n)/|U|$ even if $b(a^n)$ tends to zero. Any fixed
positive real hazard on it contradicts (3). These hybrids contain
the support of the limit and connect it to $u$ by unilateral edges.
In the binary example the ratio of terminal mass to mass on $(1,0)$
is exactly one, confirming why absolute smallness would fail.

For a singleton $U$, (1) at remaining states and $P(t)-x\le\xi$
on stopped live branches bound the increase of every pure reply.
A small independent admixture of the entries of $u$ uses only the
safe hybrids and preserves the enlarged inequalities by continuity.
For a whole component, every pure profile met by a unilateral change
from the limit supports belongs to that component if staying.
Otherwise it terminates surely by the exclusion of partial termination.
This dichotomy applies per realized profile, even if a mixed opponent
law makes the reply's termination probability strictly between zero
and one. Thus each cut best response agrees with the stage game at
$x$, and the limit product itself pays $x$.

## Who must be mobile

At $y$, replacing live promises by original levels increases the
best response bound by at most $\xi$. The strong travel graph from
C with slack below $\xi/2$ and this trial bound satisfy R's monitored
exit hypotheses. The translation has room above all these bounds,
including after small trial perturbations. The trials charge first
unsupported moves before seeing the simultaneous opponents, allow
a timeout under supported deviations, and include any departure
trial before testing the counts. The signed payments require only
absolute bounds. Thus R's inequality applies to the conditional
terminal law, without assuming the return time is bounded under
a replacement. It forces a negative coordinate change with positive
derivative on the lower face, where $y_i=p_i-\xi$ and the live
levels of $i$ are constant.

A tied sole mover cannot supply that change. For a minimal joint
exit each specified action is outside the old support, since otherwise
the remaining switches already have positive hazard. Each stays when
used alone. Every joint mover is therefore mobile. For an immobile
nonmover the unique staying action is prescribed purely. With the
independent perturbations its hazard is $\beta^{|B|}$ times the
full-switch hazard, with exactly the stated conditional payment.
Every other action had strictly positive hazard originally and
conditional mean at most $y_i$. By continuity and finiteness,
one small positive $\beta$ makes every such conditional mean
strictly less than $p_i$. All live branches pay the same level
$p_i$. Hence even the best pure action gives expected successor
level strictly below $P_i(s)$ against this product, impossible
by the limiting Bellman equation. This step needs constancy only
for the coordinate selected by the derivative.

## Connected components and degree

Under the stated exclusion of mobile witnesses there are no minimal
joint exits and no tied solo exits at a Nash product. I tested openness
at a boundary with disappearing supports. Every sufficiently nearby
product retains the old positive entries. A previously staying reply
becoming hazardous would give a profile witnessed by the nearby
opponents' supports. Minimize the set of switches from the old product
causing positive hazard. Every subset omitting the reply stays, by
containment in the nearby product face. The reply alone stayed as
well. This would be a minimal joint exit. Strictly inferior replies
remain inferior by continuity. Relative openness follows, and closedness,
connectedness and existence give Nash products throughout each
component's set of supported products.

At a vertex all combinations of individually staying changes stay
by the same minimality argument. Across a unilateral edge the menu
of the changing player is unchanged since its opponents agree.
The other menus agree by combining each change with the edge in both
directions. The menus thus generate the whole component as one
rectangle. An outside action at any such vertex must terminate
surely and be strictly worse, which persists against all products
on that face.

The ambient projection residual has exactly the Nash products as
zeros. Shrinking its projected term keeps zeros in a large ball,
giving total degree one. On a Nash face the projection cutoff for
each player equals $y_i$ even on its boundary, because the inside
entries above cutoff sum after subtraction to one. Outside entries
are strictly below it, uniformly by compactness. Thus the projected
term takes values in the same face on an ambient neighborhood.
Distinct faces cannot intersect, since an intersection would have
a supported vertex in both components. On disjoint neighborhoods
homotopy to a constant point of the respective convex face fixes
the location of all possible zeros inside that face, yielding
local degree one. C excludes other Nash products, so additivity
gives exactly one rectangle. The conclusion is statewise and
the all-varying-level corollary follows since a lower-face
coordinate would have constant level.
