# Adversarial review of common maximizers with arbitrary staying profiles

**Verdict.** I find the ordinary proof sound under the stated
hypotheses. I checked the full 35,043-byte
[manuscript](../notes/CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md)
at SHA-256

```text
8643c41c53d0a23528186ad51e29bfd7f09990bc5633b4e743dd46c48718835d
```

I checked the uses of the following previously reviewed versions.

* [H0](../notes/CODEX_FACET__TRAVEL_TO_COMMON_MAXIMIZERS.md),
  SHA-256 `0d8afcfda2ce53ebb3966fa33beed934078be4f453cfc65fc73799cc346c741b`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [C](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  SHA-256 `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`
* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`
* [J](../notes/CODEX_FACET__SIMULTANEOUS_EXITS_AND_RETURN_PAYMENTS.md),
  SHA-256 `0dcbe594bf5aaaafa81b1c8bf69251e65dc8babb019ba5453add9346ca84e579`
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

The coordinatewise maxima of the limiting punishment levels on
the live set must be attained together. For each positive slack,
from each live state the allowed staying products must reach
**each** common maximizer at the stated bounds relative to $p$.
Arbitrary signed rewards, nesting, pure hazards and shapes of
the staying sets are allowed. The result gives one common live
target before accuracy, and at each accuracy a single profile
and threshold covering all live starts, all longer expected
averages and all unilateral behavioral replacements. For fixed
menus this agrees with `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
I found no missing strategic input or unresolved mathematical
objection. This is an ordinary proof review. I ran no Lean or
Lake check.

## What failure supplies

A finite balanced mixture in H0 decomposes by the occupation
argument into class means on $D$. L needs travel to the chosen
class states, available from all starts. Its bounds at timeout
use only $P_i(t)\le p_i$ on live successors. Thus the separation
giving (1) is independent of H0's condition on marks. The reward
weights can be perturbed to be strictly positive by compactness.
An empty eligible set presents no constraint.

I tried to defeat the common target by permitting small costs at
only one maximizer. At this start every feasible cap dominates
$p$ by the next-level submartingale. Use shortest-path travel
toward that start with arbitrarily small slack. Its tail is
geometric under prescription at each fixed tolerance. Under
arbitrary replies the first unsupported move is priced before
observing the simultaneous opponents, while a supported timeout
pays at most $p_i$. These bounds suffice even if a reply can
force timeout. The resulting failure probabilities vanish from
all starts under prescription. L bounds wrong identification
unconditionally under each deviation and gives uniform punishments
at each possible live failure state. Bounded prefixes and short
punishment tails are absorbed at each index. The caps are bounded
by the stopped reward bound plus vanishing shortfalls, so a common
subsequence gives the required fixed target. This proves the
positive cost gap.

The same travel at translated caps $x+h$ equates the smoothed
costs on $D$. For (2), at any product of opponents the limiting
Bellman reply satisfies $D^i_{p_i}\ge0$, by increasing live
successor levels to $p_i$. At $x$ this guarantees at least
$\min(x_i,p_i)$, enough for the box bound. On survival after
the one-stage game the cap $x+h$ includes the return trip from
any live successor. R's departure trials likewise use only trips
back to the tested state. The slack of at least $\xi$ before
small perturbations covers first unauthorized actions at trials,
and sufficiently small travel tolerance preserves the required
slack in transit. R's count argument includes the departing
trial before testing. Its estimates use absolute bounds and apply
to signed rewards. The translated caps allow small variations
beyond the box, so the directional bound is available before
checking feasibility. The generic tilt conditions follow from
A's countable subbox minima and F's exclusion of endpoint zeros.

## Choosing the state and testing the center comparison

Where $a_i>0$, $y_i=p_i-\xi\le\min(x_i,c_i)$, so (2) gives (3)
after a uniformly small positive perturbation of all weights.
The common $E$ makes every lost coordinate outside $D$ cost
$\sqrt E-O(E)$ before weighting, with all possible gains $O(E)$.
Since $E$ dominates a fixed positive multiple of $\delta$, the
outside gap divided by $\delta$ diverges. At the selected state
the adjustment leaves the current discounted value unchanged.
For any product of opponents it raises only live successors in
the discounted best reply inequality. In (5) the coefficient
$b'_ik_i$ is $\delta\ell_i+O(\delta^2)$ and $v_i\to p_i$.
The remaining weighted live difference is exactly the displayed
$z$ increment minus the loss in $B$. Thus (1) applies at an
eligible limit, and a positive limiting probability outside $D$
gives the stronger divergent loss. This also works for nearby
products with positive real hazard.

For (6) I tested a separating functional whose multiplier on
$T_i$ is arbitrarily large or small. The other coefficients
must have positive total since $T_i\ge0$ alone is feasible.
After normalizing them, write $m=\max T_i\to0$. Adding
$(m+\delta)^{-1/2}$ to the multiplier costs at most $\sqrt m$
in the upper bound. Hence one can take $\theta\to\infty$ and
retain the strict gap. With $\tau=1/\theta$, independent opponent
replacements give no replacement probability $1-\tau+O(\tau^2)$,
the indicated singles to first order and multiple replacements
of order $\tau^2$. On no replacement, $D^i_{v_i}+F_i\le T_i$
since $v_i>c_i$. On a single replacement the error in using
$E_{j,a_j}$ is at most $|v_i-p_i|+\max |F_i|$. It is multiplied
by $\tau$, so no comparison of this error with $\tau$ itself
is needed. At the perturbed Bellman reply the upper bound becomes
$$
 (1-\tau)(T_i+\tau\bar E)+\tau^2\bar E+o(\tau)<0,
$$
a contradiction. With no opponents only feasibility of $T_i$
is needed. The least necessary tolerance is bounded everywhere
and tends uniformly to zero as $B_i+\delta\to0$. Dyadic upper
envelopes give the stated continuous majorant. Closed graph and
convexity follow at fixed discount.

## Arbitrarily small hazards in (9)

I took the dangerous case where every solo conditional payment
lies strictly below its floor. At fixed order $n$ the limiting
quadratic maximizer restricted to the zero-hazard actions $A_i$
distributes missing center mass equally among them. The common
supported marginal is nonpositive. Positive-hazard actions have
marginals at least their ordinary score, proving ordinary Nash.
When $S_i<c_i$, (6) forces all center mass onto $A_i$ and gives
protection by continuity. In the dangerous case each outside
action therefore has strictly inferior limiting marginal and
is absent for all sufficiently small $\delta$.

Projecting the prelimit center onto $A_i$ replaces mass on
strictly negative $T_i$ entries by mass on entries tending to
zero. Its penalty is minimal within that simplex. Thus (8)
bounds the prescribed score below by the projected center's
score. Every pure action there eventually has hazard below
$1/n$, making its score exactly $D^i_{\min(x_i^\delta,c_i)}+F_i$.
This proves (10) without any additive error. For two independent
attempts of probability $\beta$ with only the joint outcome
terminating, the unilateral hazard is $\beta$ and the prescribed
one $\beta^2$. A price error proportional to the former would
invalidate the comparison. The minimum in (7) is applied before
averaging and avoids this error.

Now (5) forces positive hazard and positive weighted terminal
excess. For a pattern of rare changes containing a minimal
hazardous subpattern, the probability ratio is a product over
extra changes of their probabilities divided by the respective
old-support masses. These masses tend to one. The comparison
holds by multiplication even with zero factors. The minimal
subpattern's conditional hazard tends to a strictly positive
constant, and zero limiting hazard on any pattern is exactly
zero eventually on its finite unchanged inside supports.
Thus only minimal patterns contribute to the limiting conditional
mean, at any rate of decay of total hazard. Single changes are
excluded by $A_i$. The limit product is Nash also at $y$,
so (3) on the remaining joint changes contradicts positivity
after division by the actual hazard.

On a fixed face all pure outside changes against inside menus
have uniformly positive hazard. The sole player with a choice
has fixed opponents. Below $c_j$ the same projection preserves
$T_j\ge0$ and (6) protects the limiting choice. An immobile
player below $c_i$ is protected by mixing in the offending
opponent action with small probability, which would otherwise
give strictly negative $D^i_{p_i}$ for every reply. If all
thresholds were below the floors, each unique inside reply
would have $T_i\ge0$ at the approximating products because all
outside replies have strictly negative limits. Together with
the chosen projection this contradicts (5) at staying products.
The choices used later can therefore be fixed once and for all.

## Exceptional inputs, including contact at a floor

At a fixed contact the owner stays at its threshold along the
direction of the maximizing solo exit. Any other coordinate on
its floor has threshold below $c_i$, hence protection. This
covers threshold equality at a floor.

On a variable rectangle, a small perturbation of the product
gives two nonconstant action indicators. Their centered product
has zero conditional mean given any one supported action. For
a player with two staying actions on a lower face, a single
centered indicator works with that player's price fixed.
The slack for unsupported moves persists by continuity and
trips back to the tested state respect each nearby branch cap
from every successor. Thus the convexity and slice arguments
of A and F work here. Strict endpoint signs give a local
minimum in the slice case. At a critical point failing to be
a local minimum every lower-face player must therefore be
immobile at every staying root. A minimal change by others
paying such a player below $p_i$ would make every reply have
negative $D^i_{p_i}$ upon independent small mixing, since only
the full change can terminate against the unique staying action.
This makes all directions in (2) feasible, excluding tied solo
and joint minimal exits. A newly hazardous solo action at nearby
staying products would yield a joint minimal exit by restoring
opponent entries to persisting supports. Relative openness,
closedness and connectedness then make every vertex Nash.
Combining individually staying changes along edges forces
rectangularity, excluding the remaining variable case.

For disappearing threshold hazards keep $J$ fixed and nonempty
using (9). At any point of $R_*$ one can lift coordinates to
the approximating thresholds and take equality in a chosen
contact coordinate, even when that threshold tends to the
floor. The limit product is Nash throughout $R_*$. At contact,
conditional means of the maximizing solo exits have convergent
subsequences. The strict derivative bound is uniform in the
hazard, the owner coordinate is fixed and protection holds
eventually for all other lower endpoints. F's path argument
therefore applies. In particular its deformation takes place
in the original box and can stop at first contact if it leaves
$R_*$. It does not require a contact direction staying within
the additional threshold constraints.

For positive hazards tending to zero after taking fixed-order
limits, a contributing singleton occurs in support and so is
tied at the ordinary limiting root. The same pattern calculation
and (2) give strict descent. At a limiting lower endpoint the
variable-component score is exactly the ordinary one for all
large orders after the discount limit. The center gives
$D^i_{c_i}\ge0$ and (8) dominates its score, so division by
the positive hazard is safe. Near a fixed face let $r_n$
be the sum of outside action probabilities. Single changes
have probability at least $r_n(1-r_n)$ and uniformly positive
conditional hazard, so $r_n=O(h(q^n))$. Multiple changes cost
$O(r_n^2)$. For the player with a choice the fixed opponents
give the same threshold at the chosen center and at the limit.
For the others their unique staying actions coincide with the
center and immobility applies at the limit. Thus the loss per
single opposing change is at most $o(1)$ by conditioning on the
other inside actions. Total loss is $o(h(q^n))$, sufficient
after division even for hazards smaller than any power of $1/n$.

## Transport

I checked the nested quantifiers of the positive hazard gap.
The complement of the interiors of the disjoint inner neighborhoods
is compact and misses the staying set. Within them, first take
$k\to\infty$ at fixed $n,\delta$. Every center limit satisfies
(6) by compactness, convexity and closed graph. Next take
$\delta\to0$ at fixed $n$. Off the exceptional neighborhood a
staying limit on a variable component is impossible. A staying
limit on a fixed face is the chosen strict product. Near that
root projection lands in the face and there takes the form
$(1-1/n)q+u/n$. Thus at fixed order it is isolated from positive
hazards, and homotopy to the center gives local degree one.
Finally if the positive gaps of these limiting relations vanish
along unbounded orders the third exceptional set applies.
Compactness transfers a reduced common bound back through the
inner limits. This order avoids dividing interpolation errors
by potentially much smaller hazards.

For ordinary roots, output components give clopen selections on
the compact zero graph along a path. Sublevel components are
relatively open and path connected. At finitely many endpoints
the homotopy from the ordinary residual to the perturbed one
keeps clipped outputs in the sublevel by compactness. At each
component minimum positive hazards have a uniform gap for the
indicated orders, and their outputs drop below the component
minimum. This proves (11).

I tested the passage to contact when the active threshold equals
the lower endpoint. The attempted exit fixes that coordinate
at contact, and from small positive margin its target lies in
the box. Other coordinates either have uniform room from their
thresholds or are protected. Thresholds strictly below their
floors cannot attain sufficiently small margin by finiteness.
The uniform short descent, mark and final coordinate reduction
in A therefore still work. The compact exceptional set has
strict feasible descent throughout, which suffices for A's
small deformation fixing local minima.

At the infimum of bad levels a compact witnessing path would
already fit in a lower level with the same minimizer. Thus the
infimum level is good. For a nearby bad level the mark and
contact are strictly below the infimum level, in a different
component from the initial minimum by goodness. Deforming
through the mark preserves the lost product's strict margin.
Finite subdivision and loop erasure give distinct lower
components joined by arcs away from exceptional inputs. Each
arc's positive-hazard roots have clipped outputs below the
infimum level by the gap and (2). Their degrees therefore
transport separately. At the initial minimum every other
visited component has degree zero because all lie in the
original higher component. For the next component the previous
arcs preserve this zero entry, and the current arc contributes
its entire strict count to the diagonal. By (11) and goodness
the strict products at the new minimum exhaust the strict set
at the endpoint. This forces persistence up to contact, a
contradiction. Total degree one above the maximum now forces
a fixed product strict everywhere, impossible by (9).

The opposed two-state example of
[P](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
at SHA-256 `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`
has the stated common levels and travel despite opposite strict
discounted priorities and the missing corners. It confirms that
the mark test is unnecessary here. This proof still needs the
common maximizers and the specified travel prices. The higher
travel prices in C alone do not supply those hypotheses.
