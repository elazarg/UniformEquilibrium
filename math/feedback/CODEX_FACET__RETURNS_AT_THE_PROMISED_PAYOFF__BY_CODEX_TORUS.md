# Adversarial review of returns at the promised payoff

**Verdict.** I found no unresolved mathematical objection in the
28,220-byte [manuscript](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md)
at SHA-256

```text
04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4
```

I checked both sufficient tests. Theorem A uses a mutually
reachable class of equal-level trial states, closed under
mutual reachability at that level among equal-level states.
Theorem B allows a higher vector at a single trial state under
(2) and (3), and supplies experiments with vanishing failure.
Both require (1) and the two return conditions. The common
target dominates the price floor $p$ and covers the stated
starts. These are restrictions on the game data. I found no
assumption supplying an equilibrium or a public randomizer.

The fixed-menu target is `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The target is fixed before the tolerance. Each resulting profile
and threshold must cover all longer horizons and all unilateral
behavioral replacements. This is an ordinary mathematics review.
I ran no Lean or Lake checks.

I checked the interfaces against these previously reviewed versions.

* [W](../notes/CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md),
  SHA-256 `8643c41c53d0a23528186ad51e29bfd7f09990bc5633b4e743dd46c48718835d`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`

## Pricing the routes and controlling replacements

I tried combining routes whose intermediate states overlap or
whose edges include a detour back through the starting state.
For any fixed positive slack, the union has a path from every
state to the final target. At each non-target choose a whole
product giving a distance-decreasing edge. Its other successors
remain in the union. This proves transitivity and the geometric
tail under prescription, with no need to condition on a desired
transition. A target does not need a travel rule.

For an arbitrary replacement, all supported moves keep a trip
inside the route until arrival. If the player delays forever,
a finite cutoff pays the level at a non-target, bounded by the
local $Q$. At a first unsupported move one must take expectation
before seeing the other actions and the successor. This gives
the same bound even if the realized successor is outside the
route or terminal. Resetting at a successful arrival allows the
remaining replacement after any past. Route duration bounds
can grow with the price, tolerance and intended experiment.

Under prescribed play the extra failures can be made arbitrarily
rare. In experiments with small costs each cap shortfall is
nonnegative because obedience is a permissible replacement.
Consequently the caps are bounded and converge on a subsequence,
and the prescribed means have the same limit. A deviator can
make failure likely. L bounds the **unconditional** probability
of wrong blame, sufficient with the bounded rewards. Correct
blame gives the prescribed uniform punishment cap, with a
bounded additive loss for short tails. Bounded prefixes cost
a vanishing fraction as the threshold grows. The same reasoning
allows a reset into an already available solution in A. Taking
the largest threshold over the finitely many observed starts
preserves the fixed target.

## Unavailable branches, the smoothing scale and the trials

For $\xi<a$ the translated caps exceed $p$ by at least $a$.
Travel between trial states in A preserves these caps with
strict slack, so their smoothed costs agree even near the box.
Immediate failure gives local boundedness, and R's finite-tree
projection proves Borel measurability. The terminal gap may be
fixed before choosing the narrow lower extension of the box
by using a small open range of tilts.

A potential failure of (4) is a live successor whose probability
vanishes more slowly than the terminal hazard. For a limiting
staying Nash product, every supported profile along a subsequence
is a best-reply profile at the limit, including profiles losing
all their mass. The second return condition gives a fixed
$a/8$ route there, hence $a/4$ slack eventually. Finiteness
gives this simultaneously for all relevant successors. At a
nonstaying limit only profiles of vanishing probability can
escape the first condition, and the hazard is bounded below.
This proves the required relative estimate for any fixed
$\beta>0$. It also covers best replies outside support at
staying Nash inputs. No route is selected continuously.

For the lower box bound a reply from (2) pays at least
$x_i+(p_i-x_i)h$ for its own hazard $h$. In A the limiting
Bellman bound implies (2) by raising live successors to $p_i$.
On a live branch of the averaging calculation the cap is
$x+b$ or the smaller level by (1), also on an unsupported
move. The terminal translation is unused. Charging
$1+|I|(2M+1+3a)$ on a prescribed unavailable branch thus costs
at most half the height drop for sufficiently small $\beta$.
The tilt uses $x$ on all live branches, including failures.
The cost inequality holds separately at each translation,
so it introduces no signal.

In (5) all switched actions are individually best replies by
minimality or the solo tie. Hence the second return condition
covers every surviving authorized trial, including the full
attempt and any survival before a count test. A player can
alter trial frequency by changing supported moves on the route.
R counts trials reached and includes the triggering trial,
with departure taking priority. The bound on the probability
of monitored departure for tested players uses at most $N$
trials or $2N\beta_{\rm attempt}+1$ attempts. A timeout or
unauthorized action costs fixed positive slack under $x+b$,
since its expected bound is at most $x_i+\max(\xi+o(1),a/4)$.
It can therefore absorb the term proportional to the small
trial intensity times the probability of such failures. For
the sole changer on a tied solo exit, conditional departure
excess is nonpositive at each attempt. These checks preserve
R's estimates under adaptive play. The derivative is taken
in the smooth neighborhood before testing feasibility.

For the local convexity tests the enlarged supports used in
the draw consist of best replies at the original staying
product. Their prescribed combinations stay. Small cap and
product changes preserve the unsupported-action and trip slack.
A deviation inside support can change the first indicator's
mean only for its owner, whose coordinate is fixed. With two
independent centered indicators the product has conditional
mean zero given any one action. The required slice and full
second derivative inequalities follow.

## Equal levels outside the trial class

For (6) a balanced mixture can be reduced to finite support
before decomposing its flows. On the positive states, the
balance equations plus normalization have rank at most the
number of these states. Every extreme balanced array on the
finite list thus uses at most one product per positive state.
Splitting closed classes yields stationary means, which can
be time shared by L. Routes between blocks may go outside
$T$. All intermediate non-target states on those trips have
level at most $p$ plus slack. The empirical alarm and the
summable timeouts remain valid. This excludes a balanced
nonnegative excess in the contradiction for A and gives the
strict separator, with small positive perturbations of zero
reward weights allowed. B requires none of this selection.

I tried to violate (8) by sending a probability tending slowly
to zero to a state $t$ of equal level outside $T$ whose discounted
advantage greatly exceeds $\delta$. Fix a pure profile $u$
reaching $t$. If its coordinatewise union with the limiting
support allowed only surviving combinations, each added action
would be a best reply at $q,p$. Thus every successor would
have a return route at $p$. A sufficiently small independent
mixture with the added actions keeps $Q$ within any chosen
slack of $p$ and reaches $t$ with positive probability. Combining
the routes by distance to $t$ gives mutual reachability, violating
closure. Consequently some combination $w$ from the union
has strictly positive terminal hazard.

Along the fixed sequence every factor changed from $u$ to
$w$ has a positive limiting probability at $w$. Unchanged
factors cancel in the comparison without division by any
vanishing factor. Thus
$$
 \Pr_{q^\delta}(u)\le C\Pr_{q^\delta}(w)
       \le C h(q^\delta)/h(w).
$$
This holds also when some probabilities are zero. The total
negative contribution to the expected $B$ gap is therefore
$O(E)h(q^\delta)$. No outside equal-level state is reached
with positive limiting mass. On $T$ the gap is nonnegative,
and a strictly lower coordinate yields a positive gap of order
$\sqrt E$ by (1), dominating $\delta$. This proves the two
cases of (8), even when $E/\delta$ diverges.

## Perturbation, degree and examples

The selected state's corrected Bellman inequality uses
$U_i(s)=v_i$ and raises only live successor values. The
comparison in W uses a first-order independent tremble with
$F_i=o(1)$ on its single switches and $v_i>c_i$ on the
unchanged branch. It needs no rate relative to $\delta$.
In B the same inequalities follow with zero correction by
(2). At fixed order the projection onto zero-hazard actions
in W (10) compares at the clipped price even if the comparison
reply has far greater hazard than the prescribed product.

If all thresholds are below the floors, the limiting product
is Nash both at $p$ and at $y$. In A, (8) forces positive
prelimit hazard. Division gives a weighted terminal excess
bounded below by $-o(1)$ regardless of $\delta/h$. The
support decomposition eliminates singletons by strict
inferiority and nonminimal changes by independence. Every
remaining joint exit has excess at most $-\gamma_0/2$ by
(7), a contradiction. On fixed faces the projected products
stay exactly, killing the error term altogether. In B (3)
already rules out the low thresholds.

W's protection, immobility and contact arguments use (2),
(5) and the local convexity just checked. In particular the
conditional exits used at vanishing hazards retain strict
derivative bounds without a lower bound on their individual
probabilities. Roots approximating the staying set are
analyzed first at fixed order, with continuous center
approximation removed before the discount. Positive hazards
away from exceptional inputs then have a uniform gap. For
transport into the lower sublevel the permissible level
increment uses half the drop constant in (4) times that
gap. Routes are absent from the residual and its homotopies.
The same component count and persistence contradiction apply.

For the corollary every live state can first reach $o$, then
any member of its mutual class. Increasing the price retains
all routes. A new predecessor with deterministic transition
to $o$ has the same limiting levels regardless of bounded
current payments. It need never be reached from $o$.

In the cycle example both staying opponents give the controller's
upper bound one at $s$, and Burn at $t$ guarantees zero against
the matching upper bound from a quit. Burn also caps each
opponent at zero in the level calculation. A surviving route
from $t$ requires both opponents staying, giving $Q=(1,1,1)$
there. This fails at $(1,0,0)$. At the prices tested in B,
Burn is strictly inferior at $s$ and each supported Stay
requires $x_j\Pr(k\text{ stays})\ge1$. Thus every required
return is affordable, including after unplayed best replies
at staying products. Switch gives (2) for player 1 and a quit
gives (3). The original two solo labels harm each other.
Switch with both quits also directly gives $(2,1,1)$ since
no unilateral change can prevent termination or improve the
terminal amount. This example distinguishes the route prices
and illustrates the theorem's scope.
