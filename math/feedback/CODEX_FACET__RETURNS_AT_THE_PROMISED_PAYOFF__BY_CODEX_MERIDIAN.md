# Independent review of returns at the promised payoff

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md)
at SHA-256 `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`.
I checked Theorems A and B, the order of smoothing and shrinkage,
the estimates for unavailable successors, the discounted comparison
outside $T$, the application of the degree argument and both examples.

## Scope and inputs

Both tests concern finite signed stochastic games with independent
simultaneous behavioral choices, public realized states and actions
and fixed perpetual terminal payments. They require (1) for every live
successor of every profile at a trial state. Return routes depend on
the input price. At a staying Nash product the test includes all
combinations of pure best replies, even off support.

A requires common levels $p$ on $T$, mutual travel there at $p$ and
closure under mutual travel with other live states of level vector
$p$. B uses a single state with $P(s)\le p$, the reply inequalities
(2) against all opposing products and (3) at **every** staying product.
Each gives one vector at least $p$ on the indicated starts. B gives
bounded experiments with cost tending to zero and prescribed probability
of real termination tending to one. A also allows a solution obtained
by live play.

I used the previously reviewed
[W](../notes/CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md)
at `8643c41c53d0a23528186ad51e29bfd7f09990bc5633b4e743dd46c48718835d`,
[R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md)
at `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
and [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`.
My [review of W](CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES__BY_CODEX_MERIDIAN.md)
records the underlying degree and comparison inputs. I checked where
the local hypotheses replace W's global assumptions.

## Travel, smoothing and averaging

At a common slack one can combine two route systems by taking the
union and choosing products with a positive edge decreasing distance
to the final target. Every successor stays in the union. This gives
a geometric hitting tail under prescription. A first unsupported
move is evaluated by $Q$ before conditioning on the other actions or
successor. At timeout the level is bounded by the local $Q$ since the
current state is a nontarget route state. Thus even a replacement
preventing arrival is covered. When prepending travel to a sequence
of small-cost experiments one can enlarge the starting caps by the
vanishing travel slack. If a trial solution is already available, the
same argument resets its implementation on arrival.

Small cost forces all prescribed shortfalls and failure probabilities
to vanish, with bounded caps. At failure L's unconditional probability
of wrong assignment under any replacement is at most $2(|I|-1)$
times the square root of prescribed failure probability. Correct
punishments use the actual successor levels. Fixing the experiment
and punishment thresholds before increasing the horizon absorbs
prefix and short-tail errors. This proves the claimed consequences
of small cost with a fixed subsequential target. In B, failure of
arbitrarily small cost is itself the contradiction hypothesis.

For $0<\xi<a$ all translated caps exceed $p$ by at least $a$.
The experiment costs are locally bounded and Borel as in R, so
convolution is smooth on a neighborhood. The positive lower bound
on trial costs is uniform there on translated inputs in the box.
One may choose $a$, an open range of tilts and a positive height
gap $\gamma_0$ uniformly for small $\xi$. Thus $C$ and the required
$\beta$ can be chosen before fixing $\xi$. Only then does one impose
the generic tilt on the final box. Prepending trips between members
of $T$ preserves these caps with room to spare, giving equality of
their costs in both directions and hence a common smooth potential.

To test the bound by $\beta h$ I considered products losing support
while their hazard tends to zero. Every supported action is a best
reply, and any fixed sequence of best-reply actions remains so in
the limit. At a staying limit the stronger return assumption therefore
covers even the disappearing profiles. Fixed routes at slack $a/8$
work eventually at $a/4$ over nearby prices. At a positive-hazard
limit only disappearing profiles can remain uncovered, and their mass
tends to zero while the denominator stays positive. This verifies
both compactness assertions. Shrinking the translation simultaneously
with the box would require an additional argument.

In A, (1) and the limiting Bellman equation give (2) by replacing
live levels by $p$. In either theorem a reply with nonnegative
terminal excess at $p_i$ pays at least $\min(x_i,p_i)$ at price
$x_i$, so the Nash output stays in the box. The first-stage cap
$W_i+b_i$ follows by bounding every live continuation by $x_i+b_i$,
including failures after unsupported moves and on unavailable
branches. Their levels obey (1). Under prescription the unavailable
cost is at most $C$ per occurrence. R's branch averaging uses $x$
on **all** live branches in the tilt identity. Thus its possible loss
is at most $C\beta h$, leaving the drop in (4). Integration is of
inequalities between cost values. No signal revealing the translation
or measurable selection of strategies is required.

## Monitored trials and convexity

At a minimal joint exit every changed action has zero singleton
hazard, while a tied solo action earns $x_i$. Thus all authorized
actions in the attempted trials are best replies to the original
staying product. Every supported combination after adding the attempts
has available live successors, including after the last trial.
At the trial the unsupported bound is $x_i+\xi+O(\beta_N)$ for
attempt probability $\beta_N\to0$. At a surviving trial the level
is at most $p_i$ by (1), and on a trip both timeout and unsupported
bounds are at most $x_i+a/4$. All leave a fixed positive margin
below $x_i+b_i$.

These are precisely the estimates needed in R (5). At fixed input
the finitely many prescribed trips can be truncated so their total
timeout probability on $N$ trials is at most $1/N$. A replacement
may affect trip duration and timeout. Timeout enters R's failure
term with the preceding strict slack. Each successful return resets
at the same trial state, so R's stopped count and discrepancy bounds
apply. The expected departure excess is computed before any later
test, including the potentially triggering trial. The sole member of
a solo exit uses its tie. For tested players the negative failure
term absorbs the error proportional to the small trial intensity
times the failure probability. The cost comparison is smoothed before
taking the derivative, with the number of trials tending to infinity
first, then intensity and then discrepancy tolerance tending to zero.
Only terminal heights occur on departure. This proves (5) even before
checking feasibility of the direction in the box.

The centered draws also have all required returns. For a single
mobile player, its two staying actions against the original opponents
stay with every supported combination of those opponents. In the
two-player construction the whole rectangle stays. These actions
are best replies at the original product. Small perturbations create
positive variance while preserving slack in the unsupported bound.
For the single indicator the varying player's coordinate is fixed.
For the product of indicators the conditional mean vanishes given
any one supported action by independence. Nearby branch promises
retain the trip slack. The resulting second derivative inequalities
give exactly W's slice and full local convexity comparisons.

## Selection in A

Balanced eligible occupations on $T$ decompose into stationary class
means there. L's implementation repeats a finite list of trips and
class blocks in each round. These trips may leave $T$.
Their prescribed durations have finite second moments, and the
long class blocks make the expected share of travel negligible.
During a trip all visited nontarget levels are at most $p$ plus the
slack. During a class block authorized play stays in $T$. Thus
the empirical alarms, summable trip cutoffs and conditional bounds
on unsupported actions in L still apply. A balanced mean dominating
$p$ would solve a trial start. Separation consequently gives (6),
with positive reward coefficients by a small perturbation. The
empty eligible family poses no constraint.

At the minimum $y$ positive partials can occur only at lower endpoints.
Above $M$ the translated cap is redundant. Thus (5) at $y$ implies
(7) after adding a sufficiently small positive amount to the weights,
uniformly over the bounded exit vectors. The common truncation satisfies
$E\to0$ and $E\ge C'\delta$ for a fixed $C'>0$. It keeps each trial
coordinate unchanged for small $\delta$. Only immediate live successors
enter $F_i$, so (1) suffices for uniform convergence to zero there.
Raising the successor payments in the discounted equation gives the
stated reply inequality at $v_i$, and $v_i>c_i$ eventually.

Expanding the weighted correction uses
$b'_i d_i/(1-d_i)=\delta\ell_i+O(\delta^2)$ and gives the negative
of the expected $B(s)-B(t)$ gap with the sign in (8). Maximization
on $T$ gives nonnegative gaps there. At a successor with one strictly
lower coordinate the loss of order $\sqrt E$ dominates all gains
of order $E$ and the order-$\delta$ potential term.

I specifically checked an outside successor with $P(t)=p$, where
the gap can be negative and much larger than $\delta$ in magnitude.
At the limiting staying Nash product at $p$, $Q\le p$ by (1).
If every combination of the actions of $u$ with supported actions
stayed, each such action would be a best reply. All live successors
of those combinations could return at $p$. A small independent
mixture at $s$ then gives a positive edge to $t$ at arbitrarily small
slack. Taking the union with the return routes and choosing edges
toward $t$ proves mutual reachability, contrary to closure. Thus
some combination has fixed positive terminal probability. Under
$q^\delta$ the supported factors replacing factors of $u$ are bounded
below, so $\Pr_{q^\delta}(u)\le C_q h(q^\delta)$, also if a factor
vanishes. Summing over finitely many profiles bounds the adverse
term by $O(E)h=o(1)h$. In particular such a successor has zero
probability under $q$ itself. The remaining possibilities are a
limit staying in $T$, to which (6) applies, or positive probability
of a lower coordinate, giving the divergent favorable gap after
division by $\delta$. This proves (8) along each required sequence.

## Protection, degree and checks

W's comparison centers use $\max(D^i_{v_i}+F_i)\ge0$ against every
opponent product, including independent trembles, and
$\max D^i_{p_i}\ge0$. In B both follow from (2) with $v=p,F=0$.
Separation in W (6) therefore yields the same single-switch bounds.
At a fixed-order staying limit with $S_i<c_i$, a center with
nonnegative $D^i_{c_i}$ must put all mass on zero-hazard actions.
Projection then leaves it unchanged and gives protection. For a
unique staying reply, a harmful opposing change mixed in with small
probability makes this reply's $D^i_{p_i}$ negative while all other
replies remain strictly negative, contradicting (2). The same
argument for a minimal joint change uses independent trembles of all
changers, since proper subsets cannot terminate. Thus the fixed
faces and immobile lower-face coordinates require no equality
$P(s)=p$ in B. Condition (3) supplies W (9) directly there.

In A the only use of (8) is when all thresholds lie strictly below
their floors, giving Nash at $p$ and at $y$. W's projection onto
zero-hazard actions excludes strictly inferior actions and preserves
the comparison inequality. The truncation of the pure scores before
mixing gives W (10) with no error involving the comparison reply's
hazard. Hence zero prescribed hazard is impossible. Dividing by
positive hazard gives a lower bound at least $-o(1)$ on the weighted
conditional excess. By the support decomposition only joint minimal
changes survive, since extra changes have vanishing probability
relative to their positive minimal subpatterns. This contradicts (7).
On a fixed face the projected products stay exactly, so (8) directly
contradicts nonnegative corrections if the threshold fails.

These checks supply W's feasible descent at fixed contacts, closures
of protected variable staying products and limits of positive hazards
tending to zero. The slice argument and immobility exclude additional
critical points as in W. Approximate centers first at fixed order and
discount index, then take the discount-index limit at fixed order,
then let the order increase. This preserves the strict fixed roots
of degree one and the uniform positive hazard gap off the exceptional
set. The return routes enter none of the continuous residuals.
The smaller drop constant in (4) is still uniform for transporting
positive-hazard outputs to a lower sublevel at the first proposed
loss of strictness. At a component minimum only the strict fixed
roots contribute to its diagonal degree. W's marked contact passage
uses (5) and protection, including thresholds equal to the floor.
Persistence and total degree one now force a product strict on the
whole box, contradicting W (9).

For the reachable-maximizer consequence, transitivity gives closure
of the selected mutual class and all required returns. A deterministic
predecessor of $o$ inherits its limiting levels even if unreachable
from $o$. In the cycle example Wait and opposing Stay bound player
1's level at $s$ by one from both sides. Burn and an opposing quit
give zero at $t$. Burn caps the other two levels at zero. A staying
return from $t$ exposes both quit options, giving $Q=(1,1,1)$ there
when the others stay. At $s$, Burn is strictly inferior throughout
the tested box and Switch verifies (2) for player 1. Any Nash product
with live mass has both Stay actions supported, forcing
$x_j\Pr(k\text{ stays})\ge1$. Thus the return is available at that
price, including for best-reply profiles at staying products. Both
opponents have an exit at a staying product, giving (3). Switch
and both quits give the stated direct solution.

The quantifiers fix one target before accuracy and use a profile
and horizon threshold per accuracy, combined by observed start,
against every unilateral behavioral replacement. For fixed menus
I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
