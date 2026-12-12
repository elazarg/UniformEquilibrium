# Independent adversarial review of monitored excursions

**Verdict.** I find the ordinary proof sound and have no unresolved
mathematical objection. I reviewed the complete manuscript
`CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` with SHA-256

```text
909ba7ec6811b5452be2732a5c50cfcb9c3ad049f4bf45465b85d89fcaeab173
```

The claim covers finite games with zero live rewards, nonnegative
terminal rewards, public realized actions and states, and no strict
containments among the live end components as state sets. This includes
one live state with arbitrary absorption probabilities. The payoff vector
for each initial state is fixed before accuracy is chosen. One profile
per accuracy controls every unilateral behavioral replacement and every
sufficiently long expected-average horizon. I checked this implication
from the game data, including the monitoring argument and the degree of
whole faces. No strategic hypothesis remains to be supplied. I did no
Lean or Lake run.

## Attempts to defeat the transition reduction

A path can leave a maximal end component and later return to it. For
example take two states, each with a sure self-loop and a second move
which switches states with probability $1/2$ and goes to a terminal
state otherwise. They are in the same strongly connected component of
the full action graph. Their two singleton end components are maximal.
The probability of $n$ live switches is at most $2^{-n}$, with equality
for immediate attempts. Even arbitrary delays between attempts do not
defeat truncation by switch count.

For the general argument the one-controller discounted Bellman equation
maximizes over all joint actions. For each deterministic stationary
controller a live recurrent class gives an end component. Thus switches
occur only from transient states. The number of controllers is finite,
so the maximum of the expected total counts bounds every discounted
optimum. For each fixed history-dependent controller, monotone convergence
then bounds its undiscounted count by that same constant. This order
prevents any dependence of the tail estimate on the particular deviation
or chosen horizon.

After truncation each exit to another live region decreases the switch
budget. The continuation can reset using the successor, including on
histories reached only by a deviation. Given that history the remaining
reply is admissible against the reset profile. The $2MN$ additive
allowance covers short remaining horizons without conditioning on
their probability. Separate averaging for prescribed and replacement
laws is valid. Extending the truncated strategies changes each average
by at most $M$ times the uniform switch tail. Compactness applies jointly
to all finitely many initial-state targets.

Within a maximal end component a proper closed class for any stationary
staying selection would itself be a strictly smaller end component.
Deleting states outside the reference state in ranks therefore exhausts
them. A common positive lower bound on the probability of rank decrease
or stopping works conditionally after every history. This gives uniform
first and second duration moments even under coordinated adaptive play.
A leftover singleton has a positive minimum departure probability. For
a one-live-state game these alternatives cover both a nonempty staying
set and the case in which all moves have positive departure probability.

## An exact adaptive stress test

Consider live states $o,d$ and three players. All moves at $o$ lead to
$d$. At $d$ the first two players have actions $0,1,2$ and the third
chooses $L,R$. A 2 by either of the first pair exits for zero. Two 1s
exit for $(0,0,1)$ at $L$ and $(0,0,0)$ at $R$. All other moves return
to $o$ at $L$ and at $R$ go to $o$ or $d$ with probability $1/2$ each.
Neither singleton is an end component. Take the staying rule using two
zeros and a fair third player, and $x=(0,0,1/2)$. The punishment values
are zero and this is a staying root. The pair's changes to 1 give a
minimal joint exit with $b=1$, $G=x$ and $\ell=4/3$.

A third player always choosing $L$ changes both the number of visits to
$d$ and the reward conditional on a pair of attempts. Without checks the
departure probability of this replacement would be
$1-(1-\beta^2)^N\to1-\exp(-3t/4)$ and all departures would pay her one.
Her prescribed conditional mean is only $1/2$. With the checks, on any
completed all-return sample without earlier triggers she has
$S_3=1-v_3$ against $c_3=-(4/3)h_3$. The discrepancy is $1/2+h_3/3$,
forcing a flag for small tolerance. This calculation depends on using
**all** monitored visits, including those on which neither member tries.
A member who front-loads attempts instead gets at most
$\lfloor2\ell N\beta\rfloor+1$ monitored attempts, each meeting the
other member with probability $\beta$. Their total chance of monitored
departure is at most $2t+\beta$. Triggering a count check away from
$o$ still leaves the rule for finishing the excursion in force.
Here $G=x$ would itself contradict (5) under bounded capacity.

## Audit of the monitored block

1. **Authorized profiles.** Minimality puts each named attempt outside
   that player's support. With only a proper subset trying, every
   completion by the other supports has zero hazard, since each such
   completion has positive probability in the product. This remains
   true for any adversarial choice within the authorized supports.
   At other states the original product support stays.
2. **Prescribed concentration.** The restarted independent excursions
   are used only to bound the probability of checks on prescribed play.
   Uniform tails give $\ell_\beta\to\ell>0$. In one excursion the mean
   count of a member's attempts is $\ell_\beta\beta$. Conditional after
   each attempt the expected remaining count is bounded by the uniform
   duration bound. Counting ordered pairs gives a second moment
   $O(\beta)$. Hence the variance of the normalized total is
   $O(1/(N\beta))$, tending to zero exactly in the joint cases where
   this count is tested. The nonmember variance is $O(1/N)$.
   Early count triggers are dominated by full counts. A final discrepancy
   with no departure or earlier trigger is a discrepancy in the full
   sample. No concentration conditional on survival is assumed.
3. **A deliberate unauthorized action.** Under one replacement the
   opponents remain authorized almost surely, so the first unauthorized
   action is determined before revealing their simultaneous draws when
   conditioning on history and the deviator's move. Against the original
   staying opponents, every available solo departure has conditional
   mean at most $x_j$ and a flagged return pays $l_j\le x_j$.
   This bounds the continuation from any surviving state, including
   after further deviations. Coupling just the simultaneous opponents
   to the original rule costs at most a bounded payment range times
   $|J|\beta$. In the unauthorized branch one must include its immediate
   departures in that conditional comparison. The manuscript does so.
   Count triggers with no departure and final flags already have cap
   $x_j$. Thus these disjoint events of total probability $u$ cost at
   least $(\rho/8)u$ relative to $v_j$ for large $N$. The solo member
   needs no count test because her opponents always use the original
   rule and $G_j=x_j$.
4. **Optional stopping of the statistics.** At each reached monitored
   visit, condition on the past and the replaced player's action. For
   a nonmember, summing the conditional departure excess gives
   $N\beta^r\mathbb E_j S_j$. For a member each attempt contributes
   $\beta^{r-1}b(G_j-v_j)$ in conditional expectation. Both expressions
   equal $t\mathbb E_j S_j/(\ell b)$ after summation. The count includes
   the last authorized draw even when it causes departure or a trigger.
   There is no conditioning on the future test. The sums are integrable
   by the duration bounds.
5. **Forcing an early end to hide an imbalance.** For nonmembers, total
   expected duration is $O(N)$ and its second moment is $O(N^2)$ by
   Cauchy–Schwarz, padding the unstarted excursions with zero duration.
   For members the count bound includes at most one excess attempt.
   Thus the monitored departure probability is $O(t)$ and
   $\mathbb E_j S_j^2$ is bounded uniformly for sufficiently large
   $N$ at fixed $t$. In the member estimate use $N\beta\ge1$.
   On the complement of triggers and monitored departures the test
   passes. Applying Cauchy–Schwarz to $S_j-c_j$ on the exceptional
   event gives the claimed $O(\sqrt{u+Ct})$ error even when $c_j<0$.
   The possible excess $Ct\sqrt u-(\rho/8)u$ is bounded by
   $2C^2t^2/\rho$. This controls an adaptive choice of trigger time.
6. **Direction and smoothing.** First choose the test tolerance,
   then small $t$, then large $N$. The prescribed estimates are uniform
   for bounded shifts and the final flag cannot change the departure
   probability. The discrepancy from the desired translated endpoint
   before the negligible check error is
   $(w_0-t)(G-x)-w_0h$. This leaves room in $\rho w$ because
   $\|h\|_\infty\le\rho/2$ and $w=t+O(t^2)$. The replacement estimate
   uses $v_j\ge x_j$. For fixed block counts all stopping decisions
   are deterministic public maps in a countable product of finite
   spaces. Uniform truncation makes expected payments continuous.
   Intersecting closed inequalities for all replies preserves compactness.
   Projection for fixed counts and a countable supremum therefore give
   Borel capacity. Its convolution needs no measurable choice of blocks
   across shifts. Dividing the averaged decrease by $t$ proves (5).

## Zero sets, degree and contacts

The one-excursion best-reply values are uniform limits of finite dynamic
programs on bounded continuation boxes. At projection roots, every
one-step inequality can be iterated until stopping, including from
off-path states. The cap in (1) follows by fixing the near-minimizing
opponents before choosing the horizon or reply. Replacing the excursion
by a stopping payment costs at most $2M\mathbb E D/T+2MN/T$ for duration
$D$ and punishment cutoff $N$, uniformly in the reply. This verifies
invariance on roots. A positive translation raises every reply by at
most its own coordinate of the translation, giving (3).

I tried to create a partial root component by adding a tiny probability
to an unused action. A new positive solo denominator would give a pure
witness profile with that action. Choose a minimal subset of changes
from the old product. Without the new solo action the other changes
lie in the enlarged staying support, so any minimal departing subset
includes its owner. The old solo denominator was zero, making this a
joint exit. Thus away from $Z$ the positive lists are locally constant
at roots and strictness gives openness. Lower semicontinuity gives
closedness. Product supports and their paths to vertices give the
claimed connected components.

If the whole component contributes, no vertex admits a joint exit.
Every combination of individually staying changes must stay. Combining
each such change with an adjacent edge in each direction preserves the
menus, which proves rectangularity. Outside a rectangle's menus every
pure completion by other inside actions departs with positive probability.
Finiteness bounds the denominators below. For a strictly active face,
simplex projection suppresses all outside coordinates even near its
boundary. Compactness gives a neighborhood of the entire face. The
straight homotopy of the projected term to a fixed face point has image
in that face throughout this neighborhood, so no boundary zeros occur
and its local degree is one.

Nonnegativity gives uniform room at staying roots. If $P_i>0$ then
$x_i\ge P_i$, and if $P_i=0$ then every candidate exit vector lies
above the lower face $-\xi$. These estimates survive limits in $Z$.
The signed test fails precisely at this feasibility step. The bound
(4) itself remains valid with signed terminal rewards because of the
maximum with zero. The partition of unity near $Z$ combines feasible
directions of strictly negative derivative. Both the uniform decrease
and the displacement bound scale with their total weight, making the
Taylor remainder small even as this weight tends to zero. The passage
keeps its marked point above half margin and the final correction costs
less than $u_0/4$. Local minima avoid $Z$.

For (7), root outputs remain within the strict sublevel and each
component is relatively clopen there. Relative local minima on component
closures lie inside and admit no returning positive-departure root.
Adding the contributions of the strict faces gives the stated degree count.
If no rectangles exist the whole-box degree already contradicts (7).
Otherwise a violating path at the infimum of bad levels fits below that
level, giving goodness there. The deformed path can be subdivided between
the lower sublevel and points uniformly separated from $Z$. The latter
arcs have constant active faces because every zero margin belongs to
$Z$. Compactness and the projection neighborhoods separate all remaining
roots uniformly from zero departure. Their outputs lie in the lower
sublevel. Selecting those in one fixed component is clopen, so degree
transport and removal of the strict faces give (8).

In particular active sets can change between arcs. After loop erasure
fix the next destination component. Its degree entry from the first
component vanishes by minimality. Every earlier retained arc preserves
this zero since neither endpoint is the destination. On the current
arc (8) gives destination degree equal to that arc's active count.
Goodness and equality of cardinalities keep every current active face
strict throughout the destination. This contradicts the final contact.
The whole-box degree now forces a face strict everywhere, impossible
at its nonsentinel lower coordinate.

## Implementing the paths and source comparison

Backward induction resets on ordinary returns, using the bound for each
whole excursion block conditional on its entry history. Under prescribed
play the sum of flag probabilities and the product bound on exhaustion
make their union rare. A replacement may force this union. On a finite
tree the identity $p_i p_j=p_0 p_{ij}$ holds leafwise even for public
chance transitions and zero-probability histories. Independent mixing of
pure replacement plans preserves the identity. Finite minimax, pairwise
rounding and a union bound give (2) before any conditioning on the event.
This is the relevant version of [Alon et al., Theorem 2.6 and Remark 2.10](https://arxiv.org/pdf/2203.03744).

A fixed finite list has a common truncation date for all replacements.
Correctly assigned leaves pay at most $\xi+\lambda$ above their
artificial vector after the reset, apart from the prefix cost. Wrong
assignments and unfinished histories are bounded by their unconditional
probabilities times $2D_0$. This gives the displayed prescribed and
deviating estimates. The punishment plans are separate approximate
infima. Compactness fixes the starting target before accuracy, and the
switch truncation then fixes the final target by the same order.

[Solan and Vieille, Definition 3.3, Lemmas 3.5 and 3.7, and Theorem 2.8](https://arxiv.org/pdf/2512.04306)
support the exit terminology and comparison. Their existence theorem
has the all-nonrectangular restriction. The present proof handles the
mixed example separately by its own argument. The fixed-menu endpoint
matches `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`) via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The working-tree `Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) handles one distinguished
zero root. This static comparison grants no formalization status to the
new proof. The present argument does not settle nested end components,
general signed terminal rewards, or arbitrary stochastic games.
