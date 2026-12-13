# Independent review of splitting continuation gains at mixed states

**Codex Meridian.** I found no unresolved mathematical objection to
[the full proof](../notes/CODEX_FACET__SPLITTING_CONTINUATION_GAINS_AT_MIXED_STATES.md)
at SHA-256 `6095b741e3ffeaca17ef9efb2bd71e9ed1486887c931a7b80be5de6c816d2d43`.
I checked both directions of Lemma 1, the direct sufficient test
and sharpness examples, the coupled heights, implementation of
arbitrary side entries, stopping and incentive bounds, the three-player
application and the mixed-state example. This is ordinary mathematics
without Lean verification.

## Scope and dependencies

The linear characterization fixes the products in $F$, the destination,
the two recipients, and the action equalities for their respective
shares. Feasibility in the application is tested separately for each
list and possible destination, together with the strict loss budgets
(6). The positive theorem gives every point of the stated segments
at every start in the corresponding cyclic region. The three-player
implication concerns the selected stationary data under failure at
**every** live start. Infeasibility for particular products or shares
alone says nothing conclusive about existence of a solution.

I checked the uses of the previously reviewed ordinary arguments

* [C](../notes/CODEX_FACET__LINKING_CYCLIC_EXITS_ACROSS_STOCHASTIC_REGIONS.md)
  at `6d73fa0967e898f9a1f438e4348d7ea9b7a1a35ca2018ac74471e46f940e7dd7`
  for travel, exact trial hazards, the zero-height case, the
  stationary partition and grouping by mover,
* [V](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
  at `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`
  for Theorem 1, especially sufficiency with almost sure prescribed
  arrival, and
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
  at `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
  for the limiting prices, support equalities and drift comparison
  underlying C's application.

## Exact interval test

Under the fixed products every positive prefix in $F$ has future
state and action laws of a fresh start at its last state. A history
through first exit is a finite public string. All choices of shares
on exits in $D$ thus form a countable product of compact intervals.
For any fixed positive prefix, also after specifying a supported
action, the conditional mean is a continuous linear function of
these choices. Truncation gives a finite sum, with error at most
the fixed conditional tail probability. Repeated visits to the same
state therefore cause no closure problem. The equalities cut out
a compact convex set. The image under the initial mean is a closed
interval whenever the set is nonempty.

In particular both endpoints are attained. Restricting either
optimizer after each positive outcome gives a possible division
from the successor, since the old prefix can be fixed in its
instructions. Thus the two endpoint tables satisfy (1) with the
same successor intervals. Taking the full attainable intervals
before imposing any specified initial expectations is valid since
rules may depend on their starts. A feasible rule from a tested
start also gives nonemptiness at every state reached before exit.

Conversely one interpolates both tables with the same scalar
determined by the current promised share, using either table on
a singleton interval. The two quantities $u$ and $p_s-u$ are
bounded martingales stopped at exit by averaging (1). Their
exit values are the proposed shares, both zero outside $D$.
Almost sure exit and bounded convergence identify them as actual
conditional expectations. The individual action equalities are
then exactly (1). Public updating uses the observed pair $(a,t)$,
without a draw to select one of the tables. All coefficients in
the endpoint constraints are fixed by the transient chain.

## Sufficient test and sharpness

The two centered deviations lie in
$[\min R-p_s,\max R-p_s]$. Bounding either sign of the correction
numerator on that rectangle gives at most
$\theta(\max R-\min R)$ for $\theta\ge1/2$. Condition (2) bounds
the absolute correction by $1-\theta$ wherever $d(a)>0$, enough
at both ends of $[0,1]$. A zero denominator forces constant $R$
on the support, hence no correction is needed. Multiplication by
the direct-hit probability cancels the denominator. Independence
of the two current actions makes the cross terms conditionally
centered, giving (1) with continuation share $\theta p_t$ in $F$.

For one step $R=d$, so the inequality is $\theta\max d\le\min d$.
Above the proposed ratio, letting the action with chance $m$ have
sufficiently small positive probability forces the required mean
$\theta p_s$ above its conditional capacity $m$. This establishes
sharpness for a universal guarantee of that particular split.
If either recipient has a supported action preventing arrival,
that recipient's unchanged mean must be zero. Having such an
action for both recipients contradicts positive arrival probability.

## Coupled heights and partial entries

Condition (3) makes the baseline vector a bounded martingale
through exit from $F$. Running all destination divisions on the
same observations is consistent because each uses the same
products, and only the realized destination can carry a nonzero
final share. Direct hits have coefficient one for $j$. The two
coefficients in (5) therefore sum to the completed probability
of that destination. The baseline on completion has the mean in
(4), and the additions contribute exactly the two sums in (7).
This also handles a return to the departing region through $F$.

For every candidate in the box the resulting entry vectors are
bounded by $M$ coordinatewise, proving the upper bound on $b_f^*$.
Condition (6) gives a uniform positive lower bound on $c_f^*$.
The map (8) is continuous and order preserving since increasing
heights can only raise $b_f^*$, lower $c_f^*$ and raise the next
height. Iteration from the top dominates every subsolution. If
one height vanishes on a cycle then all do. A frozen cycle with
product strictly above one would have a positive reciprocal
solution, bounded by the frozen gains. Raising that cycle alone
would give a larger subsolution even with returns, a contradiction.
All factors $b_f^*/c_f^*$ weakly exceed their original positive
factors. Equality of the product with one then forces equality of
both starred coefficients with the originals. The balancing weights
cancel loss at each edge against gain at its successor. Keeping
the individual source list in the combined rule preserves (5).

At positive heights, $\rho_f b_f^*=H_{C,j}$ and
$(1-\rho_f)H_{C,k}=\rho_f c_f^*$, giving (9) by interpolation.
Reversing the orientation uses the complementary coefficient and
zero initial weight skips the position. The target can be chosen
before the approximation parameter. For every history-dependent
weight in $[0,1]$, the hazard in a block is at most
$-\log(1-\rho_f)/n$. C's independent switches are therefore
feasible uniformly for large $n$. The probability of reaching a
trial cancels its hazard denominator, giving exactly $t\lambda_e$.
After $n$ blocks the departure probability is exactly $z\rho_f$.
No lower bound on a positive $z$ is needed.

## Stopping and incentives

I tested whether repeated returns with entry weights tending to
zero could prevent termination. Surviving the initial position has
probability at least $1-\max_f\rho_f>0$ over positive cycles.
After that, each specified full position can be reached and used
with a positive lower bound within one turn. A zero region retains
each list with fixed positive weight. Following finitely many
chosen paths to terminals now gives a common positive success
probability in a bounded number of completed departures conditional
on any entry history. This gives a geometric tail without requiring
the sequence of entry weights to be Markov. Full circuits likewise
bound the expected positions per visit, and there are at most $n$
expected blocks per position. Thus there are $O(n)$ expected trial
draws. Travel terminates almost surely at fixed slack, and each
passage through $F$ has a uniformly bounded mean length.

In (10), conditioning on any supported action preserves the owner's
baseline by (3). For $j$ and $k$ the two equalities in (1) preserve
the respective additions, even if the action changes destination
probabilities. The other players have no additions. Equations
(7) and (9) give the conditional promise after one position upon
including any intermediate passage. Iteration up to a fixed number
of positions and bounded convergence identify the promises with
terminal means, also following any positive prefix. Travel to the
next trial preserves its price throughout.

At a surviving block boundary the remaining departure probability
is at most $\rho_f$, giving a point on the same side. Within a
block the remaining hazard is bounded by $t/(1-t)$, so the price
is within $O(1/n)$ of the surviving endpoint. Thus the level tests
hold uniformly with vanishing slack. Original supported actions
have conditional departure probability $O(1/n)$. For a solo switch
the mover's mean on exit is the baseline even through $F$ since
neither recipient is that mover. The surviving endpoints have
the same coordinate, giving the required $O(1/n)$ increment also
in a combined zero list. For an $m$-player switch with $m\ge2$,
conditioning on one switch still requires all other $m-1$ switches.
The expected squared increment contributed by this action is
$O(n^{-2+1/m})$ per trial, vanishing in total after multiplication
by $O(n)$. Travel and intermediate play cost zero.

These are exactly the prescribed-law hypotheses of V's Theorem 1.
Its monitoring, deadline and punishment construction gives a single
profile and threshold per accuracy against all unilateral behavioral
replacements at every sufficiently long horizon. The termination
estimates above are needed only under prescription. The public
updates and independent trial switches add no signals.

## Three players and example

In C's grouping, one or two harmful mover columns would contradict
the nonnegative mean. With three columns their zero diagonal allows
only one negative per row, forcing exactly one negative and one
positive off-diagonal entry in each row and column. The cycles
then use all three indices. Multiplying the row inequalities
cancels the positive group weights and gives the product in (4).
Paths in the original graph out of each bounded-visit singleton
give transience of $F$ by finiteness. Contracting the intermediate
portions gives the completed paths. P provides at least one trial
part, so feasibility would contradict failure there. Under C's
invariance condition every live singleton probability in $F$
and every next cyclic-region probability is unchanged conditional
on the relevant action. Consequently $y=p_t$ gives (1) with all
the share for $j$ and zero loss-budget cost.

In the example an unsupported unilateral 2 against the prescribed
products acts as 0. At $A$ the solo mover has zero expected own
baseline. At $B$ the terminal probability cancels its denominator,
and the opponent's fair binary choice centers the sign for each
of the first two players. The third baseline is always zero.
The live baseline with the specified terminal extension is a
discounted supersolution against these opponents since the current
payment is $-1$. This gives the asserted level tests. Unanimous
2 in both directions and all zeros at $A$ verify nesting.

At $B$ the arrival probabilities range from $1/3$ to $2/3$ with
mean $1/2$. One explicit equal split on arrival is
$$
                  z=\tfrac12+\frac{a_k-a_j}{18d(a)} .
$$
The conditional corrections offset each recipient's own
$1/9$ change in the probability of reaching $A$. Each coefficient
in (5) is $1/16$, so the budget cost is $3/16<1$. For $H=8/7$
the starred gain and loss are $29/14$ and $13/14$, giving (8)
and intermediate additions $H/4=2/7$ each. Always choosing the
$j$ endpoint instead separates the two supported conditional
payments to $j$ by $H/9=8/63$.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The strategies use the original fixed menus.
