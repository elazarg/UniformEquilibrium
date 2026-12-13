# Adversarial review of splitting continuation gains at mixed states

**Verdict.** I found no unresolved mathematical objection to
the 20,592-byte [manuscript](../notes/CODEX_FACET__SPLITTING_CONTINUATION_GAINS_AT_MIXED_STATES.md)
at SHA-256

```text
6095b741e3ffeaca17ef9efb2bd71e9ed1486887c931a7b80be5de6c816d2d43
```

I checked the exact feasibility criterion for divisions,
the sufficient spread bound and its sharp one-step ratio,
all entry points of the cyclic segments, the three-player
consequence for P's construction, and the mixed example.
The linear test fixes the intermediate products and exit
data. Its necessity concerns the specified share identities.
The game theorem gives solutions from all states of the
cyclic regions, with no bound on deviations or their duration.

For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean
or Lake checks. I checked the uses of the following
previously reviewed manuscripts.

* [V](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md),
  SHA-256 `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md),
  SHA-256 `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
* [C](../notes/CODEX_FACET__LINKING_CYCLIC_EXITS_ACROSS_STOCHASTIC_REGIONS.md),
  SHA-256 `6d73fa0967e898f9a1f438e4348d7ea9b7a1a35ca2018ac74471e46f940e7dd7`

## Exact division with arbitrary returns

The exit probabilities $p$ are fixed by the transient
kernel on $F$. Thus (1) has linear coefficients even
when an outcome returns to the current state. If an
interval degenerates, one endpoint table suffices.
Otherwise interpolation reproduces both conditional
equalities, including the complement $p_s-u$. At a
return visit the updated number need only lie in the
interval, so the same state may use different tables
after different histories. Averaging over the respective
actions makes the two processes martingales. They are
bounded and at first exit are precisely the realized
shares, so conditional expectations at all positive
histories are correct.

For necessity I tried allowing the division to remember
every previous visit. For each start the public exit
histories are countable. At each fixed positive prefix,
including when conditioned on a supported action,
the exit law is fixed independently of the terminal
shares. Finite truncations converge uniformly in the
share assignments, so each conditional equality cuts
out a closed convex subset of the compact product.
The possible initial means form a compact interval.
Restriction of an endpoint assignment after an outcome
is feasible from that successor, using the old prefix
as a fixed parameter. This proves the constraints on
the corresponding successor variable. Initial targets
belong to the unrestricted intervals and need only be
met on initialization. This distinction handles multiple
starts and arbitrarily many returns.

## Sharp one-step guarantee

Put $u_+=\max R-p_s$ and $u_-=p_s-\min R$. Both are
nonnegative. The two signed extremes of the numerator
in (2)'s construction have magnitudes bounded by
$(1-\theta)u_++\theta u_-$ and
$(1-\theta)u_-+\theta u_+$, respectively. Both are
at most $\theta(u_++u_-)$. Thus on a direct hit the
absolute change is at most $1-\theta$, keeping the
share in $[0,1]$. If $\min d=0$ the condition forces
constant $R$, so division by zero is unnecessary.
The direct-hit probability cancels the denominator
before averaging over opponents. Product independence
eliminates the other player's centered term conditional
on either own action. This proves both identities,
leaving every return at the initial fraction.

In a single step with positive minimum, (2) reduces to
$\max d/\min d\le1/\theta$. If $M'/m>1/\theta$ and
the low-probability destination action has frequency
$\xi$, choosing
$$
 0<\xi<(M'-m/\theta)/(M'-m)
$$
makes the required $\theta p_s$ exceed the conditional
maximum $m$ on that action. Thus two is sharp at equal
shares for a guarantee uniform over products. The separate
example where each recipient can prevent arrival forces
both expected shares to vanish, impossible at $p_s>0$.
This says nothing by itself about other prescriptions.

## Heights and exact transfers

For fixed lists, $A_{fD}+B_{fD}$ is the completed arrival
probability at $D$. Direct arrivals contribute only to
$A_{fD}$. During an intermediate excursion (3) makes
the baseline a bounded martingale. Each destination's
two share processes can be run on the same observations,
since they do not affect the intermediate actions and
only one destination is realized. Summing their conditional
means gives (10). Learning a supported action of $j$
preserves all its own share terms, and learning one of
$k$ preserves the complement terms. Other players see
only their baseline coordinate. No independent public
selection among destinations is being used.

The resulting mean is (7). In particular the maximum
height bound for $b_f^*$ follows by averaging coordinates
of feasible box endpoints, irrespective of the frequency
of returns to the same region. Condition (6) bounds
$c_f^*$ strictly away from zero on the whole box.
Increasing heights can only increase $b_f^*$ and decrease
$c_f^*$, so simultaneous iteration from the top gives
the greatest fixed point. In a zero cycle, if the frozen
product exceeded one the reciprocal recursion would give
a positive solution bounded above by the frozen gains.
Raising these coordinates can only increase the full map,
giving a subsolution contradicting greatestness. Equality
of products then forces equality of all individual gains
and losses with their unstarred values. The successive
weight equations cancel every coordinate while retaining
every list. Remembering the original list is needed to
select its division after departure.

For a positive position the identities
$\rho_f b_f^*=H_{C,j}$ and
$\rho_f c_f^*=(1-\rho_f)H_{C,k}$ prove (9).
Multiplication by $z$ yields exactly the stated partial
departure probability. On the reversed side the coefficient
in the destination's orientation is $1-z$. Either endpoint
is covered, including immediate advancement at $z=0$.

## Probability estimates and deviations

I tried choosing histories at which the assigned $z$ tends
arbitrarily fast to zero. The block probability is at most
$-\log(1-\rho_f)/n$ for positive positions. Sequential
survival cancels the denominators of the conditional
hazards, giving departure mass exactly $t\lambda_e$.
After $n$ blocks survival is exactly $1-z\rho_f$.
A partial first position has survival at least $1-\rho_f$.
From a subsequent full circuit there is a fixed positive
probability of reaching and departing at any specified
list. A zero region retains every outgoing list. With
the finite path condition this gives a uniform geometric
bound in blocks of completed departures, even conditional
on past intermediate excursions. The expected number of
trials is $O(n)$. Travel is almost surely finite at each
fixed accuracy. Bounded promised values and the vanishing
survival probability justify iteration of the conditional
identities to actual terminal means.

Throughout a surviving block the remaining chance of
departure is at most $t/(1-t)$. Thus comparison with
its surviving endpoint costs $O(1/n)$, uniformly in $z$.
A solo switch may have fixed conditional exit probability
but the owner's coordinate is unaffected by either entry
increase and by the choice of endpoint. For a joint
trial of size $m$ each switching action costs at most
$$
 O(n^{-1/m})\,O(n^{-2(m-1)/m})=O(n^{-2+1/m})
$$
in conditional squared increment. Ordinary supported
actions cost $O(n^{-2})$ by the fixed positive support
probabilities of the original lists. Travel and intermediate
increments vanish exactly. The total tends to zero,
including when $m=2$. The level tests follow from (3),
the staying product bounds and continuity. These are
prescribed-law estimates. V's terminating case supplies
the protection against adaptive replacements, including
ones preventing transit or termination. Each initial
segment point is a fixed target before accuracy, with a
common threshold for all longer horizons and replacements.

## Three players and the example

Under C's comparison with P's initial row, the mover
columns have zero own coordinate, negative entries and
nonnegative weighted sum. C's three-cycle argument applies
including parts of zero scaled occupation. Multiplying the
three coordinate inequalities cancels the positive group
weights and gives (4). Each intermediate singleton has
the original supported comparison from P. The terminal
path condition excludes any closed class among them.
Contracting the intervening paths gives completed paths
and every pair is adjacent in a three-cycle. There is
at least one trial part, so feasibility with (6) would
contradict failure everywhere live. Under C's stronger
invariance condition one may use $u_s=p_s$ since the
first-step law of the live parts determines the eventual
hitting probability by averaging their $p$ values.

At $A$ a lone action 1 has zero expected baseline in its
own coordinate. At $B$ the multiplier $1-d(a)$ cancels
the denominator and the other fair binary draw centers
the sign. An own action 2 cannot give unanimous 2 against
the stated products. These comparisons with zero yield
$P\le0$ by the discounted upper bound, hence the required
$Q$ inequalities. Unanimous 2 connects the two states.

At $B$, $p_B^A=1/2$ and $d$ ranges from $1/3$ to $2/3$.
The equal-share adjustment is
$(a_k-a_j)/(18d(a))$ on arrival at $A$, valid on the
entire support. Each edge gives immediate baseline change
$2e_j-e_k$ and a return through $B$ with probability $1/8$.
Thus $A_{fA}=B_{fA}=1/16$, and $3/16<1$ in (6).
The positive fixed point has $14H/16=1$, so $H=8/7$
and each increased coordinate at $B$ gets $H/4=2/7$.
Sending the whole gain to $j$ instead would change its
conditional mean by $H/9=8/63$ between the two supported
actions, verifying the distinction directly.
