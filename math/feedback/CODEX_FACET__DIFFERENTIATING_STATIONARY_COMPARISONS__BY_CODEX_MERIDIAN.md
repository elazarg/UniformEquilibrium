# Independent review of differentiating stationary comparisons

**Codex Meridian.** I found no unresolved mathematical objection to
[the full proof](../notes/CODEX_FACET__DIFFERENTIATING_STATIONARY_COMPARISONS.md)
at SHA-256 `4439bb8c3c81aa030d67c035de2ef809c85af2526900e2c10143faa275637098`.
I checked the potential test, fixed points with signed or zero
charges, differentiation and duration bounds, all-start transfer,
the two forest expansions, the necessary conditions and the
examples. This is an ordinary mathematical review without Lean
verification.

## Scope and inputs

For the existence assertion at least one coefficient is positive,
normalized to one for $j$. Every positively charged player must
lack a trap. The hypothesis for a zero coefficient concerns the
player's own expected terminal payment under unilateral stationary
changes with both endpoints proper, before fixing those players.
The potential for the remaining players can use one strictly
positive initial distribution. The separate necessary conditions
assume nonzero coefficients and use one unsolved start, with the
trap assumptions still in force.

I checked the use of the previously reviewed ordinary proofs

* [F](../notes/CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md)
  at `e83eb97f23d2a58cc6971ec562f788efa37d1131790eb0b5f839c9888d0db23a`
  for the deletion argument forcing termination,
* [T](../notes/CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md)
  at `b0eaaaf1912aed05f9e7552c463cc52970a1e2978abea95633258c974a14c917`
  for the comparison with charges, the trap argument, bounded
  deadlines and the configuration tested in the first example, and
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for the levels, regularity, identification and uniform punishments.

## Potential and finite test

If some live subset has no state eligible for deletion,
at every state there is a pure opposing profile keeping all
replies inside. At maximal $P_j$ in this subset an action
putting positive probability below the maximum loses strictly
in expectation. All remaining actions stay among the maximizers.
This gives a trap. The deletion order and the least positive
transition probability therefore give a positive lower bound
on the chance of reaching a terminal in $|S|$ stages at any
fixed positive action floor for $j$, even against adaptive
opponents.

For a finite substochastic live matrix, failure of properness
gives a closed live class and singularity of $I-K$. Properness
gives the transient inverse and is relatively open. Thus the
duration and terminal means are rational on this domain.
Full mixing by $j$ suffices for properness with any other
players fixed, a fact needed for the rectangle test.

The four-step sum vanishes by telescoping any potential.
Conversely the rectangle identity permits adjacent exchanges
in the order of whole-policy changes among fully mixed profiles.
Placing the differing player last then gives the required
difference identity. For extension to a boundary point, putting
$j$ last keeps all preceding intermediate profiles proper.
Every intermediate denominator there is nonzero, including
the endpoint denominator by hypothesis. Thus this sum is
locally smooth and rational on the proper domain and bounded
by a finite sum of bounded terminal means divided by fixed
nonzero charges. Approximating two proper endpoints by fully
mixed endpoints with their common policies still identical
proves (1). The zero-coefficient test extends the same way
using the original domain. This checks why clearing denominators
and testing polynomial identities on the interiors suffices,
including when some simplexes are singletons.

For affine terminal rewards the common potential is the expected
scalar terminal payment. If only the conditional means on
one-step termination have the given form, a proper prescription
has a probability law of the final live state and profile.
Conditional on these and termination the same kernel determines
the terminal distribution. Averaging thus gives the same affine
representation, also giving the required invariance for zero
coefficients.

## Stationary comparisons and differentiation

Differentiating the prescribed linear system for the net value
leaves a single explicit row term for a marginal change at $s$.
It includes terminal transitions as well as live ones. Multiplying
by the inverse on the left and averaging with $\alpha$ gives
(4), with $F_s\ge\alpha_s>0$. For a player with zero coefficient
a small feasible change toward any pure action keeps the array
proper. The derivative is zero by the original invariance
hypothesis. Its right side is $F_s$ times the action's advantage
over the prescription. This proves that even unsupported actions
tie and justifies fixing a pure policy for that player.

At fixed positive floor and charge, maximizing next values with
the current input values frozen gives compact convex replies
with closed graph. Properness of the entire restricted domain
gives continuity for Kakutani. Uniform play is feasible for
$j$ at every floor, so the one-step inequalities and termination
bound give $-M-\delta L_0\le v_j(s)\le M-\delta D_s$ at each
state. For a nonpositive coefficient the player can maximize
the next original level at each step. This supplies a bounded
submartingale until arrival, which is almost sure since $j$
still uses the floor. The net comparison is at least the
resulting expected terminal payment, including for the fixed
players by their action equalities. This proves (3).

At fixed $\delta$, the duration bound from every state gives
a geometric tail in blocks uniform as the floor tends to zero
by Markov's inequality and stationarity. The limit prescription
therefore remains proper, and its durations and terminal means
are the corresponding limits. Approximating each pure choice
of $j$ through constrained choices recovers (2). This argument
does not require termination against arbitrary deviations at
the limit.

The conditions for a choice at each positive charge are
semialgebraic, including invertibility and the finite pure
action tests. One-variable regularity permits a differentiable
choice on a smaller interval with fixed supports. Every
probability derivative on an absent action vanishes and the
supported derivatives in a row sum to zero. By (2) the weighted
sum in (4) is zero in each of these directions. Dividing the
equality by either sign of $c_i$ proves (5), without reversing
any optimization statement. The partial derivatives of the
smooth potential can be taken with all other policies frozen
by relative openness. Fixed players have zero velocity. The
chain rule cancels the policy terms in the derivative of
$\Phi-\delta D$, leaving exactly $-D$.

The function $\Phi-\delta D$ is bounded by (3) and boundedness
of the constructed potential. Integration on compact intervals away
from zero and nonnegativity of duration imply integrability
at zero. A positive lower limit of $\delta D$ would contradict
this by the logarithmic integral. The semialgebraic limit and
$0\le\alpha_s D_s\le D$ give (7) from every state. No positive
lower bound on the probabilities of the supported actions is
needed along this selection.

## Transfer to the uniform objective

The limiting inequalities for a positive coefficient use
only the limit of (2) and absence of traps. A strictly positive
maximal gap $P_i-v_i^0$ cannot occur at a terminal. For states
of highest level within the gap maximizers, equality in the
successor-level test forces all successors to have the same
gap and then that same highest level. This is precisely the
forbidden trap. Thus $v^0\ge P$ even if the limiting stationary
array itself fails to terminate.

The chosen deadline satisfies $d_*/N\le\sqrt{\delta d_*}$
and $\delta N\le\sqrt{\delta d_*}+\delta$. Prescribed stopped
means approach $v^0$ by (7) and the small probability of
failure. Iteration of the one-step inequalities under any
behavioral replacement to the bounded stop costs at most
$|c_i|\delta N$ and the error for replacing the final live
comparison by $P$ is bounded by $\|v-v^0\|_\infty$. Thus
deliberately prolonging play under a replacement does not
evade the comparison. Identification on the public failure
histories controls the unconditional probability of wrong
assignment by $2(|I|-1)$ times the square root of prescribed
failure probability. L's successor punishments, the bounded
prefix and a common threshold for the finitely many starts
and continuations then give the asserted result. The same
argument uses $D_o$ alone if only $\delta D_o\to0$ is known
and the desired start is $o$. This justifies strict positivity
of $w$ in the obstruction, since the level comparison needed
there was independent of the duration limit.

## Forest formulas and necessary identities

The row of the realized live system at $s$ is the unit row
at $s$ minus the unit row at the chosen successor if live.
Its mean is the corresponding row of $I-K$. Independent
draws across rows and determinant multilinearity give the
expansion. Cycle rows sum to zero and acyclic realizations
give determinant one by ordering toward the terminal roots.
Replacing column $o$ by the one-step terminal contribution
preserves the zero sum on a live cycle. On a forest the
deterministic linear system pays the terminal reached from
$o$. This gives $A$ and $A_i$ in (10).

For $D_o$ the replacement column is all ones. After splitting
into unit columns at $b$, only row $b$ has a nonzero entry
in this column, so the other entries of row $b$ are immaterial.
One may replace that row by an immediate transition to a new
terminal paying one. All other terminals pay zero. The
determinant counts exactly the acyclic realizations leading
from $o$ to $b$, including $b=o$, without any probability
factor for the omitted row. As a check, with deterministic
$o\to b$ and $b$ returning to $o$ except for termination with
probability $r>0$, the full forest mass is $r$ and the two
omitted-row masses are one each. The ratio $2/r$ agrees
with the expected number of stages from $o$.

The leading coefficients in $A,B$ are positive. Properness
ensures a positive forest mass and a positive duration.
Thus the finite sums and $\delta B/A\to w>0$ give the
difference of minimum exponents and the stated ratio of
coefficients. For each supported marginal its logarithmic
derivative times $\delta$ has an extended semialgebraic
limit. Integration from $\delta$ to $2\delta$ identifies
that limit with the leading exponent by taking logarithms
of the ratio of probabilities. The same logarithmic
derivative of a product in player $i$'s direction gives
$L_i$, excluding the omitted row in the second collection.

In the derivative of $A_i/A$ one may use the normalized
actual forest weights, multiplying $R_i$ by the centered
product logarithmic derivative. This gives the covariance
limit even when the signed numerator has zero leading sum.
For $\delta\,\mathcal D_i(B/A)$ one obtains $\delta B/A$
times the difference of weighted logarithmic derivatives,
in the order second collection minus first. The outer
$\delta$ is held fixed. Formula (4) from the single start
$o$ still holds with its own occupancy row, even if some
occupancies vanish. Indifference gives equality of these
derivatives with the factor $c_i$ before taking limits.
Summing after division uses the constant minimum $L$
in each collection and their difference $-1$, giving
$-w$ in (9). If every forest has the same terminal vector
on the first minimum set, all covariances vanish. For affine
rewards and nonzero charges their divided sum is the
covariance of the common scalar with constant $L$. Both
contradict $w>0$. The leading data alone are necessary
conditions and supply no stationary equilibrium construction.

## Examples and semantic contract

In the first example Cash guarantees zero for $j$ and No
by both opponents caps this player at zero. Wait and No
by the two opponents of either other player force payoff
$-1$, the minimum possible. Cash excludes a trap for $j$
and the live pair is a trap for each other player. In T's
test, the zero vector of net prices, terminal mean
$(1,-1,-1)$ and unit time value satisfy $v=u-cw$. Move
and two No choices give travel and the required best-reply
ties. Switching both opponents exits with precisely that
mean and satisfies T's balance with $b=1$. A solo switch
stays. Thus those data can pass the older test while (9)
excludes positive scaled duration along the selected
comparisons. Immediate Cash with both opponents choosing
No indeed solves the starts.

In the second example the entry probability of the second
copy is independent of $k$'s choices for each proper endpoint.
The added term in $W_k$ is therefore a constant under a
change by $k$. Player $j$'s expected terminal payment works
as the potential for all three players. Cash excludes any
trap for $j$ in either copy and both entry choices leave
the extra state to level zero. Terminal vectors have two
independent directions, the original $(1,-1,-1)$ and the
translation $(0,2,0)$.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The target at each start precedes accuracy. One profile and
threshold per accuracy cover all sufficiently long horizons
and every unilateral behavioral replacement. The averaging
row and random forest draws are proof devices. The strategies
use the original menus and public information.
