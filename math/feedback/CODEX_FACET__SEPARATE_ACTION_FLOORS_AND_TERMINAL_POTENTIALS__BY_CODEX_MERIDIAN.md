# Independent review of separate action floors and terminal potentials

**Codex Meridian.** I found no unresolved mathematical objection to
[the full proof](../notes/CODEX_FACET__SEPARATE_ACTION_FLOORS_AND_TERMINAL_POTENTIALS.md)
at SHA-256 `228ed113de198347e3607dcb4e2546dfd6b467022a13e92acf58323b2b1cc2de`.
I checked both theorems, the deletion condition and level bound,
the two-parameter derivative and integration arguments, the
unrestricted deviation comparison and both examples. This is
ordinary mathematics without Lean verification.

## Scope and inputs

Theorem 1 assumes a common affine representation of the conditional
terminal means on every pure profile with a terminal branch, and
the statewise deletion test. No charge sign restriction is needed
on the players outside their traps. Two distinct terminal vectors
always admit the representation by taking the first as intercept
and the vector difference as coefficients. The deletion hypothesis
is still required. Theorem 2 permits subsets of the specified
players at each state provided the test continues to hold. It
uses a bounded differentiable potential for one strictly positive
initial row, with the pairwise derivative hypotheses and a common
positive comparison constant.

I checked the use of the previously reviewed ordinary proofs

* [D](../notes/CODEX_FACET__DIFFERENTIATING_STATIONARY_COMPARISONS.md)
  at `4439bb8c3c81aa030d67c035de2ef809c85af2526900e2c10143faa275637098`
  for the stationary derivative and rational functions,
* [F](../notes/CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md)
  at `e83eb97f23d2a58cc6971ec562f788efa37d1131790eb0b5f839c9888d0db23a`
  for the forcing argument and passage from bounded experiments,
  and
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for the independent-opponent levels, identification and uniform
  punishment.

## Graph test and stationary selection

Failure on a subset blocks deletion of its first member even
when the current remaining set is larger. Conversely the subset
test supplies a deletion at every step. If a single player is
outside all traps that player is marked everywhere for the
maximal choice of marked sets. Failure would give pure unmarked
actions keeping play inside the subset against every combination
of marked choices. Fixing also the other marked players would
then trap this player on the subset's level maximizers.

For fixed positive parameters, condition on the unmarked actions.
The marked players' independence and their floors give a common
positive probability of the specified combination taking play
to an earlier deleted state or a terminal. The least positive
pure transition probability bounds the conditional chance of
this transition. Following successive decreases yields a geometric
tail in blocks of $|S|$ stages. This covers history-dependent
policies satisfying just the marked floors and also covers an
empty marked set at a state. Fixed marked marginals are uniform
and have the required lower bounds.

The proper live inverse is rational. Differentiating its first-step
equation with one marginal varied produces (2), with actual
occupancy $F_s\ge\alpha_s>0$. Thus vanishing of the derivatives
toward pure actions for a fixed marginal gives equality of every
pure reply with its prescribed value. For the scalar case the
distribution of the final live state and profile is a probability
under every proper policy. Conditioning there gives
$U_i=b_i+c_i\Phi$, with $\Phi$ bounded and rational by the same
inverse. The identity holds before fixing any zero-coefficient
policies, so their derivatives vanish in the required directions.
The sign of each nonzero coefficient gives (3) with a common
$\lambda\le\min_{c_i\ne0}1/|c_i|$. Constant means allow all
marginals fixed.

At fixed parameters every candidate array is proper. Kakutani
applies to the product of free marginal domains with the input
continuation values frozen when maximizing. These linear
maximizations have nonempty convex compact values and closed
graph. At a fixed point the residual distribution in (4) is
supported on best actions since the free weight is positive.
Subtracting the prescribed mean proves (5). Selection uses only
the rational values and the finite optimality conditions, so it
is available semialgebraically even when $\Phi$ is not itself
semialgebraic.

## The limiting level bound

I checked whether an actual trap for a player could invalidate
this step. At a positive maximal gap, all replies against the
limiting opponents have successor-level mean at most the current
level. Equality forces maximal gap on every successor and then
the same highest level. The chosen set $A$ is consequently a
trap, so all of this player's pairs in it are unmarked.

At each positive parameter pair, a deviation maximizing expected
next $P_i$ up to exit from $A$ makes $P_i$ a submartingale and
the prescribed conditional terminal value $u_i$ a supermartingale.
This uses indifference even for fixed unmarked marginals. Such
a replacement leaves all marked floors intact until exit, so
the geometric argument ensures exit almost surely. Bounded
stopping followed by a limit yields (6). To exclude lower-level
states with the same gap, the finite list of limiting gaps allows
a fixed positive $\theta$ so small that $(1+\theta)P_i-u_i^0$
has exactly $A$ as its set of maximizers, including comparison
with terminals. Its positive-parameter version is still a
submartingale until exit. The resulting exit inequality contradicts
the strict limiting separation. This proves $u^0\ge P$ without
assuming a proper limiting array.

## Differentiation in two parameters

On an open regular cell with constant supports, each residual
velocity and each unrestricted free velocity is a sum of
differences of supported best actions. The tie condition makes
its contribution to the derivative of $\Phi$ zero by (2).
A free marked pair of the differentiated sign contributes the
additional vector $e_{s,i}-y_{s,i}$. Averaging the comparison
for best-minus-uniform action differences, using zero for ties,
gives the minus sign in (7). The factor $\rho_\sigma$ then
converts the right side to $\lambda F_s e^*_{s,i}$.
Local differentiable extension handles simplex faces. No sign
comparison is needed at an unmarked pair, and the derivative of
the other sign's residual creates no additional floor term.

A finite semialgebraic cell decomposition in each coordinate
order gives a common bound on the number of regular intervals
on almost every line in that direction. The exceptional fixed
coordinates capable of carrying lower-dimensional intervals
are finite. On one regular interval the integral of $G_\sigma$
against $d\rho_\sigma/\rho_\sigma$ is bounded by $2A_0/\lambda$
using (7) first on compact subintervals. Nonnegativity permits
exhaustion. Jumps of the selection at interval ends do not need
to cancel. The same estimate in the opposite coordinate order
gives the bound for the other sign. Each side of the square has
logarithmic length $n$, so averaging the sum gives
$4A_0B_0/(\lambda n)$ as an upper bound. Only the nonnegative
semialgebraic losses are integrated across the cells. Thus one
can choose actual deterministic parameters and a subsequence
with simultaneous vanishing losses and converging arrays and
values.

By the occupancy identity the sum of the two losses is the
$\alpha$-average of the nonnegative cumulative losses from
each start. Dividing by $\min_s\alpha_s$ bounds their maximum.
This verifies (8) even with divergent expected duration.

## Stopping under arbitrary replacements

The additional stop is checked before the next draw, using
only the public state and accumulated losses. Its prescribed
probability is at most $a_n/b_n$ by comparison with the
uninterrupted stationary play. Adding the deadline costs at
most $1/n$. Prescribed payments therefore converge to $u^0$
by boundedness. At any executed step even a pure unsupported
action gives expected increment of $u_i$ at most $e^*_{s,i}$.
Conditional linearity covers arbitrary history-dependent
behavioral choices. The sum of these upper bounds on executed
steps is at most $b_n$ pathwise. Replacing the final comparison
by the original level at failure adds at most $\|u-u^0\|_\infty$
once. This controls replies that avoid termination or visit
states with large losses unusually often.

L's identification bound is unconditional under each replacement
on the finite set of disjoint failure histories. Correct assignment
gives the cap at the successor level up to the punishment error
for long remaining horizons. At each accuracy the deterministic
prefix bound and short-tail threshold cost a vanishing fraction
of every sufficiently large horizon. Combining the strategies by
the observed start and taking the maximum of finitely many
thresholds gives the stated all-start conclusion.

## Examples

In the first game the level vector $(0,-1)$ applies at both live
states. Pass at the other player's controlled state and Wait
at one's own cap the opponent at the corresponding lower bound.
Cash gives each controller an equal-level terminal, excluding
a trap containing that controlled state. Wait traps the other
player there. Both singletons and the pair are live end components.
Repeating Cash and Pass after any number of Wait steps and
switching to the opposing Wait policy after Move handles any
delay before a deviation. Cash is insensitive to a change of
column. The controlling deviator can achieve only the original
own live reward by waiting or moving against this continuation.

In the second game the controller's Cash again excludes a trap
at that state. At the other state any positive chance of Cash
strictly benefits the noncontroller, and Move alone leads to
the controlled state. This eliminates the remaining singleton
candidate. Both limiting levels are unchanged.

As a check on the two signs, give the controllers respective
Cash probabilities $p,r$ and write $h=p+r-pr$. Then the
probabilities of terminal $R=1$ are $(1-p)r/h$ and $r/h$.
Each controller strictly prefers Move and the one-step loss
at either state is $pr/h$. Expected durations are $(2-p)/h$
and $(2-r)/h$. Equal rates yield the stated total loss
$1/(2-p)$, and refusing Cash at $s$ forces eventual $R=1$
against the stationary opponent. Taking $p/r\to0$ with both
rates vanishing instead makes both total losses vanish.
These calculations use only the actual action choices.
Duplicated labels in a fixed-menu realization remain observable.
The tests work directly with those labels and preserve two
distinct controller actions in the second example.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The limiting target at each state is fixed before accuracy.
One profile and threshold per accuracy cover every sufficiently
long horizon and every unilateral behavioral replacement.
