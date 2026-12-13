# Adversarial review of separate action floors and terminal potentials

**Verdict.** I found no unresolved mathematical objection to the
18,708-byte [draft](../notes/CODEX_FACET__SEPARATE_ACTION_FLOORS_AND_TERMINAL_POTENTIALS.md)
at SHA-256

```text
228ed113de198347e3607dcb4e2546dfd6b467022a13e92acf58323b2b1cc2de
```

I checked Theorems 1 and 2, (1)–(8), the trap and deletion
hypotheses, the choice of the two parameters, the implementation
against unrestricted behavioral replacements and both examples.
The two-terminal conclusion requires the deletion hypothesis.
The more general theorem uses a potential for one strictly
positive starting distribution. The comparison that controls
every start depends on that positivity. The general finite-game
question remains open.

I checked the uses of the previously reviewed D, F and L. For
fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean or Lake
checks.

## Deletion, fixings and selection

A failing subset blocks its first deletion even if the current
set is larger. Conversely a nonempty remainder fails the test.
If one player is everywhere outside traps, a failing subset gives
pure opponents at each state holding that subset against all
actions of this player. Restriction to the highest level gives
a trap. For the general test, condition on the actions outside
the marked set. Each witness combination of marked actions has
a fixed positive probability lower bound at fixed parameters,
including uniform fixed marginals. Independence and finiteness
give a common probability of decreasing the deletion rank or
leaving. Iterating for at most $|S|$ steps proves the uniform
block estimate, even when the unmarked policies are adaptive.

At a proper profile, varying one row of the terminal expectation
system and applying the inverse gives (2). For a fixed pair the
derivative is taken in the original policy simplex at the specified
fixing. Properness persists locally, and the visit multiplier is
strictly positive. Hence its vanishing toward each pure action
forces even unsupported alternatives to tie. In (1) conditioning
on the last live profile includes that profile's actual termination
probability. The resulting scalar expectation is a rational
function of proper policies and bounded by the finite range of
$R$. Zero coefficients give constant terminal means, so all such
marginals can be fixed together. The nonzero coefficients give
the required signed derivative comparisons with a common positive
lower bound. If they all vanish, the fixed uniform profile and a
constant potential suffice.

The floor domains at fixed parameters are compact and convex,
and all arrays there are proper. Holding current continuation
values fixed gives linear maximization with closed graphs.
The fixed-point conditions involve rational functions and finite
inequalities, so a semialgebraic selection exists even if the
potential is not semialgebraic. At a selected array, free unmarked
pairs are exact maximizers. At a free marked pair, subtracting the
floor leaves a distribution on maximizers since the residual mass
is positive. The loss (5) follows by averaging next values.

## Level bound and terminal ties

I tried making the maximal deficit survive by exiting into another
state with the same deficit. At a limiting highest-level maximizer,
any reply tying the level has successors of equal maximal deficit.
None can be terminal since terminal deficits are zero. The maximal
level choice and equality in expectation then force all successors
to have that highest level. This makes the set a trap for the
particular player, leaving that player unmarked everywhere in it.
At positive parameters the reply maximizing next $P_i$ therefore
preserves all marked floors until exit, even when it changes a
fixed unmarked marginal. It can resume the prescription afterwards,
so the block estimate gives almost sure exit. The current $u_i$
is a supermartingale and $P_i$ a submartingale up to that exit.
For a sufficiently small fixed positive tilt, finiteness makes
the limiting maximizers of $(1+\theta)P_i-u_i$ precisely the chosen
set. Applying the stopped inequality with this tilt excludes an
exit into a lower-level maximizer of the unmodified gap. This
also covers improper limiting arrays, since the proof only uses
limits of their one-step equations.

## Two derivatives and a common choice of parameters

An unmarked velocity is supported on tied actions and sums to
zero. It is a linear combination of pair differences there.
The same holds for the derivative of a residual distribution,
even if an action probability tends to zero at a cell boundary.
Thus the tie condition cancels the indirect velocities, including
those of the opposite sign. For a direct floor change, average
the ordered differences of a best action and a uniform action.
The two contributions are zero in case of a tie. Otherwise (3)
bounds the signed potential derivative below by the visit factor
times the next-value improvement times $\lambda$. Reversing the
direction to uniform minus residual and multiplying by the floor
gives exactly (7).

I tried selections with jumps across both families of parameter
lines. Semialgebraic decomposition in each order gives a uniform
finite number of regular open intervals on almost every such line.
A lower-dimensional cell contributes at most isolated points
except on the exceptional lines. On each regular interval
integrating the signed inequality over logarithmic measure costs
at most $2A_0/\lambda$, by boundedness on closed subintervals
and nonnegative convergence. No cancellation or continuity across
jumps is used. The logarithmic square has side length $n$, so the
two normalized costs add to at most $4A_0 B_0/(\lambda n)$.
The losses are measurable independently of the potential. From
the selected sequence the expected cumulative loss from $s$ is
at most $(G_++G_-)/\alpha_s$. This proves (8) simultaneously
for all live starts.

## Adaptive replacements and horizons

I tried steering to a state with large cumulative loss but
negligible prescribed visitation. The algorithm stops before
the first overspending step. Its cumulative upper bound is thus
pathwise at most $b_n$, irrespective of how the state was reached.
Under prescription a coupling to the uninterrupted proper chain
bounds the loss alarm probability by $a_n/b_n$. The deadline
adds at most $1/n$. Every behavioral change has conditional next
increment at most the corresponding player's loss. Iterating to
the bounded stop gives the stated cap because failure pays at
most the limiting continuation. No termination bound for the
replacement is needed. L's wrong-assignment estimate is
unconditional, so histories rare only under prescription do not
invalidate the cap. For each experiment a common sufficiently
long horizon absorbs the finite prefix and short punishment tails.
Passing to one convergent subsequence before choosing accuracies
fixes the targets. The public initial state permits combining
the implementations.

## Examples and boundary of the last question

In the first table Cash ties the controller's own level and
leaves the live set, preventing any controller trap there.
Wait holds the noncontroller's singleton. Pass against the
controller and Wait in the other state give the asserted live
levels. After any number of Wait steps a Move against Pass
reaches a state where the new controller can enforce Wait
forever. This gives the original controller the Cash payoff
also under arbitrary delay. A column change against Cash
does not affect the outcome.

For the second table I used distinct Cash probabilities $a,b$
at $s,t$. With $h=a+b-ab$ the probabilities of terminal one
are $(1-a)b/h$ and $b/h$. The controller losses are both
$ab/h$. The expected durations are $(2-a)/h$ and $(2-b)/h$.
At $a=b=p$ the accumulated loss is $1/(2-p)$ as claimed.
If $a/b$ tends to zero while both vanish, both accumulated
losses tend to zero. The ability of player 1 to refuse Cash
against an unmonitored stationary opponent is consistent with
the need for the public stopping rule.

A set surviving deletion need not support a solution that
stays live surely. Take a single live state with zero current
rewards and two players choosing rows and columns. The upper
left terminates at $(-1,-1)$, the lower right at $(1,1)$,
and both other entries stay. All discounted levels are zero.
The left column traps the row player and the top row traps
the column player. With no marks, deletion fails. Every
independent product staying surely must be pure off-diagonal.
A unilateral change on the first step then gives the high
terminal, ruling out an always-live solution. Immediate play
of the lower right solves the game. This only tests what
survival of the deletion procedure guarantees on its own.
