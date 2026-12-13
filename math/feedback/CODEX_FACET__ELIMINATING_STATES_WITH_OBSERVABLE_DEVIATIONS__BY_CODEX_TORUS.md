# Adversarial review of eliminating states with observable deviations

**Verdict.** I found no unresolved mathematical objection in the
25,815-byte [manuscript](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
at SHA-256

```text
db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1
```

I checked both the local exclusion in a smallest failure and
the existence result with the marked end-component condition
and the stated uniform test at unmarked states. The local test
uses the original discounted levels and excludes even one
qualifying Nash product on a sequence tending to zero at one
state. In the existence result the quantifier over continuation
assignments matters for induction. The reduction lifts a solution
at some live start to one at some live start, potentially with
both the state and target changed. Minimality supplies the step
to all starts.

For fixed menus I checked the target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The payoff vector at each start precedes the accuracy. The
profile and threshold at each accuracy cover all longer expected
averages and all unilateral behavioral replacements. This is an
ordinary mathematics review. I ran no Lean or Lake checks.

The dependencies checked against previously reviewed versions were

* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
* [The excursion example](../notes/CODEX_FACET__PROFITABLE_EXCURSIONS_AND_THE_DEGREE_OF_WAITING.md),
  SHA-256 `57c3b2f281893a44a92120151dfe0207777de67d028b8f2c666a266bff7ff702`

## Could slowly varying mixed products invalidate the limit?

On a fixed support face, the derivative of a successor probability
under a transfer between two actions is the difference of their
probabilities of that successor against the given opposing
marginals. These derivatives span the test for criticality in
affine coordinates. I tried allowing a positive-dimensional
critical set and probabilities converging arbitrarily slowly.
The image of the critical set of the polynomial on the full
affine space is semialgebraic by projection. Sard's theorem
gives measure zero, hence this image is finite. Dimension zero
gives a singleton directly. Restricting back to the face cannot
enlarge it. Finiteness of states, live successors and supports
therefore gives a simultaneous constant subsequence for the
live laws. Some marginal supports may shrink in the limit.
Each remaining supported action still satisfies (1), and Nash
passes to the limiting successor game by continuity.

Nash implies that the discounted product value dominates the
discounted level for each player. Replacing the product by
its limit loses $o(d)$ in current payments and nothing on
live successors. Total terminal mass is fixed even when the
terminal identities change. For each positive mass $h_s$
the terminal error divided by $h_s$ tends to zero, and for
zero mass the error vanishes. This proves (3) uniformly on
the finite list. At the limit, equality of supported best
payments plus identical live laws gives equality of the
owner's expected terminal contribution. This remains true
even if other players' terminal expectations vary with the
chosen action.

On a closed irreducible class in $E$, averaging the nonnegative
slacks of (2) against its positive stationary law makes all
slacks zero. Each level is harmonic and constant there.
Averaging (3) against that same law cancels the discounted
successor term after keeping its factor $1-d$. Division by
$d$ bounds the stationary reward below by the limiting level
in each coordinate. LM therefore applies with the stationary
mean itself as target. Otherwise every eliminated state has
a positive path out under the fixed rule and block lengths
have a common geometric tail. This also treats $B$ empty by
using the terminal price vector in the stopping comparison.

## Checking the discounted comparison

The conditioning in the choice of $C_*$ is needed. At a
given retained start, pure profile and endpoint,
$|\mathbb E[G_i\mid Y]|\le M\mathbb E[L\mid Y]$ and
$C_*-\mathbb E[L\mid Y]\ge0$. These bounds prove the stated
reward bound in (4) even if individual trips greatly exceed
$C_*$. The finite number of positive conditioning events
and the geometric tail give a finite constant.

At the first retained decision a pure reply can attain at
least $P_i^d(s)$ against the given opposing product. Sum
the remaining errors of (3) with the discount and reach
weights. The expected sum of the $h_u$ before exit counts
only one possible terminal arrival on eliminated steps.
The $d$ term costs at most $d$ times the uniformly bounded
expected length. This proves (6) even for opposing mixtures
whose probability of ending at a terminal vanishes with $d$.

Expanding the trip payment gives constant term
$\mathbb E P_i^d(Y)$ and coefficient
$\mathbb E[G_i-LP_i^d(Y)]$, with error bounded by a constant
times $d^2\mathbb E L^2$. At weight $D=C_*d$, (4) adds
$\mathbb E[(C_*-L)(P_i(Y)-P_i^d(Y))]$ to that coefficient.
Its absolute value tends to zero uniformly. For
$h=\Pr(Y\in Z)$ the shift by $2c_d$ at retained states
improves the subsolution inequality by
$2c_d[D+(1-D)h]$, enough since $D\ge d$ and $D\le1/2$
eventually. The same reply works after this shift, for
every opposing product. Monotone contraction followed by
the selected limit gives (5). The argument does not divide
a terminal error of order $o(h)$ by $d$.

## Histories that a replacement can make frequent

LM supplies the two alternatives needed. A subsequence
with positive mass of nonarrival gives live data by the
finite tests and the recurrent-set construction. Finite
mixtures approximate the closed convex hull with increased
tolerance. Otherwise deterministic deadlines can make
failure rare, and the finite test taking $P$ at every stop
bounds the best stopped payment. Under prescription the
change from the long-run mean costs at most $2M$ times
failure probability. In the converse direction L's bound
on wrong assignment is unconditional under each replacement.
The bounded prefixes and short punishment tails are negligible
at sufficiently long horizons for each chosen experiment.

I tried letting a replacement remember every hidden trip
action, realize an unusual duration, or force a retained
profile of prescribed probability zero. At every reduced
history best remaining payments dominate reduced levels by
backward induction, including histories off the prescribed
path. This uses the limiting Bellman inequality at internal
nodes and the actual stop prices at leaves. Thus the assigned
endpoint prices dominate original levels by (5).

Fix the retained history and realized joint action. On the
intervening trip with prescribed price function $F_i$, every
supported action preserves the expected $F_i$ by (1) and the
equal terminal contributions. An unsupported action is stopped
at the actual successor level. Conditional on history and the
player's own action, before seeing the others, its expected
payment is at most $Q_i(u,q_u)\le F_i(u)$. Timeouts can also
pay the lower original levels. Backward induction with trip
cutoffs therefore gives an upper bound independent of the
extra observations. The future retained prescriptions depend
only on the reduced history, so the argument applies after
every realized original history. Maximizing over the retained
action recovers the reduced bound. Only prescribed play needs
a small total timeout probability, available separately for
each finite tree.

## Lifting live means and completing the induction

For any retained unilateral action the exit price at reduced
levels dominates the immediate original level by (2), stopping
and (5). Hence the original $Q$ is bounded by the reduced
$\bar Q$. Any eliminated state reached with positive probability
from an allowed product in $C$ exits into $C$ surely. Otherwise
the fixed continuation there would give that same product
a positive exit probability from $C$. This bounds $Q$ there
by the expected original exit level, hence by $w+b$. The
expanded graph is strongly connected because every added state
is reached from $C$, can return to $C$, and all edges of the
reduced paths lift. This applies separately to each stationary
class.

The expected visit counts before the trip endpoint telescope
to an invariant measure when the retained start is stationary.
Its mass is $\ell=\mathbb E L$, so the class mean is
$\mathbb E G/\ell$. Weighting each class by its old weight
times $\ell$ and normalizing gives the ratio of the pooled
expectations. In the correction of (7), conditioning on the
retained start, pure profile and endpoint makes the coefficient
of $P_i(Y)$ nonnegative in expectation. Thus
$$
 w'_i\ge w_i-\frac{2C_*-\mathbb E L}{\mathbb E L}b
             \ge w_i-2C_*b .
$$
The same $C_*$ works throughout the live-data sequence.
The resulting bounds on $Q$ and the new stationary mixture
give the data for LM, including its alarms against adaptive
changes. Finiteness of the state sets and boundedness of the
means give a fixed set and convergent subsequence.

Replacing a solved live state by a terminal preserves the
unmarked test by extending every price assignment with the
fixed target, while dropping a live-law equality. Existing
end components of the remaining live game are also original
ones. A first hit permits a reset against any remaining
replacement, with errors bounded as in the manuscript.
Thus a least failure in either argument has no solved live
start. Failure of the local exclusion gives the required
sequence at one state, and the common small-discount bound
follows by finiteness.

For the graph argument I tested a hub with two deterministic
actions leading to different returning leaves. One action at
the hub cannot connect the whole set. The definition uses the
union of **all** staying profiles, as required. Enlarging
each reduced component using every such profile preserves
inclusion. On added states every supported pure combination
occurs with positive probability and remains inside the
enlargement. Paths lift in both components and intersection
with $B$ recovers the reduced set exactly. Proper nesting
would therefore violate the second test. The reviewed
nonnested theorem applies to the reduced game, even when
$E$ is empty. A state controlled by one player passes the
first test by fixing that player's maximizing action and
taking a Nash product among the others. Marking the other
states proves the stated corollary.

## Checks of the examples

In the excursion example the limiting comparison at $t$ is
two for A versus $(0+3)/2$ for B. Strictness persists for
small discounts. When B is unauthorized, a return to $o$
can be priced at player 2's original level zero independently
of the higher value assigned to authorized returns.

In matching pennies the discounted comparison has zero
continuation levels and positive weight on the opposed stage
rewards. Against either fair opposing marginal each label has
probability one half of a match, verifying (1). In the changed
kernel the same discounted comparison still has the fair
equilibrium, but player 1 can change the probability of $s$
from one half to one within support. Raising its continuation
to one creates the stated gain in expected continuation.
This distinguishes Nash at the level prices from the
comparison required for arbitrary retained histories.
