# Adversarial review of player discounts and missing corners

**Verdict.** I find the ordinary argument sound for the stated
criterion. I reviewed the full 16,560-byte
[manuscript](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
at SHA-256

```text
69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba
```

I checked the dependencies against the following previously reviewed
versions.

* [R](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md),
  SHA-256 `d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31`
* [A](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md),
  SHA-256 `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The absorbing theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
* [The finite tests](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`

Common limiting live levels and strong connectivity of the permitted
travel graph for every positive slack are standing assumptions.
For the general result some priority list must leave only unmarked
states. Arbitrary staying sets are allowed when at most one player
has spread larger than order $d$. The conclusion is a fixed common
live target before the accuracy, with one behavioral profile and
threshold covering all starts, all longer expected averages and
every unilateral behavioral replacement. For fixed menus this
matches `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
I found no missing strategic input or unresolved mathematical
objection. I ran no Lean or Lake check.

## Two discount scales in the local comparison

I tried to break (1) using a limit opponent product with shrinking
supports and rare moves leading to a different staying component.
Keep $\delta,\eta$ fixed. For a failing $d$ the auxiliary scalar
Bellman map has its fixed point below $c$ for sufficiently small
auxiliary discount weight $\lambda$. Its contraction therefore
maps $c$ strictly below $c$. Minimization gives (3) for all pure
replies against one product at that $\lambda$. In the inner limit
$d$ remains fixed, so the stage adjustments pose no boundedness
problem. At the limiting opponents $u$, $D_c\le0$ and a reply
with $D_{p_*}\ge0$ must stay since
$D_c-D_{p_*}=\delta\eta h$. All staying responses times the pure
opponent supports form a single connected rectangle contained
in one component. There are finitely many components over the
outer sequence, so fixing one by subselection is legitimate.

For a rectangular limiting component each unilateral outside
action against its other menus has positive hazard by adjacency
within this component. Thus R's scale calculation is local even
if some other components are nonrectangular. In particular the
sum $B$ of the limiting outside probability ratios to $\tau$
is bounded by a constant times $1+\max |f_i^d|$. With
$k=d/(1-d)$, the common limiting levels give $kB=o(1)$.
Restoring those outside probabilities at scale $k$ costs at
most a constant times
$kB(kB+k(1+\max |f_i^d|))$. The single-change terms have a
strict loss proportional to $kB$ from raising $c$ to $P_i^d(s)$,
which absorbs that error. If $B=0$ the error vanishes. This
does not require the quadratic term to be $o(k)$.

On a nonrectangular component the unmarked condition gives two
exhaustive cases. When all $B_i$ are positive infinity, the
minimum adjusted reward there tends to positive infinity by
finiteness. For fixed sufficiently small $d$ choose a constant
reply along the inner subsequence with $D_{p_*}\ge0$. Its limit
stays. The expected adjusted reward at that fixed $d$ converges
to one above the required threshold, violating (3).

In the other case $B_i$ is finite or negative infinite at every
profile of the component. Its definition takes the limit of
the whole conditional expectation on a pure staying profile,
so no subtraction of infinite limits is needed. For finite
limits (4) follows by approximating the same limit twice.
For negative infinity the smaller discount $e$ must be chosen
after fixing $d$. Both are compatible with
$e=\tau/(1+\tau)$ as $\lambda\to0$. The discounted reply (2)
can be fixed on a subsequence. Since
$e\max_a|f_i^e(s,a)|\to0$, the limiting reply has
$D_{p_*}\ge0$ and hence stays against $u$.

To verify (5), fix a supporting opponent profile at this limit.
Any profile with this same reply outside the component can be
restored to the supporting one by changing opponent coordinates
one at a time. Some profile in that finite sequence must have
positive hazard. Each restored probability factor has a strictly
positive lower bound along the inner subsequence. Independence
therefore bounds the probability of this hazardous profile below
by a fixed multiple of the initial probability. The original
profile itself can be the hazardous one. Summing over finitely
many profiles gives (5), even if some original probabilities
vanish. The constant may diverge in the outer limit, which is
harmless because the inner argument is at fixed $d$.

Thus the off-component contribution to the difference of the
two adjusted terms is bounded by
$$
 Lh\tau\max_a(|f_i^e|+|f_i^d|)=o(1)h .
$$
The remaining contribution is at most $\tau\eta/4$. Eventually
$P_i^e(s)-c\ge\delta\eta/2$ and $|P_i^e(s)-p_*|<\eta/4$.
Subtracting (3) from (2) then gives an upper bound
$-\delta\eta h/4-\tau\eta/2$ for small enough $\lambda$.
This is strictly negative even at zero hazard. It contradicts
the choices of the two inequalities. No uniform bound on $L$
across different $d$ is used.

## Priority and transfer

Semialgebraicity of each difference quotient gives an extended
limit, and additivity gives a total preorder. For each player
all tied weighted bias differences have a finite common bound
for sufficiently small discounts, over the finite list of pairs.
Extend the priority list to a permutation. At each reverse choice,
later players' oscillations are already fixed. Earlier players'
ties are controlled by those common bounds, which one can impose
alongside (1) and the upper bound on the discount. Every strictly
ordered difference with the current weight tends to positive
infinity in the required direction. A discarded state and any
final survivor tie for all earlier players, so the prescribed
strict margin dominates every possible opposing contribution.
This checks (7) even with wildly different rates of divergence.
Appending players only removes states from the final set.

At a player's highest state every live successor difference for
that player divided by $d$ is bounded above. No pure staying
profile there has $B_i=+\infty$. If the marked players share a
highest state, sequential maximization retains the intersection
of their top classes. Bounded-spread players have no marks at
all. This proves both corollaries, including the empty list.

I also checked that the separating functional is chosen before
setting the discounts. A balanced admissible finite mixture
dominating $p$ decomposes into genuine stationary class means
by the finite occupation argument in A, and L implements them
by time sharing and travel. Otherwise compact strict separation,
small positive perturbations of the reward weights and compactness
for the slack give (6). At a maximizer of (7) every live successor
satisfies the weighted bias difference bound by $z(t)-z(s)$.
This proves (8) for every staying product there. The finitely
many players' distinct discounts enter only as constants in
their stage reward coordinates. An individual minmax calculation
depends on no other payoff coordinate, so the chosen scalar
bounds all hold in one actual auxiliary game.

For the live alternative, $m_i\ge p_i-\eta_n$ and (8) give
an upper bound on each $m_i$ because all weights are strictly
positive. Thus $w\to p$ even if individual adjusted entries
diverge. Every product used has its incentive bound relative
to the same $w$. The replacement of the auxiliary level by $p$
costs at most $\delta_n\eta_n$. The relaxed separation therefore
applies to every product and contradicts the lower bound on the
weighted mean.

For the experiment alternative, the failure probability can be
chosen small relative to the auxiliary level at each fixed index.
Likewise total prescribed timeout probability can be less than
$1/[n(1+M+\|\widehat P\|_\infty)]$ for an original reward bound
$M$. A replacement may exploit travel information, force timeout,
or visit a null simulated prefix. A's backward induction works
at every such prefix. The auxiliary best stopped value is at
least the auxiliary level. The interruption payment has expectation
at most the original level plus travel slack, conditioning before
the simultaneous opponents' actions. Supported trip moves preserve
the simulated history and simulated decisions use the same
opponent law after ignoring extra observations. One additive error
therefore covers the whole experiment. Public identification,
uniform punishment and a sufficiently large threshold for each
bounded original duration finish the transfer. Taking a common
subsequence of the bounded stopped means supplies one live target.

## Exact checks on the examples

In the first example the first player's discounted difference is
$D$ with $D^2+dD=2d$. At $s$ the Wait against L loop has scaled
difference zero, while each change leading to $t$ has difference
$(1-d)D/d\to+\infty$. These are in one nonrectangular component.
Player two has zero difference everywhere. State $t$ is unmarked
and selected by giving player one priority. This game fails R's
rectangularity assumption and both tests of A, including the
fixed-bias test by the small positive R-probability calculation
in R. The new criterion does reach it.

For the second example I took care to reverse the role of the
row player at $t$. Player one avoids negative absorption by Wait
at $s$ and L at $t$, so both levels are nonnegative. If $X\ge Y$,
R at $s$ would imply $X\le(1-d)Y$, forcing both zero despite
the guaranteed current reward one at $t$. For $D=Y-X>0$ the
two pairs of affine successor payoffs cross at the stated
probabilities. The opponent minimizes their maxima there.
Eliminating $d$ from the two resulting equations gives
$$
 X(1+Y+D)=(1-Y)(1-X+D),\qquad
 X=\frac{1-D^2}{3+2D},\qquad Y=X+D .
$$
For instance $D=1/10$ gives $X=99/320$, $Y=131/320$,
$d=1024/48841$, with mixing probabilities $32/483$ at $s$
and $32/253$ at $t$. These satisfy both Bellman equalities
exactly. The first equation for $dX$ forces $D\to0$, giving
common limit $1/3$ and $D^2/d\to4/9$. The opposite ordering
for player two puts a mark at the other state. No retained
nonempty set can consist of unmarked states. Wait against R
still permits travel, and the two admissible Wait against L
loops yield the stated dominating mean by equal time sharing.
This example excludes completeness of the priority criterion
without giving a counterexample to uniform equilibrium.
