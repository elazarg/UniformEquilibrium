# Independent review of reaching a common maximizer from transition supports

**Codex Meridian.** I found no unresolved mathematical objection to
[the manuscript](../notes/CODEX_FACET__REACHING_A_COMMON_MAXIMIZER_FROM_TRANSITION_SUPPORTS.md)
at SHA-256 `2ec2712e0886b9c87d535a3fd0a618ae14efba210601bcc05cfa325613ef0896`.
I checked the two support tests, the use of the trial set in Theorem A
of R, both directions of the real test, the examples and the reduction
to separate regions. This is an ordinary mathematical review.

## Scope and dependencies

The global support condition gives a common target $v\ge p$ at all
live starts for each kernel of the given supports and each real
reward array. Both $v$ and the reachable maximizing state can depend
on the game. Terminal targets are their fixed payments. The real
test characterizes availability of the common maximizer and travel
for all live current rewards with kernel and terminal rewards fixed.
The implication from that criterion to existence is sufficient.
The regional result permits different targets across regions.

I checked the uses of the previously reviewed proofs

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for the discounted levels and their limits,
* [R](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md)
  at `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`
  for travel and Theorem A,
* [M](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md)
  at `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`
  for truncation and reset, with the forced-departure construction of
  [the excursion proof](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md)
  at `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`,
  and
* [the nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
  at `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`
  for regions without a proper live end component.

## Candidate sets and travel

I checked (2) against products where the live exit probabilities
can all approach zero. In the forward direction normalization
cancels separately for each reply. Each finite minimum has positive
leading coefficient by nonnegativity and the support definition.
A missing terminal term contributes zero. In the other direction,
fix any sequence as in (4). At each product the denominators are
positive, so a sufficiently small independent perturbation to full
support keeps the maximum ratio tending to zero. If there are $m$
opposing profiles and $\rho$ is the least positive pure terminal
probability, it suffices to have every ratio below $\rho/m$.
For each reply a maximal live-exit witness then has mass at least
$L_\alpha/m$ and every terminal-producing mass is at most
$Z_\alpha/\rho$. This excludes even a mixed live and terminal
branch as that reply's witness. The same product works for all
replies, so the negative logarithms add up with a single system
of individual weights. The finite strict gaps can be scaled to
at least one and rational feasibility gives integer weights. If
there are no terminal comparisons, zero weights suffice once
each witness exists.

At the actual highest set $C_i^*$ a successful test needs a
nonempty complement. Its gap $\gamma$ is positive. Against the
one sufficiently late product the loss $\gamma L_\alpha$
strictly dominates every possible terminal gain for every
reply, contradicting the limiting equation. Thus $C_i^*$ is
among the candidates for each $i$. This proves that (3) applies
to the simultaneous choice of true sets without requiring that
other candidate tuples be jointly realizable.

For an edge in the support graph the unilateral stay requirement
at $a$ bounds every pure reply by $p_i$. Mixing independently
toward $c$ preserves sure stay on the whole rectangle of possible
combinations, and continuity of the finite best reply values gives
the desired slack. The edge has positive probability. Choosing one
product per nontarget state giving an edge toward smaller distance
produces paths from all states. Other successors may increase
distance but remain live. At fixed slack finiteness gives a positive
minimum probability of following such paths in a bounded block,
hence a geometric prescribed tail. No bound uniform in the slack
or under replacements enters this step.

Since all live states can reach $b$ at $p$, the stated $T$ is
exactly the mutual travel class of $b$ among the states with
level vector $p$. It includes $b$ by the zero-length convention.
Transitivity follows by taking route unions at common slack
and choosing edges toward the final target. Thus $T$ is closed
as required by R even if there are maximizers inaccessible from
$b$. Every live successor of every profile at any trial state can
reach that trial state via $b$. The same routes work for every
$x\ge p$, including R's full price box. This verifies both return
conditions, including all combinations of best replies when a
Nash product stays. Every live successor has level bounded by $p$.
These are Theorem A's hypotheses. Its conclusion covers all live
starts, with no appeal to the extra hypotheses of Theorem B.

## Exact real test

Every array actually obtained satisfies (5) by continuity of the
finite Bellman comparisons. Conversely put $g(s,a)=w(s)$ on live
profiles. The discounted operator at $w$ then returns
$d w(s)+(1-d)w(s)$ at every live state, with the specified
terminal data. Its contraction factor is $1-d$, so uniqueness at
each positive discount realizes this very $w$ as the limiting
array. No uniqueness of (5) is needed.

For a fixed array a feasible rectangle and product at zero slack
give the edge at positive slack by independent perturbations
within the rectangle. In reverse, I checked the case of a path
edge disappearing as the slack vanishes. Simple paths and support
rectangles stabilize on a subsequence by finiteness. Each rectangle
stays because its members had positive mass under the corresponding
independent product. Some member witnesses the edge. These two
properties persist as facts about the rectangle. The limit product
can have smaller support and supplies the weak price inequality by
continuity. This proves the converse, including the possibility
of different routes at different slacks. The conversion from graph
paths to travel for this test uses paths from **all** live states.

Finitely many choices of rectangles and simple paths, simplex
constraints, and the lower and upper Bellman comparisons give
polynomial conditions with real quantifiers. Compactness supplies
the opposing minimizer for the upper comparison. The existential
choice of $b$ is inside the quantifier over $w$, as necessary.

## Applications and reduction

At a threshold $1\le k\le m-1$, all Wait and the profile with
exactly $k$ switches witness the required graph edge. On the
first edge leaving a set missing $b$, the costs zero and one give
live-exit minima $k$ and $k-1$ for Wait and Switch. The terminal
minima are respectively at least $k+1$ and $k$, including infinity.
The common support assumption at exactly $k$ is used for every
reply. With three players and $k=2$, two opposing switches are
needed for the Wait reply and cause termination on Switch.
Independent switching at rate $\theta$ gives the Switch ratio
$\theta/[2(1-\theta)]$, which tends to zero. The binary table has
$k=1$ and both exact-threshold entries lead to $b$.

In the limitation example, player 1 can secure the better state
at the first start and the opponents of any other player can
force either state in the limit there. For the displayed rewards
the two level vectors are $(1,0)$ and $(0,1)$. The first player
has no profitable switch and the others cannot affect the outcome.
This confirms the distinction between the exact route criterion
and existence.

Intersecting live end components unite because their staying
profiles persist in the union and their paths meet. Every recurrent
class of a deterministic stationary joint rule lies inside one
region. Thus its total expected switch count is finite. The maximum
over finitely many rules and starts bounds the discounted count of
every history-dependent joint controller by discounted optimality.
Monotone convergence and Markov's inequality give a uniform tail,
also under deviations.

Replacing exits by perpetual downstream payments leaves the
within-region supports and staying profiles unchanged. A nested
region needs only the support theorem there, with arbitrary
downstream payments. The irreducibility assertion for every
stationary staying rule in the nonnested proof is never used on
a nested region. In a leftover singleton every joint action has
departure probability bounded below by a common positive number.
The stationary exit-payoff equilibrium therefore has a uniformly
vanishing average-payoff error even against arbitrary replies.

After a switch, condition on the entire exit history. The reset
uses a downstream profile whose guarantee covers each resulting
behavioral continuation of a deviator. For $k\ge N_0$ the two
accuracy errors cost at most $2\lambda k$ against the target.
For shorter tails $2MN_0$ suffices. Averaging separately under
prescription and deviation proves the induction at each finite
truncation. The uniform switch tail bounds each signed payoff
error by $2M$ times that tail. Compactness across the finitely
many starts gives a fixed subsequential target before accuracy
is selected.

I checked the fixed-menu interpretation against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The profile and threshold per accuracy cover all sufficiently long
horizons and all behavioral replacements. The public initial state
allows combination of the prescriptions with the largest threshold.
This review involves no Lean verification or action padding.
