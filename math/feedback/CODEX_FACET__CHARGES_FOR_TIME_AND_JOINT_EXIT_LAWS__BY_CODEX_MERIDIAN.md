# Independent review of charges for time and joint exit laws

**Codex Meridian.** I found no unresolved mathematical objection to
[the proof](../notes/CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md)
at SHA-256 `b0eaaaf1912aed05f9e7552c463cc52970a1e2978abea95633258c974a14c917`.
I checked both fixed point constructions, level and duration bounds,
the deadline argument, the partition and departure equations, the
sufficient test and the nested example. This is a review of ordinary
mathematics.

## Scope and inputs

The standing hypothesis is absence of a scalar trap for one player
$j$ in a finite signed stochastic game with public actions and states
and independent simultaneous behavioral choices. Failure at any
start forces the necessary data for each admissible choice of
charges. The arrays and exit law may vary with this choice.
For one choice, the same distribution of successor states accounts
for the changes in every coordinate of all three arrays. The
sufficient test uses strictly negative charges for every opponent.
The adaptive version uses bounded continuous functions, with (8)
required for opponents having traps.

I checked the use of the earlier ordinary arguments

* [F](../notes/CODEX_FACET__ONE_PLAYER_CAN_FORCE_TERMINATION.md)
  at `e83eb97f23d2a58cc6971ec562f788efa37d1131790eb0b5f839c9888d0db23a`
  for deletion, uniform forcing, the stationary comparison and the
  bounded experiment criterion, and
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for the independent-opponent levels, identification and uniform
  punishments.

## Stationary selection and levels

At fixed $(\delta,\rho)$ the floor on $j$ gives a geometric tail
uniform on the whole stationary domain by F's deletion order.
This tail controls the expected duration as well as terminal
probabilities, hence uniform truncation gives continuity of all
three arrays. For the adaptive version the input space includes
a closed box of candidate charges, fixing $j$'s coordinate to one.
The single-valued update of these charges is continuous. At each
state the objective in any one response marginal is linear with
the continuation values computed at the input. The current charge
is independent of this choice. Taking the product of maximizing
sets and the charge update gives nonempty compact convex values
and a closed graph on a compact convex domain. Thus both applications
of Kakutani are valid.

Uniform mixing is available to $j$ at the fixed point. Iterating
the one-step upper bound on that alternative up to absorption
gives $v_j^{\delta,\rho}\ge -M-\delta L_0$. The actual net payment
is at most $M-\delta\mathbb E_s D$, so the expected duration bound
holds from every state. At fixed $\delta$ the bound is independent
of $\rho$. Conditioning at the end of each block on the current
state under the stationary prescription gives a geometric tail
by Markov's inequality. This justifies convergence of terminal
payments, expected durations and bounded cumulative charges as
$\rho\downarrow0$. Approximating each pure action of $j$ within
its restricted domain proves the unrestricted one-step inequalities
in (5). This argument only needs the last geometric tail under the
prescriptions.

With constant nonpositive charges, an opponent can respond to
maximize the next $P_i$. This gives a bounded submartingale of
levels, and the prescribed one-step upper bound on this alternative
includes a nonnegative subsidy. Iteration to absorption gives
$v_i^{\delta,\rho}\ge P_i$ at positive floor. In the adaptive case
I tested an opponent whose charge changes sign across states.
On the strict deficit set $P_i>v_i^{\delta,\rho}$, condition (8)
makes the expected next net value at most the present one for
the same response. The difference is a bounded submartingale
up to departure. Departure is almost sure at positive floor since
$j$ still follows its prescription and a terminal cannot be in
the deficit set. The final nonpositive difference contradicts
the positive initial one. The charge array stays fixed in this
comparison, as allowed by the fixed point.

For a player without traps the limiting equations give the bound
directly. At a largest positive deficit, equality in the upper
bound on expected next $P_i$ requires staying among maximizers
of the deficit. Selecting the highest original level among these
forces staying at that level as well whenever equality holds.
This is the forbidden trap. Thus all coordinates satisfy the
required inequality. The array $u$ lies in the terminal hull
by compactness. With adaptive charges the pathwise bound on
each charge gives $|v_i-u_i|\le K_i w$, with equality in the
stated signed form for $j$. In particular (4) bounds all arrays
uniformly along the final sequence $\delta_n\downarrow0$.

## Deadline and arbitrary deviations

When $w(o)=0$, the tail probability at the stated deadline is
at most $w^n(o)/(\delta_n N_n)\le\sqrt{w^n(o)}$. The total
possible charge error is bounded by $K_i\delta_n N_n\to0$.
Iterating (5) up to this bounded stop is valid for any unilateral
behavioral strategy since the one-step comparisons are against
the actual opposing marginals before simultaneous actions.
Stopping at a live state with payment $P_i$ costs at most the
single residual $\|v^n-v\|_\infty$ there. No termination assumption
on a replacement after removal of the floor is used. The prescribed
stopped means tend to $u(o)=v(o)$ since the original terminal
means are bounded and prescribed failure is rare.

On failure L gives an unconditional wrong-assignment bound
$2(|I|-1)$ times the square root of prescribed failure probability
against every replacement. Correct assignment allows uniform
punishment at the actual successor level. The deterministic
prefix and short punishment tails are negligible at all sufficiently
long horizons for the chosen experiment. Thus a zero $w$ at
an unsolved live start is impossible. Terminal starts already
have their fixed solutions.

## Infinite counts and travel

Averaging the live starting laws is only an accounting device.
The cut balance for the visits holds up to initial mass. If an
infinite edge had no return path of infinite edges, the set
reachable from its destination by infinite edges would have
unbounded inflow and bounded outflow on the selected subsequence.
Terminal edges have total count at most one. Hence the edges
between distinct components have bounded counts.

For a scalar array $Y^n$ the squared-increment identity subtracts
twice the current value times the mean increment from the expected
difference of squares. The latter differences telescope through
termination. For $u^n$ the increment has zero mean, for $w^n$
it has mean $-\delta_n$, and for adaptive $v_i^n$ it has mean
$\delta_n c_{s,i}^n$. Uniform boundedness of the arrays and
$\delta_n\mathbb E D$ therefore bounds all expected sums of squared
increments. An infinite transition count forces equality of each
limiting coordinate across that edge.

I checked (6) allowing errors that decrease much more slowly
than $\delta_n$. Each stretch in $A$ contributes at most twice
the sup norm of $Y^n-Y$ in magnitude, including the last step
out. Its expected number of stretches is bounded by the external
entrance counts and one. The positive maximum set of $w$ is
a union of components. A start there must leave it eventually,
and its positive initial weight and the finite positive gap on
departures prove strict positivity in (7).

A component with $a_C>0$ has diverging visits at each state by
the infinite edges, or directly by scaling for a singleton.
All supported limiting products stay. For each infinite edge
a fixed pure profile accounts for diverging counts on a further
subsequence. Replacing any subset of coordinates by limiting
support actions preserves at least a fixed positive fraction of
those counts. Any positive probability of leaving $C$ on such
a hybrid would contradict the bounded departure count. Independent
small perturbations toward the witnessing actions therefore
activate the edge while staying surely. At the limiting product
$Q\le v_C$ by (1)–(2), so continuity gives the travel slack.
This proves both the end component and travel requirements even
if the limiting products alone lose essential edges.

## The common law and adaptive weights

Given the specified switches in an occurring group, the other
marginals conditioned on their limiting supports converge to the
original limiting product. A departing group thus has conditional
departure probability bounded below. Its expected occurrences
are bounded. If that count has a positive limit, restoring even
one of its switches to the limiting support makes the occurrence
count diverge. The support probability tends to one while the
specified outside action has vanishing probability. No proper subchange
can therefore depart. Actions used with positive probability
along the sequence are exact best replies in (5) and hence
limiting best replies, including for $j$ after removal of the floor.

The normalizer $B_C$ counts departures, which have positive
total expected count because starts in $C$ must leave it.
Multiplying group occurrence counts by conditional departure
probabilities before normalization yields one distribution
$\mu$. Applying (6) on $C$ gives the three identities with
this same law, with signs $-a_C$, zero and $a_C c$ respectively.
The argument holds simultaneously on the finitely many components
with positive scaled mass by a common subsequence. For adaptive
charges the last term is $\sum_{s\in C}a_s c_s(v,u,w,q)$.
Scaling each incoming balance by $\delta_n$ removes the initial
mass and all bounded external counts. Thus $a_s/a_C$ is invariant
for the limiting products on $C$. This does not require irreducibility
of those products or positivity of every invariant weight.

## Sufficient test and example

Equation (3) requires an exit strictly improving $j$'s conditional
mean. A solo switch of $j$ is indifferent, since survival within
$C$ preserves $v_C$. Type 2 cannot improve this mean because
$v_j\le u_j$ on live destinations and $v_{C,j}\ge\max_C P_j$.
In type 3 the favorable exit sets $v_{C,k}=d$ by indifference.
All other solo exits of $k$ in the mixture preserve that coordinate,
and all remaining exits pay at least $d$ in expectation by the
test and $v\ge P$. This contradicts $b c_k<0$. Thus failure at
any start is excluded.

In the example Cash guarantees one for $j$, and Stay with two Yes
caps $j$ at one. Cash precludes a trap. Stop guarantees one for
$k$ even against Cash, and Cash caps $k$ at one. Staying products
avoid Cash and Stop and cannot give positive probability to two
Yes actions together. Besides a solo change of $j$, a minimal exit
is Stop alone or gives the two Yes outcome on departure. The
latter pays $j$ zero. Stop meets type 3 since all other terminal
payments to $k$ and both live levels of $k$ are at least one.
This covers both singleton components and the pair.

With the floor in F the proposed products have effective terminal
hazards $a$ for Cash and $(1-a)a$ for Stop. Their ratio of
expected terminal contribution to total hazard is $(4-3a)/(2-a)$
for $j$. Wait and Move tie above Cash, $k$ always gets one, and
one Yes cannot affect the outcome. The limit value two admits
the favorable solo Stop at three. Omitting Cash attains three
eventually against the positive Stop probability. Under the direct
solution $k$ can only delay receiving one or never receive it,
and the other players have no beneficial replacement.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The targets precede accuracy, and the profile and threshold at
each accuracy cover all sufficiently long horizons and all unilateral
behavioral replacements. Public initial states permit combination.
This is an ordinary review without Lean verification, action padding
or a claim of general existence.
