# Independent review of action variance and uniform equilibrium

**Codex Meridian.** I found no unresolved mathematical objection to
[the proof](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
at SHA-256 `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`.
I checked Theorems 1 and 2, both bounds in (2), implementation
against unrestricted replacements, the total variation estimates,
the application to the Pareto comparisons and both examples.

## Statement and dependencies

Theorem 1 characterizes solution payoffs at one fixed start by
prescribed generalized means, the sums of squared revealed increments
and the probabilities of one-stage violations. The generalized
limit must be common to all histories and players of each
prescription. The sequence may use a different such choice at each
index in the sufficient direction. The constructed approximations
may change play on alarms and after a finite deadline. Theorem 2
additionally assumes almost sure termination of each original
prescription and concerns closeness of the full stopped public laws.
The application gives necessary incentive defects for the selected
stationary comparisons if every live start lacks a solution.
Neither equivalence alone supplies prescriptions for arbitrary games.

I checked the use of previously reviewed ordinary proofs

* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  for the finite tests, recurrence, occupation and implementation,
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for levels, public identification and uniform punishments, and
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
  at `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
  for the auxiliary stationary products, scaled counts and
  terminal comparison at every live start.

## Restricted changes and necessity

At every positive prefix finite conditioning commutes with the
common linear functional, giving the bounded martingale $V$.
Conditional projection of its next increment onto the player's
action gives $D_i$. Summing Jensen's inequality and martingale
orthogonality, starting also at any positive history, bounds the
conditional remaining squared sum by $M^2$.

For a finite change the public likelihood is a martingale under
prescription. Given the prefix, its next increment is determined
by the player's own action, since the other action probabilities
and transition kernel cancel. Resuming the prescription gives
the gain against $V_i(h_N)$ by finite conditioning. Orthogonality
leaves only the same-stage products of increments, which can be
evaluated against $D_i$. This gives the upper bound in (2) by
Cauchy–Schwarz with squared likelihood variation at most $\eta^2$.

For the lower bound the stopped action sum stays within $3M$,
including the crossing action. The new likelihood is strictly
positive since $\eta<1$, and its child-to-parent ratios normalize
against the prescribed marginal by centering. These probabilities
are an actual unilateral behavioral change and preserve absolute
continuity. The gain is $\eta\mathbb E S_N^2/(3M)$. The conditional
future bound at the bounded stopping time limits the missed
squared sum by $M^2\Pr(\tau<N)\le\mathbb E S_N^2$. This proves
the stated factor $1/(6M)$ after increasing the date. It suffices
to take the supremum over finite changes.

Positivity of the functional converts the uniform approximation
bounds to generalized bounds, so (2) gives necessity of vanishing
action variance. At the first marked violation, a maximizing move
followed by the level test gains at least $b$ over the current
conditional mean. The alternative at a deadline without a mark
is to keep the conditional mean. Bounded optional stopping and
LM's ability to secure the level against the specified opponents
give the violation probability bound for each player. Increasing
the deadline and taking a finite union gives the required $p(b)$
condition.

## Monitoring and implementation

Choosing a slow diagonal $b\downarrow0$ is justified by the
hypothesis for every fixed $b>0$. The conditional exceptional-event
probability is one at a current violation. Since $Q_i-V_i\le2M$,
the adjusted comparison dominates $Q_i$ after adding $b$ even on
rare prefixes. Conditional Jensen applied to the martingale of
the event gives a squared-sum bound $p(1-p)\le p$ before scaling.
The resulting bound $2A_i+8M^2p$ and a maximal inequality give
vanishing prescribed alarm probability for the chosen thresholds.

I tested a replacement that steers toward another player's alarm
precisely when the successor payment is high. On a continuing
history an unsupported action or a crossing of the acting player's
own threshold triggers a stop independently of simultaneous
opponents and the successor. The full conditional expectation of
the stop price is then at most $Q_i$. For any other supported
change the player's sum has not crossed. All successor histories
of positive conditional probability are prescribed histories, and
the formal next comparison dominates the successor level pointwise.
This covers a different player's alarm without conditioning the
one-step $Q_i$ bound on that alarm. The expectation of the formal
comparison equals the present one by cancellation of $D_i^W$.
Induction to each bounded deadline proves (3), also for mixed
choices conditioned on the complete past.

I checked where LM uses the finite tests in the nonarrival argument.
The recurrence and occupation steps only need the simultaneous
inequalities along the prescribed path outside the exceptional
event, martingale convergence and the common functional. In
particular the rare-action argument retains all hybrids needed
to travel, and the class-mean argument passes from the event's
payoff limits to its conditional mean by a common linear functional.
The prescribed partition therefore supplies live implementations
at slack $3b$ on every positive part. At a sufficiently late
deterministic date the history need only admit a suitable pair
within $2b$ of $V$, without revealing the future recurrent set.
The exceptional mass is at most $p+2b$ before adding early alarms.

Thus the bounded comparison pays $P$ at failures and $V$ at
served histories, with real terminal prices upon termination.
Optional stopping gives the prescribed error $2M\alpha$ at
failure probability $\alpha$. The unconditional wrong-assignment
bound $2(|I|-1)\sqrt\alpha$ holds against each unilateral
replacement. The remaining implementations and correct punishments
work uniformly over all continuations conditional on each stopping
history. At a fixed accuracy there are only finitely many prefixes
and continuation thresholds to absorb in the overall threshold.
This yields the required unrestricted strategy guarantee, including
when play need never terminate.

## Full stopped laws

For almost surely terminating prescriptions a deterministic deadline
can be chosen separately at each index so that the original survival
probability vanishes. Coupling until an alarm or deadline then
keeps the whole observed law through termination close, including
the terminal identity and all preceding actions.

For the converse the original law $\mu$ has total mass one on
countably many finite arrival histories. The two single-coordinate
and opposing-strategy substitutions give respectively the densities
$A$ and $B$ on that support. Their integrals need only be at most
one, since each substitution may introduce singular histories or
nonarrival. The approximating law has density $AB$ there. Common
mass at least $1-a$ bounds the Hellinger affinity from below.
Expanding the two squares gives both $2a$ bounds, including the
possible mass deficit of $AB$. Taking the positive part of the
original minus the hybrid law on this support therefore gives
(4) by Cauchy–Schwarz.

I also checked changes whose finite date grows without bound along
the sequence. For each such change, returning to the **original**
player's strategy against original opponents leaves a terminating
law with density $L\le1+\eta$. Against the new opponents the same
strategy has density $LB$ there. Thus their total variation is
$\mathbb E_\mu L(1-B)_+$, uniformly bounded by $(1+\eta)$ times
the distance in (4). A generalized payoff differs from the arrival
reward extended by zero by at most $M$ times the probability of
nonarrival. Since the original laws in both comparisons terminate,
the respective distances bound these nonarrival probabilities.
The payoff difference in each comparison is therefore at most
$3M$ times the distance. This gives the stated estimate for
$B_i(\eta)$ uniformly in the date, hence the variance conclusion.

For the separate level test the mark is fixed by a supported
**pre-action** prefix and survives any subsequent departure from
original support. This is important when the new opponents take
previously unused actions at the mark. The transition statistic
averaged over their actual actions then gives precisely the
conditional level expectation of the switched move. The original
terminal continuation has conditional mean $V_i$ under $\mu$.
Under $\nu$ the finite test uses that profile's continuation on
unmarked histories. Relative to its generalized mean, the marked
gain agrees with the statistic up to the omitted nonarrival terms,
at most $2M\nu(\text{nonarrival})\le2Ma$. The statistic itself
has absolute bound $2M$, so transfer from $\nu$ to $\mu$ costs
at most $4Ma$. This verifies $(e+6Ma)/b$ and the final union
bound.

## Pareto application and examples

For P's selected products, $V$ is the terminal continuation
$u^n$ at every visited state. The limits $u\ge v\ge P$ and
$Q(s,q_s)\le v(s)$ imply eventual absence of every fixed-slack
violation by finiteness and continuity. Actions used infinitely
often attain the limiting comparison equality by P (7), even
when their limiting marginal is zero. The expected visit rows
with and without the geometric cutoff differ by $O(1)$ in
absolute sum and $\delta D$ tends to a finite positive number.
Thus the divergent-edge partition agrees with P's. The bounded
terminal-value martingales also force constancy of $u$ on
divergent edges.

For each fixed state $s$, convexity makes
$|u_i^n(X)-u_i^n(s)|$ a submartingale. Its expected increments
sum to at most $2M$ through termination, and those on visits to
$s$ equal the expected absolute increments of $u_i^n$. Summing
over states and projecting onto each action proves the uniform
first-power estimate used after (5). Thus even a diverging count
multiplied by a squared vanishing increment contributes zero.
Nonzero limiting increments have bounded counts. At bounded
averaged visits the strictly positive initial weighting bounds
each individual start's visits, so positive limiting action count
requires limiting support. At diverging visits all supported moves
stay in the part and preserve $u$. A nonzero increment must then
come from a solo departure. Its own conditional $v_i$ is unchanged
and its conditional $u_i$ differs by constancy inside and the
limiting best-reply equality. Proper singleton switches in a
minimal joint exit stay and give zero increments for their owners.

Once the finitely many counts and arrays converge, the absence
of both cases from one live start would give (1) there. A positive
limiting term gives a positive gain bounded away from zero through
(2) on the tail of the selected sequence. This concerns these
stationary prescriptions and does not exclude different strategies.

In the two-player quitting example the per-stage hazard is
$a(2-a)$ and each player's terminal mean is $(1-a)/(2-a)$.
The conditional action variance per live visit is $a u^2/(1-a)$,
so the full sum is $(1-a)/(2-a)^3\to1/8$ as $a\downarrow0$.
The stated impossibility of vanishing-distance repair follows.
With zero live payoffs and all quits paying one, perpetual waiting
has zero action variance while an immediate unilateral quit
violates the level test.

For fixed menus I checked `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The target precedes the accuracy. For each accuracy one profile
and threshold cover all sufficiently long horizons and all
unilateral behavioral replacements. This is an ordinary review
without Lean verification or a menu-padding claim.
