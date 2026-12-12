# Independent audit of the polylogarithmic calendar bound

**Pass as ordinary mathematics.** I checked the [calendar proof](../notes/ASTRA_PROGRAM_REVIEW__POLYLOGARITHMIC_CALENDARS_FROM_APPROXIMATE_TIMING.md)
at SHA-256 `2e7963187dbe517be16c031958c1a8fb1786742351f1496874af84b5ac3feb81`,
including the explicit constants, signed tail replacement, equivalence and
regression determinants. No Lean check ran. The bound is effective **at
each specified accuracy** for rational data. It does not specify in
advance an accuracy at which every failing game must fail its finite test.

## From the original problem to good support

I checked the [one-calendar argument](../notes/ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md#one-calendar-with-a-renewal-value)
against `quittingGame_exists_uniformEquilibriumPayoff_iff_fixedBoxPackets_or_sureRoot`
(`UniformEquilibrium/Quitting/Projective/FixedBoxForwardCharacterization.lean`),
`QuittingAbsorptionWeightedForwardPacket`
(`UniformEquilibrium/Quitting/Projective/AbsorptionWeightedForwardPacket.lean`)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
For the $3/4$ threshold use marks separated by charge at least two.
Each step costs at most three, so $3N$ available charge gives $N+1$
marks and tolerance $\eta/(3N)$ suffices. Reversing between two close
annotations gives blank probability at most $e^{-2}$ and errors at most
$\eta$ for compliance and $2\eta$ for a test. The renewal default is then
within $2\eta/b$ of the end annotation. Recurrence controls charge here.
It gives no bound on the number of tiny rows between marks.

A negative donor gives normality even for negative own rewards. A uniform
donor on $n$ dates ties any fixed deadline with probability at most $1/n$,
beats it at a strictly lower receipt than the singleton, and eliminates
perpetual survival. This bounds the best reply by $s_i+2M/n$.
In the converse, if any rival absorption tends to zero along a
subsequence, joint absorption at least $1/2$ leaves only one possible
limiting mover. The first-date outsider inequality and the truncated
solo construction in the cited argument apply. Normality bounds the
solo owner's whole refusal continuation, which cannot be discounted by
that owner's own survival. Otherwise rival absorption stays uniformly
positive along a subsequence and geometric replay suffices. Either case
gives arbitrarily accurate terminal profiles and hence one fixed target.

For pruning put $a=\sqrt W$. The expected deficit of a player's random
action is at most $W$ because its expectation with the fixed default is
$v_i$. Remove mass at most $a$ per player and couple independent
renormalizations. The absorption probability changes by at most $4a$
and the numerator by at most $8Ma$. For $a\le1/48$ the new absorption
is at least $2/3$, so the default moves by at most $18Ma$. Each fixed
test changes by at most $6Ma+18Ma$, and every retained deficit is at
most $(1+48M)a$. Thus $d^5$ is attainable independently of the initial
length. Deleting globally unused dates can only remove tests. The
zero-regret case needs no division by $a$.

## Interval packing

On reaching a region, conditioning on the three rival survivals preserves
their product law and divides deviations from the preceding passive
contribution by a factor greater than $d^3$. For a draw in $[u,w)$
the probability of a second rival draw anywhere in the region is at
most $\rho$ conditional on that draw, by independence. On a sample
with several draws, retain one first draw for the actual receipt if the
exit occurs in the interval, charging the discrepancy between its
singleton and the actual coalition to that draw. Charge all other
counted draws their singleton excess. If an earlier exit occurred,
charge every counted draw its excess instead. Each charge is at most
$2M$, giving (1) even with simultaneous exits and arbitrary higher prices.

For a fixed support stage, all intervening dates between any two node
starts use only the stage's movers. The displacement estimate (2) applies
even if the intervening dates use a strict subset, by padding the vector
with zeros inside the original principal block. At scale $(a,2a]$ no two
split nodes are nested, since every nonsingleton child has at most half
the length. The earliest and latest starts have separation in additive
mass at most $8(2M+1)a/\kappa$ by their common $L_i$ bounds. Consecutive
starts are more than $a$ apart. The initial costs of earlier regions
never enter this packing because all comparisons use the original laws.

On a solo root the outsider's slope in cumulative mass is $G_{ij}$
times survival of the two remaining rivals, of magnitude at least
$(1-\rho)g_*$. The survival of $j$ is already included in the mass
coordinate. A failed merger and an original test bracket $L_i$ within
$2Ml$ of the starting offer. Group failures by one responsible outsider.
The same packing gives $1+8M/((1-\rho)g_*)$ per outsider per scale.
All pairs have nonzero entries by the two-by-two determinants. A
single-date child never splits, even if it carries more than half the
parent's mass.

At most $L$ scales occur because region length is at most one. A tree
with at most $KL$ splits and at most three children per split has at
most $1+2KL$ leaves. Descending only at strict support drops gives
at most four such factors, including the solo stage. Before the last
prefix row the summed hazards are at most $4\log(1/d)$, and that last
row costs at most four. Hence at most $8L/\rho$ rows or groups cost at
least $\rho/2$. At most one cheap remainder occurs per run between large
rows, giving even $1+16L/\rho$ regions. The proposed $1+24L/\rho$ is safe.

## Coupling and the exceptional tail

Every merge is a deterministic map of private dates, so independence
survives. If $m_B$ is the total **unconditional** mass in a small merged
node, then $m_B\le d$ and $\sum_B m_B\le4$. The chance of any two
players in any one such node is bounded by $\sum_B m_B^2\le4d$.
Large solo mergers cannot change outside event laws. Thus the prescribed
numerator changes by at most $8Md$ with unchanged absorption, and the
default by at most $12Md$. Earlier collisions cost a test $8Md$.
A dated test adds at most $2Md$ in its own small node and never reads
the default. Wait reads the default but has no own node. The maximum
cost in either case is $20Md$. For a large solo merger only the owner's
test needs a lower bound. The outsider upper bounds use the original
calendar plus the same earlier collision estimate.

When $i$ has residual mass at most $d$, move it onto an already used
date and preserve each rival's prefix draw or residual status. On the
event that $i$ already stopped by the cut, the prescribed outcome and
every other player's tail test agree with their old counterparts,
including when the new action is Wait. Prefix tests for those players
can also change only on the complementary event. Thus $2Md$ suffices
for each such comparison, even across different old and new tail dates.
A player with new residual support had some old supported residual
action. For $i$ every prefix test is unchanged by this step and no
new prefix support needs to be justified. The default changes by at
most $(2Md+Md)/(1/2)=6Md$. If a rival had zero residual mass, the
tail is irrelevant even to $i$.

Otherwise let $c=\min(v_i,\mu_i)$ at the pre-replacement default.
At any nonblank row either $Q\ge c$ or $P\ge(1-H)c$, so
$\max(Q,P+Hu)\ge c$ whenever $u\ge c$. At a blank row waiting suffices.
Hence the old suffix cap is at least $c$, including for signed $c$.
If $v_i\le\mu_i$, Wait alone achieves that comparison. For
$\mu_i<s_i$ a minimizing sequence stays away from blank because $Q$
tends to $s_i$ there. Repetition bounds the new cap by
$\mu_i+2MH_i^n$, also for $H_i=0$. At equality $\mu_i=s_i<v_i$,
the donor's cumulative mass starts at $d/(2M)$ and grows by factor
$1+g/(2M)$ until truncated at one. This is a recurrence of unconditional
masses. A tie costs at most $2Mx$ and earlier mass saves $gp$, giving
the claimed $T$ and excess at most $d$. The conditional comparison
transfers to the start by multiplication by rival reach, at most one.
Thus $7Md$ covers the additional upper error for $i$. The stated
$d^5+54Md<\epsilon$ follows, and the final absorption is actually
one if tail replacement occurs.

## Finite witness and comparison

With $d=\epsilon/(128M)$ all constants except $L,T$ are fixed at the
table. Each fixed minimizing $H_i<1$ gives logarithmic $T$, without a
uniform bound as tables vary. For rational data $\kappa$ can be
computed by finitely many linear programs on sign orthants. The
nonblank infimum and a minimizing row when needed are first-order
real conditions. Power comparisons compute the integer thresholds.
The sure-root screen is also effective here by
`quittingPunishmentValue_eq_stationaryPunishmentValue`
(`UniformEquilibrium/Quitting/Stationary/MinMax.lean`). The completely
blank rival law has cap $\max(s_i,0)\ge\mu_i$, so the nonblank
infimum suffices.

At each fixed length use the four closed simplices and $b\ge1/2$.
The conditional default is continuous there and can be represented by
$bv=R$. All test inequalities are polynomial with this extra variable.
Use **every** length through $N(r,\epsilon)$ because extra available
dates can add profitable tests. A finite-list lower bound
$W>\epsilon$ rules out UE by the compressed necessary condition.
If UE fails, the all-length infimum at $b\ge1/2$ is positive by the
one-calendar equivalence, so a sufficiently small dyadic accuracy
succeeds. This is a semidecision with exact rational or algebraic input.
No computable upper bound on the first successful accuracy index follows
here. Arbitrary real parameters do not by themselves supply effective
exact comparisons. Conversely successes of the positive approximation
test at accuracies tending to zero suffice for UE. Inverting the length
bound gives the stated stretched exponential for the best $W$ at
length at most $N$.

The [linear support lower bound](../notes/CODEX_MINER__QUANTILE_CLOCK_LINEAR_SUPPORT_LOWER_BOUND.md)
preserves a particular semantic point with a unit debt and singular
singleton data. Here even the profile may change and the objective is
near-optimal supported actions at an endogenous default. The two
bounds are compatible. I separately recomputed the eleven principal
determinants of the [exact timing example](../notes/ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md)
by signed permutation expansion over the rationals. They agree with
the stated lists. I use that example's prior existence and exact-timing
obstruction as inputs, without reauditing those longer proofs.
