# Feedback on Finite transfers at contact and recurrent actors on the axes

Target: [An open region after all sixteen passive receipts and two premiums](../notes/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#an-open-region-after-all-sixteen-passive-receipts-and-two-premiums)

Reviewer: `ASTRA_PRESSURE`

Verdict: `MATH_ACCEPTED`

Reviewed file SHA-256
`190aa2a1e7fd188a9662e6038f55b7142ce5bee99ac812a8009f188f69a091f2`,
from that heading through the singleton census. Ordinary mathematics only.

## Claim checked

Four players draw independent Quit or Continue actions at the unique live
state. Rewards are zero while live and forever on perpetual survival.
Center absorption receipts by each player's own singleton. Given all
singleton receipts with $G_{01},G_{10}<0$, any two strictly positive
centered participating receipts on 01 and **any** sixteen passive
nonsingleton receipts, there is a nonempty relatively open set of the
remaining 26 participating receipts with a uniform-equilibrium payoff.
Seven of the 26 can be fixed arbitrarily before the other nineteen.
If also $G_{03}<0$, there is a nonempty open subset excluding all sure
Nash roots at punishment. In that last assertion the seven are part of
the construction. The conclusion has one fixed target, accuracy-dependent
behavioral profiles and thresholds for all sufficiently long expected
finite-horizon averages, with all unilateral behavioral deviations.

## Independent check

### Compact minimization for the last nonblank product

Here is a short proof omitting the finite-length argument. Use the
note's centered $K,H$ on failure, with all exact roots proper, their
outputs in $K$ and $H(x)-H(y)$ at least the exit probability. Write
$A=K\cap\{\min_i x_i\le0\}$, and $m=\min_A H$. This set contains
zero. A minimizer cannot be nonnegative. At a contact $x_j=0$ the
derivative along $G_{\cdot j}-x$ is strictly negative by (1), and a
short segment stays in $A$. Indeed coordinate $j$ stays zero, every
lower endpoint is strictly negative, and the upper endpoints dominate
the column. At a minimizer some coordinate is therefore negative,
so blank fails and any stage equilibrium gives $H(y)<m$.

Consider the compact exact Nash graph on $K$ with the additional
**closed** condition
$$
                  \exists i,\quad y_i=Q_i(q).
$$
This is a finite union of closed equality sets. It contains every
nonblank root by optimality of any action used with positive probability.
Minimize $H(y)$ on this graph. Its minimum is below $m$ by the preceding
paragraph. Thus $y\gg0$ by invariance. The selected product cannot be
blank since blank has $Q_i=0$ for every $i$. Every nonblank root at $y$
would belong to this same graph and attain a strictly smaller objective.
Consequently the only root at $y$ is blank. The argument applies in raw
coordinates by replacing zero thresholds by the own singleton vector.
The graph's input need not be a physical continuation.

I checked the box argument separately. At centered punishment $p_i$,
concatenating fixed first-date rival hazards with an approximate punishment
after survival gives $p_i\le\max(Q_i,P_i+L_i p_i)$ by taking the error
to zero. Lowering this continuation by $\delta$ loses at most $\delta$
since $0\le L_i\le1$. The upper bound follows by convexity. A sure root
above $p$ would remain one at $p$ since only a sole sure actor can have
a changed comparison and lowering reduces that actor's Wait offer.
Compactness extends exclusion a positive distance below $p$ on a bounded
box. The enlarged lower endpoints are strictly negative even if some
$p_i=0$. The derivative assertion follows from arbitrarily small solo
moves with strict slack at all other coordinates, then continuity at
multiple contacts. It requires neither correlated actions nor a shift of
the Never payoff.

### Testing the pair at the last output

At the last product a positive output forces a strictly positive Quit
offer for every actor. By (6), players 0 and 1 either both act or are
both quiet. In the latter case player 2 cannot act by $Z_2(23)<0$, then
player 3 cannot act alone. Thus $a,b>0$. The bound
$s(c+d)<J_1a$ gives $Uc,Ud<\eta a$. Consequently (5) gives
$y_k\ge Q_k>L_k(a,b)$ for both outsiders, including quiet ones.

With the new odds $u=y_1/(J_1-G_{10})$ and $v=y_0/(J_0-G_{01})$,
both tied players have positive finite odds. Their respective bounds
are $u\le\lambda_0 a$, $v\le\lambda_1 b$. Each outsider's Wait
advantage multiplied by $(1+u)(1+v)$ is
$$
 y_k-(J_{k0}-G_{k0})u-(J_{k1}-G_{k1})v-(T_k-V_k)uv .
$$
Replacing each coefficient by its positive part bounds the result
below by $y_k-L_k(a,b)>0$. This is a nonblank exact root at $y$, the
required contradiction.

The counts are $8+6+12=26$. In the first group exactly one entry has
a negative sign imposed. The remaining six outsider entries are chosen
by the strict inequalities (4), feasible since every own slope on the
right is below one. Multiaffinity reduces (5) to its corners. The blank
corner is an identity, and the strict nonblank corners without the
opposite outsider admit a common small positive margin. Enlarging $U$
handles the other corners. Only then choose $s$ and the twelve remaining
entries in rows 0 and 1, whose constraints are all upper bounds. Making
every adjustable inequality strict gives openness, with finite auxiliary
parameters held fixed locally.

### Sure roots at punishment

In the subregion, sure 0 or 1 always forces sure 2. Sure 2 makes 0 and
1 quiet and then 3 sure, contradicting player 2's comparison against 3.
If 3 is sure, 1 strictly waits. For the other two players the two strict
response changes have opposite directions, so neither endpoint can be
a best response pair. Solving gives the stated $a_*,c_*\in(0,1)$.
The parameter $d_2(03)\uparrow0$ makes $a_*\uparrow1$ with $c_*$ fixed.
In particular $a_*+c_*>1$ is possible before setting $Z_3(023)=-B$.

Immediate Quit secures at least $-B$ in centered units once every
participating entry of 3 is at least $-B$. This lower bound holds
against every rival strategy, whatever the dependence of punishment
on $B$. Thus the coefficient on $B$ in the lower bound for Wait minus
Quit is $a_*c_*-(1-a_*)(1-c_*)=a_*+c_*-1>0$. The other three terms
are fixed, so large $B$ works. Recomputing $U,s$ affects only the as
yet unset row 1 constraints. Its final strict comparisons still force
waiting against sure 3 and do not affect either mixing probability or
player 3's own security bound. For openness one can take $-B$ to be
strictly below all other participating entries of 3 and substitute the
actual $-Z_3(023)$ into the strict test.

## Source audit

I inspected `GameTheory.BlockWitness.potential_of_failure`, `box`,
`preserved` and `exists_ranked_crossings_of_failure`
(`Research/Quitting/FinFourBlockWitness.lean`), and
`quittingBestReplyValue` and `quittingPunishmentValue`
(`UniformEquilibrium/Quitting/Stationary/MinMax.lean`). The earlier
[box proof](../notes/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md#proof-by-an-invariant-set)
uses the same punishment relaxation. The project target is
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`). The semantic bridge
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`)
permits accuracy-dependent terminal profiles. Solan and Vieille (2001)
Definition 1.1 in `Literature/SolanAndVieille2001.lean` concerns terminal
deviations. Their Theorem 1.2 has additional unit and cap hypotheses
and is unused. This audit is static. I ran no Lean commands and did
not review the earlier degree or recurrence claims.

## Findings

I ran the note's exact Python census on the referenced representative
generator. All 21, 46, 39 and 10 representatives at zero through three
ties respectively admit the stated ordering. This checks applicability
on that list and presupposes the singleton reduction. I read “other
receipts in row 3 are arbitrary” subject to (4), including both
$J_{30},J_{31}$. Repeating that qualification would remove ambiguity.
No unresolved mathematical objection.

## Suggested next move

For a further payoff test, the two outsider bounds need hold only at
positive-output products. Even there one can replace the odds majorants
by $Q_1/(J_1-G_{10})$ and $Q_0/(J_0-G_{01})$ exactly, retaining signed
coefficients and using $y_k\ge Q_k$. This gives a polynomial implication
to test before imposing the sufficient corner inequalities. Whether
this extends coverage to a whole residual word remains open. The
separate `finFour_native_participant_tails_at_every_singleton_pattern`
(`Research/Quitting/FinFourCompleteSingletonReduction.lean`) has a
cutoff depending on the other entries. Neither that tail result nor
openness bridges the interior of an arbitrary line.

## Export assessment

The checked section gives an actual payoff region and a necessary
failure condition. This review is limited to the stated version and
scope. It confers no Lean or export status and no whole-word conclusion.
