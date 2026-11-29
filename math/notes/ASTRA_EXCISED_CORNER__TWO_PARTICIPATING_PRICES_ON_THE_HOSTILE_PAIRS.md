# Two participating prices on the hostile pairs

At every W14 singleton matrix, keep all rewards fixed except for two prices. Each price
changes the three entries paid to one member of a hostile pair when it joins a nonempty
set of outsiders without its mate. For every fixed underlying table, **either price
alone sufficiently high suffices, no matter how negative the other price becomes**.
In fact the whole opposite core row can have arbitrary higher rewards. A lower quadrant
also has original uniform equilibria. A separate upper-quadrant bound uses only the two
core rows and permits both outsider rows to vary without bound.
The [independent review](../feedback/ASTRA_EXCISED_CORNER__TWO_PARTICIPATING_PRICES_ON_THE_HOSTILE_PAIRS__BY_ASTRA_DUAL_HEAD.md)
covers the two-row test, both quadrant constructions and the sole-quitter repair.
This is ordinary mathematics. Raw W14 includes the intervening prices and is open here.

## The original finite-price test

Four players have independent private stopping laws. A nonempty first coalition pays the
given real vector and perpetual waiting pays zero. Center the nonempty rewards of each
player at its own singleton, writing them as $Z_i(T)$, and set $G_{ij}=Z_i(\{j\})$.
Let $A,B$ be a mutually hostile pair, so $G_{AB},G_{BA}<0$. Denote the other pair
by $C,D$, its hazard vector by $z$, and the mate of $i\in\{A,B\}$ by $j$. On a
stationary product row let $H_i$ be the rival blank probability, $P_i$ the unconditioned
passive contribution from nonempty rival sets, and $Q_i$ the forced Quit offer, including
the centered singleton offer of zero on a rival blank. Put
\[
                 F_i=(1-H_i)Q_i-P_i.
\]
All these quantities are polynomials independent of $i$'s own hazard. When the rivals have
a positive stopping probability, $P_i/(1-H_i)$ is $i$'s passive payoff from always
waiting. Define the same polynomial for each outsider.

Suppose there are $a_A,a_B\in(0,1)$ with
\[
              F_A(a_B,z)>0,\qquad F_B(a_A,z)>0
                      \quad\text{for every }z\in[0,1]^2.
\]
Here the first argument is the mate's hazard. Then every completion of the two outsider
rows has an original uniform-equilibrium payoff. The test makes no comparison at the
both-sure core row. In particular both core players may strictly prefer withdrawal
there at some outsider product.

To prove this, first add $F_i$ to every player's own hazard and clip to $[0,1]$.
For the resulting core coordinates $x_A,x_B$ add the same number
\[
         d=\min\big((a_A-x_A)_+,(a_B-x_B)_+\big)
\]
to both. This continuous correction stays in the unit square and leaves at least one
core coordinate at or above its threshold. Take a Brouwer fixed point of the composition.
If $d>0$ there, one output coordinate must equal its threshold, say $q_A=a_A$ and
$q_B\le a_B$. Then $F_B>0$, so clipping $q_B+F_B$ already gave a number strictly
larger than $q_B$. Adding $d$ is impossible at a fixed point. The other threshold gives
the identical contradiction in row $A$. Thus the four ordinary stationary comparisons
all hold, and at least one core hazard is strictly positive.

More generally, a spurious fixed point would have $q_A,q_B>0$ and
$F_A(q_B,z),F_B(q_A,z)<0$. Indeed the clipped updates preceding the correction
are each strictly below the final coordinate. The other two players obey their
ordinary stationary comparisons exactly. Thus one can test just the two upper edges
of the rectangle $[0,a_A]\times[0,a_B]$: it suffices that on those edges every
product with both core coordinates positive and both outsiders obeying the
stationary comparisons has at least one nonnegative core field.

If two or more players have positive hazard, every unilateral replacement faces geometric
rival absorption. The value of a deterministic deadline is a convex combination of
$Q_i$ and $P_i/(1-H_i)$; the first deadline and Never realize the two endpoints.
The fixed-point comparison prescribes Quit, Wait, or a mixture only when optimal.
Adding back the original own levels preserves all comparisons.

If the only positive hazard is $q$ of core player $i$, run this row for $N$ dates.
After a blank let the hostile mate quit uniformly over the next $N$ dates and let all
other players wait, including $i$. Against every deadline of $i$, that mate's earlier
exit is negative, a solo quit by $i$ is zero, and a forced tie has probability at most
$1/N$. Never also faces certain absorption. The assignment to $i$ in centered units
differs from zero by at most $M(1-q)^N$ for a bound $M$ on the absolute centered
rewards. Every other tester keeps $i$'s first $N$ hazards, so replacing the stationary
suffix changes its payoffs by at most $2M'(1-q)^N$, both on prescription and after its
deviation, with $M'$ a bound on absolute original rewards including zero. In the
original stationary row such a tester faces geometric absorption and is already
obedient. This covers arbitrary signed own levels in the repaired profiles as well.
The limiting target on this branch is the original singleton reward vector of $i$.

The all-deadline test and the uniform-payoff selection used here are
`sSup_range_quittingTerminalPayoff_update_eq_pureTime`
([BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean))
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
No Lean command was run.

## Two independent prices and the opposite quadrant

In row $i=A,B$, add $K_i$ to $Z_i(\{i\}\cup T)$ for each nonempty
$T\subseteq\{C,D\}$. Write $J_i=Z_i(\{A,B\})$. At $z=0$ and mate hazard $p$,
\[
                     F_i(p,0)=p(pJ_i-G_{ij}).
\]
Choose $p=a_j>0$ small enough that this is positive. The coefficient of $K_i$ in
$F_i(a_j,z)$ is
\[
              (1-H_i)(1-a_j)\Pr_z(T\ne\varnothing).
\]
It is strictly positive except at $z=0$. By continuity the unshifted $F_i$ is already
positive on a neighborhood of zero, and on its compact complement the coefficient has
a positive minimum. Therefore $K_i\ge k_i^+$ suffices for a finite row-specific
threshold. The two prices can vary independently and all thirty outsider rewards
are arbitrary. Each of the six participating entries may also be independently raised
above its respective threshold, by monotonicity of $Q_i$.

**A single row suffices at W14.** Fix the higher entries of $A,C,D$, allowing the
entire higher row of $B$ to vary. For every sufficiently large $K_A$ the original game
has a uniform-equilibrium payoff for every such row of $B$. This uses the W14
inequalities $G_{CA},G_{DA}>0$: the two outsiders both prefer $A$'s singleton to their
own. Choose $a_A>0$ sufficiently small that when only $A$ has hazard $a_A$,
both outsider fields are strictly negative. Each equals
$a_A(a_A Z_l(\{l,A\})-G_{lA})$. Choose $a_B\in(0,1)$ so small that the unshifted
$F_A(p,0)=p(pJ_A-G_{AB})$ is positive for every $0<p\le a_B$.

Suppose there were offending corrected fixed points along $K_A\to+\infty$, even on
varying $B$ rows. The face $q_B=a_B$ is already excluded uniformly by the upper
quadrant argument applied just to row $A$. Hence $q_A=a_A$, $0<q_B\le a_B$ and
$F_A(q_B,z)<0$. The price coefficient with $p=q_B$ is uniformly positive when
$z$ stays away from zero, since $p\le a_B<1$ and $1-H_A$ is at least the outside
stopping probability. The unshifted $A$ field is bounded. Therefore $z\to0$.
Also $q_B\to0$: any subsequence with a positive limit would have strictly positive
unshifted $F_A$ at that limit, and the price only adds a nonnegative term.
Both outsider fields now tend to their strictly negative values at the sole-$A$
row. Their own uncorrected comparisons force $z=0$ exactly for all sufficiently large
indices. But then $F_A(q_B,0)>0$, the required contradiction. No entry in the
varying $B$ row entered this argument. Exchanging $A,B$ yields the second upper
half-plane. These thresholds are uniform over independent further increases in
the three raised entries of the same row, by the same argument.

At a finite price one can use exactly these three rows. On the two upper edges of
the core rectangle, for every product with both core hazards positive at which the
outsiders obey the stationary comparisons, require $F_A(q_B,z)\ge0$. This
semialgebraic test omits the whole higher row of $B$. The preceding proof shows
that it holds at all sufficiently large $K_A$ for the chosen cutoffs.

For the opposite direction use the W14 fact $G_{CD},G_{DC}<0$. If $D$ weakly
prefers waiting when $C$ quits alone, prescribe $E=\{C\}$ on the first date with
certainty. Otherwise, if $C$ weakly prefers waiting when $D$ quits alone, use
$E=\{D\}$. In the remaining case use $E=\{C,D\}$, since both strictly prefer joining.
For a sole sure outsider, prescribe the other outsider to quit uniformly over $N$
later dates after a refusal. Its hostile singleton and tie mass $1/N$ bound the sure
owner's centered deviation cap as above. This construction in the outsider pair
depends only on their entries. Both core players wait optimally as soon as
\[
         K_i\le Z_i(E)-Z_i(E\cup\{i\}),\qquad i=A,B,
\]
where the right sides use unshifted rewards. A unilateral core deviation faces first-date
absorption with certainty, so each has exactly the one displayed joining test. The
original target is the first-date reward vector at $E$. In both quadrants these are
equilibria for the changed table itself. Along an equal-price line through any fixed
table the possible failure is confined to a bounded interval.

The [sure-volunteer construction](ASTRA_CORE_VOLUNTEERS__CHOOSING_THE_SURE_PLAYER_AFTER_TWO_OUTSIDERS_RESPOND.md)
imposes a maximum inequality on the two core joining increments against their sure mate.
Both of those increments can instead be strictly negative throughout the outsider
square in the present upper-quadrant theorem. For example, assign them to be minus one
at all eight pure tests and keep these values throughout the price change.

There are also choices where **neither core player can quit surely on the opening at
any price in the plane**. Use the construction on every W14 matrix in
[mutually forced sure leaves](CODEX_ESCAPE_ATTACK__A_CHANGING_SECOND_PHASE_ON_THE_NEGATIVE_CORE.md#what-mutually-forced-sure-leaves-imply),
in its labels $A=0,B=1$. Against sure 0 the unique three-player response has 1 and 2
sure, 3 quiet, and 0 strictly withdraws. Against sure 1 the unique response has 0 and 3
sure, 2 quiet, and 1 strictly withdraws. Neither three-player response game changes
under either of our prices: the mate already faces the first sure core, and outsider
rows stay fixed. At the resulting row the first sure core also faces a sure mate and
its strict withdrawal comparison is unchanged. Both failures hold for every physical
refusal continuation. Against both core players sure the outsider game has the proper
equilibrium $(q_2,q_3)=(1/4,1/2)$ where the two core joining gains are
$1+q_3-7q_2=-1/4$ and $1+q_2-4q_3=-3/4$. Thus simultaneous strict reluctance
occurs at a genuine responding product on this entire plane. The high-price theorem
still produces an equilibrium from a stationary comparison root here.

On the other hand,
[stationary failures on every hard singleton matrix](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md)
prevent the finite-price test from holding automatically. The argument allows simultaneous
grand exits. It neither restarts the [stopped W14 physical source](ASTRA_SINGLETON_PRICE__REACHED_PREEMPTION_AT_EVERY_LOWER_BOUNDARY.md)
nor bounds how many dates arbitrary near-equilibria need.

## A refusal indifference at the original table if a sure mate is forced

There is an additional consequence at an arbitrary finite price. Work relative to this
table as price zero and write $U_i(z)$ for the true joining difference when the
other core is sure. Assume:

- $J_A\ge G_{AB}$;
- every Nash response of $B,C,D$ to sure $A$ makes $B$ sure;
- at every outside Nash response to both core players sure, $U_B(z)\ne0$.

If the original table lacks a uniform payoff, there are a proper $q_A$ and an outside
response $z$ to $(q_A,1)$ such that
\[
         \Pr_z(T\ne\varnothing)>0,\qquad F_B(q_A,z)=0,\qquad U_A(z)<0.
\]
In particular $B$ exactly ties its stationary refusal offer on this actual row.
$A$ would strictly prefer to withdraw against $B$ there. If the three assumptions
also hold with roles exchanged, both distinct contacts are necessary on the same table.

Take uncorrected stationary roots supplied by the single-row proof with only
$K_A=K\to+\infty$ raised. Choose a convergent subsequence. $A$ cannot be sure at
one of these roots: by the second assumption $B$ would already be sure, so every
comparison would survive removal of the price. A root with $A$ quiet would likewise
already work on the original table, since reducing its joining payoff only helps
its waiting test. In each case the nonzero root gives the original uniform payoff
by the stationary or the sole-owner argument. Thus $A$ mixes properly and
\[
           F_A(q_B,z)+K(1-H_A)(1-q_B)\Pr_z(T\ne\varnothing)=0
\]
at each root, with $F_A$ from the original table.

If $q_A\to0$, the cutoff gives $q_B\ge a_B$ eventually. Then $1-H_A$ and total
one-date absorption are bounded away from zero. The identity bounds
$K(1-q_B)\Pr_z(T\ne\varnothing)$, so the *assigned* terminal price addition, which
multiplies this quantity by $q_A$ divided by total one-date absorption, vanishes.
Every deviating $A$ has a nonnegative addition, and the other rows are unchanged.
This would give vanishing regret on the original table. Therefore $A$'s limiting
hazard is positive.

By the same identity, unless $q_B\to1$ the outside hazards must tend to zero
along a further subsequence. If $q_B\to0$ as well, the limit is a sole-$A$ root:
the three other comparisons pass to the limit and the original $F_A$ at that row
is zero. If $q_B\to p\in(0,1)$ then $F_A(p,0)=p(pJ_A-G_{AB})>0$, contradicting
the identity. Hence $q_B\to1$. A sure $B$ at a finite root would already remove
the price coefficient and solve the original table. Thus $B$ is eventually mixing
properly and its true indifference $F_B=0$ passes to the limit. If also $q_A\to1$
the outsider response would be to both sure and the equality would read $U_B(z)=0$,
which the third assumption excludes.

Finally $F_A$ limits to $U_A(z)\le0$. Equality would give all four original
stationary comparisons at a row with two positive hazards, proving existence.
Strict negativity forces positive outside stopping probability since
$U_A(0)=J_A-G_{AB}\ge0$. The physical probability of $B$'s refusal satisfies
\[
            K(1-q_B)\longrightarrow
                 -U_A(z)/\Pr_z(T\ne\varnothing)
\]
along this subsequence. A renewable physical continuation that makes $A$ obedient
at the original price would still be needed here. Which intermediate prices can
such a continuation reach?
