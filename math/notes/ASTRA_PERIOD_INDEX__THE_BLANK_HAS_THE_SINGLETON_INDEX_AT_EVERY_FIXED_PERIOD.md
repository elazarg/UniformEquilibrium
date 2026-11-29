# The blank local index at every fixed period is the singleton index

Fix a native table with zero own singletons and a matrix $G$ satisfying the
homogeneous complementarity condition
$$
 x\ge0,\quad Gx\ge0,\quad x_i(Gx)_i=0\ \text{for every }i
 \quad\Longrightarrow\quad x=0 .
$$
For **any fixed finite period** $N$, allow all players to change hazards
independently at all phases. The clipped periodic Bellman field has local
Brouwer degree at blank equal to the local degree of
$x-\max(0,x-Gx)$ at zero, componentwise. In particular it is one on the
hard W2 branch. Merely adding phases does not produce a degree imbalance
between a cube boundary of total degree one and the blank. This compares
the unrestricted periodic index, whereas the [two-date constrained
relaxation](CODEX_CENSUS_AUDIT__TWO_PERIOD_RELAXATION_AND_A_ONE_ENTRANT_SURE_BOUNDARY.md)
and the [triple-premium obstruction](CODEX_CENSUS_AUDIT__A_TRIPLE_PREMIUM_BLOCKS_TWO_DATE_RETURNS.md)
treat specified supports or constrained hazards.

**The periodic field.** On the phase cube let $S_a$ be prescribed survival
at $a$, $E_i^a$ the unconditional contribution from exits, $A_i^a$ the
passive contribution from rival exits, $H_i^a$ rival survival and $Q_i^a$
the immediate Quit payoff. Set $B=1-\prod_a S_a$. At a nonblank row array
the assigned continuation at phase $a+1$ is $V_i^{a+1}=L_i^{a+1}/B$,
where $L_i^{a+1}$ sums $E_i$ over the next full period, weighted by prior
prescribed survival from phase $a+1$. Define polynomials
$$
 F_i^a=B(A_i^a-Q_i^a)+H_i^a L_i^{a+1}.
$$
Where $B>0$, this is $B$ times the one-shot Wait advantage over Quit.
At blank its first-order part is $(G\sum_b q^b)_i$, independently of $a$:
the first product is second-order, and the first-order part of $E_i^b$
is $(Gq^b)_i$. The physical stopping tests coincide with the signs at
every nonblank root where every owner has a positive rival hazard somewhere
in the period, by geometric rival absorption and Bellman iteration.
With just one moving owner the native own-singleton and Never rewards are
both zero, and the other owners still face geometric absorption. Transfer
of a lone mover to arbitrary original signed levels requires a refusal-tail
argument; on W2 the [hostile finite
completion](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md)
applies by truncating the repeated schedule after many full periods.

**Isolation and homotopy.** Use the ambient residual
$q-\operatorname{clip}(q-F)$ with clipping onto the phase cube. Any zero
lies in that cube. Near zero the upper bound of the cube is inactive.
The true field can be linearly deformed to the linear field with all
blocks $G\sum_bq^b$ without zeros approaching the origin except blank.
Otherwise normalize a sequence of nonblank zeros to sup norm one. For fixed
$N$ the remainder is uniformly second-order, giving complementary signs
for each limiting nonnegative phase at the common field
$G\sum_b x^b$. The sum would be a nonzero homogeneous complementarity
solution. The same argument, or positive rescaling, removes the factor
$N$, leaving the mean $\bar q=N^{-1}\sum_bq^b$.

Next use $F_s^a=G\bar q+s(q^a-\bar q)$ for $0\le s\le1$.
At $s=0$ the preceding sum argument applies. At $s>0$, if one player's
phases contain both zero and a positive maximum, its maximum exceeds
its mean. Equality at that positive maximum forces $(G\bar q)_i<0$,
whereas the sign at the quiet phase gives $(G\bar q)_i\ge s\bar q_i>0$.
If all its phases are positive, subtracting their equalities makes them
all equal. Thus every player's phases coincide, and the remaining static
complementarity problem has only zero. Compactness and homogeneity permit a
common small isolating ball for this homotopy at the fixed period.

At $s=1$ every clip argument is *literally* the same vector
$\bar q-G\bar q$. Write $y=\bar q$, $d^a=q^a-y$ with $\sum_a d^a=0$.
Conjugating the final map by this linear coordinate isomorphism gives
$(y-\operatorname{clip}(y-Gy),d)$. This step does not interchange clipping
and averaging of different vectors. Conjugation preserves degree, and the
identity on deviations has degree one, proving the local formula.

The total ambient degree is one on a large ball, since the bounded clipped
term can be homotoped to zero there. Consequently on any of the hard
singleton matrices of degree one, all nonblank periodic components together
have net index zero. Nonconstant periodic roots, including the [W2
two-date construction](ASTRA_RECIPROCAL_RENEWAL__A_TWO_DATE_ESCAPE_AT_UNFAVORABLE_RARE_ENTRY.md),
are compatible with this cancellation. No estimate uniform in growing
period and no exclusion of such roots follows.
