# Adversarial review of sharp memory growth in three-player quitting games

**Verdict.** I found no unresolved mathematical objection to the
15,147-byte [manuscript](../notes/CODEX_FACET__SHARP_MEMORY_GROWTH_IN_THREE_PLAYER_QUITTING_GAMES.md)
at SHA-256

```text
1c4554971a1fb7eca3c820bec8cdcff2538c96970f8e272a410d35e74def3b91
```

I checked the full solution set, the matching upper and lower
bounds $3\log_{1+c/a}(1/\epsilon)+O(1)$ for each solution,
the exclusion of concentration on a fixed finite set and
the total variation consequence. The constants are uniform
in the target for fixed game parameters. The memory measure
counts public modes with deterministic updates including
the calendar. A private memory lower bound is outside the
claim. The lower bound uses only the deviation inequalities.

I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The target precedes accuracy and the chosen profile and
threshold work for every longer horizon and every behavioral
replacement. For the last implication I checked the use of
[G](../notes/CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md)
at SHA-256
`1e2c5654066be413f74780baf3cb38dba3e027dfda4d0da03486a0e02a9a9071`.
This review concerns ordinary mathematics. I ran no Lean or
Lake checks.

## Construction and unrestricted waiting

The step survival probability is $(c+y)/(c+y')$.
This gives the asserted mean recursion in both nonactive
coordinates and telescopes to $c/b$ over a whole side.
The upper coordinate satisfies $L-y=bp+(1-p)(L-y')$,
so joining cannot improve it. For the lower coordinate
$a(y'-y)/c\le y$ when $y'\le Dy$. From an arbitrary
starting point the least larger grid point either satisfies
this comparison or is at most $LD^{-n}$. At a vertex one
starts at zero on the next side. Thus the only needed
allowance is $\delta=aLD^{-n}/c$. In the numerical
example $D=5$ and this allowance is $5^{-n}/4$.

I tried repeatedly avoiding the prescribed quit until the
most advantageous joining opportunity. Supported actions
preserve the owner's unadjusted expectation, including
both actions of the active player. The added allowance
survives only on continuation, so the adjusted value is
a supermartingale even under arbitrary adaptive choices.
An unsupported action terminates and has its entire
possible excess covered already. Each full period has
conditional survival probability at most $(c/b)^2$
under any unilateral replacement, as the two other
players' blocks are unaffected while the state is live.
The initial partial period costs bounded time at fixed
$n$. Thus the expected duration bound is uniform over
replacements. For terminal reward $r$ and time $T_*$ of
the triggering draw, the discrepancy in a $T$-stage
average is bounded in expectation by
$(1+\max(b,c,a))\mathbb E T_*/T$. This proves the
simultaneous horizon claims. Taking $n$ minimal gives
$n=\log_D(1/\epsilon)+O(1)$, with $n+1$ starting grid
points per side and at most one extra mode. Across
accuracies only the vertices can be accumulation points
of these prices for a fixed target.

## Cumulative incentive bound

For every fixed deviation the averages converge in
expectation to the stated terminal payment extended by
$-1$ on nonarrival. The uniform deviation inequality
therefore covers each such replacement without any
exchange of a limit and a supremum. At a positive-reach
history one may splice in an arbitrarily near-optimal
continuation, proving (2). Following the prescription
itself gives $W_i\ge U_i$.

For (3), if the prescribed quit probability is one, a
deviation to Wait can reach a live continuation of zero
prescribed probability. Its continuation term in the
weighted recursion has coefficient $s_{k+1}=0$. The
manuscript's zero-reach convention suffices. Even for
the separate lower bound on the payoff of waiting,
quitting at the next draw secures a nonnegative terminal
payment there. At positive reach use near-optimal replies
and take suprema. Thus the telescoping inequality holds
also for finite-support arrival dates. The residual
$s_k(W_i-U_i)$ is nonnegative at every truncation.

Waiting earns at least
$bq_{i-1}-cq_{i+1}+c q_{i-1}q_{i+1}$ by counting the
simultaneous case once. Both oriented sums of adjacent
products contain each unordered pair once for three
players. Writing $H=b-c-2a>0$, this gives
$$
 \sum_k s_k\sum_{i<j}q_iq_j\le3\epsilon/H,\qquad
 \sum_{k,i}s_k q_iW_i\le (3+6a/H)\epsilon.
$$
This includes triple quits, whose contribution to the
first sum is counted three times. The nonarrival term
is the negative limit of $s_kU_i(k)$ since later finite
arrivals have vanishing mass. Thus nonarrival is at
most $\epsilon$. The conditional errors in (5) are
uniform whenever survival has a fixed positive lower
bound.

If all initial coordinates have a positive common lower
bound, the first crossing below half that bound by any
weighted coordinate requires a fixed positive mass of
departures since every terminal coordinate is at most
$b$. Before and through that draw the pre-action $W_i$
are all bounded below. The cumulative estimate makes
those departures have probability $O(\epsilon)$.
This excludes all interior limits. Together with (5)
and convergence of delivery to the target, only the
three sides remain.

## Three windows

I tested the possibility of an abrupt near-certain exit
just before a window boundary. Given any fixed survival
floor, (4) and the nonarrival estimate force all limiting
conditional laws onto solo quits. Their probabilities obey
$x_{i+1}\le (b/c)x_{i-1}$. Iterating these cyclically
gives the explicit bound
$$
             \min_i x_i\ge [1+b/c+(b/c)^2]^{-1}.
$$
Hence $\delta$ can be chosen independently of the floor,
with the threshold on $\epsilon$ depending on it. Any
limiting one-step product on this range has at most one
active quitter by the pair bound and independence. The
other two eventual solo outcomes then require survival
past the draw. This proves the common lower ratio
$\kappa<2\delta$.

Let $r=\kappa\delta/2$. In window number $j=1,2,3$
the start has survival at least $r^{j-1}$ by induction.
The cutoff exists by the bound on nonarrival. Immediately
before crossing, survival exceeds $(\delta/2)r^{j-1}$
so the one-step estimate applies and leaves at least
$r^j$. Only finitely many fixed floors are needed.
Subtracting all survival remaining at the cutoff from
the initial solo mass leaves at least $\beta\delta/2$
unconditional solo mass per player in the window.
Thus one may use $C_0=2(3+6a/H)/(\beta\delta)$
in the low-value selections.

The second and third windows enforce the needed order
of dates. If $U_i$ is still small when $W_{i+1}$
is small in the second, then $U_{i-1}\ge3L/4$.
By the third it falls below $L/4$. The corresponding
weighted drop is at least $s_jL/2$ and can be funded
only by solo $i+1$ quits paying $b$ to $i-1$, apart
from $O(\epsilon)$ simultaneous mass. The competing
solo $i-1$ quits have mass $O(\epsilon)$ by that
player's high pre-action value. In the weighted $i$
coordinate the solo $i+1$ payments have the opposite
sign. This gives the claimed increase of at least
$c s_jL/(2b)-O(\epsilon)$. Dividing using
$\beta\le s_k\le s_j$ proves (6).

## Distinct records and finite concentration

Only solo $i+1$ can increase $s_kU_i(k)$ by removing
a negative outcome. The threat of joining gives
$a s_kq_{i+1}\le X_i(k)$, so the growth factor is
exactly bounded by $1+c/a$. At the starting date of
(6) the floor exceeds $X_i$. Before crossing $h$ the
starting $U_i$ of every record is below $L/12$.
If (8) fails then $U_{i+1}\ge L/4-O(\epsilon)\ge L/5$.
Thus **all** excluded record increments together cost
at most $(5c/L)(3+6a/H)\epsilon$, by bounding each
increase of the running maximum by the increase of
$X_i$. Moving this additive budget to the beginning
gives $h\le D^{N_i}O(\epsilon)$ even if the excluded
increments alternate with counted ones.

A repeated public mode gives the same continuation
after unanimous waiting. The first record ending
above the floor has positive ending coordinate, so
the later survival weight cannot produce a larger
record from that same mode. For two different players
a shared counted starting mode would have two coordinates
above $2L/3$, incompatible with (5) including its lower
bound for the third. These disjoint sets yield the
coefficient three. Long runs of identical products or
unchanged survival do not increase the record count.

Finally every surviving history with $s_k\ge\beta$ has
probability at least $\beta$. Concentration of the random
maximum would therefore be uniform over those dates.
The difference from G's zero extension costs at most
$\epsilon/\beta$. On the interval from $m$ to $n$ in
(6), the first move from near zero to near any positive
coordinate in the finite set would violate the multiplicative
bound on $X_i$ by the fixed positive gap. This works without
any memory hypothesis. G's converse then excludes the
specified bounded-memory terminating reference laws
even when the approximations themselves have unrestricted
public memory.
