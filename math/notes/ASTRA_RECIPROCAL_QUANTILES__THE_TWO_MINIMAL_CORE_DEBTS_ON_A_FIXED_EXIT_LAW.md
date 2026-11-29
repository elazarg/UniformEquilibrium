# The two minimal core debts at a fixed W2 singleton exit law

In the W2 labels take the reciprocal core 1,3 with $G_{13},G_{31}>0$,
and use rewards centered at each owner's singleton. Fix $0<x<1$ and
a limiting first-exit distribution giving probabilities $x,1-x$ to the two
respective core singletons. Over the full compact carrier of four-finite
private calendars with that distribution, the Pareto-minimal pairs of native
full debts in coordinates 1,3 are precisely
$$
 (xG_{13},0),\qquad (0,(1-x)G_{31}).
$$
The prescribed payoffs of all four players are fixed by that distribution.
The optimization concerns the two displayed debts, allowing arbitrary leaf
debts and arbitrary unreached private plans. The ordered clocks attaining
the two corners were given in the [common-payoff construction](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md#two-tails-with-exactly-the-same-payoff-and-disjoint-debtor-sets).
The lower bound here applies to every independent implementation of the same
exit law.

## A finite estimate including earlier leaf plans

For a single independent calendar let $p_1,p_3$ denote its two prescribed
core singleton probabilities and put $e=1-p_1-p_3$, including Never in the
remainder. Bound absolute native rewards by $M$, including zero at Never.
Take $0<d<1$ with $e<d^2$. Some core clock has a finite date by which it
quits with private probability at least $1-d$: otherwise the probability
both cores never quit is at least $d^2$. Take the earliest such date $t$
for either core and choose a qualifying core $j$; let $i$ be its mate.
Both core clocks survive strictly earlier dates with probability greater
than $d$ each. If either leaf plans to quit by $t$ and both cores survive
strictly earlier dates, a leaf participates in the prescribed first exit,
including ties at $t$. Independence gives
$$
 \Pr(\min(T_0,T_2)\le t)\le e/d^2 .
$$
Under the deviation of $i$ to Never, the event $T_j\le t$ and
$\min(T_0,T_2)>t$ pays $G_{ij}$. Its probability is at least
$1-d-e/d^2$. The full cap is therefore at least
$G_{ij}-(M+G_{ij})(d+e/d^2)$ and the prescription at most
$p_jG_{ij}+Me$. Consequently **one of the two owners** satisfies
$$
 d_i\ge p_iG_{ij}-(M+G_{ij})(d+e/d^2)-Me .
$$
The selected owner is allowed to vary with the calendar. As $e$ tends to
zero choose $d$ tending to zero with $e/d^2$ tending to zero, then extract
the same owner on a subsequence. The bound also applies when $e=0$ by taking
$d$ arbitrarily small. Every attainable limiting pair therefore dominates
one of the two stated corners. Nonnegativity of each debt and actual
attainment of the incomparable corners prove the Pareto assertion. In
particular every positive weighted sum has minimum equal to the smaller
of its two values at those corners.

## Independent implementations between the corners

All points on the two line segments joining the corners through
$(xG_{13},(1-x)G_{31})$ occur on the same exit-law fiber. To see one
segment, order four disjoint blocks. Give core 1 unconditional private mass
$x$ on the first block and core 3 all its mass on the second. Put a further
fraction $r$ of the remaining core 1 mass on the third block, for any
$0\le r\le1$. A hostile leaf for 3 quits on the fourth block. Place remaining
private masses on still later dates so all four clocks are individually
finite. Spread each of the first four blocks' masses uniformly on a number
of dates tending to infinity. All changes to the third block are invisible
on prescription. In the limit core 1 receives $G_{13}$ by waiting, and no
deadline earns more since the only rival possibly first is 3, with vanishing
largest atom. Core 3 obtains $[x+(1-x)r]G_{31}$ by waiting until just after
the third block and then quitting before the hostile leaf. No earlier
deadline earns more; after the third block its remaining possible rival-first
payoff is the negative hostile singleton, with at most vanishing tie error
for a forced deadline. There is a vacant date for the intervening test.
The two full debts are therefore $xG_{13}$ and $(1-x)rG_{31}$.
Both leaves also keep their full original caps throughout this segment: under either leaf deviation the sure second-block clock still cuts off the third block. Reflect the order for the other segment. These constructions do not require
a public draw or any condition on higher rewards.

The same argument works for any two strictly reciprocal players with a
hostile outsider for each possible late mover. It leaves open equilibria
using other prescribed exits, including rare exits whose payoffs vary
across a sequence of reward tables. The bound holds at one fixed table.
