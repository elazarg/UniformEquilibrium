# Checking quiet guards at a return and refining its calendar

Astra Program Review. Ordinary proof for review. This gives a sufficient
local condition for refining an approximate cycle into arbitrarily
accurate finite calendars. It also allows unbounded positive joining
offers coupled to unbounded passive losses on the
[mixed sector](ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET.md).
No Lean checks ran. The relevant endpoint inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
All constants in the asymptotic conclusions may depend on the fixed table.

## A sufficient certificate

Four independent behavioral players have arbitrary finite signed rewards
at the first nonempty exit, zero live rewards and zero on AllNever.
Subtract own singleton levels on nonempty exits to get centered rewards
$Z_i(S)$, and write $G_{ij}=Z_i(\{j\})$. Work in reverse chronological
order, prepending rows with independent hazards and assigning each
output by expectation using the input on a blank.

Use a compact rectangle of parameters. Start from a continuous proposed
value and prepend a fixed finite number of solo blocks followed by rows
indexed by the positive integers. Require the following.

* Each solo block has aggregate hazard in $(0,1)$, its owner starts at
  zero, and both endpoints are nonnegative. Every nonowner has either
  a nonzero singleton receipt on the acting owner or strictly positive
  value at both endpoints. At least two different owners have blocks.
* All outputs and probabilities are continuous for each finite step.
  The sum of hazards after step N is at most $C\rho^N$ uniformly,
  $0<\rho<1$. Thus the limiting return is continuous, with truncation
  error bounded by twice an absolute centered value bound times
  $C\rho^N$. Assume return equality with the starting value amounts to
  one continuous equation per parameter, each with strictly opposite
  signs on its two faces. These signs can be checked with finite prefixes
  and tail bounds, e.g. using the corresponding error margin for affine
  functions of the return.
* In the indexed rows every proper mover is indifferent, sure movers
  prefer quitting weakly, and all quiet players prefer waiting weakly,
  with the following exception. One fixed player i can stay quiet
  throughout these rows with the guard deferred to the next test.

Here is a scalar test for the exception. Let $U_0$ be the value after
the solos and $T$ the starting value of i. Write the successive values as
$$
 U_j=L_j U_{j-1}+P_j-\Delta_j,\qquad
 0<L_j\le1,\quad \Delta_j\ge0 .
$$
Here $L_j$ is blank probability and $P_j$ is a reference passive
numerator. Take both passive series absolutely summable. Let
$U_\infty^0$ be the limit with losses omitted, keeping the hazards.
Assume at every possible return that for every $j\ge1$
$$
 \prod_{k>j}L_k\ge\lambda>0,\quad U_\infty^0-T\le D,\quad
 T-\sum_{k>j}(P_k)^+\ge V>0,\quad
 Q_j\le E+\theta\Delta_j,\quad E+\theta D/\lambda\le V ,
$$
where $Q_j$ is the immediate quit offer and $D,\theta\ge0$. Bounds may
depend on the parameter. Indeed on a return,
$$
 \lambda\Delta_j\le U_\infty^0-T,\qquad
 (\prod_{k>j}L_k)U_j\ge T-\sum_{k>j}(P_k)^+ .
$$
Thus $U_j\ge V\ge Q_j$. This checks the actual guard even if there
are enormous violations elsewhere on the rectangle. A return exists
by Brouwer applied to adding the suitably oriented residuals to the
parameters and projecting back to their intervals. Fix one such point.

## Refinement and physical play

For every small $h=1/n$ there is a closed walk of cost/mass
$O(h\log(1/h))$ on the [four-value graph](ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md#the-graph),
with $O(\log(1/h))$ edges. The walk uses raw rewards, translating
annotations back by own singleton levels. No normality, genericity or
sure-root hypothesis is needed here. The finite unrounded periods of
the same order of length give the fixed starting target plus own
levels with error $O(h)$ against all behavioral changes at all
sufficiently long finite horizons.

Truncate the indexed rows to tail mass at most h. For each solo j of
aggregate p, parametrize its prepend operation by cumulative absorption
$t\in[0,p]$. The nonowner value
$w_i(t)=(1-t)w_i(0)+tG_{ij}$ is bounded below by
$c\min(t,p-t)$ for some $c>0$ since it is affine, nonnegative and
not identically zero. A step from t to u has hazard $(u-t)/(1-t)$
and quit offer at most $K(u-t)$ for a common finite $K\ge1$ by
the bound on $Z_i(\{i,j\})$ and $1-t\ge1-p$. Split each half of
$[0,p]$ into dyadic intervals toward its nearest endpoint until the
remaining end interval has length at most $h/K$. Subdivide each
nonterminal interval into at least $K/c$ equal parts using a fixed
integer. Its length before subdivision equals its least distance to
an endpoint. Thus at u the waiting value covers the offer, except on
the two end intervals where shortfall is at most h. The acting owner
is exactly indifferent throughout. This uses logarithmically many dates.

The annotated seam has error $O(h)$. Values at a closed return lie
within the raw reward box after translation, by interpolation around
a cycle of strictly positive absorption. Rounding hazards up and values
to nearest grid and correcting to the next rounded annotation costs
$O(h)$ per row by the [rounding estimate](ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md#counting-and-rounding),
including a bounded number of correction edges. The seam costs $O(h)$
too. Total mass is at least one fixed solo aggregate.

For play repeat the unrounded dates in chronological order. Each player
faces fixed positive rival absorption per period. Therefore survival
through k periods under any deviation is bounded by $r^k$ for fixed
$r<1$. Against a deterministic deadline, waiting through each prior
row is weakly dominated in value by its annotation, up to the repeated
seam error, and the final offer costs at most h extra once. Never
follows by a limit. The prescribed strategy satisfies equality up to
the seam, whose total cost is $O(h)/(1-r)$. This comparison uses the
starting annotation at the seam within $O(h)$ of the actual first
annotation. Every behavioral deviation mixes such deadlines along
the unique continuing history. Survival gives uniform convergence to
terminal payoffs for each fixed period, including for the deviations.
This proves the asserted accuracy and hence a uniform-equilibrium
payoff. The rectangle and the tail estimates supply substantive
hypotheses beyond a single small graph ratio.

## A family with no upper bound on joint joining prices

Use precisely the [mixed sector data](ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET.md#data-and-preparation),
including the full ranges of $a,b,c$ there, with these replacements.
In rows $0,1,3$ leave all nonsingleton entries involving 2 arbitrary.
For each $\varnothing\ne S\subseteq\{0,1,3\}$ put
$P(S)=\sum_{k\in S}G_{2k}$ and choose finite $D_S\ge0$ independently,
zero for singletons. Allow
$$
 Z_2(S)=P(S)-D_S,\qquad
 Z_2(S\cup\{2\})\le -P(S)+.01+D_S/20 .
$$
In particular each of the four joining prices against two or more
rivals can be arbitrarily high with sufficient corresponding passive
loss. Every such table has the conclusions above. The previous open
neighborhood statement alone gives no such magnitude range.

Here are the details using the source estimates. Use its same three
solo preparations, triple/pair choice and parameter $0<p\le.09$,
$0\le z/p\le.001$. The active ties and all tests except quiet 2 are
unchanged, as are $A_\infty$ and the other active limits. The solo
split lemma applies since all off-diagonal singleton entries are
nonzero. Let $x,y,r$ be hazards of 0,1,3 respectively, with $x=0$
on pairs. Now $P_j=x+3y-5r$ and $\Delta_j$ is the expectation of
$D_S$ over the quitting set (zero on blank). The total losses are
$O(p^2)$ for each fixed table since total hazards are $O(p)$ by
the source geometric bounds, and each loss requires two exits.
Therefore the strict small-p crossing of $U_\infty-T$ survives at a
sufficiently small common positive lower endpoint. The upper crossing
at $.09$ only improves. The two z-face signs are unchanged. All tails
are uniformly geometric on this rectangle by the bounded switch time
and subsequent pair contraction. This proves existence of a return
without yet testing 2's offers.

Use the source notation $d_0<3.668p$, $d_*<.000032d_0$,
$l\le14p/30$, $T=5p/(1-p)$. The product of blank probabilities on
triples exceeds $.18$ and on pairs is at least
$\exp(-1.45d_*)$, hence take $\lambda=.179$. The reference return
satisfies
$$
 U_\infty^0-T\le l+1.49d_0+15d_*-5p<.94p .
$$
On triples $P_j=2.5m+3.5x-5r\le2.5m$ for $m=1.2y-x$,
since $x\le1.009r$. As $d'=(1-x)(1-y)d-m$, the sum of m
after the first triple is at most $.501d_0$. All pair positive
numerators sum to at most $3\sum Y<2.55d_*$, Y the odds of 1.
Thus after **any** indexed row the remaining positive numerators
sum to at most $2.5(.501)d_0+2.55d_*<4.60p$. Use $V=.40p$.

On triples $P_j>0$ and $x+y+r\le3(.727)d_0<8.01p$.
On pairs $-P_j\le5r$ and $y+r\le1.45d_*$. Hence
$$
 Q_j\le-P_j+.01(x+y+r)+\Delta_j/20
 \le .081p+\Delta_j/20 .
$$
The test holds since $.081+.94/(20\cdot.179)<.40$. This proves all
claims without assuming that waiting is optimal during the parameter
search.

For a concrete check take $a=b=.01$, $c=.00001$ and $D_{01}=10^6$,
all other losses zero, with row 2 offers at their upper bounds. At
$p=.09$ the first triple has $d_0>.28$, $r\ge d_0/25$, $x\ge r$
by $B=0$, $y\ge1.975r$ and $r\le.14$. Thus
$\Delta_1=10^6xy(1-r)>210$. The waiting value is below $4+1-210$
and the immediate offer is above $-4+210/20$. Requiring guards
everywhere on this rectangle would reject the construction. At any
true return $d_0>3p$ by its preparation formula, so
$.024\cdot10^6p^2<\Delta_1\le .94p/.179$, forcing $p<.00022$.
This does not exclude other equilibrium mechanisms for the table.
It remains open whether such quiet-owner comparisons can handle
uncoupled large positive joining prices on arbitrary signed inputs.
