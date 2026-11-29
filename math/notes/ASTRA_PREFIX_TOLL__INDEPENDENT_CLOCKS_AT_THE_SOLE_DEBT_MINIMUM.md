# Independent prefix clocks at the sole-debt minimum

Ordinary mathematics, unreviewed. On the hypothetical positive-gap branch in canonical
$(2,12,9,6)$, take an unconstrained minimizer of the sole-2 debt on the closed
physical carrier of absorbing native prescriptions. The
[five-pulse analysis](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md)
gives $d_2=d_*>0$, $d_j=0$ for $j\ne2$, all four $b_i>0$, and
$u_2=b_2-d_*>0$. Here $b_i$ is the supremum over unilateral behavioral replies,
$u_i$ the prescribed payoff, and $d_i=b_i-u_i$. Let $|Z_i(S)|\le M$ for all native
absorbing rewards, with own singleton zero. This note bounds the output debts
even when a graft creates additional debtors.

Prepend any finite independent calendar with a common supplied continuation on survival.
Sample each owner's first prospective quit on the public all-Continue history,
using infinity if it never rings in the prefix. The four dates are independent.
Write $p_i$ for their probabilities of being finite, $P=\sum_i p_i$,
and $\alpha=\prod_i(1-p_i)$. For each $i$, its true output debt satisfies

$$d'_i\ge \alpha d_i +p_i\prod_{j\ne i}(1-p_j)b_i
                  -2M p_i\sum_{j\ne i}p_j.$$

Indeed compare obedience with always waiting in the prefix and using an
$\epsilon$-optimal behavioral reply to the fresh suffix. Couple rival dates.
When no clock rings the improvement is at least $d_i-\epsilon$. When only
$i$ rings the improvement is at least $b_i-\epsilon$. If only rivals ring,
the two plays agree through absorption. In the remaining event the payoff change
is at least $-2M$, even if waiting reaches the suffix, since that reply has
expected payoff in the native reward bounds (including zero on eternal play).
Independence and the union bound control this event, and $\epsilon\downarrow0$
gives the display. The true cap dominates this explicit reply. Copying the prefix
and improving only on survival separately gives $d'_i\ge\alpha d_i$.

For $w_2=1$ and $w_j=N>d_*/\min_{j\ne2} b_j$ put
$W=\max(1,N)$ and $\eta=\min(u_2,\min_{j\ne2}(N b_j-d_*))>0$. Then

$$\sum_i w_i d'_i\ge d_*+\eta P-3MW P^2.$$

Use $\alpha\ge1-P$ and $\prod_{j\ne i}(1-p_j)\ge1-\sum_{j\ne i}p_j$.
The linear coefficient of $p_i$ is $w_i b_i-d_*$; the two quadratic errors
together are at most $3MW\sum_i p_i\sum_{j\ne i}p_j\le3MWP^2$.
Consequently a positive-exposure prefix returning weighted debt at or below
$d_*$ requires $P\ge\eta/(3MW)$. This bound is uniform in the number of dates.

For a physical limit source apply the estimate before passage to the limit,
retaining $\alpha\sum_i w_i d_i$ as its input term. Each approximant has a
fresh actual absorbing suffix and actual unrestricted caps. Compact subsequences
of the output pairs and the four probabilities suffice, even for varying
calendars. This yields the stated weak inequalities at the limit. For a fixed
positive limiting exposure below the threshold the strict excess persists.
No strict excess follows merely from exposure tending to zero.

The [occupation calculation](ASTRA_AMORTIZATION__PHYSICAL_FACE_RETURNS_AND_OCCUPATION_ON_WITNESS_TWENTY_ONE.md)
controls block charges at faces with zero caps. Its start need not be this minimizer.
The five-pulse calculation at this minimizer already gives a strictly higher
sole debt on the first child-cap boundary. The inequality above also rules out
short returns that leave child debts, measured with the stated weights. A
complementary return with macroscopic exposure and controlled unrestricted caps
from the selected source remains open. Neither the bound nor the face occupation
formula constructs such a return.

The original fixed-target statement is `quittingUniformEquilibriumPayoffConjecture`
([Basic.lean](../../UniformEquilibrium/Quitting/Conjecture/Basic.lean)); its
terminal all-errors equivalence is
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
These declarations specify the downstream target. This prefix estimate was not checked in Lean.
