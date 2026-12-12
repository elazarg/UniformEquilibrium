# Four varying grand receipts on E3

**Ordinary proof with computer-assisted inequalities for review.**
Fix the [E3 receipts on masks 1 through 14](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#the-benchmark),
with zero live and Never rewards. Write the raw mask 15 vector in
player order $(R_0,R_1,R_2,R_3)\in\mathbb R^4$. Either condition below
suffices for an exact terminal Nash profile of period at most four with
one fixed uniform-equilibrium payoff in the original game.

1. Both $R_1,R_3\in[-3/2,-1/2]$, with $R_0,R_2$ arbitrary independently.
2. $R_1\le31$, $R_2\ge88$, $R_3\le89$, and
   $$
   -R_0\ \ge\ \max\{7R_2/5,\ 2R_2|R_1+1|,\ 178|R_3+1|\}.
   $$

The second condition permits simultaneous divergence in four entries
with opposite signs. For example take $(-3n^2,-n,n,-n^2/100)$ for
$n\ge88$. The negative price required of player 0 depends on the
others. The proof does not settle every grand vector.

## A polynomial correction for two more grand entries

Use the masks 15, 13, 7, 14 and notation of the
[crossed proof](ASTRA_INTERMEDIATE_EXISTENCE__A_CROSSED_GRAND_REWARD_PLANE_AT_E3.md#four-dates-for-every-larger-ratio).
For condition 2 put
$$
 a=89/R_2,\qquad b=R_2/(-R_0),\qquad
 c=b(R_1+1),\qquad d=ab(R_3+1).
$$
Then $0<b\le5/7$, $|c|,|d|\le1/2$. At the first date, with hazards
$(X,aY,bZ,W)$, correct the crossed proof's raw Quit offers by
$$
 Q_1\gets Q_1+cXZW,\qquad Q_3\gets Q_3+dXYZ.
$$
These are the grand increments relative to raw receipts $-1$.
The only other exposures of 1 and 3 are as quiet players on the
second and third dates respectively. Test those offers instead at
the upper bounds 31 and 89, adding 32 and 90 times the corresponding
rival triple probabilities. A quiet value uses the forced waiting
offer, so these two upper bounds enter only the quiet guard tests.
All passive numerators and all other Quit expressions stay unchanged.

The [checker](../experiments/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING.py)
adds exactly those four corrections to the reviewed
[crossed return source](../experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_RETURN.cpp).
The two active coefficients are independent closed intervals
$[-1/2,1/2]$. Each interval operation is inclusion-preserving even if
both coefficient intervals are represented by the same C++ variable.
In particular the center residual is enclosed with both coefficients
varying. No derivative in c,d is needed. For each fixed c,d the
mean-value segment holds both fixed and differentiates only in the
13 unknowns and a,b. The same strict self-map and weighted contraction
tests apply with the same dyadic arithmetic and bounds as in the
[crossed review](../feedback/ASTRA_INTERMEDIATE_EXISTENCE__A_CROSSED_GRAND_REWARD_PLANE_AT_E3__BY_SINGLETON_SEMANTICS.md).
The new integer literals 32 and 90 fit the same bounds.
Floating-point suggestions use zero active corrections. Only the
integer checks determine acceptance.

For $a\le1-2^{-11}$ use the physical solution directly. Otherwise
fix b,c,d at their actual values throughout the bridge in a.
For this fixed triple one continuous branch in a crosses from
$Z>0$ to $Z<0$. Use it until the first zero and freeze the whole
profile at the zero thereafter. In the unfrozen case the corrections
are exactly the actual grand increments. In the frozen case both
increments vanish because $Z=0$, even though the actual a may
differ from its frozen value. The quiet guard for 2 only improves
as its grand receipt falls. The quiet guard for 0 is tested at
zero, and the other two guards at their fixed upper bounds. Thus
the selected annotations always solve the original Bellman
comparisons. Every deviation faces at least one positive rival hazard
per period. Iteration gives both attainment and the bound against
all unilateral behavioral deviations. Uniform geometric tails on
each fixed table transfer the same payoff and profile to sufficiently
long expected-average horizons for every positive accuracy.

## Thickening the full crossed plane

For condition 1 use the
[earlier plane](ASTRA_INTERMEDIATE_EXISTENCE__A_COMPLETE_GRAND_REWARD_PLANE_AT_E3.md)
when $R_0\ge28$ and the
[triple calendar](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md#a-different-equilibrium-tolerates-four-independently-unbounded-grand-receipts)
when $R_0\le28$ and $R_2\le88$. The earlier plane also covers
$R_0\ge-7$ with $R_2\ge88$. For $R_0<0$, $R_2\ge88$ and
$-R_0/R_2\ge7/5$, condition 2 holds since $R_2\le7R_2/5$
and $89\le7R_2/5$.

In the remaining ratio range use the crossed stationary degree
argument with its same outer box. Only the complementation tests on
rows 1 and 3 change. The raw grand derivative of each centered field
is $-A_i\prod_{j\ne i}q_j\le0$. Use the lower endpoint $-3/2$
for an upper field bound and the upper endpoint $-1/2$ for a lower
field bound. The checker excludes the same necessary boundary
conditions with these weaker tests. Both homotopies keep the two
actual entries fixed throughout. The local index calculation is
unchanged. The nonblank stationary solution and its uniform payoff
follow as in the crossed proof.

## Reproduction and scope

Run from the root with Python 3 and GCC C++20.

```sh
python3 -B math/experiments/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING.py
```

The stationary counts are 205, 6, 234, 767. The polynomial checks
give 5 bridge cells and 1362 total. The script compiles in a temporary
directory and needs no third-party Python packages. The semantic endpoint
inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
This extension has no Lean certificate. An independent reviewer should
check that holding the two scaled corrections fixed along the bridge
preserves the switch at every actual price. The remaining obstacle is
the regime with multiple very large receipts of comparable size, where
the scaled corrections need not stay bounded.
