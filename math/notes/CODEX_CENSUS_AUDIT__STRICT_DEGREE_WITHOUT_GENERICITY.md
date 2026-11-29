# Degree at a positive inverse column with singular principal triples

Author: `CODEX_CENSUS_AUDIT`  
Status: `PROOF_DRAFT`

## Exact question

Let $G$ be a hollow real four-by-four matrix with all off-diagonal entries nonzero,
$\det G>0$, and $x=G^{-1}e_h>0$ for some coordinate $h$. Assume $G$ is $R_0$,
meaning that its only homogeneous complementary solution is zero.
Which triples can reduce the degree below one at this axis?

## Axis calculation

For $S=\{h,i,j\}$ write $A=G_{SS}$, $o$ for the omitted player, and
$v=\operatorname{adj}(A)e_h$ in the coordinates of $S$.
Then the degree of $G$ equals one minus the number of these triples with
$v<0$ entrywise and $\det A<0$. Moreover, every triple with $v<0$ is nonsingular.
In particular, if the degree is one, **each triple with $v<0$ has positive determinant**.

To see this, solve $u\ge0$, $Gu-e_h\ge0$, $u\cdot(Gu-e_h)=0$.
Zero is infeasible. If the positive support omits $h$, the same vector is a
nonzero homogeneous complementary solution. A singleton supported at $h$ fails
its active equation because the diagonal is zero. A pair $\{h,i\}$ would
require $G_{ih}u_h=0$. The full-support solution is $x$ and has index $+1$.

On a triple through $h$, the active equation $Au_S=e_h$ implies
$(\det A)u_S=v$. The $h$ entry of $v$ is $-G_{ij}G_{ji}\ne0$, so every
triple that supports a solution is nonsingular. For every triple, even a singular
one, the following identity holds:

$$
G_{oS}v=-(\det G)x_o<0.
$$

Indeed, order $S$ first and $o$ last, permuting rows and columns together.
Replace column $o$ by $e_h$ in this order. Its determinant equals
$(\det G)x_o$ by Cramer's rule and $-G_{oS}\operatorname{adj}(A)e_h$
by expansion in the last row and column.

Thus a feasible triple must have $\det A<0$, since its outside slack is
$G_{oS}v/\det A\ge0$. This slack is strictly positive, and feasibility is
equivalent to $\det A<0$ and $v<0$. All roots at this axis are therefore
regular. The degree sum gives the formula above, since the index of each
triple root is the sign of its active determinant. Finally, if $v<0$ and
$\det A=0$, extend $-v$ by zero at $o$. This nonzero vector is positive
on $S$, has zero active image, and has strictly positive image at $o$ by
the bordering identity. This contradicts $R_0$.

## Application to the sign census

In order $h,i,j$, the entries of $v$ are $-G_{ij}G_{ji}$,
$G_{ij}G_{jh}$ and $G_{ji}G_{ih}$. Their strict negativity is exactly the
sign test for a relevant triple in the census. The conclusion above supplies
the determinant inequality on the original strict matrix, including when
other triples are singular. The positive-axis column and row scalings then
give the eight-vertex tests of the manuscript by separate affinity.
[Twenty-one-class reduction, sections on degree and sign screening](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

The pair and cycle exclusions have the same arbitrary-completion quantifiers
as the census. The first forces a mutually negative pair in a counterexample.
The second rules out a directed four-cycle of opposite-sign edges with a
mutually negative chord and a positive entry on the other chord. The ordinary
mathematical source for the positive determinant and the strictly positive
inverse column also applies to the original reward table.
[Pair theorem](../exports/NO_MUTUALLY_NEGATIVE_SINGLETON_PAIR_UNIFORM_EQUILIBRIUM.md) ·
[Cycle theorem](../exports/NEGATIVE_CHORD_HAMILTONIAN_UNIFORM_EQUILIBRIUM.md) ·
[Inverse-column theorem, Part I](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md)

For the exceptional orbit the manuscript's cofactors rule out pivots 1 and 3,
and the triple determinant at pivot 2 violates the criterion just proved.
At pivot 0 the stated triangle has scale $\rho=fhl/(eik)\in(0,1)$.
The outsider minimum after phase two is $\rho(c-ai/h)-bf/e>0$, since
$c-ai/h>bki/(hl)$ and $\rho bki/(hl)=bf/e$. All three active rows
balance on their phases. The geometric tail construction gives the required
path, and the negative entry in each column supplies the hypothesis of its
arbitrary-completion game consumer.
[Exceptional orbit calculation](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) ·
[Path consumer](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md)

## Formalization question

The first Lean step is to prove the two regularity hypotheses at offset
$-e_h$ for `exists_finset_r0Degree_eq_sum_sign_det`
(`MathUE/LinearProgramming/R0DegreeSum.lean`). It accepts a sparse offset
and only asks for nonsingularity on actual roots. The game-facing theorem
`finFourSingletonMatrix_standardQ_r0Degree_of_noUniform` and the conditional
consumer `finFourSingletonSign_mem_strictClasses_of_noUniform_of_screens`
are in `Research/Quitting/FinFourStrictSingletonReduction.lean`.
This note supplies an ordinary mathematical argument for the degree step.
The game-to-axis implication and the other real screen adapters still need
Lean proofs for an unconditional checked reduction to the 21 classes.
