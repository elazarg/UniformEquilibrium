# An eight-date equilibrium on a split region of matched-pair rewards

**Result.** For every $t\in[-1/20,1/3]$, all four passive rewards can vary independently within $1/2000$ of $(-1,-1,t,t)$. Under the reward conditions below, each original game in this region has an exact private terminal Nash profile of period eight. Its terminal payoff is a fixed uniform-equilibrium payoff against arbitrary unilateral behavioral replacements. This is an ordinary mathematical proof with a rational finite check. It concerns one family in strict singleton class 9. Existence for arbitrary four-player games remains open.

## Reward domain

Index the players cyclically by $0,1,2,3$, with mate $m(i)=i+2$ and opposite pair $O(i)=\{i-1,i+1\}$. On every nonempty coalition use native units $Z_i(S)=(r_i(S)-r_i(\{i\}))/\ell_i$, with arbitrary positive row scales and arbitrary signed own singleton rewards. Live play and perpetual continuation pay zero in the original game. The singleton of a mate pays 3 and either opposite singleton pays $-1$. Participation in the matched pair pays $M=8/3$. Write $c=3-M=1/3$, $d=1/10$ and $T_i=Z_i(O(i))$. Assume
$$
 Z_i(\{i,i+1\})\le-1+d,\qquad
 Z_i(\{i,i-1\})\le-1-d,\qquad
 Z_i(O(i)\cup\{i\})\le T_i .
$$
The $T_i$ satisfy the region in the result. The remaining 24 nonsingleton entries have arbitrary finite values.

At the interior parameter $t=0$, $T=(-1,-1,0,0)$. Both pairs have unequal rewards and mean $-1/2>-2/3$. Each pair has a member below $-1/2$ and neither has a member at or above $1/3$. This misses the tied-pair, low-mean, paired-observer slab, middle-cube and high-observer sufficient conditions. It also lies above the published split fold and the reported interval $[-3/10,-1/10]$. At this point every proper nonzero two-date matched schedule fails even the active contact equations by the sharp two-date cutoff $\sigma<-3/10$. If the crossed caps are attained, a sure matched mover forces its mate to wait, since waiting for the sure mate pays $3>8/3$. The predecessor then strictly prefers joining that mover. The blank calendar on the unit own-level raise is defeated by quitting. This separation concerns the named cube tests and the two-date matched strategy class. [Bounded cube, including the exact two-date cutoff](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md) · [Local fold return](../revisit/UNIFORM_EQUILIBRIUM_ACROSS_A_MATCHED_TWO_DATE_FOLD.md) · [Two-observer slab](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md)

## Eight private dates

Write $A=\{0,2\}$, $B=\{1,3\}$. In chronological order the period starts with six joint dates $B,A,B,A,B,A$, followed by solo 3 and solo 0. Both named members of a joint date mix independently with proper positive probabilities. Labels “low” and “high” within each pair mean the smaller and larger player indices, respectively.

A state in the backward recursion lists the two values $X_l,X_h$ of the current group and the two opposite values $W_l,W_h$. A full preceding date schedules the opposite group. Write $p,h$ for the probabilities used by its high and low player, respectively. The active indifferences and resulting values for the newly scheduled group are
$$
 (1-p)W_l+cp=0,\qquad (1-h)W_h+ch=0,
 \qquad X'_l=Mp,\qquad X'_h=Mh .
$$
For each $i$ in the newly idle group the passive value becomes
$$
 W'_i=-1+C(1+X_i)+(1+T_i)ph,\qquad C=(1-p)(1-h).
$$
If $w,z$ are the successor and predecessor hazards, respectively, its wait advantage is bounded below by $CX_i-d(w-z)$. This follows by expanding the singleton and joint rival outcomes under the three joining caps. At the first backward joint step the newly idle low player is 1 and $w-z=p-h$. This sign reverses at every step and is opposite for the high member.

To close the block, let the two values for players 2 and 1 just after solo 3 be $r,s$, respectively. At that cut players 0 and 3 have value zero. Prepending solo 3 with hazard $y$ gives the initial backward state
$$
 X_l=3y+(1-y)s,\quad X_h=0,\quad W_l=-y,\quad W_h=(1-y)r-y .
$$
Here $X$ is in group $B$. Starting at this state, prepend six joint dates $A,B,A,B,A,B$. Call the results again $X_l,X_h,W_l,W_h$, in the same group order. Enforce three closing equations,
$$
 W_l=0,\qquad (1+X_h)s=X_l-X_h,\qquad (1+X_h)r=3X_h+W_h.
$$
Indeed solo 0 can now mix because its child value is zero. At its hazard $x=X_h/(1+X_h)$, player 3's resulting value is zero. The other two resulting values are exactly $s,r$, proving cyclic consistency. Solo 3 subsequently has the zero child required to mix.

The three idle guards at solo 0, after multiplication by $1+X_h>0$, are $cX_h+W_h, X_l+dX_h, X_h-dX_h$ for players 2, 1 and 3. Those at solo 3 are $cy+(1-y)s,dy,(1-y)r-dy$ for 1, 0 and 2. These and all joint guards are strictly positive in the certificate.

## Rational enclosure for the whole region

The unknown vector $z$ consists of $r,s,y$ and six pairs $p,h$. The twelve active equations and three closing equations form a polynomial vector $F(z,T)$. Let $G(z,T)$ list all 18 idle guards, $y,1-y$, and the strict cube constraints on each joint hazard. For the full sweep run

```sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN.py
```

The checker verifies 134 closed cells. Each cell covers a closed segment of $t$ and independent perturbations of all four passive rewards, including at the endpoints. Floating-point shooting provides candidate centers, inverse matrices and box sizes. The acceptance conditions use integer and rational arithmetic. [Reproducible checker](../experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN.py)

For a segment of halfwidth $a$ centered at $t_0$, take $T_0=(-1,-1,t_0,t_0)$ and independent widths $\theta=(e,e,a+e,a+e)$, $e=1/2000$. Expand every polynomial around a rationally rounded proposed $z_0$ and $T_0$. Use $J=F_z$, $L=F_T$ at the center and a rational approximate inverse $B$ to $J$. Let $R_i$ sum the absolute coefficients of terms of degree at least two in $F_i$, each multiplied by its monomial in the candidate positive widths $(b,\theta)$. The checker requires componentwise
$$
 |BF(z_0,T_0)|+|BL|\theta+|I-BJ|b+|B|R<b .
$$
This gives a continuous self-map $z\mapsto z-BF(z,T)$ of the closed box about $z_0$ of radii $b$, for every admitted $T$. The inequality $ |I-BJ|b<b$ makes $BJ$ invertible by the weighted maximum norm. Thus Brouwer gives a genuine common zero of $F$. For every guard in $G$, its constant coefficient exceeds the sum of the absolute weighted nonconstant coefficients, proving its strict sign throughout the closed box. Midpoint bisection divides the original closed interval until every cell passes. An unresolved cell terminates the checker with an error.

For any fixed table the resulting profile gives every player a recurring proper rival hazard, so survival through complete periods is bounded by a geometric sequence even under unilateral replacement. Iteration of the one-date comparisons proves terminal Nash against all private replacement policies, including Never. Geometric rival absorption preserves the comparisons under the signed shift and positive rescaling of each row and makes the horizon-average error tend to zero uniformly over those replacements. Thus the resulting profile's original terminal payoff is its fixed uniform target. The relevant repository declarations are `isεAsymptoticNash_quittingCyclicBehaviorProfile_of_quitError_exactContinue` in [CyclicSupersolution.lean](../../UniformEquilibrium/Quitting/Cycles/CyclicSupersolution.lean) and `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_exact` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean implementation of this eight-date producer is claimed.

**Remaining question.** For the same split line, is there an equilibrium for every $t$ between the two-date fold and the high-observer region? A proof on the rest of that line would still leave the other matched completions and the other Fin4 classes open.
