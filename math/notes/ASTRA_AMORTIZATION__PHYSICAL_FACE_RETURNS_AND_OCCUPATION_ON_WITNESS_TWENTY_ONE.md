# Physical face returns and occupation on lexicographic witness 21

Ordinary mathematics, unreviewed. Under hypothetical failure in canonical
$(2,12,9,6)$, one can accumulate arbitrarily large sums of block absorption
probabilities while returning to physical states with the same sole debtor.
The cost of these blocks need not vanish. A positive average charge is
necessary, with the explicit accounting below. The original class is open.

Use the magnitudes, native rewards, closed physical carrier and positive
one-debtor floor $m$ of the [five-pulse analysis](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md).
Write $u$ for a prescribed payoff and $b$ for its unrestricted cap; only
owner 2 may have debt $d=b_2-u_2$. Fix $M\ge1$ bounding all native rewards.
Use the [triangular return](CODEX_CLASS_RENEWAL__DEBT_FREE_TRIANGLE_RETURN_OR_THREE_ZERO_CAPS.md),
including its positive-exposure argument. Write $F$ for the nonnegative
cap face $b_0=b_3=0$, together with the nonnegative face $b_0=b_1=b_2=0$
if $R=ABC/(abc)<1$. The five-pulse source lies in $F$.

## A positive-exposure transition from every physical point of F

At $b_0=b_3=0$, $b_1,b_2>0$, the negative-pair result supplies a nonblank
exact cap-Nash head. At $b_0=b_1=b_2=0$, $b_3>0$, use the three-zero
word in the triangular return. At $b_0=b_2=b_3=0$, $b_1>0$, that same
argument applies with active triple $(0,2,3)$. Indeed choose $w_2=1$,
$w_3>C/e$ and $w_0>\max(Kw_3/a,D/g)$. Its three column products
$C-ew_3,-aw_0+Kw_3,-gw_0+D$ are strictly negative. The strictly positive
remaining cap excludes owner 1 during the small-exposure calculation.
In both three-zero cases, replay the word at the true input and take a
convergent subsequence of output, survival, and coalition exit masses.
The output debt is exactly the surviving fraction times the input debt:
the upper bound differs by a vanishing terminal perturbation and a
deviator can always copy the prefix and switch at its end. Child debts stay
zero. Prepend exact cap-Nash stages until the caps are nonnegative, using
the limiting word if necessary as in the five-pulse analysis. Under the gap
the accumulated survival is positive. Denote the resulting cap by $B$.

Prepend 2 of mass $x=B_0/a$ relative to this unit suffix, then 0 up to
the first 1 or 3 hit. The triangular return handles a 1 hit, to either
destination in $F$. Every subsequent pulse is uncharged. If $T$ is the total
mass including the unit suffix and these pulses, the sole charge of the
entire block is $k=x B_2/T$. Thus for its whole survival $s$ one has
$d'=s d+k$. The quantity $x/T$ is the actual probability of exit in the
charged pulse, including dilution by every earlier pulse. In particular
$0\le k\le M(1-s)$.

The remaining face with $b_0=b_1=b_3=0$ and $b_2>0$ has an entirely
uncharged return: pulse 1 until 2 hits zero (mass $b_2/c$), then 2
until 0 hits zero, then 0 and the triangle just as above. Every mover
starts at zero; no spectator clips. This gives $s<1$ and $k=0$.

If all four caps vanish, prepend a short independent exponential race with
rates $p=G^{-1}e_2/\|G^{-1}e_2\|_1$. Writing $Gp=\gamma e_2$, the
deleted-rival wait cap during backward exposure $t$ is zero off 2 and
$\gamma(1-e^{-(1-p_2)t})/(1-p_2)$ at 2. These are full caps because the
rival reward rate is nonnegative in every row and immediate solo stopping
gives zero. The race thus outputs a point of the preceding face and can
itself serve as the complete block. The prescribed payoff carried from the
suffix is $e^{-t}u+(1-e^{-t})Gp$. The excess of the new debt over $e^{-t}d$
is $k=\gamma[(1-e^{-(1-p_2)t})/(1-p_2)-(1-e^{-t})]$. This is
nonnegative and $O(t^2)$. Choose $t>0$ so $k/(1-e^{-t})<m/2$.
Independent binning gives actual finite prefixes with vanishing tie error
and the same suffix, since rival and deviator collision bounds are uniform
over pure deadlines. All limiting states above are in the closed physical
carrier. These claims concern limits of physical prescriptions.

## Averaging across changing states

For each block write $h=1-s>0$, and let $v$ be its expected native reward
conditional on exiting. This data is retained by compact subsequences also
for limiting blocks. The exact increments are $u'-u=h(v-u)$ and
$d'-d=k-hd$. As both 0 caps vanish and 0 is obedient, $v_0=0$ on each
block. Thus its total exit distribution, including joint coalitions, has
exactly zero row-0 native mean.

There exist strings of these transitions, allowing countable limiting
junctions, with arbitrarily large $\sum h$. To see this, continue as long
as $\sum h<N$ for any fixed $N$. At a countable limit with bounded sum,
the $u,d$ coordinates converge, by the increment bounds $2Mh$ and $3Mh$.
The sole-debtor carrier over $F$ is closed and all caps are recovered from
$u,d$. Restart at this physical limit. This recursion must pass $N$
(or reach it at a limit), since a bounded sum of strictly positive reals
has only countably many nonzero terms, precluding continuation through all
countable ordinals. This is an existence argument in a compact carrier.
It does not prescribe an ordinal calendar for play. At every limiting
junction the state is already a limit of ordinary physical prescriptions.

Take probability measures on the compact box of features $(u,d,v,k/h)$,
weighting the blocks by $h/\sum h$. Absolute convergence on bounded
segments permits telescoping across every limit. For $N\to\infty$
any weak limit obeys
$$
 \int(v-u)=0,\qquad \int k/h=\int d\ge m.
$$
In particular the charged-pulse blocks must satisfy
$\liminf \sum (x/T)B_2 /\sum h\ge m/2$, with the numerator summing those
blocks only: free returns contribute zero, and all-zero starts at most
$m h/2$. This uses the actual varying intermediate cap and the full mass
of the subsequent return. The signs alone have supplied no upper bound
below this positive floor. In particular the strict negative multipliers
force exposure at their local faces but do not estimate $B_2$ when $B_0$
must be exhausted. That is the unresolved amortization inequality.

The finite-deadline cap and suffix-regret interfaces inspected are
`quittingContinuationBestResponseValue_finiteDeadlineTimingProfile_eq_max`
in [FiniteDeadlineFullReplyCap.lean](../../UniformEquilibrium/Quitting/Terminal/FiniteDeadlineFullReplyCap.lean)
and `quittingPureTimeSuffixRegret_le` in
[SurvivalWeightedSuffixRegret.lean](../../UniformEquilibrium/Quitting/Paths/SurvivalWeightedSuffixRegret.lean).
The [optimistic-default date sum](ASTRA_MINIMAX__OPTIMISTIC_DEFAULT_AND_DATE_SUM_ON_WITNESS_TWENTY_ONE.md)
instead starts with debtor 0. None of these results gives the missing upper bound.
