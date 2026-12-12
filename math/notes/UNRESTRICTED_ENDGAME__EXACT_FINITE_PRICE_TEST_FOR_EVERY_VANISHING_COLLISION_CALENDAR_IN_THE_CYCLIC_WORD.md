# Exact finite-price test for every vanishing-collision calendar in the cyclic word

Take the strict cyclic singleton hypotheses and six positive joining
increments of the [collision-coloring theorem](CONSTRUCTIVE_FIN4__ONLY_THE_CYCLIC_CHILD_CAN_HAVE_VANISHING_COLLISIONS.md),
including an invertible full singleton matrix, a hostile donor in
the observer row, strict foreign singleton comparisons, and at least
one positive original own singleton. In particular these hypotheses
apply to the potentially failing W1 and W15 magnitudes in the
stated placements. Assume the three favorable core joining
increments are negative, and all three observer singleton joining
increments are strictly negative. No other joining signs or higher
passive receipts are needed. In particular the theorem applies to
both strict words of the
[no-sure comparison](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md).
Use the actual finite entries of the given table, with no common
observer scale or asymptotic price requirement.

Let $p_h\in(0,1)$ be the hazard in phase $h$ of the canonical
three-child solo tour with aggregate hazards determined by the
three cyclic balance equations. Let $V_h$ be the observer's
centered payoff starting at that phase. Thus
$V_h=p_hG_{oh}+(1-p_h)V_{h+1}$; these values use just the given
singleton comparisons. Put $a_h=-d_o(h)>0$. Write $u$ for the
child who finds donor $h$ adverse, with receipt $-k_u<0$ and joining
increment $M_u>0$.

There exists a sequence of private calendars whose full terminal
regret and total probability of a simultaneous first exit both
tend to zero **if and only if**, in every phase,
$$
\boxed{\quad
 M_u>k_u\ \Longrightarrow\ V_h\ge0,\qquad
 (1-p_h)V_{h+1}+a_h p_h\min(1,k_u/M_u)\ge0 .
 \quad}                                                       \tag{1}
$$
All inequalities are weak as displayed, including at a zero observer
value or exactly the critical final price. If they hold, one obtains
an original signed uniform-equilibrium payoff with no prescribed
simultaneous exits. If they fail, there is a table-dependent positive
lower bound on regret plus collision probability over **all** original
calendars. In particular every sufficiently accurate original
profile, if such profiles exist, has a single actual date with a
positive lower bound on collision probability.

### Necessity on actual calendars

By the [signed compactness and chronology result](CONSTRUCTIVE_FIN4__ONLY_THE_CYCLIC_CHILD_CAN_HAVE_VANISHING_COLLISIONS.md),
a limiting vanishing-regret and vanishing-collision sequence has
an infinite canonical core tail in unconditional first-exit mass
time. We use a complete phase strictly after the initial run,
whose length need not have been canonical. Normalize its remaining
mass at the phase start to one. For an actual limiting solo date
with mass $d>0$ after $s$ of this phase's mass, the three waiting
rows have unnormalized remaining values
$$
      k_u s,\qquad f_v(p_h-s),\qquad V_h-G_{oh}s
$$
for the adverse child, favorable child, and observer, respectively.
These follow from their canonical phase-start values $0,f_vp_h,V_h$
and the receipts on donor $h$. The pure deadline comparisons at
this date include
$$
    (M_u-k_u)d\le k_u s,\qquad
    (G_{oh}-a_h)d+G_{oh}s\le V_h .                            \tag{2}
$$

If $V_h<0$, the physical compactness inequality gives a genuine
first date of positive mass at the phase start, whence (2) at
$s=0$ forces $M_u\le k_u$. For the second comparison in (1)
there is nothing to prove if $V_{h+1}\ge0$. Otherwise the mass
coordinate at the *next* phase start has strictly negative remaining
observer value: this phase has strictly positive survival. In a
neighborhood of that boundary all physical date starts have mass
bounded below, since an arbitrarily small date would allow a
deadline earning arbitrarily close to zero. As detailed in the
[physical mass compactness proof](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#compactness-on-the-first-exit-mass-interval),
only finitely many limiting date intervals can meet that local
neighborhood. Hence there is an actual limiting **last** date
of the preceding color, ending at the boundary, with $d=p_h-s>0$.
This uses no assumption that the original calendars switch on
bounded calendar dates.

Write
$$
                 s_*=p_h[1-\min(1,k_u/M_u)] .
$$
The adverse last-date inequality in (2) gives $s\ge s_*$, even
when $s_*=0$. The observer's last-date inequality gives
$a_hs\le V_h-(G_{oh}-a_h)p_h$. Combining these and using the
phase recursion gives the second inequality of (1). When (1)
fails, absence of a joint zero sequence yields a positive infimum
of the sum. A positive lower bound on total collision probability
gives one on a single date: some pair accounts for at least one
sixth of the total, and Cauchy–Schwarz on its two independent
clock-atom sequences bounds the sum of the square roots of its
per-date first-exit probabilities by one.

### Finite schedules at equality

If $M_u\le k_u$ use just the full phase $d=p_h$. Its adverse
comparison is automatic, and (2) for the observer is precisely
(1) with $s_*=0$. The favorable child earns at most
$(f_v+d_v(h))d\le f_v(p_h-s)$ at any date of any subdivision
since the joining increment is negative. The actual donor is
indifferent.

If $M_u>k_u$, set $\alpha=k_u/(M_u-k_u)>0$, so
$s_*=p_h/(1+\alpha)$. Given any positive integer $N$ use a
first step of mass $s_1=s_*/(1+\alpha)^N$, followed by successive
steps $d=\alpha s$ from $s=s_1$ through $s=s_*$ inclusive. The
last step lands exactly at $p_h$. Each physical conditional hazard
is $d/(1-s)$, strictly below one. Every positive-start step makes
the adverse constraint an equality. In the observer comparison
its left side is the affine expression
$[G_{oh}+(G_{oh}-a_h)\alpha]s$. At zero it is at most $V_h$
by (1), and at $s_*$ it is at most $V_h$ by the second inequality
in (1). Hence the observer obeys throughout. The first seed costs
at most a fixed multiple of $s_1$, which tends to zero. These
arguments do not divide by $a_h-G_{oh}$ and handle both signs
and zero of that difference.

Repeat the three finite phase schedules. At any pure deadline
there is just the one local comparison (agree to wait before the
deadline), and every core participant's prescribed mixing is
indifferent at its own dates. Dividing by $1-s\ge1-p_h$ gives
uniformly vanishing error. Every unilateral replacement faces
geometric rival absorption over full tours, so Never and the
signed sufficiently long horizon comparisons follow. Every
subdivision has exactly the same honest first-exit coalition
distribution and the same original target. As $a_h$ becomes
large condition (1) reduces to the
[earlier large-loss test](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#exactly-when-subdivisions-of-the-cyclic-three-player-child-pay);
the added final-date test is material at finite observer prices.
This equivalence characterizes collision-free approximations,
not existence of arbitrary uniform equilibria on the complementary
tables.

## Every remaining singleton join can have either sign

Retain the singleton monetary hypotheses and just the six strictly positive joins in the collision-coloring theorem. Preassign the remaining twenty-two joining increments and all sixteen higher passive receipts arbitrarily. The same equivalence has the following form. In each phase set
$$
 E=V_h-p_hG_{oh}=(1-p_h)V_{h+1},\qquad
 J=G_{oh}+d_o(h),\qquad \lambda=\frac{f_v}{\max(f_v,f_v+d_v(h))}.
$$
Here $v$ is the favorable recipient of donor $h$. Put $p=p_h$, $V=V_h$, $g=G_{oh}$, $M=M_u$, $k=k_u$. There exist original low-regret profiles with vanishing collision probability exactly when every phase satisfies both implications
$$
\begin{split}
 V<0&\quad\Longrightarrow\quad M\le k\quad\text{and}\quad J\lambda p\le V,\\
 E<0&\quad\Longrightarrow\quad d_v(h)\le0\quad\text{and}\quad
 E-d_o(h)p\min(1,k/M)\ge0 .
\end{split}                                                     \tag{3}
$$
Every such table has an original signed uniform-equilibrium payoff. A failed test forces a material simultaneous first exit at one actual date in every sufficiently accurate original calendar. This applies to the actual finite prices, regardless of how the other sixteen joining increments against multiple rivals enter colliding profiles.

At mass $s$ any true limiting atom of size $d$ obeys the adverse and observer comparisons (2), with the observer expression $Jd+gs\le V$. The favorable comparison is exactly $d\le\lambda(p-s)$ after incorporating $d\le p-s$. If $V<0$, the first atom forces $M\le k$, $J<0$, and $J\lambda p\le V$. If $E<0$, the last atom forces $\lambda=1$. Its observer guard is $d_o(h)d\le E$, so $d_o(h)<0$. Its adverse guard requires $d\le p\min(1,k/M)$, which gives the second inequality in (3).

For sufficiency, if $V,E\ge0$ the observer's remaining unnormalized value $V-gs$ is nonnegative throughout. Both quiet core values are nonnegative as well. Subdividing into equal masses of vanishing mesh bounds every local deadline gain by a constant times the mesh. If $V<0$ and $\lambda=1$, use the full phase: the adverse and favorable rows are paid and $Jp\le V$. If $V<0$ and $\lambda<1$, (3) requires $E\ge0$. Starting with $s=0$, take successive masses $d=\lambda(p-s)$. The adverse row is paid since $M\le k$, the favorable row is paid by construction, and $J\lambda(p-s)+gs\le V$ by affinity and its values at $s=0,p$. Stop after $N$ steps and take the vanishing residual as the final step. At that step the favorable overrun is at most a constant times the residual and the observer overrun is at most $\max(0,d_o(h))$ times the residual since $E\ge0$. Lastly, if $V\ge0$ and $E<0$, the favorable join is nonpositive and $d_o(h)<0$. The full step for $M\le k$ or the preceding increasing geometric construction for $M>k$ pays the phase up to its vanishing initial seed error. These cases include zero boundary values. Conditional errors divide by at most the fixed reciprocal $1/(1-p)$. On the path to any unilateral deadline the player's earlier prescribed active dates were indifferent, and its quiet dates prescribed waiting. Only the deadline's error is charged. The same geometric rival survival and common original target apply to all these finite subdivisions.

## A finite observer price separating two kinds of equilibrium on one fixed word

Use the first printed core calibration of the [stationary rectangle](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md): core higher passive receipts $-100$, core joins $M_h,-1,-1/1000,1,1,1,1/1000$ in its displayed order. Choose $0<M_h\le1$ independently, the printed W1 observer singleton comparison row $(-1,-1,3)$, all four original own levels one and arbitrary observer higher passive prices. Choose all seven observer joining increments strictly negative with $a_3=-d_o(3)>0$, keeping the other six fixed. Every table on this entire axis has a stationary equilibrium with three proper core players and a quiet or proper observer. Arbitrarily accurate profiles with a sure opening are excluded throughout.

The three phase-start observer values are $(-3,1,9)/7$ and each hazard is $1/2$. Phase 1 starts negative, its full-step observer offer is $(-1-a_1)/2<-3/7$, and its adverse gain is at most one. Phases 2 and 3 start positive. Only the end of phase 3 is negative. Its last-atom test is exactly $a_3\ge3/7$. Thus for $0<a_3<3/7$ **every** sufficiently accurate profile has a material collision, while $a_3=3/7$ and every larger $a_3$ admit the exact zero-collision three-date equilibrium on this same original family. All other entries and the three core gains can be held fixed across the transition. This finite-price obstruction survives even when no adverse gain exceeds its adverse singleton loss.

There is also an overlap with a dynamic producer with all thirty-two higher data arbitrary. Take the printed W1 singleton matrix, positive own levels, arbitrary six positive chronology joins with $d_3(0)>1$ and $d_3(1)>1$, and $d_1(3)<0$. The [growing-pair construction](CONSTRUCTIVE_FIN4__A_GROWING_PAIR_BEFORE_AN_OBSERVER_PULSE_ON_W1.md#supplied-singleton-receipts-with-one-negative-observer-phase) pays each such original table for $d_o(3)$ sufficiently negative followed by $d_o(1)$ sufficiently negative. All sixteen multiple-rival joins, all sixteen higher passives, the remaining two favorable singleton joins, and the observer join at donor 2 may be supplied before both thresholds without a sign or size restriction. On every one of these same finite tables, phase 1 has $V=-3/7<0$ and $M_3>1=k_3$. Thus every arbitrarily accurate profile requires a material collision. The thresholds in this example construct a payoff on the failing side of (3); the necessity of material collision already holds at every finite observer price. In the full criterion, favorable and observer singleton increments with arbitrary signs enter (3) explicitly. Every higher passive receipt and every multiple-rival joining increment drops out of (3).
