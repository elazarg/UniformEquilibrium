# A class-12 return from three spectator faces

Ordinary proof with an [independent review](../feedback/CODEX_CLASS_TOPOLOGY__RETURN_FROM_THREE_SPECTATOR_FACES__BY_CODEX_CLASS_ALGEBRA.md). This is a sufficient family of
completions, and the unrestricted class remains open. Use the class-12 labels
and native normalization of the [earlier return](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#an-absorbing-return-for-two-constrained-rows-in-class-12).
The target is the original uniform payoff, as defined by
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`). The native reward of
an owner's singleton is zero. Write $G_{ij}$ for its reward from a different
singleton, $Q_i,P_i$ for the stage Quit offer and the passive rival-exit
contribution, and $H_i$ for the probability all rivals wait. A proper rival product permits zero hazards and requires every hazard to be strictly below one.

## Sufficient conditions

The singleton signs by rows are $0--+,-0+-, -+0+, -++0$, and there is a
probability vector $x>0$ with $Gx=c e_1$, $c>0$. Make the following
assumptions on the physical table.

1. Every owner has $\max(P_i,Q_i)≥0$ at every rival product.
2. On proper rival products, $Q_0=P_0$ implies $P_0=0$.
3. Against each of the three nonempty pure rival coalitions contained in
   $\{1,2\}$, owner 0 weakly prefers joining to waiting and owner 3 weakly
   prefers waiting to joining, counting only the rewards on exit.

Then the original game has a uniform-equilibrium payoff, for all original own
singleton levels. In particular the hypotheses allow arbitrary magnitudes of
common nonnegative bonuses to player 3's Quit and Wait rewards on the same
rival coalition of size at least two, above a row already satisfying the conditions. These bonuses preserve the singleton matrix.
The finite Nash selection below supplies one physical stage per block.

## Stage choice

Bound all native rewards in absolute value by $M≥1$. Each owner has native
punishment at most zero by a diffuse hostile singleton. If a Nash stage with
a sure quitter exists at any nonnegative continuation, attach that punishment
for the sole sure quitter if necessary. This gives the usual sure-opening
solution. Assume the contrary. Given a nonnegative continuation $b$ with
$b_0=0$, replace that coordinate by $-e$, and raise $b_3$ by $e>0$.
Choose any independent Nash equilibrium of the resulting finite stage game.
For small enough $e$ these stages have no sure quitter by compactness.
If 0 waits surely, 3 strictly waits by condition 3 and positive continuation.
If 3 waits surely, 0 strictly quits. Thus both 0 and 3 mix properly.
Take a convergent subsequence as $e$ decreases to zero. Waiting is optimal
for everyone at the actual continuation, including a player whose hazard
limits to zero, and 0 and 3 retain their equalities. Write $B_i=P_i+H_i b_i$.
All $B_i$ are nonnegative by condition 1, $B_0=0$ by condition 2, and
$B_3=Q_3≤ M a$ for total physical exit probability $a$. The selected
stage is allowed to be blank.

## Backward iteration

Track caps in $[0,M]^4$, starting at zero. A diffuse solo segment with
total exit probability $t$ leaves the active owner's cap fixed and changes
each other cap from $b_i$ to $(1-t)b_i+tG_{ih}$, provided these
coordinates stay nonnegative. Waiting through it attains those caps. The
active owner's expected loss against its cap continuation is $tb_h$.
All diffuse segments are limits of independent finite pulses. On each such
fixed segment an outsider's gain over waiting is bounded by $M$ times its
largest pulse, as its remaining Wait value is nonnegative.

Fix $0<\tau<1$. A block starts with the previous selected stage output $w$,
so $w_0=0$. If all coordinates are at most $\tau$, prepend an interval of
total hazard exposure $\tau$ in proportions $x$. Over exposure $t$,
the cap of owner $i$ is
$e^{-(1-x_i)t}w_i+(1-e^{-(1-x_i)t})(Gx)_i/(1-x_i)$.
These caps are nonnegative, the cap of 0 stays zero, and on the interval all
caps are at most $(1+M)\tau$ (use the derivative bound on their increase).
The loss against one's optimal wait from following one's own clock is therefore
at most $(1+M)\tau$ times total exit probability. This follows by integrating
the first own quit hazard against survival and the then-current cap.
Finite pulse meshes converge to these formulas by geometric sums.

Next prepend solo 0 until the first of the three spectator caps reaches zero,
allowing zero duration. All three singleton comparisons in column 0 are
strictly negative. If the resulting cap of 3 is at most $\tau$, prepend
solo 3 until 1 hits zero, then solo 1 until 0 hits zero. The signs ensure
all spectator caps stay nonnegative. The only possible loss on these segments
is at most $\tau$ times the exit probability of the solo-3 segment.
If the cap of 3 exceeds $\tau$, skip both legs. In either case the seed
cap of 0 is zero. Finish the block by prepending one selected Nash stage.
The bookkeeping order is reverse physical time.

### Activity and absorption after any deletion

At this fixed $\tau$, the total physical exit probability in any two
consecutive blocks is bounded below by a positive number. Otherwise take
a sequence of such pairs tending to zero activity. The second block input
has $w_3=o(1)$ by the first block's stage bound. The kick cannot occur.
All cap changes in the diffuse segments tend to zero. The two extra legs are
used, and the solo-3 leg ending with 1 at zero implies $w_1=o(1)$.
Since the kick was omitted, $w_2>\tau$ eventually. At the seed, $b_1=0$
and $b_2>\tau/2$. On the small stage the positive continuation forces 2
to wait strictly. Waiting is optimal for 1, so its cap is $P_1≥0$.
If either 0 or 3 had any positive hazard, the strict negative singleton
comparisons $G_{10},G_{13}$ would force $P_1<0$ at sufficiently small
hazards. It remains to exclude a selected stage with those two hazards *both
exactly zero*. Apply the same argument to its perturbed selecting sequence:
2 still waits, 1 still has true zero continuation and waits optimally, and
0 and 3 have strictly positive hazards. This gives the contradiction even
at a blank limit.

Use increasingly long backward iterations. On every window of length $L$
the full survival tends uniformly to zero as $L$ increases. Survival after
deleting any one owner does also. Otherwise on arbitrarily long windows one
owner $h$ could be deleted with surviving probability at least $d>0$.
The cumulative log exposure of all other owners is then bounded by
$-\log d$. Divide each such window into disjoint subwindows of increasing
length, with the number of subwindows also increasing. One of them has
total rival exposure tending to zero. Its full exit probability tends to
one. Take a hostile spectator $i$ of $h$. The tracked cap of $i$
throughout is exactly attained by always waiting with the specified boundary
continuation; hence on these subwindows it converges to $G_{ih}<0$, since
the probability of anybody other than $h$ stopping tends to zero. This
contradicts nonnegativity. These arguments use only the actual sequence of
selected blocks and require no continuity of the reset choice.

The propagated deficit of the prescription relative to its tracked cap has
coefficient equal to full physical survival on every segment. Charge the two
possible imperfect segments at most $(1+M)\tau$ per unit of first-exit
probability on their own segment. The charges telescope after survival
weighting, so each owner loses at most $(1+M)\tau$ over the entire calendar.
Every tracked cap also bounds every stopping deviation with the tracked terminal
continuation. Take a long finite window with all deleted survivals below
$\tau$, then approximate its finitely many diffuse segments to total error
at most $\tau$ for all prescriptions, caps and survivals. For rival clocks
the mesh approximation may be taken along increasing uniform partitions;
the sum of simultaneous-exit errors tends to zero, and an immediate quit
offer on a diffuse date exceeds a nonnegative remaining ideal wait cap by at
most $O(M\,\text{mesh})$. A single stopping deviation exercises this
offer only once. Replace the artificial window boundary by any fixed
independent geometric tail with positive hazards for everyone. The resulting
terminal payoffs and deviation caps differ from those using the artificial
boundary by $O(M\tau)$, as each deviator faces rival absorption on the
window. This profile and all unilateral deviations have uniformly vanishing
late survival. Therefore the usual terminal-to-long-average comparison gives
a uniform approximate equilibrium in original payoff units. Compactness of
the prescribed targets as $\tau$ tends to zero selects one uniform payoff.

## Remaining whole-class obligation

Positive ties of 0 are possible on arbitrary higher rewards, and arbitrary
higher rewards can reverse either follower comparison or permit negative caps.
The argument above supplies no exhaustive consumer of those cases. It uses
the class-12 pattern for an affirmative return on the stated family.
