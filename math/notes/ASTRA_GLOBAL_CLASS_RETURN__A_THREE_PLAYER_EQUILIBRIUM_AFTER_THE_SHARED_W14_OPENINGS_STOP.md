# A three-player equilibrium after the shared W14 openings stop

**Ordinary mathematics, [independently reviewed](../feedback/ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP__BY_ASTRA_ORDERED_DEBT.md).**
Fix any hard W14 singleton matrix, with arbitrary signed own levels.
There is a nonempty open set in the full 44-dimensional space of
higher rewards on which all the following hold.

- No sure first-date quitter works with any physical refusal continuation.
- From the entire closed W14 segment of common diffuse assignments with the
  two observer coordinates zero, every exact backward Nash word has at most
  one nonblank date. Every such nonblank date mixes all four players.
- No pair contains asymptotically all first-exit participants in any
  nearly absorbing sequence with unrestricted regret tending to zero.
- One proper stationary triple gives an exact terminal equilibrium and a
  fixed uniform-equilibrium payoff. The minimum number of possible first
  quitters in the absorbing sense is therefore three.

The earlier [one-step obstruction](ASTRA_DUAL_HEAD__A_COMMON_PROPER_JOINT_OPENING_IN_THE_NEGATIVE_RECIPROCAL_CLASS.md#every-nonblank-head-can-stop-the-recursion-after-one-step)
has a successful sure opening at the true refusal cap. The construction
below rules out that repair and all six pair tests on the same table.
For arbitrary higher rewards, a [separate consequence of a hypothetical
failure](#two-actual-sole-debtor-laws-with-recurring-exits-by-23-at-any-w14-failure)
gives two original sequences on which the same exact pair 23 recurs and
only core owner 0 or 1 can profit. The arbitrary completion problem is open.

## Specifying the completion

Use the printed labels, with core pair \(P=01\) and observers \(O=23\).
Every within-pair foreign singleton is negative. Both observers value
both core singletons positively. Core 0 dislikes observer 2 and likes 3,
and core 1 dislikes 3 and likes 2. Match the players as \(02,13\) and
write \(m(i)\) for the mate. All calculations use centered finite rewards
\(Z_i(T)=r_i(T)-r_i(\{i\})\), with hollow singleton matrix \(G\).
Let \(W\) be the closed common segment in the
[two-race construction](ASTRA_SUSTAINABLE_OPENINGS__NEGATIVE_RECIPROCAL_SINGLETON_CONTINUATIONS.md#two-diffuse-tails-at-every-positive-payoff-ratio-on-the-same-pair).
Every \(w\in W\) has \(w_O=0\), \(w_P\ge0\) and
\(\max_{i\in P}w_i>0\). Fix an interior \(\bar w\).

For every nonempty set \(T\) of rivals prescribe joining increments
\(Z_i(T+i)-Z_i(T)=b_i\) if \(m(i)\in T\) and \(a_i\) otherwise. Put

\[
(a_i,b_i)=
\begin{cases}
(-A,(\bar w_i+3A)/4),& i\in P,\\
(4L,-3L),&i\in O.
\end{cases}
\]

Take \(A\) large first and \(L\) large after \(A\). On the triple
\(S=012\), use a fixed stationary hazard \(z=1/100\) for each member.
Let \(H=(1-z)^2\), \(p=1-H\). For each \(i\in S\) let \(j,k\)
be its two rivals on the triple and let \(D_i\) be the unconditional
expected joining increment, zero on a rival blank. Set the passive pair reward

\[
 Z_i(jk)=
 \frac{pD_i/H-z(1-z)(G_{ij}+G_{ik})}{z^2}.
 \tag{1}
\]

Separately, assign \(Z_3(01)\) a sufficiently negative value, specified
below. Put every other passive reward on two rivals equal to zero, and
every passive reward on three rivals equal to \(K>0\). Complete the
participating rewards by the displayed increments. Thus \(K\) adds the
same amount to Quit and Wait when all three rivals quit. It changes no
singleton. All choices other than \(K\) precede \(K\to\infty\).

## The stationary triple and the six pair exclusions

For a given player's stationary rivals let \(H'\) be their probability of
a blank, \(P'\) the unconditional passive receipt on nonempty sets,
and \(D'\) the unconditional increment. The immediate Quit offer is
\(P'+D'\). The Never offer is \(P'/(1-H')\) for \(H'<1\).
Every finite deadline interpolates between these values. For each member
of \(012\), (1) imposes \(H P'=pD_i\), so these offers agree.
For quiet player 3 the sign of Wait minus Quit is the sign of
\(H'P'-(1-H')D'\). Here \(H'=(1-z)^3\) and the coefficient of
\(K\) is \(H'z^3>0\). Thus 3 strictly waits at all sufficiently large
\(K\). Every deletion leaves a geometric rival clock, so these full
comparisons work at the original signed levels and the fixed terminal
payoff is a uniform-equilibrium payoff.

Apply the [complete absorbing pair criterion](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair).
A feasible singleton rate \(x\) for a core donor must obey
\(x\ge |g|/(|g|+A)\) at its other core, where \(g<0\) is the receipt
from that donor. At the unmatched observer its guard is
\(x\le h/(h+4L)\) for a fixed \(h>0\). Taking \(L\) large makes
these incompatible for both core donors. For an observer donor the other
observer has a negative singleton receipt and, for large \(L\), a
strictly positive joining reward, which already excludes every rate.

In a proper stationary pair the signs of the singleton and the joining
increment must agree in both directions. The two observers violate
this at each other. On a matched mixed pair the observer has a positive
singleton receipt and negative increment. On an unmatched mixed pair
the core has a positive singleton receipt and negative increment.
The only remaining pair is \(01\) with fixed proper hazards forced
by its two singleton-to-joining ratios. For its quiet player 3 take
\(Z_3(01)\) so negative that \(H'P'-(1-H')D'<0\): its coefficient
is \(H'q_0q_1>0\), and all other terms are fixed. No term here
uses \(K\). The sure-owner case is excluded next, also for openings
involving all four players.

## Excluding physical refusal continuations

With at least two sure quitters every owner faces a certain rival exit.
Within each matched pair the two incentives form a matching-pennies
game, since the associated increments have opposite sign changes.
Both hazards in each pair must be proper, a contradiction. A sole
sure observer induces its core mate to quit surely. For a sole sure
core \(i\), its observer mate must wait, and the other matched pair
mixes at its unique equilibrium. Its core hazard is \(4/7\) and its
observer hazard is \(A/(A+b_j)\), where \(j\) is that other core.
Thus the sure core faces a rival blank probability
\(H_i=(3/7)b_j/(A+b_j)\to9/49\) as \(A\to\infty\).

After refusal the core can wait to a late finite deadline. Its supremum
in original units is at least its own level plus the minimum of zero
and all its passive centered receipts. Indeed late finite deadlines
give each finite rival exit its passive receipt in the limit, including
when the rivals have some probability of Never. A remaining rival
blank at infinity gives the solo receipt. For the core rows this lower
bound is at least \(-4.2A\) in centered units, for large \(A\).
The only possibly large negative passive core entry is (1). In either
core row \(D_i\ge -Ap\); the coefficient
\(p^2/(Hz^2)=(199/99)^2<4.1\) and its remaining singleton terms
are fixed as \(A\) increases. Rewards on three rivals are positive.
This bound is independent of \(L,K\) and \(Z_3(01)\).
On every nonblank rival outcome the sure owner's increment equals
\(-A\), since its mate waits. Its advantage over refusal is at most
\(-A(1-H_i)+4.2 A H_i<0\) for large \(A\), since
\((1-H_i)/H_i\to40/9>4.2\). This bound applies to every physical
continuation and every signed own level.

## Every nonblank head on the common segment stops further exact play

The argument for the earlier one-step example uses only the increment
signs, a positive lower bound on one core price on the closed segment,
and an added payment positive when every owner is active. Here the
payment is restricted to three rivals, leaving the active triple's
stationary equations untouched.

At any nonnegative default, two sure owners and a sure observer are
excluded by the same comparisons, and a sole sure core's blank reward
is nonnegative, making its strict refusal even simpler. A sole mover
on \(W\) is invaded by a different observer who is not its mate,
since that observer has zero continuation and positive unmatched
increment. On a head with at least two movers, a quiet core forces
its observer mate to quit surely. A quiet observer forces its core
mate to wait, since that core faces positive rival hazard, a negative
unmatched increment and a nonnegative continuation. Hence every
nonblank Nash head on \(W\) is fully mixed. One exists at \(\bar w\):
all hazards \(1/2\) give the four indifferences
\(3a_i+4b_i=\bar w_i\). A sequence of nonblank heads on \(W\) cannot
converge to blank, because some core's limiting continuation is
strictly positive and that core would then strictly wait. Compactness
bounds all four hazards away from zero and one across the nonblank heads.

Their common-stage assigned payoffs after the price \(K\) is charged
are between \(cK\) and \(2K\) for some \(c>0\) and all large \(K\),
since each owner's three rivals quit together with probability bounded
below. At these prices only blank is Nash. Indeed at any active hazard
\(q_i\) the necessary Quit sign gives \(H_i v_i\le C\), where
\(H_i=\prod_{j\ne i}(1-q_j)\), \(v\) is the positive default and
\(C\) bounds all the increments independently of \(K\). If a sequence
of nonblank heads with \(K\to\infty\) existed, an active owner would
face a rival tending to sure; applying the bound to the latter gives a
second limiting sure owner. For a limiting nonsure owner \(i\) and a
limiting sure owner \(j\) one has
\(H_i v_i=H_jv_j(1-q_j)v_i/[(1-q_i)v_j]\to0\).
All nonsure players consequently satisfy their ordinary limiting
comparisons with zero default. Sure players retain the ordinary
Quit sign, as the positive default could only favor waiting. This
would give an impossible one-stage Nash head with two sure owners.
Prepending blanks does not change its input price, so the one-step
bound holds at every word length.

The question is whether a table failing the actual triple tests can
still stop all returns from the two diffuse tails. This example stops
those returns and fails every pair test, but does pass a triple test.
The semantic declaration inspected was
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
The result has no Lean check.

## Openness in all 44 higher entries

The conclusions hold on a nonempty open subset of the 44-dimensional
higher-reward space at every fixed hard W14 singleton magnitude. Here is
the nondegeneracy check for the active triple, the only assertion requiring
production of a new profile after a perturbation.

On \(S=012\), write \(F_i=H_iP_i-(1-H_i)D_i\) as a polynomial in
the two rival hazards. At equal hazards \(z\), put
\(c=2-z-1/(1-z)>0\). For a rival coordinate \(x\), differentiating
at the chosen root and using (1) gives

\[
 \partial_x F_i=cD_i-p\,\partial_xD_i+O_G(1).
\]

Indeed the derivative of \(H_i(P_i+D_i)\) coming from \(H_i\)
alone equals \(-D_i/(1-z)\); the derivative of \(P_i\) from the
adjusted pair receipt, after multiplication by \(H_i\), gives
\(pD_i/z+O_G(1)\). For a row without its mate,
\(D_i=a_ip\) and both slopes equal
\(-a_i p z/(1-z)+O_G(1)\). For a row with its mate the unmatched
slope is

\[
 E_i=-a_i p z/(1-z)+(b_i-a_i)zc+O_G(1),
\]

and the matched slope is \(E_i-(b_i-a_i)p+O_G(1)\).
The bounded errors here depend only on the fixed singleton matrix and
\(z\). For core 0, in units of \(A\), the limiting unmatched slope
is \(pz/(1-z)+7zc/4>0\), and the matched one is negative, since
\(zc-p=-z/(1-z)\) and \(p<7/4\). Core 1 lacks its mate and both
of its slopes are positive for large \(A\). For observer 2 the slopes
in units of \(L\) have limits \(-4pz/(1-z)-7zc<0\) on the unmatched
core and \((7-4p)z/(1-z)>0\) on the matched one. With coordinates
in order \(0,1,2\) the Jacobian thus has signs

\[
\begin{pmatrix}0&+&-\\+&0&+\\+&-&0\end{pmatrix}.
\]

Both terms in its determinant are strictly positive. After arbitrary
small changes to all higher entries, the implicit function theorem gives
a new proper triple on which the outsider still strictly waits.

The strict singleton-rate and pair rejections persist by their explicit
inequalities. For a putative sequence of sure openings on nearby tables,
pass to a limit of the rows and the sole sure owner's centered refusal
cap. These caps are bounded, and all lower bounds by late finite deadlines
used above persist. If two owners become sure, the limiting ordinary
comparisons are impossible. If just one is sure, the limiting bound on
its refusal and the unchanged matched-pair calculation are impossible.

Finally, the signs of all unmatched increments on each entire row persist.
They again exclude a quiet owner at a nonblank nonsolitary head on the
fixed segment, as well as a sole mover by the invading observer.
Any nonblank heads on nearby tables therefore have subsequential limits
among the original fully mixed heads: limits at blank are excluded by
a uniformly positive core continuation forcing that core to wait.
Sure heads at nonnegative defaults on the segment are excluded by the
same compact comparison used above, or directly by the strict negative
advantage of a sole sure core. The outputs of these heads approach the
original compact set of strictly positive outputs with only blank Nash.
Further nonblank heads there cannot converge to blank, since all four
continuation coordinates are uniformly positive. Continuity excludes
any other limit. Thus the exact one-step bound is stable.
The nonblank example at \(\bar w\) was used only for the center;
existence on every interior default on the open family also follows by
perturbing both zero observer defaults to \(-\epsilon\) and applying
finite Nash existence. Near blank the two positive core coordinates
force both cores to wait, while both observers strictly prefer to quit,
giving a contradiction. Take a limiting Nash head as \(\epsilon\downarrow0\).

## Two actual sole-debtor laws with recurring exits by 23 at any W14 failure

**[Independently reviewed](../feedback/ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP__BY_ASTRA_ORDERED_DEBT.md).** This argument concerns
**all 44 original higher rewards** at every hard W14
magnitude. Suppose there is a failed original signed table. Then it has
two sequences of actual private calendars, one for each possible debtor
\(h=0,1\). The other three owners obey all original responses and their
Never offers approach their full caps. Owner \(h\) obeys all delays of its
assigned clock. On each sequence the exact first coalition \(23\) has
positive probability bounded below, with a material date recurring after
every restart at fixed positive reach. An original approximately best
deadline of \(h\) at any such restart is strictly before a subsequent
material \(23\) date. The two sequences may have different assigned
payoffs and exit laws. This differs from the shared diffuse defaults
above, where the two implementations have the same singleton exit law.

More generally fix a direction \(s_0,s_1\ge0\) with \(\max s_i=1\).
Add \(ts_i\) to both \(Z_i(23)\) and \(Z_i(23i)\) in each row
\(i=0,1\). No other entry changes. On every such ray there is a first
solved price \(t_* >0\) in the nearly absorbing carrier. These prices
lie in a bounded interval uniformly in \(s\) for the fixed original
table. At **every** such upper boundary all four Never offers approach
their full caps on the same vanishing-regret calendars at that price.
Both raised owners still obey all delays on the original table. At least
one of them now has a materially profitable original advance.

### Why there is no sure exception on any upper boundary

Use the infimum of maximum regret over the original four-finite clocks.
The signed failure gives a strictly positive floor \(g\) there by
terminal payoff selection. Changing price by \(\delta\) changes each
receiver's unilateral gain by at most \(|\delta|\), since its coefficient
is a difference of probabilities of the same rival event. The infimum
is therefore continuous on each ray. It is zero for all sufficiently
large \(t\), uniformly in direction, by the [four-price stationary
exterior](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#an-exterior-theorem-with-an-arbitrary-second-leaf).
Use the passive pair and participating triple of the recipient with
\(s_i=1\). Its passive pair grows linearly, its nine transverse higher
entries and the two observer rows are fixed, and the other recipient row
is allowed in full. The exterior has at least three active proper
hazards, and its geometric clocks can be truncated to be four-finite
with arbitrarily small regret. Thus for some finite \(D\) depending
on the raw table one has \(g\le t_*\le D\) in every direction.

No physical sure opening is possible **at any price in this nonnegative
quadrant**. Against any fixed rival product in a single stage a repriced
owner gains its price on both head actions exactly when its two rivals
2 and 3 quit and its remaining rival waits. Hence every head comparison
between the two actions on nonblank rival outcomes is unchanged. On a
sole sure owner's refusal, the infimum of its full response cap after
a rival blank weakly *decreases* upon returning to the original lower
prices, since all its terminal payments weakly decrease. If its row is
unpriced the cap stays the same. Every other player faces certain head
absorption. Therefore any supported sure opening on the quadrant would
give a supported sure opening on the original table, impossible.
Likewise the absorbing singleton interval at every owner depends only on
the fixed singleton and participating-pair entries. No such interval can
pass anywhere on the quadrant. These conclusions use the
[physical refusal and complete singleton tests](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair).
Physical punishments can be approximated to arbitrary precision as usual.

### Actual 23 exits, full caps and the original advance

Take any four-finite vanishing-regret sequence at one of the upper
boundaries, and take any conditional restarts at a fixed positive joint
reach. The upper-price regrets still vanish there. The argument also
works on any nearly absorbing signed sequence of vanishing regret if
\(g\) is chosen as a lower bound on unrestricted original terminal
regret, which exists by the
[gap characterization](../../UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean).
The labels of the private stopping dates are \(D_i\). For recipient
\(h=0,1\) write \(k\) for the other core owner and put

\[
 K_h(d)=\Pr(D_2=D_3<D_k,\;D_2<\infty,\;D_2\le d).
\]

This is the price coefficient under its deterministic deadline \(d\),
including Never. The assigned coefficient is \(\bar K_h=\mathbb E K_h(D_h)\).
At the original table the unpriced rows continue to obey. Since the
original gap is at least \(g\), some priced row \(h\) and an
approximately full-best original deadline \(d\) satisfy

\[
 t_* s_h\,[\bar K_h-K_h(d)]\ge g-o(1).
\]

Here and below one can use a fixed positive lower bound on unrestricted
original regret as \(g\) throughout. The pathwise positive part gives
probability at least \(g/D-o(1)\) to
\(d<D_2=D_3<D_k,\ D_2<\infty,\ D_h\ge D_2\).
In particular the physical calendar survives strictly past \(d\) with
that lower bound and its deleted-\(h\) probability of exact 23 is
at least this large. The [two-price absence
transfer](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#transporting-an-absent-original-coalition-even-when-all-four-owners-act)
therefore bounds the **prescribed** exact-23 probability below at the
restart. It applies to either \(h\), because neither a singleton-\(h\)
solution nor a sure-\(h\) opening exists. The same implication works
after the cut strictly past \(d\), by the positive reach just proved.
Every delay of either priced owner's own draw has nonnegative change
in \(K_h\), so lowering the price can only reduce its gain.
Replacing by \(\min(d,D_h)\) obtains at least the full-best gain up
to \(o(1)\), since its gain plus that of the delay \(\max(d,D_h)\)
equals the gain of \(d\). Thus the unresolved profitable response is
an actual advance on this same original calendar.

For clarity the bounds can be chosen uniformly on all these upper
boundaries. The closed subset of the compact price box \([0,D]^2\) on
which four-finite regret has infimum zero contains them all. On the
whole box every singleton interval and every sure opening is excluded
by downward transfer. If the positive rival-incidence or immediate
Continue constants of the absence proof failed to be uniform over
solved prices in this box, pass to a limiting table and transfer the
nearly absorbing low-regret calendars to it by the uniform payoff
distance. The nearly sole exit or nearly sure head would give the
excluded singleton or sure opening there. This reasoning also handles
limits of nearly absorbing sequences equivalent to the four-finite
carrier on the hard branch. Hence one may use a common prescribed
exact-23 lower bound \(c>0\) and a common immediate Continue lower
bound \(\gamma>0\) for all four owners on the relevant suffixes.
As in the absence proof these bounds are eventual on each fixed
positive survival floor, with an arbitrarily small reduction of constants.

In any such suffix write \(b_t\) for the mass of exact 23 at date
\(t\). Independence gives
\(\sum_t\sqrt{b_t}\le\sum_t\sqrt{\Pr(D_2=t)\Pr(D_3=t)}\le1\).
Thus some date has \(b_t\ge c^2\) after reducing \(c\) once if
necessary. Each named hazard there and the reach of the date are at
least \(c^2\). Joint survival after the date is at least
\(c^2\gamma^4\) relative to the start of the suffix. Repeat this
selection for any fixed number \(n\) of successive dates. Every owner
faces an active rival from \(23\) at each mark. Its rival survival
through all \(n\) marks is therefore at most \((1-c^2)^n\), while its
own private probability of a deadline strictly later is at least
\((c^2\gamma^4)^n\). If \(M\) bounds absolute rewards, any such
late deadline is within \(2M(1-c^2)^n\) of that owner's Never offer.
Its conditional mean shortfall from the owner's cap is at most the
original upper-price regret divided by \((c^2\gamma^4)^n\). First
send the approximation error to zero with \(n\) fixed and then send
\(n\) to infinity. This proves **simultaneous optimality of all four
Never offers** on the same upper-price law in the limiting sense. In
particular all unpriced players retain these very caps on the original
table. The two coordinate directions give the claimed two sole-debtor
sequences without correlating them.

The outstanding step is to repair the original advance without creating
a new gain for a rival. Neither recurrence of 23 nor optimality of
Never at the upper price gives that repair.

## An advance that cannot be split into any number of solo dates

**[Independently reviewed](../feedback/ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP__BY_ASTRA_ORDERED_DEBT.md).** At every hard W14 magnitude there is
a solved original table and a sequence of physical rival dates with
recurring material first exits by exactly 23. All three rivals of
debtor 0 have their unrestricted caps attained by Never. A positive
matched 23 raise in row 0 makes the same prescribed calendar an exact
four-player equilibrium with all four Never offers optimal. At the
original price 0 has a strict gain by quitting on the first rival date.
Allow arbitrary extra dates on which only 0 can quit, keeping the
entire original rival schedule. Every assignment supported on those
solo dates and Never leaves a fixed strictly positive gain for 0.
At the same original table there is no sustainable sure opening or
two-identity absorbing solution. A different proper stationary triple
gives an exact equilibrium. Thus the semi-infinite error estimates for
[splitting W19's assigned solo phases](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#removing-the-six-solo-date-joining-tests-and-allowing-large-active-joining-prices)
do not supply the W14 debtor's missing advance from the foregoing
physical properties alone. Actual global failure is a stronger hypothesis.

Use the matched increments \(a_i,b_i\) and \(z=1/100\) from the
construction above. Calibrate the proper triple \(012\) at hazards
\((z,z,z)\) exactly as in (1). Independently prescribe the triple
\(123\) at hazards \((z,3z,z)\). For each \(i\in123\), let \(x,y\)
be its two active rival hazards there. Write \(H=(1-x)(1-y)\),
\(p=1-H\), and let \(D_i\) be its nonblank expected joining increment
with zero on the blank. Give its passive pair of the other two members
\(j,k\) the value

\[
 Z_i(jk)=\frac{pD_i/H-x(1-y)G_{ij}-(1-x)yG_{ik}}{xy}.
\]

These three positions \((1,23),(2,13),(3,12)\) are distinct from the
three calibrated at \(012\). Thus both triples have full indifferences
among their own members. Take \(Z_3(01)\) sufficiently negative to
exclude the sole possible proper pair as before. Use a sufficiently
large positive \(Z_3(012)\) to make 3 strictly wait on \(012\).
It affects no active comparison of \(123\). Use zero on every remaining
passive higher entry except for \(Z_0(23)\), fixed next. The original
uniform payoff is already supplied by \(012\), even after this last choice.

Facing the stationary \(123\) rivals, set \(Z_0(23)\) so that 0's
native Never receipt equals one. Its coefficient in the conditional
exit mean is positive. In fact the two passive pairs \(12,23\) have
equal probabilities \(3z^2(1-z)\) in row 0, with the remaining
non-singleton passive entries zero. Hence
\(Z_0(23)=-Z_0(12)+C_G\) for a fixed singleton-dependent constant.
At its \(012\) calibration the increment of row 0 has
\(D_0/A\to-z/4+z^2<0\), so \(Z_0(23)\) is positive for large
\(A\). This keeps the original \(-4.2A\) passive lower bound on
all entries of core 0. For core 1 the only additional possibly large
negative passive price is \(Z_1(23)\) from \(123\). Its coefficient
in units of \(A\) tends to

\[
 -\frac{(4z-3z^2)(9z/4-3z^2)}{3z^2(1-z)(1-3z)}>-3.2.
\]

The bound for both cores therefore still holds for large \(A\).
The earlier exclusions of sure openings, singleton intervals and all
proper pairs apply without modification, by taking \(L\) sufficiently
large after \(A\). They also hold at the raised price below.

Let \(H_0=(1-z)^2(1-3z)\), \(p_0=1-H_0\). For 0 the unconditional
passive receipt on a single rival date is \(p_0\). Its unconditional
joining increment is
\[
 D=-Ap_0+(7A+\bar w_0)3z/4 .
\]
Since \(21z/4-p_0>0\) at \(z=1/100\), the true immediate Quit
offer \(p_0+D\) strictly exceeds the Never value one for large
\(A\). The original gap on this *calendar* is \(p_0+D-1>0\).
The other three players mix properly and their two stationary
endpoint offers coincide on the original table. In each surviving
period the original first exit has probability \(3z^2(1-z)>0\)
of being exactly 23 on this date, and the period has positive joint
continuation. This gives the stated recurrence and the physical
material later date after the profitable deadline.

Add \(R>0\) to the passive \(23\) and the participating \(023\) in
row 0. Its Wait-minus-Quit stationary numerator becomes
\[
 H_0[p_0+R\,3z^2(1-z)]-p_0D .
\]
It is initially negative and crosses zero at a finite positive \(R\).
At the crossing the same stationary calendars, with 0 always waiting,
are an exact equilibrium; all four owners have optimal Never. Geometric
rival absorption makes every endpoint and all comparisons valid after
restoring arbitrary signed own levels. Four-finite approximations give
the same conclusions in the limit if desired.

Finally drop back to the original price and insert arbitrarily many
dates at any cuts during which the three rivals all wait. The conditional
Never payoff of 0 is **one at every such cut**, by stationarity on the
original rival dates. Quitting alone there gives centered zero.
Therefore every pure deadline on an inserted date pays one minus
the probability of reaching that date, at most one. Every mixture
of those deadlines and Never also pays at most one. A replacement
by the first original rival date still earns \(p_0+D>1\) against the
unchanged three rivals, giving the same positive floor at every
subdivision length. This leaves open replacements that also change
the rivals' calendars or make 0 act on an actual rival date.
