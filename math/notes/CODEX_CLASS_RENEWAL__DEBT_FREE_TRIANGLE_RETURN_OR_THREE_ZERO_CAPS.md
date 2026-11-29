# A debt-free triangular return or a three-zero cap boundary

Ordinary mathematics, pending review. In canonical class $(2,12,9,6)$ the
second debit of the five-pulse return can be removed by allowing a different
destination. After 0 and 1 hit zero, successive triangular tours reach either
the 0,3 face or the 0,1,2 face without further regret charges. In the latter
case the triangle can have a strict linear obstruction to any uncharged
diffuse restart. This does not give a full-class uniform payoff.

Use the notation of the [physical five-pulse return](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md).
Fix a physical one-debtor continuation, with sole possible debtor 2,
unnormalized caps $(0,0,v,h)$ and total mass $T>0$. Let
$L=Fa/A+K-eB/b<0$, $R=ABC/(abc)$, $k=-(A/a)L>0$.
If $h=0$ or $v=0$ one of the destinations has already been reached.

For $v,h>0$, prepend owner 1 with mass $z=v/c$, owner 2 with mass
$w=Az/a$, then owner 0 with mass
$t=\min(Bw/b,(h+Fz+Kw)/e)$. Each mover starts with cap zero.
Spectator caps remain nonnegative throughout each pulse. Thus every pulse
preserves the unnormalized regret exactly and increases total mass by its
own mass. This follows on actual independent calendars in the closure:
uniformly diffuse each pulse into finitely many slots, making the possible
tie premium at a single deviating deadline tend to zero. Waiting through the
whole pulse or stopping just before it dominates all intermediate deadlines
in the limit because a spectator's accumulated solo reward is monotone.
The prescription and cap have the same added reward on each uncharged
pulse. All calculations use native rewards relative to own singletons, with
the same absorbing physical suffix and its full best-reply caps.

If the minimum stops at 3, the 0,3 destination is reached. Otherwise the
new caps are $(0,0,Rv,h-kz)$. Thus if $R\ge1$ the first destination is
reached in finitely many steps. When $R<1$ it is reached in finitely many
steps exactly if $h< kv/[c(1-R)]$ (including a hit exactly on some
finite tour). If $h\ge kv/[c(1-R)]$, all complete tours have summable
total mass; their terminal cap vectors converge to
$(0,0,0,h-kv/[c(1-R)])$. At equality this lies in both destinations.
Since the objects were already taken in the closed physical carrier,
the limit belongs to it; the construction requires no infinite calendar
with an order type preceding its first date.

For $R<1$ and strictly positive final fourth cap there is a quantitative
reason that simply iterating uncharged diffuse tours cannot bypass the
three-zero destination. Weight the first three caps by $(c/A,C/b,1)$.
The scalar products with the first three singleton columns are respectively
$0,0,(ac/A)(R-1)<0$. For an uncharged pulse the mover either has zero
cap or the pulse has zero mass; no spectator clips. Its unnormalized cap
increment is precisely its singleton column times its mass. Hence from the
three-zero face an uncharged diffuse word using the first three owners,
even as a summable limit issued from that face, cannot use any positive
mass of 2 while keeping the first three caps nonnegative. The weighted
sum then stays zero, forcing each of those caps to stay zero. During any
interval the increment of cap 0 from owner 1 is positive, so 1 must be
absent too, and the decrement of cap 1 from owner 0 similarly excludes
0. Owner 3 cannot itself make an uncharged pulse at positive cap.
The assertion concerns diffuse pulses that preserve every unnormalized
debt, not atomic Nash heads.

The open branch is to extract enough atomic Nash exposure from that corner
or eliminate the first charged pulse needed to return from a general joint
output. The uniformly diffuse tie estimates are independent of how large
the finitely many higher rewards are for the table in question.

The target checked in source was
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`), with the all-errors
consumer `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).

## A positive amount of Nash exposure from the three-zero corner

Suppose $R<1$ and the fourth cap is $h>0$ in normalized units. There is
a uniform $\eta>0$, depending on the table and $h$, such that physical
prefixes up to vanishing total error can absorb with probability at least
$\eta$ while reducing the original debt by the surviving fraction. No
assumption on any joining difference is used.

Indeed there is a strictly positive weight $w$ on the triple whose scalar
products with all three internal singleton columns are strictly negative.
Starting at $(c/A,C/b,1)$, decrease its first coordinate slightly and
increase its second slightly. This makes the first two column products
strictly negative and leaves the third strictly negative. Temporarily lower
the three zero terminal caps to $-\epsilon$, retaining the fourth cap.
Prepend exact ordinary finite-game Nash stages on these artificial caps.
As long as the total prefix exit probability is below a sufficiently small
fixed $\eta$, the three caps are small and the fourth is close to $h$.
For this estimate each one-stage output under Nash equals its prescription,
moving by at most twice a uniform reward bound times its exit probability.
The sum of successive exit probabilities on this small-exposure segment is
bounded by minus the logarithm of the total survival.

If a stage itself has exit probability at least $\eta$, stop. Otherwise
all hazards are small, so all wait actions are supported. Player 3 strictly
prefers waiting, since its starting continuation remains near $h>0$.
For the first three rows $i$, the new cap is the expected payoff of always
waiting during that date. With $q$ the triple's hazards this gives
$$
 b'_i-b_i=\sum_{j\ne i}G_{ij}q_j+
 O(\|q\|_1^2+|b_i|\|q\|_1).
$$
The constants are uniform for this fixed finite table. With small enough
$\eta,\epsilon$ we obtain
$w\cdot(b'-b)\le -c_0\|q\|_1$ for a fixed $c_0>0$, restricting to
the triple. If the total exposure never reached $\eta$, the caps would
converge, the hazards would converge to zero, and blank would be Nash at the
limit by closedness. All limiting caps would then be nonnegative, contradicting
the initially strictly negative and nonincreasing weighted sum. Thus a finite
word reaches the threshold, allowing a final stage of any size.

Replay each entire word at its physical initial tail. Replacing the artificial
terminal values by actual tail caps changes every optimized finite-prefix
reply value by at most $\epsilon$. Its prescribed value computed with true
tail caps also differs by at most $\epsilon$. Replacing the latter with the
tail's prescribed values subtracts exactly the joint survival times the old
debt vector. Thus the new physical debts are bounded by the old debts times
$1-\eta$, plus $2\epsilon$ per row. This statement is preserved on the
closed carrier by approximating a fixed finite word first and then sending
$\epsilon$ to zero.

This is a strict descent at a three-zero state minimizing debt on the entire
physical carrier. A minimum taken only on one or more zero-cap faces need
not be global. The terminal state of the word above can have positive
macroscopic caps on both 0 and 2, so the first paid 2 pulse of the physical
return is still unpriced.

A literal nonblank stage need not exist at this input cap. For any strict
singleton data, choose the three internal players' joining differences as
follows, with indices taken modulo three. Against the predecessor alone
use $+1$, against the successor alone use $-2$, and against both use $-1$.
For the fourth player use $-1$ against every nonempty set of rivals. These
requirements are consistent since within each row they separately specify
the participating reward after the passive reward has been chosen. Player
3 strictly waits at its positive continuation. No sole proper actor is a
root because its successor wants to join; two proper actors cannot be
indifferent to each other. For three proper actors, write $x_j$ for the
odds; summing the three indifference equations after multiplying each by
its rival-odds denominator gives
$-\sum_j x_j-\sum_{j<k}x_jx_k=0$, impossible. With a sure $j$, the
predecessor of $j$ strictly waits, the successor of $j$ then surely quits,
and $j$ strictly prefers waiting. Thus blank is the only literal Nash
stage. This is an obstruction to selection from the indicated cap vector;
no claim is made that the corner is minimizing or attained for this particular
completion.

The debtor clamp can cost first order even on the singleton tangent. Write
$p_j$ for nonnegative masses of the three child excursions and require the
resulting 0 and 1 balances to be nonnegative. Then
$p_2\le Ap_1/a$ and $p_0\le Bp_2/b$. For $R<1$ these imply
$$
 -(Gp)_2=cp_1-Cp_0\ \ge \frac{c(1-R)}{1+A/a+BA/(ab)}\,(p_0+p_1+p_2).
$$
Equality holds when both preceding bounds are equalities. Strictly positive
0 and 1 balances are obtained by decreasing first $p_2$ and then $p_0$
slightly from this ray. Thus clamping a negative 2 by a blank, which raises
its actual cap by precisely the deficit, cannot be treated as a quadratic
correction on this branch. This calculation applies to the singleton
tangent; it does not assert that these particular masses are selected by
the Nash recursion for an arbitrary completion.
