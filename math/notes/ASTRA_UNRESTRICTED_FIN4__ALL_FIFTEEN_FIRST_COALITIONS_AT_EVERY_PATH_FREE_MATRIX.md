# All fifteen first-quitter coalitions at every path-free singleton matrix

Fix a four-player centered singleton matrix \(G\) with no continuous
singleton path. Fix any four signed original own-singleton levels, at
least one strictly positive.
There is a higher-reward completion with a fully mixed stationary
uniform-equilibrium payoff, no physical sure opening, and constants
\(c,\epsilon>0\) such that **every** behavioral profile of terminal
regret at most \(\epsilon\) has one date at which **each of the fifteen
nonempty coalitions** has first-exit probability at least \(c\).
This holds at every hard magnitude in all 21 strict sign classes.
The lower bound and the required reward scale may depend on \(G\).
All sixteen original singleton rewards are retained. If instead all
four own levels are nonpositive, AllNever is an exact equilibrium at
every completion, so no completion can require every first coalition.
For arbitrary signed singleton tables, including matrices with a
continuous path, the [principal-submatrix criterion below](#the-complete-signed-singleton-criterion)
characterizes exactly which tables admit such a completion.

In particular the seven reciprocal sign classes each contain solved
tables at which **no** selection of a pair admits the common-price
certificate on independent calendars, even nonstationary calendars.
This follows from the absence of a physical sure or single-donor
solution and the requirement of all six exact pairs. It is a
restriction on this proposed proof of unrestricted existence.
[Common-price equivalence](ASTRA_UNRESTRICTED_FIN4__WHEN_TWO_PRICES_REQUIRE_A_MISSING_PAIR.md)

## Reward table

Use centered finite rewards. Let \(A=\{0,1,2\}\) and label the fourth
player 3. Every passive reward on two or three rivals is zero. The
passive reward on a solitary rival \(j\) is the prescribed \(G_{ij}\).
For a nonempty set \(T\) of rivals write the joining increment
\(J_i(T)=Z_i(T+i)-Z_i(T)\). At parameter \(R>1\) set

| Recipient | Rival set | Increment |
| --- | --- | --- |
| \(i\in A\) | One or two other members of \(A\), with 3 absent | \(-1\) |
| \(i\in A\) | 3 plus zero, one or two other members of \(A\) | \(R,R^3,R^8\), respectively |
| 3 | One, two or three members of \(A\) | \(R,R^3,-1\), respectively |

The own singleton has centered reward zero. This specifies every
nonempty outcome and every recipient. Relative to the bounded table
obtained by replacing the three positive growing increments by zero,
all changes are nonnegative participant bonuses. Both participants
at pairs containing 3 receive \(R\). Every participant at triples
containing 3 receives \(R^3\). The three members of \(A\) receive
\(R^8\) at the grand coalition.

## A grand exit is compulsory

This part uses the bonus hierarchy of the fixed-matrix grand theorem.
The present bonuses cover fewer pair entries. Let \(e_R\) be the
maximum unrestricted original regret, \(p_2\) the prescribed pair
probability, \(p_3'\) the probability of a triple containing 3,
and \(p_4\) the grand probability. Bound all absolute original rewards
at the fixed reference table by \(M\ge1\) and put

\[
 V=2M+e_R+Rp_2+R^3p_3'+R^8p_4 .
\]

At a singleton first exit on date \(t\), an outsider can join on
\(t\) to earn the pair bonus, choosing player 3 when the singleton is
in \(A\). At any pair it can choose an outsider producing a triple
containing 3. At any triple containing 3 the one outsider gets the
grand bonus. For each specified coalition and date, that outsider's
unilateral deterministic deadline guarantees the bonus times the
probability of this event, apart from its bounded reference payoff.
Thus the unconditional maxima of the date probabilities of these
three types of events are at most \(4V/R,6V/R^3,3V/R^8\), respectively,
after summing their possible coalitions on any one date.

For a collection of size-\(k\) coalitions whose maximum date
probability is \(d\), their total probability is at most
\(k{4\choose k}^{1/k}d^{1-1/k}\) for \(k\ge2\). Indeed at a date
with joint reach \(S\) and total first-exit probability \(h\), the
collection has mass at most \(\min(d,{4\choose k}h^kS^{1-k})\).
Use \(\min(a,b)\le a^{1-1/k}b^{1/k}\) and integrate
\(S^{-(1-1/k)}\) on the successive survival intervals. Consequently
\(Rp_2\le C R^{-1/2} V^{1/2}\) and
\(R^3p_3'\le C R^{-7/3}V^{2/3}\).

If \(R\to\infty\) and \(e_R+R^8p_4\to0\), these bounds first give
bounded \(V\), by division by \(V\) on a putative unbounded
subsequence, and then vanishing of all three expected bonus
expenditures. Removing the bonuses weakly lowers every deviation offer
and reduces the prescribed payoffs by a vanishing amount, so reference
regret also vanishes. All singleton atoms, all pair atoms, all triple
atoms containing 3, and the grand mass vanish uniformly across dates.
If a date carries a nonvanishing unconditional atom of exactly \(A\),
its three named hazards and its reach are bounded positively below.
The grand bound sends the hazard of 3 there to zero. The vanishing
probability of each pair in \(A\) then sends each of the three named
hazards to one. At that reached date a member of \(A\) improves its
conditional reference payoff by one in the limit by waiting once,
since both other members quit with probability tending to one and its
specified increment against them is \(-1\). All exceptional reference
outcomes are bounded. Pasting this deviation contradicts the small
reference regret.

All unconditional date atoms would therefore vanish on the bounded
reference table. Vanishing regret and vanishing largest atom with a
positive own level yield a continuous singleton path for \(G\), a
contradiction. Hence there exist \(R_0,\delta>0\) such that
\(e_R+R^8p_4\ge\delta\) for every \(R\ge R_0\) and every profile.
The same summation bound gives \(p_4\le4d_4^{3/4}\) for the largest
grand date. For each such fixed \(R\), regret at most \(\delta/2\)
forces a uniformly positive unconditional grand atom.
[Grand hierarchy and diffuse-path necessity](ASTRA_CHILD_INDEX__WHEN_A_SINGLETON_MATRIX_CAN_FORCE_A_GRAND_EXIT.md#a-bound-on-arbitrary-private-stopping-laws)
· [Diffuse-exit necessity with one positive own level](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md)

## No physical sure opening

For a true sole sure owner write \(v\) for its minimum available
centered cap after refusal and a blank. There is a fixed bound
\(v\ge-M_0\), independent of \(R\): waiting to a late finite deadline
earns a passive receipt on any earlier rival exit and its own
singleton after perpetual rival waiting. All passive receipts have
that common lower bound, and the probability of hitting a rival
atom exactly tends to zero for each fixed rival schedule. This
comparison holds for arbitrary signed refusal continuations.

A sure 3 makes every member of \(A\) strictly prefer quitting for
every rival action in \(A\), whereupon 3 strictly prefers waiting.
Hence 3 cannot be sure. Write \(p\) for its proper or zero hazard and
\[
 F_1=-(1-p)+pR^3,\qquad F_2=-(1-p)+pR^8 .
\]
These are the averaged joining increments for an \(A\)-player
facing exactly one or two other members of \(A\).

With two sure members of \(A\), the third member and 3 must both
mix properly: the third wants to copy 3's pure action, whereas 3
strictly wants to take the opposite action from the third. Therefore
\(F_2=0\) and \(F_1<0\). Either anchor faces the strict disadvantage
\(F_1\) when the third member waits, and zero otherwise. Three sure
members of \(A\) would have 3 waiting and each strictly withdrawing.

Now suppose just one member \(a\in A\) is sure. If \(p=0\), the
two remaining members strictly wait since they face the sure \(a\);
3 then strictly joins the singleton. Therefore \(0<p<1\). The
two others cannot both wait for the same reason. If just one mixes,
its indifference forces \(F_1=0\), and then the other strictly joins
since \(F_2>0\). Thus both mix. Their indifferences force
\(F_1<0<F_2\) and equal hazards \(x\) with
\((1-x)F_1+xF_2=0\).

Set \(u=(1-x)/x\). Player 3's indifference gives
\(R u^2+2R^3u=1\), so \(u\le 1/(2R^3)\).
Since \(F_2=-uF_1\le u\), \(p\le(1+u)/(1+R^8)\) and
\(F_1\to-1\). Set \(F_0=pR-(1-p)v\le pR+M_0\).
The prospective sure owner's advantage against its true refusal
continuation is
\[
 (1-x)^2 F_0+2x(1-x)F_1+x^2F_2
   =(1-x)x\,[uF_0+F_1]<0
\]
for all sufficiently large \(R\). This excludes the last possible
sure opening, even using its best available punishment.

On any fixed positive reach floor, all four hazards therefore stay
bounded below one on vanishing-regret profiles of this fixed game.
Otherwise conditional regret vanishes at a reached date whose hazards
limit to a row with a sure owner. Players facing a sure rival retain
their exact static best-reply comparisons by boundedness. A sole sure
owner faces after a blank a true cap at least \(-M_0\), which suffices
for the same strict contradiction. At a compulsory grand date, reach
and all four hazards are also bounded below. Independence now gives a
single positive unconditional lower bound for each of the fifteen
first-coalition probabilities at that date.

## A fully mixed stationary solution on the original table

Let \(y_0,y_1,y_2,s\) lie near \((1/3,1/3,1/3,2/3)\). Define
\[
 q_i=1-y_i/R^3\quad(i\in A),\qquad
 p=q_3=(1+s/R^3)/(1+R^8).
\]
Then \(F_2=s/R^3\) and \(F_1\to-1\). For a recipient \(i\) let
\(v_i\) be the native payoff from waiting forever against these
stationary rivals. It is their one-stage passive contribution divided
by their one-stage exit probability. Every passive receipt is fixed
and all four denominators tend to one uniformly near the displayed
point. The functions \(v_i\) are therefore smooth and bounded there,
including at \(1/R=0\).

For \(i\in A\) put \(F_{0i}=pR-(1-p)v_i\), and let \(j,k\) be
the two remaining members of \(A\). Its exact Quit-minus-Wait
comparison, using \(v_i\) after a rival blank, is
\[
 (1-q_j)(1-q_k)F_{0i}
 +[q_j(1-q_k)+q_k(1-q_j)]F_1+q_jq_kF_2 .
\]
Multiply it by \(R^3\). For player 3, if \(P_m\) is the probability
exactly \(m\) of its three rivals act at this date, the comparison
is \(-P_0v_3+RP_1+R^3P_2-P_3\). Substituting the displayed
hazards, all four expressions extend smoothly in \(1/R\) to zero:
the factors of \(R^3\) are canceled by a factor of \(1-q_j\) or
by \(F_2\), and \(P_1=O(R^{-6})\). At zero their values are
\[
 s-y_j-y_k\quad(i\in A),\qquad y_0+y_1+y_2-1 .
\]
The derivative in \((y_0,y_1,y_2,s)\) is invertible: a vector in
its kernel has all three \(y\)-increments equal, their sum zero,
and then zero \(s\)-increment. The implicit function theorem
therefore gives four proper hazards satisfying all exact stationary
indifferences at every sufficiently large finite \(R\). Geometric
rival absorption and the resulting equality of immediate and Never
offers verify every unilateral stopping law. They also give uniform
Cesàro convergence against every deviation, with the stationary
prescribed vector as the fixed target at these signed rewards.

The no-sure inequalities and the nonsingular stationary root use
different features of the same table. The construction proves
existence for the displayed higher rewards only. It leaves arbitrary
higher rewards open in all 21 classes. This is ordinary mathematics.

## The complete signed singleton criterion

For any sixteen prescribed original singleton rewards let \(s_i\) be
the own levels and set
\[
 B=\{i:s_i<0,\ G_{ij}>0\text{ for all }j\ne i\},
 \qquad T=\{0,1,2,3\}\setminus B.
\]
A completion with a uniform-equilibrium payoff and *all fifteen*
first coalitions compulsory at one date exists **if and only if**
\(\max_i s_i>0\) and \(G_{TT}\) has no continuous singleton path.
One can additionally require a proper fully mixed stationary
equilibrium and exclude every physical sure opening on the same
completion.

Necessity follows from the exact signed criterion for a compulsory
grand exit. For sufficiency use the preceding increments and choose
the two- and three-rival passive receipts to be one in centered units
for rows in \(B\), keeping zero for the other recipients. The
withdrawal comparison at the exceptional triple uses the increment
\(-1\) and is still strict. The hierarchy therefore still turns a
violating sequence into vanishing regret and vanishing largest exit
atom on a bounded reference. In that reference every \(i\in B\)
receives strictly more than \(s_i\) whenever it waits forever,
including at perpetual play. It has a common strictly positive
buffer on these finitely many outcomes. On dates of reach bounded
below all rival hazards vanish uniformly, so its prescribed finite
deadline offers at those dates are conditionally at most \(s_i+o(1)\).
Changing its privately assigned deadline to Never just on these dates
shows that its reached first incidence there tends to zero; the
low-reach tail has mass at most the chosen reach floor. Thus the
diffuse limit assigns zero control to all \(B\)-players and restricts
to a continuous path for \(G_{TT}\), contrary to hypothesis. This
is the previous signed diffuse restriction on the new reference table.
The no-sure and stationary arguments used only fixed bounded passive
receipts and the specified joining increments, so both continue to
hold under this change.
[Exact signed criterion for the grand exit and diffuse restriction](ASTRA_CHILD_INDEX__WHEN_A_SINGLETON_MATRIX_CAN_FORCE_A_GRAND_EXIT.md#the-exact-test-for-all-signed-singleton-levels)

At each constructed table for sufficiently large fixed \(R\), all
three conclusions persist on an open neighborhood of its 60 raw
rewards. A sufficiently accurate profile on a nearby table has
regret on the constructed table at most the new regret plus twice
the maximum raw reward difference, with identical physical event
probabilities. This preserves the common-date fifteen-coalition
bound. At fixed \(R\) the normalized stationary Jacobian remains
invertible by continuity from \(1/R=0\), so the proper four-player
root persists. Finally a sequence of physical sure openings on
nearby tables would have convergent head actions and bounded sole
refusal caps. Their late-deadline lower bound can use a common
slightly larger \(M_0\). The limiting comparisons would support a
sure head at the center against a continuation satisfying this bound,
excluded by the strict estimates for large \(R\).
