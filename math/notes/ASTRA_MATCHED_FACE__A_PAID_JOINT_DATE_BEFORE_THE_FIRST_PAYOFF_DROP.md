# A paid joint date before the first payoff drop on a matched face

Suppose W9 has a completion with positive native absorbing total-debt gap.
Let $S$ be one of the two matched pairs. On the absorbing carrier minimize
any positive weighted maximum of the two debts in $S$, keeping its two
outsiders $a,b$ exactly obedient. The [specified face minimum](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md)
exists; for instance a positive inverse column supplies a sole-debt seed.
At **every** such minimum both outsider payoffs are strictly positive.
On its approximating physical calendars there is a date of substantial
joint first exit, while both outsiders still have positive unnormalized
remaining payoffs. Its coalition and the paid comparison obey the signed
inequality below. The other two recipients' full higher-reward rows and
all own levels are unrestricted. The two choices of $S$ produce separate
physical minima.

At the minimum all caps are nonnegative: a Nash head at $u+td$ would
strictly improve the weighted maximum if nonblank while preserving the
two outsiders, for $0<t<1$. Taking $t$ to zero also gives $u\ge0$.
The two allowed debtors have positive caps by the tie theorem.
Suppose one outsider, say $a$, has cap zero. Prepend a diffuse solo clock
of $a$ with small positive total stopping probability $p$. For any other
owner $i$ the new payoff is $pG_{ia}+(1-p)u_i$ and the full cap is
$\max(0,pG_{ia}+(1-p)b_i)$ in the diffuse limit: deterministic deadlines
in the prefix see a linear fraction of the singleton offer, with uniformly
vanishing one-slot tie error. The endpoint at the tail dominates the full
singleton contribution when it is positive since $b_i\ge0$. Positive
debtor caps therefore use Wait for small $p$. If the other outsider has
zero cap as well, its strictly positive mate entry $G_{ba}$ still selects
Wait. Owner $a$ itself has zero cap and payoff and keeps both. Both outsiders
remain obedient and both positive debts multiply by $1-p$, a contradiction.
The two outsider payoffs at the fixed physical minimum are consequently
strictly positive.

## A signed bound before a physical cut

Fix $c>0$ smaller than half the lesser of those outsider payoffs. In any
sequence of actual absorbing profiles approaching the minimum, let $V_i(t)$
be the **unconditional** native payoff from first exits at dates $t$ or
later. For large indices both initial outsider values exceed $2c$. Let $T$
be the first date with either remaining value below $c$, which exists by
absorption. Call a dropping owner $i$ and its mate $j$. Write
$\mu(C)$ for the unconditional probability of first exit by coalition $C$
strictly before $T$. Write $e_j$ for the actual outsider's initial full
regret. Then
$$
 c^2 < G_{ij}e_j+
 \sum_{|C|\ge2}\mu(C)
 \big[c Z_i(C)+G_{ij}\mathbf1_{j\in C}Z_j(C)\big].
$$

To prove this, let $s_t$ be joint reach, $q_j(t)$ owner $j$'s conditional
hazard and $B_j(t),Q_j(t)$ its conditional full cap and immediate Quit
offer. The one-head cap recursion decomposes initial regret into
nonnegative date losses, in particular
$e_j\ge\sum_{t<T}s_tq_j(t)(B_j(t)-Q_j(t))$.
This uses full behavioral replacement throughout; at the finite cut one
can keep the nonnegative residual debt in the telescoping identity.
For $t<T$, $s_t B_j(t)\ge V_j(t)\ge c$. The weighted sum
$\sum_{t<T}s_tq_j(t)Q_j(t)$ is exactly the signed sum of $j$'s native
participating joint rewards before $T$, since its solo pays zero.
Consequently $c\mu(\{j\})\le c\sum_{t<T}q_j(t)
\le e_j+\sum_{|C|\ge2,j\in C}\mu(C)Z_j(C)$. Meanwhile the payoff
removed from $i$ exceeds $c$. Its only positive singleton is $j$, giving
$c<G_{ij}\mu(\{j\})+\sum_{|C|\ge2}\mu(C)Z_i(C)$. Combining gives
the claim. This uses $Q_j(t)$ with its actual sign, so it accounts for
negative participant payments as well.

For example let $M\ge1$ bound absolute native rewards. For all large
indices $G_{ij}e_j<c^2/2$, uniformly in the choice of dropping owner.
Some joint coalition with a strictly positive displayed bracket therefore
has mass before the cut at least $p=c^2/[22M(c+M)]$. After subsequence
selection one may fix both $i$ and this coalition. For a fixed coalition
of size $k\ge2$, the sum over dates of the $k$th roots of its individual
first-exit probabilities is at most one, by Hölder applied to the
independent marginal atom probabilities. Before the cut one physical
date must consequently carry at least $p^{k/(k-1)}\ge p^2$ of that
coalition. Both remaining outsider payoffs at the start of this date
are at least $c$, and its bracket is strictly positive. Its location
can vary across approximants. By compactness of the fixed minimizing
fiber one may take $c$ uniformly over that fiber.

If all joint rewards in these two outsider rows are nonpositive, the
signed inequality is impossible. The existence conclusion for this cone
already follows from the [ordered nonpositive anchor theorem](../exports/ORDERED_NONPOSITIVE_ANCHOR_BLOCKS_UNIFORM_EQUILIBRIUM.md)
with the matched outsiders as one anchor block, and native-to-signed
transfer on the hard normal class. The new restriction is the paid date
before the specified physical cut at *each* positive-gap matched-face
minimum, on arbitrary completions. A payment at one extremal calendar
does not impose a simultaneous return at the other matched face. No Lean
check or full-class existence conclusion is asserted here.

## A preselected crossed coalition on the same minimizing calendars

Fix positive debtor units on the matched pair $S$. Choose $h\in S$ and
either crossed rival $j$ in the opposite pair, and designate $C=\{h,j\}$
before choosing a minimizing law. Starting from hypothetical failure at
$J_0=Z_h(C)$, change only this price. There is a price at which **every**
minimizing annotation on this matched face has a uniformly positive mass
on the same $C$. The signed pre-drop conclusion also holds on those same
calendars for the two obedient outsiders. Both assertions persist for
all full-support debt weights sufficiently near the selected face weight,
with possibly smaller constants. They need not be witnessed on one date.

For precision use the compact four-finite annotations retaining prescribed
coalition law and each rival-deleted response hull, and normalize the debtor
units to sum one. Annotations with both outsiders exactly obedient are
independent of $J$, as only row $h$ changes. Their projected face minimum
is the usual one: the four-finite and absorbing carriers agree under the
weak-blocker hypotheses, and an approximating four-finite sequence of
payoff/cap pairs has a converging subsequence of annotations. Denote the
minimum weighted maximum on this feasible set by $F(J)$. It is Lipschitz,
positive at $J_0$, and vanishes at some finite $J_R>J_0$.
Indeed, for either specified crossed rival the [two axis/exterior
calculation](CODEX_CLASS_ATTACK__ONE_DEBTOR_AT_A_CROSSED_PAIR_PRICE_MAXIMUM.md#the-two-ends-for-either-crossed-donor)
gives proper absorbing stationary equilibria with at least two active
owners at sufficiently large prices of this *same entry*. Such equilibria
give the four-finite diagonal by the usual finite-clock completion.
Choose an interior differentiability price $J$ with $F'(J)<0$ by absolute
continuity. Then $F(J)>0$ since $F$ is nonnegative.

At any minimizing annotation at this price let $m=F(J)$, and write
$E_h(K)$ for its row-$h$ debt evaluated at price $K$ in units $w_h$.
Its other debtor has scaled debt exactly $m$ by the matched-face tie
property. The outsider constraints still hold at $J-t$. For sufficiently
small positive $t$, $F(J-t)>m$, because $F'(J)<0$. Consequently
$$
 E_h(J-t)\ge F(J-t)>m=E_h(J).
$$
Divide the difference by $-t$; the inequality reverses. The left derivative
of $E_h$ is the minimum of $(\nu(C)-\mu(C))/w_h$ over its maximizing
response laws at $J$, by compactness of the annotated response hull.
Hence at least one maximizing replacement of $h$ reduces the event by
at least $\eta=-w_h F'(J)>0$, and the prescribed mass $\mu(C)$ is at
least $\eta$ at **every** minimizing annotation. Other maximizing replies
may have different displacements. This uses one scalar differentiability
price and makes no differentiability assumption at a price maximum.

At this same fixed table take any sequence of full simplex weights tending
to the chosen units on $S$, and any globally minimizing annotations for
them. Continuity of the [physical Pareto boundary](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md)
implies every cluster annotation minimizes on the chosen face. Therefore
near that weight every minimizing annotation has $\mu(C)\ge\eta/2$,
and its two opposite mates have prescribed payoffs above a common $2c>0$.
Their debts tend uniformly to zero. In physical approximants one thus has,
for example, $\mu(C)\ge\eta/3$ and $G_{ij}e_j<c^2/2$ for the two possible
choices of first dropping outsider and mate (here $i,j$ denote these
outsiders). The pre-drop bound above applies and the designated pair also
has a date of mass at least $(\eta/3)^2$ separately, by the pair atom
inequality. It is the total designated mass, not the response displacement,
which is asserted for all the nearby weights.

In fact along the whole segment joining any relative-interior weight on
$S$ to any relative-interior weight on the other matched pair, all four
prescribed payoffs at all global minimizers have a uniform positive lower
bound, at any fixed positive-gap table. Otherwise extract a convergent
minimizing sequence. The radial continuity theorem gives a minimizer on
the limiting support face. Interior minimizers have four positive payoffs
by the harmonic result; at either end both allowed and both obedient
payoffs are positive by the matched-face proof. This compactness statement
does not provide a continuous choice of minimizing physical calendars.

### Why the named pair need not be the early joint date from local data

Use mates 01 and 23 with singleton comparisons 3 on mates and $-1$ on
crossed rivals. At the first date 2 and 3 use independent half hazards
and 0 and 1 wait. At the second date 0 and 2 are sure and 1 and 3 wait.
Schedule all clocks finitely thereafter. Use the following native higher
rewards; all unlisted values are zero except for the distant equilibrium
specified below:
$$
 Z_2(02)=-1,\quad Z_3(02)=1,\quad Z_2(23)=2,\quad Z_3(23)=4,
 \qquad Z_0(23)=Z_1(23)=8,
$$
$$
 Z_0(02)=-2,\quad Z_0(03)=Z_0(023)=-4,\qquad Z_1(012)=1.
$$
At the second date 2 is indifferent between its two $-1$ offers and 3
strictly waits for one. At the first date their two offers are tied at
one and two respectively, so both outsiders are exactly obedient. Owners
0 and 1 have prescribed payoffs one and $3/2$. Each can gain $1/4$:
0 optimally waits past the second date, earning $-1$ instead of $-2$
there, whereas 1 optimally joins on the second date. Earlier quitting
is strictly worse for each. All four caps and payoffs are positive and
the allowed pair's harmonic sum is strictly below one. The prescribed
pair $02$ has mass $1/4$, but every optimizing reply for 0 removes all
of that mass (a negative derivative for this fixed annotation).
Nevertheless its only date is the second. The remaining unconditional
payoff for 2 after the first date is already $-1/4$; the positively paid
joint outcome before the first drop is $23$, on the first date.

For a distant strict physical equilibrium additionally put
$Z_0(01)=Z_1(01)=4$, $Z_2(01)=Z_3(01)=1$ and leave their respective
joining values $Z_2(012),Z_3(013)$ at zero. Then 0 and 1 can quit surely
together while 2 and 3 wait. Thus the displayed two-date law is no
positive global minimum. It separates the two chronological assertions
from positive payoffs, exact outsider obedience, balanced debts and even
a strictly negative mark displacement at all maximizing replies.

## Removing private early mass at a differentiable face minimum

Let the matched pair be the allowed debtors. On its positive weight cone put
$E(w)=\min_{K_S}\max_{i\in S}d_i/w_i$ and $F(w)=1/E(w)$, assuming
positive gap. The radial function $F$ is increasing, homogeneous of degree
one and locally Lipschitz by coordinatewise comparison of nearby weights.
Take a minimizing state at a differentiability direction. Its pair debt
$d^*=E(w)w$ satisfies $F(d^*)=1$ by face equalization. Write
$n=\nabla F(d^*)$, so $n\cdot d^*=1$. Every other attainable positive
pair debt $d$ on this face has $F(d)\ge1$. All four payoffs and caps of the
specified state are strictly positive by the matched-pair argument above.

Consider any absorbing approximating sequence for this state. For any
initial cuts let $p_i$ be owner $i$'s private probability of stopping
before the cut and $\beta=\sum p_i$. There is a fixed $\delta>0$ such
that on all cuts with $\beta\le\delta$ each owner with $n_i b_i>1$
has $p_i\to0$ (here $i\in S$). Both outsiders also have $p_i\to0$.
The assertion is uniform over choices of cuts along the sequence.

Indeed conditional suffix prescribed payoffs differ from the original
ones by at most $2M\beta$ for an absolute reward bound $M$. A private
deadline inside the prefix earns at most $M\beta$ since the centered
own singleton payoff is zero. Waiting across it can earn at least
$(1-\beta)u_i^{\rm tail}-M\beta$. Thus all optimal caps wait across
the cut with a uniform strict margin over inside deadlines, also for small
variations of the private early masses. Each outsider's initial debt bounds
its early probability times this margin. Move these vanishing probabilities
to the conditional suffix clocks, changing all payoffs and caps by $o(1)$
by coupling. The conditional suffix outsider debts vanish since copying
the original prefix and optimizing thereafter bounds initial debt below by
survival times suffix debt.

Now vary one debtor's early probability, keeping each conditional early
and late clock law fixed. Caps wait across the cut. Each outsider therefore
has debt equal to prefix survival times its conditional suffix debt, and
each resulting limit belongs to the face. Every debt is affine in the
varied probability: the prescribed expectation is affine, the owner's
own cap is constant, and rival caps use the fixed conditional suffix cap
after waiting. The column of pair debt slopes is
$v_i=b_i e_i-d^*+O(M\delta)+o(1)$ uniformly. Indeed conditional on all
other early flags off, the prescribed payoff slope for row $l$ is
$G_{li}-u_l^{\rm tail}$, and the rival cap slope is
$G_{li}-b_l^{\rm tail}$ for $l\ne i$. The other flags have total
probability at most $\delta$, and suffix caps and payoffs differ from
initial ones by $O(M\delta)$ by the wait formula.

A fresh solo prefix over the minimizing tail gives the exact right
slope $b_i e_i-d^*$ at zero, hence $n_i b_i\ge1$.
If existing early mass stays bounded away from zero, pass to a
subsequence of slopes and probabilities. Reducing the early probability
by any sufficiently small fixed $r>0$ realizes $d^*-rv_i$ on the face
in the limit. Thus $n\cdot v_i\le0$. For a strict owner choose
$\delta$ small enough that the uniform slope error is smaller than
$n_i b_i-1$ after pairing with $n$. This proves the exclusion.

If $\sum_{i\in S}d_i^*/b_i<1$, Euler's identity forces at least one
strict owner. If both are strict, choose the first date whose inclusive
total early probability reaches $\delta$ (take $\delta<1$). Its strict
prefix has vanishing exposure, and the date itself carries at least
$\delta-o(1)$ total private mass. If only one is strict, a positive
limiting mass on any low-exposure cut must all belong to the other
debtor $j$. Varying that mass in both directions gives an actual
two-sided line segment of face debts through $d^*$, with direction
$b_j e_j-d^*$: after taking limits the lone solo prefix has survival
$1-p_j$, scales every rival debt by this survival, and leaves $b_j$
unchanged while scaling its suffix payoff by survival. This conclusion
does not identify the first paid coalition or imply strict harmonic
slack at a particular weight.

In the two-strict case extract the conditional state immediately before
the identified date and its suffix annotations. The initial exposure
vanishes, so the pre-date state has the original payoff and cap, by
the wait formula. The row probabilities have a convergent subsequence
with nonzero limit. At this row any participating outsider $a$ must
receive its cap $b_a>0$ from quitting immediately: its vanishing debt
dominates its row participation probability times the cap minus that
immediate offer. Some positive-probability rival subset $T$ consequently
has $Z_a(T\cup\{a\})>0$ and $T\ne\varnothing$; the actual coalition
$T\cup\{a\}$ occurs with positive probability there. Any outsider
waiting with positive probability also has an optimal wait branch, by
the same decomposition into nonnegative cap losses. Participating
debtors have no such obedience requirement. If both outsiders wait
surely, this argument leaves only debtor hazards and need not identify a
positive joint participation reward at this particular row. The independent
flag modifications above are private mixtures of two conditional
date distributions for each individual clock. Their product still gives
independent physical clocks, even when the approximants' outsider
probabilities vanish only in the limit.
