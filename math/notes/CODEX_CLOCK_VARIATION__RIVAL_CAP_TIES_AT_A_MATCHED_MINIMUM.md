# Rival cap ties and future moves at a matched minimum

**Scope.** Ordinary mathematics on W9, the two-mate sign pattern. At a first substantial row of the small common-raise minimum, each active owner requires another player whose immediate quit offer ties its full cap. On a crossed-pair opening with both outsiders strictly waiting, a perturbation of the literal child forces each active owner to move again with positive conditional probability. Neither statement closes W9.

The input is an arbitrary hypothetical W9 table without a uniform-equilibrium payoff. Use the native reduction and special common positive raise from [the one-escape proof](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md). All payoffs below for profiles and children are on that one raised game unless identified as native. Write $t>0$ for the common own singleton, $\Gamma$ for the native singleton matrix, $m>0$ for the infimum of the sum of four full terminal regrets, and $v>0$ for the common limiting joint Never probability of **every** minimizing sequence on this table. Owners draw their clocks independently. A full cap includes all pure deadlines and literal Never, hence all unilateral behavioral replacements. END means a deadline tending past every finite exit, with payoff $t$ when the other three never move. In native units its offer coincides with the literal Never offer.

The [same-law W9 argument](ASTRA_ESCAPE_FACE__PAIR_SOURCES_ON_THE_SAME_MATCHED_MINIMUM_LAW.md) shows all four END offers attain the caps in the compact limit, since all columns of $\Gamma^{-1}$ are positive. This is simultaneous equality of limiting offers and suprema. The reduction from the actual Fin4 game is `finFourUniformPayoff_iff_strictClasses` ([FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)). The checked positive root margin is `positive_minimum_fourPlayer_allOwner_quadraticMargins` ([TerminalSemanticPreemptedOwnerQuadraticMargin.lean](../../UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticPreemptedOwnerQuadraticMargin.lean)). The new claims below are outside Lean.

## Varying the first physical row

On an actual minimizing sequence select the first substantial row from Section 1 of the one-escape proof. Its pre-mark total exit probability tends to zero. Removing that prefix changes prescribed payoffs by a quantity tending to zero. It changes each END offer by a quantity tending to zero, by positively bounded marginal survivals and the same union bound. The child-of-prefix cap is at most the old cap plus a vanishing error: waiting through the prefix and then using an arbitrarily accurate child response is allowed. Conversely its cap dominates its END, and old END equals old cap in the limit. Thus the new root preserves all limiting payoffs, caps, and Never marginals. Pass to a subsequence on which the row hazards $q_i$ and all literal post-row child annotations converge. Write $U_i^+, B_i^+, n_i$ for child prescribed payoff, cap and marginal Never, and $D^+=\sum_i(B_i^+-U_i^+)$. Put $C=\prod_i(1-q_i)$. All $n_i$ and $1-q_i$ are strictly positive since $v=C\prod_i n_i>0$.

Vary these four row hazards, retaining the same child. Write $Q_i$ for the expected immediate Quit receipt against the rivals and $W_i(b)$ for the expected immediate passive receipt plus their survival times $b$. Each depends on rivals' hazards alone. The exact parent cap is $\max(Q_i,W_i(B_i^+))$ and the parent prescribed payoff is $q_iQ_i+(1-q_i)W_i(U_i^+)$. These continuous formulas extend to the retained limits via actual child realizers, even when no deadline attains a cap. On the original row $Q_i\le W_i(B_i^+)$ for all $i$, and each child cap equals child END. Indeed parent END waits through the row and its equality to the cap forces both conclusions since rival survival is positive.

Fix $k$ with $q_k>0$ and vary just $q_k$. The prescribed sum is affine and the cap of $k$ is constant. Each rival cap is a maximum of two affine offers. The resulting sum of regrets has a minimum at the interior value $q_k$. It is a **strict** minimum along this coordinate: equal debt at any other hazard would give a second minimizing sequence on the same table with a different limiting Never probability, since all other factors are positive. For a strict interior minimum of this piecewise affine function at least one rival must have a genuine corner. Thus some $i\ne k$ has $Q_i=W_i(B_i^+)$ and the two offers have different slopes as functions of $q_k$. The original price selection matters here. A maximum-Never choice among minima does not by itself give both strict sides. The assertion concerns a first substantial date with vanishing pre-mark mass; selecting some exact pair in the support of the overall law alone does not identify this row.

## Changing the literal child under a crossed pair

Suppose the only positive limiting hazards on this row are $q_a,q_b$, the two owners are **not** mates, and both outsiders strictly prefer waiting at their limiting child caps. The preceding result gives a genuine tie for each of the two participants, since each requires a different tying rival and both outsiders have been excluded. In particular $m=CD^+$. For $j=a$ write $l=b$, or conversely. Write $J_{jl}=r_j(\{j,l\})-t$. Indifference says
$$
 (1-q_l)(t-B_j^+)+q_l(J_{jl}-\Gamma_{jl})=0.
$$
Parent cap is $q_l(t+\Gamma_{jl})+(1-q_l)B_j^+>t$ by the root margin. Since $\Gamma_{jl}<0$, this implies $B_j^+>t$. The derivative of the indifference comparison with respect to the rival hazard is $(B_j^+-t)/q_l>0$.

Set $x=\Gamma^{-1} e_j>0$, $c_j=\sum_k x_k$, $\nu^+=\prod_k n_k$, $h_i^+=\nu^+/n_i$. Append a diffuse tail of small mass $\rho x_k$ per owner to the retained child, only after its old finite dates. The truncation, empty boundary test, independent graft and full cap formulas are (8) and the small-block expansions in [the complete graft proof](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md). The formulas are continuous on compact child annotations and their outputs are limits of actual calendars. In native units the original child END is active, so the new native cap differs by $h_i^+\rho (e_j)_i+O(\rho^2)$; the native prescribed payoff differs by $\nu^+\rho(e_j)_i+O(\rho^2)$. Raw caps are native caps plus $t$; raw prescribed payoffs are native prescribed payoffs plus $t(1-\nu)$. The new child debt therefore satisfies
$$
 D^+(\rho)=D^++\rho\nu^+[(1/n_j-1)-4t c_j]+O(\rho^2).
$$

Now retune the two opening hazards so that both participants' immediate offers equal their new wait offers. Each equation uses only the other participant's hazard, and its nonzero derivative proved above gives an interior solution near the original one (equivalently solve the two separate scalar linear equations). For $j$'s rival this yields
$$
 q_l(\rho)=q_l+\rho(1-q_l)q_l h_j^+/(B_j^+-t)+O(\rho^2).
$$
The hazard of $j$ itself changes by $O(\rho^2)$. The two outsiders continue to wait strictly for all sufficiently small positive $\rho$. The new parent regret sum is exactly $C(\rho)D^+(\rho)$ because the retained prescription has no stage defect at the child caps. It cannot decrease below $m=CD^+$. Taking the right derivative gives, at the same retained child, for *both* participants
$$
 1-n_j\ \ge\ 4t c_j n_j+\frac{D^+ q_l}{B_j^+-t}.                  \tag{1}
$$
In particular each participant has strictly positive conditional probability of a finite clock after that date. On the original sequence the later unconditional first-singleton probability for $j$ is at least $C(1-n_j)\prod_{k\ne j}n_k$ in the limit, by taking the event that all three other clocks survive forever after that row. This excludes a crossed pair of last moves by either member under the stated outsider inequalities. The same algebra applies to a mate pair if both corresponding child caps exceed $t$. The crossed signs force this cap condition without an extra assumption.

The infimum used in (1) is the **parent** infimum; indeed $D^+=m/C>m$. It cannot be applied to a later physical date by declaring the original child another minimizing root. An exact pair charged by the source law need not be the entire active set, and a tied outsider also prevents this two-equation construction from certifying its own wait. Which child edits survive such outsider ties remains open.

## Why reciprocal ties alone do not contradict the opening conditions

For any hard W9 matrix construct an actual table with own level $t>0$ and a one-row profile $q_i=1/2$ followed by AllNever. Denote the mate of $i$ by $d$ and the other two rivals by $a,b$. Fix $K>0$. On three rival hazards prescribe the immediate difference against the child cap $t$ to be
$$
 F_i(z)=K(z_d-1/2)(z_a+z_b).
$$
Choose passive pair and triple rewards arbitrarily, keeping the given singletons. For every nonempty subset $S$ of rivals define $r_i(S+i)=r_i(S)+F_i(\mathbf1_S)$. At the empty vertex the difference is already zero. Multiaffinity gives exactly the displayed polynomial at all hazards. Passive pair and triple receipts can be taken large enough that each opening cap exceeds $t+m_0$, where $m_0=t/4$ is the total opening debt. All four END and immediate offers tie at the displayed profile, every exact coalition has positive first-row probability, and the joint Never probability is $1/16$.

With this fixed child the exact full regret sum is
$$
 4t\prod_i(1-q_i)+\sum_i[\max(0,F_i(q_{-i}))-q_i F_i(q_{-i})].
$$
In the box $1/4\le q_i\le3/4$ the sum is at least $K\sum_i|q_i-1/2|/8$. The first term differs from its center value by at most $4t\sum_i|q_i-1/2|$. Thus $K>32t$ gives a strict local minimum over all four opening hazards at once. Yet all four surely quitting on date one is an original equilibrium: $F_i(\mathbf1)=K>0$ for every owner and rival exit is sure whatever the unilateral replacement. The local minimum therefore is not the global regret minimum. This example tests a proposed contradiction from local reciprocal ties and exact pair mass; it asserts no source of a counterexample.

## A common first-row constraint when outsiders tie

Write $F_i=Q_i-W_i(B_i^+)\le0$, $N_i=(1-q_i)n_i$, $H_i=C/(1-q_i)$ and $c_i=\mathbf1^\top\Gamma^{-1}e_i$. The previous positive-tail variation can be combined with an arbitrary first-row variation. There are four simultaneous numbers $\lambda_i$, with $\lambda_i=0$ if $F_i<0$, such that
$$
 0\le\lambda_i\le 1-(1+4t c_i)N_i,\qquad
 g_k=-\frac{CD^+}{1-q_k}-F_k+
       \sum_{i\ne k}(\lambda_i-q_i)\partial_k F_i .
$$
Here $g_k=0$ for every active $k$ and $g_k\ge0$ otherwise. The derivatives are the elementary one-date derivatives at the **fixed** child cap. The same four multipliers satisfy all eight bounds and stationarity or boundary comparisons simultaneously.

Indeed take any $y\ge0$ and append the small child tail in direction $x=\Gamma^{-1}y\ge0$. Simultaneously vary the opening by $\rho u$ for any vector $u$ with $u_k\ge0$ at inactive owners. For each tied cap the directional derivative is the maximum of the two endpoint derivatives; for strictly waiting caps only the wait derivative enters. Before the graft the debt as a function of hazards is $CD^++\sum_i[\max(0,F_i)-q_i F_i]$. From the preceding native formulas, the child cap derivative under the graft is $h_i^+ y_i$ and the child raw payoff derivative is $\nu^+(y_i+t\sum_k x_k)$. For the parent, a wait cap has child multiplier $H_i$, a quit cap has zero, and the prescription has multiplier $C$. Thus the full right derivative is the maximum over $0\le\lambda_i\le1$ on ties, zero elsewhere, of
$$
 \sum_k g_k u_k+C\nu^+\sum_i
 \left[\frac{1-\lambda_i}{N_i}-1-4tc_i\right]y_i .
$$
This maximum is nonnegative for every allowed $(u,y)$ by original parent minimality. The possible coefficient vectors form a compact convex polytope, since they depend affinely on $\lambda$. If it missed the dual cone of the allowed directions, strict separation from that closed cone would give an allowed direction where the maximum was negative. This proves the claim and handles boundary owners and tied outsiders on the physical limiting row.

In particular take a two-owner crossed opening on which both participants tie. Fix $j$ in the active pair, with rival $l$. Allow either outsider to tie. If every tying outsider $i$ has $\partial_l F_i\le0$, that outsider's term $\lambda_i\partial_l F_i$ in $g_l$ is nonpositive. The single remaining rival term must then satisfy $(\lambda_j-q_j)(B_j^+-t)/q_l\ge CD^+/(1-q_l)$. Combining this with $\lambda_j\le1-(1+4tc_j)(1-q_j)n_j$ and $C=(1-q_j)(1-q_l)$ gives (1) for this $j$. If a tying outsider has positive derivative, its term may instead pay part of the comparison. The linear constraints still apply without any outsider sign assumption.

## A strict local minimum against arbitrary complete calendar changes

At **every hard W9 singleton matrix** there is also a genuine table and child passing the common multiplier test. Its one-row profile is a strict local minimum of the *unrestricted* total debt in the total variation topology of the four initial private clock laws. The game nevertheless has a pure uniform equilibrium. Thus ruling out these local conditions for every genuine child is impossible, even using all small simultaneous perturbations of all future dates.

Use the same construction of a reward table from a comparison polynomial at the AllNever child, now taking
$$
 K_i=(5c_i)^{-1},\qquad F_i(z)=-K_i(z_d-1/2)(z_a+z_b).
$$
Choose any $0<t<\min_i K_i/2$ for the own level and use the prescribed native singleton matrix above it. Passive higher entries may again be taken large to make root cap margins arbitrarily large. At the first-date hazards $q_i^*=1/2$ all four immediate offers tie END. The limiting language is unnecessary: these are actual laws with one finite atom each. Put $C_*=1/16$ and
$$
 \lambda_i^*=\tfrac12-t/(2K_i)\in(0,1).
$$
At this point the only nonzero first derivative of $F_i$ is $-K_i$ in its mate's hazard. Substitution gives $g_k=0$ in all four coordinates. The residual $(1-\lambda_i^*)/N_i-1-4tc_i=t c_i>0$, since $N_i=1/2$.

For a nearby **arbitrary** profile write $q=q^*+u$ for its date-one hazards and $a_i$ for the probability that its literal child clock is finite, with $A=\sum_i a_i$. Near the displayed profile in marginal total variation, $|u|_1+A$ is small, and vanishes only at that profile. Write $y=\Gamma a$. Whatever the distribution on finite child dates, in raw units its deleted-owner END and prescribed payoff satisfy
$$
 E_i^+=t+y_i+O(A^2),\qquad U_i^+=y_i+tA+O(A^2).
$$
Indeed the probability that two different private child clocks are finite is at most $\sum_{j<k}a_ja_k$; when exactly one is finite the prescribed receipt is its singleton and the END offer retains the own level if all rivals draw Never. All error constants depend only on the fixed table. In particular $y_i$ may have either sign. END remains a valid lower bound for the full cap if its value is only approached by late finite deviations.

For any $0\le\lambda_i\le1$ lower bound each parent cap by $\lambda_i Q_i+(1-\lambda_i)W_i(E_i^+)$. Subtract its true prescribed value and sum. At $(u,a)=(0,0)$ the lower bound is $4t C_*$ for any such $\lambda$. Its expansion about that point is
$$
 4t C_*+\sum_k g_k(\lambda)u_k+
 C_*\left[\sum_i(1-2\lambda_i)y_i-4tA\right]
 +O((|u|_1+A)^2).
$$
The error is uniform over every allowed $\lambda$ and every actual child by the preceding probability estimate and bounded coefficients of the opening polynomials. At $\lambda=\lambda^*$ the bracket equals $tA$, since $(1-2\lambda_i^*)=5tc_i$ and $c^\top\Gamma=\mathbf1^\top$. Select a fixed $\delta>0$ small enough that the entire $\delta$-box around $\lambda^*$ lies in $(0,1)^4$ and the bracket remains at least $tA/2$ throughout it. This is possible uniformly over $a\ge0$, since $\sum_i|y_i|\le (\max_j\sum_i|\Gamma_{ij}|)A$.

Take $\lambda_i=\lambda_i^*-\delta\,\mathrm{sgn}(u_d)$ where $d$ is the mate of $i$ and $\mathrm{sgn}(0)=0$. Then $g_d(\lambda)=-K_i(\lambda_i-\lambda_i^*)$ and the opening linear term is at least $\delta\min_i K_i\,|u|_1$. The resulting lower bound for the true debt exceeds $4tC_*$ by a fixed positive multiple of $|u|_1+A$ throughout a sufficiently small punctured neighborhood. No restrictions on unilateral deviations, the number of dates, or the conditional timing of these perturbed profiles were used.

For either crossed pair quitting surely at date one, each member sees one nonmate and has $F_i=K_i/2>0$. Each outsider sees its mate and one nonmate and has $F_i=-K_i/2<0$. Some opponent therefore absorbs surely under every unilateral replacement, and these first-date comparisons prove exact equilibrium with that pair as the first exit. This is an equilibrium on the constructed original table. The other profile's positive local minimum does not attain the global infimum. The crossing rule works for every one of the four crossed pairs.

The same local minimum can coexist with failure of **every pure profile that always plays the same action**. Keep $K_i,t$ from this section and give $F_i/K_i$ the following eight pure rival values, extended multiaffinely. The columns count nonmate rivals who quit.
   
| Mate | 0 | 1 | 2 |
|---|---:|---:|---:|
| Wait | 0 | −4 | 10 |
| Quit | 5 | −1 | −5 |

The sum of its eight vertex values, counting both ways to have one nonmate, is zero. Their sum over the four vertices where the mate quits is $-2$ and over the four vertices where either specified nonmate quits is zero. Thus at the midpoint its value and gradient match the preceding polynomial exactly. The entire total variation proof uses only those values and derivatives and applies unchanged. A singleton faces entry by its mate, a mate pair faces outsider entry, a crossed pair loses a participant, every triple loses a member of its internal matched pair, and everyone strictly gains by withdrawing from grand. At AllNever the positive own level is profitable.

For any chosen crossed pair $j,l$, set its two constant hazards by $q_l=\Gamma_{jl}/(\Gamma_{jl}-4K_j)$ and the analogous equation with the roles exchanged. Both lie strictly between zero and one. Only this pair plays. For each participant its immediate quit receipt equals the wait-forever payoff $t+\Gamma_{jl}$ from the designated rival, so all complete unilateral replies yield that same expectation. For either outsider $i$ raise its passive reward at $\{j,l\}$ to $L$, keeping the preceding vertex differences by the rule for constructing the participating entries. If $H=(1-q_j)(1-q_l)$ and $P_i$ is its expected current passive payoff with zero on survival, its wait-forever value is $P_i/(1-H)$. Its current quit offer is $P_i+Ht+F_i(q_{-i})$. The wait advantage is therefore $H(P_i/(1-H)-t)-F_i(q_{-i})$, which grows to infinity as $L$ does, since $q_jq_l>0$. Assigning one sufficiently large common $L$ to all passive pair and triple entries works for all crossed pairs at once and also supplies the stated root cap margins. Every player faces geometric absorption by a rival despite a unilateral replacement. Each of these mixed stationary profiles consequently supplies an original uniform-equilibrium payoff. Here the strict positive local minimum and all four feasible global comparisons remain separated, even though none of the pure stationary profiles suffices.

## All diffuse prefixes preserving the three followers at the positive W9 branch

This is a nonlocal comparison on the **original table with its fixed higher receipts**, distinct from the small-common-raise minimum above. Take the absorbing limit of the [fully active positive stationary branch](ASTRA_MATCHED_STATIONARY__TWO_OPPOSITE_BRANCHES_AT_EVERY_PIVOT.md#the-two-local-solutions) for a specified pivot $o$. Its mate is $m$; the other two owners $i,k$ are each other's mates. Every rival-deleted law of each actual positive-branch profile absorbs. Consequently one may do all computations in native units. The signed levels add the same respective constants to prescribed payoffs and full unilateral offers.

Consider a finite independent diffuse prefix described in backward tail-mass units. Its four accumulated exiting masses $\mu_j$ are continuous nondecreasing functions starting at zero. At backward time $t$ the total weight is $W(t)=1+\sum_j\mu_j(t)$; extending the unnormalized assigned payoff of row $e$ adds $\sum_j\Gamma_{ej}\,d\mu_j$. Relative to the full local weight, the infinitesimal added hazards are $d\mu_j/W$. This describes atomless independent hazards with no simultaneous exits, up to nondecreasing time change. We require all three followers $m,i,k$ to be obedient throughout; the pivot's timing is free. In unnormalized units each follower's assigned stock $b_e$ must stay nonnegative and $d\mu_e$ must be carried by $\{b_e=0\}$. These conditions are also sufficient: each immediate quit pays zero, and waiting gives precisely the remaining passive integral and continuation, with equality to quit on the owner's own timing mass. The assertion below classifies these exact diffuse prefixes, their implementations by arbitrarily fine dates, and limits of the resulting scalar comparisons. It does not assert that every approximately obedient prefix admits an exactly obedient repair in this family.

Let $w^+,w^-$ be the two vectors of the cited branch theorem, normalized to pivot component one. On $w^+$ all entries are positive, $(\Gamma w^+)_o>0$ and every follower row sum is zero. On $w^-$ the mate is silent, both crossed owners move, $(\Gamma w^-)_i=(\Gamma w^-)_k=0$, $(\Gamma w^-)_m>0$, and $(\Gamma w^-)_o<0$.

**Classification.** Ignoring pauses, every permitted prefix has at most the following three phases in *backward* order:

1. rates proportional to $w^+$;
2. rates proportional to $w^-$;
3. one of $i,k$ moves alone until the available stock of $m$ is exhausted or the prefix ends.

Any phase may be empty if the stock inequalities permit it. In particular no number of switches between the two stationary branches can splice the negative branch back into the positive branch while preserving all three followers by diffuse play.

At the positive-branch child all three follower stocks vanish. The product rule for continuous bounded-variation paths gives $d(b_i b_k)=b_k\,db_i+b_i\,db_k\le0$: each positive term is a mate singleton coefficient times $b_e\,d\mu_e=0$, and the contributions from $o,m$ have negative coefficients. The product is nonnegative and initially zero, so vanishes throughout. Where $b_i>0$, one has $b_k=0$, $d\mu_i=0$ and $db_k=\Gamma_{ko}d\mu_o+\Gamma_{km}d\mu_m=0$. Both coefficients are strictly negative, hence neither $o$ nor $m$ moves there. Only $k$ can move and $db_i=\Gamma_{ik}d\mu_k\ge0$. By continuity this positive interval cannot end at another zero of $b_i$. Interchanging $i,k$ gives the third phase and its exhaustion condition ($\Gamma_{mk}<0$).

Before such a phase both crossed stocks vanish. Their balance equations uniquely give the two crossed rates as positive linear combinations of $d\mu_o,d\mu_m$, by dividing their respective equations by the positive coefficient of the crossed mate. Substitution yields
$$
 db_m=\alpha\,d\mu_o-\beta\,d\mu_m,
 \qquad \alpha=(\Gamma w^-)_m>0,\quad\beta>0.
$$
Indeed at $d\mu_m=0$ the balanced rates per unit pivot are exactly $w^-$; extra $d\mu_m$ requires more of both crossed rates, each adversely priced by $m$. Once $b_m>0$, only the $w^-$ rates are permitted and $b_m$ is nondecreasing. Before its first positive interval, $b_m=0$ identically, forcing the remaining rate ratio to give $w^+$. This proves the classification, including arbitrary singular atomless doses. The displayed phases conversely satisfy the follower tests.

Here is the exact nonlocal comparison for the pivot. Write $T_\pm=\sum_j w_j^\pm$, $\theta_\pm=(T_\pm-1)/T_\pm$ and
$$
 a_\pm=(\Gamma w^\pm)_o/T_\pm,\qquad e_\pm=a_\pm/\theta_\pm,\qquad
 b_-=(\Gamma w^-)_m/T_->0 .
$$
The true positive-branch child assignment and cap of $o$ are $a_+>0$ and $e_+>a_+$, respectively. The positive phase preserves them. Write $s\in[0,1]$ for total survival of the negative phase. After this phase the updated pivot assignment and cap, and the mate stock in normalized units, are
$$
 U(s)=s a_++(1-s)a_-,\qquad
 B(s)=\max\{0,s^{\theta_-}e_++(1-s^{\theta_-})e_-\},\qquad
 b_m(s)=(1-s)b_- .
$$
The survival after deleting the pivot is $s^{\theta_-}$ since the rival share of the total hazard is constantly $\theta_-$. Their mean conditional singleton receipt for $o$ is $e_-<0$, so its best deadline is at the start or after the whole negative phase. For the positive phase the mean is $e_+$ and the retained end cap is $e_+$; any earlier stopping opportunity in the phase pays at most this value. The equality for the starting child follows by taking stationary geometric limits, including the true pivot payoff after deleting its clock. These observations justify the full cap, rather than just a selected endpoint offer.

Choose the last solo owner $j=i$ or $k$ and let $z$ be survival of its solo phase. Then the possible values satisfy
$$
 \frac{-\Gamma_{mj}}{(1-s)b_--\Gamma_{mj}}\le z\le1,
$$
exactly the mate's stock constraint. The pivot remains silent and faces only a hostile singleton. Its final full regret therefore equals
$$
 \max\left\{z(B(s)-U(s)),\ -zU(s)-(1-z)\Gamma_{oj}\right\}.       \tag{2}
$$
All these expressions give actual limiting payoff/cap pairs on the fixed original game. For finite doses subdivide each constant-proportion phase into slots with maximal total hazard tending to zero, using independent hazard draws. The probability of a tie in prescribed play is bounded by the mesh times the sum of hazards, and a forced reply hits a tie with probability at most the mesh. The remaining singleton integrals and deleted-rival survivals are the uniform limits of their finite products and sums, also for deadlines inside a phase. Append the actual positive-branch child, taking a diagonal sequence. For $s=0$ pass to the limit of finite negative phases. At every finite implementation all rival-deleted laws absorb, as they do in its retained tail.

Minimizing (2) over the two compact strips, one for each $j$, is therefore the exact infimum on this comparison family. It is strictly positive for every fixed hard W9 matrix: for $s>0$ the pivot can play its prescribed negative-phase prefix and then select its child best response, giving $B(s)-U(s)\ge s(e_+-a_+)>0$. At $s=0$ the difference is $-a_->0$. The allowable $z$ has a strictly positive lower bound, and continuity yields the positive infimum. This excludes a zero-debt nonlocal splice even though the pivot's stationary preferences have opposite signs on the two source branches. A material date changes the follower stock equations through the actual participating and passive nonsingleton receipts; (2) gives no lower bound on such calendars or on the unrestricted original minimum.
