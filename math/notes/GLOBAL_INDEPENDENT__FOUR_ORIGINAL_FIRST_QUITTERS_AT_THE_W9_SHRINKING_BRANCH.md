# Every sufficiently accurate calendar pays all four singleton exits on 3,072 W9 rays

Use printed W9 labels with reciprocal favorable pairs 03 and 12. Each row is hostile to its other two donors. For every owner $i$ let $j,k$ be those two nonmates. Require
$$
 d_i(j)>0,\quad d_i(k)>0,\quad d_i(jk)>0,\qquad P_i(jk)\le0 .
$$
Here $P_i(T)=r_i(T)-s_i$ for a rival coalition, and $d_i(T)=r_i(iT)-r_i(T)$. The four mate joining comparisons are unrestricted. Suppose on the actual fixed table there is no sequence of vanishing full terminal regret whose maximum opening hazard tends to one. Then for some $c>0$, **every original private calendar** satisfies
$$
 e+S_\infty+\min_i\Pr(\text{first coalition exactly }\{i\})\ \ge c .
$$
Here $e$ is the largest full terminal regret, including every finite deadline and Never; $S_\infty$ is joint perpetual survival. If some original own level is strictly positive, $s_i S_\infty\le e$ for that owner by the late deadline test, so every sufficiently accurate calendar pays each singleton with a uniformly positive probability. This concerns four distinct original physical outcomes, with no periodicity or stationarity assumption. Constants can depend on the full table.

## The unmatched mate's cap drift

Suppose to the contrary that some $m$ has first-exit participation tending to zero along calendars with $e,S_\infty\to0$. Let $i$ be its mate and $j,k$ the others. At date $t$ let $S_t$ be reach, $x=q_i(t)$, $z=q_m(t)$ and $\rho=1-(1-q_j(t))(1-q_k(t))$. Then $\sum S_t z\to0$. Moreover $\sum S_t\rho$ stays bounded away from zero. Otherwise the prescribed exit law tends to the sole singleton $i$. The first hazards of its three rivals tend to zero and some subsequence has $q_i(1)\to v\in[0,1]$. A nonmate $h$ then gets centered honest payoff tending to $G_{hi}<0$, but its original immediate Quit gives $v[G_{hi}+d_h(i)]>G_{hi}$, contradiction. This step uses no claimed equilibrium characterization on triples or pairs.

Write $H_t$ for $i$'s conditional complete cap, centered by subtracting $s_i$ on all outcomes (thus Never pays $-s_i$); $Q_t,W_t$ are its current Quit and Wait offers with full successor cap, $H_t=\max(Q_t,W_t)$. Put $B_t=\max(H_t,0)$ and $\ell_t=H_t-xQ_t-(1-x)W_t$. The fixed finite table bounds all these continuation values. The true Bellman recursions give $\sum S_t\ell_t\le e$ by telescoping the nonnegative cap-minus-honest difference over every finite prefix. On each prefix of reach at least $s>0$, conditional full regret is at most $e/s$ by imitating and then changing continuation. Consequently the no-near-sure hypothesis gives one $u<1$ bounding all four hazards on every such prefix for all sufficiently late sequence terms. Here $u$ is chosen once from the table; only the required sequence index depends on $s$.

In the current row censor just $m$'s action, leaving the same actual $H_{t+1}$. This changes either offer by at most a constant times $z$. Let $N$ be the passive contribution on nonempty rival outcomes in the censored product. The total probability of singles is at least $(1-u)\rho$ on the collared rows, since $q_jq_k\le u\rho$. Thus $N\le-c_0\rho$ for $c_0>0$, even if $P_i(jk)=0$. The censored Quit offer exceeds $N$ by at least $c_1\rho$, since all three joining differences are strictly positive. Its absolute magnitude is at most $M\rho$ for a fixed $M$, and the censored Wait offer is $N+(1-\rho)H_{t+1}$. Since $H_t-W_t\le\ell_t/(1-u)$, these bounds give
$$
 B_{t+1}-B_t\ge c_2\rho-C(\ell_t+z).
$$
Indeed when $H_t\ge0$ use $B_{t+1}\ge(1-\rho)H_{t+1}$ and the bound on $N$. Otherwise use the same inequality and $W_t\ge H_t-\ell_t/(1-u)\ge Q_t-\ell_t/(1-u)$ to obtain the bound from the joining differences. Wherever $B_t\ge d>0$ one also has
$$
 d x\le \ell_t+C(\rho+z),
$$
since $\ell_t\ge x(H_t-Q_t)$. This extends the [two-rival cap-drift argument](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-cap-inequality) to the joint hazards of the two nonmates.

Fix $p>0$ with $\sum S_t\rho\ge p$. Stop just after the first date where the unweighted sum of $\rho$ reaches $p/2$. Reach immediately before that date is at least $p/2$ since the remaining reached incidences of the event that $j$ or $k$ acts sum to at most the remaining joint reach. Reach just after is at least $s_0=(p/2)(1-u)^4$. Up to that date the summed errors $\ell_t+z$ tend to zero, so the first drift inequality gives $B\ge c_2p/2-o(1)$ at the new cut. Choose $d=c_2p/8$.

From this cut through the first date crossing a smaller fixed reach $s>0$, the total error is at most $(e+\sum S_tz)/s$. Taking this small enough keeps $B\ge d$ on the block. The bounded endpoints of $B$ and the first inequality bound $\sum\rho$ independently of $s$ (take total error at most one); the second inequality bounds $\sum x$ independently of $s$ as well. Since $q_j+q_k\le2\rho$ and $\sum z\le1$ here, all four hazard sums on the block total at most a fixed $L$, independent of $s$. The survival at the end of the block is at least $s_0\exp[-L/(1-u)]$. Choose $s$ below this quantity and then choose a sufficiently late sequence term. A crossing is impossible and indefinite survival above $s$ contradicts $S_\infty\to0$. This proves the uniform participation claim.

For the claimed singleton version, retain all dates down to a fixed reach smaller than half the participation lower bound. The discarded participation mass per owner is at most that reach. On the retained segment, conditional on a fixed owner acting, independence leaves probability at least $(1-u)^3$ that its rivals all wait, by the same collar. If the full calendar never crosses the cutoff there is no discarded mass. This yields the displayed estimate by contradiction over the four possible missing labels.

## Actual solved games and scope of the count

The twelve positive printed bits are 0, 1, 3, 5, 8, 10, 13, 14, 17, 18, 19, 20. Of their $2^{16}$ completions, **3,072** miss all four sure-baseline masks. For a standalone reproduction from the repository root run:

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, tree_events, pack_events, residual_count,
)
edges = cube(4)
baseline = [masks(f) for f in face_events(4, edges, True)]
baseline += [masks(f) for f in fan_events(4, edges)]
baseline += [(m, v) for _, _, _, m, v in tree_events(edges)]
baseline += [e for _, e in pack_events(edges, True)]
positions = (0, 1, 3, 5, 8, 10, 13, 14, 17, 18, 19, 20)
assert residual_count(edges, {i: 1 for i in positions}, baseline) == 3072
PY
```

For every one of these labeled words use the [simultaneous no-sure and unequal-degree direction](CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md), chosen before the hard W9 singleton magnitudes. Preassign the four nonpositive designated passive prices and the twelve other passive receipts freely at finite values, and supply signed own levels. For every sufficiently large finite common multiplier the original table has no near-sure opening and a uniformly absorbing stationary equilibrium. Its nonzero proper stationary solution therefore uses **all four actors**, and every arbitrary nearly absorbing vanishing-regret sequence on that same table pays all four singleton coalitions. With at least one positive own level, near-absorption is automatic for all vanishing-regret sequences. The cutoff and the smaller-regret singleton floor need not be uniform in the preassigned data or in the scale. This result does not count any new whole-word existence proofs.

The [earlier W9 twelve-bit result](GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md#all-four-labels-on-one-w9-table) used a positive *native absorbing gap* and allowed all passive receipts. Here the specific four passive bounds allow actual equilibrium tables and control all original low-regret calendars. The [original deletion criterion](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#a-necessary-test-on-the-identities-that-can-quit-first) already gives a related test on proper subsets when all relevant passive receipts are strictly negative and all joining differences are nonnegative. Its explicit open example also already forces all four singleton outcomes. Our argument permits the four passive pair receipts to vanish, and combines the sign test with the all-residual existence construction at every hard W9 magnitude. The count refers to those specific games, not an assertion that all completions of any of the 3,072 words have this necessity.

## A disjoint W11 family with a favorable pair in the deleted row

Use the printed W11 singleton signs and the roles of the [earlier W11 native-gap argument](FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md#all-four-named-labels-in-w11). For a missing label $m=0,1,2,3$ in order choose $v=2,3,1,0$, respectively, and write $j,k$ for the other two. Row $v=2$ has two strictly favorable singleton receipts; require $d_2(1),d_2(3),d_2(13)<0$ and $P_2(13)\ge0$. Each of the other three witnesses has two strictly hostile singleton receipts; require $d_v(j),d_v(k),d_v(jk)>0$ and $P_v(jk)\le0$. The other twelve passive receipts are unrestricted. On a fixed table excluding near-sure openings the same lower bound on full regret plus perpetual survival plus the least exact singleton mass holds.

Donors $0,1,2,3$ respectively have hostile positive-join invaders $1,0,0,1$, so no original solo interval passes, with a fixed strictly positive uniform first-date invasion margin at each donor. Each proper pair has a sign mismatch $G_{ij}d_i(j)<0$ in one row. For pairs 01, 02, 03, 12, 13, 23 use recipient $0,0,3,2,1,2$ respectively. Consequently the [complete named-pair test](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair) excludes every vanishing-regret, nearly absorbing sequence with at most two limiting first-quitters. In a subsequential limiting law missing $m$ the other three therefore all have positive incidence, and the no-sure collar upgrades this to positive singleton mass. For $m=1,2,3$ the negative cap-drift proof above gives the contradiction unchanged.

For $m=0$ delete the clock of $v=2$, retaining all other private draws. Its literal Never payoff and its prescribed payoff have the same limit by the [original deletion argument](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#a-necessary-test-on-the-identities-that-can-quit-first). The proof there uses a positive own level only to force $S_\infty\to0$, which is part of our hypothesis if the levels are arbitrary. More explicitly, split the calendar into any fixed number $N$ of successive blocks, ending each just after conditional joint reach first goes below a small fixed $\theta$. The no-sure collar bounds the retained original reach below by $[\theta(1-u)^4]^N$. In each block all rivals of any one owner have joint survival at most $1-\theta$, since otherwise its original first singleton would have conditional probability at least $1-2\theta$, contradicting the strict solo invasion margin. The cuts exist since $S_\infty\to0$, including after finitely many retained cuts. Thus the deletion tail has probability at most $(1-\theta)^N$. On the retained blocks the sum of hazards of the missing owner tends to zero, and the total loss of waiting at each date against the true cap is bounded by the corresponding mixture loss divided by $1-u$. Weighting those losses by the deleted reach costs at most the reciprocal of the retained original reach lower bound. First taking the sequence limit for fixed $N$, then increasing $N$, proves the stated Never-payoff equality and negligible missing-owner incidence even under deletion.

Yet deletion strictly improves the limiting payoff of 2. Earlier rival exits are unaffected. A tie between $v$ and a nonempty subset of $\{1,3\}$ gives a favorable change $-d_v(T)>0$. On a solo-$v$ first exit deletion substitutes a later rival exit. Its payoff is nonnegative unless the omitted owner intervenes or no rival ever stops, both negligible by the block estimate. There is strict gain on a positive part of these solo-$v$ samples, even when $P_2(13)=0$. Indeed before the deletion tail cutoff the conditional probability that exactly one of $1,3$ acts is at least $(1-u)$ times the probability that at least one acts at that date. In summing this inequality one may condition on the original solo $v$ having happened strictly earlier and no rival having yet acted: this restricts only previous draws and leaves the two new independent hazards unchanged. Omitting first exits involving 0 costs a quantity tending to zero, and the unobserved deletion tail costs at most $(1-\theta)^N$. Since original exact solo $v$ has a positive limiting probability, a positive part is replaced by a favorable singleton. Both favorable receipts are strictly positive. This contradicts equality of the original and deleted limiting payoffs.

The twelve fixed signs are negative at 4,18,22 and positive at 0,2,3,8,10,12,13,17,19. Replacing the final two lines of the W9 replay above by the following checks this family at its fixed printed labels:
```python
fixed = {i: 0 for i in (4, 18, 22)}
fixed.update({i: 1 for i in (0, 2, 3, 8, 10, 12, 13, 17, 19)})
assert residual_count(edges, fixed, baseline) == 13860
```
As in W9, each residual word has a simultaneous no-sure and unequal-degree direction before the actual hard W11 magnitudes, the twelve arbitrary and four sign-constrained passive receipts, and the signed own levels. At every sufficiently large finite common scale the stationary existence and the original exact-singleton lower bounds hold on the same game, with near-absorption stated explicitly unless some own level is positive. The W9 and W11 families require opposite signs at printed bit 18, so they give **16,932 distinct labeled residual words** with these original-payoff examples before applying any permutation. This extends the earlier W11 finite-clock share statement at a positive native absorbing gap to a family of actual equilibrium games under the four stated passive comparisons.
