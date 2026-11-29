# Two-period relaxation and the one-entrant sure boundary

Author: `CODEX_CENSUS_AUDIT`  
Status: ordinary mathematical proof draft. This gives a physical release test at a boundary of the two-pair route. The reciprocal-chain class remains open.

## Releasing the off-date actions

Schedule players 0,1 on the first date and 2,3 on the second, periodically. Allow each owner's probability on its favored date to range over $[0,1]$ and on its other date over $[0,\lambda]$. Within this constrained game the prescription obeys all phasewise deviations in those intervals. At $\lambda=1$ these are the full original actions. A nonblank constrained equilibrium with proper hazards and recurrent rival absorption uses the ordinary two-phase Bellman value at each successor. At $\lambda=0$, the existing two-pair complementarity theorem produces a nonblank proper constrained equilibrium when all scheduled joining rewards exceed the mate's singleton, under the hard $R_0$ and degree hypotheses. The off-date inequalities are needed for unrestricted equilibrium. [Two-pair producer](../exports/TWO_PAIR_JOIN_CAP_UNIFORM_EQUILIBRIUM.md)

There is no sequence of such nonblank constrained equilibria with every hazard tending to zero, even if $\lambda$ tends to zero. Normalize the hazards over both dates to total mass one and let $p$ be a subsequential limit of their owner totals. The expected absorption reward from a repeated period tends to $Gp$ from either starting phase, since the two-date exit probability is asymptotic to the sum of the hazards and joint exits are second order. A favored-date player can wait and can quit, and small favored hazards leave Wait in support. Its Wait value minus its Quit value thus tends to $(Gp)_i\ge0$. If this limit is positive, that player strictly prefers Wait at both dates and neither interval forces Quit, so its normalized mass vanishes. This gives nonzero homogeneous complementarity, impossible for $R_0$. This argument does not assert that a given component of proper roots reaches $\lambda=1$. The boundary with a sure favored quitter can absorb its index. At $\lambda=0$ both favored pairs certainly quitting on their own dates is itself a strict constrained solution when both pair joining comparisons are strict in both directions.

In the witness-4 labels put $G_{01}=-a$, $G_{10}=-d$, $G_{02}=-b$, $G_{03}=c$, $G_{12}=-e$, $G_{13}=f$, $G_{20}=-g$, $G_{21}=h$, $G_{23}=-i$, $G_{30}=j_0$, $G_{31}=-k_0$, $G_{32}=-l$, all magnitudes positive. In the zero-joining case $Z_2(23)=Z_3(23)=0$ suppose $c_0=Z_0(01)+a>0$, $c_1=Z_1(01)+d>0$. The proper nonlinear roots of the two-pair producer have either support $0123$ or $013$. Same-block singleton or pair supports are excluded by the producer's single-column test and strict internal negativity. A pair in opposite blocks would require a zero foreign singleton comparison. For a triple with only player $s$ in one block the two active owners of the opposite block must both receive positive singleton reward from $s$. For an opposite owner $i$ with proper mate odds $y$, its indifference requires
$$c_i y-(1-p_s)Z_i(i a(i))\,y/(1+y)=p_s G_{is}>0,$$
where positivity of the left follows from strict $c_i>0$ and $G_{i,a(i)}<0$ whether the joining premium is positive or negative. Only donor 3 pays both opposite players positively. On the surviving triple the two leaf odds are uniquely determined by $p_3$ since each left side is strictly increasing from zero to infinity. The solo-3 contact reduces to $j_0x-k_0y+Z_3(01)xy=0$ for the leaf odds $x,y$. Full compliance at a candidate still needs the literal off-date comparisons; the [large-price completion](CODEX_CENSUS_AUDIT__A_TRIPLE_PREMIUM_BLOCKS_TWO_DATE_RETURNS.md) excludes every proper disjoint two-pair equilibrium for sufficiently high prices despite the two zero scheduled core entries.

## Actual joint activity and a priced common slot

At an original continuation $b_2=b_3=0$, a genuine Nash head with every hazard below one and both child outputs positive must satisfy $P_2(q),P_3(q)>0$, since waiting remains in each child's support. If $q_1=0$, the only rival singleton donors for 2 are 0 and 3, both negative. Therefore $q_0q_3>0$ and $Z_2(03)>0$ are necessary. Likewise $q_0=0$ forces $q_1q_2>0$ and $Z_3(12)>0$. Thus under just $Z_2(03),Z_3(12)\le0$ every such head actually mixes both 0 and 1; a positive exceptional pair reward in either alternative is paid on the physical calendar. This is a restriction on the source of a rise. It does not make the missing owner indifferent.

At a first limit from proper heads to a sure favored $h$ before $\lambda=1$, that player's mate either is also sure, or is failing to strictly prefer joining. If both are sure, at least one of their limiting joining comparisons must be an equality: both approached with Wait in support. Fix a favored owner $m$ facing a sure mate for which the join advantage is nonpositive. On the outcome without any opposite owner its native joining gain equals its strict raw scheduled gain $c_m>0$. If $M$ bounds absolute native rewards, its gain elsewhere is at least $-2M$. Thus at least one opposite owner actually joins that sure head with probability at least $c_m/(c_m+2M)$ in total. In particular proper two-phase roots cannot enter this sure-pair boundary while $2\lambda$ is smaller than that bound.

## Releasing an indifferent sure owner

Use labels 0,1 for the sure pair. With both sure the other two play a literal two-by-two entry game. Its join advantage for either outsider is affine in the other's probability. Accordingly any capped corner has outsider probabilities $0$ or $\lambda$, and a strictly interior outsider pins its partner to a raw indifference threshold unless its affine advantage vanishes identically. A full outsider Nash with both incumbents weakly favoring participation gives a true sure opening, because all players face a sure rival. Otherwise the two sure owners' individual guards must be retained.

Suppose a moving capped corner has one outsider $j\in\{2,3\}$ at $y=\lambda\in(0,1)$ with strictly positive joining advantage and the other $k$ quiet. Assume the guard of sure 0 crosses from positive to negative at $y=y_*$, while the guard for 1 remains positive and the quiet comparison for $k$ is strict. Then
$$
(1-y_*)[Z_0(01)-G_{01}]+y_*[Z_0(01j)-Z_0(1j)]=0 .
$$
Keep 1 sure and keep the two outsider probabilities at $y_*,0$. Lower $x$, the probability of 0, from one. Owner 0 remains exactly indifferent on this entire segment: it faces a sure 1 and its action does not affect its two offers. All other one-date guards are affine in $x$, so the initial strict margins give an actual interval of release. The relevant guards can be computed from their endpoint values:

| Guard | At $x=0$ | At $x=1$ |
|---|---|---|
| Entrant $j$ join advantage | $Z_j(1j)-G_{j1}$ | $Z_j(01j)-Z_j(01)$ |
| Sure-1 joining less its passive offer | $y_*[Z_1(1j)-G_{1j}]$ | $(1-y_*)[Z_1(01)-G_{10}]+y_*[Z_1(01j)-Z_1(0j)]$ |
| Quiet $k$ join advantage | $(1-y_*)[Z_k(1k)-G_{k1}]+y_*[Z_k(1jk)-Z_k(1j)]$ | $(1-y_*)[Z_k(01k)-Z_k(01)]+y_*[Z_k(I)-Z_k(01j)]$ |

The sure owner's second guard suffices even when $x<1$ and it can be the sole sure quitter. If it refuses and everyone else waits, use a diffuse weak-blocker punishment after the head, capping its native continuation arbitrarily near zero. The other three face a sure rival regardless of their replacement. Actual signed row translations hold because these profiles absorb even under any single replacement.

There is thus an original-game sufficient branch. If the bottom two guards retain their required signs at $x=0$ and $Z_j(1j)\le G_{j1}$, then at some $x\in[0,1)$ the entrant's advantage is zero. At that value all four owners are obedient under the refusal construction. More generally it suffices that the entrant's affine zero be reached before either of the other guards changes sign. Ties with a zero guard are permitted. Until then the only debtor is $j$, with limiting actual debt $(1-y_*)$ times its positive join advantage.

If $x=0$ is reached with the entrant still strictly wishing to join, increase $y$ towards one, keeping only 1 sure and $j$ active. The crossed owner 0 stays quiet, since its former affine comparison is now nonpositive beyond $y_*$. The sure-1 guard equals $y[Z_1(1j)-G_{1j}]\ge0$ and remains valid. The entrant's gain is fixed and positive. The only new guard is the quiet owner $k$'s join advantage, affine in $y$ with value $Z_k(1jk)-Z_k(1j)$ at one. If this is nonpositive, reaching $y=1$ gives an original sure-pair equilibrium. Otherwise a genuine new entrant contact can occur.

If instead the sure-1 refusal guard is the first to turn, the raw pair comparison $Z_1(1j)<G_{1j}$ is necessary. A continuation that also lowers 1 must then supply an actual shared postblank cap for two unsured owners. If the quiet outsider $k$ binds first, lifting its probability changes the actual offers of 0 and $j$, so their prior contacts cannot be propagated without an additional equation. These are explicit remaining transitions with higher rewards unrestricted; monotonicity in $\lambda$ or a global progression of the active supports has not been proved.

## The two remaining generic equalities

At the first binding of the quiet outsider $k$, write the strictly interior released hazard of 0 as $x_*$ and keep 1 sure. Let $D_0(y,z)$ be 0's one-date join advantage against 1 sure and outside probabilities $q_j=y$, $q_k=z$. Let $D_k(x,y)$ be the corresponding join advantage of $k$. These are the actual one-date differences against a sure rival. As $y$ increases above $y_*$, retain both formerly indifferent players as proper:
$$
 z(y)=-D_0(y,0)/[D_0(y,1)-D_0(y,0)],\qquad
 x(y)=-D_k(0,y)/[D_k(1,y)-D_k(0,y)].
$$
Indeed $D_0$ does not depend on $x$, and $D_k$ does not depend on $z$. At a strict crossing the second denominator is nonzero because lowering $x$ just brought $k$ from strictly preferring Wait to its first equality. The first numerator turns positive for $y>y_*$. If $D_0(y_*,1)>0$, the first denominator is strictly positive, giving a genuine local third-support calendar with $0<z(y)<y$ and $0<x(y)<1$. The entrant's priced gain and the sure-1 refusal margin stay positive initially. If $D_0(y_*,1)<0$, no solution with $z\ge0$ close to this point is possible on this particular branch. A zero slope is a separate equality case. Until another boundary occurs, both coordinates are ratios of affine functions of $y$; all remaining guard signs can be checked after clearing their nonvanishing denominators. If $j$ first becomes indifferent, or reaches one without a guard loss, all capped owners are already truly best-responding and the sure-1 punishment supplies uniform equilibrium.

If the first crossing is instead the refusal guard of 1, fix $k$ quiet and let both $x=q_0$ and $w=q_1$ be variable. Use the full one-stage comparisons $D_0(w,y),D_1(x,y)$ evaluated with native continuation zero on a blank. At the transition $(x_*,1,y_*)$ both are zero; $D_0(1,y)$ crosses to negative as $y$ increases. At $w=0$ one has $D_0(0,y_*)=y_*[Z_0(0j)-G_{0j}]$. The first-event property makes $D_1(1,y_*)-D_1(0,y_*)>0$. Thus when $Z_0(0j)>G_{0j}$, the two ratios
$$
 w(y)=-D_0(0,y)/[D_0(1,y)-D_0(0,y)],\qquad
 x(y)=-D_1(0,y)/[D_1(1,y)-D_1(0,y)]
$$
give a local continuation with both coordinates strictly inside the cube for increasing $y$. The quiet guard of $k$ and the positive gain of capped $j$ persist initially. This intermediate use of zero is physical as a *cap* vector: the negative inverse-column source of the chain has all complete caps zero and a negative prescribed continuation only for 0. With both leaf hazards proper, that inherited debt is multiplied by the head blank probability and cannot be discarded. If the branch reaches $y=1$ retaining the three response guards and the join advantage of $j$ at blank default zero, choose the endpoint as the original opening. The inherited debt disappears since $j$ is sure. Its refusal can be priced with its weak blocker; all other players face a sure rival. This endpoint therefore produces a true equilibrium payoff.

When instead $Z_0(0j)<G_{0j}$ there is no nearby continuation on this two-interior branch as $y$ increases. This sign combines with the preceding sure-1 obstruction $Z_1(1j)<G_{1j}$. Both leaves then accept an opening at the singleton $j$. If $Z_k(jk)\le G_{kj}$ as well, the singleton is already an original-game producer, using the weak-blocker refusal tail for a lone sure owner. Otherwise the only outsider who spoils it is $k$. At zero joining rewards on the mutually negative core pair, $k$ indeed strictly wants to join $j$. Once both core owners are sure they both strictly prefer participating; the two leaf guards are the actual comparisons $Z_i(i23)\le Z_i(23)$. If either fails the prospective next entrant is real, but an interchange of the two roles need not preserve an increasing parameter. These inequalities give no parity or ordering ruling out such a cycle.

## Exact zero-join reset and its donor loss

Assume $Z_2(23)=Z_3(23)=0$ and start at a physical pair with $u_2=b_2=u_3=b_3=0$. Fix $r$ strictly between $g/h$ and $j_0/k_0$, let $p_0=1/(1+r)$, $p_1=r/(1+r)$, and put $t=1-e^{-T}$ for $T>0$. First prepend independent diffuse hazards 0 and 1 in these proportions. Their two obedient children now have common payoffs
$$A t=(-g p_0+h p_1)t>0,\qquad B t=(j_0p_0-k_0p_1)t>0.$$
Prepend a single literal 23 head with odds $x=B t/l$ for 2 and $y=A t/i$ for 3. The children both obtain zero on Quit and zero on Wait: the respective Wait numerators are $At-iy,Bt-lx$. Thus the same zero-child face is reached physically, with every higher reward outside the two zero joins unrestricted.

Here are the exact other two rows. Let $i$ be a donor and $j$ its mate, $G_{ij}=-a_i<0$, and $H=(1+x)^{-1}(1+y)^{-1}$. Over the diffuse block with $h_i=e^{-p_jT}$ the new cap and prescription are
$$
\widehat b_i=\max(0,h_i b_i-a_i(1-h_i)),\qquad
\widehat u_i=e^{-T}u_i-a_i p_j(1-e^{-T})
$$
for nonnegative input $b_i$. If $b_i<0$, the same cap expression is zero because the negative donor's singleton and the input cap are both negative. In a finite mesh, joining a particular pulse contributes $o(1)$; the remaining waiting offer at each deterministic stopping time is monotone between zero and the through-tail offer. At the literal 23 head put
$$
P_i=H[x G_{i2}+y G_{i3}+xyZ_i(23)],\qquad
Q_i=H[x Z_i(i2)+y Z_i(i3)+xyZ_i(i23)] .
$$
The returned prescription is $P_i+H\widehat u_i$, while its full cap is $\max(Q_i,P_i+H\widehat b_i)$.

For any input debt the donor interval satisfies the sharp one-row lower estimate
$$
 \widehat b_i-\widehat u_i\ge e^{-T}(b_i-u_i)
  +a_i[(1-p_i)+p_i e^{-T}-e^{-p_iT}].
$$
Indeed the remaining piecewise linear expression in $b_i$ is minimized where $h_i b_i=a_i(1-h_i)$. The bracket is strictly positive by strict convexity of the exponential for $0<p_i<1$. The subsequent quiet donor incurs at least $H$ times this debt, even if its immediate join offer on 23 is unattractive. Consequently repeating one donor-reset block of fixed positive length cannot give exact equilibrium. Its periodic debt is at least $H$ times the displayed extra term divided by $1-H e^{-T}$.

Letting lengths tend to zero in a sequence of identical-block periodic strategies does not remove both debts. Normalize the period's total hazards along a convergent ratio subsequence. The limit puts positive weight on 0 and 1 and is proportional to $(1,r,(j_0-k_0r)/l,(hr-g)/i)$. The two child singleton sums vanish. If the actual periodic debts of both active donors tended to zero, the ordinary thin-limit favored-date comparisons would force their singleton sums to vanish as well: immediate quitting on any thin date gives native zero in the limit, and waiting forever against the recurrent rivals gives $(Gp)_i/(1-p_i)$. This contradicts invertibility. Ratios in the closed wedge remain bounded away from both zero and infinity in their two debtor proportions. Thus this exact face reset, with all its cap terms included, still requires a different genuinely joint donor return for a full original-game solution.

## The sure boundary really can be empty at every reciprocal-chain matrix

The [mutually forced sure-leaf construction](CODEX_ESCAPE_ATTACK__A_CHANGING_SECOND_PHASE_ON_THE_NEGATIVE_CORE.md) transfers to every fixed singleton matrix in the chain, even with $Z_2(23)=Z_3(23)=Z_2(03)=Z_3(12)=0$ and both positive raw leaf joining comparisons. In that construction specify the joining differences row by row, take the positive core gain units $\lambda_2=i$, $\lambda_3\ge\max(l,k_0)$, and change the lone difference $\Delta_3(\{2\})$ from $\lambda_3$ to $l$. The resulting two core pair participating entries are zero. The joining difference for 3 when only 1 quits is $\lambda_3$, so the participating entry at 13 is nonnegative despite its negative passive singleton $-k_0$. The participating entries for 3 at 03 and 23 are respectively $j_0+\lambda_3$ and zero. All higher passive entries for row 3 can be chosen at least $\max(0,-\Delta_3(S))$. In particular $Z_3(12)=0$ is permitted since $\Delta_3(12)=\lambda_3$. Set $Z_2(03)=0$ separately. Each row's passive and paired participating rewards can be specified independently in this way.

The two strictly positive leaf gains at the pure pair and all response comparisons against a sure leaf are unchanged. When 2 is sure, 0 strictly waits, 3 strictly joins even on the changed singleton comparison, and 1 then strictly joins. The incumbent strictly wants to refuse. When 3 is sure its three responders remain exactly the previous three, with unique probabilities $q_1=1/2,q_2=2/7,q_0=7M/(7M+19)$ in the construction's notation $M=100$. The only incumbent comparison altered is decreased by $(\lambda_3-l)$ times the probability that precisely 2 joins. It remains strictly preferable to refuse even at a guaranteed zero after a blank. That guarantee holds by quitting at the next date, since every participating reward for 3 is nonnegative. Thus no original equilibrium with a sure first-date quitter can consume this branch. Each of the four proper-response solvability checks is in the linked proof.

The completion can at the same time have a proper stationary equilibrium. At the linked test hazards $(\delta,1-\delta,1-\delta,1/2)$ the unrestricted present rival joining difference in row 3 tends to $\lambda_3>0$ as $\delta\downarrow0$. In that row use the still-free passive entry $Z_3(02)$ and its paired participating value to raise the passive offer to the required stationary level. Its event has strict positive probability and its starting floor can be finite. In the other three rows use a free higher passive entry distinct from the two specified zeros, changing both ends of that entry's joining difference equally. This preserves every comparison above. The example rules out exhausting this slice by a universal sure-opening argument, and specifically allows proper stationary production. It leaves open whether a lost sure boundary at globally chosen parameters forces a proper recurring return.
