# Two spent dependent clocks at one W2 endpoint minimum

Use the published W2 labels: the unique positive donors for rows $0,1,2,3$ are respectively $3,3,1,1$. Columns 0 and 2 are negative at every foreign row. Canonical masks after permutation are $(2,1,1,2)$. Suppose a completion fails with arbitrary signed original own levels. Its centered table $Z$ has positive absorbing sum-debt infimum $A$ by [native transfer](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md). The hard matrix has $v^0=G^{-1}e_0>0$ and $v^2=G^{-1}e_2>0$ by the [reciprocal-core calculation](../revisit/RECIPROCAL_CORE_AT_RANK_FOUR.md).

Work in the compact closure of actual independent laws, retaining native payoff, full cap, individual Never probabilities $N_i$, joint Never mass $\nu=\prod_iN_i$, outcome probabilities and payoff of always waiting against the actual rivals (the native END offer). For a fixed small $c>0$, give each dependent $h=0,2$ weight $\theta_h=\epsilon$, the two core owners weight one, with $0<\epsilon\le1$, and put $t=c\epsilon$, $\Theta=2+2\epsilon$. Adding $t$ to all nonempty rewards gives exact weighted ORIGINAL sum regret
$$
 D_{\epsilon}=d_1+d_3+\epsilon(d_0+d_2)+t\Theta\nu .
$$
Here $d_i$ are native debts: in native units literal Never agrees with the limiting late finite offer, and after the raise a late finite offer dominates literal Never. The formula holds even with opponents who can wait forever. Let $m_\epsilon$ be the global minimum. AllNever gives $m_\epsilon\le t\Theta$, so every minimizer satisfies $\sum d_i\le c\Theta\le4c$. Choose $4c<A/2$. The [absorbing repair bound](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md) then supplies $\nu\ge\eta>0$ at every such minimum, uniformly over $\epsilon$. In particular $m_\epsilon\ge t\Theta\eta$ and every $N_i\ge\eta$.

## Separate finite expenditure bounds at the same source

Every native cap at such a minimum satisfies $b_i\ge m_\epsilon/\theta_i$. To see this, prepend a stage Nash head priced at the raised cap $B_i=b_i+t$ minus $(1-\zeta)m_\epsilon/\theta_i$, for $0<\zeta<1$. The new weighted loss is at most $\alpha m_\epsilon+(1-\zeta)m_\epsilon\sum_i q_i H_i$, where $\alpha$ is joint survival and $H_i$ rival survival. The last sum is the probability of exactly one quitter. Any nonblank head would strictly improve. Blank requires every annotation at least the raised singleton $t$; let $\zeta$ decrease to zero. Thus both leaf caps exceed or equal $c\Theta\eta$ uniformly, and the core caps are nonnegative.

Use the [terminal END cone, equation (10)](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md), writing $E$ for the set of owners whose native END offer attains the full cap. At $x=v^h$ it forces $h\in E$ and
$$
 1/N_h\ \ge\ 1+c\Theta\,\mathbf1^\top v^h \qquad(h=0,2).
$$
Both dependents have spent private mass bounded below independently of the weight limit. To force each core $j$ active, take $x=v^0+\lambda G^{-1}e_j>0$ for one sufficiently small fixed $\lambda>0$. If $j\notin E$ the same cone gives $\epsilon/N_0\ge\epsilon+\lambda+t\Theta\sum x_i$, impossible for all small $\epsilon$ since $N_0\ge\eta$. Thus all four owners have END as a maximizing test. These uses of the known cone do not require that a preassigned fixed weight box persist as the two weights vanish.

At any cluster point as $\epsilon\downarrow0$ both core owners obey, since their two debts sum to at most $t\Theta$. The state minimizes
$$
 d_0+d_2+2c\nu
$$
on the native core-obedient carrier. Indeed compare to any such state before division by $\epsilon$ and discard the nonnegative term $(d_1+d_3)/\epsilon$ at the minimizing source. The END equalities and the uniform bounds on the two caps and four Never masses survive at that same cluster point. This is a selected two-debtor objective, not a conclusion about ordinary sum-debt minimizers.

## What the positive END offers require

Let $J$ denote the prescribed probability of a nonsingleton first exit. Against the rivals of a leaf $h$, the probability of a joint rival first exit is at most $J/N_h$ because, independently, $h$ waits forever with probability $N_h$. Its END payoff is consequently at most $G_{h,d(h)}$ times the probability of a singleton rival-first exit by its unique positive donor $d(h)$, plus $M J/N_h$ for a bound $M$ on native rewards. When $J$ vanishes the positive leaf caps therefore force positive probabilities of both corresponding core singletons on this same source: the extra event that $h$ waits forever has probability at least $\eta$. This reasoning applies with uniform bounds on approximating sequences converging to this cluster point. In particular either there is prescribed joint exit mass, or all four individual laws have both positive finite and positive Never masses bounded away from zero. In the latter branch the two distinct donors actually win as singletons with probabilities bounded below, which is stronger than merely having a finite planned date.

There is a later-donor restriction on this second branch. Each column $j$ has an invader $i$ with $D=Z_i(ij)-G_{ij}>0$, since otherwise sure $j$ is an original equilibrium opening with a diffuse hostile singleton refusal tail for $j$. Take any sequence of actual rows with $q_j\ge\gamma>0$ and negligible total joint mass. All prescribed reaches are bounded below by $\eta$, so every other hazard on that row is $o(1)$. END maximizes at every such conditional cut up to $o(1)$: if there were an appreciable gain against END there, the tester could wait to that cut and improve, since rival survival is at least $\eta$. Let $E_i^+$ be the passive END payoff on the suffix strictly after the row. Comparing the immediately forced Quit to END yields
$$
 q_j D\le(1-q_j) E_i^+ +o(1).
$$
All approximations use bounded native rewards, and no time gap or vacant date has been inserted. Conditional deleted joint mass on the later suffix is at most $J/\eta$, by following the prefix on prescribed play and assigning $i$ its Never branch (the product of their applicable survival factors is at least $\nu$). Consequently an appreciable hazard of $j$ requires a strictly later prescribed singleton by the specific donor $d(i)$ with probability bounded below. A last nonvacant solitary row cannot meet this test in an exact calendar with positive Never mass and END optimality. The test does not force that later donor's probability onto one date.

The all-END and mass conditions alone are consistent with diffuse play. Extend $v^0+v^2>0$ to a constant-rate independent band of any finite positive exposure followed by Never. Both core passive drifts vanish, so their assigned payoffs and caps are zero. Both leaf passive drifts are strictly positive, hence their END offers are strictly positive full caps. All four laws spend positive mass, retain positive Never mass and have no prescribed ties in the diffuse limit. This example does not assert variational optimality. Ruling out such sources or extracting a profitable coupled change from their minimizing objective remains open.

## A jointly active opening at the selected minimum

More generally fix positive leaf weights $\beta_0,\beta_2$, put $\theta_h=\epsilon\beta_h$ on the leaves and keep both core weights one. Define the concave function
$$
 V(c)=\min_{d_1=d_3=0}(\beta_0 d_0+\beta_2 d_2+2c\nu).
$$
The preceding argument works with $c$ sufficiently small depending on the fixed weights: dividing the weighted bound by $\epsilon\min(1,\beta_0,\beta_2)$ still places the native sum below $A/2$. The weight ratios in the END cone are $t\Theta/\theta_h=c\Theta/\beta_h$. By comparing to each point on the core-obedient face and taking the lower bound along a convergent subsequence, $m_\epsilon/\epsilon\to V(c)$. At each selected cluster point $\beta_h b_h\ge V(c)>0$, and the core caps are nonnegative. The derivative of $V$ exists almost everywhere on the small positive interval. Choose one such $c$. Each minimizer of $V(c)$ then has the same $\nu=V'(c)/2$, by comparing its affine cost at nearby parameters on both sides. At the selected cluster point $\nu\ge\eta$.

In fact **both core caps are positive** at the selected point. If one were zero, prepend a short diffuse solo pulse of that owner. Its cap and assigned payoff stay zero and its mate receives its positive donor singleton, preserving obedience even when the mate began at zero. Both leaf caps were positive; on a sufficiently short pulse their best replies continue through to the tail. Assigned payoffs undergo the same passive update, so both leaf debts and $\nu$ multiply by pulse survival. This strictly lowers $V(c)$. The diffuse formulas are limits of independent slots with uniformly vanishing forced-date collision probability.

Next **$\beta_h b_h>V(c)$ for each dependent** at the same source. Otherwise prepend a short diffuse solo pulse of $h$ with exit probability $p$. Both core caps and the other leaf cap are now positive, so they continue optimally through the pulse. The mover keeps its own cap and has its assigned payoff multiplied by $1-p$. The new objective is exactly $(1-p)V(c)+p\beta_h b_h=V(c)$, yet its joint Never probability is $(1-p)\nu<\nu$. This violates differentiability. The argument uses strict margins of this particular selected point, not uniform positivity at all points of the constrained minimizing set.

Take any sequence of actual independent profiles approximating this source in all the indicated annotations, in particular with core debts tending to zero. Use a small fixed $\delta>0$. At every cut whose total private finite prefix mass is at most $\delta$, waiting through the prefix to an optimal suffix offers a root test, and the obtained payoffs differ by at most $2M\delta$ from the suffix cap. Conversely any earlier deadline against the prefix earns at most $M\delta$, since a solitary native quit pays zero and a rival before or at the chosen date is necessary for nonzero payoff. Since the four root caps are positive, the best reply goes through the cut for small $\delta$. Thus suffix caps are within $O(M\delta)$ of the root caps and retain strict margins, with a uniform positive buffer both above zero for the cores and above $V(c)/\beta_h$ for each leaf. At the individual dates preceding those cuts the immediate offer is $O(M\delta)$ as well.

For any prefix with inclusive private mass at most $\delta$, let $S$ be its joint survival, $s_t$ the reach of each row and $q_i(t)$ its conditional hazard. Core obedience losses at these rows are bounded below by a fixed positive constant times $s_t q_i(t)$, because the core cap exceeds its immediate offer by that margin. Their root debts tend to zero, so total core exposure there vanishes. For the leaves, telescope the Bellman action losses, retaining at least $q_h(t)(b_h(t)-Q_h(t))$ conditionally at each row. The suffix cost $\beta_0d_0^++\beta_2d_2^++2c\nu^+$ has liminf at least $V(c)$ for any such sequence of cuts: $S$ stays bounded below, the suffix core debts tend to zero by copying the prefix, and one can extract the conditional physical carrier point. Since $\nu=S\nu^+$, for a fixed $\gamma>0$ the root cost is at least
$$
 S V(c)+[V(c)+\gamma]\sum_{t,h=0,2}s_tq_h(t)-o(1).
$$
Here and below the sum over $h=0,2$ includes both leaves. The first-exit probability $1-S$ is at most the sum of all reached hazards. Vanishing core exposure and root cost tending to $V(c)$ force the sum of the leaf exposures to vanish too. Thus all sufficiently small cuts have vanishing private mass. Since each dependent has a uniform positive finite private mass, the first date at which inclusive total exposure reaches $\delta$ exists for sufficiently small $\delta$; its strict prefix has vanishing exposure. The pre-date limiting state is the specified minimizing state: an early test is worth $o(1)$, waiting through changes each cap by $o(1)$ and the prescribed values and Never mass change by $o(1)$.

At that marked date some hazard has positive limit, and $\nu\ge\eta$ ensures strictly positive limiting survival through the row. A sole core mover has zero limiting immediate offer at a strictly positive cap, contradicting its vanishing debt. A sole leaf mover of limiting hazard $q>0$ has immediate offer zero. The row and suffix comparison gives root cost at least $(1-q)V(c)+q\beta_h b_h>V(c)$, again impossible. Hence at least two owners have positive limiting hazard at a common reached date; their simultaneous first-exit probability there is bounded below. This excludes the entire vanishing-joint alternative at these differentiability choices, including diffuse paths and sequences with macroscopic solitary hazards. Neither the joint calendar nor its date is borrowed from another debt face.

At any such opening involving a core owner, that participant's positive root cap and obedience force a positive participating reward in some actually occurring coalition there. If no core owner participates, both leaves are proper. Let $q_0,q_2$ be their limiting hazards. With $Q_h=q_{2-h}Z_h(02)$ and $\alpha=(1-q_0)(1-q_2)$, the same variational comparison gives $V(c)\ge\alpha V(c)+\sum_h\beta_hq_h(b_h-Q_h)$. Consequently
$$
 q_0q_2[\beta_0 Z_0(02)+\beta_2 Z_2(02)-V(c)]\ \ge \sum_{h=0,2}q_h[\beta_h b_h-V(c)]>0.
$$
The conclusion is a restriction on an actual joint head at the global minimum of a core-obedient objective. It leaves both a paid core coalition and a sufficiently valuable dependent pair possible, with arbitrary higher rewards. No recursive repayment or equilibrium for the whole chamber follows.

## A binding rival and a retuned pair at the minimizing source

Every hazard at the selected incoming row is strictly less than one by the Never floor. On the actual post-date continuation all four owners select Wait as a maximizing offer at that row. Indeed END maximizes at the source; prefixing Wait to the conditional END test reproduces it, and a profitable improvement afterwards would also improve the source. This reasoning applies by compact extraction on the actual approximants. Every proper core participant also selects Quit as a maximizing offer by obedience. Fix all hazards but one proper mover's hazard. If no other owner's Wait-minus-Quit difference is zero with nonzero slope in that variable, all the same actions remain optimal on a two-sided neighborhood: binding guards are constant, including the mover's own guard. All core obediences persist. With Wait still a full best response for the leaves, their root caps, all prescriptions and the new Never mass are affine in the varying hazard. Their weighted objective must therefore either strictly decrease in one direction or stay constant, producing a different Never mass at another minimum since the actual post-date joint Never mass is positive. Both alternatives are impossible. Thus each proper mover faces another owner with a nonconstant binding guard in that mover's hazard.

Suppose only the leaves $0,2$ are active and both core Wait guards are strict. The two leaves then each bind one another. Let $J_h=Z_h(02)$ and let $k$ denote the other leaf. Their positive root caps satisfy $b_h=q_k J_h$, so both $J_h$ are positive. Their reciprocal singleton rewards $G_{hk}$ are strictly negative. Define $A_h=J_h-G_{hk}>J_h$. The post-date cap of $h$ is $q_kA_h/(1-q_k)$ by its Wait equality. All four players' observed root actions are now best responses to the true post-date caps; the root objective equals survival times the actual post-date objective. The post-date objective is consequently larger.

A different comparison uses the original minimizing state itself as the new continuation. With cores quiet, the uniquely mixed pair of leaves indifferent there has odds
$$
 r_k=\frac{b_h}{A_h}=q_k\frac{J_h}{A_h}<\frac{J_h}{A_h}<1 .
$$
Both hazards are strictly below one half. The other nonblank Nash point of this restricted pair game is the strict sure pair. At each point some core owner must strictly prefer to join. Otherwise the full true-cap Nash head multiplies both leaf debts and the joint Never mass by its survival, preserving core obedience and strictly reducing $V$. This includes the sure endpoint even though its continuation is then unreached. For a core owner $i$ put $h_i(T)=Z_i(T+i)-Z_i(T)$ on nonempty subsets of $02$. At the retuned pair the numerator of its joining advantage is exactly
$$
 -b_i+h_i(0)r_0+h_i(2)r_2+h_i(02)r_0r_2 .
$$
At the sure pair the advantage is $h_i(02)$. The bounds on $r_0,r_2$ depend only on the pair rewards and singleton costs; the identity for these odds uses the actual incoming pair.

The [two-outsider capped-component proof](ASTRA_ENTRANT_COMPONENT__TWO_OUTSIDER_GUARDS_AT_A_W19_MINIMUM.md#continuation-over-the-same-physical-tail) applies here: restricted proper and sure endpoints have indices $-1,+1$, blank is uniformly isolated by positive caps, and there is no nonblank unrestricted root by the $V$ contraction. Consequently both endpoints belong to one component under either sequential release of the two core hazards. If distinct single owners spoil the two endpoints, each release order supplies a row with both cores strictly wanting to join, the first partially admitted and the second still quiet. If the same core blocks both endpoints, this switching implication does not apply. The comparisons concern different heads over one specified minimizing tail. They do not provide a reusable tail or cover all higher rewards.

## A region of blocked leaf hazards and a finite test with one compulsory leaf

Retain the leaf-only source with strict core guards. For arbitrary finite
nonnegative new leaf odds $r_0,r_2$, put $z_h=A_h r_k-b_h$. With both
cores quiet the exact weighted head losses, multiplied by
$D=(1+r_0)(1+r_2)$, equal
$$
 B(r)=\sum_h\beta_h\big([z_h]_++r_h[-z_h]_+\big).
$$
Indeed $z_h/(1+r_k)$ is the leaf's Quit advantage. The actual suffix
contributes $V/D$ to the new cost. Therefore at every nonblank point of
$B(r)\le V(D-1)$ at least one core strictly prefers to join. Otherwise
both cores obey, and even equality contradicts the common Never mass of
all minimizers at this differentiability point. The inequality tests actual
prescribed independent hazards and allows either leaf to play a costly action.

There is also a test using only original entries. For each leaf $h$, force
it to quit surely and take **any** mixed Nash profile $y$ of its three
rivals in the resulting finite game. All their action payoffs are independent
of the tail. Write $p_T$ for the product probabilities of rival subsets,
$H=p_\varnothing$, and
$$
 K_h(y)=\sum_T p_T Z_h(T\cup\{h\})-\sum_{T\ne\varnothing}p_T Z_h(T).
$$
The only possible debt over the selected continuation is the sure leaf's
debt $[H b_h-K_h(y)]_+$. Root Never mass vanishes, so the cost must
strictly exceed $V$, including at boundary equilibria. Consequently
$$
 H q_k J_h > K_h(y)+V/\beta_h .
$$
In particular every equilibrium of this three-rival game must satisfy
$K_h(y)<H J_h$. A violation for either leaf excludes this type of source.
The existential witness test is finite semialgebraic: the three rival
mixing probabilities lie in a cube, and the usual best-response inequalities
and the displayed weak violation are polynomial in them. When $H=0$ a
second player quits surely. A witness with $K_h\ge0$ then gives a
one-stage absorbing equilibrium independent of any continuation, also at
the original own levels since every single deviation still causes absorption.
These tests leave open completion tables on which the same core blocks both
retuned endpoints and every forced-leaf test is passed.
