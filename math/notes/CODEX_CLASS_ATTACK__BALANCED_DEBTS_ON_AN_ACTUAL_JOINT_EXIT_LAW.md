# Balanced debts on one actual first-exit law

Consider the native four-owner game and hard singleton hypotheses of the [four-debtor saddle](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md), with positive absorbing total-regret infimum $A$. Give each owner a nonnegative cost $f_i(S)$ for every nonempty first-quitter coalition. Suppose there is an initial compact, degree-carrying simplex family as in that proof, whose face $z_i=0$ has $d_i=0$, and for which each $g_i=\mathbb E_\mu f_i(S)$ is uniformly positive. Here $\mu$ is the **actual absorbing law of the first coalition** on the physical state in question. Two raw constructions of the initial family are given below.

There is one physical limit $(\mu,u,b)$, a probability vector $p$, and a finite $L>0$ with
$$
 d_i=b_i-u_i=L\sum_S \mu(S) f_i(S),\qquad
 p_i b_i\ \ge\ L\sum_j p_j f_i(\{j\}) \quad (i=0,1,2,3).
$$
Positive relative units $c_i$ may be included by multiplying any row $f_i$ by $c_i$. The payoff $u=\sum_S \mu(S)Z(S)$ belongs to the very same law. No mixing of distinct minima is used. The source is a limit of actual finite Nash grafts with possibly accumulating small imposed hazards over the initial family. The theorem is necessary under a positive gap. It does not by itself give a class-wide equilibrium.

## Physical normalization and constrained heads

First replace $f_i$ by $f_i+\varepsilon$, $0<\varepsilon\le1$. Write $g_i$ for the corresponding expected cost. Under a head the statistic obeys $g'_i=\alpha g_i+\sum_{S\ne\varnothing}P_q(S)[f_i(S)+\varepsilon]$, where $P_q(S)$ is the actual product row probability of $S$. The whole family lies in the compact physical carrier retaining $\mu$. On that carrier $0<\varepsilon\le g_i\le B$ for a fixed $B$ uniform in $\varepsilon$.

Use $D_i=d_i/g_i$ and height $\min_i D_i$. The coupled degree proof for each finite stack is unchanged on inserting $D_i$ in the simplex projection. At its equal-relative-debt state the common relative debt is at least $A/(4B)$. Let $L_\varepsilon$ be the infimum of the stack heights. It lies in $[A/(4B),C]$, with $C$ independent of $\varepsilon$, because on the initial family the *unregularized* four expected costs have a common positive lower bound. This initial-family hypothesis is needed for the upper bound.

At a Nash head without forced hazards, $d'_i\le [1-t(1-\alpha)]d_i$. The true positive denominator satisfies
$$
 g_i'\ge \alpha g_i+\varepsilon(1-\alpha)
       \ge [1-(1-\varepsilon/B)(1-\alpha)]g_i.
$$
Choose $1-\varepsilon/B<t_1<t_2<1$. Division gives a strict uniform contraction of every positive $D_i$ on heads whose exit probability is bounded away from zero, and a nonincrease on every unconstrained head. Floors at most $s$ introduce a uniform additive $O_\varepsilon(s)$ error.

As in the four-debtor proof, start within $s^3$ of the optimum and prepend the unconstrained $t_1$ head and the forced $t_2$ head. At the latter impose floors summing to $s$ near the maximizing height, shared among owners with $D_i>\max_jD_j-s^2$ by their normalized positive excesses. The floors vanish when the minimum relative debt is small, as in the cited proof. Along realizing maximal outputs, convergence at fixed $\varepsilon$ makes both heads blank in the limit. Each debtor's actual continuation and its assigned $t_2$ continuation are strictly above zero, since $D_i\to L_\varepsilon$ or has that lower bound and $g_i\ge\varepsilon$. Thus the actual caps choose Wait and all hazards at the last head equal their floors $s p_i$. If the relative debts differ by at least $s^2$, an unforced minimum owner has output
$$
 \frac{\alpha d_i}{g'_i}\le
 \frac{\alpha}{\alpha+(1-\alpha)\varepsilon/B}(L_\varepsilon+s^3)
 < L_\varepsilon
$$
for small $s$. This is impossible. All four inputs have relative debts at most $L_\varepsilon+s^2+s^3$ and tend to $L_\varepsilon$.

The exact last head identity is $d'_i=\alpha d_i+s p_i(P_i+H_i b_i-Q_i)$. Subtract $L_\varepsilon g'_i$, use $d_i-L_\varepsilon g_i=O(s^2)$ as an upper bound, divide by $s$ and extract limiting proportions. Singletons on this head have probability $s p_j+O(s^2)$ and joint exits have total probability $O(s^2)$. We obtain $p_i b_i\ge L_\varepsilon\sum_jp_j(f_i(\{j\})+\varepsilon)$. The state has $d_i=L_\varepsilon g_i$. Taking $\varepsilon\downarrow0$ in the compact physical carrier and using the two uniform bounds on $L_\varepsilon$ proves the claim.

## A positive physical joint mass throughout the initial family

For $f_i(S)=c_i\mathbf1_{|S|\ge2}$ the original diffuse simplex fails the positive-denominator hypothesis. A new initial family works on *every* hard singleton class, at arbitrary higher payoffs. At each vertex $e_p$, choose a strict blocker $i\ne p$ with $G_{ip}<0$. Fix $0<\delta<1/2$ small enough for all these choices that $\delta |J_{ip}|<-G_{ip}/2$, with $J_{ip}=Z_i(\{i,p\})$. Choose a finite $N$ with $(1-\delta)^N<1/2$.

Start from the diffuse LCP seed at $z$ and prepend $N$ Nash heads at the actual cap vector. On each head require $q_i\ge\delta z_i$. Give owner $i$ upper bound $1-(1-\delta)z_i$, which always exceeds its lower bound except for permissible equality at $z_i=1$. At $z_i=0$ its full interval is $[0,1]$. Hence every face-zero owner remains exactly obedient. The same coupled projection residual and degree homotopy apply when each interval has continuous lower and upper endpoints, even if an interval is a singleton. All added heads preserve the actual first-exit law and the four-finite carrier.

Every root history in this finite stack has positive **unconditional** probability of a simultaneous first exit. If $z$ has at least two positive coordinates this follows on the first physical head. Otherwise $z=e_p$ and owner $p$ has hazard exactly $\delta$ on every prefixed date. If the joint probability were zero, every other owner would be quiet on the first date, whose survival is $1-\delta>0$. Induction in chronological order gives the same conclusion on every one of the $N$ dates. For the chosen blocker $i$, the cap and prescription agree at the diffuse seed and their common value satisfies $|b_i|\le M$ for a reward bound $M$. After $N$ solo-$p$ heads its passive value would be $(1-(1-\delta)^N)G_{ip}+(1-\delta)^N b_i$. Choose $N$ larger if needed, uniformly over the bounded seed caps, to make this strictly below $\delta J_{ip}$. Unconstrained owner $i$ at the first date could instead quit and obtain exactly $\delta J_{ip}$, contradicting its prescribed optimal Wait. Thus some reached head has a joint exit. The graph of the finitely many roots is compact and its physical joint probability continuous, giving one lower bound $\eta>0$ across the whole family, including all LCP and Nash choices. Any sufficiently large $N$ as just specified works.

The resulting source has
$$
 d_i=L c_i\,\mu\{S:|S|\ge2\},\qquad
 \mu\{S:|S|\ge2\}\ge A/(C\sum_i c_i)>0.
$$
Consequently one of the eleven joint coalitions has positive probability on that **same balanced-debt law**, and on approximating actual calendars it has a positive mass bounded below on one physical date. For a fixed coalition of size $q\ge2$ Hölder bounds the sum of the $q$th roots of its individual date masses by one. If its total mass is at least $a>0$, some date therefore carries mass at least $a^{q/(q-1)}$. This construction forces a simultaneous exit even though every original diffuse LCP seed has zero such mass. The limiting harmonic comparison at this pure joint statistic is only $p_i b_i\ge0$; it must not be combined with the full unweighted harmonic comparison at a different source.

## Singleton costs on the matching class

When $G^{-1}$ is strictly positive the unmodified seeds $p=G^{-1}z/(\mathbf1^\top G^{-1}z)$ give each individual singleton a uniform positive probability throughout the simplex. Thus any $f_i\ge0$ that is positive on at least one singleton for each $i$ works directly. Taking all four costs proportional to the indicator of one preselected singleton yields a balanced-debt source with uniformly positive first-exit probability on that very singleton. For a four-cycle $\sigma$, choosing $f_i(\{\sigma(i)\})=c_i>0$ and zero elsewhere gives $d_i=L c_i\mu(\{\sigma(i)\})$ and $p_i b_i\ge L c_i p_{\sigma(i)}$. Since $\sum_i p_i=1$, the cycle implies all four $p_i>0$ and all four caps strictly positive. It does not imply all four corresponding debts are positive when some of the singleton masses vanish. The open issue is to use these same-law restrictions to construct an equilibrium or contradict positive gap at unrestricted higher payoffs.
