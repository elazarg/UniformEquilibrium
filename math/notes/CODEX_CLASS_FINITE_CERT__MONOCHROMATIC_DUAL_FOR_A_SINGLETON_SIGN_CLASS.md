# A monochromatic dual for a singleton sign class

Internal ordinary mathematics. The finite dual below eliminates the higher rewards exactly and gives a bound of sixteen schedules for each dual certificate. The existence of those certificates at arbitrarily small cost for all colorings of witness 21 remains open. No Lean or independent review is claimed.

Use the canonical witness-21 masks $(2,12,9,6)$ from the [exact census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). The positive foreign donors by recipient are $1$, $23$, $03$, $12$. For each row let $P,N$ denote its positive and negative donor sets. Work in the closed cell of original rewards in $[-1,1]$ satisfying the weak row comparisons to the own singleton. All eleven higher rewards in each row are independent. The Never reward is fixed at zero. The supremum of terminal exploitability on this compact cell equals the supremum on its strict interior by continuity. Positive common scaling handles arbitrary finite tables.

## Finite certificate dual

Choose any finite list $A$ of schedules, each an independent product of clock laws on $0,\ldots,K-1$ and Never. For each schedule $a$ choose a color $i$ and a reply from $0,\ldots,K$ or Never. Date $K$ represents every finite date after the window. Let $d(a)$ be the vector of the fifteen changes in nonempty first-coalition probabilities after the selected unilateral deviation. Only the selected recipient's rewards enter its gain. Pure deadlines and Never suffice by `sSup_range_quittingTerminalPayoff_update_eq_pureTime` in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean).

For color $i$ let the support function of the legal row be
$$
 C_i(d)=\sum_{|S|\ge2}|d_S|+
 \max\left\{
 -d_i-\sum_{j\in N}d_j+\sum_{j\in P}|d_j|,
 d_i+\sum_{j\in P}d_j+\sum_{j\in N}|d_j|
 \right\}.
$$
Singleton subscripts denote singleton outcomes. Fixing the own singleton at $t$ bounds every positive foreign reward to $[t,1]$ and negative one to $[-1,t]$. Optimizing each term independently gives an affine function of $t$, maximized at an endpoint. This proves the formula.

The worst over legal tables of the least full regret in the menu equals the following value. Maximize over all color and reply assignments. Minimize over occurring colors $i$ and over distributions on at most sixteen schedules assigned $i$, with cost $C_i(\mathbb E d)$. The selected schedules serve as a dual certificate. Their mixture need never be executed in the game.

Indeed for fixed rewards, the minimum over schedules of the maximum unilateral gain equals the maximum over assignments of the minimum of the assigned gains, since each schedule can choose its maximizing reply independently. Commute the two maxima. For fixed assignment, bilinear minimax interchanges the reward maximization and minimization over distributions on schedules. The row domains are independent, so the resulting objective is the weighted sum by color of $C_i$ at the conditional mean change. The best single occurring color achieves the minimum. Carathéodory in fifteen dimensions bounds its support by sixteen.

For a uniform approximation take $K=8m+1$ and all product laws on the $K+1$ actions whose probabilities are multiples of $1/D$, with $D\ge m(K+1)$. Rounding each marginal by the largest remainder rule costs total variation at most $(K+1)/D$. Coupling bounds the change in every gain by $16(K+1)/D$. The [quantile-clock theorem](../formalized/ESCAPE_AWARE_QUANTILE_CLOCK_SEMIALGEBRAIC_HIERARCHY.md) bounds the difference between the continuous-window optimum and unrestricted infimum by $24/m$ uniformly for normalized rational rewards. Both infima are 2-Lipschitz in rewards, so the bound extends to real tables. Thus the finite dual lies between the class-wide supremum of unrestricted regret infima and that supremum plus $40/m$. This estimates approximation error. To prove class coverage one must show the finite dual costs themselves tend to zero.

## The after-cutoff color

If the reply is always date $K$, let $J$ be the prescribed probability of all Never. Let $H_-$ be the prescribed probability of any joint coalition containing $i$, $H_+$ the total probability increase of nonsingleton rival coalitions, and $p$ the total increase of favorable foreign singleton probabilities. A fixed realization of clocks shows every passive outcome can only gain probability, since postponing $i$ preserves a previously passive outcome. All participating nonsingletons disappear. Never disappears as well. Consequently, for this color alone,
$$
 C_i(d)=\max\{2(p+H_+)-J,\ J+2H_-\}.
$$
The identity follows by eliminating $d_i$ using $\sum_S d_S=J$ in the support function. It remains true with the four nonnegative event statistics averaged across schedules. In particular an $\epsilon$-cheap certificate gives average $J\le\epsilon$, $H_-\le\epsilon/2$, and $p+H_+\le\epsilon$. Favorable foreign singleton exposures and the two kinds of joint events cannot cancel one another in the limit.

All four after-cutoff colors can already be neutralized on a two-date schedule. Choose $i$ surely at date zero and a hostile donor $j\in N_i$ surely at date one, with the two others choosing Never. Postponing $i$ changes the first coalition from $i$ to $j$ and every other postponement preserves $i$. This costs zero throughout the closed sign cell. A coloring with strictly positive minimum cost must assign a finite joining reply at this schedule, either $i$ joining $j$ on date one or another owner joining $i$ on date zero. This excludes a putative obstruction using only postponements. What remains is to derive a monochromatic low-cost barycenter for assignments mixing finite joining replies and postponements.

## A finite Nash game with a single possible boundary debtor

Here all original own levels and all higher rewards are arbitrary. Write $s_i=r_i(\{i\})$ and let $M$ bound the absolute rewards. Choose $h=2$ or $3$ in witness 21. Its column has just one hostile recipient, $k=0$. Alternatively choose $h=1$ and $k=2$. Suppose all private deadline choices up to a common finite cutoff are available, together with Never. Define the *finite* timing game's all-Never payoff to be the vector $r(\{h\})$. Take any of its mixed Nash equilibria. Write $u_k$ for its payoff to $k$, $w_k$ for its payoff to the pure Never reply of $k$, and $H_k$ for the product of the other three marginal Never probabilities. Thus $u_k-w_k\ge0$.

This finite equilibrium has actual terminal prescriptions with exactly its payoff vector and unrestricted maximum gains between
$$
 [H_k(-G_{kh})-(u_k-w_k)]_+
 \quad\text{and}\quad
 [H_k(-G_{kh})-(u_k-w_k)]_+ +4M/m
$$
for every positive integer $m$. All rows other than $k$ have gain at most $4M/m$. In particular these bounds hold for *every* finite Nash equilibrium of the modified deadline game. The sufficient exhaustion condition is that the infimum of the displayed positive part over cutoffs, anchors and finite equilibria vanish. Compactness then selects a single uniform target. A general implication in the opposite direction is open.

Indeed retain all finite actions and realize the virtual terminal outcome by one blank date and an $m$-date band in which $h$, conditional on choosing Never in the prefix, chooses a uniform date to quit. Everyone else waits. After this band prescribe a hostile donor of $h$ to quit uniformly over a second band, with all others waiting. This last prescription is off path and ensures a deviating $h$ can gain at most $2M/m$ above its own singleton level after the prefix. Against that donor, quitting strictly before it pays $s_h$, quitting strictly later pays the smaller foreign singleton, and simultaneous quitting has probability at most $1/m$. There are no rivals in the first band under this deviation. This argument covers negative own levels too.

For a rival $i$, all prefix replies keep their finite-game value. A post-prefix reply can matter only if all three opponents reach the band. On that event its reward is a convex combination of $s_i$ and $r_i(\{h\})$ up to $2M/m$ from its possible simultaneous stop. Stopping on the blank date realizes $s_i$ exactly; Never realizes the foreign singleton exactly. Thus the actual best post-prefix payoff lies between $w_i+H_i(-G_{ih})_+$ and that quantity plus $2M/m$. The finite Nash comparison and the column signs give the displayed bound, in fact with $2M/m$ in place of $4M/m$. The factor $H_i$ deletes $i$ even when its own finite equilibrium strategy has zero Never mass.

The certificate persists when a rival's Never action has strict Nash slack. A positive lower bound on actual regret for every such prescription requires each selected finite equilibrium, at both anchors 2 and 3, to have positive deleted-player survival for the same owner 0, and that survival times its singleton disadvantage must exceed its actual Never slack. It remains open whether this simultaneous requirement can persist as the cutoff grows.

## Physical interpolation and a regular branch with both debtors

In witness 21, run a diffuse solo-2 band with total probability $t$ followed by a sure diffuse solo-1 band. The former uses uniform unconditional masses $t/m$ and the latter $1/m$. Insert blank dates before and between the bands, and punish a withdrawal after the latter by a diffuse hostile donor of 1. The conditional native prescription is $c(t)=tG_{\cdot2}+(1-t)G_{\cdot1}$. Row 0 dislikes 2 and likes 1, so its best response is to preempt the first band or to wait through both, up to a collision error $O(M/m)$. Indeed any cutoff in the first band can only add negative singleton-2 rewards to the zero payoff of immediate preemption, and waiting in the second band gives a positive singleton. Row 2 can preempt for zero and has negative value on a solo 1. Row 1 likes 2; its prescribed solo at its own band attains its best reply there up to the punishment error. Row 3 likes both donors. The four conditional response excesses are therefore
$$
 e_0=(-c_0(t))_+,\qquad e_2=(1-t)(-G_{21}),\qquad e_1=e_3=0
$$
up to $O(M/m)$. Use the same $t$ and the same finite Nash profile with virtual terminal reward $s+c(t)$ for all rows. Its actual row debts are $[H_i e_i-(u_i-w_i)]_+$ up to $O(M/m)$ by the preceding conditional argument. On any connected selection meeting both ends, a uniform positive regret floor thus forces an intermediate point with both colors carrying a positive fraction of the floor. Since $H_0,H_2$ are then bounded below, all four marginal Never probabilities are bounded below and all Never slacks equal zero.

The latter condition can persist on an entire regular Nash branch even if the game has no sustainable sure stage. Here is an explicit construction for any strict singleton matrix and any compact virtual native terminal region $D$. Set passive nonsingleton native rewards to $2L$, where $L$ is sufficiently large compared to the fixed matrix and $D$. For each row $i$ write $p=i-1$ modulo four, let $a,b$ be the other two rivals, put $B=1-(1-x_a)(1-x_b)$ and $A=B+(1-2x_a)(1-2x_b)/4$. Define
$$
 \Delta_i(x)=\sigma_i L^2[x_pA-(1-x_p)B],
 \qquad (\sigma_0,\sigma_1,\sigma_2,\sigma_3)=(1,-1,-1,-1).
$$
At each nonempty rival vertex prescribe its joining reward to be its passive reward plus $\Delta_i$. The polynomial vanishes at the empty vertex as required. At successor $c$ the exact Quit-minus-Wait differences are $\Delta_i(x)-H_i c_i$, where here $H_i=\prod_{j\ne i}(1-x_j)$ is one-stage rival survival.

At the half vector and $c=0$ the differences vanish. After division by $L^2$ their Jacobian has the sole entry $3\sigma_i/2$ in column $p$ of each row. The signed cycle has positive determinant. The implicit function theorem yields a single continuous branch of proper roots near the half vector for all $c\in D$, taking $L$ large. The local Nash index is $+1$, since there are four active coordinates. On the branch the common Quit/Wait output in each row exceeds, say, $L/2$ for large $L$: the passive nonsingleton probability tends uniformly to $1/2$. At any finite deadline pad the last such date with preceding blank dates. Immediate solo deviations earn zero in native units and waiting earns a positive output. Hence these are finite Nash equilibria at every deadline, all with Never probabilities near $1/2$. All four Never slacks vanish for the entire branch.

A sure quitter at any reached stage would force its successor's pure action: at nonempty rival vertices $A$ is strictly positive and $B$ is strictly positive unless both its arguments vanish. When the predecessor surely quits or surely waits against a sure rival, the sign of the difference is therefore exactly the binary copy rule in row 0 and the binary negation rule in the other rows. Propagate from a sure quitter around the cycle. At least one other player is forced to quit since three rows negate. The initial owner must also obey its binary rule, contradicting the odd number of negations. This argument is independent of the continuation.

This constructed family nevertheless has an actual proper stationary equilibrium. Indeed the same implicit branch exists on the cube $[-4L,4L]^4$ for large $L$ because only $c/L^2$ enters the equations. The continuous vector of prescribed one-stage outputs maps that cube into itself: each output is an average of passive rewards bounded by $2L$ on rival exits and its own input continuation on rival survival. Brouwer gives a fixed point. Proper hazards uniformly near one half imply geometric absorption after deleting any owner, so repetition gives a terminal Nash equilibrium, including the original own-level shifts. The example therefore tests only the information supplied by the finite branch. For arbitrary higher rewards there is no proof that the branch persists over such an invariant continuation cube, nor a proof that its failure supplies a different equilibrium.
