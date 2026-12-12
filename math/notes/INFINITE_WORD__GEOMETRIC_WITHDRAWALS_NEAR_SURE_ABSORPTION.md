# Every withdrawal order at fast geometric absorption

On any four-player table that passes the sure-opening and solo-opening exclusions below, every infinite word of strictly losing prescribed quitters exists at every sufficiently **small** geometric survival parameter. The table may itself have a uniform-equilibrium payoff. This is an ordinary mathematical result. It identifies a limit on using the [infinite-order theorem](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#an-arbitrary-infinite-order-of-strictly-profitable-withdrawals) to eliminate a whole strict class. A test that uses only sufficiently fast absorption and the listed identities already follows from two one-date exclusions. The threshold may depend on the full reward table.

The [periodic construction](#a-periodic-word-has-a-calendar-of-exactly-the-requested-period-length) strengthens the necessary condition at every $r$: a word of length $N$ repeated forever has a loss-paying calendar repeating after exactly $N$ dates, with period survival $r^N$. On the positive matching W9, the [uniform small-absorption theorem](#all-withdrawal-weights-at-every-hard-positive-matching-near-unit-period-survival) constructs such calendars on every hard magnitude and every higher-reward completion whenever $1-r^N$ is sufficiently small. Its positive scale lower bound is uniform in $N$, in the order, and in vanishing or absent label frequencies. The [independent review](../feedback/INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION__BY_PRICE_MENU.md) covers these constructions. The remaining W9 period regime permits substantial absorption per lap with the single-date parameter bounded away from zero.

## Assumptions on original data

Center all finite receipts at the corresponding own singleton. Bound these native receipts by $M\ge1$ in absolute value. At a product row $q$, let $S(q)=\prod_i(1-q_i)$, $H_i=\prod_{j\ne i}(1-q_j)$, $Q_i$ be the immediate Quit offer, and $P_i$ the passive payout on nonempty rival exits, with zero contribution from a blank. Write $m_i$ for the infimum of the true best-response cap against three individually almost surely finite independent private rival clocks. The box $K=\prod_i[m_i,M]$ is nonempty. For every product row,
$$
 \max(Q_i,P_i+H_i m_i)\ge m_i .
$$
Indeed prepend these rival hazards to individually finite rivals with cap at most $m_i+\varepsilon$. The resulting three clocks remain individually finite. The optimal value against them is bounded above by the displayed maximum plus $\varepsilon$, so the infimum gives the inequality. The four minima need no joint realization.

Assume there is no Nash head with $S=0$ at blank prices $m$. A Nash head there would give a physical uniform payoff by appending an approximate punishment for the sole sure owner, if there is one. With two sure owners no unilateral change reaches the tail. For each donor $k$ assume also the strict solo margin
$$
 \Delta_k=\min_{0\le p\le1}\max_{j\ne k}(p Z_j(\{j,k\})- Z_j(\{k\}))>0.
$$
On the hard strict classes, failure of this margin gives a protected solo opening as in the infinite-order theorem. These assumptions use the actual centered entries. They do not require a positive uniform gap against arbitrary calendars.

## Stage regret on a compact neighborhood of the sure heads

For $e\in K$ put $E_i=P_i+H_i e_i$, $D_i=E_i-Q_i$ and
$$
 R(q,e)=\max_i\max(q_i D_i,-(1-q_i)D_i).
$$
This is the maximum unrestricted stage regret when the blank pays $e$. A sure Nash head at $e$ would also be Nash at $m$. With multiple sure owners all the comparisons agree. With a single sure owner lowering its wait offer preserves its optimal quit, and no other player can expose the blank. Compactness and continuity now give $s_0\in(0,1)$ and $\gamma>0$ such that $R(q,e)\ge\gamma$ whenever $S(q)\le s_0$ and $e\in K$. Also $R\le 2M$. These uniform constants are required even when the future depends on the label sequence.

## One head priced at the child's actual scale

Choose $0<r<1$ so that $2Mr/\gamma<s_0$. Write $I=[\gamma/(1-r),2M/(1-r)]$. Given child data $(e,a')\in K\times I$ and a designated label $h$, one can choose a head $q$ and parent data $(E,a)\in K\times I$ such that
$$
 S(q)=r a/a',\qquad D_i\ge0,\qquad
 q_iD_i=(1-r)a\,\mathbf1_{i=h}.
$$

Here is a scalar extension of the [finite-head chooser](FINITE_INTERIOR__PROPORTIONAL_REFUSAL_AT_A_SURE_FINITE_HEAD.md). Set $c=r/((1-r)a')$ and $J=[c\gamma,2Mc]\subset(0,s_0]$. For $s\in J$ and $z$ in the four-label probability simplex let $f=t z$, where $t$ is chosen in $[0,1/\max z_i]$ so that $S(f)=s$. This choice exists uniquely and continuously by strict radial decrease from one to zero and compactness. For now fix positive weights $w_i$ with $\max_i w_i=1$. Apply Kakutani on $[0,1]^4\times\Delta_4\times J$ (the simplex here has four coordinates). Players maximize their stage payoff on $[f_i,1]$, the chooser responds with distributions supported on minimizers of $q_iD_i/w_i$, and the scalar responds with $cR(q,e)$ clipped to $J$. The floors here are computed from the candidate $s,z$. The scalar projection is continuous, the chooser has convex compact nonempty values and closed graph, and the four best responses have those properties by continuity of the moving intervals and of the stage payoffs.

At a fixed point $q\ge f$ and $S(q)\le s\le s_0$. If the minimum score were nonpositive, every player with a positive floor would have $q_iD_i\le0$. Such a player has $D_i\le0$, hence its constrained best response is also an unrestricted best response. Zero-floor players already respond freely. This would give $R=0$. Thus the minimum is strictly positive. Every zero chooser coordinate would give a free best response with $q_iD_i\le0$, so all chooser coordinates are positive. All scores coincide, all $D_i>0$, and every floor binds. Thus $S(q)=s=cR(q,e)$ since $\gamma\le R\le2M$. Also $q_iD_i=R w_i$ by normalization. Keep $w_h=1$ and send the other three weights to zero. Compactness preserves the survival equation and gives $q_iD_i=R\mathbf1_{i=h}$, $D_i\ge0$. Take $a=R/(1-r)$. Since $E_i\ge Q_i$ and $E_i\ge P_i+H_i m_i$, the earlier first-date inequality puts $E_i\ge m_i$. All $E_i$ are bounded by $M$ because these are expectations with a blank price in $K$. This proves the one-head result.

## Iteration and true private deviations

For any requested infinite word $h_t$, solve finite prefixes backwards from arbitrary data in $K\times I$. Compactness gives a single infinite sequence solving the one-head relations at every date. Its reaches just before dates $t=1,2,\ldots$ satisfy $S_t=r^{t-1}a_1/a_t$. Every designated hazard is at least $\eta=\gamma/(2M)$ and its immediate loss $D_{h_t}$ is at least $\gamma$. Every hazard is at most $1-r\gamma/(2M)$ because each individual survival bounds the product survival from above.

The box limits $E_i(t)$ are the true Never caps. To see why this identification includes deleting the designated owner, put $\Delta=\min_k\Delta_k$. Choose $0<\kappa\le\eta$ and an integer $L$ with $4M\kappa+2M(1-\eta)^L<\Delta$. In any length-$L$ window, deleting $k$ yields rival survival at most $1-\kappa$ when any designated label differs from $k$. If all labels equal $k$ and the rival survival exceeded $1-\kappa$, couple the three non-$k$ clocks conditional on the start of the window. With probability at least $1-\kappa-(1-\eta)^L$, no such clock draws in the window and $k$ does. For any $j\ne k$, iterating $P_j+H_j e_j$ to the end of this window compares $E_j$ with $Z_j(\{k\})$ to error at most $2M[\kappa+(1-\eta)^L]$, since its remaining child value is bounded. The immediate Quit offer is within $2M\kappa$ of $q_k Z_j(\{j,k\})$. Choosing the maximizing $j$ in the solo margin contradicts $E_j\ge Q_j$. Thus deleted survival contracts in every window on the same actual product of conditional hazards.

Iteration identifies $E_i$ with literal Never, because every rival-deleted tail contributes at most $M(1-\kappa)^d$ after $d$ windows. It dominates every pure deadline by the local inequality $E_i\ge Q_i$ and the passive recursion before that deadline. Every behavioral deviation on the live path is a mixture of these deadlines and Never. Writing $U_i(t)$ for the prescribed payoff, subtraction of the prescribed recursion gives $E_i(t)-U_i(t)=q_i(t)D_i(t)+S(q(t))(E_i(t+1)-U_i(t+1))$. Therefore the actual full conditional regret is
$$
 \frac{a_1}{S_t}\sum_{u\ge t:h_u=i}(1-r)r^{u-1}.
$$
Prescriptions and unilateral deviations absorb almost surely. Adding back the signed singleton levels therefore preserves all comparisons.

**Scope.** The construction works for each word with its own clocks, cap path and possibly initial scale. It applies to the no-sure, no-solo families already known to have a nonstationary uniform payoff, as well as to any hypothetical failed table in these classes. Its constant $\gamma$ is a near-sure *stage* bound and need not equal a four-finite exploitability infimum. The proof gives no full sign-class closure. A forbidden word using larger $r$ or a quantitatively stronger scale bound remains possible.

The classwise reduction inspected was `exists_finFourUniformEscapePacket_atCommonSingleton_of_no_uniformPayoff` ([SourcePreservingCompletionAtlas.lean](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean)). The positive semantic endpoint is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). No Lean commands were run. The open question is whether a forced order with $r$ tending to one forces a class-specific contradiction or identifies a positive-probability simultaneous exit that can be converted into an original equilibrium.

## A periodic choice in the fast-absorption range

The near-sure construction can itself be made periodic on a requested period-$N$ word. Keep the same $K,I,\gamma,s_0$ and $r$ as in the one-head result. For each phase introduce $q_t$ in the cube, $z_t$ in the four-label simplex, $e_t\in K$ and $a_t\in I$, read cyclically. Put $s_t=r a_t/a_{t+1}$ and use the continuous radial floors associated with $s_t,z_t$. Throughout the full product domain, $0<s_t\le2Mr/\gamma<s_0$. The player and chooser responses at phase $t$ are as above using the candidate child $e_{t+1}$ and strictly positive phase weights with maximum one. Let the $a_t$ response be $R(q_t,e_{t+1})/(1-r)$ projected onto $I$. Let the $e_{it}$ response be $P_i(q_t)+H_i(q_t)e_{i,t+1}$ projected onto $[m_i,M]$.

The product correspondence has a Kakutani fixed point. The argument phase by phase excludes a nonpositive minimum because each actual $S(q_t)\le s_t\le s_0$. Thus every floor binds, every wait offer weakly dominates immediate Quit, and $R\ge\gamma$. Both projections are inactive by the first-date minimax bound and $R\le2M$. Sending the off-word weights to zero in this finite product preserves all phase equations. Repeating the selected heads gives period survival $\prod_t(r a_t/a_{t+1})=r^N$. The deleted-window argument above identifies the physical Never cap even for a constant periodic word. Thus the same positive scale floor works for every period length when the *per-date* geometric parameter is sufficiently small. Small period survival by itself does not imply this condition if the length grows.

## A periodic word has a calendar of exactly the requested period length

Assume now that a fixed original table has four-finite terminal regret infimum at least $g>0$. On the hard classes also retain the strict solo margins above. Fix $N\ge1$, a word $h_1,\ldots,h_N$ repeated forever, and any $0<r<1$. There is a calendar repeated every $N$ dates that satisfies the infinite-order conclusions at this word, with period survival exactly $r^N$ and a common scale $g\le\lambda\le8M$. The least period can divide $N$. The proof uses a new finite periodic selection. A general infinite-word lift need not itself be periodic.

For each owner use a private law $p_i$ on $1,\ldots,N,\infty$. Upon drawing $\infty$, repeat the private experiment on reaching the next period. Write $H_i=\prod_{j\ne i}p_{j\infty}$ and $S=\prod_j p_{j\infty}$. Temporarily make every player put at least $b_{it}=\delta/N>0$ on every finite date, so $H_i<1$ and all private clocks are individually finite. Write $P_i$ for the passive payout on rival absorption during the first period, weighted by its probability, and $E_i=P_i/(1-H_i)$ for literal Never's payoff. The first-period pure deadline $t$ has true value $V_{it}$. The deadline in the same phase $k$ periods later has value $(1-H_i^k)E_i+H_i^kV_{it}$, so $C_i=\max(E_i,\max_t V_{it})$ is the actual cap over **all** unilateral behavioral deviations. If $U_i$ is the prescribed periodic payoff, renewal gives
$$
 (1-S)(C_i-U_i)=\sum_t p_{it}(C_i-V_{it})
       +p_{i\infty}(1-H_i)(C_i-E_i).
$$
Indeed the prescription receives $V_{it}$ upon its own finite draw and $P_i+H_iU_i$ upon its refusal draw. All these offers depend continuously on the rival laws in the positive-baseline domain. Every finite or deviating play absorbs almost surely there, so centering preserves the assumed gap.

Take $\delta$ so small that $(1-\delta)^4>r^N$ and $2M\delta<(1-r^N)g$. Let $z$ belong to the probability simplex on the $4N$ player-date pairs, $z_i^*=\sum_t z_{it}$, and impose floors $b_{it}+d z_{it}$ on the actual finite probabilities. Here $d$ is the unique point between zero and $(1-\delta)/\max_i z_i^*$ with $\prod_i(1-\delta-d z_i^*)=r^N$. The floors depend continuously on $z$. On the product of the fixed baseline domains and the chooser simplex, each player maximizes the linear combination of offers $V_{it},E_i$ with its trial probabilities over the higher floor domain. A trial refusal is priced at $E_i$ in this linear problem. The true periodic regret at its fixed point is priced by the renewal identity. The chooser supports minimizers of
$$
  (p_{it}-b_{it})(C_i-V_{it})/w_{it}
$$
for arbitrary strictly positive weights $w_{it}$. Kakutani applies: feasible laws are the vector of finite floors plus the remaining mass times the full simplex, including refusal. The chooser and the optimal-free-mass correspondence have closed graphs and convex compact nonempty values.

At a missing chooser coordinate, any mass beyond baseline is free and can only use an optimal offer, so its score is zero. If the minimum score is zero, only the baseline atoms can contribute to the renewal numerator, since any positive refusal mass is free and then $C_i=E_i$. This bounds all true regrets by $2M\delta/(1-r^N)$: each constrained candidate has $S\le r^N$. The assumed gap forbids this. Thus all chooser coordinates are positive, every score has one value $\lambda>0$, all finite offers lie strictly below $C_i=E_i$, and all finite floors bind. In particular $S=r^N$ exactly. This argument also permits the fixed-point search at any positive array, prior to choosing a word.

Put $a_t=(1-r)r^{t-1}$ and give its designated owner weight $a_t$, the other three weight $\epsilon a_t$, with $0<\epsilon\le1$. The renewal identity and the gap bound yield
$$
 (1-r^N)g\le\lambda(1-r^N)+2M\delta,
 \qquad \lambda\sum_{it}w_{it}\le8M(1-r^N).
$$
Here every row weight sum is at most $1-r^N$, and the second estimate sums the four bounded regrets after multiplication by $1-r^N$. Let $\delta,\epsilon$ tend to zero and extract one limit of the four laws and $\lambda$. Its period survival is exactly $r^N$, and $g\le\lambda\le8M$.

Every designated period atom stays positive by the bounded shortfall and $\lambda a_t>0$ in the limit. For a nonconstant word each player has a rival with such an atom every period, so all limiting $H_i<1$. For the constant word $k$, the sole remaining potential problem is that all clocks other than $k$ become silent. At every phase of the approximants, every owner's conditional Never offer dominates its immediate Quit offer since first-period deadlines are below Never, and rival survival to the phase is positive. In a limit with only $k$ active, every outsider still has a finite rival in each period with strictly positive probability. Its conditional Never and immediate offers consequently converge to $Z_j(\{k\})$ and $q_k(t) Z_j(\{j,k\})$. This contradicts $\Delta_k>0$. Thus every owner has at least one active rival in the limiting periodic calendar. All physical offers, including after restarting at any phase, are continuous at this limit.

The full-period identities give $p_{it}(E_i-V_{it})=\lambda a_t\mathbf1_{i=h_t}$. Writing $S_t$ for joint reach before phase $t$ from the first period's start and $q_i(t)$ for the conditional hazard, the left side is $S_t q_i(t)(E_i^t-Q_i(t))$. The same comparison applies on repeating the period, with unconditional reach and the allocated budget both multiplied by $r^N$ per repetition. Local Never is optimal at every cut, and summing these losses from each cut gives exactly the displayed suffix-regret formula in the preceding section, with scale $\lambda$. In particular the maximum hazard in an entire period is at most $1-r^N$. When $N$ is fixed and $r$ tends to one, every date is diffuse. This is a finite-rate restriction on the joint chronology: for instance, at $N=2$ it requires the two true phase-continuation vectors to close after the two head updates, with a losing mover at each specified phase and with prescribed relative losses at the original rewards.

For fixed $N$ containing all four labels the leading limit recovers a known stationary relation. Normalize hazards by total period absorption, and pass to the limit; write $x_i$ for owner $i$'s share of first exits and $v_i$ for its prescribed label frequency. The inequalities just proved give $x_i>0$ for every label and $\sum_i x_i=1$. The passive cap tends to $(Gx)_i/(1-x_i)$: rival absorption per period is $(1-x_i)(1-r^N)+o(1-r^N)$, ties cost $O((1-r^N)^2)$, and immediate native Quit tends to zero. Therefore $(Gx)_i>0$, all unpaid hazards vanish exactly for sufficiently large ranks, and
$$
      x_i (Gx)_i/(1-x_i)=\lambda v_i .
$$
Indeed the one-date periodic chooser above, with all four positive weights proportional to $v_i$ and period survival tending to one, already gives precisely this limiting relation. The [stationary proportional-residual path](../revisit/JOINT_RECIPIENT_AND_REVERSE_DEGREE_UNIFORM_EQUILIBRIUM.md) instead prices the polynomial residual $(1-H_i)(E_i-Q_i)$; its common-weight equation is different before accounting for the rival survival factors. The phase-specific conditions above contain additional information at finite $r$. Whether a periodic word with these stronger constraints gives an existence proof for an entire class remains open.

## All withdrawal weights at every hard positive matching near unit period survival

Let the centered singleton matrix $G$ have entrywise strictly positive inverse $C$. This includes every hard positive-matching W9 magnitude. Relabel the mates as $01$ and $23$ here. In W9 the mate permutation puts a positive diagonal in $G$ and leaves only nonpositive off-diagonal entries. The hard-magnitude condition supplies a vector $x>0$ with $Gx>0$ (perturb the positive inverse-column source by a sufficiently small vector if necessary). Scale the permuted columns by the corresponding positive entries to get strict diagonal dominance. After positive row normalization the resulting matrix is $I-B$ with $B\ge0$ of maximum row sum less than one; the two crossed rivals in each row make $B$ irreducible. Thus $\sum_{k\ge0} B^k$ is entrywise strictly positive. Undoing permutations and positive scalings gives the asserted inverse. See the [strict inverse-column reductions](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force).

Fix a bound $M\ge1$ for the actual native receipts, including arbitrary original higher rewards. There are $a_0>0$ and $c>0$ depending only on $G$ and $M$ with this property. For *every* $0<a\le a_0$, every finite period length $N$ and every nonnegative array $w_{it}$ of total mass one, there are true periodic laws with period survival $1-a$, with every owner using a positive total quit mass, and with
$$
 E_i\ge V_{it},\qquad p_{it}(E_i-V_{it})=a\lambda w_{it},
 \qquad c\le\lambda\le8M .
$$
Here $V_{it},E_i,p_{it}$ have the physical meanings in the periodic proof above. In particular the conclusion includes two designated mates, missing players, and players whose positive weight share is arbitrarily small. No positive-gap assumption is needed. The positive $c$ in this construction is a refusal-gain scale; it does not lower bound the infimum of true regret on the table.

Choose $d>0$ sufficiently small that throughout $Y=\{y:\sum_i y_i=1,\ y_i\ge-d\}$ the vector $Cy$ has positive coordinates bounded away from zero. This follows first on the ordinary compact simplex from strict entrywise positivity and then on its small expansion. Let $T=\sum_j(Cy)_j$, $x=Cy/T$. Thus $x_i$ and $1-x_i$ are bounded below by a fixed positive constant, and $T$ is bounded above and away from zero. Set $p_i^*=1-(1-a)^{x_i}$ and give owner $i$ finite private masses $p_{it}=p_i^* z_{it}$ for $z_i$ anywhere in the simplex on $N$ dates. Its remaining probability is refusal for one lap. These prescriptions force period survival $1-a$.

Uniformly in $N$, the distributions $z$, the number of positive weights and $y\in Y$, the true first-period losses satisfy
$$
 D_{it}:=E_i-V_{it}=\frac{y_i}{T(1-x_i)}+O_{G,M}(a).
$$
Indeed $p_i^*=a x_i+O(a^2)$, the rival absorption probability is $1-(1-a)^{1-x_i}=a(1-x_i)+O(a^2)$, and independence bounds the probability of two rivals both drawing *anywhere* within the lap by $O(a^2)$. The passive first-period numerator on precisely one finite rival $j$ has leading term $a x_j G_{ij}$. Higher outcomes and all multiple-rival arrivals cost $O(Ma^2)$. Each $V_{it}$ has absolute value $O(Ma)$ since it earns the zero own singleton unless some rival draws in the lap. This proves the estimate regardless of time ties and of the number of dates. Choose $a_0<1/2$ sufficiently small that $D_{it}<0$ whenever $y_i=-d$ and $D_{jt}\ge d_0>0$ whenever $y_j\ge1/4$. This choice and $d_0$ use only $G,M$. Also $p_i^*/a$ lies between fixed positive bounds $b,B$ depending only on $G$ (increasing $B$ to two suffices).

First take $w_{it}>0$ and put $w_i=\sum_t w_{it}$. For a regularization parameter $\epsilon>0$, abbreviate $L_{it}=\max(D_{it},\epsilon)$ and
$$
 K_i=(p_i^*/a)\sum_t z_{it}L_{it}.
$$
On $Y\times\prod_i\Delta_N$ apply Kakutani to the continuous probability responses
$$
 z'_{it}=\frac{w_{it}/L_{it}}{\sum_s w_{is}/L_{is}}
$$
together with the simplex response for which the nonnegative shares $(y_i'+d)/(1+4d)$ are supported on minimizers of $K_i/w_i$. For every fixed positive array and period these maps are defined on the entire compact domain, have closed graph and nonempty convex values. All actual rival laps have positive absorption probability uniformly in $z$.

At a fixed point some $j$ has $y_j\ge1/4$ and is a minimizer since $y_j>-d$. In particular $\min_i K_i/w_i\ge b d_0$, using $w_j\le1$. If some $y_i=-d$ then $K_i\le B\epsilon$, impossible for $\epsilon<b d_0\min_i w_i/B$. Thus all $K_i/w_i$ equal a common $\lambda\ge b d_0$. For any clipped date $L_{it}=\epsilon$, the formula for $z_i$ would imply
$$
 K_i=(p_i^*/a)\frac{w_i}{\sum_s w_{is}/L_{is}}
       \le B\epsilon\,w_i/w_{it}.
$$
Taking $\epsilon< b d_0\min_{it}w_{it}/B$ excludes all clipping. Hence every $D_{it}>0$ and direct substitution gives $p_{it}D_{it}=a\lambda w_{it}$. The renewal identity bounds $\lambda\le8M$ by summing actual regrets over all four players. Although the auxiliary $\epsilon$ was chosen with the array and period in hand, the allowed $a_0$ and the scale lower bound $c=b d_0$ were fixed before either.

Now approximate an arbitrary nonnegative array by strictly positive arrays on the same finite set and take a compact subsequence. Throughout this approximation each total private finite mass is at least $b a$ and each rival period absorption is bounded below by a positive multiple of $a$. Thus all limiting offers retain their physical meanings. Any player with an identically zero row of weights still draws in a period with probability at least $ba$, with every occupied date tied with literal Never. All limiting first-period offers remain below or equal to Never, even on the empty-support dates. For a periodic word take $a=1-r^N$ and $w_{it}=(1-r)r^{t-1}\mathbf1_{h_t=i}/a$; the exact conditional regret formula follows by repeating laps as above.

Thus a fixed word on the positive matching, including one using only two mates, cannot be intrinsically forbidden at all sufficiently small total period absorption by the contact, chronology and uniformly positive-scale requirements alone. The conclusion persists for unbounded period lengths so long as total absorption per period stays small. An independently prescribed numerical lower bound on the scale larger than $c$ is outside this last claim. For finite-period tests at greater total absorption, higher rewards, missing labels, and the exact requirement that continuation values return after a lap all remain relevant.
