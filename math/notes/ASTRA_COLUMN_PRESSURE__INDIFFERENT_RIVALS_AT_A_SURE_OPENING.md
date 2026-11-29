# Indifferent active rivals at a sure opening after raising one singleton

Ordinary mathematics, pending independent review. At any counterexample in a strict surviving singleton class, **each prescribed owner** $p$ has an original first-date row with the following properties. The owner and at least one rival have positive hazards, somebody is sure, every active rival is indifferent, every quiet rival weakly prefers to wait, and $p$ strictly prefers to wait even when the blank continuation is priced at its own singleton. The rival comparisons use the limits of actual continuation caps. A finite test can discard tables without such a row. The whole strict classes remain open.

A different test uses one **common** original stationary row for all four players. For every positive four-vector $c$, a counterexample must have a sure opening with every player active, all four strictly preferring Never, and the four full terminal gains from switching to Never proportional to $c$. This test has a stationary-or-solitary strategy consumer. The two types of rows arise from different constructions.

## All four gains on one sure stationary row

Suppose each singleton column has a hostile recipient and each owner has a hostile donor. These hold in all 21 strict surviving chambers. Let $M\ge1$ bound absolute original rewards. At a stationary row $q$ let $H_i=\prod_{j\ne i}(1-q_j)$ and $\alpha=\prod_i(1-q_i)$. Write $Q_i$ for its original immediate quit offer, and $P_i$ for its unconditional passive receipt on a nonblank rival exit at one date. With at least two positive hazards, every owner faces geometrically absorbing rivals and its Never offer is $N_i=P_i/(1-H_i)$. An arbitrary deadline interpolates between $Q_i$ and $N_i$, so their maximum is the full cap. Repeating the row pays

$$
U_i=\frac{q_i Q_i+(1-q_i)P_i}{1-\alpha}.
$$

If arbitrarily accurate stationary profiles already exist, terminal selection gives the result. Also stop if a solitary hazard passes the original test $D\le0$ below at any owner. Otherwise let $e>0$ be a lower bound on the maximum original stationary debt and put $c\gg0$. We prove that there is a row with $\max_i q_i=1$, $\min_i q_i>0$, $N_i>Q_i$ for every $i$, and

$$
q_i(N_i-Q_i)=L c_i,\qquad L\ge e/\max_i c_i .
$$

At that row the left hand side is its exact full terminal gain from playing Never. Consequently if any specified positive ray misses these boundary rows, there are arbitrarily accurate original stationary profiles or a solitary original equilibrium construction. The finite comparison on the boundary admits direct real-algebraic tests for rational games and rational $c$. The theorem only needs the stationary gap and the four solitary exclusions, so it can apply even when other calendars do give equilibrium.

Raise each owner's own singleton reward by $a_i\ge0$, changing no other outcome. Allow $a$ to range over the simplex $\sum a_i=A$ for fixed $A>8M$. The stationary waiting field is

$$
\phi_i(a,q)=P_i-(1-H_i)(Q_i+a_iH_i).
$$

At every nonblank fixed point of the cube map $q\mapsto\Pi_{[0,1]^4}(q-\phi(a,q))$, owners with a positive rival hazard are best responding in the priced stationary game. A single active owner $j$ would require $s_i+(1-q_j)a_i+q_j(r_i(ij)-s_i)\le r_i(j)$ for every rival. Dropping the nonnegative term would give the excluded original solitary test. Thus all nonblank fixed points have at least two active owners and are genuine terminal Nash equilibria at their priced table.

Their total fixed-point index, simultaneously on the price simplex, equals one. To see this, the linear part of $\phi$ at blank is $G^a q$, with $G^a_{ij}=r_i(j)-s_i-a_i$ off the diagonal and zeros on it. Some $a_i\ge A/4>2M$ makes every foreign entry in row $i$ negative. If $\min(x,G^a x)=0$, then $x,G^a x\ge0$, so only $x_i$ can be positive. Column $i$ still has a hostile recipient, giving $x=0$. This argument is uniform on the compact price simplex by minimizing the norm on the unit sphere. The map $\min(x,G^a x)$ has degree zero at zero: no small target $t e_i$ with $t>0$ is possible since $x\ge t e_i$ and the $i$th output cannot be positive. Near blank the actual cube residual is $\min(q,\phi(a,q))$; its difference from the homogeneous residual is $O_A(\|q\|^2)$. Hence a common ball isolates blank with degree zero for each price. The whole cube residual has degree one on a larger open box by homotopy of the bounded cube map to a constant. The annulus outside the common small ball has degree one.

On the compact set of all these nonblank stationary solutions across prices the second-largest hazard stays positively bounded below. Therefore the four original stationary debts $d_i(q)=\max(Q_i,N_i)-U_i$ are continuous there. For using them on the whole annulus one can clip all denominators $1-\alpha,1-H_i$ below by a common sufficiently small positive number in the formulas. This changes no value at an annular zero. Write $\Delta_A$ for the price simplex. Couple the hazard map to the price projection

$$
a\longmapsto \Pi_{\Delta_A}\big(a-(d_i(q)/c_i)_i\big).
$$

There is a joint fixed point on the annulus. Extend the price domain to a box around the simplex in its affine span, projecting its input to the simplex in the hazard field. Homotope the price map linearly to a constant in the simplex. All its fixed points stay in the simplex and all hazard roots stay off both annular boundaries. In the constant case the degree is the annular degree one times the identity's degree on prices: one can also freeze the price input in the hazard field to that constant, since the price equation already pins it there. Homotopy invariance gives existence for the coupled map. No continuous selection of a stationary equilibrium from each price fiber is required.

At this point the projection says that all positive-price coordinates have the same $d_i/c_i=L$, with $d_j/c_j\ge L$ at every zero price. A zero-priced owner obeys in the original stationary game too, so a zero coordinate would give $L=0$ and every debt zero. Hence all prices are positive and $d_i=L c_i$ with the asserted lower bound on $L$. A quiet owner would already obey: its stationary Never offer in the priced game is unchanged on removing the price, while its immediate offer can only decrease. A sure owner prevents every rival from receiving a sole-rival singleton on any replacement and would give those rivals zero original debt. Thus every hazard is strictly between zero and one. Indifference in the priced game gives the exact identities

$$
N_i-Q_i=a_iH_i>0,\qquad
d_i=\frac{q_i}{1-\alpha}(N_i-Q_i)
    =a_i\,\frac{q_i H_i}{1-\alpha}.
$$

The last factor is the actual stationary probability of exact singleton $i$. Some price is at least $A/4$, so some $H_i\le8M/A$. At least one rival of this $i$ has hazard at least $1-(8M/A)^{1/3}$. Also $q_j/(1-\alpha)\ge e c_j/(2M\max c)$ for each $j$. Passing to $A\to\infty$ gives a sure hazard, all hazards strictly positive, and all original debts equal to $L c_i$ on their ray by continuity. Since $1-\alpha=1$ at the limit and its four debts are strictly positive, each owner still strictly prefers Never. This proves the common-row statement.

One consequence covers whole sets of higher rewards independent of their magnitudes. At each candidate sure owner $p$ choose nonnegative weights $w^p_i$ on its three rivals, with at least one positive weight. For every $S$ containing $p$ require

$$
\sum_{i\ne p}w^p_i\,[r_i(S\cup\{i\})-r_i(S\setminus\{i\})]\ge0 .
$$

Then every table satisfying these 32 linear inequalities has a uniform-equilibrium payoff. At a putative common row with $p$ sure, every rival has $H_i=0$, so the expectation of the sum on the left under the physical opening is $\sum_{i\ne p}w_i^p(Q_i-N_i)<0$, a contradiction. The test puts no bound on the sixteen passive nonsingleton levels when the paired joining increments are fixed. A robust ordinal instance is obtained when, at each nonempty vertex, at least two owners have joining increment at least $K>0$ and all the relevant negative increments are at least $-K/2$. At a vertex with sole $p$, count only increments determined by nonempty rival sets; having a single $K$ among the three rivals there already suffices. The same three equally weighted rival terms average nonnegatively at every face.

For an example with no nonempty pure equilibrium, split the owners as $01,23$. At a nonempty opponent set, mark the increment of 0 positive iff 2 is present and mark the increment of 1 positive iff 2 is absent. Mark 2 positive iff 0 is absent and mark 3 positive iff 0 is present. Use arbitrary positive magnitudes at least two and negative magnitudes in $[-1,0)$. This is compatible with arbitrary strict singleton data and arbitrary passive nonsingleton levels. The Boolean rules mark exactly two owners at every vertex when evaluated also on the fictitious empty rival case; removing any sure $p$ leaves at least one positive among the three actual increments. At a nonsingleton pure equilibrium 0 would have to copy 2 and 2 negate 0, an impossibility. On a singleton at least one absent owner wants to join. With all own levels positive, all-Never fails too. These comparisons show a finite positive class inside each surviving chamber; they do not constrain arbitrary completions to satisfy the inequality.

## Two limits on a single prescribed terminal event

Fix an original signed table $r$ with zero Never payoff. Put $s_i=r_i(\{i\})$ and let $M\ge1$ bound all absolute original rewards. Suppose its infimum of maximum terminal regret is $e>0$, over all independent private stopping laws and unrestricted unilateral replacements. In every strict surviving class, each recipient has a strictly negative foreign singleton comparison, and each column has a strictly negative recipient. Increasing just $r_p(\{p\})$ by $a>2M$ makes all three foreign comparisons in row $p$ strictly negative. The resulting table has uniform equilibrium by the singleton census. Pick an arbitrary sequence of terminal equilibria with errors tending to zero at each such fixed price. [One-sign row exclusion](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Terminal selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

Let $q$ be the first-date hazards, $H=\prod_{k\ne p}(1-q_k)$ rival survival, $s=H(1-q_p)$ full survival, and $\mu$ the prescribed probability of exact singleton $p$ at any finite date. All monetary quantities below are evaluated at the original table unless explicitly priced. For an auxiliary equilibrium of error $\epsilon$,

$$
e-\epsilon\le a\mu,\qquad 0\le H-\mu\le(2M+\epsilon)/a .
$$

Indeed, the original gain of any replacement by $p$ is at most its priced gain plus $a\mu$. The other owners have identical payoffs on every profile in the two games. Quitting immediately has marked probability $H$, the largest possible for any replacement by $p$. Its original monetary gain is at least $-2M$. The same maximality says its original gain is at most $\epsilon$.

Define

$$
D=\min_{0\le t\le1}\max_{k\ne p}
  \{s_k+t(r_k(\{p,k\})-s_k)-r_k(\{p\})\}.
$$

If $D\le0$, a minimizing $t$ is positive since column $p$ has a hostile recipient. Prescribe the solitary $p$ with constant hazard $t$. The other owners earn $r_k(\{p\})$ by waiting and their immediate offers are at most that amount, so no finite deadline gains. For arbitrary signed $s_p$, stop the geometric prefix after $N$ dates, require $p$ to quit on the next date, and on a further blank let a hostile donor of $p$ quit uniformly over $m$ dates. The cutoff changes the other owners' cap comparisons by at most $2M(1-t)^N$. Every response by $p$ earns at most $s_p+2M/m$, since against that diffuse donor the only favorable new outcome could be a tie. The original game thus has an equilibrium payoff. Hence $D>0$ under the failure hypothesis.

In any profile on which all rivals of $p$ have regret at most $b$, one has

$$
D\le 6M(1-\mu)+b.
$$

Any rival's first-date quit precludes exact singleton $p$, hence its hazard is at most $1-\mu$. The assigned payoff of $k\ne p$ is within $2M(1-\mu)$ of $r_k(\{p\})$. Against the immediate quit of $k$, coupling away its two opponents other than $p$ costs at most $4M(1-\mu)$. Now use $t=q_p$ in the test. At a reached suffix the same argument holds with rival regret at most $\epsilon/s$, by following the prescribed first date and optimizing afterwards. Its singleton probability $\mu_1$ satisfies $H-\mu=s(1-\mu_1)$. This yields, including $s=0$,

$$
Ds\le 6M(H-\mu)+\epsilon\le 6M(2M+\epsilon)/a+\epsilon .
$$

## A finite first-date test

First pass to zero error **at each fixed finite price**. Retain by compactness the opening hazards, the original suffix caps $b_i\in[-M,M]$ of all players, and $\mu$. A zero-probability blank can use the profile's declared suffix. At the reached opening every rival uses only optimal actions, priced at its actual limiting continuation cap, since its full regret tends to zero. At each finite price $H\ge\mu\ge e/a>0$, so every rival still waits with positive probability. Consequently for **each** active rival the two first-date offers agree already at this finite-price limit. This is the reason that sure rivals remain indifferent in the next limit.

Now take the price to infinity, passing to limits of these retained quantities. The survival inequality gives $s=0$. At least one rival is active, since $D\le6M(1-\mu)$, $H-\mu\to0$, and thus $H\le1-D/(6M)$ at this limit. Owner $p$ is active too. Indeed the original immediate gain is at most $\epsilon$, while two replies that both wait on date one differ by at most $2MH$. A later reply therefore gains at most $2M(q_p+H)$ over the assignment. This estimate includes Never and all randomized replacements by averaging pure deadlines. Thus $e\le2M(q_p+H)$ after the first limit. If $q_p=0$ after the second, $s=0$ forces $H=0$, which is impossible.

Write $Q_i$ for the monetary offer of quitting, $P_i$ for the unconditional monetary contribution on nonempty rival exits when waiting, and $H_i=\prod_{k\ne i}(1-q_k)$. The limit has

$$
q_k>0\implies Q_k=P_k+H_kb_k,\qquad
q_k=0\implies Q_k\le P_k+H_kb_k\quad(k\ne p).
$$

If a rival is sure, the owner's own immediate and late offers are $Q_p,P_p$. The immediate gain is nonpositive in the limit. The largest original debt is at least $e$, belongs solely to $p$, and is continuous here because $H=0$. Hence $q_p(P_p-Q_p)\ge e$. If no rival is sure then $p$ is sure. Keep this row and follow a blank by the diffuse hostile donor of $p$ used above. Every rival is exactly obedient regardless of the new tail because $p$ quits surely. Owner $p$'s original debt is at most $[P_p+Hs_p-Q_p]_++2M/m$. Send $m$ to infinity. In both cases,

$$
P_p+Hs_p-Q_p\ge e .
$$

Thus the candidate row has a strict and entirely monetary disagreement at $p$. Dropping physical attainment and allowing arbitrary $b_k\in[-M,M]$ gives a finite semialgebraic necessary condition for failure, simultaneously for each choice of $p$. If it fails for even one owner, the original table has a uniform-equilibrium payoff. The unindexed full-cap and pure-reply declarations consulted were `quittingContinuationBestResponseValue_rootThenContinuation_eq_max` in [TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean) and `sSup_range_quittingTerminalPayoff_update_eq_pureTime` in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean). No Lean check was run.

## Generically the sure owner is unique

This conclusion holds after an arbitrarily small perturbation of higher rewards at a **fixed** strict singleton matrix. For each rival $k$ vary a scalar $w_k$ on all its participating nonsingleton payoffs, leaving its other entries fixed. On any support with at least two sure players, every active rival faces a sure opponent. Its immediate offer therefore shifts by exactly $w_k$ while its waiting offer stays fixed. Write $r$ for the number of active rivals and $m$ for the number of sure rivals. All $r$ active comparisons are equalities independent of tail data. They determine the $r$ active prices as a multilinear function of the free hazards. If $p$ is sure these hazards number $r-m<r$. If $p$ is proper they number $r-m+1<r$, since then $m\ge2$. The Lipschitz image of the compact cube of free hazards has $r$-dimensional measure zero. Prices of inactive rivals are free; there are finitely many supports. For generic shifts this excludes every row with at least two sure players. Finitely many choices of $p$ can be treated simultaneously by perturbing all four participating rows.

If $p$ is the unique sure owner there cannot be just one active rival $k$ on a generic table: its indifference would require $r_k(\{p,k\})=r_k(\{p\})$. Thus a generic counterexample must supply for every $p$ either a sure $p$ with **at least two properly mixing rivals**, or a properly mixing $p$ and a unique sure rival indifferent to withdrawing. Each active rival in either case is indifferent at the same physical continuation. A counterexample at an exceptional completion would persist on an open neighborhood of higher rewards by the uniform two-Lipschitz estimate for terminal regret. This argument does not assert genericity of the given unperturbed table.

## Eight classes share a second comparison at the same singleton

In the printed integer witness labels the ordered pairs $(p,j)$ are $(0,3)$ in classes 3, 8, 12, 16, 19, $(1,3)$ in class 5, and $(3,2)$ in classes 6 and 18. These are exactly the witnesses where $j$ is the sole positive foreign donor to $p$ and $p$ is the sole negative foreign donor to $j$. This enumeration tests the twelve signs of each of the 21 tuples directly. [Witness list](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

Increasing just $r_j(\{p\})$ strictly past $s_j$ makes row $j$ all positive and independently gives existence for every completion. Increasing either or both of these two recipients' payoffs at the same exact singleton therefore yields two solved sides. The original gain of each modified recipient is at most its auxiliary gain plus its own price increase times the **same** prescribed event probability $\mu$. This second clipping does change the immediate test of $j$, so the preceding upper bound on $\mu$ and the sure-row extraction used the first clipping alone.

## Every rotating sequence of debt directions on a single solved completion

Fix **any** sixteen signed singleton payoffs, including ties. There is one completion of the 44 higher payoffs with both of the following properties.

1. Two players quitting surely on the first date is a strict absorbing equilibrium with respect to all action switches at that date.
2. For every positive integer $n$ and every array of strictly positive targets $w_i^a$, there exists an actual $n$-periodic array of independent hazards. At every phase $a$ someone quits surely and every owner's hazard is at least one half. The full original gain of $i$ from switching to Never is $L_a w_i^a$ for a positive number $L_a$ common to that date. Never is a best response after every phase. The largest original gain on each date has a strictly positive lower bound independent of both $n$ and the target array.

In particular, the independent choice of the debt ray on arbitrarily many phases cannot by itself exclude any entire singleton sign class. This tests the conclusion of the [periodic debt-ray construction](ASTRA_CROSSED_PAIRS__POSITIVE_QUIET_VALUES_ON_EVERY_MATCHED_SINGLETON_MATRIX.md) with the actual next-phase Never values on one calendar. The row at a phase that has not been reached from a preceding sure exit is evaluated as a restart there.

Use centered singleton matrix $G$, native own singleton zero, and cyclic predecessor $\pi(i)=i-1$ modulo four. Put $K=\max(1,\max_{ij}|G_{ij}|)$. Set all passive nonsingleton values to zero. For each owner $i$ and each nonempty rival set $T$, prescribe its joining increment

$$
Z_i(T\cup\{i\})-Z_i(T)=K\,[3/4-\mathbf1_{\pi(i)\in T}].
$$

The paired entries are disjoint within each row. At the pure coalition $02$, each participating owner has its predecessor absent, so each loses $3K/4$ by withdrawing. Each outsider has its predecessor present and loses $K/4$ by joining. A rival still absorbs when any owner deviates. This gives the first assertion with arbitrary signed own levels restored.

For the second assertion let $x^a$ independently range over the four-coordinate probability simplex at each of $n$ dates. Set

$$
q_{\pi(i)}^a=\frac12+\frac{x_i^a}{2\max_j x_j^a}.
$$

All hazards are in $[1/2,1]$ and a maximizer gives a sure hazard. Let $H_i^a$ be rival survival, $P_i^a$ the unconditional passive reward contribution on nonempty rival exits, and $A_i^a$ the native payoff from always waiting against these periodic rivals. We have $H_i^a\le1/8$ and $|A_i^a|\le K$, since every possible passive reward lies in $[-K,K]$. The recursion $A_i^a=P_i^a+H_i^a A_i^{a+1}$ has a continuous periodic solution throughout the product of simplices, as seen by division by $1-\prod_a H_i^a$. The immediate Quit offer is $Q_i^a=P_i^a+K[(3/4)(1-H_i^a)-q_{\pi(i)}^a]$. Consequently

$$
A_i^a-Q_i^a=K[q_{\pi(i)}^a-(3/4)(1-H_i^a)]+H_i^a A_i^{a+1}.
$$

At $x_i^a=0$ the right hand side is at most $K(1/2-21/32+1/8)=-K/32$. At $x_i^a=\max_j x_j^a$ it equals $K/4$, since the predecessor is sure. These bounds are independent of all choices on the other dates.

Now set $T_i^a=q_i^a(A_i^a-Q_i^a)$ and define a continuous map on the product of simplices by normalizing the four positive parts $(T_i^a)_+$ separately on each phase. A maximum coordinate of $x^a$ gives $T_i^a\ge K/8$, so the denominators are positive. A zero coordinate of $x^a$ produces a zero in the same output coordinate. The map preserves every face. Its straight-line homotopy to the identity has no boundary preimage of an interior target; equivalently its degree there in the affine hull is one. Thus it hits the independently normalized target $w$ on every phase simultaneously.

At the selected preimage all $T_i^a$ are strictly positive. At every date immediate Quit pays less than the optimal policy of always waiting, as follows by iterating the displayed Wait recursion and using geometric rival absorption. Equivalently the payoff of any deadline is a sum of passive receipts followed by an immediate offer no larger than the remaining Never value. Thus $A_i^a$ is the true unrestricted cap. Since someone quits surely on each date, the prescribed payoff is $q_i^a Q_i^a+(1-q_i^a)A_i^a$: for a proper mover a rival is sure, and for a sure mover the Wait term has zero weight. Hence $T_i^a$ is the actual full debt. One coordinate of each date has debt at least $K/8$. All signed row translations preserve these statements since even after deletion of any one player there is geometric rival absorption. This proves both quantifiers on the same fixed table.

### The same property with no sustainable sure opening

At any fixed singleton matrix a second completion realizes every word, with a uniform positive debt bound, and excludes **every** sure opening including those relying on punishment after a sole sure withdrawal. It has a proper stationary equilibrium.

Keep passive nonsingletons zero. Set $\varepsilon=1/32$, $\ell=1-\varepsilon$, $\theta=1-\varepsilon/2$, and $K\ge8\max(1,\max|G_{ij}|)/\varepsilon$. Use the increments $K(\theta-\mathbf1_{\pi(i)\in T})$ on sets of at least two rivals and on the predecessor singleton. At the singleton of the opposite owner $i+2$ use $-K$, and at the singleton of the successor $i+1$ use $+K$. All indices are taken modulo four.

Use $q_{\pi(i)}^a=\ell+\varepsilon x_i^a/\max x^a$ in the same proof. Either changed singleton occurs at a date of these profiles with probability at most $\varepsilon^2$ against the other two rivals. The total correction to $Q_i^a$ is at most $3K\varepsilon^2$, while $H_i^a\le\varepsilon^3$ and $|A_i^a|\le K$. At the lower face $x_i^a=0$ the Wait surplus is therefore at most $K(-\varepsilon/2+2\varepsilon^3+3\varepsilon^2)<0$. At the upper face the predecessor is sure, neither changed singleton can occur, and the surplus is $K\varepsilon/2$. The same face-degree proof works, with a per-phase maximum debt of at least $\ell K\varepsilon/2$.

Suppose $p$ is sure in an equilibrium opening at the original table. Its successor strictly waits, since all joining increments upon facing a sure predecessor are strictly negative. Write $k=p+2$ and $j=p+3$. Given that the successor waits, the increments of $k$ and $j$, divided by $K$, are respectively $(1+\theta)q_j-1$ and $1-(2-\theta)q_k$. Their best-response conditions force the unique proper pair $q_j=1/(1+\theta)$ and $q_k=1/(2-\theta)$. In particular $p$ faces a nonblank rival event with probability at least $1/2$. Every nonempty rival set that $p$ faces is contained in $\{j,k\}$ and has joining increment at most $-K\varepsilon/2$ in row $p$. Its native immediate offer is consequently at most $P_p-K\varepsilon/4$. A refusal with a fixed, sufficiently late deadline can guarantee at least $P_p-H_p\max|G|$ up to a vanishing error, even with arbitrary signed own levels. Indeed against surviving rivals, Never has native passive payoff at least $-\max|G|$, including default zero; finite deadlines tend to the same native payoff because the own singleton is zero and the late rival atom vanishes. Finite deadlines ensure absorption, so the original row shift adds the same constant to this reply and to the sure assignment. The strict bound on $K$ now makes refusal better. This excludes a sure original opening on any continuation. The strict gap is uniform by compactness, so a limit of increasingly accurate equilibria cannot have a sure opening either.

There is nevertheless a completely proper stationary equilibrium. On the full cube $[\ell,1]^4$ the stationary functions $N_i-Q_i$ have the same strictly negative and positive signs on the respective lower and upper faces of $q_{\pi(i)}$, since the preceding estimates did not require another owner to be sure. The multidimensional intermediate value theorem gives a common interior zero. Rivals absorb geometrically, so all hazards are unrestricted best responses. Thus the every-period conclusion coexists with the absence of any sustainable sure opening. An exclusion of stationary equilibria jointly with all the stated cycle properties has not been proved by this construction.

## All four owners pass the finite test on one completion

Fix any strict surviving singleton matrix and any signed own levels. In every row $i$ prescribe the joining increments $r_i(S+i)-r_i(S)$ to equal $1,-3,5$ for nonempty rival sets $S$ of size one, two, three respectively. These seven constraints are on disjoint pairs of entries in each row and preserve the specified singleton payoffs. All passive nonsingleton values are arbitrary.

For **each** $p$ on this very same table take $p$ sure and each rival independently quitting with probability one half. A rival's quit-minus-wait comparison equals $(1-3-3+5)/4=0$. At $p$ the wait comparison priced at its own singleton has $P_p+Hs_p-Q_p=-(3-9+5)/8=1/8$. Each rival's comparison has derivative $(5-1)/2=2$ with respect to each of the other two rival hazards and zero derivative with respect to its own. The three-by-three matrix is nonsingular. All four responses therefore persist as proper rival mixtures with the same strict monetary disagreement under sufficiently small perturbations. At each $p$ and every sufficiently large own-singleton price this is also an exact priced equilibrium opening: after a blank prescribe a different owner to quit surely at the next date. Refusal of $p$ cannot collect its price on any later date, while quitting immediately earns the price with probability $1/8$ at the center.

Each pure singleton is strictly invaded. Nevertheless the grand coalition is a strict original equilibrium since each member loses five by withdrawing. This also persists in the same open neighborhood. Thus neither the common sign class nor even having a proper response for every possible overpriced owner forces the waiting advantage to lead to a different obedient row. The remaining question is whether the actual equilibrium families along the prices, including other possible choices of priced equilibria, force a return in the original game.
