# Two outsider guards on a connected family at a W19 minimum

Ordinary mathematics, pending independent review. There is a positive pair-premium subclass of every hard W19 singleton matrix with a uniform-equilibrium payoff. It includes open sets of completions with no pure sure opening. The construction below extends the [recalculated pair test](ASTRA_PROPER_RETURN__A_DEBTOR_BAND_AFTER_THE_INCOMING_CHILD_ROW.md) by releasing the two outsiders' private root hazards in a specified order.

## A test on the reward table

Use the native rewards centered at each own singleton. The core is $C=\{0,2\}$, the outsiders are 1 and 3, and $J_i=Z_i(C)$ for $i\in C$. Assume $J_0>0$ and $J_2>G_{20}$, and put $c_0=J_0-G_{02}>0$, $c_2=J_2-G_{20}>0$. Here the W19 signs give $G_{02}<0<G_{20}$. Let $B_0$ be the maximum of zero and all the native rewards to 0.

For an outsider $k$ with peer $l$ and a nonempty $T\subseteq C$, define the joining increment with the peer absent to be $h_k(T)=Z_k(T\cup\{k\})-Z_k(T)$. When the peer is present use $e_k(T)=Z_k(T\cup\{k,l\})-Z_k(T\cup\{l\})$, also defined at empty $T$. Digits in a subscript or argument below denote coalition members. The following finite tests suffice for the original fixed-target conclusion:
$$
\begin{gathered}
 h_1(02)>0,\qquad h_1(2)\le0,\qquad
 h_1(0)+h_1(02)B_0/c_0\le0,\\
 e_3(\varnothing)\le0,\qquad
 h_1(T)+\max\{h_3(T),e_3(T)\}\le0
 \quad(\varnothing\ne T\subseteq C).                 \tag{1}
\end{gathered}
$$
Outsider labels 1 and 3 may be interchanged throughout. A more general source-dependent switch test follows in the proof.

## Continuation over the same physical tail

Assume original failure and take the [minimum with only debtor 2](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md). Its physical carrier point $X=(u,b)$ has $b_i>0$ for every player, debt $m=b_2-u_2>0$, and all children obedient. Use the one-row finite game with the original native exit rewards and continuation vector $b$ on a blank. For a hazard row $q$, let $\Delta_i(q)$ be the immediate Quit offer minus the Wait offer priced at $b_i$, and $s(q)=\prod_i(1-q_i)$. Each difference is independent of its owner's hazard. The physical debt vector on prepending $q$ to $X$ equals the root regrets of this finite game plus $s(q)m$ in coordinate 2. Indeed the actual prescribed payoff differs from the finite-game payoff by precisely the blank probability times $b_i-u_i$. The full two offers agree with those of the finite game by the unrestricted cap recursion. The identity holds in the carrier by prepending this same row to absorbing approximants. Thus an unrestricted finite-game Nash row distinct from zero would preserve child obedience and strictly reduce $m$.

Allow outside hazards between zero and $a_i(t)$, where the piecewise linear caps rise from $(0,0)$ to $(1,1)$, and leave both core hazards unrestricted. On fixed ambient coordinates use the map
$$
 F_i(t,q)=\min\{a_i(t),\max(0,q_i+\Delta_i(q))\},
$$
taking both core caps equal to one. Its fixed points are exactly the capped Nash rows, also when a cap is zero. All-Continue is a fixed row at every parameter and is uniformly isolated. At the origin all differences are $-b_i<0$, so throughout a uniform neighborhood each positive hazard would strictly prefer a smaller value. At full release zero is the only fixed point by the minimum argument.

At zero release the nonzero fixed rows are precisely the strict sure core pair and the proper core pair $q_0=b_2/(b_2+c_2)$, $q_2=b_0/(b_0+c_0)$. This follows from $\Delta_i=q_j c_i-(1-q_j)b_i$ for the core on that face. The local fixed-point index of the proper pair is $-1$. In a neighborhood its core clamp is interior and the outsider map is constant zero. In the core coordinates the derivative of $q-F$ has zero diagonal and negative off-diagonal entries $-(b_i+c_i)$. The outsider diagonal block is the identity, with zero lower-left block. The unique local zero is nonsingular even in the ambient extension using the same polynomials and clamps. At the sure pair all core comparisons are strict, giving a locally constant map and index $+1$.

The two nonzero initial rows belong to the same connected component of the full parameterized fixed set. Indeed this set is compact semialgebraic, hence has finitely many compact components. The component of the proper pair misses the whole zero-row segment by uniform isolation. Suppose it missed the sure pair too. Choose a relatively open neighborhood of this component in the parameter slab times ambient hazard space, with closure disjoint from the other components and with no zeros on its relative boundary. The slice degree of $q-F$ in this neighborhood is constant from $t=0$ to $1$. To see local constancy for varying slices, at each parameter enclose the slice zeros in a fixed bounded open set compactly inside the neighborhood at that slice. By compactness, for nearby parameters that open set remains inside and contains all zeros of those slices of the neighborhood. Excision and ordinary homotopy invariance then apply. Empty slices have zero degree. The initial degree would be $-1$ and the terminal degree zero, a contradiction. In particular this component, and hence a semialgebraic path joining the two initial rows, stays away from the blank row. No monotonicity of its parameter is needed.

On this component full physical debtor 2 has debt $s(q)m$, child 0 has zero, and the outside debts are
$$
 d_i=(1-q_i)\max(\Delta_i,0)\qquad(i=1,3).
$$
In fact each outsider best-responds under its cap, so positive hazard is impossible if it strictly wants to wait. A positive debt means its cap is below one, its hazard equals that cap, and its Quit advantage is strictly positive. At least one outsider always has positive debt, by the global minimum argument. Their sum is uniformly bounded away from zero on this compact component. The purchased partial reduction at 2 alone does not contradict a minimum taken subject to full child obedience.

## Why sequential release forces two simultaneous debts

Suppose distinct single outsiders spoil the two initial rows. The two relatively open sets $\{d_1>0\}$ and $\{d_3>0\}$ cover the component and each has a point excluded from the other. They must intersect by connectedness. First raise the cap of 1 from zero to one while keeping 3 at zero; only then raise the cap of 3 to one. Wherever both debts are positive on this component, the first cap is below one, so the second cap is still zero. The first cap is strictly positive because the only nonzero rows when both caps vanish are the two initial ones. Thus both outsiders strictly want to join at a row with $0<q_1<1$ and $q_3=0$, while both core players are unrestricted best responders. Reversing the order gives a second intersection on the other outside axis. These rows need not have the same core probabilities.

Under (1) outsider 1 strictly wants to join the sure pair and 3 strictly prefers Wait. On the proper pair, with core odds $v_0=b_2/c_2>0$ and $v_2=b_0/c_0\le B_0/c_0$, multiply outsider 1's advantage by $(1+v_0)(1+v_2)$. The result is
$$
 -b_1+h_1(0)v_0+h_1(2)v_2+h_1(02)v_0v_2<0.
$$
Therefore only 3 can spoil the proper pair, and some outsider must. The just-proved intersection on the axis $q_3=0$ is impossible. Indeed conditional on any nonempty core quit set $T$, the sum of joining increments there is $h_1(T)+(1-q_1)h_3(T)+q_1e_3(T)\le0$. On empty $T$ the sum is $-b_1-(1-q_1)b_3+q_1e_3(\varnothing)<0$. Averaging gives $\Delta_1+\Delta_3\le0$, even if a core player is sure. This contradicts simultaneous strict preference. Hence failure cannot hold on the stated subclass.

## An open family without pure sure openings

Choose any hard W19 singleton matrix. All the following orders are strict. Set the two core pair rewards as above, give 0 a strictly positive joining increment against singleton 1 and against singleton 3, and give 0 a strictly negative joining increment against coalition $12$. Complete the remaining core rewards arbitrarily before computing $B_0$. Take $h_1(02)=1$, $h_1(2)=-2$, $h_1(0)<-2-B_0/c_0$. For each singleton core subset $T$ take $h_3(T)=1/2$, $e_1(T)=1$, $e_3(T)=-2$. At $T=02$ take $h_3(T)=e_3(T)=-2$, and take $e_3(\varnothing)=-1$. Every displayed outsider increment may be prescribed independently since a given owner's payoff entries split into disjoint edges between its absence and presence. At singleton rival sets its absent payoff is the fixed singleton comparison and the participating reward is free. These strict tests persist on an open neighborhood of the resulting completion.

Every nonempty pure root has a profitable change independent of its tail. With no core quitter, owner 0 wants to join singleton 1 or 3, and 3 wants to withdraw from pair 13. With a singleton core set, neither outsider present leads 3 to join, only 3 present leads 1 to join, both present leads 3 to withdraw, and only 1 present leads 1 to withdraw. With both core members present, outsider 1 wants to join when both outsiders are absent. If 3 is present it wants to withdraw, regardless of 1. With only 1 present, core member 0 wants to withdraw. Each withdrawal cited faces a sure rival. The [weighted participating-child test](ASTRA_PREIMAGE__PARTICIPATING_CHILD_COALITION_SUMS.md) also fails because at $02$ the only participating child is 0 and its reward is positive. These facts distinguish this family from those two earlier sufficient mechanisms. Other equilibrium constructions may overlap.

The [W2 entrant rectangle](CLASS_LEAF_ENTRANCE__FOUR_PROPER_CONTACTS_AFTER_A_FAILED_TRIPLE_GUARD.md) controls stationary contacts on a specific continuation graph. The [two-period release](CODEX_CENSUS_AUDIT__TWO_PERIOD_RELAXATION_AND_A_ONE_ENTRANT_SURE_BOUNDARY.md) supplies local physical moves at sure faces. Here the global index cancellation takes place over one fixed positive physical minimum and uses the ordered release of two private hazards. The caps are constraints for the finite comparison argument and never constrain the actual deviator. The arbitrary-completion W19 case remains open.

The full-cap declaration is `quittingContinuationBestResponseValue_rootThenContinuation_eq_max` ([TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean)). The fixed-target criterion is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). No Lean check was run.

## Two reciprocal core pairs can have the same sole outside debtor

There is a physical positive continuation supporting both the $02$ and $23$ pair constructions, with only all-Continue a full-cap Nash row and with outsider 1 solely responsible for positive root regret along both component paths, in either opening order. This calibration answers the question of combining those orderings. It does not assert that the continuation globally minimizes sole debt.

Use any W19 singleton matrix in monetary units chosen so $-1<G_{02}<0$. Let $K=\{0,2,3\}$ and write $d_i(T)=Z_i(T\cup\{i\})-Z_i(T)$ for nonempty rival set $T$. Prescribe the following increments independently on each owner's disjoint edges.

* For $i=1$, assign $d_i(T)=2$ for all nonempty rival sets.
* For $i\in K$ and $1\notin T$, assign $+1$ when $T=\{j\}$ with $ij$ a core pair $02$ or $23$, and assign $-1$ otherwise.
* For $i\in K$ and $1\in T$, assign $-1$ except on a full rival triple. On the triple assign zero for $i=0,3$ and $-1/2$ for $i=2$.

Give the grand coalition reward one to owners 0,1,3 and $1/2$ to 2. The increments then specify each owner's passive triple value. Each remaining increment is realized by assigning any still-free passive value and its corresponding participating value, respecting the given singletons. The actual profile $X$ in which all quit immediately has $b_i=1$ for all four, since withdrawing faces the rival triple. Its only debt is $1/2$ at 2. Both mutual core premiums equal one on both pairs, and the participating rewards are positive.

In the one-row game at $b$ use $d_i(\varnothing)=-1$. Its only unrestricted Nash row is zero. If $q_1<1$, rational waiting by 1 requires $2-3\Pr(\text{all of }K\text{ wait})\le0$. For any member of $K$, conditional on no quit by 1, its joining gain is at most minus one plus twice the probability of at least one other core member quitting. This is at most $-1/3$. Conditional on 1 quitting its gain is nonpositive. The positive probability of the former branch forces all of $K$ to wait, and then 1 strictly waits too. If $q_1=1$, owner 2 strictly waits for every rival row. Given this, 0 and 3 both strictly wait because they cannot face their full rival triples. Owner 1 must then strictly wait, contradicting its assigned action.

Fix either core pair. Keep the third member of $K$ absent and let $t$ be the cap and actual hazard of 1. If both core hazards equal $v$, each has joining gain $(1-t)(2v-1)-t$. For $0\le t\le1/2$ the mixed path $v=1/[2(1-t)]$ goes from one half to one. Returning with $v=1$ and $t$ decreasing from one half to zero preserves both core guards. The omitted member of $K$, conditional on no quit by 1, has gain $-(1-v)^2-v^2$: the two singleton-core increments have opposite signs and equal weights. Conditional on a quit by 1 its gain is nonpositive. It strictly prefers Wait throughout. Owner 1, facing the two core hazards, has gain $2-3(1-v)^2\ge5/4$, and so alone incurs positive root regret. Each principal path consists entirely of actual prefixes of the same $X$. On a mixed row the debtor 2 has the additional inherited debt $s(q)/2$ as before.

Releasing 1 before its peer traces this path with peer cap zero. Releasing its peer first, with 1 held at zero, leaves both initial core equilibria fixed while the peer cap grows to one. Then the same mixed and sure branches connect them at peer cap one. Thus even the two reciprocal core choices, both opening orders, a true physical tail, and unique full-stage all-Continue do not force a switch of outsiders along their connecting paths. The same outsider can sustain both. Using global minimization beyond its one-row full-cap consequence, or finding another physical return, remains necessary for that argument.

In fact the calibration has global sole-2 minimum **zero**, for every choice of its free passive rewards. Let 1 quit surely and all other owners wait at the first date, followed by all-Continue. The latter has native cap zero for 1; every rival has joining increment $-1$ against singleton 1. If a return over a specifically chosen charged tail is desired, precede that tail with a diffuse sure-0 band immediately after the sure-1 date. Owner 1 dislikes singleton 0, so any deadline earns at most the vanishing one-slot tie error on this off-path band; waiting through it earns the negative singleton reward. The same zero-debt point results in the carrier and every own signed level can be restored because a rival absorbs under every replacement. The ordered-release example therefore concerns a precise restriction of the root geometry, not a plausible positive global-debt calibration.
