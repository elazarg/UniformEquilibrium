# Small negative terminal awards force all activity onto the final date

Ordinary mathematics for the matched strict survivor class (witness 9). The construction obstructs a finite equilibrium selection route. The example itself admits an original uniform-equilibrium payoff. Existence for all higher-reward completions of this class remains open.

Choose the matched centered singleton matrix with payoff 3 on the unique mate and −1 on the other two rivals. Give every owner native own singleton 1. Use the unperturbed passive-only completion in [the sharp collision and stationarity obstruction](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md). Every participation then pays centered zero. A row with centered award zero on a blank has only the all-wait Nash equilibrium, as shown for this example in [the punishment-price deadline analysis](CODEX_FERMAT__ONE_RIVAL_SURVIVAL_AT_A_FINITE_DEADLINE.md). Indeed, two or more positive hazards in a nonblank Nash row could repeat indefinitely, giving active owners value zero, passive owners nonnegative value and no profitable stopping date. A single active hazard makes some passive owner strictly prefer to join.

For each length $N\ge1$, consider independent mixed timing strategies on the $N$ dates plus Never, with a virtual centered award $a_i<0$ for every owner on a joint Never. There exists $\eta>0$, independent of $N$, such that for $\|a\|_\infty<\eta$ **every exact Nash equilibrium has all owners wait on all but the last date and mix on the last date**. The last hazards converge uniformly to zero as $\|a\|_\infty\to0$, even for varying lengths and completely different relative rates of decay of the four awards.

First examine a last-date row. Every convergent sequence of its equilibria with $a\to0$ has a Nash limit at zero by continuity, hence tends to blank. All equilibrium hazards are consequently uniformly small. Suppose that some mate donor $j$ had zero hazard. Write $i$ for its mate and $y,z$ for the two crossed rivals' hazards. The owner's wait offer is exactly

$$
-y(1-z)-z(1-y)+b_i yz+a_i(1-y)(1-z),
$$

where $b_i$ is its passive centered reward on the crossed pair. This is strictly negative for small $y,z$: the term $(2+b_i)yz$ is at most $(y+z)/2$ once both hazards are sufficiently small. The owner's quit offer is zero, so it must quit surely. Uniform smallness rules this out. Thus every hazard is positive and strictly below one. All four conditional equilibrium payoffs are exactly zero.

Ordinary Nash need not specify equilibrium play at an unreachable history. To handle this, suppose the first sure date is strictly before the last date. Against a sure quitter each other player's current offers ignore future play. If at least two owners quit surely the same holds for all four. If only one is sure, it can guarantee centered zero conditional on a blank by quitting next date. Its comparison therefore still favors its prescribed quit against a hypothetical zero award on a blank. Conditioning deviations on reaching this positive-probability date gives a nonblank Nash row at zero, a contradiction. Thus the last date is reached and the preceding last-row argument applies. Its zero values now propagate backward, since every earlier live history is reached and blank is the only Nash row at zero. Conversely, preceding a last-date Nash by blank dates gives an exact equilibrium, by the same comparisons. This establishes the claim for every finite Nash, including those with unrestricted off-path prescriptions.

The simultaneous upper punishment prices here are 1 in native units. Lowering all of them strictly, however asymmetrically, cannot produce vanishing joint survival: survival tends to one. Appending literal all-wait after the menu gives native prescribed values tending to zero, while each owner can secure exactly 1 by quitting immediately. This excludes even selection over all such finite equilibria and all horizon lengths. It leaves awards of mixed signs, nonvanishing perturbations, and approximate selection open. The precise next question is whether mixed-sign perturbations select a branch with vanishing joint survival for arbitrary matched higher rewards. The known alternating-crossed-pair construction gives a finite block with a positive initial hazard on restricted rewards, without proving that selection.

The relevant Lean interface inspected was `quittingFiniteMenuPunishmentCompletionProfile` in [FiniteMenuCompletion.lean](../../UniformEquilibrium/Quitting/Punishment/FiniteMenuCompletion.lean). No Lean checks or independent proof review are claimed here.

## Switching to a single private compulsory date

For **every** completion of class 9 the following positive construction produces actual profiles with three owners exactly obedient, with a quantitative test of when the fourth is also approximately obedient. Fix the compelled owner $p$, its unique positive donor $m$, any $K$, and draw $U$ uniformly from dates $1,\ldots,K$ privately for $p$. Give $p$ the actions $1,\ldots,U$ at type $U$. All rivals have dates $1,\ldots,K$ and Never. Take a mixed Bayesian Nash equilibrium of this finite game (equivalently a Nash equilibrium of its finite strategic form). The marginal planned clock laws are independent. Any such law is realizable by the usual conditional stopping hazards on the unique live history. The prescribed profile stops by $K$ even after any unilateral rival deviation, so each rival's obedience is exact in the original terminal game: waiting beyond $K$ has the same offer as Never. After $K$, if reached, give a hostile donor of $p$ a fresh uniform clock on $L$ consecutive dates and let everyone else wait. Native comparison to the own singleton throughout is legitimate for $p$ as well: its rival suffix forces absorption even after $p$ deviates. This suffix caps every response of $p$ at its own singleton plus $2M/L$ for a bound $M$ on absolute centered rewards.

In the rival calendar with $p$ removed, let $V$ be the first rival exit date through $K$, and $S$ its coalition (empty at $V=\infty$). Independently draw $U$. For each ordinary test date $t\le K$ use the feasible type-dependent deviation $\min(t,U)$. Treat a test beyond $K$ as waiting throughout the window and compare it to quitting at $U$. If $U<t$ and $V=U$, a collision at the compulsory date can change the comparison by $2M$, with total probability at most $1/K$ since $U$ is independent of $V$. If $V<U$ the two offers agree. If $V>U$ and $U<t$ the feasible offer is the centered own singleton zero. A later test then earns a positive return only by collecting a positive passive singleton, collecting a passive joint exit, matching at its own test date, or taking the priced suffix. Thus with $D_p$ the full positive regret and $g=G_{pm}>0$,

$$
 D_p\le 2M/K+2M/L+g\Pr(U<V\le K,S=\{m\})
 +M\Pr(U<V\le K,|S|\ge2)
 +M\max_{1\le t\le K}\Pr(U<t,V=t).
$$

The three probabilities are evaluated **after removing the compelled clock**, so the condition allows arbitrary early simultaneous exits. This estimate uses a true Bayesian type-dependent feasible response to bound an unrestricted physical response, without assuming the deviating owner honors a private cutoff. It can be applied after choosing $p,K$ and the constrained equilibrium independently for each table. Vanishing right side along any sequence yields an original fixed uniform payoff by subsequence selection. The bound supplies no reason all three terms should vanish.

For comparison with private deadlines, if $p$ alone is compelled on the *deterministic* date $K$ and all earlier dates remain available to $p$, the first two rival-event terms disappear exactly. Only a test later than $K$ is missing. Comparing that test to quitting at $K$ bounds its gain by $2M/L$ plus the more precise signed premium

$$
 \left[\sum_{T\ne\varnothing}\Pr(V=K,S=T)
       \bigl(Z_p(T)-Z_p(T+p)\bigr)\right]_+.
$$

The gain from a nonempty coalition before $K$ cancels in this comparison. Every rival remains exactly obedient. Hence either some selection is an approximate equilibrium or, for every compelled owner and increasing deadline, the opponents retain a rival terminal atom of uniformly positive mass on coalitions whose participation is worse for that owner. This event need not occur under the prescribed profile. Switching to private cutoffs prices terminal atoms at order $1/K$, but favorable later singleton exits of the mate or a deliberate later collision remain available to the deviator. An argument converting those opportunities into actual obedience, for at least one choice of compelled owner and cutoff distribution, remains missing.

### Reserving physical mass and forcing a crossed owner onto the same date

Assume a uniform positive lower bound $A$ on unrestricted terminal exploitability of the actual profiles (it suffices that this hold on absorbing profiles). Fix an owner $p$ and choose $\eta=A/(8M)$, enlarging $M$ if necessary. With probability $\eta$, a private type of $p$ must choose exactly $K$. Otherwise it may choose any date up to $K$. Rivals have the entire finite menu including Never. Give the physical profile the hostile suffix above, choosing $2M/L<A/4$. Write $d_i(T)=Z_i(T+i)-Z_i(T)$. Rivals are exactly obedient. The difference between any finite offer to $p$ and its prescribed value is at most $2M\eta$, since its flexible type best responds and both type payoffs lie in $[-M,M]$. Consequently an offer after $K$ exceeds quitting at $K$ by at least $A-2M\eta$ in the supremum. On $V=K$ that difference is exactly $-d_p(S)$, on $V<K$ it vanishes, and on $V=\infty$ its conditional gain is at most $2M/L$. Hence

$$
 \sum_{T\ne\varnothing}\Pr(V=K,S=T)(-d_p(T))\ \ge\ A/2.
$$

In particular the adverse coalitions with $d_p(T)<0$ have total rival mass at least $A/(4M)$. The probability that $p$ itself chooses $K$ is at least $\eta$ independently of the rivals. The *prescribed physical probability* of a simultaneous first exit on date $K$ including $p$ and such an adverse coalition is therefore at least $\eta A/(4M)$. This works for every length and every completion under the gap hypothesis. Neither population mixing nor a public signal is used in the physical implementation.

For either matched pair, call its members $p,m$. Choose $p$ with $d_p(\{m\})\ge0$ if possible; otherwise either choice works. If adverse coalitions involving a crossed owner carry at least $A/(8M)$ of rival mass, the preceding reserve gives an adverse physical exit involving $p$ and a crossed owner of mass at least $\eta A/(8M)$, summed over finitely many coalitions. Otherwise $\Pr(V=K,S=\{m\})\ge A/(8M)$ and $d_p(\{m\})<0$. The choice of orientation gives $d_m(\{p\})=-k<0$. The actual final history is reached with positive probability and $p$ is sure to quit there conditional on reach. Since $m$ has positive hazard there, its conditional quit advantage must be nonnegative. Let $Y$ be the conditional probability both crossed rivals wait at this date. The quit advantage of $m$ is at most $-kY+2M(1-Y)$, so $1-Y\ge k/(2M+k)$. Conditional on all earlier rivals waiting, the date-$K$ hazard of $m$ is independent of those two hazards. Thus, in addition to a prescribed physical adverse pair $\{p,m\}$ of mass at least $\eta A/(8M)$, there is a prescribed physical triple-or-larger exit involving both mates and a crossed owner of mass at least

$$
 \frac{\eta A}{8M}\frac{k}{2M+k}.
$$

Both events occur on the same physical date in a single profile. This dichotomy is actually valid for any designated pair as long as the selected owner has a hostile suffix. Matching identifies the exceptional positive singleton in the private-cutoff bound. There is no argument identifying the two profiles corresponding to the two matched pairs.

Staggering two deterministic compulsory slots does not couple the two final-date tests. If the first owner must stop by $K$ and the second by $K+1$, the first constraint makes the later slot unreachable in prescribed play and after every deviation of the second owner. The second owner can realize every relevant offer by stopping by $K+1$, including complete refusal through $K$. If the first owner deviates, reaching the second slot tests only a counterfactual continuation. Reversing the deadlines changes the finite game and does not identify the laws of its entering coalitions. The unresolved requirement is a transfer of obedience across that change of owner, or a continuation which retains enough of the priced terminal coalition to absorb the remaining debt.
