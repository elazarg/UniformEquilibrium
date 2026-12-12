# Four-owner calendars, collision prices and finite order tests in hard W11

For each hard W11 singleton matrix the constructions below give original-table uniform-equilibrium payoffs with 34 independently prescribed higher rewards, or with 31 independently prescribed rewards while requiring all four singleton interval tests to fail. A separate result computes the minimum signed price attainable without collisions when every pair joining receipt is nonnegative. At every finite rank, static mixtures of rival requests pass the erased-recipient test for arbitrary higher rewards. Observation-dependent requests and requests using own ranks introduce distinct constraints. Uniform-equilibrium existence for every completion of a hard W11 matrix remains open.

## Thirty-one independently prescribed higher rewards in hard W11

At each hard W11 singleton magnitude, 31 of the 44 raw higher coalition-recipient rewards can be prescribed independently at arbitrary real values. There is a choice of the remaining thirteen giving a uniform-equilibrium payoff against all behavioral replacements and failing all four singleton interval tests. This is ordinary mathematics. It strengthens the [two-joint construction with twenty-five free coordinates](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#twenty-five-independently-arbitrary-higher-entries-in-the-two-joint-construction). The choice of the thirteen rewards depends on the supplied thirty-one. The arbitrary-completion problem stays open.

Use that construction's labeling, matrix hypotheses and original twenty-five cells. Write a coalition as its increasing string of owner digits. The six additional freely prescribed receipts are those of recipient 0 on 01 and 03, recipient 1 on 01, and recipient 3 on 03, 023 and 123. All six are joining receipts. The original four own levels are arbitrary; for fixed own levels prescribing raw or centered rewards is equivalent.

First use the twenty-five-coordinate theorem, ignoring the six new prescriptions, and fix its finite parameters and a shooting root. This gives an original period with a fully mixed joint date and a second joint date with support exactly 013. Every hazard on each support is strictly between zero and one. Keep both rows, all three aggregate solo phases and all assigned value vectors fixed. Make the six prescribed edits. For each recipient i in 013 reserve its own receipt on 013 and on 0123. These six reserved entries are distinct and were all available in the twenty-five-coordinate construction. Restore the original forced-Quit expectation at cleanup using the 013 receipt: its coefficient there is the product of the two positive hazards of the other active owners. The grand receipt has coefficient zero there because owner 2 is absent. Now restore the original forced-Quit expectation at the full row using the grand receipt, whose coefficient is the product of the three strictly positive rival hazards. This is a triangular linear system with nonzero diagonal, separately in each of the three recipient rows; no size bound on the solution is needed.

All changed entries pay a recipient that quits, so no passive Wait equation changes. Both joint rows have precisely their old assigned payoffs and inequalities. Row 2, including its cleanup guard, is unchanged. The four interval blockers, in donor order, are recipient 2 on 02, recipient 3 on 13, recipient 3 on 23 and recipient 1 on 13. In the baseline construction the first is positive, the next two equal the negatives of strictly negative singleton receipts, and the last is zero above a strictly negative singleton receipt. None of these four cells was changed. On a refined solo slot the mover is indifferent, the silent players' Wait values are nonnegative, and the greatest immediate gain at a forced deadline is bounded by the largest modified joining magnitude times the hazard mesh. Every replacement faces a rival with positive aggregate hazard in every period. Hence the terminal regrets tend to zero as the mesh decreases, and the fixed seam target plus the own levels is a uniform-equilibrium payoff at signed levels by geometric rival absorption for each refinement. All thirty-one original prescriptions stay fixed even when refining the calendar.

For comparison, the [continuous singleton path theorem](../exports/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md) assumes nonnegative continuation coordinates. The theorem above uses actual multiactive dates. The original positive-gap escape selection in [the escape theorem](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md) has a positively reached joint atom. A restriction on alternating owners on a window containing only solo dates does not exclude that source. The semantic declaration inspected was `quittingUniformEquilibriumPayoffConjecture` in [the conjecture module](../../UniformEquilibrium/Quitting/Conjecture/Basic.lean). No Lean check was run.

An outstanding question is whether exact offer interpolation can be combined with a choice of joint hazards to cover arbitrary assignments to the thirteen remaining coordinates.

## An exact four-solo calendar at every hard W11 magnitude with all four singleton tests failing

Use the singleton matrix
$$
G=\begin{pmatrix}0&-a&b&-c\\d&0&e&-f\\-g&h&0&-i\\j&-k&-l&0\end{pmatrix}
$$
with every letter strictly positive and $G^{-1}e_2>0$. The following inequalities on the twelve directed pair joining receipts define a nonempty open set for each such matrix. Every table in this set admits an exact four-date periodic terminal equilibrium in the original game. All thirty-two other native higher receipts and every original signed own level are arbitrary. All four sole-quitter intervals fail. In particular failure of all the intervals, at any one hard singleton matrix, cannot force a joint exit on original equilibria across all completions.

Use order 0,1,3,2. In that order let the unnormalized first-exit masses in one period be (1,x,y,z) and multiply them all by (r) on each successive period. For an owner to be indifferent at all of its active dates, its expected centered passive receipts strictly between successive own dates must sum to zero. These are precisely
$$
 -ax-cy+bz=0, \qquad -fy+ez+rd=0, \qquad
 -lz+r(j-kx)=0, \qquad -g+hx-iy=0 .
$$
This uses unconditional first-exit masses. The conditional continuation at an active date is the sum of the centered receipts from that date onward divided by the remaining total mass. Its numerator is a geometric sum of copies of zero by these equations and the hollow diagonal. Both the assigned payoff and its Wait value at that date are zero.

Here is a producer for the physical masses. Set (u=ag/(bh), v=(ai+ch)/(bh)). Normalize the strictly positive vector (G^{-1}e_2) by its coordinate 0, writing its coordinates in calendar order as $(1,x_*,y_*,z_*)$. Its equations give
$$
 hx_*>g+iy_*, \quad bz_*=ax_*+cy_*, \quad fy_*=d+ez_*, \quad j=kx_*+lz_* .
$$
Thus $z_*>u+vy_*$, so $(f-ev)y_*>d+eu>0$. For $0\le r\le1$ take
$$
 y=(rd+eu)/(f-ev), \qquad x=(g+iy)/h, \qquad z=u+vy.
$$
All three are positive. At (r=1) each is strictly smaller than its starred counterpart, by the displayed strict comparisons. Consequently (F(r)=r(j-kx)-lz) is negative at zero and positive at one. A root in ((0,1)) supplies all four contact equations. The construction needs only an intermediate value argument for a polynomial of degree at most two.

To implement the masses, divide each scheduled mass by the sum of the masses from its slot onward, including its own. These proper hazards realize the normalized first-exit masses and are periodic. Write (w^j) for the actual conditional centered payoff at the start of phase (j), and (p_j) for its hazard. The quiet inequality for recipient $i\ne j$ is $p_j J_{ij}\le w^j_i$. For each cyclic predecessor (i) of (j), the conditional value (w^j_i) is zero: phase (i) had centered payoff zero and its own quitting receipt zero, with strictly positive survival to (j). All four (G_{ij}) on these predecessor edges are strictly negative. Select
$$
     G_{ij}<J_{ij}<0
$$
on those four edges. On the remaining eight edges select any (J_{ij}<w_i^j/p_j). Every interval for a donor (j) is then empty, since even at hazard one the predecessor's offer exceeds (G_{ij}), and moving toward hazard zero only raises it. The entire open rectangle satisfies the quiet guards. The active offers and assigned continuations coincide. All comparisons are against entire behavioral deviations by the Bellman recursion: against every player, rival survival over a period is bounded by a common constant strictly less than one. Iterating the inequalities through finitely many periods and then passing to the limit controls even literal Never. Thus adding back the signed own level preserves terminal incentives, and geometric rival absorption bounds the expected unabsorbed fraction of any sufficiently long finite horizon uniformly over responses.

This producer uses material solo dates and allows negative quiet continuation values. For example, at phase 1 owner 3's next prescribed date is phase 3, where it has zero, so its value at phase 1 is strictly negative from (G_{31}<0). The continuous path theorem requiring nonnegative centered continuation values at every cut does not supply this profile. The proof gives a sufficient original-payoff test and an obstruction to inferring joint exits from all four failed intervals. It does not classify all calendars with vanishing tie probabilities. The positively reached joint exits of the escape source remain compatible with the four-solo construction on other tables.

## When the joining signs force the order, a finite test for every exact solo equilibrium

Fix the same hard matrix, and assume all four singleton intervals are empty. Use the directed graph with edge $i\to j$ precisely when $i\ne j$ and $J_{ij}\le0$. Assume that every infinite walk with no immediate reversal eventually repeats the order $0,1,3,2$. This is a finite graph condition: form states from directed edges, allowing transition $(a,b)\to(b,c)$ when $c\ne a$, and check its reachable directed cycles and their connections. For example take exactly the four cycle edges and the two extra edges $3\to1$ and $2\to3$. From $1\to3$ the next edge has to be $3\to2$, then $2\to0$, then $0\to1$. The two extra edges cannot be used on an infinite tail. This graph occurs on a nonempty open subset of the construction above: its four predecessor fees are strictly negative, the two extra fees can be negative, and all other quiet guards have strictly positive upper bounds. In fact the middle owner's unnormalized values in order of the four phases are $j-kx=lz/r$, $hx-iy=g$, $bz-cy=ax$ and $ez+rd=fy$. For the two successors on the missing edges the next-owner singleton coefficients $d,b$ are positive.

Under these hypotheses the following test decides whether the original table admits an **exact terminal equilibrium** on a literal finite or countably infinite discrete calendar with no first-exit ties and almost-sure joint absorption. There is no assumption that the calendar is periodic, or that the number of slots for a run is bounded. Acceptance supplies a periodic absorbing equilibrium and hence a fixed signed uniform-equilibrium payoff. Rejection does not exclude equilibria approximated by increasingly many slots, or equilibria using simultaneous exits.

Delete all empty dates on the reached part of a given exact calendar. At any positive-reach date precisely one owner has positive hazard. A sure slot yields a singleton interval at hazard one by the immediate comparisons of the other players. Every remaining positive hazard is thus proper, and its owner is indifferent between its two actions by the unrestricted conditional comparison. The actual native value at that date and its successor is zero for that owner, since the Quit receipt is zero. The signed shift cancels in these comparisons since the prescribed suffix absorbs almost surely even after conditioning on one supported Wait. A last infinite run would have singleton conditional law and therefore satisfy that owner's interval at the opening rate of the run. A finite calendar of proper hazards cannot absorb almost surely. There are consequently infinitely many finite runs. At every switch from $i$ to $j$, owner $i$ has zero centered value on the first $j$ slot, so $J_{ij}\le0$ by immediate Quit. A run $i,j,i$ is impossible since $i$ has zero native value at both boundaries of the $j$ run but receives $G_{ij}\ne0$ on its positive mass. The graph forces the claimed eventual order.

Write $O_n,X_n,Y_n,Z_n$ for the unconditional first-exit masses of the $n$th four successive runs of this tail. At the start of an owner's run its unnormalized payoff is zero and the same is true at its next run, so summing between the two gives the four linear equations from the previous section with next-period masses left unspecified. In particular
\[
 Y_n=(dO_{n+1}+euO_n)/(f-ev),\quad
 X_n=(gO_n+iY_n)/h,\quad Z_n=uO_n+vY_n .
\]
Write $X_n=A O_n+B O_{n+1}$ and $Z_n=C O_n+D O_{n+1}$, whose four coefficients are strictly positive. The remaining equation gives
\[
 kB O_{n+2}-(j-kA-lD)O_{n+1}+lC O_n=0.
\]
Its characteristic polynomial is the negative of $F$ above. It is positive at zero, negative at one, and positive for large arguments, so its two distinct roots lie in $(0,1)$ and $(1,\infty)$. Summability of first-exit masses kills the expanding solution. Up to its one common scale, every such tail has exactly the geometric run masses already computed. This rigidity includes nonperiodic individual slot hazards.

It remains to decide the subdivisions of each of those four runs. Use unnormalized mass units at one chosen period. Let $T>0$ be the run mass, $x$ its still unspent mass, and $\Delta$ the mass of its next slot, with $0<\Delta\le x$. At every slot the quiet test is $J_{ij}\Delta\le W_i(x)$, where $W_i(x)$ is the sum of the remaining centered receipts including the remaining run. Indeed both the physical hazard and the actual payoff divide by the same remaining total mass. The cyclic predecessor begins at zero and has $G_{ij}<0$, so its value is $-G_{ij}(T-x)\ge0$ and its nonpositive joining fee is harmless. The cyclic successor has $W_i(x)=G_{ij}x$. A finite run has one final slot with $\Delta=x$, requiring $J_{ij}\le G_{ij}$. Reject if this fails. If $G_{ij}>0$ this condition is sufficient for that owner at every slot and set $\kappa=0$. If $G_{ij}<0$, impose $\Delta\ge\kappa x$ where $\kappa=G_{ij}/J_{ij}\in(0,1]$.

The remaining quiet owner has joining fee $J$ and value $a_0+b_0x$ for known $a_0,b_0$. Its guard completes the decision as follows.

* For $J\le0$, require $JT\le a_0+b_0T$. This is necessary at the initial slot since $\Delta\le T$, and one full slot suffices.
* For $J>0$ and $a_0\le0$, require the same full-slot guard. At the last slot the ratio $a_0/x+b_0$ must be at least $J$, and never exceeds its initial value. Again one slot suffices.
* For $J>0$ and $a_0>0$, require $a_0+b_0T>0$ and $\kappa JT\le a_0+b_0T$. These are necessary at the initial positive slot. If the full slot already passes, take it. Otherwise choose $\theta=(a_0/T+b_0)/J$ in $(0,1)$. Use slots $\Delta=\theta x$ until a full last slot passes. The ratio $a_0/x+b_0$ increases to infinity as $x$ shrinks to zero, so this takes finitely many steps; $\theta\ge\kappa$ ensures the successor's guard.

If all four run tests pass, perform the tested subdivisions and repeat. Subdivision leaves the active owner's zero contacts and the geometric aggregate first-exit masses unchanged. The full original incentive and horizon checks are those of the preceding section. There is no inference from failure of this test to a positive regret lower bound on approximate calendars. In particular an approximately broken contact after a slot of vanishing hazard need not impose the directed graph edge used in the necessity proof.

## Every hard magnitude also separates exact and approximate tie-free play

Use exactly the six-edge graph above. On phases 0,1,3 keep the strict inequalities from the four-solo construction; on all four predecessor edges keep $G_{ij}<J_{ij}<0$. Keep $J_{12}>0$ arbitrary and now require $J_{02}>b=G_{02}$. These prescriptions are compatible and strict. The other thirty-two raw higher entries and signed own levels are unrestricted.

There is no absorbing exact terminal equilibrium with tie-free first exit on the literal calendar. In the forced eventual order, at the final positive slot of any 2 run the next 0 mover's continuation is zero. For its hazard $p>0$ the assigned native value for player 0 is $pb$, while immediate Quit pays $pJ_{02}>pb$. This contradiction uses the selected original dates.

Nevertheless the original game has a uniform-equilibrium payoff via tie-free profiles. Use the same periodic geometric masses and keep the three slots of owners 0,1,3. During the 2 run write $x$ for its remaining mass in the first period starting at $(1,x_1,y,z)$, with $0\le x\le z$. The three quiet owners' unnormalized values are $bx$ for 0, $rd+ex$ for 1 and $l(z-x)$ for 3. They are nonnegative everywhere. Divide that phase into arbitrarily small hazards retaining its total survival. At a forced deadline in this phase the excess of Quit over the assigned value is at most the largest absolute joining receipt times the mesh. Wait obeys its exact recursion everywhere. This gives the same fixed target and the complete signed horizon transfer of the preceding proofs. All four singleton intervals still fail. This example rules out replacing the limiting-calendar question by existence of an exact original tie-free profile on this whole open family.

## Thirty-four freely assigned cells including every reward for joining one rival

At every hard W11 magnitude and every signed own level, prescribe any 34 of the specific raw higher cells obtained by leaving just the following ten cells to the construction. Rows 2 and 3 each reserve the passive receipt on 01. Rows 0,1,3 each reserve the joining receipt on 013 and on 0123. Row 2 reserves its joining receipts on 123 and 012. Every other entry is arbitrary independently, in particular every one of the twelve pair joining receipts. There exists a choice of those ten reserved receipts giving the original uniform-equilibrium payoff. The interval tests depend only on the prescribed pair joining receipts and the singleton matrix. Thus the conclusion applies on the whole pair-fee domain conditional on selecting the other reserved entries, including whenever all twelve are strictly positive and every interval fails.

In the 25-cell construction begin with the fourteen given passive receipts at their final values. Choose placeholder participating receipts as needed by that construction. The full row at its limiting shooting graph has $q_0=v$ and $q_3=\gamma v/[1-(1-\gamma)v]$. Thus the ratio of the odds of 3 to the odds of 0 is $\gamma$. At cleanup it is
\[
 \frac{d(1-v)}{f-(E_1+d)v}.
\]
This second expression has a strictly positive minimum on the full compact range of possible $v$, including zero by continuous extension. Indeed $v<1/2$ and $q_3=dv/(f-E_1v)<1/2$, with the latter identity having a positive denominator. In the preceding construction choose $\gamma$ smaller than half this minimum. After fixing the compact positive seed interval the odds ratios are continuous functions of the proper hazards, so the separation survives first large finite $M$ and then large finite $N$. Fix a shooting root and both physical rows at those final parameters.

Make every prescribed participating receipt take its final raw value. Fit the two original Quit offers in each of rows 0,1,3 using its reserved 013 and grand joining receipts as in the 31-cell proof. For row 2 the coefficients of the two reserved joining receipts, in order 123 and 012, at either date are
\[
 (1-q_0)q_1q_3,\qquad q_0q_1(1-q_3).
\]
Their ratio is the odds of 3 divided by the odds of 0. All coefficients are strictly positive and the ratios differ, so the exact two-by-two system restores the full-row and cleanup offers at once. This keeps row 2's original strict cleanup guard. Every joining receipt is fixed once before any solo subdivision. Passive receipts stay unchanged, the same fixed seam works, and the solo refinement and signed uniform estimates are unaffected. Only the ten named cells have been chosen by the producer.

For strictly positive pair joining fees this reaches a regime with genuine compulsory collisions as soon as some original own level is positive. To see the obstruction independently, a vanishing-regret, vanishing-collision sequence then has vanishing joint Never. The order-by-mass compactness argument in [the solo tests](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md) gives an absolutely continuous primitive $W=\int_t^1 Gx$, with $x_i W_i=0$. It is also nonnegative: the forced-Quit offer on every row can be negative only on the event of at least two rival quits, since all raw native pair joining receipts are positive and the own singleton receipt is zero. The reached negative part of each starting payoff is consequently bounded by its original regret, signed-to-native error and a constant times total collision mass. The same estimate at both physical slot endpoints, with linear interpolation between them, passes to the primitive limit. The [four-player singleton-path theorem](../exports/ALL_FOUR_PLAYER_SINGLETON_PATHS_HAVE_A_FINITE_TEST.md) excludes this primitive. There is no homogeneous complementary simplex vector: pure columns have negatives, two-active minors are nonsingular, every three-owner row restriction has a row with two comparisons of the same strict sign, and the full matrix is invertible. Nor does the directed graph of legal switches contain a cycle; its edges are $2\to0$, $0\to1$ and $0\to3$ under the convention $p\to j$ when $G_{jp}>0>G_{pj}$. Thus any sufficiently accurate original equilibrium has a fixed positive lower bound on collision probability for that table. This argument does not require or assert that the constructed ten entries were independently prescribed.

## An actual signed minimum at 4568 cannot concentrate its activity on dates with material owner 3

Consider the determinant-4568 singleton matrix displayed in [the additive-passive obstruction](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#a-different-positive-joining-regime-rules-out-every-exact-equilibrium). All passive higher receipts are additive. All 28 participating higher receipts are strictly positive and bounded by $\tau$. Thus the native passive numerator is $P_i=(Gq)_i$, the immediate finite Quit offer satisfies $0\le Q_i\le\tau T$, and $T=\sum q_i$. The proof also works with nonnegative fees.

Suppose this table has positive infimum of total native regret over absorbing profiles. Use the [signed minimum theorem](../exports/PRESCRIBED_SIGNS_AND_NATIVE_LIMITS_OF_FOUR_PLAYER_ESCAPE.md) with sole loser 2. Take any physical sequence representing such a minimizing native tuple. For winners $i=0,1,3$ its full regrets tend to zero. Joint Never tends to zero since some winner's limiting Never mass is zero. For every owner its native finite-deadline loss
\[
 F_i=\sum_{t<\infty}\Pr(T_i=t)\,[B_i-E_i(t)]
     =(B_i-U_i)-n_i(B_i-e_i)
\]
tends to zero, where $E_i(t)$ is its actual root offer for deadline $t$, $e_i$ its root literal Never offer, $B_i$ its full best-response cap and $n_i$ its own Never mass. For the debtor this follows from the *equality* in the signed-minimum theorem, irrespective of its positive native debt. No zero debtor regret or individually finite debtor is assumed.

At each physical date of reach $s$ weight its hazard vector by $sT/N$, with $N=\sum sT$, omitting blanks. One has $1-o(1)\le N\le4$ by comparison with first-exit probability. Record $(T,p)$ with $p=q/T$ in the four-player simplex, and take any limiting probability measure $\mu$ on this compact set. Then, for constants $c,\tau_0>0$ depending only on the singleton matrix, if $\tau\le\tau_0$,
\[
                    \mu\{T p_3=0\}\ \ge c .
\]
On the part of this set with $T>0$ only one of 0,1,2 can have positive limiting hazard. In original physical terms, for each fixed $\delta>0$ the limiting lower bound on the fraction of total weighted hazard at dates with $q_3<\delta$ is at least $c$. Since $T$ is at most four times the conditional probability of any exit, this also bounds the actual first-exit probability on these dates below by $c/4$ in the limit. Arbitrarily small hazards may include owner 3. The result permits material joint dates elsewhere and does not prove a positive gap exists or give an equilibrium.

**Local finite and winner comparisons.** At a reached date, delaying one's assigned deadline to the very next date instead yields at least $P_i$, since forced finite Quit offers are nonnegative. A better conditional finite deadline after this date can replace just the private sample currently assigned to it. Comparing with $B_i$ at the root gives
\[
      \sum s q_i(P_i-Q_i)_+\le F_i.
\]
In particular at any limiting date with $s>0,q_i>0$ one has $P_i\le Q_i\le\tau T$. The same holds $\mu$-almost everywhere on $Tp_i>0$: one may include $s$ as an additional compact coordinate since all dates with $s<a$ have total weight at most $4a/N$. For winners the conditional native regret is bounded by root regret divided by $s$. If $V_i^+$ is the assigned native continuation, bounded by a common reward bound, conditional immediate Quit therefore gives in the limit
\[
        (1-q_i)(P_i+H_i V_i^+-Q_i)\ge0,
        \qquad H_i=\prod_{j\ne i}(1-q_j).
\]
These local inequalities can be obtained on a joint compact subsequence including $s,V^+$, and then projected. The winner root payoffs have nonnegative limit since finite immediate Quit is nonnegative.

**Uniform properness where 3 acts.** Throughout the good set $D=\{Tp_3>0\}$ all four hazards are at most $1-\gamma$ for some fixed $\gamma>0$ and all sufficiently small $\tau$. Otherwise pass to a sequence of feasible local data on $D$ with $\tau\to0$ and a sure limiting owner, writing limiting hazards $(x,y,z,v)$. Along the sequence 3 is active, so $P_3=14x-3y-4z\le0$ at its limit, even if $v=0$ there. Hence $x\le1/2$. Winner 0 has a sure rival and is proper or absent; its Wait comparison gives $P_0\ge0$, hence $y\le3/4$. Similarly $P_1\ge0$ implies $v\le13/20$. Only $z=1$ can be sure. Winner 3's Wait comparison now forces $P_3=0$, whence $x>0$. The active upper in row 0 then gives $P_0=0$ and hence $y>0$. Both winner residuals $P_0,P_1$ vanish. Since $z=1$ makes 2 active, its *finite-deadline* upper gives $P_2\le0$. But $q=P_2G^{-1}e_2$ cannot have $z=1$ under the strictly positive inverse column. This excludes that compact limit and proves uniform properness on $D$. No Wait lower comparison for debtor 2 was used.

**Weighted residuals.** Write $E=\mu(D^c)$, $g_i=(Gp)_i$, and $A_i=\mu(D\cap\{p_i=0\})$, so $A_3=0$. The payoff decomposition by prescribed action gives for each winner
\[
 0\le\int(1-q_i)g_i\,d\mu+\tau .
\]
Indeed at each physical profile the exact identity divides $U_i$ by $N$ and adds the term $\int q_i Q_i/T$, between zero and $\tau$. On $D$ with $p_i>0$ one has $g_i\le\tau$, while all $|g_i|$ are uniformly bounded. Consequently for each winner
\[
 \int_D |g_i|\,d\mu\le C(\tau+E+A_i),\qquad
 \int_{D,\,p_i=0}g_i\,d\mu\ge-C(\tau+E).
\]
For the first inequality bound the positive part of $(1-q_i)g_i$ on active, absent and exceptional sets, infer the negative-part bound from the payoff estimate, then use $1-q_i\ge\gamma$ on $D$. For the second inequality bound the complement's *positive* contribution, using $q_i=0$ on the indicated set.

For completeness write $(X,Y,Z,V)=p$ on $D$. The first inequality in row 3 gives $\int_D|14X-3Y-4Z|=O(\tau+E)$. On $D\cap\{Y=0\}$ we therefore have $X=4Z/14$ up to that integrated absolute error. On the portion where also $X=0$, the integrated $Z$ is itself $O(\tau+E)$. On the remaining portion active 0 gives $6Z-2V\le\tau$. Summing over $D\cap\{Y=0\}$,
\[
 6\int Z\le 2\int V+O(\tau+E),\qquad
 10\int V\le (2+36/14)\int Z+O(\tau+E).
\]
The latter uses the second winner estimate for $i=1$. The strict coefficient gap bounds the integrals of $Z,V,X$, so $A_1=O(\tau+E)$ by the unit sum. Now $\int_D|g_1|=O(\tau+E)$. On $D\cap\{X=0\}$, $g_3=-3Y-4Z$ controls $Y,Z$, and $g_1=2Z-10V$ controls $V$, giving $A_0=O(\tau+E)$. Thus the absolute residuals of all three winners have integrals $O(\tau+E)$ on $D$. On $D\cap\{Z=0\}$ the equations for these same three residuals involve only $(X,Y,V)$ with nonsingular coefficient block $G_{013,013}$, so $A_2=O(\tau+E)$ too.

For debtor 2 there is no lower bound on its native payoff here. Its active upper nevertheless gives $\int g_2\,d\mu\le C(\tau+E)$, using $A_2=O(\tau+E)$. Put $\pi=\int p\,d\mu$, a simplex vector. The winner components of $G\pi$ have absolute value $O(\tau+E)$. It follows that
\[
 1=\mathbf1^\top\pi
   =(\mathbf1^\top G^{-1}e_2)(G\pi)_2+O(\tau+E)
   \le C'(\tau+E)
\]
because the displayed inverse-column sum is strictly positive. Choosing $\tau_0$ small gives $E\ge c>0$ uniformly.

Finally, at $T>0,p_3=0$, any nonsingleton active set inside 012 contains an active owner whose other active singleton donors are all strictly positive for it: on 01 use 1, on 02 use 0, on 12 and on 012 use 1. The local bound here is in fact $P_i\le Q_i\le\tau\sum_{j\ne i}q_j$. It contradicts that active owner's strictly positive singleton margin for small $\tau$. This proves the claimed restriction on the exceptional part of the unedited law.

## The exact collision-free price and a strictly cheaper original signed source

Use the W11 letter matrix above, with the loser fixed to 2 and its price coefficient one. Suppose all twelve pair joining receipts are nonnegative. No other receipt is restricted in the collision-free price theorem. Among feasible minimizing-price tuples as defined in the [signed source theorem](../exports/PRESCRIBED_SIGNS_AND_NATIVE_LIMITS_OF_FOUR_PLAYER_ESCAPE.md), with the additional requirement that their realizing physical sequence has collision probability tending to zero, the least price is exactly
\[
                         \rho_0=\frac{g l}{j+l}.
\]
Here “feasible” means the constraints defining the price minimization, before taking its minimum. There is an explicit strict upper bound below $\rho_0$ for the unrestricted price under the additional original-reward conditions
\[
   g>i,\quad J_{23}>0,\quad J_{32}>0,\quad
   J_{02}<b,\quad J_{12}<\min(d,e).
\]
The other 32 higher receipts are arbitrary independently, with no additivity requirement. Thus on any such table having a positive absorbing-regret gap, every *true* one-debtor-2 signed minimum has a fixed positive lower bound on first-exit collision probability. It can never be an all-singleton source, even with paid Never, arbitrarily many material solo slots and diffuse limits. At the determinant-4568 matrix the conclusions apply to all sufficiently small positive pair fees. These are restrictions on actual minimizers; existence of uniform equilibrium on the full stated region remains open.

**Recovering the paid endpoint from actual profiles.** In any approximating sequence use the notation $F_i,n_i,B_i,e_i$ of the preceding section and set $k_i=n_i(B_i-e_i)$. The feasibility constraints imply $F_i\to0$ for all four owners, $k_i\to0$ on winners and $\lim k_2=k\le\rho$ along a subsequence. Joint Never tends to zero. If a finite deadline earns its original $E_i(t)$ and Never is paid the additional $B_i-e_i$, every private sample earns at most $B_i$ and total expected shortfall is exactly $F_i$. At a reached date let $S_i$ be own survival up to this date, $s$ joint survival, $V_i$ the prescribed conditional native value and $Q_i$ the forced-Quit offer. Compare the mean augmented root offer conditional on own survival with the root offer $E_i(t)$ of quitting at this date. The two native offers have the same contribution from strictly earlier rival exits, which are independent of the owner's future draw. Multiplying their difference by $S_i$ therefore gives $s(V_i-Q_i)+k_i$. Since the conditional shortfall from $B_i$ is at most $F_i/S_i$, we have
\[
  -F_i\le s(V_i-Q_i)+k_i\le S_i(B_i-E_i(t)).
\]
This step uses the original private Never marginal and does not put a constant private subsidy on every arrival at a new date.

If total collision probability $C$ tends to zero, the negative part of $sQ_i$ is at most $MC$, since the only possibly negative forced-Quit receipts require at least two rival quits (a first-exit collision whether or not $i$ acts). Thus $sV_i+k_i\ge-o(1)$ at every cut. For $x_i$ the row probability of singleton $i$ the same display gives
\[
           \sum_t s x_i\,|sV_i+k_i|\le 2F_i+O(M C).
\]
Indeed $\sum S_i q_i(B_i-E_i(t))=F_i$, $x_i\le q_i$, and $|Q_i|\le M\sum_{j\ne i}q_j$; the sum of the reached pair hazard products is bounded by six times $C$.

Parametrize the ordered dates by intervals of unconditional singleton first-exit mass, subdividing each date homogeneously with direction $(x_i)/\sum x_i$. Fill the remaining mass $C+\Pr(\mathrm{Never})$ arbitrarily. The primitives of these probability-valued controls have a uniformly convergent subsequence. For its limit $x(t)$ put
\[
              W(t)=k e_2+\int_t^1 Gx(u)\,du .
\]
At the physical endpoints its approximating primitives differ from $sV+k$ by $O(M(C+\Pr(\mathrm{Never})))$, using the actual prescribed future exit law. Linear interpolation and the lower bounds show $W\ge0$. The integrated estimate implies $x_iW_i=0$ almost everywhere: within a date the error in the $i$th unnormalized value from interpolation is at most $Ms\sum_{j\ne i}x_j$, costing $O(M C)$ after weighting by the singleton-$i$ lengths. Convergence against the continuous limit $W_i$ follows from convergence of the primitives, as in [the original singleton mass parametrization](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md).

If $k=0$ no such path exists at a hard W11 matrix, by the no-path argument in the 34-cell section. For $k>0$ run backward from $W(1)=k e_2$, so the derivative in consumed mass units is $Gx$. While coordinate 2 is positive, it cannot act; coordinate 0 starts at zero and has derivative $-a x_1-c x_3\le0$, forcing 1 and 3 absent. Only 0 can move until mass $k/g$ has been consumed or the path ends. At that boundary coordinates 1 and 3 are strictly positive and coordinates 0 and 2 are zero. As long as 1 and 3 stay positive, coordinate 2 has derivative $-g x_0\le0$ and forces 0 absent. Only 2 can move until 3 vanishes, after additional mass $jk/(gl)$, or the path ends. If it reaches this new boundary, coordinates 0 and 1 are strictly positive and coordinates 2 and 3 are both zero. With only 2 and 3 available each coordinate decreases under the other's action; there is no continuation. The unit total length therefore proves $k\ge \rho_0$.

For attainment use a chronological solo-2 block of total quit probability $j/(j+l)$ followed by a surely absorbing solo-0 tail. Split the 2 block finely and give 0 an arbitrarily small geometric hazard. The three winning recipients' native payoffs are nonnegative at all stages; 0 is indifferent at its own tail, and the prescribed comparison excess at any one finite deadline is at most the mesh times the largest pair receipt. Native 2 earns zero if it stops and $-g$ otherwise; its best finite offer tends to zero by the diffuse 0 tail and its Never offer equals $-g$. Thus its debt and $n_2(B_2-e_2)$ tend to $gl/(j+l)$. At least one winner is individually finite. No collision occurs.

**A cheaper feasible price from original pair-23 dates.** Use the same infinite solo-0 tail with sufficiently small hazard. Its native prescribed vector is $(0,d,-g,j)$. For the purpose of computing four candidate upper bounds for finite deadlines in a *preceding* prefix, replace only the input continuation of 2 by $\delta>0$. This is an upper bound on its true tail cap when the geometric hazard times $\max(0,J_{20})$ is at most $\delta$; its native prescribed tail is still $-g$ throughout the calculation. The other three tail entries equal their actual caps for a sufficiently small hazard.

Work backwards adding pair-23 dates. If the current inputs of 2 and 3 are $B,C>0$, choose
\[
 q_3=\frac{B}{i+J_{23}+B},\qquad
 q_2=\frac{C}{l+J_{32}+C}.
\]
The two mixed comparisons are exact and their outputs are $B'=J_{23}q_3$ and $C'=J_{32}q_2$. Starting at $(B,C)=(\delta,j)$, both decrease geometrically to zero. The identities $1-q_2=(l+C')/(l+C)$ and $1-q_3=(i+B')/(i+B)$ give the two marginal survival products over the backward sequence as $n_*=l/(l+j)$ and $h_*=i/(i+\delta)$, respectively.

At $\delta=0$ this same sequence has all $q_3=0$. Quiet 0 has incoming zero and receives $b>0$ on every exit by 2. Its value at and after the first backward update is at least $bq_2^{(1)}$, with $q_2^{(1)}=j/(l+J_{32}+j)>0$ the largest of the 2 hazards. Its immediate offers never exceed $J_{02}q_2^{(1)}$, strictly smaller. Quiet 1's values stay at least $\min(d,e)>J_{12}$, which bounds its immediate offers. These two margins survive for every sufficiently small fixed $\delta>0$ even with arbitrary finite other entries. Indeed the entire $q_2$ sequence is unchanged, and the probability some added 3 draw alters any truncated backward prefix is at most $\sum q_3\le\log(1+\delta/i)$. The change in either quiet prescribed value or any forced-Quit offer is uniformly $O(M\log(1+\delta/i))$. This verifies every quiet comparison on every finite truncation.

For each truncation put these dates in physical order followed by the actual solo-0 tail. Winners are exactly obedient. The finite upper recursion bounds all 2 deadlines, including its actual Never reply by the same tail upper comparison. Quitting at the first physical date attains the computed upper, so its actual cap tends to zero. Its native prescribed payoff differs from that computed upper by precisely the joint survival through the entire prefix times $-g-\delta$. Its actual native Never offer tends to $-i(1-h_*)-g h_*=-(g+\delta)h_*$. Thus in the limiting physical tuple
\[
  d_2=n_2(B_2-e_2)=n_* h_*(g+\delta)
   =\frac{l}{l+j}\frac{i(g+\delta)}{i+\delta}<\rho_0 ,
\]
where the strict inequality is $g>i$. Each of the original reward entries is fixed while the number of pair dates tends to infinity. This gives the announced cheaper feasible point without assigning the fictitious tail payoff $\delta$ to the actual play. Compactness and the collision-free lower bound then exclude vanishing collision probability on all true single-loser minima. The standard material-date estimate of [the solo tests](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md) also gives a single physical date of positive unconditional collision probability along each such source.

## All static mixtures of rival ranks pass the erased-recipient test at every rank

Take any hard W11 matrix and erase recipient $h=2$. Let $z>0$ sum to one and satisfy $G_{-h}z=0$, as supplied by its positive inverse column. Use $u=(z_j)_{j\ne h}$ in the foreign-singleton coordinates and zero in all eleven nonsingleton coordinates. At every rank $N$, for **every fixed nonnegative weighted mixture** of named training labels of owners 0,1,3 and Never or Late in row $h$, the three-row prior polytope $P_N$ has an element whose weighted $h$ displacement lies on $\{-s u:s\ge0\}$. “Fixed” means that the weight on a particular donor and its within-donor index, or on Never or Late, is independent of the observed joint training order. The other three recipients retain **all** tests conditional on every training observation for their given full payoff rows. The constructed prior may depend on the single mixture being tested. No higher reward is restricted. This is a partial result for [the one-recipient polar test](../revisit/FINITE_ORDER_TESTS_NEAR_A_POSITIVE_SINGLETON_KERNEL.md#which-positive-kernel-centers-are-left); adaptive weights in the erased row are unrestricted in that equivalence.

Normalize the total test weight to one (zero total needs no proof). Write $R=j/l$, $\alpha=(1-z_h)/z_0>1$. The retained row 3 gives $Rz_0=z_h+(k/l)z_1>z_h$. For each named rank of 0 choose a nominal quantile strictly inside its rank bin, in increasing order. Let $U$ be a random variable that takes this quantile for a request to 0 and equals 1 for every other request. Thus $0<U\le1$, and $D(t)=\Pr(U>t)$ is a decreasing function on $[0,1)$. Randomness here merely represents the weights of the static mixture.

Use a chronological solo-2 prefix with total quit probability $p$, then a solo-0 block of conditional quit probability $q$, then the independent exponential race with rates $z$. The two solo blocks each use continuous atomless clocks on a separate interval. The validation clocks on subsequent intervals use independent conditional continuation laws. All four individual clocks are finite when $q<1$. In the final race the conditional prescribed native payoffs, every finite deadline and Never are zero on each retained row. Owner 0 receives zero on every one of its own solo deadlines and in the race. It values earlier 2 exits positively. Owner 1 values both preceding singleton types positively. Owner 3 values the early 2 exits at $-l$ and later 0 exits at $j$. Before the end of the 2 interval a deadline obtains at most zero for owner 3; on the 0 interval its expected payoff increases up to its prescribed value. Hence all three are fully obedient whenever
\[
                    (1-p)j q-lp\ge0 .
\]
In particular every conditional *training* comparison for these rows holds on the ensuing prior, including training observations reporting labels inside a solo block.

For clarity, choose all training quantiles deterministically inside their specified bins across all four owners, and map them through their calendar marginals. Draw the validation grids using independent systematic shifts, independently of the fixed training observations. A uniformly sampled validation label then has the stipulated physical atomless marginal, independently across players. At each cut both counts are the floor or ceiling of $N$ times that marginal probability, hence differ by at most one (at a quantile-bin boundary the systematic count is exact). The order of all training labels, including all ties, is what is observed; neither validation shifts nor sampled deadlines are observed. This defines a probability on the finite all-four-finite weak-order alphabet even though continuous clocks were used to specify it. Prescribed and tested outcomes almost surely have no ties. The observation may differ between parameter values; the present theorem keeps the same weights on each *named label* across those changes.

Against a fixed response of the erased owner, the early-0 incidence has weighted mean $m(q)=\mathbb E[\min(U,q)]$: for a 0 label, the first part of the donor's own law up to its nominal quantile is sampled during the 0 interval; every other tested label belongs to a later interval. The prescription's incidence on this prefix is $(1-p)q$. At $q>0$ set $s(q)=m(q)/q$ and $p=1-s(q)$. This cancels the contribution of the 0 block exactly, and the winner admissibility condition becomes $s(q)\ge a(q):=1/(1+Rq)$. Set $s(0)=1$.

After this cancellation all remaining displacement is proportional to $u$, since the first rival type in the balanced race is independent of its first arrival time and has law $z_j/(1-z_h)$. At $q<1$ the coefficient is bounded above by
\[
  (1-q)\left[\frac{\mathbb E[1_{\{U>q\}}
       (1-((1-U)/(1-q))^\alpha)]}{1-z_h}-s(q)\right].
\]
For a rival-0 label after the prefix its conditional tail quantile is $(U-q)/(1-q)$, which yields exactly the displayed first-rival probability. For requests to rivals 1 or 3 the bound puts the whole rival absorption probability one in its place, as for Never. A request before the balanced part gives zero to this term. The assigned foreign tail component is exactly $(1-p)(1-q)u$.

If $s(1)\ge a(1)$, take $q=1,p=1-s(1)$. To implement this endpoint with individually finite clocks, let 0 stop surely on its solo block, then append 1 on a separate diffuse block before any remaining clock of 2 or 3. Against a unilateral 0 deadline past its block, the first fallback is now either the earlier 2 with positive probability or that hostile 1. The latter can only lower its payoff relative to its zero default there. All other retained owners face the finite 0, so the winner checks remain valid. No balanced tail is reached and the h displacement is exactly zero. Training labels of 1 and 3 are strictly after the 0 block, so the same $m(1)$ applies with the original named weights.

Otherwise take the **largest** $q$ with $s(q)\ge a(q)$. It is positive since the finite quantiles give $s(q)=1$ for small $q$, and is less than one. By continuity $s(q)=a(q)$ and for all $v>q$
\[
 \int_q^v D(t)\,dt
       =m(v)-m(q)\le v a(v)-q a(q)=\int_q^v a(t)^2\,dt .
\]
The expected numerator in the coefficient bound equals $\int_q^1 w_q(t)D(t)\,dt$, where $w_q(t)=\alpha(1-t)^{\alpha-1}/(1-q)^\alpha$ on $[q,1]$. This is a decreasing density since $\alpha>1$. Integration by parts against the partial-integral inequality bounds the numerator above by $\int_q^1 w_q(t)a(t)^2dt$. To estimate it set $c=R(1-q)a(q)$. After the substitution $x=(t-q)/(1-q)$ the last integral is $a(q)^2$ times
\[
 \int_0^1\alpha(1-x)^{\alpha-1}(1+cx)^{-2}\,dx
     =\alpha\,\mathbb E\frac{X}{1+cX}
     \le \frac{1}{1+c/\alpha},
\]
where $X$ has beta density $(\alpha-1)(1-x)^{\alpha-2}$ and mean $1/\alpha$. The identity integrates the derivative of $x/(1+cx)$; the inequality is Jensen's inequality for this concave function. Finally
\[
 \frac{a(q)}{1+R(1-q)a(q)/\alpha}<1-z_h .
\]
Indeed its reciprocal is $1+Rq+R(1-q)/\alpha\ge1+R/\alpha>1/(1-z_h)$, by $Rz_0>z_h$. The computed coefficient is therefore strictly negative. This proves the claim using one actual prior for the restored tester and the complete three retained comparisons simultaneously.

A separate endpoint of the two-solo construction applies to arbitrary observation-dependent requests, now also allowing the erased owner's own labels. Use $q=1$ with $n=1-p\in[l/(l+j),1]$ and complete 1,2,3 as above. Use independent systematic shifts for the training as well as validation grids. Let $L(E)$ be the tester's total weight on observation $E$ and let $M(E)$ be the sum of its request weights times the true rival-0 cumulative probability at the selected deadline; this cumulative is zero on the early 2 block, the actual chosen quantile on 0's block and one on all later blocks. The expected displacement has only foreign coordinate 0, equal to $\mathbb E[M(E)-n L(E)]$. The expectation is continuous in $n$: couple all shifts, avoiding the finitely many zero-probability bin-threshold events in 2's early-versus-late labels at a given $n$. The finite order is then locally unchanged, with disjoint owner blocks and continuously placed quantiles; the other owners' training labels have unchanged within-block locations. Bounded convergence applies to any fixed observation-dependent tester. At $n=1$ this expression is nonpositive. If it is nonnegative at $n=l/(l+j)$, a prior on this interval has **zero** displacement. Failure of this last inequality only rejects this second construction. The static integral proof above cannot use a different function $D$ for each $q$ in its comparison of partial integrals.

## Why the same profiles do not handle static requests to own ranks as well

For the W11 reward row itself, put $b=(Gz)_h>0$, $g=-G_{h0}>0$ and $\beta=(1-z_h)/z_h$. Consider mixtures over every feasible $(p,q)$ from the preceding solo-2, solo-0, balanced-race construction, not just the specific parameter choice that cancels a tester. On these profiles a deterministic deadline at the owner's own nominal quantile $v$ has expected payoff zero for $v<p$. For $v>p$ it has payoff
\[
 Y(v;p,q)=-gq+
 \frac{(1-q)b}{1-z_h}
 \left[1-\left(\frac{1-v}{1-p}\right)^\beta\right].
\]
In the $q=1$ completion the same formula holds, since every late own label is strictly after 0. At a plateau $v=p$ the possible training placements inside the intervening gap will not affect integrals against continuous densities. The prescribed payoff is the integral of $Y$ against uniform $v$.

If one probability measure on the compact parameter wedge passed all continuous nonnegative unit densities of own-quantile tests, its mean $Y(v)$ would be bounded by its prescribed payoff for almost every $v$ and have that same integral. It would have to be constant almost everywhere. Every feasible $p$ is at most $j/(j+l)<1$. Above this common cutoff, $Y$ is strictly increasing for each profile with $q<1$ and constant for $q=1$. Constancy of the mean therefore requires $q=1$ almost surely. Then $Y(v)=-g1_{\{v>p\}}$; its mean is constant only if $p=0$ almost surely. At $(0,1)$ the assigned payoff is $-g$, whereas a request at 0's median earns $-g/2$. Thus no parameter mixture also passes this one donor test.

These necessary comparisons imply a strict obstruction with fixed finite-rank weights. Each own-density expected gain is continuous on the parameter wedge by dominated convergence in $v$, including when $q\to1$ or $p\to0$. The donor-median gain is continuous too: on its 0-interval side it is $-g/2$ before subtracting prescribed payoff; when its date is in the race use the continuous rival-survival formula at conditional quantile $(1/2-q)/(1-q)$. Compactness of parameter measures gives finitely many densities and the donor median with strictly positive maximum gain uniformly over mixtures. Finite minimax produces fixed weights on these tests with a strictly positive gain uniformly over individual parameters. The median weight is positive because the profile $(0,1)$ balances every own test.

At rank $N$ assign each own index the integral of the chosen mixture density over its bin and choose donor rank nearest the median. The approximation error tends uniformly to zero even if every training quantile is placed arbitrarily inside its allowed bin. Indeed $Y$ is constant on the early side and increases monotonically on the late side, with uniformly bounded total variation, and at most two boundary bins can touch $v=p$. The density is bounded, so summing the per-bin oscillation errors gives $O(1/N)$. The donor-median value is uniformly continuous in its quantile on a fixed neighborhood of $1/2$, including the seam at $q=1/2$. Hence a static tester using the owner's own ranks and one interior rival rank has a strictly positive gain on this entire parameter family and all its mixtures for every sufficiently large $N$.

There is also a fixed completion on which the plain passive endpoint from the one-recipient polar theorem cannot repair this tester. In the retained subgame 013 give 0 zero when it participates and a strictly negative passive receipt on 13. Give each of 1,3 zero whenever it participates, and its positive singleton-0 receipt whenever it is passive on a coalition containing 0. Keep the required foreign singletons unchanged. In any absorbing near-equilibrium of this subgame, immediate 0 earns zero; the probability of an exit without 0 is $o(1)$ since all such receipts for 0 are strictly negative. On a tie between 0 and either $i=1,3$, deleting $i$'s clock gains its strictly positive singleton-0 receipt; loss from that deletion is confined to the $o(1)$ exits without 0. Hence each tie with 0 also has vanishing probability. The original winner law tends to singleton 0 irrespective of which winning clock is required to be individually finite. Put zero on all higher participating receipts of the erased owner $h$. If its clock and all its training labels are appended strictly after a retained finite owner's cutoff as in the passive endpoint construction, all its own requests remain passive and earn the prescribed payoff, tending to $-g$. At the tested median of 0, a simultaneous join earns zero and at most the upper median-bin fraction of 0's mass can have quit strictly earlier. Rival exits strictly before 0 are $o(1)$. This test earns at least $-g(1/2+O(1/N))-o(1)$. Thus for this completion, at sufficiently large $N$ the same positive median weight also prevents the passive endpoint from supplying a balancing prior. This statement concerns the two specified kinds of prior. It says nothing about the sign of the unrestricted game's equilibrium gap.
