# A joining offer at either proper solitary W19 observer

At a positive minimizing sole-0 source take a proper $02$ opening with strict observer guards in the priced branch of the [reached-suffix theorem](ASTRA_PROPER_PRICE__RETIMING_THE_DEBTOR_BEHIND_A_REACHED_CORE_OPENING.md). Write $m$ for the minimizing debt, $B=J_0-G_{02}>0$, $D=G_{20}-J_2>0$, and assume $J_0,J_2>0$. Let $C>0$ and $V<0$ be the full cap of 0 and assigned payoff of 2 on the reached second date. Player 2 is obedient there. The original opening hazards are $x=-V/(D-V)$ and $y=C/(B+C)$. This branch includes the proper strict-guard sources under failure of the [sure-price numerical test](ASTRA_SURE_PRICE__EXACT_W19_CORE_INTERVAL_WITH_A_FREE_PUNISHMENT_TAIL.md); the residual equality case in the reached-suffix theorem can instead move to an entry tie or a sure-2 opening.

Suppose a sole observer $k\in\{1,3\}$ acts on the second date with probability $q\in(0,1)$. Then one of these additional contacts holds **on that same date**:

* The immediate Quit offer of 0 attains its full cap, so $qZ_0(0k)=C>0$.
* A waiting player $e\in\{1,2,3\}\setminus\{k\}$ is indifferent to joining, and its Wait-minus-Quit guard changes sign on varying $q$ through the observed value. If $e=2$, then $qZ_2(2k)=V<0$. For $k=3$ this guard excludes a decrease of $q$.

These offers can be tested while all the named waiting players actually wait. Joint participation on the second date is not required.

To see the alternatives, retain the entire post-date continuation. Write $u_i,b_i$ for its assigned payoffs and caps. All three nondebtor debts vanish there since the second row survives. Also $u_k=b_k=0$, since $k$ mixes between solitary Quit and waiting through a blank into that continuation. Vary its waiting probability $r=1-q$ near its original value. Its own two offers still coincide. For any other waiting nondebtor $e$, the full guard is $r u_e+(1-r)(G_{ek}-Z_e(ek))\ge0$. If no nonconstant guard binds, these guards hold throughout a neighborhood. The assigned suffix payoff of 2 then equals its full cap
$$V(r)=(1-r)G_{2k}+r u_2.$$
If the first alternative also fails, 0 strictly prefers Wait on the second row and its true suffix cap is $C(r)=(1-r)G_{0k}+r b_0$ throughout a neighborhood. Since it actually waits, its suffix debt is $r(b_0-u_0)>0$.

Reconstruct the opening by its two indifferences using $V(r)$ and $C(r)$ in place of $V,C$. Their strict signs persist. The original strict first-date observer guards persist by continuity of all four suffix payoff and cap coordinates. The resulting physical competitor preserves 1,2,3 obedience, and its full debt is
$$
 \frac{BD\,r(b_0-u_0)}{(B+C(r))(D-V(r))}.
$$
This uses the original continuation and changes just three hazards across the two dates. It applies to limiting sources by prefixing the retained compact continuation through its own finite approximants. Global minimality would force a local maximum of the positive reciprocal cost. Up to a positive constant the reciprocal is
$$
 \frac{AE}{r}+(A b+E a)+a b r,
 \quad A=B+G_{0k},\ E=D-G_{2k},\ a=b_0-G_{0k},\ b=G_{2k}-u_2.
$$
When $k=1$, W19 gives $G_{01}>0$ and $G_{21}<0$. Then $AE>0$ and the reciprocal has strictly positive second derivative $2AE/r^3$. When $k=3$, W19 gives $G_{03}<0$ and $G_{23}>0$. From $C=G_{03}+ra>0$ and $V=G_{23}-rb<0$, both $a,b$ are positive. If $AE>0$ there is again strict convexity. If $AE\le0$, the first derivative $ab-AE/r^2$ is strictly positive. No interior local maximum exists in either case.

If 2 has the genuine binding guard, its immediate Quit equals the negative cap $V$. For $k=3$ the deep payoff $u_2$ is negative because a convex combination of $G_{23}>0$ and $u_2$ equals $V<0$. The affine Wait guard has negative endpoint at $q=0$ and positive endpoint $G_{23}-Z_2(23)$ at $q=1$, proving the claimed orientation. For $k=1$ the sign of the deep payoff is unrestricted by the displayed identity.

Together with the [second-date sure case](ASTRA_SECOND_DATE__REPAYING_THE_SURE_OBSERVER_BEHIND_A_PROPER_CORE.md), this gives a physical consequence for each solitary observer on this proper opening branch. The actual-next-rival theorem also permits a second date with several participants. A two-sided probability change across a newly binding guard need not preserve its owner's obedience, so the contact alone does not construct a zero-debt return.
