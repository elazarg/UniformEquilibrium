# Exact W19 sure-2 core interval with a freely chosen punishment tail

Use the native normalization and the [two price-end sources](ASTRA_PRICE_ENDS__UNIFORM_JOINT_OPENINGS_AND_THE_NEXT_W19_RIVAL.md). Consider the remaining case $J_i=Z_i(02)>0$ for $i=0,2$ and $D=G_{20}-J_2>0$. Let $m_0$ denote the minimum debt of 0 with 1,2,3 obedient on the four-finite payoff/cap closure. Write $P_2$ for the infimum full cap against arbitrary four-finite rivals. A core-only sole-0 source, proper or sure in coordinate 2, already implies $P_2<0$ by the negative continuation bound. Put $B=J_0-G_{02}>0$ and $X=-P_2/(D-P_2)$.

Consider all incoming rows with 2 sure, 0 quitting with probability $x$, and 1,3 waiting, with freely chosen common continuation. The exact set of $x$ permitting zero debt to 1,2,3 in the closure is
$$
 I=[0,X]\cap\bigcap_{k=1,3}\{x:(1-x)[Z_k(2)-Z_k(2k)]+x[Z_k(02)-Z_k(02k)]\ge0\}.
$$
Here concatenated labels denote subsets. Indeed 2 compares $xJ_2$ with $xG_{20}+(1-x)b_2$ for the true continuation cap $b_2$. Each observer compares only the two displayed finite head offers since 2 is sure even under that observer's deviation. No simultaneous attainment of several punishment coordinates is required. For sufficiency take a sequence attaining $P_2$ and compactly extract the remaining coordinates. For 0 the available offers are $J_0,G_{02}$, giving exact debt $(1-x)B$ and assigned payoff $J_0-(1-x)B$.

Consequently $I\ne\varnothing$ implies $m_0\le(1-\max I)B$. Any minimizing source with this sure opening must have $x=\max I$. This includes sources approached by an incoming row after vanishing private exposure, since deleting that exposure preserves the limiting full caps. A proper core-only source must meet the same global upper bound whenever $I$ is nonempty. For a sure minimizing source the strict positive assigned payoff forces $x>-G_{02}/B$. In particular it requires
$$
 -P_2> (-G_{02})D/J_0.
$$
Failure of this strict numerical test therefore excludes a sure-2 core-only marked minimum. If the marked minimum is core-only at all, its next 1-or-3 activity then has positive prescribed reach by the price-end theorem. This last test is independent of all observer head guards.

If $x<X$ at a sure minimizing source, one of the two affine guards must vanish with strictly negative slope. It is a genuine entry tie whose sign changes for an increase of $x$. If $x=X$, the source itself requires $b_2=P_2$, and an alternative minimizing source can use stationary punishment rivals throughout the suffix. Indeed the [stationary punishment formula](CODEX_ROOT__TRUE_CAPS_AND_FIRST_EXIT_LAWS.md) gives the infimum of $\max(Q,A/(1-H))$ for stationary rivals with survival $H<1$, also allowing the nonnegative blank candidate. Since $P_2<0$ and $Q\to0$ as $H\to1$, a minimizing stationary sequence stays away from $H=1$. Compactness gives a minimizing stationary rival row. Its cap is approximated against four-finite rivals by truncating after $n$ dates, with error at most $2M H^n$ for every own deadline. Conversely unrestricted rivals include the four-finite ones, proving equality of punishment floors. Repetition here gives an exact rival program for every date of the tested suffix. When 2 stays sure the suffix remains off the assigned path, and softening 2 would require controlling the other players' continuation debts. Neither the endpoint identity nor this stationary replacement supplies that control.

There is a uniform prescribed-reach bound when the numerical test fails. At any core-only marked sole-0 minimum let $y=q_2$, $s=(1-x)(1-y)$ and $u$ be the assigned root payoff of 0. Obedience of the participating 2 implies $x\le X$ even for a proper opening. Failure of the test gives $XJ_0+(1-X)G_{02}\le0$, so
$$
 0<u=y[xJ_0+(1-x)G_{02}]+s u_0^{\rm next}\le sM .
$$
Hence the unconditional probability of reaching the very next date and seeing 1 or 3 quit there is at least $u x D/[(1-x)M^2]$. Both $u$ and $x$ have positive uniform lower bounds over these limiting sources by sole-0 positivity, compactness and the uniform joint-opening bound. The same identity prices any next payoff needed for this branch. The estimate does not identify which observer acts or guarantee joint absorption at the second date.
