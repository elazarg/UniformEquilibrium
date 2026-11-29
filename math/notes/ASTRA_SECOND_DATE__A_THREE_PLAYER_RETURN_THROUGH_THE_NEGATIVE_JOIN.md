# A three-player return through the negative joining offer

Use the priced W19 opening in the [proper solitary-observer theorem](ASTRA_SECOND_DATE__A_JOINING_OFFER_AT_EACH_PROPER_SOLITARY_OBSERVER.md). On the reached second date only observer $k$ quits with probability $0<q<1$. Assume 0 strictly prefers Wait there, the other observer strictly prefers Wait, and 2 has the sign-changing joining tie. The first-date observer guards are strict. These hypotheses select one of the earlier alternatives; higher rewards retain either sign. Write $u_i,b_i$ for the original post-second-date payoffs and caps. The waiting deep nondebtors obey, and $u_k=b_k=0$. Write $C,V$ for the second-date full caps of 0 and 2, with $C>0>V$ and $qZ_2(2k)=V$. Let $B=J_0-G_{02}>0$, $D=G_{20}-J_2>0$, $d=(1-q)(b_0-u_0)>0$, and $Q=qZ_0(0k)<C$. For nonempty $S$ write $\Delta_i(S)=Z_i(S+i)-Z_i(S)$.

**A strict price on the blocked direction.** Vary the sole second-date hazard $q$ with the old continuation. For 2 put $f(q)=q\Delta_2(k)-(1-q)u_2$, the Quit-minus-Wait advantage. Then $f(q)=0$ at the observed value and $f_q=\Delta_2(k)+u_2\ne0$. The side $f\le0$ is feasible. Reconstruct the $02$ opening by the two indifferences as in the earlier theorem. Its log-debt slope on the waiting branch is
$$
 K_q=-\frac1{1-q}-\frac{G_{0k}-b_0}{B+C}
                 +\frac{G_{2k}-u_2}{D-V}.
$$
In fact $\mu=-K_q/f_q>0$. Minimality gives the weak sign. Equality would make the reciprocal cost stationary. In the strictly convex case of the earlier theorem it strictly increases on the feasible side of a stationary point, and in its remaining case its derivative never vanishes. Both contradict minimality or stationarity.

**Physical admission.** Put $a=\Delta_k(0)$ and $e=\Delta_k(2)$. If $ae<0$, increase 2's second-date hazard to $z>0$ and add debtor-0 hazard
$$
 h(z)=\frac{-ze}{a+z[\Delta_k(02)-a-e]}.
$$
This is proper for small $z$ and keeps $k$ indifferent by independence, using its zero deep cap. If $e=0$ use $h(z)=0$ for any $a$; this distinct equality case requires no extra debtor hazard. Keep the other observer waiting. Solve for the hazard $q(h)$ of $k$ by setting the full Quit-minus-Wait advantage of 2 to zero:
$$
 (1-h)[q(h)\Delta_2(k)-(1-q(h))u_2]
 +h[(1-q(h))\Delta_2(0)+q(h)\Delta_2(0k)]=0 .
$$
The coefficient of $q(h)$ at zero is the nonzero $f_q$. Thus the solution is a rational function taking values strictly between zero and one near the source. Its derivative at zero is $-f_h/f_q$, where $f_h=(1-q)\Delta_2(0)+q\Delta_2(0k)$. The other observer's strict guard and the true Wait cap of 0 persist by continuity. This is a reached row which actually pays the negative $Z_2(2k)$ on the exact coalition $2k$, with conditional probability $(1-h)zq(h)>0$. For $ae<0$ all three named hazards are positive.

Let $C'$ and $V'$ denote the new second-date Wait offers of 0 and 2 (values, not derivatives), and $Q'$ the new Quit offer of 0. The new nondebtor prescriptions obey. Their first-date guards remain strict upon resetting its two hazards to $-V'/(D-V')$ and $C'/(B+C')$. The complete root debt is
$$
 \frac{BD}{(B+C')(D-V')}
 [h(C'-Q')+(1-h)(1-z)(1-q(h))(b_0-u_0)] .
$$
Indeed the bracket is the second-date deficit from a suboptimal Quit by 0 plus the surviving inherited debt. These changes can be implemented on the original finite approximants of the deep suffix for each fixed small $z$.

**Sign test.** Define $R=(1-q)G_{20}+qZ_2(0k)$, the Wait offer of 2 when 0 is made sure with $k$'s hazard fixed. Let $H=-e/a$ when $ae<0$, and $H=0$ in the $e=0$ construction. Global minimality requires
$$
 \frac{B+(1-q)G_{02}+q Z_0(2k)}{B+C}
 \ \le\ H\left[\frac{C-Q}{d}+\frac{R-D}{D-V}+\mu f_h\right].
$$
To check this, differentiate log root debt along the displayed physical branch at zero. At fixed $q,h=0$, the $z$ partial derivative is the negative of the left side: $V'$ as a Wait offer is independent of 2's own hazard, and the endpoint Wait offer of 0 at $z=1$ is $(1-q)G_{02}+qZ_0(2k)$. At fixed $q,z=0$, the $h$ partial derivative is $(C-Q)/d+(R-D)/(D-V)$. These partial derivatives use the rational expression with the Wait offers extended locally off the indifference set; only the combined derivative is asserted to be the derivative of a feasible debt. Finally $q'(0)$ with respect to $z$ contributes $H\mu f_h$. A violation gives strictly lower full debt for small positive $z$.

In particular a positive left side and a nonpositive bracket exclude this source for every magnitude of the opposite-sign ratio. When $e=0$ the inequality forces $Z_0(2k)\le G_{02}-J_0/q<G_{02}<0$. If $a,e$ instead have the same strict sign, the displayed admission cannot preserve $k$'s indifference with small positive $h,z$. If both are positive then $Z_k(2k)>G_{k2}>0$ on the coalition which pays 2 negatively. If both are negative then $k$ and 2 both strictly prefer waiting against a sure 0. Failure then requires the remaining observer to want to join 0, since a withdrawal by 0 can be punished at cap zero in the limit by the diffuse 2 prescription of the [sure-observer comparison](ASTRA_SECOND_DATE__REPAYING_THE_SURE_OBSERVER_BEHIND_A_PROPER_CORE.md). The case $a=0,e\ne0$, multiple binding guards, and the positive-cost side of the price inequality need further control for a whole-class conclusion.
