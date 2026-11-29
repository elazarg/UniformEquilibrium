# Localizing the W19 pair return and paying for it on the same calendar

Take any proper priced sole-0 opening from the [pair price theorem](ASTRA_PAIR_PRICE__A_SECOND_PRESCRIBED_ZERO_TWO_EXIT_AT_SMALL_PRICE_SLOPE.md) with $J_2=Z_2(02)>0$ and $D=G_{20}-J_2>0$. Normalize probability to one **conditional on prescribed survival of the opening**, whose original probability is $s=(1-x)(1-y)>0$. The suffix has assigned value and full cap $V=-xD/(1-x)<0$ for 2 because 2 mixes obediently at the opening. Assume the conditional prescribed probability $P$ of exact $02$ in the suffix is positive. The price theorem supplies this, for example, on this branch when $m'(J)\le0$. Fix a native reward bound $M>0$.

**One later date.** On an approximating suffix calendar let $a_t$ be its unconditional (in these suffix units) probability of exactly $02$ first quitting on date $t$. With $p_i(t)=\Pr(T_i=t)$ for the four independent private suffix clocks,
$$
 a_t=p_0(t)p_2(t)\Pr(T_1>t)\Pr(T_3>t),\qquad
 \sum_t\sqrt{a_t}\le\sum_t\sqrt{p_0(t)p_2(t)}\le1.
$$
Consequently $\max_t a_t\ge(\sum_ta_t)^2$. Choose a maximizing date on each approximant and extract its data. The limiting exact-pair mass $a$ there is at least $P^2$, hence at least $sP^2$ in root probability after multiplying by $s$. The selected date can depend on the approximant. In particular its prescribed reach $R$ and its conditional hazard $z$ for 2 both satisfy $R,z\ge a>0$.

**Signed accounting at that date.** Denote the prior unconditional signed receipt of 2 by $U$ on first exits strictly before the marked date, and let $N_{\rm pre}$ be the corresponding expectation of the negative part $[-Z_2(S)]_+$. Let $N_{\rm join}$ be the expectation of that negative part on prescribed first exits at the marked date which contain 2. Both use the suffix units above. Then
$$
             N_{\rm join}+z N_{\rm pre}\ \ge\ J_2 a+z|V|.             \tag{1}
$$
Indeed, let $v_t,b_t,Q_t$ be the marked conditional assigned payoff, cap and forced-Quit offer of player 2. Following the entire prescribed prefix and then optimizing bounds $R(b_t-v_t)$ by the old suffix debt, which vanishes on the approximants. The conditional debt also dominates $z(b_t-Q_t)$, since the complementary Wait offer cannot exceed the cap. Thus in the limit $V=U+Rv_t=U+Rb_t$ and $RzQ_t=z(V-U)$. By independence $RzQ_t$ is the signed assigned payoff of all prescribed first exits at that date which contain 2. The positive exact $02$ contributes $J_2a$, so $RzQ_t\ge J_2a-N_{\rm join}$. Now $U\ge-N_{\rm pre}$ proves (1). Every charged negative joining coalition at the mark contains 1 or 3 in addition to 2, since the own singleton pays zero and $02$ pays positively. The prior charge may instead be a negative singleton 1 or a joint exit. The two sides of (1) convert to root units by multiplying by $s$.

**A bounded date for an adverse exit.** There is also a chronological alternative which does not leave an adverse singleton spread over arbitrarily many dates. Write $v=|V|$, and take an integer $L$ with $(1-v/(4M))^L<v/(2M)$. Starting at cut zero of the suffix let $D_t=-R_t u_2(t)$ on each approximant. Then $D_0\to v$. Scan up to the marked date, stopping at the first cut with $D_t<v/2$ if it occurs on or before that date. On every preceding cut $D_t\ge v/2$, the root debt bound gives $R_t b_2(t)\le-v/2+o(1)$ uniformly. Its immediate Quit offer is at least $-M$ times the probability of at least one rival acting at that date, by the zero singleton. Therefore that probability is at least $v/(4M)$ on sufficiently accurate approximants. Each such row reduces prescribed survival by at least that fraction, and each such cut has $R_t\ge v/(2M)$. Their consecutive number is bounded by $L$.

If there is a stopping cut, the intervening signed receipts sum to $D_{\rm stop}-D_0\le-v/2+o(1)$. Hence some date strictly before the marked return and among the first $L$ dates carries a limiting expected negative part of at least $v/(2L)$. In particular one negative coalition on that date has material prescribed probability (at least $v/(30LM)$ after finite extraction). If no cut has stopped by the mark, then $R b_t\le-v/2$ there and
$$
                   N_{\rm join}\ge J_2a+zv/2.
$$
In this case the marked date itself lies among the first $L$ negative-cap rows. These alternatives are read after subselection if necessary. The concentration on a date is a statement about independent physical calendars. It gives no equality of the later continuation with the original minimizing state and does not license iteration of the price slope there.
