# A proper alternating return after breaking two chord ties

Let $o$ be a common mixer, $i,j$ two different dated players, and $k$ a quiet player. Center each row at its actual own singleton, write $G_{hm}$ for its foreign singleton receipts, $P_h(S)$ for its passive receipts, and $d_h(S)$ for its joining increments. Own levels are unrestricted. Alternate dates $i,j$, with just the dated player and $o$ active on each. The following criterion applies to arbitrary joining data on the other edges.

At a reference game set $d_o(i)=d_o(j)=0$. Take $G_{oi}G_{oj}\ne0$. On date $h$ the other dated player is $m$. Require that the two equations
$$
 d_h(o)x_h=\frac{G_{hm}+x_mP_h(mo)}{1+x_m},\qquad h=i,j,
$$
have a transverse, strictly positive solution $x_i,x_j$ (invertible Jacobian of the two differences). Require for each $h$ and each of the two quiet players $l\notin\{h,o\}$ that
$$
 d_l(h)+x_h d_l(ho)<0.
$$
There is a positive cutoff such that for every independent nonzero broken increment $\delta_h=d_o(h)$ below that cutoff in absolute value with $\delta_h/G_{om}>0$, the original signed game has a proper two-date uniform-equilibrium payoff. The cutoff may be chosen after the four higher passive receipts $P_i(jo),P_j(io),P_k(io),P_k(jo)$ and before all twelve others. It also precedes all unused higher joining entries. All strict hypotheses and transversality persist on a neighborhood of the other inspected inputs.

**Physical contacts.** Let $\beta_h$ be the chance the dated player waits, and let the observer's odds on date $h$ be $x_h$. A proper observer's centered forced offer is $(1-\beta_h)(G_{oh}+\delta_h)$, independent of its own odds. Its two equations are
$$
 \beta_h(1-\beta_m)(G_{om}+\delta_m)=(1-\beta_h)\delta_h.
$$
At $\delta_i=\delta_j=0$, $\beta=0$ is a regular solution with diagonal entries $G_{om}$. The nearby solution has $0<\beta_h<1$ by the displayed equality, even when the ratio of the increments tends to zero or infinity. For a dated player $h$ define its centered value on its own date by its forced offer $V_h=x_h[G_{ho}+d_h(o)]/(1+x_h)$. On the other date its prescribed value is
$$
 U_h=\frac{(1-\beta_m)[G_{hm}+x_m P_h(mo)]
        +\beta_m[x_mG_{ho}+V_h]}{1+x_m}.
$$
Its own-date indifference is $U_h=x_h d_h(o)$ exactly. These smooth equations reduce to the claimed transverse system at $\beta=0$, hence have actual positive solutions. The always-quiet player takes its literal Never value by a bounded geometric recursion. Every silent comparison tends to the signed joining sum in the hypothesis divided by $1+x_h$, since the dated player becomes sure. All are therefore paid on the same physical branch. Only the displayed four higher passive receipts enter the recursions or the physical offer comparisons. Every unilateral deletion leaves at least one positive rival hazard per two-date cycle, giving geometric absorption uniformly over replacements. The phase values solve the physical Bellman equalities and dominate all stopping actions, yielding a fixed signed payoff in the original uniform sense.

## A strict residual W9 family with no sure opening

Use the six-tie two-hexagon orientation in [the chord theorem](GLOBAL_INDEPENDENT__MATCHED_CHORDS_ON_WHOLE_THIRTEEN_TIE_FACES.md#six-exact-ties-suffice-on-the-two-parallel-cycles), with player $o=0$ in the bit-0 position. Take $i=1,j=2,k=3$ (bit positions). In each of the two hexagons give a singleton-to-pair departure gain 1 and a pair-to-singleton departure gain 2, counting the three non-observer bits to distinguish singletons and pairs. The inward edges from the observer-only coalition to a core-plus-observer coalition have gain 3. Other boundary magnitudes may be arbitrary positive. The W9 singleton matrix has $+3$ on reciprocal mates $ij,ok$ and $-1$ otherwise. Set $P_i(jo)=P_j(io)=3$. The equations reduce to $3x_h=3$, with diagonal Jacobian $3I$. At each of the two phases one silent actor sees increments $(1,-2)$ and the other sees $(-2,1)$, giving strict slack. Consequently $\delta_i,\delta_j$ may be any sufficiently small independent negative increments. The third observer singleton join may be any negative number. Give its three core-pair joins and its core-triple join negative signs. These latter four magnitudes are completely uninspected by the equilibrium construction. This is a strict refinement of the baseline-residual six-tie pattern.

Indeed **every sure opening fails on the same tables** if those last four observer joining losses are sufficiently large after fixing its passive receipts. A sure core actor forces $o$ to wait at every rival action because every $d_o(S)<0$. The terminal hexagon with $o$ absent gives no sure core opening: against a sure core $h$, its predecessor waits strictly both against $h$ and against $h$ with the successor. Its successor then joins strictly and $h$ strictly prefers to withdraw. A sure $o$ instead faces a literal one-stage three-core response game; its nonempty compact set of product Nash responses depends only on core joins. No response can have at most one core actor with positive quit probability. At the observer alone all three gain 3 from joining, so the only potentially active core would have to quit surely. Such a core singleton in the observer layer has a strict outgoing edge to a core pair. The same argument rules out three quiet actors. Hence every response puts probability at least some $c>0$ on two or more core quitters. On those outcomes the observer's loss from joining is at least the minimum of its four chosen losses. At rival blank the observer can refuse and then play Never, guaranteeing its minimum over zero and the finite original passive receipts. This comparison costs a bounded amount independent of those four losses. Large finite losses therefore strictly rule out the sure observer even with arbitrary punishment. Compactness and continuity of the bounded refusal test give the corresponding obstruction to asymptotically sure openings. The four losses may be chosen after the observer's four higher passive receipts and before the independent small negative increments.

The active calendar here uses just two of the three core singleton phases. The [previous three-child degree theorem](FIN4_ORIGINAL_SOURCE__THREE_CYCLIC_CHILD_DATES_WITH_THE_FOURTH_OWNER_ON_EVERY_DATE.md) uses three active core children and requires a negative-successor, positive-predecessor singleton cycle; the displayed W9 has no such signed three-cycle. The present test still restricts the two marked joining magnitudes and demands a feasible transverse two-cycle of odds.

## The whole negative joining row of the observer

At the above W9 singleton matrix there is an open choice of the 21 other joining entries and monetary data preceding **all seven** observer joining magnitudes. Each of those seven may range independently over the full negative half-line. One of the two specified absorbing products or calendars then gives the signed uniform payoff. The three proper actors on the calendar and the three proper actors in the stationary product are different sets. The own levels are arbitrary.

Take the same two child receipts $P_i(jo)=P_j(io)=3$, and fix, for example, the other two inspected child receipts of the calendar at zero. Fix a small cutoff $0<e<1$ furnished by the two-date theorem, so it pays whenever $D_i+D_j\le e$, where $D_h=-d_o(h)>0$. Its cutoff does not see any of the four observer passive prices, any child receipt against the other two children, or any of the seven chosen observer coefficients. Take independent of the eventual seven magnitudes $0<t<e/4$ and set all four observer higher passive receipts to $-t$. Fix $0<r<1$, ultimately sufficiently small, and prescribe the three core odds against a quiet observer to be
$$
 u_i=r,\quad u_j=r,\quad u_k=2r/3.
$$
For each core $h$ let $m,n$ be the other two cores, $J_h=d_h(m)u_m+d_h(n)u_n+d_h(mn)u_mu_n$ and $W_h=u_m+u_n+u_mu_n$. Choose its previously uninspected receipt
$$
 P_h(mn)=\frac{J_h W_h-G_{hm}u_m-G_{hn}u_n}{u_mu_n}.
$$
These are the exact three physical proper contacts. At this product the observer's singleton passive sum is zero. Its entire centered conditional Never payoff is
$$
 N_o=-t\frac{(7/3)r^2+(2/3)r^3}{(8/3)r+(7/3)r^2+(2/3)r^3},
$$
which belongs to $(-2tr,0)$. Waiting pays exactly when $N_o\ge J_o$, where $J_o=\sum_{S\ne\varnothing}d_o(S)\prod_{h\in S}u_h$. Since all seven increments are negative, $J_o\le-r(D_i+D_j)$. In particular all $D_i+D_j\ge e$ pay the quiet observer with a strict uniform reserve. This completes the orthant. The common small cutoff and the strict reserve can be arranged with overlapping intervals by taking the calendar cutoff for individual changes greater than $2e$ at the outset.

This construction persists for an open choice of all the unmarked data at fixed sufficiently small $r$. In particular the three calibrated passive receipts can vary independently. To check the proper root, write the odds $rw_hv_h$ with $w=(1,1,2/3)$. On dividing each core comparison by $r$, its limit at small $r$ on a neighborhood of $v=\mathbf1$ is
$$
 (G_{hm}w_m+G_{hn}w_n)v_mv_n-G_{hm}w_m v_m-G_{hn}w_n v_n .
$$
The two off-diagonal derivatives in that row are $G_{hn}w_n$ and $G_{hm}w_m$. In order $i,j,k$ the determinant is $4$. Thus the core equilibrium is regular at every sufficiently small fixed $r$. Near the chosen monetary and core joining data its positive odds and the quiet wait payoff vary continuously independently of the observer joining row. To transfer the large-price side over an unbounded orthant, use $J_o\le-\min(u_i,u_j)(D_i+D_j)$, preserving a strict margin at $e$ after shrinking the neighborhood. The two-date branch similarly transfers over a common small box for its two increments by compactness and the strict silent margins. Nine of the other twelve core higher passive receipts lie outside the three stationary calibrations. Four of those nine enter the two-date producer, and the remaining five are completely unrestricted before both branches.

**The two tested branches can both be needed.** Fix the pair/triple observer joining losses at a common sufficiently large $M$ using the sure exclusion above. Its threshold is independent of $r$ and the three calibrated child prices, since the conditional sure-observer rival response depends only on core joins and the observer's own passive range is bounded uniformly. Take $D_k=t/8$, and then take $r$ sufficiently small compared to $t/M$. At $D_i,D_j\downarrow0$, $J_o/r$ tends to $-(2/3)D_k-M[(7/3)r+(2/3)r^2]$, whereas $N_o/r$ tends to $-7t/8$ as $r\downarrow0$. The quiet observer strictly wants to join the displayed stationary product in this region. No sure actor profile can substitute on the same slice by the earlier signed refusal comparison.

Conversely at a fixed $D_j>0$ the two-date calendar with all its scheduled actors proper becomes impossible for sufficiently large $D_i$. Indeed its true observer contacts have unique core quit probabilities $a_h=1/(1+D_h)$. In reciprocal variables they read $1/a_h=1+[D_h/(1+D_m)]/a_m$, with nonzero determinant. The active core equations $3x_h=U_h$ bound both odds above by 1, since the displayed formula for $U_h$ averages numbers at most 3. Along a purported sequence $D_i\to\infty$ take limits. From $a_i\to0$ the contact for $j$ implies $3x_j(1+x_i)=-x_i+2x_j/(1+x_j)$, forcing both limiting odds to vanish. But the equation for $i$ now reads $0=3a_j>0$. This excludes this entire designated proper schedule, including hazard choices far from its initial local root. The three-core stationary branch pays at this end. The comparison concerns these specified mechanisms; other equilibria at an individual table may coexist.
