# All fifteen first coalitions on ordered dates of a balanced saddle

Consider a four-player native quitting table with zero own singleton and perpetual rewards. Let $A>0$ be the infimum of the sum of the four unrestricted terminal regrets over absorbing private stopping profiles. Fix $c_i>0$, $C_0=\sum_i c_i$, $c_*=\min_i c_i$, and a bound $M\ge1$ for absolute native rewards. Set $w_r=[r(r+1)]^{-4}$. For every $0<\lambda\le1/4$ there is a physical payoff and full-cap limit $(u,b)$, retaining its actual first-coalition law, with the following properties:
$$
 d_i=b_i-u_i\ge A c_i/C_0,\qquad d_i/c_i=d_j/c_j,\qquad
 b_i>0,\qquad \sum_i d_i/b_i\le (1-\lambda)^{-1}.
$$
On a single sequence approaching this limit, for every $k$ the approximants eventually have $k$ distinct physical dates $t_1<\cdots<t_k$. On date $t_r$, **each of the fifteen nonempty coalitions** is the first-quitting coalition with unconditional probability at least $\tfrac12\gamma w_r$, where
$$
 \gamma=\left(\frac{A c_*}{2M C_0}\right)^{1/\lambda}.
$$
The same dates work for all coalitions. The dates may move with the approximant. For $\lambda$ sufficiently small in terms of $A,c,M$, all four $u_i$ are strictly positive at this same source. If every owner's row has a weak singleton blocker, the approximants can be taken to have four individually finite clocks. The theorem is ordinary mathematics, conditional on a positive gap. The construction of the necessary condition applies to every native four-owner table under the indicated gap hypothesis, without a singleton degree calculation.

## Finite horizon seed and support on faces

Fix $K\ge1$ and a simplex parameter $z\in\Delta^3$. Let $\ell_i=\min(1,4z_i)$. Give owner $i$ dates $1,\dots,K+1,\mathrm{Never}$, with feasible law
$$
 \ell_i\nu+(1-\ell_i)\eta_i,\qquad
 \nu(t)=1/[t(t+1)]\ (1\le t\le K),\quad \nu(K+1)=1/(K+1).
$$
Here $\eta_i$ is any law on that finite menu. Use all Nash equilibria of the constrained seed. One owner has $\ell_i=1$ and so stops surely by $K+1$. Against finite-menu opponents, any unilateral finite deadline after $K+1$ has the same native payoff as Never: on the residual branch everyone else plays Never and the deviator's own singleton pays zero. Thus the menu gives the exact unrestricted cap, including for the only surely finite owner if it is unique. The free portion of a best response receives the full cap whenever $\ell_i<1$. In all cases $d_i\le2M\ell_i$ and the face $z_i=0$ has exact zero debt. The residual simplex variable for the seed can be solved with the continuous map
$$
 \eta_i\longmapsto\operatorname{proj}_\Delta\bigl(\eta_i+(1-\ell_i)U_i\bigr),
$$
where $U_i$ is the pure-payoff vector against the other three prescribed clocks. This also permits the whole simplex of irrelevant $\eta_i$ when $\ell_i=1$.

For a calendar let $e_t$ be the minimum of its fifteen unconditional first-coalition masses on date $t$. At seed date $t\le K$ each owner's probability both of stopping exactly there and of surviving it is at least $\ell_i/[t(t+1)]$. Consequently $e_t\ge w_t\prod_i\ell_i$. With $a=\min_i\ell_i$ the seed has ordered dates with $e_t/w_t\ge a^4$ simultaneously.

On the weak-blocker assumption one can retain these exact limiting annotations using only individually finite clocks. If two owners already surely stop by $K+1$, every replacement faces one of them and collecting the remaining Never masses at later finite dates changes nothing. Otherwise let $p$ be the only surely stopping owner. Choose $j\ne p$ with $G_{pj}\le0$, give all of $j$'s surviving mass a uniform private deadline over $N$ dates after a vacant date $K+2$, and give the other surviving clocks still later dates. Prescribed exits and all other owners' deviation menus up to equal-payoff duplicates are unchanged since $p$ stops by $K+1$. In row $p$, on the branch where all rivals previously played Never, a replacement's post-cut offers are convex combinations of $0$ and $G_{pj}$ up to at most $M/N$ from tying $j$; the old value zero is available at $K+2$. The pre-cut offers and actual law are unchanged. Taking $N\to\infty$ gives the claimed membership in the four-finite carrier. The head recursions preserve that carrier.

## Ordered statistics and their physical prefix operation

For $1\le r\le k$ let
$$
 m_{r:k}=\sup_{t_r<\cdots<t_k}\min_{r\le j\le k} e_{t_j}/w_j.
$$
Retain these as bounded coordinates for every finite interval of positive integer indices, together with $(u,b)$ and the prescribed first-coalition law. Use the compact closure of these annotations of absorbing calendars in the countable product of the indicated compact intervals. There is no assumption that coordinates of this closure are represented by one literal infinite-time calendar. On any actual calendar $e_t\to0$, because the sum of the first-exit probabilities is at most one. A positive supremum for a fixed interval is attained: above half the supremum all selected dates must come from a finite set. A zero supremum is attained as well. On an annotation limit, lower bounds persist on physical approximants to arbitrary accuracy.

Under a head $q$ with blank probability $\alpha=\prod_i(1-q_i)$, let $e(q)$ be the minimum of its fifteen product masses. For $r<k$ the exact recursion is
$$
 m'_{r:k}=\max\left(\alpha m_{r:k},
      \min(e(q)/w_r,\alpha m_{r+1:k})\right).
$$
For $r=k$ it is $\max(\alpha m_{k:k},e(q)/w_k)$. The alternatives correspond to skipping the new date or using it as the first selected date. This proves continuity and $m'_{1:K}\ge\alpha m_{1:K}$ on the compact closure. Globally $m_{1:K}\le 1/(15w_1)=16/15$, since each row's fifteen probabilities have sum at most one and the first selected slot uses $w_1$. The coordinates $m_{1:k}$ decrease with $k$.

## A degree-carrying family with bounded marked height

Write $m=m_{1:K}$, $g=(\varepsilon+m)^\lambda$, $0<\varepsilon\le1$, and $D_i=d_i/(c_i g)$. Use the successive constrained Nash heads at continuations $u+t(b-u)$ of the [four-debtor saddle](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md), where $t$ takes either of two fixed values in $(0,1)$. Each head has continuous floors bounded by a prescribed $\delta>0$ and zero on $\min D_i=0$. Families consist of *all* these head equilibria over *all* seed equilibria and simplex parameters. For a fixed finite stack its height is the maximum, over this compact family, of $\min_iD_i$.

Every stack has an output with all four $D_i$ equal. Take the product of the seed projected maps, the head projected maps from the linked proof, and $z\mapsto\operatorname{proj}_{\Delta}(z-D^{\rm out})$. It is a continuous self-map of the full product of the parameter simplex, probability simplices and head cubes: compute every physical recursion on the input probabilities whether or not they satisfy their equilibrium equations. Brouwer gives a simultaneous fixed point. At any zero $z_i$, owner $i$ initially has zero regret, which persists through every constrained head since all floors there vanish and its assigned continuation equals its true cap. At the simplex fixed point all $D_i$ on positive coordinates are equal and have at most the $D_i$ at zero coordinates. Thus a boundary fixed point would give $d_i=0$ everywhere, contradicting $A>0$. The common value at an equal state is at least $A/(C_0 B)$, where $B=(1+16/15)^\lambda$ bounds $g$.

Let $L_\varepsilon$ be the infimum of these heights over all finite stacks, including the empty one. The seed has $m\ge a^4$. If $a>0$ then
$$
 \min_i D_i\le(2M/c_*)a^{1-4\lambda}\le 2M/c_*.
$$
For $a=0$ the minimum is zero. Thus $A/(C_0B)\le L_\varepsilon\le C=2M/c_*$ independently of $K,\varepsilon$. This uniform upper bound lets the seed's prescribed full-support component approach zero on simplex faces.

## A common marked law at the bottleneck

Here the regularized denominator satisfies the two head bounds
$$
 g'\ge\alpha g+(1-\alpha)\varepsilon^\lambda,\qquad
 g'\ge\alpha^\lambda g .
$$
The first uses concavity and $m'\ge\alpha m$; the second uses $\varepsilon+\alpha m\ge\alpha(\varepsilon+m)$. Choose $1-\varepsilon^\lambda/B<t_1<t_2<1$. The [regularized saddle proof](CODEX_CLASS_ATTACK__BALANCED_DEBTS_ON_AN_ACTUAL_JOINT_EXIT_LAW.md) then applies at fixed $\varepsilon,K$. Details of the changed final estimate follow.

At an unconstrained head, $d_i'\le[1-t(1-\alpha)]d_i$, so each $D_i$ is nonincreasing and contracts strictly, uniformly away from a blank head when positive. Floors of size $s$ add $O_\varepsilon(s)$ to this estimate. Choose a shortfall at most $s^3$ from the infimal height. Prepend an unconstrained $t_1$ head, then a $t_2$ head giving total floor $s$ to owners within $s^2$ of the largest input $D_i$, using normalized positive excesses and a continuous cutoff vanishing at small minimum, as in the linked proof. In the longer stack some output has minimum at least $L_\varepsilon$. Its original input minimum is at most $L_\varepsilon+s^3$. Along a compact subsequence both extra heads tend to blank by the two contraction estimates and the positive lower height. On the first blank the assigned values $u_i+t_1d_i$ are nonnegative, hence the actual blank head preserves the input; all four debts there are bounded away from zero since $g\ge\varepsilon^\lambda$. The second limiting assigned values are strictly positive since $t_2>t_1$. For all sufficiently small $s$ all actual caps choose Wait there and the physical hazards exactly equal the floors $q_i=sp_i$, $\sum p_i=1$.

If the spread of input $D_i$ to the second head is at least $s^2$, a minimum owner has zero hazard. Its output debt is $\alpha d_i$. The first bound for $g'$ makes its output relative debt at most
$$
 (L_\varepsilon+s^3)\alpha/[\alpha+(1-\alpha)\varepsilon^\lambda/B]<L_\varepsilon
$$
since $1-\alpha=s+O(s^2)$. This contradicts the chosen output. Thus each second-head input has $D_i\le L_\varepsilon+s^2+s^3$, and all four converge to $L_\varepsilon$. Write $Q_i,P_i,H_i$ for its immediate quit offer, unconditional rival-exit reward from waiting, and rival survival. On this head
$$
 \alpha d_i+s p_i(P_i+H_i b_i-Q_i)=d'_i
 \ \ge\ L_\varepsilon c_i g'\ \ge\ L_\varepsilon c_i\alpha^\lambda g .
$$
Subtract $\alpha L_\varepsilon c_i g$ and use the $O(s^2)$ input upper error. Since $(\alpha^\lambda-\alpha)/s\to1-\lambda$ and the parentheses tend to $b_i$, at the limit
$$
 d_i=L_\varepsilon c_i g,\qquad p_i b_i\ge (1-\lambda)d_i .
$$
In particular $b_i>0$ and $\sum_i d_i/b_i\le(1-\lambda)^{-1}$. Taking $\varepsilon\downarrow0$ preserves these relations, $L\le C$, and $d_i=L c_i m^\lambda$ with $\sum_i d_i\ge A$. Hence $m\ge[A/(C C_0)]^{1/\lambda}=\gamma$. Every such state has $d_i\ge A c_i/C_0$, independently of $K$.

Finally send $K\to\infty$ and extract one limit of all the countably many ordered-statistic coordinates, the coalition law, payoffs and caps. For each fixed $k$ the selected states with $K\ge k$ had $m_{1:k}\ge m_{1:K}\ge\gamma$. Compact metrizability gives a diagonal sequence of actual approximants on which $m_{1:k}\ge\gamma/2$ eventually for every $k$, and the attainment result gives one ordered list of dates for all fifteen coalitions at each specified length. In fact the $K$-th approximant may be chosen for the first $K$ requirements together. The bound $d_j/b_j\ge A c_j/(M C_0)$ lets us choose $\lambda>0$ so that
$$
 (1-\lambda)^{-1}-1<\min_i\sum_{j\ne i} A c_j/(M C_0).
$$
Then $d_i/b_i<1$ simultaneously, giving all four $u_i>0$. The positive mark bound can tend to zero as $\lambda\downarrow0$. The proof does not give the exact harmonic constant one together with a fixed positive mark, or a fixed integer location for even the first marked date.

## What the physical marks say about a crossed-pair price

A preselected price can be used throughout the proof, including a maximizing price of the [one-debtor crossed-pair problem](CODEX_CLASS_ATTACK__ONE_DEBTOR_AT_A_CROSSED_PAIR_PRICE_MAXIMUM.md) on the strict matching class. The balanced-debt objective gives a different physical minimization. Sending the three other units to zero can force their regrets to zero, but the explicit lower bound for the common-date marks then tends to zero. Opposite best-response directions can coexist with the same-price, full-support date requirement even when all three other owners are exactly obedient, as this calculation shows.

Let $01,23$ be mates with singleton rewards $3$ toward a mate and $-1$ toward a crossed owner; own and perpetual rewards are zero. Row 0 has every higher reward zero. For each $i=1,2,3$ set $Z_i(\{i,j\})=G_{ij}$ for $j\ne i$ and all other higher entries of that row to zero. The marked joining reward is $J=Z_0(02)=0$. Everyone chooses date 1 or 2; their respective date-1 probabilities are $(1/2,r,1/2,1/2)$. On date 1 a waiting rival $i\ne0$ receives $G_{ij}$ if precisely $j$ stops and zero on multi-opponent exits. Its quitting action pays the identical quantity on each of these events. If no opponent stops, all three rivals will quit on date 2 and either action then pays zero; quitting alone on date 1 also pays zero. Thus all three rivals are exactly obedient. For owner 0, date 1 pays zero and every later offer pays $(5r-2)/4$. At $r=1/5$ and $r=3/5$ its debt is $1/8$ in both cases. At the former its unique maximizing date 1 strictly increases the probability of pair $02$; at the latter all maximizers strictly reduce it. Indeed its pure pair probability is $(1-r)/4$ on date 1 and zero elsewhere. Both prescribed laws put mass at least $1/40$ on each of the fifteen first coalitions on the very same first date. A pure grand opening is an equilibrium of this table, so these are not counterexamples or positive global price minima. They isolate the missing common-source extremality in an attempt to derive a contradiction just from the signed mark and three rival obedience conditions.

The marked dates can belong to the constrained seed, and an arbitrarily long prefixed family can contain many small imposed hazards. No genuine Nash continuation or decreasing sequence of total terminal regrets follows from the marked dates alone. A class-wide proof would need an additional argument connecting extremality to a physical return.
