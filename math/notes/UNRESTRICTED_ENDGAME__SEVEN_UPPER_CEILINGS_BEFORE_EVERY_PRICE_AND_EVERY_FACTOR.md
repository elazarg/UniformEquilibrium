# Seven upper ceilings before every passive price and every row factor

Use three cyclic core players and an observer $o$. For each core $i$, let $n$ and $p$ be its next and previous players. Write $G_{ij}$ for the singleton receipt to $i$ from $j$ less $i$'s own singleton receipt. Use the same centering for higher passive receipts $Z_i(S)$. Suppose each core has some other core donor paying it a strictly negative singleton, and the observer has some core donor paying it a strictly negative singleton. All 21 hard strict singleton sign classes have such a simultaneous placement. The permissible observers and exact sign replay appear in the [core-placement table](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md).

**Theorem.** Fix a singleton matrix with this placement and any seven finite real upper ceilings. One ceiling is assigned to $Z_i(no)$ in each core row. The other four are assigned to the three pair and one triple passive receipts in row $o$. There exists a strictly signed joining direction of role word 37203044 such that the original signed game admits a uniform-equilibrium payoff for every choice of all sixteen higher passive receipts satisfying these seven inequalities and every vector of strictly positive row multipliers $K_i$. All nine other higher prices are arbitrary, all sixteen prices have unrestricted lower tails, and the multipliers have no ratio bounds. The direction uses the numerical singleton entries and ceilings. It precedes all actual prices and factors. Own singleton levels are arbitrary.

Use the normalized direction, change of odds, and proper conditional sure-observer product in the [four-factor construction](CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH.md). In normalized order $n,p,np,o,no,po,npo$ the core joins are
\[
 (-1,-.5,.15,1,1,.5-s(1+\gamma_i),-1.5).
\]
The observer's joining coefficients for one, two and three cores are respectively $1,-s,\ell$. Choose in advance a compact parameter neighborhood of $(s,\gamma,\delta,\ell)=(1,0,0,0)$ as in that construction, shrinking so $s\in(.95,1.05)$, $\gamma_i,\delta<.01$. Only positive $\gamma_i,\delta,\ell$ will be used. For sufficiently small such parameters the smooth choice $s=s(\gamma,\delta,\ell)$ makes the observer's sure threshold exactly $-\delta$ at its unique proper rival product. A sure core $i$ has an opening with its next rival quiet, previous rival at odds $1/s$, and observer at odds one. Its own threshold there is exactly $-\gamma_i$. A threshold $c$ in these units requires an original centered child refusal cap at most $K_i c$.

Let $G_{oj}=-g_o<0$. Choose $H_o>0$ large enough that the positive parts of its three singleton receipts and four higher ceilings divided by $H_o$ are at most $.04$. Increase the physical odds of donor $j$ to $k u_j$, where $k\ge1$ and $1/k<g_o/(2H_o)$. The other players retain odds $u_l$. Write $k_j=k$ and $k_l=1$ otherwise. Divide each physical joining coefficient against a rival set $S$ by $\prod_{l\in S} k_l$ so that its odds polynomial stays unchanged. On conditioning a rival equation on a sure owner $i$ the additional factor $1/k_i$ is common and positive. Choose a sufficiently small $0<\delta<g_o/(2H_o)$. The sure observer opening followed on refusal by donor $j$ alone pays all $K_o\le H_o$, since its centered child cap is $-g_o+K_o/k<-K_o\delta$.

For each core choose $H_i>0$ such that the absolute values of its three foreign singleton receipts and the positive part of its single ceiling divided by $H_i$ are at most $.2$. If $G_{ij_i}=-g_i<0$ for a core donor, choose a sufficiently small $0<\gamma_i<g_i/H_i$. Since the join against that donor is negative, prescribing the donor on refusal pays the sure-$i$ opening whenever $K_i\le H_i$. Hence assume all $K_i>H_i$. The choices of $\ell,s$ below use none of the sixteen actual higher passive prices or multipliers.

## Bounds supplied by failure of the four sure openings

Write $D_i(S)$ for the physical joining direction after the change of odds. A sure opening of the prescribed type for owner $i$ can use any certain nonempty rival set $S$ on refusal. The owner's best centered child receipt there is exactly $Z_i(S)+K_i\max(0,D_i(S))$, where $Z_i(\{j\})=G_{ij}$. If all these sure openings fail to meet their thresholds, for every nonempty rival set we have
\[
 Z_i(S)/K_i>-c_i-\max(0,D_i(S))\ge-1.01,\qquad
 c_o=\delta,\quad c_i=\gamma_i\ (i\ne o).
\]
Indeed every positive physical direction is at most one. Thus all normalized conditional passive means $\mu_i$ exceed $-1.01$. The observer also has $\mu_o\le.04$ by its four ceilings and the singleton bounds. Furthermore $\lambda_i=Z_i(np)/K_i>-.3$ for every core because $D_i(np)\le.15$.

## Choice of the shooting threshold from the ceilings

With $a=u_n,b=u_p$ and observer odds $t$, let $J_i=A_i+tB_i$ be the normalized joining numerator. Here
\[
 B_i(a,b)=1+a-[s(1+\gamma_i)-.5+1.5a]b .
\]
On $0\le a\le3$ this is uniformly strictly positive for $b=0$ and strictly negative for $b=3$ in the whole small parameter neighborhood. The $A_i$ are bounded on the core cube $[0,3]^3$. Choose a finite $T\ge1$ such that for all $t\ge T$, $J_i(a,0,t)>.3$ and $J_i(a,3,t)<-2$. At $b=0$ all nonempty rival coalitions belong to $\{n,o,no\}$ so $\mu_i\le.2$ on this face. At $b=3$ the sure-opening bound gives $\mu_i>-1.01$. This proves the opposite strict signs of $J_i-\mu_i$ for all three assigned coordinates with no upper price bound on any other core entry.

At a simultaneous core root on $t=T$ write
\[
 W_i=k_na+k_pb+k_nk_pab+T(1+k_na)(1+k_pb).
\]
The core equation is $J_iW_i=\lambda_i k_nk_pab+N_i$, where $N_i\ge-1.01W_i$ by the sure-opening bound. Thus $\lambda_i k_nk_pab\le(\sup|J_i|+1.01)\sup W_i$. The suprema use only $T,k$ and the compact direction neighborhood. Choose $L>1$ so large that when all $\lambda_i\ge L$, every pair product of core odds at such a root is small enough for $J_o>.09$ whenever $v=\max_j u_j\ge1/4$. In fact $J_o\ge v-3(1.05)\max_{j\ne j'}u_ju_{j'}$. On $1/8\le v\le1/4$ one already has $J_o\ge(1-1.05v)\sum_j u_j>.09$. These positive signs hold uniformly for all actual prices, including unbounded negative prices, because in this case the failure of sure openings supplies their lower bounds.

Choose $\eta>0$ so small that $.15-1.5\eta-\eta^2(L+.4\eta)>0$. Choose $0<\ell<.1\eta$ sufficiently small for the implicit parameter neighborhood, and take $s=s(\gamma,\delta,\ell)$. This fixes the direction.

## Completing the game at each input

If any calibrated sure opening pays, use it. Otherwise use the bounds above. When some $\lambda_i\le L$ apply the reciprocal-odds cube $[0,.2]^3$ from the four-factor construction. The core equations with $z=1/u$ have left sides
\[
 .15-z_p-.5z_n-z_nz_p
 \frac{\lambda_i+(G_{in}/K_i)z_p/k_p+(G_{ip}/K_i)z_n/k_n}
      {1+z_p/k_p+z_n/k_n}.
\]
The opposite signs on $z_p=0,.2$ use just $\lambda_i>-.3$ and the absolute singleton bounds. Thus a projected fixed point has all odds greater than five. For a row with $\lambda_i\le L$ its two rival reciprocals cannot both be at most $\eta$ by the choice of $\eta$. The corresponding grand term in $J_o$ is at most $.1$ times one pair product, the singleton sum at most $.2$ times the pair sum, and each pair exceeds 25. Thus $J_o<-30<\mu_o$ and the observer waits.

Suppose all $\lambda_i\ge L$. At the unique sure-observer rival product, let $\mu_o^s$ be its actual normalized conditional passive mean, computed using the physical odds. If $\mu_o^s\le-\delta$ the sure observer works by repeating those rivals on refusal. Indeed its forced immediate Quit offer in normalized units is a convex combination of $\mu_o^s$ and the sure threshold $-\delta$; independent repetition and geometric rival absorption bound all stopping deviations by the larger offer. Otherwise the true observer comparison $J_o-\mu_o$ is strictly negative at that product. For the actual finite input, multiply each core residual by $W_i/t^2$. As $t\to\infty$ this converges uniformly on $[0,3]^3$ to $(1+k_na)(1+k_pb)B_i(a,b)$. All passive coefficients are finite at this stage. By compactness and uniqueness, at some finite $U>T$ every simultaneous core root on $t=U$ has a strictly negative actual observer comparison and $v>1/4$. This particular $U$ may depend on all sixteen prices and the actual factors.

On the full box $[0,3]^3\times[T,U]$ use the three continuous core comparisons assigned cyclically to $u_p$. For the observer use a field equal to one below $v=1/8$, equal to $J_o-\mu_o$ above $v=1/4$, and linearly interpolating the two on the intervening annulus. The annulus lower bound and $\mu_o\le.04$ make both interpolands positive there. At $t=T$ the field is positive at every simultaneous core root, and at $U$ it is negative at all such roots. Brouwer's theorem on the projected map gives an interior joint zero, where every comparison is the true one. All four actors are proper. After any unilateral deletion the rivals have geometric absorption. The stationary comparison therefore pays the original signed uniform-equilibrium payoff, with no restrictions on the own singleton levels.

For each fixed completed table the strictly positive slacks also allow the [large-factor exclusion of approximate sure openings](CONSTRUCTIVE_FIN4__FOUR_PROPER_ACTORS_WHEN_ALL_THREE_CORE_PAIR_PRICES_ARE_HIGH.md). The exclusion thresholds may depend on all sixteen realized prices. Choosing the direction after just seven upper ceilings is the separate all-scale existence assertion proved here. It leaves open a game with an independently prescribed joining direction and magnitude ratios.

## Removing the three core ceilings

Constructive's projected map on the three cores' own probability coordinates also works for the redesigned all-scale direction above. **Only the four observer upper ceilings are required.** All twelve higher passive core receipts are unrestricted. Take $H_i$ from its three singleton magnitudes alone. Keep the other low openings, choices of $k,\delta,\gamma$, and sure-failure lower bounds. Replace the lower shooting endpoint by the observer odds $T=1/4$, using the following compact probability domain for the three core variables. Its endpoints permit a core to be quiet or sure.

For a core actor, let $H$ be the probability its rivals are all quiet and let $N$ be the expected centered passive receipt on nonempty rival events divided by its row multiplier. Let $D$ be the expected physical joining direction with the blank term zero. The continuous field $(1-H)D-HN$ is the appropriately weighted difference between the immediate Quit reward and the conditional passive mean. For $H<1$ its sign is the true stationary comparison. For $H=0$ it equals $D$. Project after adding this field to the owner's own physical quitting probability. All core fixed-point coordinates satisfy the ordinary action inequalities, including at zero and one. The positive observer odds ensure $H<1$ for every core.

On $t=1/4$ the normalized finite-odds numerator is
\[
 J_i=.25-.75a+(-.5+e_i/4)b-.225ab,\qquad e_i=.5-s(1+\gamma_i)\in(-.7,-.3).
\]
If a core is sure, every other core strictly waits regardless of the third core. Indeed the coefficients of its sure-core odds are $-.75-.225b$ or $-.5+e_i/4-.225a$; at a second sure rival the joint coefficient is $-.225$. Thus precisely this single core fires and the observer strictly wants to join it. With a single positive finite core odds $a$, the observer numerator is $a$. If exactly two core actors are proper, take the one whose only positive core rival is its previous neighbor of odds $b$. Its conditional mean is at least $-.2$, since its rival sets $p,o,po$ have two controlled singleton receipts and the joining direction at $po$ is negative, implying $Z_i(po)/K_i>-\gamma_i$. Indifference gives $b\le.45/.575<.783<1/s$. Thus $J_o=a+b-sab\ge\min(\max(a,b),1/s)$. At the all-proper core roots the sure-failure lower bound $\mu_i>-1.01$ forces all core odds below $1.26/.575<2.2$. Also $\lambda_i k_nk_pab\le1.26\sup W_i$ because the other passive terms are at least $-1.01W_i$ and $J_i\le.25$. The supremum here uses the compact normalized core odds box $[0,2.2]^3$, the fixed $k$ and $T=1/4$. Thus for all $\lambda_i\ge L$ a common sufficiently high finite $L$ gives $J_o>.09$ at all these roots with $v\ge1/4$, before any actual higher prices.

Use the same modified observer field as above in normalized odds near blank, taking it equal to the continuous probability comparison $(1-H_o)D_o-H_oN_o$ where $v\ge1/4$, with $H_o$ here denoting the blank probability against the observer. This agrees in sign with $J_o-\mu_o$ at every finite nonblank core product. Interpolate on $1/8<v<1/4$ directly to that probability comparison, which is strictly positive on the annulus by $J_o>.09$ and $\mu_o\le.04$. At a core sure boundary it equals the conditional join, strictly positive on the singleton-sure products occurring at the lower endpoint. At $t\to\infty$ the true-owner core probability fields converge uniformly on the entire physical probability cube to the conditional sure-observer joining fields. Every limiting core response is then the unique proper response to a sure observer, by the odd-cycle argument in the four-factor construction. Thus the same repeated-rival alternative or negative upper guard at finite $U$ applies. A fixed point has a proper observer and at least one positive core, since the modified observer field is strictly positive near a quiet core triple. Every unilateral deletion leaves some positive stationary rival hazard, which suffices for the signed payoff, including when some core actors are quiet or sure. Once $L$ is fixed choose $\eta,\ell,s$ as above and retain the reciprocal-odds branch for $\min\lambda_i\le L$. The one direction, chosen from $G$ and the four upper ceilings, therefore covers the whole positive four-factor orthant at every allowed passive table. The finite $U$ still uses realized prices. The large-factor sure-opening exclusion in the source applies independently to every fixed completed table.

## Unrestricted observer prices on unbounded sectors of the three core prices

Keep the same direction, with $0<\ell\le.005$. The following separate exclusion does not require any of the four observer ceilings. For every positive multiplier vector and arbitrary higher passive data, write $\lambda_i=Z_i(np)/K_i$. Failure of a signed uniform payoff forces
\[
 \lambda_i>.06/\ell^2,\qquad
 \frac{\lambda_n\lambda_p}{\lambda_i}>.05/\ell^2
 \quad\text{for each of the three cores }i.
\]
Thus whenever the three prices are positive and $\lambda_i\ge20\ell^2\lambda_n\lambda_p$ for at least one row, every choice of the other thirteen higher prices is paid. This includes sectors with $\min_i\lambda_i$ tending to infinity. For this assertion alone one may take $k=1$, any sufficiently small positive $\delta$, $\gamma_i$ satisfying the low-core guards from $G$, and any sufficiently small positive $\ell$, followed by $s=s(\gamma,\delta,\ell)$. No observer magnitude or monetary receipt need precede this choice. The assertion also applies to the directions already selected using four upper ceilings even at observer data exceeding those ceilings.

In fact the low-core guards let us assume $K_i>H_i$ for all three cores, so their normalized singletons have absolute value at most $.2$. Failure of every prescribed sure opening, including the observer's, implies all normalized passive receipts exceed $-1.01$ and each $\lambda_i>-.3$. No low-observer guard is needed. The reciprocal cube therefore produces a proper three-core contact with each normalized odds $x_i>5$. Let $a=x_n$, $b=x_p$. If its observer can wait the game is paid. Otherwise its joining numerator strictly dominates its normalized passive mean and hence exceeds $-1.01$. Division by $x_0x_1x_2$ gives
\[
 \ell>s\sum_i x_i^{-1}-\sum_{i<j}(x_ix_j)^{-1}
        -1.01/(x_0x_1x_2)>.73\sum_i x_i^{-1}.
\]
For the final bound use $s>.95$, $\sum_{i<j}(x_ix_j)^{-1}<.2\sum_i x_i^{-1}$, and $1/(x_0x_1x_2)<(.04/3)\sum_i x_i^{-1}$. Every $x_i>.73/\ell\ge146$. The exact core equation gives
\[
 \frac{\lambda_i}{ab}=
 \left(1+\frac1{k_na}+\frac1{k_pb}\right)
       \left(.15-\frac1b-\frac{.5}a\right)
 -\frac1{ab}\left(\frac{G_{in}/K_i}{k_pb}+\frac{G_{ip}/K_i}{k_na}\right).
\]
Since $k_j\ge1$, the absolute value of the final term is less than $.4/100^3$, the first positive factor is less than $1.02$, and the second exceeds $.135$. In particular $.13<\lambda_i/(x_nx_p)<.16$. This gives $\lambda_i>.13(.73/\ell)^2>.06/\ell^2$. Multiplying the bounds in rows $n,p$ and dividing by row $i$ similarly gives $\lambda_n\lambda_p/\lambda_i>(.13^2/.16)(.73/\ell)^2>.05/\ell^2$. The remaining simultaneous large, comparatively balanced prices are still compatible with these necessary inequalities.

For the same direction the far positive tail of **each** observer higher price is also covered. Let $C$ denote the core triple. At any remaining failed table the four normalized prices necessarily satisfy
\[
 \frac{Z_o(C)}{K_o}<23\ell\sqrt{\lambda_0\lambda_1\lambda_2},\qquad
 \frac{Z_o(C\setminus\{j\})}{K_o}<62 k_j\ell\lambda_n\lambda_p
 \quad(\{n,p\}=C\setminus\{j\}).
\]
All four prices exceed $-1.01K_o$ by the sure-observer refusal test. Thus after fixing the three positive core prices and actual four multipliers the possible observer price vectors lie in an explicit bounded box. The nine other higher core prices remain entirely free. A prescribed observer upper ceiling was unnecessary to derive either bound.

Indeed at the reciprocal root let $V=x_0x_1x_2$. Its observer joining numerator is at most $\ell V$ since the singleton sum is smaller than the pair loss. The sum of the nonempty physical odds monomials is at most $V(\prod_j k_j)(1+1/146)^3<1.03V\prod_jk_j$. Thus in the conditional passive mean the triple weight exceeds $1/1.03$ and a pair missing $j$ has weight greater than $1/(1.03 k_jx_j)$. Every other term in that mean has receipt at least $-1.01$. Failure of the quiet observer guard therefore gives respective upper bounds $1.03(\ell V+1.01)$ and $1.03 k_jx_j(\ell V+1.01)$. The odds lower bounds give $\ell V>.73^3/\ell^2>15{,}000$, so the additive $1.01$ costs a factor smaller than $1.001$. From $.13x_nx_p<\lambda_j$ we have $V<\sqrt{\lambda_0\lambda_1\lambda_2}/.13^{3/2}$ and $x_jV<\lambda_n\lambda_p/.13^2$, giving the displayed constants.
