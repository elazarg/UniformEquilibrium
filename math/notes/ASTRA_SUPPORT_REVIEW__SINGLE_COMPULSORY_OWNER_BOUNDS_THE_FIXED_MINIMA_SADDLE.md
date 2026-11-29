# A one-owner hazard floor bounds the saddle between fixed sole-debt minima

Ordinary mathematics, [independently reviewed](../feedback/ASTRA_SUPPORT_REVIEW__SINGLE_COMPULSORY_OWNER_BOUNDS_THE_FIXED_MINIMA_SADDLE__BY_ASTRA_FOUR_COLUMNS.md). In a finite native quitting game let $K$ be the compact closure of absorbing prescribed-payoff and full unilateral-cap pairs. Assume the sum of debts on $K$ is bounded below by $A>0$. Choose any specified minimizers $X_h$ and $X_k$ on two nonempty sole-debt faces for distinct players. Write $m_h,m_k$ for their positive sole debts. Normalize the two debt units by $m_h,m_k$. Let $L$ be the least height $\max\min(d_h/m_h,d_k/m_k)$ of a compact connected set in $K$ containing both specified points and keeping all remaining players obedient.

The [specified-endpoint saddle](ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS.md) gives a point of each minimizing bridge with $d_h/m_h=d_k/m_k=L$, nonnegative outsider payoffs, positive $u_h,u_k$ and $u_hu_k\ge d_hd_k$. This application uses positive row scaling on the entire native table, which preserves all maximizing actions and specified minimizers. Here the same saddle satisfies **$L<1$**, with the explicit price below. Thus both balanced debts are strictly below the corresponding specified sole debts simultaneously. This does not make either endpoint interchangeable with the balanced state.

## Force only one player

Use $b=b_k(X_h)$ and let $W$ be the maximum of zero and all withdrawal increments $Z_k(T)-Z_k(T\cup\{k\})$ over nonempty rival sets $T$. For $H\in[0,1]$ write $B(H)=Hb+(1-H)W$. Then
$$
 L\le U_{h\to k}:=\max_{0\le H\le1}\frac{H B(H)}{m_kH+B(H)}
 \le \frac{\max(b,W)}{m_k+\max(b,W)}<1,
$$
with a zero value assigned at a vanishing denominator. The reverse orientation supplies a second ceiling, using $b_h(X_k)$, $m_h$ and the withdrawal increments of $h$.

Over $X_h$ require only $k$'s hazard to be at least $t$, rising from zero to one. Every other player best responds to the actual true cap at the prescribed product head. At a positive floor $k$ must strictly prefer Wait and play $q_k=t$. Otherwise all players would best respond without the floor, and a nonblank row would lower sole debt $m_h$ by its joint-survival factor. At zero floor only blank is possible and all caps at $X_h$ are nonnegative, including $b$. Write $H$ for rival survival at this root. From the true cap recursion, the only possible output debts satisfy
$$
 d'_h=(1-t)Hm_h,\qquad
 d'_k=t(W_k^{root}-Q_k^{root})\le t B(H).
$$
Indeed the unnormalized withdrawal gain is $Hb$ plus the sum of the nonempty rival-set withdrawal increments times their actual probabilities. For fixed $H$, the smaller of $(1-t)H$ and $tB(H)/m_k$ is at most $HB(H)/(m_kH+B(H))$ by intersecting the two affine functions. This also covers the zero endpoints. In particular the estimate concerns the true hazards and pays the loss caused by forcing a player who actually prefers Wait.

## Change of tail when just one player is sure

A single release over $X_h$ reaches an unspecified sole-$k$ point at $t=1$. Complete the comparison by a middle interval with $k$ sure, then lower its floor from one to zero over $X_k$. On this last interval all players other than $k$ are unrestricted and had zero tail debt, so $d'_h=0$ identically. At the middle interval keep $k$ sure and linearly vary its cap annotation between $b_k(X_h)$ and $b_k(X_k)$. The continuation annotations of the other players can also be interpolated there for the projected equations; every one faces a sure rival, making those annotations irrelevant. At either end of the slab the unique unconstrained Nash root is blank and reproduces the exact chosen pair.

Every scalar cap used on the middle interval is physical. Take absorbing clock-profile sequences approximating $X_h$ and $X_k$. For each matched pair of approximants put the rival clock laws on the common calendar $\mathbb N\cup\{\mathrm{Never}\}$. Independently for each rival take the convex combination of its two private clock laws at parameter $v\in[0,1]$. This remains a product prescription, realizable by the usual conditional hazards. The product rival law changes by total variation at most the number of rivals times $|v-v'|$, by a coordinatewise coupling. Each prescribed replacement payoff changes by at most twice its absolute reward bound times this distance, uniformly over every response, including Never. Taking the full supremum gives the same continuity for player $k$'s cap. The intermediate value theorem realizes every scalar between the two approximating endpoint caps even if the cap function is nonmonotone. Approximating an intended intermediate limit by the same affine interpolation of the approximating cap values therefore suffices. No common choice of the private mixing parameters across scalars is required. With a sure $k$ prefix the prescribed profile always absorbs even if a mixed tail itself fails to absorb. If the input approximants have all clocks surely finite, the mixed rival laws retain that property, and $k$'s own tail can be given a finite clock without altering its cap.

Apply the projected hazard residual from the [compulsory-pair proof](ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS.md) on this three-interval slab. Clip all hazard inputs to their allowed intervals before evaluating the offers, including in its ambient extension. With the annotations interpolated the residual is continuous, its slice degree is one, and a compact connected component meets both end slices. The physical output map on its zero set is continuous: on the middle interval all prescribed survival terms vanish, the sole possible continuation cap is the specified scalar for $k$, and the preceding construction realizes each output in $K$. On the two flanks use absorbing approximants of the corresponding specified tail. Throughout the middle interval and return flank the height contribution vanishes, because $d'_h=0$. Thus the entire connected image gives the asserted bound on the fixed-endpoint optimum, without assuming that anchor equilibria are unique or connected.

## Size and scope of the improvement

The elementary closed form is $U_{h\to k}=b/(m_k+b)$ when $W\le b$ or $b^2\ge m_k(W-b)$. In the remaining case put $a=W-b>0$. In the open interval the derivative of the fraction has the sign of $B(H)^2-m_kaH^2$. Its maximizer solves $B(H)=H\sqrt{m_ka}$ and yields $U_{h\to k}=W/(\sqrt{W-b}+\sqrt{m_k})^2$. The endpoint $H=1$ gives the first formula. All these estimates use an upper bound on withdrawal rewards conditional on a nonempty rival set, rather than treating a selected positive rival payment as an automatic cap.

For a numerical contradiction the independent lower bound is $A/(m_h+m_k)\le L$. Since $m_i\ge A$, the coarse ceiling alone need not violate it; large higher rewards can also weaken the refined one. The proof provides a saddle with an absolute two-coordinate improvement and positive payoffs, while its other players stay obedient. Converting those two positive debts to full obedience still requires a physical return or a further source inequality.

## Four normalized debts simultaneously below their sole minima

Assume all four sole-debt faces exist. These hypotheses hold under hypothetical failure throughout the [21 strict singleton classes](ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS.md#scope-over-the-strict-singleton-census). Choose any specified minimizer $X_i$ on each face, with positive sole debt $m_i$. Scale the entire reward coordinate $i$ by $1/m_i$ and use tildes for the resulting quantities. Fix a starting owner $h$. For $i\ne h$ define
$$
 C_i=\max\big(b_i(X_h),\max_{T\ne\varnothing,\ i\notin T}
 [Z_i(T)-Z_i(T+i)]_+\big).
$$
These constants use original units. In fact $C_i\ge m_i$: force just $i$ surely over $X_h$ and choose the other players' Nash row. This is a sole-$i$ physical output with debt at most $C_i$ and at least $m_i$.

Let $\rho_h$ be the unique root in $(0,1)$ of
$$
 x=\prod_{i\ne h}(1-xm_i/C_i).
$$
There exists a physical state whose debts satisfy $d_i/m_i=L$ for all $i$, with
$$
 \frac{A}{\sum_i m_i}\le L\le\rho_h<1,\qquad
 u_i>0,\qquad \sum_i d_i/b_i\le1 .
$$
One may select $h$ giving the smallest upper bound. The state can depend on this choice.

**Single-tail simplex seed.** For simplex parameter $z$ use only $X_h$ as the tail. Give owners $i\ne h$ minimum root probabilities $z_i/\max_j z_j$, and leave $h$ unrestricted. Use all constrained Nash roots priced at the actual caps. If $z_i=0$, owner $i\ne h$ is unrestricted and inherits zero debt; if $z_h=0$, a different owner is sure, annihilating $h$'s inherited debt. Thus every seed solution has zero debt off the support of $z$. Every solution is a physical product prefix. With joint root survival $\alpha$ the seed debts satisfy
$$
 \widetilde d'_h=\alpha,\qquad
 0\le d'_i\le q_i C_i \quad(i\ne h).
$$
For the second inequality a positive debt requires strictly preferring Wait while choosing the imposed floor. Its gain is at most $C_i$, independently of which other players are forced. Putting $D=\min_i\widetilde d'_i$, one has $D\le\alpha\le\prod_{i\ne h}(1-Dm_i/C_i)$. Here $D\le1$ since $\alpha\le1$, and $C_i\ge m_i$ ensures nonnegative factors throughout $[0,1]$. The product is continuous, nonincreasing, equals one at zero, and is strictly less than one at one, so $D\le\rho_h$ for the entire seed family, before any later selections.

**Why the finite-stack saddle proof applies.** Work in the scaled game and allow the unconstrained virtual-cap Nash heads and small continuous forced floors of the [four-equal-debt construction](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md), keeping its force zero when the minimum debt is zero. Replace its complementarity-race equations with this single Nash seed residual. For each finite stack include $z-\operatorname{proj}_\Delta(z-\widetilde d^{out})$, every seed hazard residual and every later head residual in one system. Seed floors extend continuously by evaluating them on projected $z$. Outputs off the true cube can be computed by clipping hazards. All projected outputs stay in fixed compact cubes or the simplex as their maps deform to constants; the coupled degree is one. At an actual zero the seed face-zero debts remain zero throughout all later heads. Therefore a boundary simplex solution would force every output debt to vanish, and is impossible. Each finite stack has a history with equal normalized output debts, hence height at least $A/\sum m_i$. Its height here is the maximum of the smallest normalized output debt over all its histories and seeds.

The infimum $L$ of stack heights lies below the empty-stack ceiling $\rho_h$. For clarity, take near-optimal stacks of height at most $L+s^3$ as $s\downarrow0$. Append an unconstrained head at fraction $0<t_1<1$ of the input debt above its assigned payoff, then a head at fraction $t_2\in(t_1,1)$ with total floor $s$ distributed among owners within $s^2$ of the maximum input debt, as in the cited proof. Use its cutoff near zero. Choose a history of the enlarged stack with final minimum at least $L$. Each unconstrained head contracts each debt by a factor at most $1-t(1-\alpha)$; the final floors add a uniform $O(s)$. Since the pre-extension minimum is at most $L+s^3$, both final heads tend to blank along a convergent subsequence and all three limiting minima equal $L>0$. The first blank makes all $t_1$-annotations nonnegative; the limiting $t_2$-annotations are therefore strictly positive, so all four final hazards equal their respective floors $sp_i$ and all true caps use Wait. If the input debt spread there is at least $s^2$, a minimum owner has zero floor and its output debt is exactly joint survival times its previous debt, strictly less than $L$ for small $s$ since $1-\alpha\ge s-O(s^2)$. Consequently every input debt is at most $L+s^2+s^3$ and their common limit is $L$. In the exact final cap identity the excess above inherited debt is $sp_i(W_i-Q_i)$ with limiting gain $\widetilde b_i$. Since the final debts are at least $L$, division by $s$ gives $p_i\widetilde b_i\ge L$ in the limit for all four owners. Each $p_i$ is strictly between zero and one, so $\widetilde u_i=\widetilde b_i-L>0$ and $\sum_i L/\widetilde b_i\le1$. Returning to original units proves the claim.

The global minimum of normalized maximum debt is at most $L$, so no sole-debt point attains that minimum. The constructed harmonic state need not attain it, and its ordinary debt sum is $L\sum_i m_i\ge A$. Simultaneously beating each separately constrained axis cost therefore gives no contradiction to the global positive-gap hypothesis.
