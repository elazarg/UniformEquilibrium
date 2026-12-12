# Two joining curves on word 1995675

Use the strict joining word 1995675 in physical labels 0,1,2,3. Its positive rival sets, by recipient, are respectively

    0: 1, 2, 12
    1: 0, 2, 3, 03
    2: 0, 1, 3, 03
    3: 01, 02, 12.

All other joins at nonempty rival sets are negative. Call 1 and 2 mates. For i among the mates let n be the other mate. Set m_i=d_i(n)>0, a_i=−d_i(0n)>0, b_i=−d_i(3n)>0, c_i=−d_i(03n)>0, and
$$
                  C_i(X,Z)=m_i-a_iX-b_iZ-c_iXZ .
$$
Here X,Z are the odds of 0 and 3. Fix any original singleton matrix on the hard branch, any own levels, and all sixteen passive prices.

**Sure-opening payoff test.** If either of the closed regions C₁≥0 and C₂≥0 in the nonnegative quadrant contains the other, the game has an original uniform-equilibrium payoff, furnished by sure openings to arbitrary accuracy. More precisely, failure of every such opening requires both C₂≥0>C₁ and C₁≥0>C₂ to occur at actual three-rival Nash products on the two original sure faces. In particular the two curves intersect at strictly positive, finite odds. This condition and the payoff conclusion on the excluded side hold before every singleton magnitude and every higher passive receipt. Arbitrarily negative singleton magnitudes are allowed provided each mate has a weakly hostile singleton donor, as on the hard branch.

To prove it, fix i sure and take a Nash product of the three remaining binary-action players. No rival can force 3 sure: 0 would strictly wait, n would then strictly wait against i and 3, and 3 would prefer to wait against i alone. Nor can 0 be sure: n would strictly wait whatever 3 does, making 3 strictly join against 0 and i, and then 0 strictly waits. Hence X,Z are finite. If n waits for sure, every nonempty realized rival coalition for i is in {0,3,03}, against which every join is positive. The nominal blank cap zero in native units is available to arbitrary accuracy by a repeated small hazard at a weakly hostile donor. Consequently the given sure-i product already pays i. The three rivals have exact first-date best responses and no continuation at a reached blank against i sure. This yields the original signed uniform payoff by a geometric punishment; it also works if all rivals wait.

If n acts then its necessary pure-Quit comparison against certain i is C_n(X,Z)≥0. If n is proper with odds y, i's own joining numerator is
$$
 d_i(0)X+d_i(3)Z+d_i(03)XZ+y C_i(X,Z).
$$
Every term outside the last is nonnegative. Thus C_i≥0 would again pay; if n is sure its own comparison for i is exactly C_i divided by the positive product denominator. Without a sure opening we must have C_i<0 in either case. Repeat with the mate sure to obtain the claimed two signs on the same two fixed curves. For strict crossing in the positive quadrant, first perturb either witness slightly to obtain strict opposite signs in both functions, possible by decreasing the ray length at any boundary equality and then perturbing the direction into the interior. Along each ray from the origin the two positive intercept lengths are continuous functions of the direction and both finite. Their order reverses between the two directions, hence at an interior direction the two intercepts coincide. Testing the nesting is just a comparison of the two graphs Z=(m_i−a_i X)/(b_i+c_i X) up to their horizontal intercepts; it never assumes equal coefficients.

The crossing is necessary for a no-sure table; it does not supply volunteer continuation values or a four-player equilibrium on the crossing side. The [complete counter-completions](FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md) include this word at each fixed singleton matrix and every fixed tuple of passive entries.

## A paid crossing-side exterior before all fifteen other passive prices

Use printed W9 with favorite pairs 12 and 03, and retain the word's signs above. Define, for i=1,2 and its mate n,
$$
 B_n(u)=-\frac{G_{i3}+uG_{i0}}{G_{in}}>0,\qquad
 M_{rt}=G_{rt}+\sum_{i=1,2}G_{ri}B_i(\mathbf1_{t=0})
                 -\mathbf1_{t=0}\sum_{i=1,2}G_{ri}B_i(0)
 \quad(r,t=0,3),
$$
where the diagonal singleton entries vanish. Thus B_i is affine, M_{r3}=G_{r3}+ΣG_{ri}B_i(0) and M_{r0}=G_{r0}+ΣG_{ri}B'_i. This is the ordinary Schur complement at the positive 12 core. Assume its diagonal entries are negative, off-diagonal positive, and determinant negative, as at the hard W9 matrices. Put U=−M₃₃/M₃₀>0 and J_i(n)=G_in+d_i(n).

The following further inequalities on singleton and joining data suffice:
$$
 G_{30}+d_3(0)\le0,\qquad
 d_0(1)B_1(U)+d_0(2)B_2(U)<G_{03},\qquad
 d_i(0)U<J_i(n)B_n(U)\quad(i=1,2).
$$
At each fixed such choice there is a finite upper cutoff for the price P₃(12), chosen **before all other fifteen higher passive receipts**, such that every larger P₃(12) yields an original uniform-equilibrium payoff. There is no zero-price requirement. This applies on the crossed side of the sure-opening test as well as the nested side. At every fixed hard W9 magnitude these inequalities themselves admit nonnested curves: first pick m_i and unequal ratios a_i/m_i,b_i/m_i so the horizontal and vertical intercept orders reverse. Keep those four strict signs while decreasing the independent positive singleton increments d_i(0) and d_0(1),d_0(2) enough, and make the independent negative d_3(0) more negative. The two-curve crossing by itself does not imply the additional inequalities.

Choose a repeating period consisting of a 12 pair date, an aggregate 3 solo of odds s>0, and one indivisible 0 solo of odds su with u≥0. Write x,y for the odds of 1,2 and w for i's mate odds. At the pair date its active centered value is J_i(n)w/(1+w). Indifference requires its next value to be d_i(n)w. The exact equations determining the two mate odds separately are
$$
 d_i(n)w(1+s)(1+su)
 =G_{i3}s(1+su)+G_{i0}su+J_i(n)\frac{w}{1+w}.
$$
Their derivatives in w at s=w=0 are −G_in on bringing everything left. The implicit function theorem gives smooth solutions x=sB₁(u)+O(s²), y=sB₂(u)+O(s²), uniformly on a neighborhood of [0,U]. In particular all three hazards in the core and 3 slot are proper at small s.

Requiring the 0 and 3 solos to pay zero on their assigned action fixes two prices:
$$
 P_0(12)xy=-G_{01}x-G_{02}y-G_{03}s/(1+s),\qquad
 P_3(12)xy=-G_{31}x-G_{32}y-G_{30}su(1+x)(1+y).
$$
Indeed 0's pair entrance value must be zero, its value at the 3 slot is G₀₃s/(1+s), and 3's value at the pair entrance must be −G₃₀su to make its value at the 0 slot zero. The values at actual absorption are the original centered rewards, plus each own shift in the signed game.

Here are the price-map details at the seam. Write T_r for the displayed required price, and N=T₃−T₀. Uniformly over the interval, sT_r tends smoothly to −(M_{r0}u+M_{r3})/(B₁(u)B₂(u)). At u=0 this pair of coefficients in order 0,3 is strictly negative, strictly positive. At u=U it is strictly negative, zero by the determinant inequality. Hence sN>0 uniformly on a small open enlargement of [0,U]. The map
$$
       (s,u)\longmapsto (1/N,\ T_3/N)
$$
extends smoothly at s=0. Its first component has positive s derivative and vanishes there. The second component at s=0 strictly decreases, with derivative bounded away from zero, since it is a fractional-linear function with nonzero determinant, positive at 0 and zero at U. For every sufficiently small e=1/N solve the first equation for s=s(e,u)>0 on the entire enlarged interval. The second component at that s still strictly decreases in u. Extend a short distance above U so its value there is negative. For a fixed large prescribed T₃, at u=0 there is a unique small s₀ with T₃(s₀,0)=T₃, since T₃(s,0) is a positive constant divided by s plus a smooth bounded remainder. Denote T₀(s₀,0) by B. When the prescribed T₀≤B one has N≥T₃−B and the small inverse e. At u=0, s(e,0)≤s₀ and thus T₃(s(e,0),0)≥T₃; at the far endpoint its required T₃ is negative. The intermediate value theorem supplies 0≤u≤U+ε at both prescribed prices. This covers even negatively divergent T₀/T₃ without exchanging the order of the cutoff and the second price. For T₀≥B use the same pair plus 3 solo at u=0, keeping 0 silent. At the seam all its comparisons hold as below; raising this passive price together with its paired participating receipt leaves the joining numerator unchanged and raises every assigned waiting continuation. Thus it remains quiet along the whole remaining half-line.

For completeness check the actual incentive inequalities. At the pair date 0's joining numerator is d₀(1)x+d₀(2)y+d₀(12)xy, strictly below its next value G₀₃s/(1+s) by the displayed bound, which also holds at U+ε for a small ε. Player 3's joining numerator is negative for small s by its negative singleton joins and positive x,y, so it waits for its own zero slot. During the 3 block player 0 has a nonnegative successor and negative join against 3, and hence waits. At the 0 slot player 3's assigned value is zero and its quit offer is (G₃₀+d₃(0))su/(1+su)≤0. For a volunteer i the quiet comparison at this indivisible slot is d_i(0)su≤J_i(n)w/(1+w), uniformly since B_n(u)/u is decreasing for u>0 and the inequality is strict at U. The volunteers' successor values throughout the preceding 3 solo block are at least their strictly positive entrance d_i(n)w: waiting through a portion with a strictly negative singleton receipt only lowers the value relative to the later value. Subdivide that block into finitely many same-owner trials preserving its aggregate survival until d_i(3) times every subtrial's odds is below this positive bound for both volunteers. Player 3 remains indifferent on every subtrial because its remaining value and final successor are zero. The order of the last two slots matters: a new 0 solo immediately following the pair would give zero continuation for 0 while it has strictly positive joining gains throughout the pure 12 face.

All other higher passive receipts are absent in the physical path and in its one-date comparisons. Every unilateral strategy still faces a recurring rival hazard, with a geometric bound for each selected finite period. The terminal Bellman verification and uniform finite-horizon limit therefore give the claimed signed payoff. On u>0 four owners act, with only 1 and 2 mixing on a common date; on u=0 only three act. This is a sufficient price exterior; the low and intermediate price transition remains open.

## Three large stationary odds with thirteen arbitrary higher prices

Fix any singleton matrix and all joins. Write h for a player with negative grand joining increment and let I be its three opponents. Suppose the one-date game among I when h surely quits admits a Nash product with no sure rival. Its finite odds y give the number B equal to the sum of d_h(S) times the product of y over S, over nonempty S contained in I. This assumption holds for h=3 in 1995675: 0 waits, and 1 and 2 each strictly favor joining 3 alone and strictly disfavor joining 3 together with the other. Their indifferent odds are finite and positive.

For each i in I let T_i be its passive receipt on the complementary pair jk in I and write e_i=d_i(jk), assumed nonzero. Put θ_i=T_i/e_i. There is R finite depending only on the singleton matrix and joins such that a signed uniform payoff exists whenever all θ_i are positive and θ_jθ_k≥R²θ_i for every i. The thirteen other higher passive receipts are arbitrary.

Indeed give I odds x and keep h quiet. Write S for the sum of the seven nonempty odds monomials, P for their sum weighted by h's passive receipts, and D for their sum weighted by its joins. Its stationary Wait guard is P≥SD. If this fails, repeating these same rivals after h refuses the sure opening gives best centered response at most max(P/S,(P+D)/(1+S))≤D by geometric absorption and the stationary Bellman equation. For all sufficiently large minimum odds D≤B, since D divided by the triple product tends uniformly to the strictly negative grand join. The prescribed sure opening then pays even with that refusal continuation. The rival Nash comparisons are unaffected by the continuation because h quits surely.

For active i the exact stationary equality at opposing odds u,v is
$$
 T_i=L_i(u,v)=(u+v+uv)(d_i(j)u+d_i(k)v+e_iuv)/(uv)-G_{ij}/v-G_{ik}/u .
$$
This follows by equating the centered waiting value to the joining numerator, or multiplying the Bellman equation by the rival blank denominator. Uniformly for arbitrary relative rates at large minimum odds, dividing by e_iuv gives 1+O(1/min(u,v)). Put X_i equal to the positive square root of θ_jθ_k/θ_i. In independent coordinates r_i in [1/2,2] take x_i=X_i times the square root of r_jr_k/r_i. Then x_jx_k=θ_i r_i. The residual L_i/T_i−1 is negative on r_i=1/2 and positive on r_i=2 for all sufficiently large R. Poincaré–Miranda gives a joint zero. At the root the sure alternative above or the three-owner stationary play yields an actual payoff at arbitrary signed own levels, since rival absorption is geometric in the stationary play and in the sole sure owner's punishment.

In 1995675 the prices in player order are P₀(12), P₁(02), P₂(01), with signs positive, negative, negative. Mixed signs outside this sector and triples violating a product inequality are unresolved by this construction. The earlier large joining-scale theorem also applies: both 1 and 2 have three positive singleton joins, so after fixing every price and the joining direction every sufficiently large common scale gives existence on each hard singleton matrix. This includes the sufficiently large common rescalings used to rule out every sure opening. Its cutoff depends on the prices. The present cutoff R depends on the joins, so the combination alone gives no uniform bound on simultaneous escape in prices and joining scale. [Joining matrix degree at large scale](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md)

## Three positive prices on the same coordinates

On printed W9 with mate pairs 03 and 12 the same thirteen unrestricted coordinates are compatible with a second, disjoint region. Fix any ε in (0,1/2). For all independently sufficiently large positive T₁,T₂ there is a signed uniform payoff at every
$$
 ε H ≤ T₀ ≤ (1−ε)H,qquad H=G_{01}T₁/G_{10}+G_{02}T₂/G_{20}.
$$
The threshold is chosen before the other thirteen prices. All joining magnitudes in the word are allowed. This uses the small-odds inversion from the [alternating nonmate calendar analysis](GLOBAL_INDEPENDENT__AN_ABSORBING_CALENDAR_ON_ALTERNATING_NONMATE_PAIRS.md), together with the fact that here the admissible anchor interval runs from zero to infinity.

Specifically use the same canonical Nash response and B at sure 3. Failure of this opening requires all four passive prices of 3 to exceed B−max(0,d₃(S)), since forcing coalition S at the next date gives a deviating 3 just the larger of its passive and participating receipts. At these four simultaneous floors the stationary guard of 3 at odds (u,0,0) has cleared surplus G₃₀u−d₃(0)u²>0 for every u>0. It holds uniformly for small other odds on any compact interval of positive u, and monotonicity handles every price above its floor.

For i=1,2 put A_i(u)=d_i(0)u−G_i0, positive and strictly increasing for all u≥0. Holding x₀=u, the exact L_i in the preceding section is A_i(u)/z plus a bounded affine function of z, where z is the other mate's odds; bounds are uniform on each fixed compact interval inside u>0. Thus the unique small positive solution has inverse odds (T_i+O(1))/A_i(u) continuously there. Substitution into L₀ gives
$$
 H_u=−G_{01}T₁/A₁(u)−G_{02}T₂/A₂(u)
$$
plus O(1+T₁/T₂+T₂/T₁), uniformly little-o of H. Both coefficients in H_u strictly decrease from their values in H to zero. Choose a small positive lower endpoint and a large finite upper endpoint using only ε and the raw singleton and joining data, so the respective endpoint sums are above (1−ε/2)H and below εH/2 for every ratio. The intermediate value theorem then supplies T₀ exactly with all three proper odds, or the earlier sure opening already pays. Prices near either boundary of this interval and the other sign sectors still need further arguments.
