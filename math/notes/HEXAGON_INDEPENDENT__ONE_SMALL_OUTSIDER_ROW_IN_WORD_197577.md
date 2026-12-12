# One small outsider row in joining word 197577

At every hard four-player singleton matrix, one small outsider row suffices in word 197577. All seven magnitudes of the joining increments in row 0 and all sixteen higher passive receipts can be chosen independently after the other three joining rows. The other two row scales can be arbitrarily large. The bound below is stated in actual payoff units, and every equality is allowed. The payoff is an original signed uniform-equilibrium payoff. This is an ordinary mathematical result.

In the ledger labeling, 0 and 1 want to join each singleton and refuse each larger rival coalition. Each of 2 and 3 wants to join exactly the pair 01. Write d_i(S)=r_i(S+i)−r_i(S) and G_ij=r_i(j)−r_i(i). Define
$$
 T_h=-d_h(0)/d_h(01)\quad(h=2,3).
$$
Choose c attaining the smaller T, using either owner at a tie, and write e for the other outsider. Put
$$
 U=d_1(c)/|d_1(0c)|,\qquad A_c=\max_{j\ne c}(-G_{cj}).
$$
The sufficient raw condition is
$$
       \max\{-d_c(0)U,\ -d_c(1)T_c\}\le A_c. \tag{1}
$$
Every hard singleton matrix has a hostile donor for each recipient. In particular A_c>0. Fix any directions in rows 1, 2, 3 and multiply them by positive factors independently. The choice of c, its T and U do not depend on those factors. Condition (1) bounds only c's factor. Row 0 need not be proportional to any direction; all its seven magnitudes are free within their signs. This theorem needs no large-price limit, no common singleton scale and no bounds on the passive rewards.

For example take the [integer joining directions](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md) at the printed W9 matrix with independent positive factors in rows 1, 2, 3. Here c=2, T₂=2<T₃=10, U=1/10 and A₂=1. Every factor in (0,1/40] in row 2 works, with rows 1 and 3 independently scaled by arbitrary positive numbers and everything in row 0 chosen afterward within its signs. This statement also allows all higher passive receipts in rows 1, 2, 3 to vary.

### Comparing the two sure openings

Let R=d₀(c)/|d₀(1c)|. If R≥T_c, let 0 quit surely, let 1 and c act with independent odds T_c and d₁(0)/|d₁(0c)| respectively, and let e wait. Both mixers are indifferent. When c waits, e's incremental odds numerator is d_e(0)+T_c d_e(01)≤0. When c quits, both its possible increments are negative. Thus e waits. Relative to the blank probability of 0’s rivals, the owner’s nonblank increment is
$$
   T_c d_0(1)+\frac{d_1(0)}{|d_1(0c)|}
       \left[d_0(c)+T_c d_0(1c)\right]\ge0.
$$
On a blank after refusal, use the [hostile uniform deadline](CODEX_ROOT__A_SWITCH_BETWEEN_A_SQUARE_AND_A_SURE_FACE.md) against 0. It caps the refusing owner's payoff by its own singleton plus an error tending to zero, also at signed own levels. Every other replacement leaves the opening sure. The expected opening reward is the same fixed target at each accuracy.

If R≤T_c, let c quit surely, give 0 odds U, give 1 odds R and keep e quiet. Players 0 and 1 are indifferent. All four of e's possible increments against c are negative, so it waits. The owner's nonblank increment divided by its rivals' blank probability is
$$
               L(R)=d_c(0)U+d_c(1)R+d_c(01)UR.
$$
This affine function has endpoint values d_c(0)U and d_c(1)T_c on [0,T_c], using d_c(0)+d_c(01)T_c=0. Hence (1) gives L(R)≥−A_c. After a blank let a donor j attaining G_cj=−A_c quit certainly on the second date. Both acts of the refusing c absorb then; since d_c(j)<0, its best possible centered payoff there is exactly −A_c. The opening therefore obeys including equality. All replacements absorb by date two. The expected terminal target gives the signed long-horizon conclusion.

For a fixed chosen c this proof checks just three row-0 signs, d₀(1), d₀(c), and d₀(1c). In row 1 it checks only d₁(0), d₁(c) and d₁(0c). In row c it uses d_c(0), d_c(01), d_c(1) and the sign at the chosen hostile donor if different. In row e it checks d_e(0), d_e(01) for the threshold comparison, and the four increments against sets containing c. The other increments can have either sign. The sufficient nonnegative linear comparison for e also works without defining T_e if d_e(01)≤0 and d_e(0)≤0. No new complete-word count is asserted.

### All eleven row-0 entries, with either sign, at the printed small scale

At the printed W9 matrix and the fixed integer directions in rows 1, 2, 3 multiplied by K, keep their higher passive receipts zero as in the [free-row calibration](FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY.md). For every 0<K≤1/40, all eleven higher row-0 coordinates can be chosen independently as arbitrary real numbers. The earlier section keeps all higher passives free at original signs. The present extension to arbitrary row-0 signs uses a lower bound on two child passive receipts.

If d₀(1)≤0, singleton 1 is an obedient sure opening: both outsiders strictly refuse, and the sole owner has the standard hostile continuation. Suppose d₀(1)>0. When d₀(2)>0 and d₀(12)<0, (1) applies since it used no other row-0 signs. If d₀(2)≥0 and d₀(12)≥0, the same sure-0 face works directly. For d₀(2)=0 and d₀(12)<0 take the sure-2 face at R=0. Player 0 mixes against 2 alone at zero increment, player 1 is indifferent at the prescribed U, and 2's owner loss is only 2K/5 per unit blank probability.

It remains to treat d₀(2)=−A<0. If A≥K/2, let player 2 alone use odds 2/K. Against this donor every quiet player i obeys because G_i2≥(2/K)d_i(2): the three comparisons for owners 0,1,3 are respectively −1≥−2A/K, 2≥2 and −1≥−2. The [finite solo completion](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md) uses a hostile deadline after a long solo block and a final sure stop by the original solo owner. Its payoff target is the singleton-2 vector, for arbitrary signed own levels.

If 0<A<K/2, mix the hostile pair 02 stationarily with odds x₀=1/(4K), x₂=1/A. Both active owners are indifferent by the exact single-rival equation G_ij=x_j d_i(j). For a quiet player, divide the stationary inequality by the opponent nonblank probability: its conditional passive mean on a nonempty rival set must be at least its joining polynomial in rival odds. The left side is at least −1 for owners 1 and 3 (their higher passive receipts at 02 are zero). Owner 1's polynomial is
$$
   K(10x_0+x_2-10x_0x_2)=5/2+(K-5/2)x_2<-1 ,
$$
since x₂>2/K≥80. Owner 3’s is at most −20K x₀=−5, because its other two terms are strictly negative. Thus both may wait. Every replacement faces a proper rival who absorbs geometrically; the one-step stationary inequalities cover every deadline and the signed finite-horizon target. This branch does not use any other higher row-0 entries.

### A test on three variable child rows before choosing any of the eleven observer rewards

Use the signs on the three child rows stated in the first theorem, with its choice of c, and assume (1). Suppose 0 and c are mutually hostile in G. Choose a positive solo odds bound λ satisfying
$$
G_{ic}\ge\lambda d_i(c)\qquad(i=1,e).
$$
Put X=G_{c0}/d_c(0)>0 and write P_i for player i's centered passive receipt against 0c. For each i=1,e require the explicit quadratic
$$
Q_i(Y)=XG_{i0}+YG_{ic}+XY P_i
-[X+(1+X)Y]\,[X d_i(0)+Y(d_i(c)+X d_i(0c))]
$$
to be nonnegative on the half-line Y≥λ. These are tests on actual child rewards. The half-line test uses only the leading coefficient, the endpoint, and, for a positive leading coefficient and a vertex beyond the endpoint, the vertex value. For a linear polynomial the slope must be nonnegative. Every choice of the eleven real higher rewards in row 0 then admits an original signed uniform-equilibrium payoff.

Indeed, if d₀(1)≤0 take the sure singleton 1. Otherwise, for d₀(c)≥0 the first proof covers both signs of d₀(1c): when the latter is nonnegative use sure 0 directly; when negative use the ratio split, allowing R=0. If d₀(c)=−A<0, the solo-c profile with odds λ works whenever λA≥−G₀c, by the finite solo completion above. Otherwise the stationary pair 0c has odds X and Y=−G₀c/A>λ. Conditional on an absorbing rival set, the passive mean for i is (XG_i0+YG_ic+XY P_i)/(X+Y+XY). The exact quiet comparison is therefore Q_i(Y)≥0. This proves the claim, including the order of the quantifiers. Only the two child passive receipts P_i occur. Given λ, the two quadratic tests are also necessary for this particular stationary pair to handle every Y>λ with those two players quiet, by continuity.

For scaled child increments d=K b one can test all sufficiently small K directly. Take λ=l/K for fixed l>0 satisfying G_ic≥l b_i(c), and write X=x/K where x=G_c0/b_c(0). A simple strict sufficient condition for each quiet player is b_i(0c)<0: its joining polynomial is x b_i(0)+Y(K b_i(c)+x b_i(0c)). Its maximum over Y≥l/K tends to minus infinity as K decreases to zero. Its passive mean is bounded below by min(G_i0,G_ic,P_i). Thus for every fixed finite pair of P_i the quadratic tests hold below a positive K threshold, chosen before the entire observer row. This is uniform over compact child coefficient sets on which the displayed strict bounds hold uniformly and the two passive receipts have a common lower bound. Fixed signed own levels follow from the same solo completion and the geometric absorption of the pair. At the printed W9 matrix, l=3/2 is a strict solo choice for both quiet players, and both relevant pair increments b_i(02) are negative. Consequently arbitrary bounded perturbations of the two centered passive receipts and small perturbations of all child directions and singleton entries preserve one common positive small-scale interval, with all eleven observer entries chosen afterwards. Changing G must preserve mutual hostility and the hostile donor for the singleton-1 and sure-0 continuations.

At the printed small-scale slice at least 29 of the 44 higher coordinates can be arbitrary real numbers simultaneously. These are the eleven in row 0, ten child passives other than P₁(02),P₃(02), and four unused increments in each of rows 1 and 2. Row 1 uses only 0,2,02 and row 2 uses only 0,1,01 (choose its hostile donor 0). The passive receipts at 02 may also increase without limit. The solo completion and the stationary pair comparison are existing strategy compilers. The additional statement combines their thresholds with the sure-opening threshold before choosing the free row.

### A negative passive receipt and the sure-3 opening inside the strict word

In 197577 the two quadratic tests are unnecessary under (1), since d₀(c)>0. Beyond (1) the passive receipt P₃(02) can help on a different face. With 3 sure, player 2 always waits. Against 3, both 0 and 1 prefer joining if the other waits and prefer waiting if the other joins. Thus the only rival equilibria are the two pure single volunteers and the mixed pair with respective odds p=d₁(3)/|d₁(03)| and r=d₀(3)/|d₀(13)|. The pure choices always have strictly negative owner gain. For the mixed choice the blank-normalized nonempty gain is
$$
 L_3=d_3(0)p+[d_3(1)+p d_3(01)]r.
$$
If P₃(02)≤L₃, require 02 to stop on the second date after a refusal and blank. Because d₃(02)<0, the refusing 3's centered best payoff at that date is exactly P₃(02), so the signed sure-3 producer works. Conversely suppose the coefficient of r is strictly negative. Fix any M large enough to exceed the absolute singleton losses for owner 3, set its own level zero, set P₃(02)=−M and keep all other passive receipts of 3 at least −M. Keeping all joining signs in the word, choose r sufficiently large to give L₃<−M. Waiting forever guarantees at least −M conditional on a blank under every continuation. Thus all three rival equilibria fail the sure-owner guard. This excludes a bound on P₃(02) uniform in the observer row for this specific sure-3 mechanism. For each fixed observer ratio the displayed sufficient bound still applies.
