# A terminal hexagon requiring its outsider to act

There is a strict W1 word and a completion on which no equilibrium sequence can keep the outsider to the terminal hexagon permanently quiet. This includes arbitrary dynamic equilibria of the three-player child and arbitrary choices among them. Every outsider joining difference is negative.

## The table

Use our labels $0,1,2,3$ for printed W1 labels $3,2,1,0$, respectively. The masks in our labels are $(2,4,1,1)$. Use original own rewards one and centered foreign singleton comparisons $+1$ at every positive position and $-2$ at every negative position. Only the signs, not the magnitudes, are those of the printed witness. The hexagon core is $A=012$. At every core pair pay one to each member and two to the passive core player. At the core triple pay one to every core player. The cyclic edges are $0\to01\to1\to12\to2\to02\to0$. The outsider receives $-6000$ passively at every nonsingleton core coalition. Set its seven nonempty joining differences to $-1$. In each core row set each joining difference against a coalition containing the outsider to $+1$, filling any still-free passive receipts there with zero. This specifies all remaining arrows. The outsider prefers withdrawing whenever a core rival quits and each core player wants to join whenever the outsider quits. Thus this word belongs to the sign-only no-sure-opening family.

## A quantitative bound for all child profiles

A player quitting against two child rivals always earns one. For a child profile of maximum terminal regret $e$, the sum of prescribed child payoffs is therefore at least $3-3e$. A core singleton pays a total of two, a pair four, the triple three, and perpetual play zero. Hence its probability $C$ of a nonsingleton first exit obeys
$$
C\ge(1-3e)/2.
$$

If $e\le 10^{-2}$, the opening blank has probability at least $10^{-3}$. To see this suppose some owner $i$ has hazard $q_i\ge0.9$. Denote by $k$ the predecessor who prefers waiting against singleton $i$, and by $j$ the successor who prefers joining. Compare first actions while keeping one's own continuation on a blank. On the event $i$ quits, waiting pays $k$ two regardless of $j$, whereas quitting pays one. On its complement any waiting return is at least $-1$. Therefore $q_k(3q_i-2)\le e$, so $q_k\le1/70$. For $j$ the event that $i$ alone among its opponents quits has probability $p=q_i(1-q_k)>0.88$. Waiting there pays $-1$ and elsewhere at most two. Quitting instead yields one, so $(1-q_j)(3p-1)\le e$ and $q_j>0.99$. Against $j$ quitting, $i$ earns two by waiting, regardless of $k$. Thus $q_i(3q_j-2)\le e$, contradicting $q_i\ge0.9$. Each hazard is below $0.9$ and the independent blank probability $b$ exceeds $10^{-3}$.

Conditional on a blank the child tail has regret at most $e/b$ for each player. A deviator can copy the opening randomization and then make a complete replacement only after the blank, earning $b$ times its conditional gain. At $e\le10^{-6}$ this gives tail regret at most $10^{-3}$, hence a conditional nonsingleton first exit with probability $C'\ge(1-3\cdot10^{-3})/2>0.49$.

## Outsider incentive

Suppose player 3 waits forever. On a nonblank opening it loses exactly one by switching to immediate Quit. After a blank its prescribed payoff $v$ satisfies $v\le2-(6000+2)C'$ since its other passive rewards and perpetual payoff are at most two. Its first-date Quit pays one on a core blank. Its gain is
$$
-(1-b)+b(1-v)\ge -1+b(6002 C')>1.
$$
Thus no full profile with the outsider omitted has maximum terminal regret at most $10^{-6}$. If a uniform sequence always omitted this player, then at each accuracy letting the horizon tend to infinity in its inequalities for each fixed replacement would yield vanishing terminal regret. Bounded convergence applies both to the prescribed and the deviating paths, including perpetual play. The terminal lower bound rules this out. It allows equilibria involving player 3 and does not require the other three players all to act.

The three-player existence theorem gives child equilibria, and the earlier product-opening analysis tests their outside regret. Here a collision lower bound on every conditional equilibrium tail forces a single outsider deviation to work against every candidate. The obstruction persists with small strict perturbations by the uniform Lipschitz bound on terminal regret in the reward table. [Quiet-player tests](../revisit/WITHDRAWAL_AND_PRODUCT_OPENINGS_FOR_A_QUIET_PLAYER.md) · [Singleton labels and witnesses](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) · [Sure-opening exclusion](CODEX_ROOT__SURE_OPENING_OBSTRUCTIONS_ON_THE_TERMINAL_HEXAGON.md)

## An original equilibrium in the same completion

The exact word in printed W1 labels, in ledger order, is `1110011101011001001110010010`. This particular singleton magnitude choice already fails a necessary condition for a counterexample: each of the four columns has strictly negative sum over the three core rows, so no nonzero nonnegative direction gives nonnegative payoffs in all these rows.

One can also construct a full-support stationary solution. Give all core players common odds $x$ and the outsider odds $y$. The observer's wait-minus-quit equation after normalization is
$$
(1+x)^3-2-6000(3x^2+x^3)/(3x+3x^2+x^3)=0.
$$
The singleton terms in its passive numerator sum to zero. At $x=10$ the expression is negative and at $x=20$ it is positive. Select a root between them. Each active core row then gives the same equation
$$
(x+2x^2-y)/(2x+x^2+y(1+x)^2)-1-x+x^2-y(1+x)^2=0.
$$
Indeed the two foreign core singleton receipts sum to one, their two joining increments sum to one, and all four increments when the outsider quits equal one. At $y=0$ the left side is positive, and as $y$ tends to infinity it becomes negative. Its positive root gives the remaining odds. Every player faces geometric absorption from rivals and is indifferent on the one-date test at the actual continuation payoff. Iteration and geometric truncation give an original signed uniform payoff under complete unilateral replacements. [Stationary equations and finite-horizon estimate](CODEX_ROOT__STATIONARY_SUBREGIONS_IN_EVERY_JOINING_WORD.md)

## The outsider is also necessary at the printed hard W1 matrix

Return to printed W1 labels and its actual integer matrix, with outsider 0. Give each player original own singleton one. Use the three child rows from the unperturbed linear-passive W1 construction: their centered participation rewards are zero and their passive rewards are as specified there. A child receives centered one against the pair of its two core rivals. For each integer $M\ge1$ give the outsider centered passive $-M$ against every nonsingleton core coalition, and all seven outsider joining differences $-1/M$. Its passive singleton rewards remain those of the printed matrix. The strict word is again `1110011101011001001110010010`.

For all sufficiently large $M$ these games have a positive terminal regret gap among profiles omitting player 0. In fact the infima of restricted regret are bounded away from zero uniformly on a tail of this family. Nevertheless each game admits an original UE: all three core rows have forced Quit offer zero in centered units, so no pair is mutually positive and every triple or full support satisfies product-low. The original nonnegative own levels meet the signed conclusion of the supportwise theorem.

Suppose for contradiction that restricted regrets $e_n\to0$ are attained along $M_n\to\infty$. All three fixed child rows have vanishing child regret. Their opening blank probabilities $b_n$ are bounded below by some $b>0$. Otherwise take a subsequence whose limit has a sure owner. In the limit, a predecessor facing that sure owner must wait, since it strictly prefers waiting against both the owner singleton and its pair with the successor. The successor then joins, and the owner must prefer withdrawing. The comparisons involving a limiting sure rival survive arbitrary blank continuations because the three child rows are fixed and bounded.

For each candidate calendar let $S_t$ denote the core survival probability before date $t$, with $S_1=1$. Write $v_t$ for the outsider's centered passive payoff conditional on survival to $t$, including centered $-1$ at perpetual play. At date $t$ the outsider's pure deadline loses $1/M$ on a nonempty core exit at that date. On a blank it gets zero centered in place of $v_{t+1}$. Thus for every $t$,
$$
-S_{t+1}v_{t+1}\le e_n+(S_t-S_{t+1})/M_n\le e_n+1/M_n.
$$
A zero survival term is taken as zero. At date two, $v_2\ge-(e_n+1/M_n)/b$. On the other hand $v_2\le 3-(M_n+3)C_2$, where $C_2$ is the conditional probability of a nonsingleton first exit in the tail starting then. Hence $C_2\to0$.

Test those same postblank calendars on one fixed reference game. Retain the child rows and all singleton rewards, set every outsider participating centered reward to zero and every passive nonsingleton outsider reward to zero. The child regrets after the restart are at most $e_n/b$ by pasting, and are unchanged by the reference table. Waiting forever gives the outsider conditional value $v_t^{\mathrm{ref}}\ge v_t$ at each live date. Its gain from deadline $t\ge2$ on the restarted reference calendar is exactly $-S_t v_t^{\mathrm{ref}}/b_n$, since its centered forced offer is identically zero. Every such gain is at most $(e_n+1/M_n)/b$. Never agrees with the prescription, and all replacement laws are mixtures of these possibilities. This gives vanishing full regret and vanishing simultaneous-first-exit probability on the fixed reference game.

Each pair participation reward $J_{ij}$ is zero in that reference game. Every player has positive own reward and each singleton column has a negative entry. The row-protected continuous-path converse would therefore give a singleton path at the printed W1 matrix. The exact W1 calibration excludes such a path. This contradiction proves the restricted gap. It leaves open which of the three core players can be omitted and how to construct an equilibrium throughout this word.

[Linear-passive W1 child and word](GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY.md) · [Protected singleton-path converse](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md) · [Printed calibration checks](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Supportwise Low or Charge](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md)

At this same printed calibration there is an explicit stationary construction for $M\ge4$. Give each child common odds $t>0$ and write $p=t/(1+t)$. Take the outsider hazard $q_0=p/(1+2p/3)$, so its transformed variable in the linear-passive child identities is $q_0/(1-2q_0/3)=p$. All three children's passive numerators vanish, since each child has one core donor of value $2$, one of value $-1$, and an outsider of value $-1$. Their forced offers are zero. For the outsider the normalized wait-minus-quit equation is
$$
\frac{t-M(3t^2+t^3)}{3t+3t^2+t^3}
+\frac{(1+t)^3-1}{M}=0.
$$
The first term is its conditional native passive mean; the second prices its seven negative joining increments. At $t\downarrow0$ the expression tends to $1/3$, while at $t=1$ it equals $(1-4M)/7+7/M<0$ for $M\ge4$. Choose any intervening root. All four stationary hazards are strictly between zero and one. The one-date equalities and geometric absorption after unilateral replacement give the signed uniform payoff by the stationary argument above.

## A scalar stationary test beyond both supportwise criteria

At the same printed W1 singleton matrix keep the three linear-passive child rows, but now pay every child the same strictly positive centered premium $a\in(1/2,3/4)$ whenever it participates at a nonsingleton. The strict word is unchanged: every nonzero passive rival receipt in a child row is either negative or at least $1/3$; in the latter case it is actually a core singleton of value two or the two-core coalition of value one, as every numerator involving the outsider is negative. The observer's passive rewards and its seven strictly negative increments may vary arbitrarily. Own levels may be arbitrary throughout the stationary construction.

Let $U_m$ denote the sum of the observer's centered passive rewards on the $m$-element child subsets, and $L_m$ the sum of the negatives of its joining increments there. Thus $U_1=1$ and $L_m>0$. A stationary equilibrium with four proper positive hazards exists exactly when
$$
 F(t)=\frac{U_1t+U_2t^2+U_3t^3}{3t+3t^2+t^3}+L_1t+L_2t^2+L_3t^3
$$
has a positive root. Its limits at zero and infinity are $1/3$ and $+\infty$. In particular $F(1)<0$ is an open halfspace condition furnishing such an equilibrium while leaving all the listed observer entries unbounded on the allowed side. Multiplication by the positive denominator gives a single polynomial test for the entire observer slice.

To prove sufficiency give the three children common quitting probability $p=t/(1+t)$ and the observer probability $y$. Any child's forced Quit offer is $ah$, where $h=1-(1-y)(1-p)^2$, and its immediate passive numerator is $(1-2y/3)p-y$. Its stationary indifference equation is
$$
 a[1-(1-y)(1-p)^2]^2-(1-2y/3)p+y=0.
$$
At $y=0$ the left side is negative because $\max_{0\le p\le1}p(2-p)^2=32/27$. At $y=1$ it is positive and it strictly increases with $y$. Its unique root is proper. The observer's stationary indifference is precisely $F(t)=0$. Geometric absorption by rivals and the one-step comparisons give the signed uniform payoff as above.

For necessity at a fully mixed stationary equilibrium, fix $y$ and write $p_+$ and $p_-$ for a child's positive and negative core donor hazards. Its indifference equation becomes
$$
 (1-2y/3)(2p_+-p_-)-y-a[1-(1-y)(1-p_+)(1-p_-)]^2=0.
$$
Its left side is strictly increasing in $p_+$, since the positive derivative term $2(1-2y/3)$ exceeds $2a(1-y)$, and strictly decreasing in $p_-$. Thus the equation defines $p_+$ as a strictly increasing function of $p_-$ on its domain. The same relation holds cyclically for all three pairs. A strictly increasing function cannot have a three-cycle, so the children have equal hazards. The scalar condition follows.

At every table in this slice all three pairs of children have mutually positive centered premiums and opposite joining signs. The Low/Charge pair premise fails. For the protected-recipient theorem, on the support of all three children every forced Quit offer is strictly positive and each child has a positive joining increment at its negative core donor. That support passes neither alternative. A positive root of $F$ therefore supplies existence separately from both named tests. This establishes a criterion for stationary equilibria with all players mixing and a magnitude-dependent existence region. Tables with $F>0$ everywhere may require a different construction. [Protected-recipient criterion](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md) · [Original linear-passive calibrator](GLOBAL_FIN4_ATTACK__A_W1_TERMINAL_HEXAGON_REQUIRING_NONSTATIONARY_PLAY.md)

In fact every nonblank stationary equilibrium on this slice must be fully mixed. The word excludes sure openings. If $y>0$ and any child is absent, the child whose positive donor is absent has strictly negative passive numerator because of the $-y$ term. Its positive forced offer then requires it to quit surely. At $y=0$, a lone active child has a hostile child who strictly prefers joining; with exactly two active children, the child whose positive donor is absent faces its active negative donor and must quit surely. Three active children at $y=0$ must have equal hazards by the cyclic monotonicity just proved, contrary to the strictly negative left-hand side of their common indifference equation at $y=0$. A stationary profile with no active child and $y>0$ faces three hostile children who prefer joining. Thus the scalar test decides existence of a nonblank stationary equilibrium on the entire slice. With any positive own level it also decides stationary existence outright. The blank row itself is an equilibrium precisely when all own levels are nonpositive.

## Releasing every outsider reward at larger child premiums

Keep the printed singleton data and the same child passive rows. If the common child participation premium satisfies $27/32\le a<1$, an original stationary uniform payoff exists for every choice of the outsider's higher receipts, even outside the word. Indeed $a p(2-p)^2$ equals one somewhere on $(0,1)$ because its maximum is $32a/27$ at $p=2/3$ and its value at zero is zero. Take the smallest such $p_*$ and put $t_*=p_* /(1-p_*)$. The common child indifference equation at $p_*$ holds with $y=0$. Its conditional passive mean is well defined because each child faces active rivals. If $F(t_*)\ge0$, the outsider prefers to wait and this stationary child equilibrium lifts. If $F(t_*)<0$, the limit $F(0+)=1/3$ gives an intervening positive root at $t<t_*$. At this $t$, the child equation has negative left side at $y=0$ and positive left side at $y=1$, giving all four hazards proper. This argument uses $L_m=-\sum_{|T|=m}d_o(T)$ with no sign restrictions. It also allows arbitrary own levels. Positive child pair premiums still violate Low/Charge and the all-child support still violates the protected-recipient alternatives. In particular $J_{31}=a>0$ makes the three-phase quiet-child subdivision fail throughout the family.

The outsider's foreign singleton receipts can also vary so long as their centered sum is strictly positive: only the sign of $F(0+)$ was used. This last variant leaves all eleven nonsingleton entries of the observer free. Equivalently one entire recipient row may be chosen after the three child rows have been fixed, subject only to that single singleton-sum condition.

### An open set of all three child rows, uniform over the outsider's higher receipts

Fix $27/32<a<1$. At the printed matrix there is a neighborhood of the symmetric choice in the space of all 33 higher child receipts, independent of the entire higher outsider row, on which every such outsider row admits an original stationary uniform payoff. The child singleton data may also vary in a sufficiently small neighborhood. For these perturbed data the outsider's three singleton comparisons need only have positive sum with the weights specified below. This includes an open neighborhood of the printed singleton data. All own levels are arbitrary.

For general centered child data define the polynomial stationary residual $E_i=P_i-h_iQ_i$ using its immediate passive numerator, rival exit probability and forced Quit offer. Use child 1 hazard $p_1=p$ as parameter and the two other child hazards $p_2,p_3$ and the outsider hazard $y$ as unknowns. Along the symmetric branch write $A,B$ for the partial derivatives of $E_i$ in the child's favorable and adverse donor hazards, respectively, and $C$ for the derivative in $y$. These are independent of $i$ by cyclic symmetry at the symmetric table. In order of the children $1,2,3$ the Jacobian in the three unknowns is
$$
\begin{pmatrix}B&A&C\\0&B&C\\A&0&C\end{pmatrix},\qquad
\det=C(A^2-AB+B^2).
$$
Here $B=-(1-2y/3)-2ah(1-y)(1-p)<0$ and $C=-1-2p/3-2ah(1-p)^2<0$ throughout the closed physical branch, including both endpoints. Thus the determinant stays nonzero. At $p_*$ the function $a p(2-p)^2$ first crosses one with strictly positive derivative because $p_*<2/3$. Since the common scalar residual $ah^2-(1-2y/3)p+y$ is strictly increasing in $y$, the symmetric branch extends a small fixed distance past $p_*$ to negative $y$ as a polynomial solution, still with invertible Jacobian. Negative values are used only to locate the crossing.

The parameter-dependent implicit function theorem on this compact extended interval gives a common open neighborhood of the child rows carrying a continuously differentiable solution curve close in value and first derivative to the symmetric one. Explicitly, use finitely many local implicit charts along the original graph and shrink their parameter neighborhoods so the solutions agree on successive overlaps by local uniqueness. At $p=0$ the literal all-zero hazards solve every perturbed system and must coincide with its local branch. All three unknowns have derivative one there at the symmetric center, since $p_2=p_3=p$ and $y=p+O(p^2)$. Their positive slopes persist, as does strict positivity of both other child hazards throughout the rest of the interval. All physical hazards stay below one. The outsider hazard is initially positive and is negative at the terminal parameter of the extended interval. At its first subsequent zero, $p_c>0$, all three child hazards are positive and proper.

For a fixed perturbed child table let $w_i=p_i'(0)>0$ be its child slopes. At fixed singleton data the slopes are unchanged under all higher-receipt perturbations because the linear term of each residual is its singleton passive numerator. Along the physical branch the normalized outsider wait-minus-quit test starts with limit $\sum_i w_iG_{0i}/\sum_iw_i$, strictly positive at the printed data. The limit holds for every finite outsider row because all nonsingleton odds products are of higher order and all nonempty joining terms vanish. If the endpoint at $p_c$ passes waiting, use that three-child equilibrium. Otherwise continuity gives an interior indifference point. The earlier geometric-tail verification applies in both branches. Only the one-dimensional choice of the equilibrium depends on the outsider's higher receipts; the core neighborhood was selected without them.

### An exact criterion allowing unbounded child rewards

The same stationary argument does not need monotonicity, or even a continuous choice of the outsider hazard, when the child residuals agree along the diagonal. Here is a direct raw criterion at the printed matrix. In each child row $i$, group its centered rewards according to whether $i$ participates, whether the outsider participates, and how many of its two other child rivals participate. For every group require the **sum** to be the same in all three child rows. The empty outcome is omitted and the centered own singleton is already zero. Singleton sums for the two child rivals are one at the printed matrix. With all children at common hazard $p$ and outsider at $y$, corresponding coalition probabilities coincide in each group, so all three $P_i$ agree and all three $Q_i$ agree.

Let $b$ be the common passive complementary-pair receipt, $c_2$ the sum of each child's two participating core-pair premiums and $c_3$ its participating core-triple premium. Suppose there is $0<p_0<1$ with
$$
 p_0(2-p_0)\big[(1-p_0)c_2+p_0c_3\big]-(1-p_0)-p_0 b\ge0.
$$
Assume also that every child strictly prefers joining every coalition containing the outsider, as imposed by the W1 word. Then the whole outsider higher row is arbitrary. To check this, put $D=hQ-P$ for the common stationary difference. On the face $y=0$, $D/p$ is the displayed polynomial in $p$, whose value at zero is $-1$. Its smallest positive zero $p_*\le p_0$ yields a child stationary equilibrium with the outsider quiet. On $y=1$ the difference $D$ is strictly positive for every $p$, being the expected joining increment with the outsider sure. As before the outsider has positive limiting wait advantage at the start. Either it waits at $p_*$ or it is indifferent at some $0<p<p_*$. In the latter case $D(p,0)<0<D(p,1)$, hence some $0<y<1$ simultaneously balances the three children. No step bound depends on outsider reward magnitudes. More generally the printed outsider singletons need only have positive centered sum.

For the 21 child nonsingleton entries containing the outsider, the matching imposes two equalities on each of five sums. There are eleven independent degrees of freedom in these 21 entries before their word inequalities, with no upper magnitude restriction. In particular an entire seven-entry representative row portion may be chosen freely subject to its seven physical comparisons with the fixed singleton if applicable, and its cyclic images used for the other two children. The three-child-only polynomial is unaffected. Choosing $c_2=2a$, $b=1$, $c_3=a$ recovers the threshold $27/32$ from this raw criterion. Earlier local robustness permits independent changes to all equalities on a neighborhood of a transverse center; the present unbounded statement uses the exact aggregate relations.

### All 33 child entries may vary independently in one-sided ranges

At the printed W1 singleton data, fix any $27/32<a<1$. From the preceding symmetric baseline **independently raise any or all of the 21 centered child participation premiums** and **independently lower any or all of the twelve higher passive child receipts**. There is no limit on the changes. The eleven higher outsider receipts are completely arbitrary and all original own levels are arbitrary. Every game in this full-dimensional region has a stationary uniform-equilibrium payoff. The conclusion permits strict words outside the original word when any such sign changes occur. Its intersection with that word contains open sets failing both the supportwise and protected-recipient tests and $J_{31}\le0$.

Write $q=(q_1,q_2,q_3)$ for child hazards and $y$ for the outsider. Put $E_i=P_i-h_iQ_i$ for the three child residuals and $W=P_o-h_oQ_o$ for the outsider (independent of $y$). Increasing a participating reward or decreasing a passive reward decreases $E_i$ pointwise. At the symmetric baseline, for favorable donor hazard $f$ and adverse donor hazard $d$,
$$
 E_i^*(q,y)=(1-2y/3)(2f-d)-y-a[1-(1-y)(1-f)(1-d)]^2.
$$
It is strictly increasing in $f$ since $a<1$, and strictly decreasing in $y$ since $2f-d\ge-1$. Let $M=2/3$. Then $aM(2-M)^2>1$. Whenever the largest child hazard is $M$, take the row whose adverse donor has that hazard. Its residual satisfies $E_i\le E_i^*(M,M,0)=M[1-aM(2-M)^2]<0$. Whenever some child is absent and $y>0$, the row whose favorable donor is absent has strictly negative $E_i$. If $y=0$, the same row must have its adverse donor absent at a simultaneous zero. Iterating around the cycle shows that the only simultaneous zero with any absent child at $y=0$ is the blank. At $y=1$ every $E_i^*$ is strictly negative throughout the box.

For the degree argument suppose no stationary equilibrium with nonzero hazards exists. Define the bounded open set
$$
 \Omega=\{q\in(0,M)^3: W(q)>0\}.
$$
At every $y\in(0,1]$ there is no simultaneous zero of the three $E_i$ on the boundary of this set. The upper and lower faces of the box were just excluded, and on its other boundary $W=0$ would give a stationary equilibrium with all children positive and the outsider indifferent. The same argument works when $y=1$ directly, by the negative upper bound. At $y=1$ there are no zeros inside either, hence the Brouwer degree of $q\mapsto(E_i(q,y))_{i\in A}$ in $\Omega$ at zero is zero at every positive $y$ by homotopy invariance on each compact parameter interval $[y,1]$.

At $y=0$ every nonblank zero in the closed box must have $W<0$, since otherwise the outsider can stay quiet and the positive child hazards give a stationary equilibrium. Thus as $y$ decreases to zero any zeros in $\Omega$ must accumulate only at blank. At blank the child Jacobian in their own three hazards is the cyclic singleton matrix with rows $(0,-1,2),(2,0,-1),(-1,2,0)$ and determinant seven. All three outsider derivatives are minus one. The implicit function theorem gives one local zero for each small $y$, with child hazards $q_i=y+O(y^2)$. There $W=y+O(y^2)>0$: the outsider's foreign child singleton comparisons sum to one and every higher term has order at least two. This zero is in $\Omega$ and is simple with positive Jacobian determinant. Compactness has excluded every other zero there for all sufficiently small $y$. Its degree is therefore one, contradicting the homotopy calculation. Each nonblank equilibrium produced by this argument has at least three positive child hazards; the geometric signed-horizon argument applies.

More generally the same degree proof is a finite raw sufficient test on any strict matrix with a chosen positive inverse column. The equivalent Schur conditions are $G_A$ invertible, $v=-G_A^{-1}g>0$ and $G_{oA}v>0$. On a box with upper child bounds strictly between zero and one, require that the three simultaneous residuals never vanish on the upper faces for $0\le y\le1$, on the lower faces for $0<y\le1$, at $y=1$ anywhere, or on the lower faces at $y=0$ except blank. These are polynomial conditions on compact cubes with specified open or closed faces, hence finite real-algebraic tests. Then the small zero has $q=yv+O(y^2)$ and nonzero local degree of either sign. The same contradiction proves the stationary signed conclusion for every outsider higher row. The specific W1 cap proof gives raw one-sided inequalities ensuring the face tests throughout its orthant. The tests are not asserted for arbitrary completions in other singleton columns. [Degree infrastructure](../../MathUE/Topology/AmbientDegreeHomotopyNormalization.lean) · [Schur identity and open regions at other matrices](CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md)
