# A low-set crossing for the two obedient outsiders in W9

Ordinary mathematics conditional on failure. Use either matched debtor pair $S=\{h,k\}$ and complementary matched observers $a,b$. On the native absorbing carrier minimize $D=\max_{i\in S}d_i/w_i$ for arbitrary fixed positive weights, with $d_a=d_b=0$. Denote its minimum by $m>0$. Every minimizing state has all four payoffs and caps strictly positive by the [matched-face argument](ASTRA_MATCHED_FACE__A_PAID_JOINT_DATE_BEFORE_THE_FIRST_PAYOFF_DROP.md). The following low set uses either observer, regardless of its initial cap ratio.

## Reaching an observer cap of zero

At such a minimizer prepend diffuse solo $h$ until the first observer cap vanishes. With original tail mass one, the added mass is $x=\min_{l=a,b} b_l/(-G_{lh})>0$. Up to that endpoint both observers obey: their unnormalized cap and assigned payoff are $b_l+xG_{lh}$. This follows by subdividing a solo pulse into independent fine slots; a forced deadline's collision probability vanishes uniformly, and the passive value stays nonnegative everywhere along the pulse. Thus on the closed face with $\min(b_a,b_b)\le0$ the minimum $m_L$ exists and $m_L>m$ by compactness.

Both observers can reach zero together while remaining obedient under finite proper diffuse solo pulses of the two debtors exactly when their starting cap vector belongs to the cone of $-G_{\{a,b\},h},-G_{\{a,b\},k}$. Indeed the unnormalized assigned payoffs are their initial values plus the two singleton columns times the total added exit masses $x,y\ge0$, normalized to tail mass one. Conversely any such representation works in either order because each partial sum is nonnegative coordinatewise. With $h$ prepended first and $k$ second, the pair debt vector at the end is
$$
 (d_h+x b_h,\quad d_k+y(b_k+xG_{kh})/(1+x))/(1+x+y).
$$
Each pulse mover charges its incoming positive cap and the other debtor receives its positive mate payoff. Thus the maximum scaled coordinate of this vector and of the opposite-order formula are both at least $m_L$. The one-pulse comparison holds for every cap ratio with the first-hit mass specified above and $y=0$.

## Nash heads out of the low set

On the full carrier with $\min(b_a,b_b)\le0$ minimize $D_N=D+N(d_a+d_b)$. Extract one fixed limit $Y$ of minimizers as $N\to\infty$. It attains $m_L$ on the low face by compactness and comparison with a feasible low minimizer. Fix $0<t<1$ and select finite Nash heads priced at $u_i+t d_i$ for both debtors, and at $b_l-\epsilon_N$ for each observer, where $\epsilon_N>0$ and $N\epsilon_N\to0$. If $\alpha$ is joint survival and $H_i$ is survival of all rivals, the debtor estimates are $d_i'\le[(1-t)H_i+t\alpha]d_i$. Each observer has $d'_l\le\alpha d_l+(H_l-\alpha)\epsilon_N$ by undoing the downward perturbation. Thus
$$
 D'_N\le[1-t(1-\alpha)]D_N+2N\epsilon_N(1-\alpha).
$$
For large $N$, $D_N$ is bounded below away from zero (it converges to $m_L$). Blank cannot solve the perturbed head since some observer annotation is strictly negative. Therefore the physical output strictly improves and must satisfy $b'_a,b'_b>0$.

For any nonblank limiting head its observer debts vanish and its maximum scaled debtor debt is strictly below $m_L$, so both observer caps are strictly positive there as well. If the limit is blank, all its continuation annotations are nonnegative and at least one observer, say $a$, has $b_a(Y)=0$. If $b_b(Y)>0$, then $b$ stays strictly quiet on nearby heads, so $a$ is the low input observer there. Its Wait branch is optimal at its perturbed annotation since it waits with positive probability, and remains optimal upon restoration. Its passive contribution against the two debtors is nonpositive near blank: the two negative singleton terms dominate the bounded quadratic joint term whenever either hazard is positive. Its actual Wait continuation is nonpositive too. This contradicts $b'_a>0$. Hence both observer caps at $Y$ must be zero in the blank case.

Finally let $t\uparrow1$ on this same fixed input $Y$, taking limits of the selected heads for each $t$. The outputs are on the observer-obedient face even when a head is blank, so $m\le [1-t(1-\alpha)]m_L$. Any further limiting head is Nash at the four true caps and has $\alpha\ge m/m_L$. If nonblank, its pair debts are exactly $\alpha$ times the incoming pair debts, so it exits the low set. If this further limit is blank and only one observer has zero cap, every sufficiently near selected limiting head must be nonblank by the fixed-$t$ argument. The positive-cap mate is quiet there, and the same negative-singleton Wait estimate at the fixed low input contradicts both output caps being positive. A negative input cap also excludes blank in the true-cap limit. Consequently either $Y$ has a nonblank proper true-cap Nash crossing or both observer caps at $Y$ are zero. More generally any nonblank true-cap Nash head there has the same proper crossing property. This argument leaves open existence of a successor at a double-zero input and recurrence from an output with both observer caps positive.

## The remaining double-zero source has exactly one positive debtor cap

Suppose the specified low minimum has only the blank true-cap Nash head. Then all four caps are nonnegative, and the preceding alternative forces $b_a=b_b=0$. A short diffuse solo pulse by observer $l=a$ or $b$ stays on the low face: the mover keeps zero cap and payoff, and its observer mate receives the same positive passive payoff and cap. For a debtor $i$ with positive cap, its debt strictly contracts if initially positive. For a zero-cap debtor the first-order debt change per unit probability is $-d_i-G_{il}$ because the passive singleton is negative and the cap clips at zero. Thus for each observer $l$ there must be a maximal debtor $i$ with $d_i/w_i=m_L$, $b_i=0$ and $-G_{il}\ge d_i$.

All four caps cannot vanish. Take the positive diffuse rate vector $x=G^{-1}(e_h+e_k)$ from the W9 inverse-column condition. Both observers have zero passive drift and hence zero cap and assigned payoff throughout a short band. In general let $H=\sum_j x_j$ and $D_i=(Gx)_i$. When a debtor starts at zero cap, its best reply against the band's constant independent hazards either quits immediately or waits through the band with its tail cap. Its new cap is $[D_i]_+(1-e^{-(H-x_i)s})/(H-x_i)$ at duration $s$ (with the continuous extension at zero). Its assigned payoff is $e^{-Hs}u_i+D_i(1-e^{-Hs})/H$. Thus its debt slope at zero is $-H d_i+[-D_i]_+$. In the displayed inverse direction both debtor drifts are positive, so both maximal debts strictly decrease. The diffuse calculations are realized on the compact carrier by independent slots: a fixed deadline collides with probability $O(\text{mesh})$, uniformly over deadlines, and the natural tie probability is $O(s\,\text{mesh})$.

Consequently precisely one debtor, now called $h$, has a positive cap; the other, $k$, has zero cap. Debtor $k$ is maximal by the solo observer tests. The same inverse direction lowers its debt and preserves observer obedience. If $h$ were below the maximum its bounded slope would be harmless. Hence also $d_h/w_h=m_L$.

For $j=h,k$, let $r^j$ have coordinate one at $j$, zero at the other debtor, and positive observer coordinates chosen to annul both observer drifts. They are uniquely determined by the positive singleton of each observer's mate and the negative singleton of $j$. Put $T_j=\sum_i r^j_i$, and $S_{ij}=(Gr^j)_i$ on the two debtors. This is the Schur complement of the observer principal block in $G$, whose determinant is negative. Since $\det G>0$ and the debtor principal block of $G^{-1}$ is strictly positive, $\det S<0$ and both off-diagonals of $S$ are positive. Its diagonals are negative from the two crossed observer contributions.

All nonzero constant rates maintaining zero observer drift, normalized to unit total rate, have the form $x=(1-y)r^k/T_k+y r^h/T_h$ for $0\le y\le1$. Define $L=-S_{kk}/T_k$ and $P=S_{kh}/T_h$, both positive. Debtor $h$ optimally waits throughout a sufficiently short band because its continuation cap is strictly positive and each in-band deadline earns $O(s)$. Its debt slope is $-d_h+yb_h/T_h$, by integrating passive receipts until the first rival exit. The other debtor's slope is $-d_k+[(1-y)L-yP]_+$ by the zero-cap formula. The two slopes cannot both be negative at any $y$. Taking a small positive $y$ first gives $L>d_k$. The two open improvement intervals can be disjoint only if
$$
 \frac{T_h d_h}{b_h}\ \le\ \frac{L-d_k}{L+P}.
$$
These necessary bounds refer to the same low minimizer in the same table. They leave an upper-bound problem for the positive debtor cap and do not imply a class-wide equilibrium.

## At most two exceptional positive-cap labels on one generic table

Impose the generic conditions that every off-diagonal $K_{ij}=G_{ij}-Z_i(ij)$ and every principal three-row determinant of $K$ with zero diagonal is nonzero. These conditions are dense at fixed singletons by independence of the participating pair rewards. Use the same $K$ for both matched faces, all positive weights, and all low minimizers of the preceding construction. If such a minimizer has only the blank true-cap head, its three zero-cap owners form a directed sign cycle in $K$, and its principal determinant is positive.

Indeed the positive-cap debtor $h$ strictly waits near blank. For the other three owners the linearized Wait-minus-Quit map has matrix $K$ restricted to their indices. The [three-row blank-index argument](ASTRA_SUPPORT_REVIEW__A_REACHED_JOINT_ROW_AND_THREE_PULSE_RETURN_IN_W12.md) applies verbatim: each column needs a negative entry to exclude a lone proper mover, the linear homogeneous complementarity problem has only the zero solution by the minor conditions, and the unique blank has total index one on the cube. Thus a positive target has a solution, requiring a positive entry in each row. The six entries consequently form two oppositely signed directed cycles, and the unique positive-target support is full, giving positive determinant.

Any pair of owners on a qualifying triple has opposite off-diagonal signs. Orient those pairs by the positive entry and extend arbitrarily to a tournament on the four owners. Every qualifying triple is cyclic there. A tournament on four vertices has at most two cyclic triples: the number of transitive triples is the sum of the four binomial coefficients of the outdegrees taken two at a time (count the unique source). Outdegrees sum to six, so convexity gives at least two transitive triples. In particular at most two labels can be the exceptional positive-cap debtor on this fixed table, simultaneously across both faces and all weights. If the complement of neither debtor is a qualifying triple, the specified low minimizer on that face supplies a nonblank proper true-cap crossing for every positive weight.

Taking one unit to zero need not supply a new cap sign by this argument. In fact each low face has an axis point for each of its debtors $j$: the diffuse race with rate $G^{-1}e_j$ has zero cap and payoff on the other three owners. Hence with weights $(1,\epsilon)$ or $(\epsilon,1)$ the low minimax value stays bounded, and compactness sends the small-weight debt to zero. More precisely the limiting value is the corresponding sole-debt minimum **on the low set**, by comparison with an axis minimizer and subsequential compactness. It is positive. Along a subsequence of unique-blank sources with fixed exceptional label $h$, the zero-cap debtor $k$ always has $u_k=-d_k$. If the small weight belongs to $h$, the limiting sole debtor can therefore have negative assigned payoff and zero cap in this argument. If the small weight belongs to $k$, the limiting sole debtor $h$ keeps positive cap by the normalized cone bound. Neither axis conclusion forces a change of label. Moreover the endpoint can acquire extra Nash heads under taking limits. The generic cycle exclusion alone neither eliminates every blank-only source nor turns a nonblank low-to-high crossing into a repeatable physical return.

## Two exceptional cap menus on actual complementary low states in one table

The following physical calibration attains the two-label count across complementary faces. It uses an arbitrary W9 singleton matrix with mates $01,23$. Choose $\epsilon>0$, $B>0$, and let
$$
 K=\epsilon\begin{pmatrix}
 0&10&2/5&-11\\
 -9&0&-2&7\\
 -1/5&3&0&-4\\
 12&-6&5&0
 \end{pmatrix}.
$$
For every owner $i$ and nonempty rival subset $A$ set $Z_i(A+i)=Z_i(A)-\sum_{j\in A}K_{ij}$. The passive singleton rewards remain the stipulated $G_{ij}$ and all passive higher rewards can be specified independently. At continuation cap $c$ the actual Wait-minus-Quit difference of the native root is
$$
 \Delta_i=c_i\prod_{j\ne i}(1-q_j)+\sum_j K_{ij}q_j.
$$
Each $K_{ij}+K_{ji}>0$. For $c\ge0$, two or more positive hazards yield $\sum q_i\Delta_i>0$, whereas every Nash head requires $q_i\Delta_i\le0$ for every $i$. At $c=B e_0$ a sole mover 0 strictly prefers Wait. Each of the other three sole movers has a rival of zero cap with a negative $K$ entry in its column on triple $123$, so that rival cannot wait. At $c=B e_2$ the same check uses $013$. Thus blank is the unique true-cap Nash head at both vectors, for every $B>0$. This argument does not require any singleton-magnitude symmetry.

To realize both sources, prescribe the sure triple $T=123$ or $T=013$ on one date, all others waiting there. Complete the four clocks finitely. Every unilateral replacement still meets a sure rival, so the true cap is the larger of the two root offers (use the initial date). For $i\in T$ the passive row cell is $A=T-i$, and for $i\notin T$ it is $A=T$. To obtain prescribed cap $c_i$ choose $Z_i(A)=c_i-[-\sum_{j\in A}K_{ij}]_+$. The eight passive cells are distinct as row/subset pairs and none is a singleton. Use $c=B e_0$ on $123$ and $c=B e_2$ on $013$. The participating and abstaining debts are respectively $[\sum_{j\in A}K_{ij}]_+$ and $[-\sum_{j\in A}K_{ij}]_+$. Consequently the two physical debt vectors are
$$
 \epsilon(3/5,5,0,0),\qquad \epsilon(0,0,6/5,6).
$$
Each matched debtor face has two exactly obedient zero-cap observers. The two debtor coordinates are balanced for positive units proportional to those debts. For hard $G$ choose $\epsilon$ sufficiently small for the zero-debtor solo and Schur upper tests ($d_k<L$), then $B$ sufficiently large for both lower bounds on the positive cap. One may also fix $B>0$ and then take $\epsilon$ small enough.

For the hard singleton calibration with mate rewards $3$ and crossed rewards $-1$, even the proper near-blank observer indifference rows give a strict positive passive payoff slope on both faces. Set the zero debtor's root probability to $t$ and solve the two observer indifferences with the positive-cap owner quiet. In this additive table the equations are exactly linear. With $T=123$ the zero debtor is 1 and $(q_2,q_3)=(6/5,3/4)t$; with $T=013$ the zero debtor is 3 and $(q_0,q_1)=(7/9,11/10)t$. Each observer's passive slope is three times its mate's rate minus one times the zero debtor's rate, strictly positive in all four cases. These prescribed low states and their unique menus exist in the same game for independent choices of the cap level and the debt scale. Their optimality among low sources has not been established. The example neither exhibits a positive global gap nor obstructs a uniform equilibrium in this table.

## A chronological cap bound and an axis price for fully diffuse sources

Restrict now to an absorbing, completely diffuse chronology of independent integrable rates with infinite total exposure, no terminal atom or joint tail. Use cumulative joint exposure $s$ in actual chronological order, so rates $x$ sum to one. If observers $a,b$ are initially exactly obedient, this continues at every finite suffix by copying the prefix and optimizing on survival. Write $c_i$ for their assigned payoff and full cap. These are nonnegative (diffuse immediate quitting pays zero), bounded, and absolutely continuous on bounded intervals with $c_i'=c_i-(Gx)_i$. Moreover $x_i c_i=0$ almost everywhere by integrating the gain from waiting through an interval using rival survival.

The two observers cannot both be positive at any finite suffix. On a common positive interval both are quiet and both receive strictly negative singleton drifts from the debtors, giving $c_i'\ge c_i$. This prevents either exiting the interval through zero and contradicts boundedness over infinite exposure. Suppose both start at zero. On a positive component of $c_a$ one has $x_a=0$ and $c_b=0$, hence $(Gx)_b=0$ almost everywhere there. The negative crossed singletons force both debtor rates to vanish. Only $b$ acts, so $c_a'=c_a-G_{ab}$. Such a component cannot start from zero. The identical argument with labels exchanged proves both observers stay at zero throughout.

The controls therefore have the normalized form $(1-y)r^k/T_k+y r^h/T_h$ above. Write $L_i=-S_{ii}/T_i>0$ and $P_i=S_{ij}/T_j>0$ for $j\ne i$. If $\mu=\int_0^\infty e^{-s}y(s)\,ds$, then $u_h=P_h-(P_h+L_h)\mu$ and $u_k=-L_k+(P_k+L_k)\mu$. At each time owner $h$'s passive reward rate is at most $P_h$ times its rival hazard: this holds at each extreme rate (the $h$ extreme has negative drift) and hence on their segment. Integration till any deadline gives $b_h\le P_h$. If $b_k=0$, one also has $\mu=(L_k-d_k)/(P_k+L_k)$ and
$$
 u_h\ge(P_hP_k-L_hL_k)/(P_k+L_k)>0.
$$
The last sign is the negative Schur determinant. These bounds constrain variable diffuse rates and can fail when a joint tail is retained.

Take weights tending to the sole-$k$ axis ($w_k=1,w_h\downarrow0$). If exceptional low minimizers with positive label $h$ along this sequence all admit such a diffuse representation, their limit admits one as well. Indeed the primitives of $y$ are uniformly Lipschitz; diagonal compactness gives a locally uniform limit with derivative in $[0,1]$. Assigned offers and passive receipts through every bounded deadline converge, by integration against the exponential of the integrated rival rate (or integration by parts). This convergence is uniform on compact deadline intervals by equicontinuity. All owners have rival hazard uniformly bounded below by a positive constant on the two extreme directions, hence on their convex hull. Exponential tail bounds give convergence of the full caps, including Never. Thus $h$ is obedient at that limiting sole-$k$ low minimum, starts with strictly positive cap, and $k$ starts at zero cap. Where $c_h>0$ one has $y=0$. Its chronological equation there is $c_h'=c_h-P_h$, preventing a positive component starting at zero. If it ever reaches zero then it must remain zero, requiring $y=y_*=P_h/(P_h+L_h)$ almost everywhere thereafter. The initial phase may last forever.

Let $U=-L_k+(L_k+P_k)y_*>0$, $p=1/T_k$ and $C=U/[1-(1-y_*)p]$. On the constant $y_*$ tail, $k$'s payoff and cap are $U,C$. This tail alone is feasible on the sole-$k$ low axis: the three other owners have zero drift, cap and payoff. Write $\theta$ for survival through the preceding $y=0$ portion, including $\theta=0$ if this portion is infinite. Waiting to the tail's best response yields
$$
 -\frac{L_k}{1-p}(1-\theta^{1-p})+C\theta^{1-p}.
$$
Cap zero thus implies $\theta\le\theta_*=[L_k/(L_k+(1-p)C)]^{1/(1-p)}$. Its actual payoff is $-L_k+(L_k+U)\theta$. Optimality on the axis and the constant-ray competitor give the necessary inequality
$$
 L_k-(L_k+U)\theta_*\le C-U .
$$
For mate $3$ and crossed $-1$, $p=3/5$, $L_k=2/5$, $P_k=P_h=7/5$, $y_*=7/9$, $U=1$, $C=15/13$. Then $\theta_*=(13/28)^{5/2}<16/91$, so the left side strictly exceeds $2/13=C-U$. The strict inequality persists on a neighborhood of this matrix. For these magnitudes a sequence of blank-only low minimizers with fixed positive label $h$ cannot remain completely diffuse to the sole-$k$ boundary. This comparison permits nondiffuse low minimizers, and it does not force positive joint-exit probability from failure of a diffuse representation alone.

### An excluded orientation on every hard matched face

Use $y=P_h/(P_h+L_h)$, $Y=P_k/(P_k+L_k)$ and $q=(1-y)p$. Assume $y\ge Y$. The determinant sign gives $U>0$, and with $A=C/L_k$ one has $(1-q)A=U/L_k$. Direct substitution yields
$$
 p-2q-q(1-q)A=p\,[y-(1-y)(1+U/L_k)]
 =py\,[1-(1-y)(1+P_k/L_k)]\ge0.
$$
Here $1+U/L_k=y(1+P_k/L_k)$ and the last inequality is precisely $y\ge Y$. In particular $qA\le(p-2q)/(1-q)<1$ because $0<p<1$. For $0\le z\le A$ define
$$
 f(z)=\frac1{1-p}\log(1+(1-p)z)+\log(1-qz)-\log(1+(1-q)z).
$$
All denominators are positive. Its derivative has the sign of $z[p-2q-q(1-q)z]$, obtained by subtracting $1/[(1-qz)(1+(1-q)z)]$ from $1/[1+(1-p)z]$. Hence $f(A)>f(0)=0$, also for $y=Y$. Exponentiating gives
$$
 1-(C-U)/L_k=1-qA>(1+(1-q)A)\theta_* .
$$
This strictly reverses the necessary axis comparison. Interchanging $h,k$ interchanges $y,Y$. Thus on each matched face of **every** hard W9 singleton matrix, at least one positive-cap label $h$ cannot occur along a sequence of entirely diffuse exceptional low minimizers with its weight tending to zero relative to the mate's. If $y=Y$ the exclusion applies to both orientations. The sequence and endpoint quantifiers matter: the argument gives no contradiction for a single such label at an arbitrary interior weight, or when the selected sources lack fully diffuse representations.

There is a direct restriction on a single physical date before a completely diffuse absorbing suffix. Suppose exactly one owner has nonzero quit probability there and both observers are obedient with zero payoff and cap at its start. A sure solitary debtor would pay both observers strictly negatively, and a proper solitary debtor forces both continuation assigned payoffs strictly positive by the two Wait recursions. Positive survival transfers observer obedience to that suffix; the impossibility of simultaneous positive observer caps on a completely diffuse suffix was proved above. If the sole mover is an observer, its mate would receive a strictly positive singleton at sure exit, and under a proper move its continuation payoff and cap must instead be strictly negative. This too is impossible on a diffuse suffix. Thus a single solitary initial date with such a suffix cannot give this zero-cap interface. This restriction concerns the specified physical decomposition; it does not extract a prescribed joint atom from arbitrary limits of discrete calendars.
