# A bounded four-price box on the printed W19 cycle

The [signed four-price exterior](#the-whole-real-hostile-joining-price-at-any-of-three-independently-high-prices) covers the entire real $J_{30}$ line as soon as any one of three other prices is sufficiently high. An independent [review of the signed degree and boundary tie](../feedback/SEVEN_POSITIVE__A_BOUNDED_FOUR_PRICE_BOX_ON_THE_PRINTED_W19_CYCLE__BY_RECIPROCAL_INTERIOR.md) checked the proof. No complete class has been settled.

Ordinary mathematics. Fix any hard printed W19 singleton matrix $G$, any signed own levels, and any forty higher entries except for the four native participant pair receipts on the directed cycle
$$
                     0\to3\to1\to2\to0.
$$
An arrow $d\to i$ denotes player $i$'s receipt at the exact pair $\{d,i\}$. Give these four prices any fixed finite lower bounds, for instance their corresponding singleton receipts. There is a finite threshold depending on these fixed data such that the game has an exact stationary equilibrium whenever the largest of the four prices exceeds it. The other three prices are independently unrestricted above their lower bounds. If $R$ is the largest price, owners 0 and 3 and at least one of owners 1 and 2 can be given proper hazards between $c/R$ and $C/R$ for some uniform $0<c<C$. All four hazards are at most $C/R$. Every unilateral deletion still absorbs, so the equilibrium gives a fixed signed uniform payoff. The bounded interior of this four-price fiber remains open. No Lean check is claimed. The strict-class reduction is `finFourUniformPayoff_iff_strictClasses` in [FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean).

Use the printed signs
$$G=\begin{pmatrix}0&-&-&+\\-&0&+&+\\+&+&0&-\\-&+&+&0\end{pmatrix}.$$
Hardness gives $R_0$, local degree one for $y\mapsto\min(y,Gy)$ at zero, $\det G>0$, and $G^{-1}e_2>0$. Outside this necessary matrix branch existing results already give signed existence for all completions, with no new stationarity assertion. See the [class reduction and index](CODEX_ROOT__FIN4_COVERAGE_MAP.md#identifying-the-same-class-across-files).

Write $Y_i$ for the four prices with donors $d_i$, indexed by the receiver. Along any sequence with $R=\max_iY_i\to\infty$, extract $Y_i/R\to\lambda_i\ge0$, with $\max\lambda_i=1$. This permits arbitrary rates, including unbounded sublinear prices. For the actual stage hazards $q$ write $H_i=\prod_{j\ne i}(1-q_j)$, $Q_i$ for the Quit offer, $P_i$ for the unconditional passive exit reward (zero on a rival blank), and $F_i=P_i-(1-H_i)Q_i$. On every fixed compact set in scaled coordinates $x=Rq$,
$$
 R F_i(x/R)\longrightarrow P^\lambda_i(x)
       =(Gx)_i-\lambda_i x_{d_i}\sum_{j\ne i}x_j .
$$
This convergence is uniform. The exact probability of the priced rival singleton is $(x_{d_i}/R)\prod_{k\ne i,d_i}(1-x_k/R)$, while $1-H_i=\sum_{j\ne i}x_j/R+O(R^{-2})$. The passive higher receipts are fixed. The same estimates apply on bounded ambient neighborhoods for the degree calculation. Put $N_\lambda(x)=\min(x,P^\lambda(x))$ coordinatewise. We show it has nonzero degree on a bounded open set whose closure misses zero. Uniform convergence then transfers this degree to every sufficiently late original finite game on the extracted subsequence.

### At least two comparable marks, or a mark supplied by 3 alone

Let $D=\{d_i:\lambda_i>0\}$, and use this argument when $|D|\ge2$ or $D=\{3\}$. On the boundary of $[-K,K]^4$ the image of $N_\lambda$ misses the whole ray $t\mathbf1$, $t\ge0$, for all sufficiently large $K$ (chosen for this limiting direction). A negative coordinate cannot occur at a ray preimage. Otherwise suppose $K\to\infty$, put $y=x/K$, and pass to a subsequence $y\to w\ge0$ with $\max w_i=1$. Every row has
$$
 (Gy)_i\ge K\lambda_i y_{d_i}\sum_{j\ne i}y_j\ge0.
$$
Consequently $Gw\ge0$ and $w_d=0$ for each $d\in D$, since its own $y_d$ is among its receiver's rival coordinates. Also $0\le t/K\le\min_i y_i\to0$. For an active coordinate $w_i>0$ in an **unmarked receiver row** $\lambda_i=0$, the exact normalized equation $\min(y_i,(Gy)_i)=t/K$ gives $(Gw)_i=0$.

An admissible $w$ must have $w_3>0$, since otherwise row 0 forces $w_1=w_2=0$ and row 1 then forces $w_0=0$. Thus $D=\{3\}$ is impossible at infinity. If $|D|\ge2$, its complement can support at most two positive coordinates. One positive coordinate is excluded by a hostile foreign receipt in every column. For two positives, both cross receipts must be positive, by the two active inequalities. The only reciprocal positive pair containing 3 is $\{1,3\}$. Thus $D=\{0,2\}$, and its receivers on the selected cycle are $\{3,0\}$. Active owner 1 is unmarked, so $(Gw)_1=0$, in contradiction to $G_{13}w_3>0$. This proves ray avoidance. The last active-row equation is needed: in general absence of a marked donor from an admissible direction alone does not exclude that direction from the cone.

Translation of the target along the ray to beyond the image of the closed cube gives degree zero on the whole cube. At the origin the local degree is one since the quadratic correction is $O(\|x\|^2)$ and $R_0$ bounds $\|\min(x,Gx)\|$ below by a positive constant times $\|x\|$. Excision gives degree minus one in an annulus with closure away from zero.

### A single remaining comparable mark

If $D=\{0\}$ or $D=\{2\}$, the sole mark is respectively $0\to3$ or $2\to0$, with coefficient one. Its complementary pair is respectively $\{1,2\}$ or $\{1,3\}$, both reciprocal positive. The [named supplier theorem and scaled local degree](ASTRA_NAMED_PAIR__A_POSITIVE_STATIONARY_EXTERIOR_AND_A_FINITE_W19_PRICE_RETURN.md#a-named-positive-stationary-exterior-and-a-finite-w19-price-return) give an isolated nonzero-degree zero of $N_\lambda$ with both supplier and receiver positive. More explicitly, for receiver $i$ and donor $d$ choose the nonzero-degree solution to $\min(y,Gy-e_i)=0$ with $y_d>0$. The degree calculation uses the sign of the two complementary receipts and $\det G>0$. Near that point $A(y)=y_d\sum_{k\ne i}y_k>0$, and $y\mapsto y/A(y)$ is a smooth involution. At $x=y/A(y)$, $N_\lambda(x)=\min(y,Gy-e_i)/A(y)$, so local degree is nonzero. When $D=\{1\}$, the receiver is 2; use instead the strictly positive solution $y=G^{-1}e_2$. Its local degree is nonzero because $G$ is invertible. The same involution applies. These arguments use a neighborhood in the limiting equations; sublinear unbounded nonselected prices disappear uniformly there just as fixed entries do.

### Activity, uniform constants, and signed payoff

Every nonzero zero $x$ in any of these compact isolating regions satisfies $x\ge0$, $Gx\ge0$, and hence $x_3>0$. If $x_0=0$, the marked correction in active row 3 vanishes, so $0=(Gx)_3=G_{31}x_1+G_{32}x_2$. Hence $x_1=x_2=0$, leaving the impossible singleton support. The support cannot be $\{0,3\}$ either since $G_{30}<0$. Therefore $x_0,x_3,\max(x_1,x_2)$ are all positive. The zero set on each compact isolating closure is compact, misses zero and its boundary, and supplies positive lower and finite upper bounds on these quantities (and an upper bound on all coordinates). Degree stability places roots of the scaled finite-game system in the same set for all sufficiently large prices along the subsequence; its limit points are zeros just described. They are genuine stationary hazards $q=x/R$, strictly below one, with at least three proper players. The one-date stationary comparisons at these hazards imply full terminal optimality by summing the geometric series for every stopping deadline against absorbing rivals.

Uniform constants over relative price directions follow either by a finite cover of the compact normalized price simplex or by contradiction. In the latter argument a failed bound would produce a sequence $R_n\ge n$ with no stationary solution satisfying the stated bounds with $c=1/n$ and $C=n$. The convergent price-direction subsequence has a fixed isolating region delivering strictly better bounds for every large $n$, a contradiction. No uniformity over the forty fixed coordinates or singleton magnitudes is asserted. A remaining question is whether another component of original solutions can cover the bounded four-price interior when these stationary roots disappear.

## The large-cube index for every fixed limiting price direction

The named-axis construction can also be replaced by the far-boundary proof for each single mark. In fact the annular degree is minus one for **every fixed normalized limiting direction**. Write the printed rows as $(0,-a,-b,c)$, $(-d,0,e,f)$, $(g,h,0,-i)$, $(-j,k,l,0)$. Hardness requires $dl>je$ and
$$
           \frac{bjf}{dl-je}<c<\frac{afj}{dk}.
$$
See the [W19 magnitude conditions](ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE.md). Use the same putative normalized escape $w$ as in the preceding large-cube proof, so active unmarked rows satisfy equality and $Gw\ge0$.

- If the only mark is $0\to3$, then $w_0=0$. Row 2 excludes support only on 2 and 3, since $w_3>0$. Hence $w_1>0$ and its unmarked equality contradicts $G_{12}w_2+G_{13}w_3>0$.
- If the only mark is $2\to0$, then $w_2=0$. Support on the pair 13 is impossible by the active unmarked row 1. The previous two-support test therefore forces exactly support 013. The unmarked active equations in rows 1 and 3 give $w_0=fw_3/d$ and $w_1=jfw_3/(dk)$. The resulting row 0 is strictly negative by the upper bound on $c$.
- If the only mark is $1\to2$, then $w_1=0$ excludes the only feasible two-owner support. The unmarked active equations on support 023 give $w_2=cw_3/b$ and $w_0=lcw_3/(jb)$. The resulting row 1 is $[f-c(dl-je)/(jb)]w_3<0$ by the lower bound on $c$.

Thus for each fixed direction all sufficiently large cubes have ray-free boundary. This index belongs to the limiting polynomial and its root annulus. Its cube size is allowed to depend on that fixed direction. Neither this calculation nor the exterior existence theorem controls escape across a chosen hazard boundary while continuing the finite game to arbitrary interior prices.

## One named price and twenty-one simultaneously unrestricted receipts at every magnitude

The sign of a sufficient price tail for $J_{30}$ can be selected from the singleton matrix alone. Use the same positive letters above, and let $B=db/(ec+fb)$. For $g/i>B$, keep owner 1 silent and take $J_{30}$ sufficiently positive. For $g/i\le B$, keep owner 2 silent and take $J_{30}$ sufficiently negative. In each case only twenty-two other higher entries need to be fixed, without any joining-sign restrictions. The seven higher coalitions containing the quiet owner in each of the three active players' rows give twenty-one invisible receipts, independently arbitrary over the entire real space. For each finite price on the indicated tail, one three-player stationary equilibrium and its actual signed payoff work for all of those choices. The negative tail does not require $J_{30}$ to have positive joining increment. This construction uses the idea of [the silent W1 triple](RECIPROCAL_INTERIOR__TWO_PROPER_PLAYERS_AND_THE_W1_ENTRANT_ROW.md#prescribing-forty-two-higher-entries-before-the-full-real-line).

Normalize the small hazard of 3 to $t$ and write $q_j=t x_j$. In the positive-tail case take $x_1=0,x_3=1,x_0=i/g,x_2=c/b$. The two rows 0,2 of $Gx$ vanish. Quiet row 1 is strictly positive by $g/i>B$. Row 3 is strictly positive as $B>bj/(cl)$, equivalent to $c(dl-je)>bjf$. In the negative-tail case take $x_2=0,x_3=1,x_0=f/d,x_1=c/a$. The two rows 0,1 vanish and row 3 is strictly negative by $c<afj/(dk)$. For the quiet row 2 take $w>0$ proportional to $G^{-1}e_2$ with $w_3=1$. Its equations give $w_0=(f+ew_2)/d$, $w_1=(c-bw_2)/a$ and $g w_0+h w_1>i$. If $g/i\le B$ then
$$
 g w_0+\frac{gea}{db}w_1=\frac gd(f+ec/b)\le i,
$$
so $h>gea/(db)$. The difference between the new quiet row and its strictly positive value at $w$ is $(hb/a-ge/d)w_2>0$.

On the positive branch solve $F_0=F_2=0$ in scaled $x_0,x_2$ near this point using the implicit function theorem. The bounded fixed entries give polynomials $F_j/t$ across $t=0$, with Jacobian rows $(0,-b),(g,0)$. On the negative branch solve $F_0=F_1=0$ in $x_0,x_1$ with rows $(0,-a),(-d,0)$. The signs of their determinants are irrelevant; both are nonzero. In each case the quiet row still strictly prefers waiting at small $t>0$, and the appropriate hazards remain proper. From the stationary comparison in row 3 set
$$
 J_{30}(t)=\frac{F_3^{\,0}(q)}
 {(1-H_3)q_0(1-q_1)(1-q_2)},
$$
where the superscript denotes evaluation at zero for the marked receipt. The numerator is $t(Gx)_3+O(t^2)$ with the stated sign; the positive denominator is a positive constant times $t^2$ to leading order. Continuity covers a whole positive or negative half-line. All unilateral deviations still face geometric absorption, and the invisible receipts affect none of the four comparisons or the prescribed payoff.

More generally these two sufficient magnitude tests are independent: the positive formula applies whenever $g/i>B$, while the negative formula applies whenever $gf/d+hc/a>i$. If both strict tests hold, then for every specification of the other forty-three receipts the unresolved part of the entire real $J_{30}$ line is bounded on both sides. The stationary triple changes its silent owner between the two ends. Neither branch has yet been continued through an arbitrary intervening finite price.

## The whole real hostile joining price at any of three independently high prices

**Signed four-price exterior.** Fix the forty other native higher entries arbitrarily and fix finite lower bounds on $J_{02},J_{13},J_{21}$ only. Allow $J_{30}$ to range over the whole real line. For every hard W19 magnitude there is $H<\infty$ such that
$$
                   \max\{J_{02},J_{13},J_{21},|J_{30}|\}>H
$$
gives an exact absorbing stationary equilibrium and a fixed original uniform payoff. Thus making **any one** of the first three prices sufficiently positive covers the **entire real $J_{30}$ line**, uniformly over the other two prices above their independent lower bounds. The selected profile and payoff may change with all four actual prices. The previously established common-profile assertion on twenty-one unseen cells is a separate conclusion with its specified silent owner.

Use the absolute maximum scale $R$ in the displayed inequality and extract the limiting signed ratios $\lambda_i=Y_i/R$. If $\lambda_3\ge0$ use the positive-direction degree argument already proved, which needs only nonnegative limiting coordinates and total normalized maximum one. The negative part of a finite unbounded sublinear price vanishes on the chosen compact scaled region.

First let $\lambda_3<0$ and suppose at least one of $\lambda_0,\lambda_1,\lambda_2$ is positive. We claim that the signed limiting minimum map again misses $t\mathbf1$ for $t\ge0$ on all sufficiently large cube boundaries. Suppose otherwise and take $y=x/K\to w$ as before. Every positive price forces its donor's limiting coordinate to vanish, since its receiver's linear term is bounded and the negative quadratic contribution has a factor at least $K\lambda_i y_{d_i}^2$. Hence $t/K\to0$. The three nonnegatively marked rows still satisfy $(Gw)_0,(Gw)_1,(Gw)_2\ge0$. The first two imply $w_3>0$, since otherwise $w_1=w_2=0$ and then $w_0=0$. In particular $\lambda_1=0$, since a positive mark there would exclude donor 3. The normalized row-3 minimum equation and $w_3>0$ give
$$
  (Gy)_3+K|\lambda_3|y_0\sum_{k\ne3}y_k=t/K
$$
eventually. Thus $w_0=0$. If $w_1>0$, its unmarked active equation gives $(Gw)_1=0$, impossible since $e w_2+f w_3>0$. Now $w_0=w_1=0$ gives $(Gw)_2=-i w_3<0$, a contradiction. Outer degree zero and local degree one give the required compact annulus of nonzero degree. No comparability between any two positive finite prices is assumed.

It remains to treat the direction with only $\lambda_3=-1$. We use the negative-axis minimum map $L(y)=\min(y,Gy+e_3)$. Write $E=gf/d+hc/a-i$. If $E>0$, take $z=(f/d,c/a,0,1)$. Then $(Gz)_0=(Gz)_1=0$, $(Gz)_2=E>0$, and $(Gz)_3=-jf/d+kc/a<0$ by the hard upper magnitude bound. Scaling $z$ by $1/[-(Gz)_3]$ gives a root of $L$ with strict slack in row 2. Its local degree is nonzero since the active principal minor $\det G_{013}>0$: the diagonal inverse coordinate $(G^{-1})_{22}>0$ and $\det G>0$.

For $E<0$ let $w>0$ be proportional to $G^{-1}e_2$ and normalize $w_3=1$. Along the segment from $z$ to $w$ rows 0 and 1 vanish identically. Row 2 goes from $E<0$ to strictly positive, while row 3 goes from strictly negative to zero. At the interior zero of row 2 all four coordinates are positive and row 3 is strictly negative. Rescaling again gives an interior negative-axis root of nonzero local degree $\operatorname{sign}\det G$.

When $E=0$, the same point from $z$ is a root with row 2 tied at its zero coordinate. Its local index is still nonzero. Locally the three positive rows select their linear residuals, so they can be used as coordinates together with $y_2$, by $\det G_{013}>0$. With these three residuals held at zero, row 2 becomes $\min(y_2,\kappa y_2)$ with Schur coefficient $\kappa=\det G/\det G_{013}>0$. For nearby fixed values of the three residuals the second branch acquires only an additive constant. The scalar minimum remains strictly increasing, continuous and locally invertible, giving nonzero index also at the tie.

At any of these negative-axis roots the homogeneous quadratic $A(y)=y_0\sum_{k\ne3}y_k$ is positive. For $x=y/A(y)$ the signed limiting polynomial has $N_\lambda(x)=L(y)/A(y)$, so the nonzero degree transfers to a compact neighborhood away from zero. This treatment includes arbitrarily large favorable prices growing sublinearly compared to $|J_{30}|$.

For clarity, every nonzero limiting root selected in the signed argument has $x_3>0$, $x_0>0$, and at least one of $x_1,x_2>0$. Indeed rows 0,1,2 still have nonnegative linear values and so force $x_3>0$. At $x_0=0$ the signed correction of row 3 vanishes, and its active equation would force $x_1=x_2=0$ from the two positive singleton receipts, contradicting row 2. A root supported only on 03 would have unmarked or nonnegatively marked row 1 with $(Gx)_1\ge0$ and row 3 with a possible positive correction, so the positive-price argument excluding this pair cannot be reused without checking it. Instead for a root supported on 03, the marked term in active row 0 is zero because its donor 2 is absent; $(Gx)_0=c x_3>0$ contradicts the row-0 equality. This also supplies the same uniform inverse-price bounds for the three proper hazards on the signed exterior. Degree stability and the compactness argument over price directions are otherwise unchanged. The proof does not imply a single degree annulus valid at every original interior price.

## Actual exchanges between the exact pair and its two singleton outcomes at both finite prices

Suppose a given signed W19 game fails. Freeze **all forty-three** other higher entries and write $y$ for $J_{30}$ only. Let $e(y)$ be the infimum over original independent calendars of the maximum unrestricted signed terminal regret. It is $2$-Lipschitz in $y$ by payoff coupling, and its zeros give fixed original uniform targets by the terminal equivalence. The component of $\{e>0\}$ containing the supplied price $y_0$ is a bounded interval $(y_-,y_+)$ by the signed exterior. Thus both endpoints are finite and are solved on these same 43 entries. The following pathwise tests apply at all magnitudes. They specialize the [opposite chronological price tests for varying a singleton](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md) to a fixed joining coalition instead.

At each endpoint take any vanishing-regret approximating sequence, or its conditional restarts at any sequence of dates whose original joint reach is bounded below. Child obedience passes to these suffixes by copying the prefix. In fact all four endpoint full regrets vanish there. On restoring $y_0$ only row 3 can acquire a debt, and it must be at least $e(y_0)-o(1)$ by the definition of that original gap. Set $\delta_-=e(y_0)/(y_0-y_-)$ and $\delta_+=e(y_0)/(y_+-y_0)$.

Choose **any** pure interior-price deadline $t$ that is within $o(1)$ of 3's full best reply on the given suffix (Never is allowed). In original private deadline coordinates relative to that restart put
$$
 r_t=\Pr(T_0=t<T_1,T_2)\quad(t<\infty),\qquad
 r_\infty=0,\qquad p=\Pr(T_0=T_3<T_1,T_2,\ T_0<\infty).
$$
The mark frequency of that reply is $r_t$ and the prescribed frequency is $p$. Subtracting the endpoint regret test for the same deadline from its interior-price gain gives
$$
    r_t-p\ge\delta_- -o(1)\quad\text{at the lower endpoint},\qquad
    p-r_t\ge\delta_+ -o(1)\quad\text{at the upper endpoint}.
$$
These scalar comparisons have an exact meaning on the underlying common clock draws. Every *new* marked exit produced by moving 3 to finite $t$ was either a physical solo 3 before $t$ or a physical solo 0 at $t$. On such an event $T_0=t<T_1,T_2$ and the original $T_3$ lies strictly on one side of $t$. Every *lost* marked exit becomes either solo 0 (the original pair was before $t$) or solo 3 (it was after $t$); if $t$ is Never all losses become solo 0. This accounts exactly for $r_t-p$ as mass gaining the mark minus mass losing it. Thus at the lower endpoint a net single-to-pair exchange has mass bounded below on each restart and requires a **single finite deadline** with at least that much rival-only solo-0 mass. At the upper endpoint the opposite net exchange removes actual prescribed pair mass on the same source by an interior maximizing reply. Other exit outcomes can change on other draws.

In particular at the initial date of every such restart both players 1 and 2 wait with probability at least $\delta_\pm-o(1)$: occurrence of the named future rival-only or actual exit requires both to wait there. At the upper endpoint there is also a date of material actual prescribed exact-03 probability at material joint reach. For example if total exact-03 mass is at least $d>0$, discard the tail of joint survival below $d/2$ (mass at most $d/2$), dates with $\min(q_0,q_3)<d/8$ (at most $d/4$ since $\sum S(q_0+q_3)\le2$), and dates with $(1-q_1)(1-q_2)<d/8$ (at most $d/8$ since $\sum S q_0 q_3\le1$). Some remaining date has exact-03 probability at least $(d/2)(d/8)^3$. No clock compression, public mixing or compatibility between the two endpoint calendars is assumed. Reconciling these opposite physical exchanges while keeping the other three full original caps controlled is the unresolved issue.
