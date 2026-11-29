# Two finite grand prices at a staggered four-player return

At the rational matched table below, both outsiders are indifferent to entering a scheduled pair's date. An open neighborhood of genuine games admits the staggered return whenever the two outsiders' centered grand rewards satisfy $(R_2-9)_+(R_3-2)_+<162$. The scheduled owners' two grand rewards can take any finite values. All four choices of the two outsiders' entry support occur near the displayed table, including both outsiders mixing at the common date and at their subsequent private dates. The displayed table excludes every opening with a sure quitter. The result concerns a neighborhood for each fixed choice of the four prices. An independent stationary fallback covers every finite pair of outsider grand prices with the other two grand rewards near the printed values, uniformly over seven higher entries in row 3.

On the other side of the hyperbola, arbitrarily small positive price changes defeat every sufficiently nearby return of this form. The exclusion allows aperiodic variation of every hazard and arbitrarily many subdivisions of the solo phases. On the hyperbola the two scheduled owners' grand prices first enter through a quadratic term. A separate construction produces this local bifurcation on every strict matched singleton matrix, with both marked passive prices strictly positive and less than three times the singleton payoff bound. These are local results on original games, in ordinary mathematics. W9 with arbitrary higher rewards remains open. [Staggered construction](ASTRA_STAGGERED_CLOCKS__TWO_PASSIVE_PAIR_PRICES_AND_SEPARATE_MATE_DATES.md)

## The finite table and its contacts

Let native singleton rewards be 3 for the mate, $-1$ for either crossed owner and 0 for one's own quit. The mates are 01 and 23. All 60 native entries are specified here in column order $1,2,\ldots,15$, where the coalition with mask $m$ consists of positions set in its four binary digits, least significant digit for player 0.

```
0   3   147/47  -1  -2        278/1175  -897/1175  -1   0           63556/3525   67081/3525   0  -1   0  -1
3   0   147/47  -1   4451/1175  0        5626/1175  -1  -3449/3525  -2          -6974/3525   0   0  -1  -1
-1 -1    -7/5    0  -3          0           3/5      3   0               0            0      -1  -1   9   9
-1 -1    -1/2    3   0          0           0        0  -101/100         2          -99/50    4  -1   1  -1
```

Original own singleton levels are arbitrary row translations of every nonempty coalition. This is a hard W9 singleton matrix. In the symmetric and antisymmetric pair coordinates its singleton map has eigenvalues $1,5,-3,-3$, and its inverse has within-group diagonal $2/15$, mate entry $7/15$, and crossed entries $1/5$.

In chronological order use one A date with independent hazards $(p,q,x,y)$, a solo segment for 2 with total conditional hazard $u$, and a solo date for 3 with hazard $v$. Repeat. Let $P_i,H_i,Q_i$ be player $i$'s unconditional passive receipt, rival survival and forced quit offer on A. In particular $P_i$ excludes the blank and $Q_i$ includes quitting alone. Define

$$
 F_i=P_i+H_i[-u-(1-u)v+(1-u)(1-v)Q_i]-Q_i\quad (i=0,1),
 \qquad F_2=P_2+3v/(1-v),\qquad F_3=P_3+3H_3u.
$$

Under small perturbations of the singletons use their actual entries in these equations. The two summands $-u,-(1-u)v$ then use the respective crossed singletons. At a zero with the four scheduled hazards proper, the A values are $(Q_0,Q_1,P_2,0)$. The two outsider comparisons are

$$
 d_2=Q_2-P_2,\qquad d_3=Q_3,\qquad 0\le(x,y)\perp -d\ge0.
$$

Indeed each outsider is indifferent between quitting and waiting on its own solo segment. For 2 the start of that segment has value zero since the following solo chance gives $3v+(1-v)P_2=0$. For 3 the value at the next A is zero, and the preceding segment pays it 3 on a quit by 2. These recursions also prove that a passive choice on A attains the displayed A value. Owner 2's offer for joining 3 is negative. The two scheduled owners' waiting values through the solo segments are strictly positive at the table and remain so locally. At the central clock the values just after A and immediately before the slot of 3 are $3/47$ and $33/47$ for each. Their forced offers on that last slot are nonpositive. These last inequalities have strict slack. Subdivide the solo-2 segment into $n$ equal hazards $1-(1-u)^{1/n}$. Each quiet recipient's forced quit there earns at most the largest hazard times a fixed table payoff bound, and its assigned value is nonnegative. Earlier waiting gains are nonpositive and the advantage of the single quit deadline is bounded by this same error. Every deletion faces a proper rival per tour. Thus Never and signed translations are priced by geometric absorption. Pure-time extremality or direct mixing checks every behavioral replacement. The A target is independent of $n$ and the original game has a fixed uniform-equilibrium payoff. Here $Z_3(23)=4>3$ at the printed table, so the last positive solo-2 subdate of each finite subdivision does give 3 a small gain.

The central clock is

$$
 (p,q,u,v)=(1/3,1/3,3/8,1/6),\qquad x=y=0.
$$

At this point $P_2=Q_2=-3/5$, $P_3=-1/2$, $Q_3=0$. The Jacobian $F_{(p,q,u,v)}$ is

$$
 \begin{pmatrix}0&1009/1128&-160/141&-40/47\\1009/1128&0&-160/141&-40/47\\-4/5&-4/5&0&108/25\\-5/4&-5/4&4/3&0\end{pmatrix},
 \quad \det=-15860471/1988100.
$$

Thus the four clocks are smooth functions of $(x,y)$ and of the table near the central data. At the center their derivative in $(x,y)$ is

$$
 \begin{pmatrix}1&1\\0&0\\-1/16&15/16\\5/27&-85/324\end{pmatrix}.
$$

One way to obtain this calibration is to change both passive and participating rewards on a scheduled owner's edge above its mate and exactly one outsider. Its joining difference at every nonempty rival set stays fixed. Adding $c$ to the pair of entries changes the corresponding opening-hazard derivative of its contact by $(25/216)c$ and leaves the base values fixed. The four changes, ordered by scheduled owner and then outsider, were $(278/1175,63556/3525)$ and $(4451/1175,-3449/3525)$ from zero passive rewards there. They select $p_x=p_y=1$, $q_x=q_y=0$.

The central grand vector is $(-1,-1,9,-1)$. Changing the grand vector leaves all these clock derivatives fixed. The first two grand rewards require both outsiders present when a scheduled owner quits. Each outside grand requires both scheduled owners and the opposite outsider. The reduced entry derivative therefore is

$$
 J=d_{(x,y)}=\begin{pmatrix}-1&A\\ B&-2\end{pmatrix},\qquad A=(R_2-9)/9,\quad B=(R_3-2)/9.
$$

For a direct check, the joining increments $Q_2-P_2$ against rival sets $0,1,01$ are $-2,1,2$. The gradient in $(p,q)$ is $(-1,2)$ at the center. When outsider 3 enters, the increments against $3,03,13,013$ at the stated grand are $-4,-1,9,9$, whose expectation under the two $1/3$ trials is 1. The gradient of $Q_3$ in $(p,q)$ equals $(-2,101/100)$, and conditional on adding 2 the offers against $2,02,12,012$ are $4,-1,1,-1$, with expectation $5/3$. These yield $J$ after the clock retuning.

## Existence at finite prices

If $A_+B_+<2$, there is a vector $w>0$ with $w_1>A_+ w_2$ and $2w_2>B_+ w_1$. On the box $[0,\rho w_1]\times[0,\rho w_2]$, the corresponding entry excess is strictly negative on each upper face for all sufficiently small fixed $\rho>0$, by the first-order expansion and these strict inequalities. They persist under a sufficiently small perturbation of all original entries. Brouwer applied to the coordinatewise projection of $z+d(z)$ on this box gives the two required complementary entry shares. The four independent clocks remain proper and each tour can continue with positive probability. The two core grand entries are wholly free when choosing the center. This argument does not require either outsider grand to be large.

At the printed table the strict comparisons against nonempty rival sets prescribe the following actions whenever the specified predecessor is pure and a sure rival is present. Owner 0 negates 2, owner 2 copies 1, owner 1 negates 3, and owner 3 negates 0. If anybody were sure, propagating these rules first to the other three forces at least one more sure quitter, since at least two of these three edges are negations. The initial quitter must now also obey its predecessor. Three negations around the four-cycle give a contradiction. Thus no actual punishment continuation can support a sure head. This argument persists in a neighborhood of the printed table.

All four entry supports occur arbitrarily near this no-sure center. Choose small nonnegative $(x,y)$ with any desired support, solve for the four clocks, and independently shift $Z_2(012)$ and $Z_3(013)$ to make each active outsider's excess zero and each inactive one's strictly negative. The price coefficients are $pq(1-y)$ and $pq(1-x)$, bounded away from zero, and the four contact equations use neither price. At both active shares every grand reward is read at a positively reached date. This is a construction of physical play. It does not assert that the grand exit is compulsory in every equilibrium of these tables or that the stationary regret has a gap.

## A stationary fallback covers the entire outside grand plane on this calibration

At the printed values of the scheduled owners’ grand rewards, every pair of outsider grand prices actually has a stationary fallback, including the unfavorable side for staggered entry. The statement is uniform over a neighborhood of the other controlled native entries. Seven of the eleven higher entries of row 3 can vary by arbitrary amounts, independently of $R_2$. Its only four controlled higher entries are $Z_3(01),Z_3(03),Z_3(13),Z_3(013)$. The original own levels are unrestricted. Thus the preceding neighborhood of actual staggered calendars is not itself a separating example from all stationary sufficient conditions. The price-uniform fallback here does not cover arbitrary W9 data.

Here use $f_i=P_i-(1-H_i)Q_i$ for a **stationary** row of probabilities $(p,q,u,v)$. When every owner faces a positive rival hazard, its full-deviation conditions are $f_i=0$ for proper hazards, $f_i\ge0$ for a quiet owner and $f_i\le0$ for a sure owner. Indeed Never pays $P_i/(1-H_i)$ and every fixed deadline interpolates between this payoff and $Q_i$. The fallback has two cases at the finite price 2500.

* For $R_2\le2500$, put $u=0$, $43/1000\le v\le46/1000$. At each such $v$ the quadratic core equations $f_1(p,0,v)=0$ and $f_0(q,0,v)=0$ have unique crossings on $[.95,.99]$ and $[0,.025]$, respectively. The first crosses from positive to negative and the second from negative to positive. Uniqueness and simplicity in the indicated interval follow because a polynomial of degree at most two has opposite strict endpoint signs. Thus $(p(v),q(v))$ is continuous. At the left and right endpoints of the $v$ interval the residual $f_3$ is strictly negative and positive, respectively, on the selected branch. The intermediate value theorem supplies a proper 013 stationary profile. At $R_2=2500$ the quiet owner's $f_2$ is strictly positive along the full $v$ interval. Lowering its grand reward can only increase its stationary residual. These comparisons use only the four indicated higher entries of row 3.
* For $R_2\ge2500$ take the triangle $u,v\ge0$, $u+v\le.30$. Each core residual, as a polynomial in its mate's hazard, is strictly positive at $.40$. It is strictly negative at 0 off the blank. For the latter bound put $w=u+v$: at zero mate hazard its passive receipt is $-w+2uv\le-(1-w/2)w$ and its forced offer has absolute value at most $2w$, while $1-H_i\le w$. Thus each residual is at most $-(1-5w/2)w$. The negative linear margin persists under small reward perturbations. At the blank set both core hazards to zero. Elsewhere the unique rising core crossings in $(0,.40)$ give positive continuous functions $p(u,v),q(u,v)$. At the blank the only zero in $[0,.40]$ is 0, and the implicit function theorem there gives the analytic branch. At $R_2=2500$, the reduced $f_2$ is strictly negative on the full outer edge $u+v=.30$. Raising $R_2$ only decreases it. All other values in row 3 are immaterial to these inequalities.

For the second case, let $f$ denote the two leaves' reduced fields on the triangle. Their derivative at the blank is the Schur complement of the stationary singleton equations, with diagonal $-2/3$ and both off-diagonal entries $7/3$. The local degree of $y\mapsto\min(y,f(y))$ is $-1$. Its homogeneous approximation has no nonzero complementary vector, and shifting the linear leaf field by a small negative constant vector with equal coordinates forces an interior root, whose active determinant is negative. The outer degree on a slightly extended triangle is zero: one can take an ambient $\ell^1$ ball, extending by positive parts on the other orthants. Any zero has nonnegative coordinates, and the outer nonnegative edge has $f_2<0$. Homotoping $f_2$ to $-1$ keeps the boundary zero-free; the final minimum has no zero. Excision supplies a nonzero complementary root, with two positive core hazards and at least one positive leaf. The allowed perturbations preserve the local degree by the homogeneous nonzero-root exclusion. All strict signs at positive radius are compact and use none of the free entries. Both price cases therefore persist in a common neighborhood of the controlled payoffs, uniform over the eight arbitrary entries including $R_2$.

For the finite inequalities, [the exact interval checker](../experiments/ASTRA_MIDDLE_ENTRY__FINITE_STATIONARY_ALTERNATIVES.py) evaluates the displayed multilinear formulas using dyadic endpoints and integer outward rounding. Run `python3 math/experiments/ASTRA_MIDDLE_ENTRY__FINITE_STATIONARY_ALTERNATIVES.py`. It encloses the two 013 core roots for each of 32 intervals in $v$, checks both endpoint signs for $f_3$ and the strict quiet $f_2$ bound throughout, verifies the core upper faces on a $16$ by $16$ covering of the whole square, and encloses the two core roots on each of 256 intervals along the outer edge before checking $f_2<0$. The bisections discard an endpoint only after a strict interval sign proves the side on which the unique core root lies. This is an exact finite certificate on the printed table, checked with Python ordinary arithmetic outside Lean.

## An obstruction independent of period

Fix grand prices with $A,B>0$, $AB>2$. Increase both $Z_2(012)$ and $Z_3(013)$ by $9t$ for any sufficiently small $t>0$. There is a fixed neighborhood of the central clocks and zero entries in which arbitrarily accurate profiles of the stated roster are impossible. Each tour can have its own $(p_k,q_k,x_k,y_k,u_k,v_k)$. The number of solo subdates per tour can vary without bound. For the exclusion both solo segments can be subdivided. The neighborhood is chosen before $t$.

To prove this, first impose exact obedience in the game that checks the opening and each solo segment as a whole. Let $z_k=(x_k,y_k)$ and $X_k=(p_k-1/3,q_k-1/3)$. The positive private hazards imply each private owner must be indifferent to quitting and waiting through its segment. The A value of 2 in tour $k$ is $P_{2,k}$ and that of 3 is zero. Hence $u_k=-P_{3,k}/(3H_{3,k})$ depends only on the current opening, and $v_k=-P_{2,k+1}/(3-P_{2,k+1})$ only on the next. In the two scheduled contact equations use the actual $Q_{i,k+1}$ for waiting to the next round. These smooth equations have form

$$
 C X_k+D X_{k+1}+E z_k+L z_{k+1}+e_k=0,
 \qquad |e_k|\le c\rho(|X_k|+|X_{k+1}|+|z_k|+|z_{k+1}|)
$$

on a radius-$\rho$ neighborhood. Their constant and nonlinear terms are independent of the two price increases $9t$. The two clock matrices have the same symmetric and antisymmetric eigenvectors. Explicitly

$$
 C=\tfrac1{47}\begin{pmatrix}-50&-59\\-59&-50\end{pmatrix},\qquad
 D=\begin{pmatrix}-200/1269&1225/1128-200/1269\\1225/1128-200/1269&-200/1269\end{pmatrix}.
$$

For example the current derivative through $u_k$ is $(-160/141)(15/16)=-50/47$ in each column. The next one through $v_k$ is $(-40/47)(5/27)=-200/1269$. The off-diagonal next offer contributes $(25/72)(147/47)=1225/1128$. The symmetric eigenvalues satisfy $|C_+|>|D_+|$, while $|C_-|<|D_-|$. For either scalar mode, moving the smaller term to the right and summing absolute values on $1\le k\le N$ bounds $(||C_\pm|-|D_\pm||)\sum|X_k^\pm|$ by the sum of the forcing plus a constant times $\rho$ for the endpoints. Absorbing the $O(\rho)\sum |X_k|$ remainder therefore gives

$$
 \sum_{k=1}^N |X_k|\le c'\left(\rho+\sum_{k=1}^N|z_k|\right)
$$

uniformly in $N$. Summing the original signed equations, eliminating the mean using the invertible $C+D$, and using the displayed constant-period clock derivative gives

$$
 \sum_{k=1}^N X_k=\sum_{k=1}^N(x_k+y_k,0)+O\left(\rho+\rho\sum_{k=1}^N|z_k|\right).
$$

Indeed $-(C+D)^{-1}(E+L)$ is exactly that derivative from constant openings. The entry excesses depend only on the current opening even in time-varying play. Their baseline sums are consequently $J\sum z_k+O(\rho+\rho\sum|z_k|)$. Each actual entry excess also has the positive $9t$ term with coefficient $pq(1-y)$ or $pq(1-x)$ bounded below on the neighborhood. There is a positive covector $\lambda$ with both components of $\lambda J$ strictly positive, since $AB>2$. Reducing $\rho$ gives

$$
 \sum_{k=1}^N\lambda\cdot d_k \ \ge\ c_1 Nt+c_2\sum_{k=1}^N|z_k|-c_3\rho.
$$

Obedience requires $d_k\le0$ even for outsiders who choose zero opening probability. Letting $N$ grow contradicts this requirement.

For vanishing-regret calendars in the neighborhood, compress every solo segment to one decision and retain only deviations that wait through it or, for its owner, stop there. During that owner's segment there are no rival hazards, so its value of choosing to quit anywhere there and its value of waiting through are exactly the two single-segment offers. For a silent tester merely retaining Wait on another owner's solo segment suffices. These policies lift to the physical calendar, and the assigned receipts survive compression. Extract a coordinatewise limit of the six bounded probabilities in each successive tour along a diagonal subsequence. Every fixed tour is reached with a common positive lower bound depending on the tour. Rival absorption is geometric in tour number uniformly over the sequence because a scheduled rival has hazard near $1/3$ in each A. Thus assigned payoffs and fixed finite deviations pass to the limit. Every positively used action in the compressed game must be optimal there by a conditional one-stage change followed by the original continuation. Both clock contacts and the inequalities just contradicted follow. This proves a positive regret floor for the whole stated neighborhood at each fixed $t>0$. It does not bound regret on calendars far from these clocks or using a different joint roster.

## The quadratic term at the boundary

At $A,B>0$, $AB=2$, put $k=(A,1)$, $\ell=(B,1)$, and write $d(sk)=s^2 h+O(s^3)$ on the constant-period clock solution. Define $\sigma=\ell h$. For fixed outsider grand prices on this hyperbola, $\sigma$ is an affine, nonconstant function of the scheduled owners' two grand rewards. Indeed shifting either such reward contributes $-(47/216)xy$ times the shift to its own contact to second order, since $1-H_i(1-u)(1-v)=47/72$ and the mate moves with probability $1/3$. The corresponding quadratic changes in $(p,q)$ span both coordinates. To see this, the rows $F_2,F_3$ eliminate $(u,v)$ with an invertible two-by-two derivative, and the full four-clock Jacobian displayed above is nonsingular. Meanwhile $\ell d$ has clock gradient $(-B-2,2B+101/100)$ on $(p,q)$ and no dependence on $(u,v)$ in the reduced formulas $Q_2-P_2,Q_3$. This proves the stated nonconstancy.

If $\sigma<0$, choose a vector $b$ for which $h+Jb$ is strictly negative componentwise. This is possible since the image of $J$ is the kernel of $\ell$. The upper corner $sk+s^2b$ is positive and has both entry excesses strictly negative. Both crossed derivatives of $d$ are strictly positive locally. Each upper-face excess is therefore at most its value at that corner. The box argument proves a robust return on this entire open half-plane of scheduled grand prices.

If $\sigma>0$, the two positive changes $9t$ exclude nearby constant-period roots as $t\downarrow0$. Indeed on either coordinate axis the absent owner's excess is positive near zero by the positive off-diagonal derivative and its positive price shift. Any candidate has to solve both equations with positive shares. Applying $\ell$ shows $t=O(|z|^2)$; then $Jz=O(|z|^2)$, and $z=yk+O(|z|^2)$. Consequently the unshifted $\ell d(z)=\sigma y^2+O(|z|^3)$, which cannot cancel positive price increments. This last exclusion concerns constant-period contacts. The case $\sigma=0$ and existence or nonexistence of more general original returns at boundary prices remain open.

## Finite positive passive prices on every matched singleton matrix

The double entry and its unfavorable price boundary can be produced over **every** strict singleton matrix with positive mate and negative crossed entries. No inverse assumption is needed for this construction. For every such $G$, both scheduled joining prices can be chosen in $(g_i,4g_i)$ and both passive prices in $(0,3\max_{i,k}|G_{ik}|)$. There is a completion with no sure opening, four independent entry supports locally, and the two-parameter local price boundary described below. This is a choice of other rewards over the fixed matrix, not a construction from arbitrarily prescribed higher entries.

Keep the roles $0,1;2,3$ and set $q=1/3$. First take $p<1$ sufficiently close to 1 and then take $u,v>0$ sufficiently small. At zero opening entries the two outsiders' A rewards $T_i=Z_i(01)$ are determined by $P_2=-g_2v/(1-v)$ and $P_3=-g_3(1-p)(1-q)u$. As $u,v\to0$ they approach $-(1-q)G_{i0}/q-(1-p)G_{i1}/p$, which gives the claimed finite positive range. For a scheduled owner take $z$ to be its mate's hazard and set $C_*=(1-u)(1-v)$. Its required joining price is

$$
 M_i=\frac{zg_i+(1-z)[uG_{i2}+(1-u)vG_{i3}]}{z[1-(1-z)C_*]}.
$$

At $u=v=0$ this equals $g_i/z$. Fixing $p<1$ first gives $g_i<M_i<4g_i$ by continuity, and positive waiting values on all of the later slots. At zero $u,v$, the Jacobian of the four unreduced equations in $(p,q,u,v)$ extends regularly as $p\to1$. In the limit the row for scheduled owner 1 has only its nonzero $p$ derivative $-g_1$. The row for outsider 3 has no $u,v$ derivatives and a nonzero $q$ derivative $-G_{30}/q$. The core-0 row has nonzero $u$ derivative $(1-q)(G_{02}-g_0)$, and the remaining outsider row has $v$ derivative $g_2$ and $u$ derivative zero. Thus the four-clock determinant stays nonzero in the specified choice of limits.

One can enforce, strictly on every nonempty rival set, the same three negations and one copy as on the rational example. Prescribe scheduled owners' joining increments to have the required signs; the already fixed increment $M_i-g_i>0$ is consistent for both. Their crossed joining rewards can all be chosen nonpositive even when the prescribed increment is positive, since the crossed singleton is strictly negative. For row 2 choose the three increments against $0,1,01$ with respective signs $-,+,+$ and weighted mean zero at $(p,q)$, giving $d_2=0$. This is possible because all three probabilities are positive. At fixed $q$ its $p$ derivative equals $-q\Delta_2(1)/p<0$ by affinity and the zero, with $\Delta_i(T)=Z_i(T\cup i)-Z_i(T)$. Choose $Z_2(23)<0$, allowed by its copy of 1. For row 3 choose the forced offer against singleton 1 strictly positive. Its increment there is positive. With negative increments against $0,01$, choose the remaining values so that $Q_3=0$ at $(p,q)$: the negative increment on $01$ can first be made as negative as needed and the positive offer against 1 can compensate. Now $\partial_p Q_3=-q Z_3(13)/p<0$. Its prescribed negative response to 0 allows $Z_3(23)>g_3$, handled by subdivision.

Retune the four core entries in matched passive/participating pairs as above to enforce $(p_x,p_y,q_x,q_y)=(1,1,0,0)$. Indeed, at zero shares a common shift of the two rewards on the edge above the mate and one outsider contributes $z(1-z)C_*$ times that shift to the corresponding opening derivative of its own contact, independently of the other three shifts. The bottom two rows determine uniquely the $u,v$ derivatives once $p,q$ derivatives are specified. No sign at any pure nonempty rival set changes under these shifts.

The two self-entry derivatives are now strictly negative, say $-a,-c$. Choose both crossed entry derivatives zero at the base completion. For 2 the conditional expectation of its four increments in the presence of 3 can be set to any real value at $(p,q)$, since sets both with and without 1 occur positively. One negative increment against singleton 3 has already been set, but the increments at $03$ and $13$ still range over opposite unbounded half-lines. For 3 choose the conditional expectation of its offers when 2 is present in the same way, keeping the positive singleton-2 joining increment and using increments at $02$ and $12$ with opposite unbounded signs. Choose these outsider rewards *before* the four passive/participating core shifts if any passive outsider entries are chosen in this step. All other pure comparisons are assigned their required strict signs.

Writing $R_i^0$ for the resulting grand entries, changes in those two outsider prices give crossed derivatives $A=pq(R_2-R_2^0)$ and $B=pq(R_3-R_3^0)$. The same rectangle argument applies whenever $A_+B_+<ac$, allowing arbitrary scheduled grand prices, and the support-selection and no-sure arguments apply at the base completion. In particular the marked passive prices can both be positive in a region with endogenous entry and with neither scheduled price more than four times its mate singleton.

There is also an aperiodic obstruction when $A,B>0$, $AB>ac$. The two core clock matrices after eliminating $u_k,v_k$ can be chosen to satisfy $\|C^{-1}D\|<1/2$, in any fixed induced norm. To see this, evaluate initially at $u=v=0$ and write $L=\nabla_{p,q}P_3$. Its components are $-G_{31}q/p,-G_{30}p/q$, positive and bounded away from zero as $p\to1$. The two rows of the current-clock derivative are

$$
 C_0=-M_0e_q+\frac{g_0-G_{02}}{g_3(1-p)}L,\qquad
 C_1=-M_1e_p+\frac{g_1-G_{12}}{g_3(1-q)}L.
$$

Here $u_k=-P_{3,k}/(g_3 H_{3,k})$ and its two derivatives account for the terms in $L$. The first row is a positive divergent multiple of $L$ plus a bounded row; the limiting second row is independent of $L$ since $L_q>0$ and $M_1\to g_1$. Therefore the first column of $C^{-1}$ is $O(1-p)$ and the second is bounded. The rows of $D$ all carry the current mate survival, multiplying the next $Q_i$ derivative and the derivative through $v_k=-P_{2,k+1}/(g_2-P_{2,k+1})$. They are respectively $O(1)$ and $O(1-p)$. This proves the stated contraction after fixing $p$ and then taking $u,v$ sufficiently small. The four core entry shifts affect only the forcing derivatives in the opening shares and leave $C,D$ unchanged.

Multiplying the interval-of-tours clock equations by $C^{-1}$ and summing norms yields the same period-independent estimate as for the rational example. A strictly positive left combination of the two entry excesses grows in both shares when $AB>ac$. Raising both indicated outsider triple offers by any sufficiently small positive amount therefore excludes all nearby vanishing-regret staggered schedules, with arbitrary period, by the preceding argument. At $AB=ac$, the projected quadratic coefficient again varies affinely and nontrivially with the two scheduled grand rewards. Their second-order contact coefficients are nonzero and independent by row. The projection of the gradient in $(p,q)$ is nonzero since both $p$ derivatives above are strictly negative. The same half-plane tests apply to constant-period returns.

The semantic statements inspected were `sSup_range_quittingTerminalPayoff_update_eq_pureTime` in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean) and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). The finite table, all four clock derivatives and the reduced entry derivatives were checked by exact rational differentiation. No Lean build was run. A whole-class completion would have to produce calendars on arbitrary W9 rewards, including a different return on the unfavorable price side if using this local construction.
