# Macroscopic stationary equilibria on the W12 price exterior

For each hard W12 singleton matrix and each fixed completion there are constants $c_*>0$ and $L_*<\infty$ such that at every price pair of length $L>L_*$ there is a centered stationary equilibrium with $\max_i q_i\ge c_*$. This is in addition to the stationary equilibria of order $1/L$ in the [two-owner price theorem](ASTRA_PRODUCT_STRATEGY__TWO_OWNERS_AND_A_COMMON_RIVAL_IN_W12.md). If the unpriced game has no nonblank one-owner centered stationary equilibrium, the macroscopic equilibrium has at least two positive hazards and gives an exact stationary equilibrium in the original signed priced game. An unpriced one-owner centered stationary equilibrium itself gives original UE by the diffuse weak-blocker truncation. The interior problem for arbitrary completions remains open. The theorem, the uniform estimate over completions and the counterexample to direct price removal received an [independent ordinary-mathematical review](../feedback/ASTRA_INTERIOR_DEGREE__MACROSCOPIC_STATIONARY_EQUILIBRIA_ON_THE_W12_PRICE_EXTERIOR__BY_ASTRA_PRODUCT_STRATEGY.md).

Use the previous theorem's centered singleton matrix
$$
G=\begin{pmatrix}0&-a&-b&c\\-d&0&e&-f\\-g&h&0&i\\-j&k&l&0\end{pmatrix}
$$
with positive letters, positive determinant, strictly positive inverse columns 0,1,3 and strictly negative column 2. The hard case has an isolated homogeneous complementarity zero of index one. Add $P$ to player 0 on exits containing 23 and $R$ to 3 on exits containing 02. Write $F_m$ for the unpriced stationary field, unconditional passive offer minus the forced Quit offer times the probability of a rival exit, and $H_m$ for rival survival on one date. The priced fields $B_m$ equal $F_m$ except
$$
 B_0=F_0+P H_0 q_2 q_3,\qquad B_3=F_3+R H_3 q_0 q_2.
$$
Each $F_m$ ignores its own hazard and $F(q)=Gq+O(|q|^2)$ in $C^1$ Taylor expansion. A zero of $q-\operatorname{clip}(q-B)$ has the stationary Nash comparisons, with $B_m=0$ at mixed hazards. The clipped cube map has index one in total and its isolated blank root has index one by the local homogeneous homotopy, at every fixed price. Its nonblank roots therefore carry total index zero. These facts and the sole-owner case are detailed in the [one-line index argument](ASTRA_TWO_PRICE_TAILS__STATIONARY_THREE_OWNER_ROOTS_IN_W12.md) and the [weak-blocker completion](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md). The semantic declaration inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean check was run.

## Index at bounded rescaled hazards

Write $(P,R)=L(A,B)$ with $A^2+B^2=1$ and $q=x/L$. The rescaled fields converge in $C^1$ on bounded sets to $Gx+(A x_2x_3,0,0,B x_0x_2)$. Nonblank roots cannot have $L\max q\to0$ because division by $\max q$ would give nonzero homogeneous complementarity for $G$. At any nonzero limiting root all three of $x_0,x_2,x_3$ are positive. If $x_2=0$ the price terms vanish. If $x_0=0$, a positive $x_3$ requires $kx_1+lx_2=0$, leaving both prices ineffective. If $x_3=0$, a positive $x_0$ similarly requires $-ax_1-bx_2=0$. In all cases the remaining homogeneous problem is impossible.

Let $r=x_3$, $t=x_1/r$, $y=x_2/r$. The two unpriced rows impose
$$
 x_0=rK(t),\quad K(t)=(i+ht)/g,\qquad
 y\ge Y(t)=(dK(t)+f)/e,\quad t(y-Y(t))=0.
$$
The remaining equations are $r(A,B)=V(t,y)$, where
$$
 V(t,y)=\left((at+by-c)/y,\ [jK(t)-kt-ly]/[K(t)y]\right).
$$
Traverse the quiet-1 line $t=0$ by decreasing $y$ to $Y(0)$, then the mixed-1 line $y=Y(t)$ by increasing $t$. The [reviewed angle argument](../feedback/ASTRA_PRODUCT_STRATEGY__TWO_OWNERS_AND_A_COMMON_RIVAL_IN_W12__BY_ASTRA_SINGLETON_PRICE.md) puts the initial direction $D_0=(b,-l/K(0))$ in quadrant IV, the junction in II and the final limiting direction on the positive horizontal axis. It also proves $bjK(0)>cl$. Angles strictly increase on the first line. On the second line the first numerator vanishes at $t_A$, the second at $t_B$ with $0<t_B<t_A$; their slopes have signs $+$ and $-$ respectively. The absolute ratio of second component to first is proportional to
$$
 |t-t_B|/[(t+i/h)|t-t_A|].
$$
Its logarithmic derivative is $1/(t-t_B)-1/(t+i/h)-1/(t-t_A)$. It is negative on $[0,t_B)$, positive on $(t_B,t_A)$ and negative on $(t_A,\infty)$, giving strictly increasing argument through quadrants II, III and IV. The axis crossings have nonzero angular derivative by their simple numerator zeros.

Each intersection away from the junction therefore gives a simple root. Indeed solving two active equations for $x_0$ and, in the mixed case, $x_2$, has pivots $-g,e$; in the quiet case fix $x_1=0$ with strict slack. The other equations reduce by invertible coordinate changes and positive multipliers to $V-r(A,B)=0$, radial derivative $-1$ and nonzero transverse derivative. The index on each piece is constant. On the quiet piece calibrate it at the positive horizontal ray, on the mixed piece at the negative horizontal ray. In either case the relevant support matrix $G_S$ has positive determinant. The scaled Jacobian is $G_S+$ a rank-one correction from the one nonzero quadratic in row 0. For that quadratic $f$, $G_S x=-f(x)e_0$ and
$$
 \det(G_S+e_0\nabla f^{\mathsf T})
 =\det G_S(1+\nabla f^{\mathsf T}G_S^{-1}e_0)
 =-\det G_S.
$$
The quiet coordinate contributes the identity. Both indices are $-1$. A junction root has index $-1$ as well: its isolating neighborhood on either neighboring regular ray contains exactly one crossing. In consequence the bounded-scale roots have total index $-2$ strictly between the initial angle and zero in quadrant IV, and $-1$ on the rest of the unit circle, including the two limiting directions. Here and below bounded-scale index is computed on bounded isolating neighborhoods of the finite rescaled roots, by the uniform convergence and degree stability.

## Which roots can escape both scales

Suppose for a contradiction that along some $L\to\infty$ every nonblank equilibrium has maximum hazard tending to zero uniformly over the roots at that price. Pass to a limiting price direction $D$. For any chosen nonblank roots write $\rho=\max q$ and pass to $q/\rho\to x$. At all sufficiently small nonblank roots $q_0,q_2,q_3>0$. If $q_2=0$, both prices have no effect. If $q_0=0$, row 3's ordinary field is strictly positive whenever $q_1+q_2>0$ for all small hazards, by its positive linear coefficients and independence of $q_3$. Thus $q_3=0$, or only 3 acts, and both prices disappear. The argument for $q_3=0$ uses the negative linear coefficients of row 0. Blank is isolated in the fixed unpriced game.

Consider roots with $L\rho\to\infty$. The unpriced row-2 equality and row-1 inequality give $-gx_0+hx_1+ix_3=0$ and $-dx_0+ex_2-fx_3\ge0$, hence $x_2>0$. If the limiting first price direction coordinate is nonzero the row-0 equality gives $x_3=0$; if the second is nonzero row 3 gives $x_0=0$.

If $x_0=0$, then $x=e_2$ and row 1 is strictly quiet at the actual roots. The row-2 equality gives $q_0/q_3\to K(0)$, because this field now depends only on those two small hazards. The two priced equalities divided by $q_2$ give $Pq_3\to b$ and $Rq_0\to-l$. Thus $D$ is the direction $D_0/|D_0|$. Otherwise $x_0>0$, $x_3=0$, and row 2 forces $x_1>0$. Row 0 divided by $\rho$ forces $P>0$ and $Pq_3$ bounded above and away from zero. The second direction coordinate is zero. This leaves only $D=(1,0)$, with all four hazards positive. For every other limiting direction, the bounded-scale roots exhaust any collapsing roots and their total negative index contradicts the zero nonblank total.

## Index when a rescaled root escapes

At either exceptional direction a single scalar accounts for the whole intermediate range. Take $K$ sufficiently large and $\eta>0$ sufficiently small, fixed in that order. In these charts $P\to+\infty$, comparable to $L$. Under the collapsing-root assumption no root reaches the upper face $z=\eta$ for large indices. The sign at the lower face $z=K/P$ will bound the total degree of all intermediate roots even if the remaining polynomial has a multiple zero or an interval of zeros.

First suppose $D=D_0/|D_0|$. Set $z=q_2$, $w=q_3$, $q_1=0$. Row 2 gives $q_0=\psi(w)=K(0)w+O(w^2)$ by the implicit function theorem. On $K/P\le z\le\eta$ solve $B_0=0$ for $w$. The unpriced term is $-bz+cw+O((z+w)^2)$, and the price term is $Pz(1-z)w(1-w)$. At $w=b/(2P)$ it is negative in total and at $w=2b/P$ positive, for large enough $K$ and small enough $\eta$. Its derivative in $w$ is strictly positive there. Row 1 strictly waits since $ez$ dominates its $O(1/P+z^2)$ corrections. Every intermediate-scale root is eventually in this chart by $x=e_2$, $Pq_3\to b$. Let $S(z)$ be $B_3$ after the two eliminations. At $z=K/P$, $Pw\to bK/(K+c)$, $Pq_0\to K(0)bK/(K+c)$, and $R/P\to-l/(K(0)b)$. Consequently
$$
 P S(K/P)\longrightarrow K[lc-jK(0)b]/(K+c)<0.
$$
The sign of the degree contribution in the chart is the negative of the scalar degree of $S$ on $[K/P,\eta]$. Indeed keep the three active rows in order $0,2,3$ and reorder the variables as $q_3,q_0,q_2$ by an even permutation. The two elimination pivots have signs $+,-$. This degree reduction also follows by using $(B_0,B_2,z)$ as local coordinates along the graph. Since $S$ starts negative and ends nonzero, its degree is zero or one. Thus the chart adds index zero or $-1$ to the bounded root's $-1$.

Next suppose $D=(1,0)$, allowing $R/P\to0$ with either sign and without a bound on $|R|$. Use $z=q_1$, $w=q_3$. Solve $F_2=F_1=0$ in that order for
$$
 q_0=\psi(z,w)=(hz+iw)/g+O((z+w)^2),\qquad
 q_2=\phi(z,w)=(d\psi+fw)/e+O((z+w)^2).
$$
Both are positive and comparable to $z+w$ near this quadrant, with bounded first derivatives. For $K/P\le z\le\eta$ the equation $B_0=0$ has a unique solution on some fixed interval $c_1/P\le w\le c_2/P$ with $0<c_1<c_2$. In detail, for large $K$, throughout such a strip $\phi/z$ is bounded above and below by constants close to $D_2=dh/(eg)>0$, and the unpriced part divided by $z$ is close to $-a-bD_2$. Choose $c_1,c_2$ to strictly bracket $(a+bD_2)/D_2$ first, then enlarge $K$ and shrink $\eta$ to obtain the opposite signs. In differentiating the priced term the leading term $P H_0\phi$ has order at least $K$ and all other derivatives are bounded on the strip. The derivative in $w$ is therefore positive. The intermediate-scale limits satisfy $q_0/z\to h/g$, $q_2/z\to D_2$, $Pw\to(a+bD_2)/D_2$, so all such roots occur in this strip.

Set $S(z)=B_3$ on the graph. At $z=K/P$ the limit of $P S$ is
$$
 K(-jh/g+k+lD_2)+O(1),
$$
where the $O(1)$ is uniform in large fixed $K$, since $Pw$ lies in the fixed strip and the term involving $R/P$ vanishes for fixed $K$. The coefficient is positive by the strictly negative slope of $jK(t)-kt-lY(t)$ in the direction calculation. Thus $S$ starts positive. In row order $2,1,0,3$ and variable order $q_0,q_2,q_3,q_1$, the elimination pivots have signs $-,+,+$. The row permutation is odd and the column permutation even, so the original degree has the same sign as the scalar degree of $S$. The latter is zero or $-1$ because $S$ starts positive. Again the entire collapsing group has negative index.

For completeness, in either chart choose $K$ larger than every bounded limiting root's rescaled coordinates with room to spare. The only bounded limiting root at that exceptional direction is isolated and simple. Uniform convergence puts every bounded-rescaled sequence in its isolating neighborhood eventually. Any sequence of remaining roots outside this neighborhood and the chart would, after a subsequence, have unbounded $L\rho$, and the corresponding classification and strip estimates put it in the chart. The two groups therefore exhaust the roots under the collapsing assumption. Degree additivity contradicts zero total nonblank index. The contradiction applies to varying directions, so a single $c_*,L_*$ works throughout the exterior.

## Bounds as the other rewards vary

Fix only $G$. There are positive constants $C_G,c_G$ such that, if $M$ bounds the absolute centered higher entries before the two prices are added and $L>C_G(1+M)$, some nonblank centered stationary equilibrium satisfies $\max q_i\ge c_G/(1+M)$. This includes unbounded sequences of completions. The rescaling was suggested by the independent reviewer.

Put $m=1+M$, use hazards $v=m q$ on the cube $[0,m]^4$, and replace the ordinary unpriced fields by $\widehat F(v)=m F(v/m)$. Their first derivatives at zero are $G$. The coefficients of all terms of degree two or higher in $F$ are bounded by $C(G)m$ because the finite product expectations are linear in the rewards. The polynomials $\widehat F$ have uniformly bounded coefficients, degree and second derivatives on a common neighborhood of zero. They obey $\widehat F_i(0)=0$ and remain independent of $v_i$. The new prices are $P/m,R/m$, multiplying $H_0(v/m)v_2v_3$ and $H_3(v/m)v_0v_2$ respectively. These survival factors take value one at zero and have uniformly bounded derivatives there. The clipped comparisons on the expanded cube are unchanged by this positive scaling; its total index and its blank index stay one.

If the assertion failed, choose a sequence with rescaled price lengths tending to infinity and every nonblank root tending uniformly to zero in $v$. By compactness of the bounded polynomial coefficient vectors, pass to convergent coefficients for the rescaled fields and survival factors. The bounded-scale equations again converge to the exact same quadratic limit determined by $G$. All intermediate-scale divisions and both elimination charts use only the shared first derivatives, degree and uniform Taylor bounds just established. More explicitly, the two unpriced implicit pivots stay bounded away from zero on a common neighborhood by the common second-derivative bound. In each $w$ strip the derivative from the priced term is its rescaled price times $z$ or $\phi$, up to a positive survival factor $1+O(z+w)$; every other derivative is bounded on the strip using $w=O(m/P)$. Thus the constants in the strip arguments can be chosen independently of the completion. The strict lower-face signs depend only on $G$ at each fixed $K$, while the upper faces are free of roots under the assumed collapse in $v$. The same negative small-root index contradicts the nonblank total. No compact bound on $m$ or lower bound on $1/m$ is needed.

## Why a macroscopic date can still fail on removing its price

Here is an explicit obstruction to using the large row itself as the first date of the unpriced game. At any hard $G$ choose $q=(1,0,1/2,1/2)$ and give owner 0 zero centered reward whenever it participates. Set $Z_0(23)=T$ with $U=(G_{02}+G_{03}+T)/4>0$. For row 2 put $Z_2(03)=G_{20}$, $Z_2(02)=G_{20}-1$, $Z_2(023)=G_{20}+1$. For row 3 put $Z_3(02)=G_{30}$, $Z_3(03)=G_{30}+1$, $Z_3(023)=G_{30}-1$. Conditional on 0 quitting and 1 waiting, the two mixers have opposite strict response slopes and both are indifferent at one half. Give 1 sufficiently low participating rewards on coalitions containing 0 so it strictly waits. The remaining entries are arbitrary. At $R=0$ the priced residual for 0 at this row is $U+P/16$. Thus for every sufficiently negative $P$ it strictly quits, and this fixed macroscopic row is an exact stationary equilibrium of the priced game. On the unpriced table 0 can wait once, then quit for centered zero if the others all waited, obtaining the gain $U$ over its prescribed zero, regardless of the continuation. Every unilateral comparison here absorbs on the first two dates or faces geometric rival absorption in stationary play, so the example permits arbitrary original own levels. It excludes automatic transport of a macroscopic row, and makes no claim against other equilibria of this table. The fixed-singleton [nonstationarity obstructions](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) also exclude a general stationary solution on taking the price back to its original value.

The open question is whether a branch producing a macroscopic hazard can be selected or changed into a calendar whose full stopping gains vanish after removing both payments.
