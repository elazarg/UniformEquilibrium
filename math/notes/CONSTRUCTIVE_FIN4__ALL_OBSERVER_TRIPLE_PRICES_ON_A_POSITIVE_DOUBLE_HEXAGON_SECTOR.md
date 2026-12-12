# Every observer triple price on a positive sector of the doubled hexagon

Use the printed hard W15 witness with $(o,i,j,k)=(3,0,1,2)$. Its core matrix, observer receipts and receipts from the observer, in order $i,j,k$, are
$$
 G_C=\begin{pmatrix}0&-1&-1\\-1&0&1\\2&-1&0\end{pmatrix},\qquad
 G_{oC}=(-1,-1,2),\qquad G_{Co}=(2,1,-1).
$$
All values below are in original centered units, absorbing any row multipliers into the joins. Place the [strict double hexagon](CONSTRUCTIVE_FIN4__TWO_BROKEN_CHORDS_WITH_A_PROPER_ALTERNATING_RETURN.md) with lower successor order $i,j,k,i$. Give each core singleton-to-pair departure gain 1 and each pair-to-singleton departure gain 2 in both layers. Thus $d_j(i)=1,d_j(io)=-2$. Require $b_h=d_h(o)=(1,1,1/10)$ in core order. Core joins against both other cores and against the other two cores with the observer are arbitrary strictly negative. All seven observer joins are strictly negative, with $-1<d_o(i)<0$; their other six magnitudes are arbitrary. Write $\lambda_h=P_h(C\setminus\{h\})$ and $X=P_o(C)$.

There is a closed neighborhood with nonempty interior of $s^*=(6/5,1/2,1/10)$ in the positive ratio octant such that the following holds. Of the twelve unmarked higher passive prices only $P_j(io)>-3$ is imposed; the other eleven are independently arbitrary. After those inputs are fixed there exists $M_0$ before $X,M,s$. Every $M\ge M_0$, $s$ in that neighborhood, $\lambda_h=Ms_h$ and **every real $X$**, independently, give an original signed uniform-equilibrium payoff. The own levels are arbitrary. This covers the region with $X$ comparable to $M^2$ even though each core grand join against its two colleagues is negative. Numerical strict guards below give an open set of singleton and joining data satisfying the same conclusions, by replacing the single price floor with its actual strict $L_j(1)<0$ test.

## At finite positive ratios of $X/M^2$

Let $\theta=2$, the unique positive maximum of $G_{ho}/b_h$ at $i$, with $G_{oi}=-1$. Keep core odds $u_i=a>0$, write $u_j=w_j/M,u_k=w_k/M$, and allow observer odds $t$ to vary. For $h=j,k$ define the actual residual on the pair $(i,o)$ at $(a,\theta)$ by
$$
 L_h(a)=[b_h\theta+a d_h(i)+a\theta d_h(io)](a+\theta+a\theta)
         -[G_{ho}\theta+G_{hi}a+P_h(io)a\theta].
$$
Both $L_j(0),L_k(0)$ are strictly positive. Exactly $L_j(a)=2+a-9a^2-2aP_j(io)$, so $L_j(1)<0$. Let $a_0\in(0,1)$ be the first zero of either polynomial. On $0<a<a_0$ both are positive and $d_o(i)a-G_{oi}>0$ extends strictly to $a_0$.

Use the true proper contacts $E_h=J_h W_h-P_h^{\rm odds}$ with $W_h$ the sum of nonempty rival odds and $J_h$ the joining odds numerator. At fixed $a$ the three limiting core residuals in variables $t,w_j,w_k$ are
$$
 t(b_i t-G_{io}),\quad L_j(a,t)-s_j a w_k,\quad L_k(a,t)-s_k a w_j ,
$$
where $L_h(a,t)$ denotes the same displayed expression at $t$ replacing $\theta$. In the first residual the marked pair term is $s_iw_jw_k/M$. All errors and their first derivatives tend to zero on compact positive boxes; the marked pair in each of the other rows is exactly $s_h a w_l$. The limit graph has $t=\theta$, $w_k=L_j(a)/(s_j a)$, $w_j=L_k(a)/(s_k a)$, with invertible Jacobian in these three variables. Thus a continuous positive actual graph exists on each closed subinterval of $(0,a_0)$ for all large $M$, uniformly on the compact ratio neighborhood.

On this graph put $\kappa=X/M^2$. The observer contact divided by $a$ converges to
$$
 d_o(i)a-G_{oi}-\kappa\frac{L_j(a)L_k(a)}{s_js_ka^2}.
$$
For any compact interval $0<\kappa_-\le\kappa\le\kappa_+<\infty$, the sign is negative at a sufficiently small fixed $a$ and positive sufficiently close to $a_0$ from below. These signs persist on the actual graph uniformly over $s,\kappa$. A zero by continuity pays all four actors at proper finite odds.

## Cover of the entire price line

At bounded $X$ and below order $M^2$ apply the [one-core-threshold results](UNRESTRICTED_ENDGAME__A_FOUR_ACTOR_EQUILIBRIUM_NEAR_ONE_CORE_SINGLETON_THRESHOLD.md). Their strict conditions at the printed point include $G_{oi}<0$ and
$$
 \sum_h G_{oh}s_h^*/b_h=-6/5-1/2+2=3/10>0.
$$
Shrink the compact ratio neighborhood to retain this last sign. On the sure-observer face the core response has positive blank probability by the terminal upper-layer hexagon. For $X<-A$ that sure observer is paid by a certain triple after refusal, for some finite $A$ independent of $M$ and $s$. On each fixed bounded $X$ interval including $[-A,D]$ the weighted-sign construction gives a four-proper root for large $M$. For some constant $D_h$, the earlier one-core-threshold branch pays $D_hM\le X\le M^2/D_h$. Its separate low branch handles $D\le X\le 2D_hM$, choosing $D$ after $D_h$. These statements only use $b_h>0$, the threshold and weighted comparisons and the finite response; they do not invoke the additional high-odds branch requiring positive core pair joins.

For the upper end there is instead a **small** proper core contact at odds $u_h=v_h/M$, with the observer quiet. After multiplying its true residual by $M$ the limit is
$$
 -G_{hn}v_n-G_{hp}v_p-s_h v_nv_p.
$$
On positive arguments dividing by $v_nv_p$ yields a linear system in reciprocal $v$. Its coefficient matrix has determinant $-3$ (the two off-diagonal cyclic products in $\det G_C$ are interchanged). At $s^*$ the unique positive solution is $q=(2,5,1)$, since $G_C q=(-6,-1,-1)$. Thus a true nearby proper core contact exists uniformly for $s$ near $s^*$, with its rescaled odds in a compact positive box. Its observer wait guard $P_o^{\rm odds}\ge J_oW_o$ holds for $X\ge C_0M^2$ with some finite $C_0$: multiplied by $M$, the passive numerator is $G_{oC}v+(X/M^2)v_i v_j v_k+O(1/M)$ whereas the joining term is $O(1/M)$. Take the preceding finite-$\kappa$ proof on $[1/D_h,C_0]$, increasing $C_0$ if necessary. All thresholds are now fixed before $X,M,s$. Each proper branch gives uniform bounds on deviations by geometric absorption at the individual table. The prescribed sure continuation uses the actual original receipts. This proves the fixed signed payoff assertion in every case.

## Why choosing only the quiet-core or sure-observer mechanism is insufficient

Choose $s=s^*$, $X$ in any fixed bounded interval, the other passive entries zero, and all own levels one. Set observer singleton joining losses to $1/20$ and its remaining four losses to the same sufficiently large finite number. The no-sure argument in the [broken-chord note](CONSTRUCTIVE_FIN4__TWO_BROKEN_CHORDS_WITH_A_PROPER_ALTERNATING_RETURN.md) applies uniformly on this interval of $X$ and for all $M$: the upper-layer rival product puts uniformly positive mass on at least two core actors, while the sure observer can refuse and secure a fixed finite lower bound by Never. A sure core cannot be obedient in the lower terminal hexagon with observer strictly quiet. The remaining estimates exclude **every** quiet-observer stationary payoff for all sufficiently large $M$.

The core blank has all actors waiting and at least one positive own level. Any nonblank stationary profile with observer quiet must have three proper core actors: solos are invaded by their singleton-hostile successor, no proper pair admits its successor's indifference, and no sure core can be paid. Write $x$ for its positive-join rival odds, $y$ for its negative-join rival odds, and fix the three lower-layer pair joining losses at 1 for this obstruction. The exact core pair price then equals
$$
 T_h(x,y)=-1-3y-xy+(x-G_{hn})/y-(2y+G_{hp})/x,
$$
as in the [three-product calculation](CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE.md). For $y\ge5$ this is negative for all $x>0$ by the singleton bounds. Hence all core odds are below 5 at any purported contact at these positive prices. No two odds can survive in a limit $M\to\infty$, since the row observing these two would have a finite $T_h$. Only core $k$ is liked by $o$. If only $k$'s odds survive, row $j$ sees $k$ as its negative-join rival with $G_{jk}=1>0$; its other rival odds tend to zero, so $T_j\to-\infty$. Thus a single surviving donor has $G_{oh}=-1$. Its quiet-observer passive conditional mean tends to $-1$ and its joining sum has limit at least $-5/20$, violating the wait guard.

If instead all odds tend to zero, writing $v_h=1/(M u_h)$ in the exact $T_h/M$ expressions gives a linear system for $v$ with coefficients tending to the invertible reciprocal matrix above. Specifically the coefficients are $d_h(n)u_n-G_{hn}$ at $v_p$ and $d_h(p)u_p-G_{hp}$ at $v_n$; the remaining terms tend to zero. Therefore $M u\to q$. The observer conditional mean tends to $G_{oC}q/\sum q=-5/8$ while its joining sum tends to zero. Again waiting fails. These strict contradictions exclude any such stationary core product in the stated bounded-$X$ sample. The full theorem supplies an actual payoff on that same table. It makes no uniqueness claim among stationary equilibria in which the observer participates.

## A single continuous graph with all twelve unmarked prices free

Keep the W15 singleton matrix above. Change the reference core price ratios to
$s^\dagger=(9/8,1/2,1/4)$ and assume $d_o(j)<-2$. Keep the two lower joins $d_i(j)=-2,d_k(j)=1$. The 25 remaining joining entries may be chosen arbitrarily within the indicated strict word before taking the three expensive core prices; this includes all joins against the lone observer. For some closed ratio neighborhood of $s^\dagger$ with nonempty interior, **all twelve unmarked higher passive prices are independently arbitrary**. After fixing them there is $M_0$ such that every $M\ge M_0$, every allowed $s$, and every real $X$ admit a signed uniform payoff. The proof covers $X$ growing at any rate with $M$ using the same continuous graph. It only needs the other core joins involving $o$ to admit a finite-odds rival response for the sure-$o$ negative-price exit. The strict word is **1182871** in bit-position order $(o,i,j,k)$ and **37159185** in printed W15 order $(i,j,k,o)$. The masks follow from giving all six tied bits of the six-tie pattern their downward signs and permuting bit positions by $(3,0,1,2)$.

Use actual core $j$ odds $a>0$, core $i,k$ odds $x/M,z/M$, and observer odds $T/M$. Put $\eta=1/(Ma)$. For each $M$ parameterize the three core indifferences by $a$ or equivalently by $\eta$. Divide $E_i,E_k$ by $a$ and multiply $E_j$ by $M$. The coefficients extend smoothly to a neighborhood of the compact union of the two limiting axis segments in $(a,\eta)$ used below. Indeed write $1/M=a\eta$ and factor $a$ from every rival odds in the first two equations, and $a\eta$ in the last. The three marked contributions after normalization are exactly $s_i z,s_k x,s_j xz$. Restricted to the axes at $s^\dagger$ the true equations become
$$
 1-2a+\eta(z-2T)-9z/8=0,\quad
 1+a+\eta(T-2x)-x/4=0,\quad
 x-z-T-xz/2=0.                                                    \tag{1}
$$
For instance in row $i$ the only limiting $JW/a$ surviving on either axis is $d_i(j)a$, and its passive singleton terms are $G_{ij}+\eta(G_{ik}z+G_{io}T)$. All unmarked higher prices disappear in (1). Their finite values enter only the perturbation cutoff.

On $\eta=0$ one has $x=4(1+a)$, $z=8(1-2a)/9$ and $T=x(1-z/2)-z$. These coordinates are strictly positive for $0\le a<1/2$, and the Jacobian in $x,z,T$ is nonsingular. Fix an $a_1$ between $1/|d_o(j)|$ and $1/2$. On $a=0$ put $y=1/\eta\ge8$. Eliminating $T$ in the last two equations yields
$$
 x=\frac{y-z}{1+y/4+z/2},\qquad T=x(1-z/2)-z.
$$
The first equation is $F_y(z)=0$, where
$$
 F_y(z)=2[(y-z)(1-z/2)-z(1+y/4+z/2)]-(y+z-9yz/8)(1+y/4+z/2).
$$
Its quadratic coefficient is $(9y/8-1)/2>0$, while $F_y(0)=y(1-y/4)<0$. At $z=1$ its sign is that of $(y-1)/(1+y/4+1/2)-3+y/8$, zero at $8$ and strictly increasing afterwards. There is one simple positive root $z\le1$. Then $x\ge(y-1)/(1+y/4+1/2)\ge2$, and $T>0$ except at $y=8$, where $(x,z,T)=(2,1,0)$. The solution tends to the $a=\eta=0$ graph point as $y\to\infty$, by (1) and the bounds. The graph extends to $y$ slightly below 8, where $z>1$, $x<2$ and $T<0$. This negative value is used only to locate the physical boundary. All Jacobians on the two limiting segments are invertible, including their junction (from the $\eta=0$ equations).

Local uniqueness and the implicit-function theorem on these compact segments now give a single actual core-contact graph for all small perturbations of their parameters and all nearby $s$. More explicitly the local continuations glue on a finite overlapping cover by uniqueness on a uniformly small tube about the limiting graph. The actual parameter curves $a\eta=1/M$, from $\eta$ just above $1/8$ through $a=a_1$, converge in distance to the compact union. The actual $x,z$ are positive throughout. The signs of $T$ at the ends persist. Starting at $a_1$ and moving toward the unphysical end, take the first zero of $T$. Between that zero and $a_1$ all actors are proper; at the zero the three core actors alone give a true stationary contact. If the quiet observer is paid there the proof is complete. Otherwise $E_o>0$ at that endpoint.

Choose $A$ so all $X<-A$ pay the sure-observer product with punishment by the certain core triple, as above. For every $X\ge-A$ at $a_1$ the true quantity $E_o/a_1$ equals
$$
 d_o(j)a_1-G_{oj}-(X/M^2)xz+O(1/M).
$$
The error is independent of $X$, since its sole appearance is the displayed exact term. The first two terms have strictly negative sum, while the positive part of the third is at most $A xz/M^2$. Thus $E_o<0$ uniformly on the full unbounded range. Its zero on the graph gives a true four-proper original payoff. All strict margins, regular limiting core contacts and the crossing of $T=0$ persist on a neighborhood of the fixed joins used in (1) and the singleton data; the endpoint sign needs only $d_o(j)a_1<G_{oj}<0$. The argument also covers every response-preserving choice of the 25 uninspected joins before $M_0$.
