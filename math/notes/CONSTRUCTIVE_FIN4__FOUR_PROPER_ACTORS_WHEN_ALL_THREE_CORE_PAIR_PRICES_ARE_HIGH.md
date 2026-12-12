# Four proper actors at three independently large passive pair prices

Use the strict star word 37203044 in the labels of the [three-core construction](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md). Write $o$ for the observer, and $n,p$ for the next and previous core actors relative to row $i$. There is an open neighborhood of the zero-slack joining direction in that note in which **all 28 joining entries can be fixed before all monetary data**. The result includes small fixed positive slacks. Fix arbitrary singleton entries, signed own levels and the thirteen higher passive receipts other than the three $Z_i(np)$ for core owners. For any prescribed lower bound $k>0$ on the three core row factors there exist finite constants $L,K_o^*>0$ such that
\[
 K_i\ge k,\qquad Z_i(np)/K_i\ge L\quad(i\text{ in the core}),\qquad K_o\ge K_o^*
\]
give a stationary original signed uniform-equilibrium payoff with **all four actors proper**. These are inequalities at the actual finite table. The three high normalized prices have no upper bound and no ratio bounds. The four row factors have no ratio bounds. The threshold $K_o^*$ needs only the observer's own passive data and the chosen direction; $L$ uses the remaining active passive data and $k$, before the three high prices or factors themselves. No singleton sign or hard-class assumption is needed.

## Active comparisons on a compact core box

Write $u_j$ for the odds of a core actor and $t$ for the observer odds. For a core row write $a=u_n,b=u_p$. Its joining numerator has the form $A_i(a,b)+tB_i(a,b)$, with $B_i$ the conditional joining numerator given a sure observer. At the reference values $B_i=(1+a)(2-b)$. It is uniformly positive at $b=0$ and negative at $b=3$ for $0\le a\le3$, including small perturbations of all directions. At the reference the simultaneous equations $B_i=0$ have the unique solution $u=(2,2,2)$ on the entire $[0,3]^3$. There the observer's own joining numerator is $J_o=-5.92$. By compactness choose a fixed small direction neighborhood and $\eta>0$ such that whenever all $|(1+a)(1+b)B_i(a,b)|\le\eta$ in that cube, $J_o<-2$. The same neighborhood retains strictly positive observer joins on each core singleton and bounded pair and triple coefficients.

Let $h_i=1/K_i$ and $\lambda_i=h_i Z_i(np)$. The sum of nonempty-rival odds monomials is $W_i=a+b+ab+t(1+a)(1+b)$. Let $P_i$ denote the centered passive polynomial (sum of each nonempty-coalition passive receipt times its odds monomial). The exact active residual, oriented as Quit minus Wait, can be multiplied by positive factors to give
\[
 R_i=(A_i+tB_i)W_i/t^2-h_iP_i/t^2
     =(1+a)(1+b)B_i-\lambda_i ab/t^2+E_i .
\]
On $[0,3]^3$, $t\ge T\ge1$, the error obeys $|E_i|\le C/T$ for a finite constant depending only on the direction, the other passive inputs in that row and $k$. Indeed after subtracting $\lambda_iab$, the passive polynomial in scaled units has uniformly bounded coefficients and degree at most one in $t$. Both leftover joining terms after expansion have the same bound. This estimate is independent of the three $\lambda_i$. Choose $T$ large enough that at $b=0$ every $R_i$ is strictly positive and at $b=3$ every $R_i$ is strictly negative, uniformly in $\lambda_i\ge0$. Also require $C/T<\eta/2$.

At $t=T$, any simultaneous core root satisfies $u_nu_p\le D T^2/\min_i\lambda_i$ for a fixed $D$, by the displayed identity and boundedness on the cube. At the other end choose a finite $U>T$ with $9\max_i\lambda_i/U^2<\eta/2$. Then at $t=U$ every simultaneous core root has $J_o<-2$, by the choice of $\eta$. The upper endpoint can depend on the actual prices; the lower threshold $L$ does not.

## A continuous observer comparison excluding the blank corner

Write $v=\max_j u_j$. Choose a fixed sufficiently small $e>0$. On $e/2\le v\le e$ the observer numerator is bounded below by some $\alpha>0$ since its positive singleton term is bounded below by a positive multiple of $v$ and the harmful higher terms are $O(v^2)$. At $t=T$ and $v\ge e$, every simultaneous core root has $J_o\ge\alpha$ after reducing $\alpha$ if necessary and taking $L$ sufficiently large: each pair monomial is at most $DT^2/L$ and the triple monomial at most three times this, while the singleton terms sum to a positive multiple of at least $e$. Both lower bounds are uniform over the high-price cone.

Where $v>0$ let $F_o=J_o-m_o/K_o$ with $m_o$ the observer's passive mean conditional on a nonempty rival set. Its absolute mean is at most the largest absolute observer passive receipt. Choose $K_o^*$ so that $|m_o/K_o|<\min(\alpha,1)/2$ throughout (enlarge the bound for non-strict $K_o\ge K_o^*$). Define a continuous scalar $F$ equal to $1$ for $v\le e/2$, equal to $F_o$ for $v\ge e$, and a convex combination interpolating linearly between them on $e/2<v<e$. This avoids evaluating a conditional mean at the blank point. Every zero of $F$ has $v>e/2$ and is a zero of the true observer comparison, since both interpolands are strictly positive in the transition region. At $t=T$ the modified comparison is positive on every simultaneous core root. At $t=U$ it is negative on every such root: the core roots there have $J_o<-2$ and hence are outside $v\le e$ by the positive-singleton estimate.

Take the continuous self-map of $[0,3]^3\times[T,U]$ which adds $R_i$ to coordinate $u_p$ for each core row $i$, adds $F$ to $t$, and projects each coordinate to its interval. The cyclic assignment $i\mapsto p$ is a permutation. Brouwer gives a fixed point. The two strict $u_p$ face signs put every core coordinate strictly inside, so all core residuals vanish. The signs on simultaneous core roots at $T,U$ then put $t$ strictly inside, and $F=0$. This is an actual four-proper product satisfying all original comparisons. After each unilateral deletion, three stationary rivals remain and guarantee geometric absorption. The terminal comparisons therefore give a fixed uniform payoff for the original signed game, including arbitrary own levels. The construction leaves open intermediate normalized prices or a small observer multiplier at unrestricted monetary inputs.

## One fixed open set of full directions before all three unrestricted prices

Fix the cyclic directions at small strictly positive slacks (for example equal slacks sufficiently close to zero) and the printed observer grand join $.01$. There is a single open neighborhood of **all 28 coefficients** with this property. For every direction there, any singleton matrix in the assigned labels, all own levels and any thirteen higher passive receipts other than the three core prices $P_i=Z_i(np)$, choose positive lower bounds on the four individual multipliers. Every multiplier vector above these bounds admits a signed uniform-equilibrium payoff for **every** triple $(P_i)\in\mathbb R^3$, including if these prices are chosen after the multipliers. No ratio of prices or factors is constrained. The bounds in this proof may be chosen so that the normalized six nonmarked passive receipts in each core row have absolute value at most $.2$, and the normalized seven observer passive receipts have absolute value at most $.04$. Here nonmarked receipts include foreign singletons. These are large-factor conditions that need no signs on the monetary data. The proof below works at every finite input meeting those inequalities.

The coverage curator supplied the observation that the observer shooting construction can start at $t=1/2$ with explicit constants. In conjunction with the reciprocal-odds box below this yields strict overlap for the printed grand join, uniformly in a neighborhood. Write $\lambda_i=P_i/K_i$. The calibrated sure-$i$ product (next quiet, previous odds one, observer odds one half) persists with the two proper odds given by simple ratios and strict quiet guard. Its normalized sure-owner numerator stays above $-.1$ throughout a small direction neighborhood, even if its sign changes. If $\lambda_i\le-.3$ for any $i$, prescribe this opening and the certain pair $np$ on refusal. The child's normalized cap is at most $\lambda_i+\max(0,d_i(np))\le-.3+.16<-.1$, proving the payoff on this whole half-space. Suppose henceforth all $\lambda_i>-.3$.

### A reciprocal-odds box when at least one normalized price is at most 640

Let $z_j$ be the reciprocal of a core quitter's odds. With the observer quiet, an active comparison is the zero of
\[
 d_i(np)+d_i(n)z_p+d_i(p)z_n
 -z_nz_p\frac{\lambda_i+(G_{in}/K_i)z_p+(G_{ip}/K_i)z_n}{1+z_n+z_p}.
\]
Assign row $i$ to coordinate $z_p$ in $[0,.2]^3$. At $z_p=0$ the field is strictly positive, since $d_i(np)\approx.15$, $d_i(p)\approx-.5$. At $z_p=.2$ it is strictly negative: the possibly positive correction from the final term is at most $.04(.3+.2\cdot.4)$ while the first terms are at most $.151-.99\cdot.2$. The bounds hold uniformly without upper bounds on any positive price. The projected map adding these fields has an interior fixed point by Brouwer. Thus every core odds $u_j=1/z_j$ exceeds five.

If $\lambda_i\le640$ for some row, its two rival reciprocals cannot both be at most $.013$, since then the same field would be at least
\[
 .149-1.52(.013)-(.013)^2[640+.2(.026)]>0.
\]
Hence some core odds is below $1/.013<77$. The observer joining numerator is strictly below $-30$ at this root. Indeed choose the neighborhood with singleton gains at most $1.01$, pair losses at least $.99$ and grand join at most $.0101$. The sum of core odds is at most one fifth of the sum of pair products. The positive grand term is bounded by $.0101\cdot77$ times the pair product of the other two. The coefficient left on that pair after the singleton bound is at most $.202-.99+.0101\cdot77<0$; on each of the two other pairs it is at most $-.788$, and each pair product exceeds 25. The observer strictly waits since its normalized passive mean is at least $-.04$.

### Four proper actors for the complementary normalized prices

Suppose all three $\lambda_i>640$. In the preceding four-dimensional box use $T=.5$, with $a,b$ the next and previous core odds. At center its joining numerator is
\[
 J_i=(2t-1)a+2t+b[-.5-(1+2\gamma_i)t+(.15-t)a].
\]
On the $b=0$ face, for $a\in[0,3]$ and $t\ge.5$, $J_i\ge1$. On the $b=3$ face $J_i\le-2$. These signs persist with bounds $J_i>.9$ and $J_i<-1.8$ in an open direction neighborhood: at center the affine slopes in $t$ on these faces are respectively at least 2 and at most $-1$, and the margins at $t=.5$ are strict relative to the weakened bounds. The normalized passive numerator with the marked $\lambda_i ab$ term removed has absolute value at most $.2W_i$. That term vanishes at $b=0$ and helps the required negative sign at $b=3$. This gives the two strict faces at every $t\ge.5$.

At $t=.5$ the center formula gives $J_i\le1$ everywhere in the core cube, so nearby $J_i<1.1$. Also $W_i\le23$. At simultaneous core roots, $\lambda_i ab\le1.3 W_i\le29.9$, hence every pair product is less than $29.9/640<.047$. For $v=\max_j u_j\ge1/4$ the observer numerator at such a root exceeds $.99/4-3(1.01)(.047)>.10$ by the positive sign of its grand join. When $1/8\le v\le1/4$ the sum of pair products is at most $v\sum_j u_j$, so $J_o\ge[.99-1.01v]\sum_j u_j>.09$. The normalized observer passive mean lies between $-.04$ and $.04$. The same interpolation to $1$ at $v\le1/8$ and projected observer coordinate as above therefore work. At sufficiently large finite upper $U$ (selected after $\max\lambda_i$), simultaneous core roots are close to the sure-observer conditional equations with $J_o<-2$ as already proved. This establishes the proper signed equilibrium. Equality $\min_i\lambda_i=640$ was included in the reciprocal-odds branch. Every bound has slack at the calibrated direction, simultaneously securing the stated open neighborhood before any monetary inputs.

## Four independent scales after calibrating before the entire three-price vector

The directions can instead be adapted to the unmarked data to cover the **whole** positive orthant of four row multipliers, uniformly over all three internal pair prices. Let the three core actors each have a hostile singleton donor in the core, and let the observer have a hostile singleton donor. Every hard strict singleton matrix has such a placement, by the core placement table in the [three-core theorem](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md) and the observer's mixed singleton row. Fix that matrix, arbitrary own levels and the thirteen higher passive receipts other than $P_i=Z_i(np)$ of the core actors. There exists a strictly signed joining direction of word 37203044, chosen now, such that **all** three $P_i$ and **all** four positive row factors can subsequently be chosen independently and arbitrarily, even as functions of one another. The result concerns calibrated directions. It does not require a bound on the three prices; it does require the direction to be chosen after unmarked monetary data.

### Four low-factor openings

First in normalized odds use core coefficients $(-1,-.5,.15,1,1,.5-s(1+\gamma_i),-1.5)$ on rival sets $n,p,np,o,no,po,npo$ respectively. The observer joins a singleton with gain 1, a pair with gain $-s$, and the triple with gain $\ell>0$. Start near $s=1,\gamma_i=0,\ell=0$. Conditional on a sure observer the three core comparisons are
\[
 B_i(a,b)=1+a-[s(1+\gamma_i)-.5+1.5a]b,\qquad a=u_n,\ b=u_p .
\]
A pure previous actor forces its next into the opposite strict pure action, for any value of the third actor including a sure one. Hence the odd cycle admits only proper rival products. Their contacts give $b=f_i(a)=(1+a)/[s(1+\gamma_i)-.5+1.5a]$. Each map is strictly decreasing on the positive half line and bounded away from both zero and infinity near the reference parameters. Their cyclic composition has exactly one fixed point by strict decrease and its endpoint signs. The rival product depends smoothly on the parameters; for example the derivative of the composed map is negative, so its fixed-point equation is nonsingular. At the reference all odds are one.

Write $J_o^s$ for the observer numerator at that product. At equal zero $\gamma_i$ symmetry gives a common odds $r$ with $1+(1.5-s)r-1.5r^2=0$. At $s=1$ one has $r=1$, $dr/ds=-.4$, and at $\ell=0$ the derivative of $3r-3sr^2+\ell r^3$ with respect to $s$ equals $-1.8$. The implicit function theorem therefore gives $s=s(\gamma,\delta,\ell)$ near one solving $J_o^s=-\delta$ for all sufficiently small independent $\gamma,\delta,\ell$. Fix once a small parameter neighborhood for this assertion; all subsequent small choices lie in it and have positive slacks and grand join.

Against a sure core $i$ take next quiet, previous odds $1/s$, observer odds one. The previous actor compares $-1+1=0$, the observer compares $1-s(1/s)=0$, and the quiet next actor has a strictly negative joining comparison at the reference (and throughout a small neighborhood). The sure owner's numerator is exactly $-.5/s+1+[.5-s(1+\gamma_i)]/s=-\gamma_i$.

Pick a hostile observer donor $j$ in the core with $G_{oj}=-g_o<0$. Change physical odds of this donor to $k u_j$, leaving other actors' physical odds at $u_l$. Write $k_j=k$ and $k_l=1$ otherwise. In the physical joining direction divide the coefficient on each rival set $S$ by $\prod_{l\in S} k_l$. Every normalized joining polynomial at the corresponding physical odds stays the one just constructed. In the comparisons of rivals facing a sure owner $i$ the conditional joining polynomial has the common additional positive factor $1/k_i$; its zeros and signs persist.

Fix $H_o>0$ so that the absolute values of all seven observer passive receipts divided by $H_o$ are at most $.04$. This choice uses no joining coefficient or odds change. Choose $k\ge1$ with $1/k<g_o/(2H_o)$, and take a sufficiently small $0<\delta<g_o/(2H_o)$. At every $K_o\le H_o$ prescribe sure observer with its unique rival product, followed after refusal and a blank by the sure solo of $j$. The child's best receipt for $o$ is $-g_o+K_o/k\le-K_o\delta$. This pays its exact sure threshold. For each core actor select $H_i>0$ sufficient that all six unmarked passive receipts in its row divided by $H_i$ have absolute value at most $.2$. This uses no $P_i$, $\gamma$, $\ell$ or $s$. If $G_{ij_i}=-g_i<0$ for another core donor $j_i$, choose a sufficiently small $0<\gamma_i<g_i/H_i$. The sure-$i$ strategy with a subsequent certain $j_i$ pays every $K_i\le H_i$, since its physical join against that singleton is negative. Thus it remains to handle only simultaneous factors above the four thresholds. The selection of $\ell$ and then $s$ comes next.

### Selecting the overlap without reading the three prices

With $k$ fixed, the shooting proof admits a common finite lower price threshold $L$ for the whole small compact parameter neighborhood, before $\ell$ and the corresponding $s$ are selected. Here are the changes that justify this uniformity. In core row $i$, $W_i=k_na+k_pb+k_nk_pab+t(1+k_na)(1+k_pb)$, and the marked normalized contribution is $\lambda_i k_nk_pab$ with $\lambda_i=P_i/K_i$. Thus its comparison divided by $t^2$ is
\[
 (1+k_na)(1+k_pb)B_i(a,b)-\lambda_i k_nk_pab/t^2+O_k(1/T)
 \qquad(t\ge T\ge1,\quad 0\le a,b\le3).
\]
The omitted term is uniformly bounded as indicated because all normalized unmarked passive receipts in this row have absolute value at most $.2$, and the joining directions vary only in the compact neighborhood in normalized odds. The $b=0,3$ face signs of $B_i$ have strict margins at the reference. Choose a finite $T$ to preserve the faces. At $T$, every simultaneous core root obeys $ab\le D_kT^2/\min\lambda_i$ for a uniform $D_k$. At $v=\max u_j$ between $1/8$ and $1/4$ the observer numerator exceeds $.09$ since its singleton gains are one, its pair coefficients are near $-1$, and its grand join is nonnegative. At $t=T$ and $v\ge1/4$ the same lower bound follows for a sufficiently large uniform $\min\lambda_i\ge L$ from the small pair products. The actual normalized observer passive mean is bounded by $.04$, irrespective of the odds change. These choices precede $\ell$.

The upper end of shooting need only be chosen at the *actual fixed finite input*. If the observer's stationary passive mean against its sure-face rival product is at most $K_o J_o^s$, the sure observer works: after refusal repeat that rival product independently each date. The best terminal receipt on the child is at most $K_o J_o^s$. Indeed waiting forever earns the conditional mean, and the forced immediate Quit offer is its convex combination with $K_o J_o^s$, using the probability of a rival blank as weight on the latter. Repetition and geometric rival absorption bound all stopping strategies by the larger of these two offers. Otherwise the true observer comparison is strictly negative at the unique solution of $B_i=0$ on the core cube. Conditional means are computed with physical odds $k_l u_l$. For each fixed $\lambda$, as $t\to\infty$ the core comparison above converges uniformly to $(1+k_na)(1+k_pb)B_i$ (the error is $O_k(1/t)$). Compactness and uniqueness give a finite $U>T$ large enough that every simultaneous core root there has strictly negative observer comparison and $v>1/4$. This does not require any upper-end margin uniform as $\delta$ vanishes. The modified observer field and the Brouwer proof above now supply four proper actors whenever all $\lambda_i\ge L$ and the sure-observer alternative was unavailable.

To choose $\ell$ for all other prices, first consider $\lambda_i\le-.3$ in any row. A certain pair $np$ on the refusal child pays the sure-$i$ opening since $\lambda_i+\max(0,.15/(k_nk_p))<-\gamma_i$. For $\lambda_i>-.3$ the reciprocal-odds cube $[0,.2]^3$ works unchanged: in its displayed formula the fraction becomes
\[
 \frac{\lambda_i+(G_{in}/K_i)z_p/k_p+(G_{ip}/K_i)z_n/k_n}
      {1+z_p/k_p+z_n/k_n}.
\]
Since $k_l\ge1$, the same opposite-face bounds give core odds greater than five. If some $\lambda_i\le L$, both its rival reciprocals cannot be at most a sufficiently small $\eta>0$: one may take $.15-1.5\eta-\eta^2[L+.4\eta]>0$. There is therefore a core odds below $1/\eta$. Choose $0<\ell<.1\eta$ inside the prior parameter neighborhood, then use $s(\gamma,\delta,\ell)$ from the implicit equation. The grand term is at most $.1$ times one pair product and the singleton sum at most $.2$ times the sum of pair products. With $s$ near one this gives $J_o<-30$, so the observer waits. All choices now precede the three prices and all four factors. Every branch either has bounded-duration deviations or geometric rival absorption after deletion; the resulting payoff is for the original signed table.

### Sure-opening exclusion on the redesigned direction

For each chosen strictly positive $\delta,\gamma,\ell$ and finite table (including the three prices now fixed), sufficiently large individual factors exclude sure openings and openings approaching sure at vanishing regret. This uses the redesigned directions themselves. In normalized odds put $e_i=.5-s(1+\gamma_i)$ and shrink the initial neighborhood to $-.7<e_i<-.3$. A sure observer has its unique proper rival product and threshold $-\delta$. With just core $i$ sure, write $a,b,t$ for its rivals next, previous and observer. The next-core and previous-core joining numerators are respectively
\[
 -.5+.15b+e_n t-1.5bt,\qquad -1+.15a+t-1.5at .
\]
If $a,b>0$ both vanish; consequently $0\le t<.1$,
\[
 (.15-1.5t)b=.5-e_n t,\qquad (.15-1.5t)a=1-t.
\]
Thus $a>6$, $b<a$. Substitution into the sure owner's numerator gives
\[
 b[.5+(e_i-1)t]-a(1-t)+t<.5b-.9a+.1<0.
\]
If $b=0$ then $a=0$, which would force the observer sure. If $a=0,b>0$ the contacts give $t=1$, $b=1/s$ and the threshold is $-\gamma_i$.

With two core owners sure the remaining core and observer face opposite strict best replies; their only equilibrium has normalized odds $s/\ell$ and $.1$, respectively. This comes from $-s+\ell u=0$ and $.15-1.5t=0$. Even for a very large but finite $s/\ell$, the latter equality cancels that odds term in each sure owner's conditional numerator, leaving $-1+.1<0$ or $-.5+.1e_i<0$. Three sure cores force the observer sure, contradicting its required proper rivals. Column changes preserve the signs conditional on certain rivals (there is a common positive factor for every such rival). To bound an owner's refusal uniformly over continuations one may use a private clock spread over a long finite block, giving a centered lower bound arbitrarily close to the minimum of zero and its seven fixed passive receipts. The only normalized refusal thresholds at sole-sure products are strictly negative multiples of the owner's own factor. Compactness gives a finite exclusion threshold for each fixed table: a sequence escaping through another sure actor would limit to a multiple-sure product failing a strict raw comparison. This also excludes approaching any sure face in vanishing-regret profiles at each sufficiently scaled game. The thresholds for this exclusion may depend on all sixteen prices.

## An arbitrary-direction obstruction to changing which core is quiet

For every choice of the 28 magnitudes of word 37203044, a limiting proper joining-zero product supported on two core actors and the observer exists on its three active rows precisely when one *specified* sure-core numerator is strictly positive. This statement tests the active rows; a quiet fourth actor still needs its own inequality.

Label the two active core actors $A,B$ so that $d_A(Bo)=h>0$ and $d_B(Ao)=-k<0$. Write $d_A(B)=-u,d_B(A)=-v$, $d_A(o)=g_A,d_B(o)=g_B$, and $d_o(A)=p,d_o(B)=q,d_o(AB)=-r$, with all named magnitudes positive. For proper odds $a,b,t$ of $A,B,o$ their joining-zero equations become
\[
 \frac1b=\frac{u/t-h}{g_A},\qquad
 \frac1a=\frac{v/t+k}{g_B},\qquad
 \frac p b+\frac q a=r .
\]
The final left side is strictly decreasing in $t$ on $(0,u/h)$, tends to infinity at zero and tends to $q(vh/u+k)/g_B$ at the upper endpoint. Hence the unique proper solution exists exactly when $g_Bur-q(vh+ku)>0$. The two rival contacts on the sure-$B$ face with the fourth core quiet instead require $t=u/h$ and $a=q/r$. Owner $B$'s corresponding joining numerator is exactly
\[
 -v\,q/r+g_Bu/h-kqu/(rh)
   =\big[g_Bur-q(vh+ku)\big]/(rh).
\]
Equality is the boundary where $b$ diverges. In particular strictly negative numerators on the three designed sure-core products simultaneously exclude all three alternative limiting proper triples containing the observer. The redesigned directions have exactly this property before and after positive changes of odds coordinates. There is no inference excluding finite-scale triples whose passive terms enter at leading order.

## Every higher receipt of all three core owners is unrestricted at every scale

Use the exact cyclic direction in the [fixed-direction raw test](UNRESTRICTED_ENDGAME__ALL_PASSIVE_PRICES_BEFORE_FOUR_INDEPENDENT_ROW_SCALES.md#a-fixed-direction-criterion-with-all-three-internal-prices-and-all-four-scales-free), with observer grand increment $.01$ and $0<\gamma_i<.01$. For each core row take a hostile donor in the core with $G_{ij_i}=-g_i<0$ and require $\gamma_i\max_{j\ne i}|G_{ij}|<g_i/5$. Put $h=-\min_S Z_o(S)>0$ in the observer row. Assume $500\max(0,\max_S Z_o(S))\le h$. **All twelve higher passive receipts of the core actors can now be prescribed arbitrarily with no lower or upper bounds**, and every positive vector of four row factors has a signed uniform payoff. One may fix a hostile observer singleton $-h_0$, require the other observer singletons and its four higher prices to be at most $h_0/500$, and allow all four higher prices to decrease without bound. In particular the W12 witness in that raw test works with the same fixed numerical direction and monetary bounds on only its observer row. The extra three upper bounds $Z_i(no)$ are removed, on the same tables to which that test already applied and beyond them.

Use the known low sure-core and deterministic-punishment alternatives first. Failure implies $|G_{ij}|/K_i<.2$ and $Z_i(S)/K_i>-\gamma_i-\max(0,d_i(S))\ge-2.01$ for every core receipt. If any $\lambda_i=P_i/K_i\le1350$, the three-core graph and sure-observer alternative in that test already suffice without any unmarked higher price bound. If the sure observer's cheap coalition alternative fails, then $K_o>h/20$, whence $m_o/K_o\le.04$ for every observer passive mean. Suppose henceforth all $\lambda_i>1350$.

### Project each comparison onto its actual owner

Freeze the observer at odds $t$. On the core probability cube $[0,1]^3$ define $H_i$ as rival blank probability, $D_i$ as the expectation of the joining increment over all nonempty rival subsets, and $P_i^q$ as the unconditioned expected centered passive receipt on those subsets. The continuous residual
\[
 F_i=(1-H_i)D_i-H_iP_i^q/K_i
\]
has the sign of the stationary Quit-minus-Wait comparison when rivals absorb with positive probability. At finite rival odds it is a positive multiple of $J_i-m_i/K_i$ whenever rivals can act. When some rival quits surely it reduces to the raw joining comparison. Use the map that adds $F_i$ to **that same actor's** probability and projects back to $[0,1]$. Any simultaneous core fixed point is an actual best reply in every core row, including at zero and one. This permits interior zeros of the observer comparison to produce equilibria with fewer than four active actors.

### The lower observer face at odds one quarter

At $t=1/4$, with next and previous rival odds $a,b$, each finite-odds core joining numerator is
\[
 J_i=.5-.5a-(.75+.5\gamma_i)b-.1ab.
\]
If a core is sure, each other core strictly waits. Indeed all its conditional joining coefficients against a certain core after averaging over the observer have negative signs: $-1+2t<0$, $-.5-(1+2\gamma_i)t<0$, and $.15-t<0$ when both other cores quit. This also excludes two or more sure cores. On a sole sure core, the observer strictly prefers Quit since the rival blank probability is zero and it joins that singleton positively.

For finite core odds let $v$ be their maximum. If just one core has positive odds, $J_o=v$. For exactly two positive core odds, one of the proper owners sees only its previous core rival at odds $b$, plus the observer. Its passive pool consists of two singletons and the pair $po$. Their normalized receipts all exceed $-.2$: the first two by the singleton bound, and the pair because $d_i(po)<0$ and its cheap punishment failed. Its contact gives $.5-(.75+.5\gamma_i)b>-.2$, so $b<1$. For the other positive odds $a$ one has $J_o=a+b-ab\ge\min(1,v)$.

If all three core actors are proper, every $m_i/K_i>-2.01$ gives $b<2.51/.75<3.35$ in each row. Thus all three odds are below $3.35$, and the nonempty rival odds sum in each row is below 23 at $t=.25$. At an active zero the marked price term is at most $(J_i+2.01)W_i<58$. Consequently each product of two core odds is less than $58/1350<.043$. At $v\ge1/4$ it follows that $J_o\ge.25-3(.043)>.12$. For all finite odds in the band $1/8\le v\le1/4$ the general estimate $J_o\ge(1-v)\sum_j u_j>.09$ still applies. Therefore whenever $v\ge1/8$ on a simultaneous core fixed point at the lower face, the true observer comparison is strictly positive. This only uses the upper observer mean bound $.04$.

Modify the continuous probability-coordinate observer residual $F_o$ to equal 1 for $v\le1/8$, equal the unchanged true $F_o$ for $v\ge1/4$, and interpolate as before. The cutoff is continuous on the closed probability cube (the two odds thresholds correspond to fixed probability thresholds). The interpolated sign is strictly positive throughout the transition band, with no use of the lower-face core conditions there. On each fixed input, $t\to\infty$ makes the core comparisons converge uniformly on the probability cube to the normal-form best-reply comparisons of rivals facing a sure observer. Their unique or multiple rival Nash responses are all proper near odds two. If any such response pays the observer ($J_o\ge m_o/K_o$), repeat those rivals on its refusal child and use sure observer. Otherwise all limit comparisons of the observer are strictly negative, also by compactness and continuity. On a sufficiently large fixed finite upper face $U$ every simultaneous true-owner core fixed point therefore has strictly negative observer residual. This statement includes limits of boundary core probabilities by continuity of the projected fixed-point equations.

Project the modified observer update onto $[.25,U]$ and apply Brouwer on the product with the core probability cube. The simultaneous fixed point lies strictly inside the observer interval; its observer comparison is a true zero. Every core row pays its actual action, including any boundary action. At least one core has positive hazard since the modified observer comparison never vanishes at blank. Every unilateral replacement faces a proper observer or a positive core hazard, hence geometric rival absorption. This gives the original fixed signed uniform payoff. The observer bound remains a substantive restriction on the upper sides of its higher receipts.

## Removing the observer grand ceiling at the lower shooting endpoint

There is a transfer specific to the remaining observer triple price. It pays the lower shooting endpoint with **no** ceiling on $X=Z_o(012)/K_o$, where $012$ denotes the three core actors. It also bounds the specific join-price escape which the current observer interpolation has not eliminated. Use the redesigned direction, the failure of the deterministic sure alternatives, the normalized singleton bounds in the core rows and only the three observer *pair* upper ceilings with its singleton uppers. Choose $H_o$ from those data so every observer receipt other than the triple has normalized positive part at most $.04$ at the relevant factors. As before the normalized observer passive receipts are bounded below by $-1.01$ on failure of the sure alternatives. The odds dilation is fixed. The following estimates have absolute constants or constants depending on this dilation, all independent of the realized prices.

At the proper core-only root of the reciprocal box all three normalized odds are above five. Write $z_i=1/u_i<.2$. If the observer does not wait there, then $J_o>\mu_o>-1.01$. Dividing by $u_0u_1u_2$ shows
\[
 s\sum z_i<\ell+\sum_{i<j}z_i z_j+1.01z_0z_1z_2
 \le\ell+(.2+1.01\cdot.04/3)\sum z_i .
\]
For $s>.95$ this gives $\sum z_i<1.37\ell$. Every core contact in the displayed reciprocal equation therefore yields $\lambda_i\ge .12/(z_nz_p)$ if $0<\ell\le.01$: the numerator coefficient $.15-z_p-.5z_n$ exceeds $.136$, and the singleton part being subtracted is at most $.2(z_n+z_p)$. Consequently $u_0u_1u_2\le .12^{-3/2}\sqrt{\lambda_0\lambda_1\lambda_2}$. At those odds $J_o\le\ell u_0u_1u_2$ since the negative pair sum dominates the positive singleton sum. The ratio of the total nonempty physical rival odds to the physical triple monomial is at most $1+\sum z_i+\sum_{i<j}z_i z_j<1+1.65\ell$. The quiet-observer failure then forces
\[
 X<(1+1.65\ell)\ell\, .12^{-3/2}\sqrt{\lambda_0\lambda_1\lambda_2}
        +1.67\ell .
\]
The bound uses the sure-failure lower floor for the other observer receipts. It is a bound on $X$ after a *real physical* quiet comparison fails, not a cap imposed on the original input.

At every all-proper core fixed point on the lower face $t=.25$, the proof gives $\lambda_i k_nk_pu_nu_p\le D_k$ for all three core rows. Multiplication shows that the physical triple monomial is at most $D_k^{3/2}/\sqrt{\lambda_0\lambda_1\lambda_2}$. Thus if the marked prices are all at least one, the normalized observer triple contributes at most $C_k\ell$ to its passive numerator at each such product, even for unbounded positive $X$. If $v\ge1/8$ the nonempty physical odds sum is at least $1/8$, so the excess contribution to the conditional passive mean is at most $8 C_k\ell$. Take $\ell$ sufficiently small after $k$ and before all four prices. This contribution fits inside the strict observer lower-face margins. At singleton or two-core supports the triple term is zero. The lower endpoint test for max odds at least $1/8$ is thus uniform without the grand ceiling.

This estimate does not establish existence with only three ceilings. On the band $1/8\le v\le1/4$ at arbitrary interior observer odds $t$, the earlier positivity of the unmodified observer comparison used an upper bound on all four observer higher receipts. The product bound just proved uses the lower endpoint $t=.25$; the analogous active numerator at increasing $t$ has terms of order $t^2$, and its upper endpoint is allowed to depend on all the prices. A stationary or calendar construction removing that interior issue is still needed.
