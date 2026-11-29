# Selecting the observed order in a cyclic rank test

This extends the [four-row race inversion](ASTRA_RACE_INVERSION__CYCLIC_INTERIOR_RANK_REQUESTS.md) from externally fixed weights to certain genuinely observation-dependent testers. If the endpoint signs below hold, an actual prior on finite interlaced orders zeros all 56 weighted displacement coordinates. An explicit tester also separates a prior with several training observations from every neutralizing common-rate exponential construction with deterministic training. This is ordinary mathematics about the finite-order test, without a general result on separating testers.

## Averaging raw weights over compatible training orders

Label the four owners cyclically and fix $N\ge3$. On each strict total training order $E$ preserving each owner's label order, the tester gives row $i$ nonnegative weights $w_{ir}(E)$ for copying the successor's rank $r$, $2\le r\le N-1$, and a weight for Never. Let the total row load $L_i(E)>0$, and assume $0<\sum_r w_{ir}(E)<L_i(E)$ for every order used. The tester may assign arbitrary rules on ties; the construction takes limits of priors on strict training orders. Put $K=\operatorname{conv}\{w(E)\}$ for the vectors of **raw** weights including Never. For $W\in K$ normalize each row by its own total and call its active coefficients $a_{ir}$. Because the set of orders is finite these normalizations and total active weights stay uniformly inside their domains. Normalizing weights before averaging would generally not give the required displacement.

At parameter $t\in[0,1]$ put all interior training ranks of every owner at quantiles $u_r(t)=(r-1+t)/N$. Put the first and last ranks at their own bin midpoints, even at $t=0,1$. The four training lists within their respective owners are strictly ordered. For normalized coefficients of $W$ let
\[
 \phi_i(s)=\sum_r a_{ir}(1-u_r(t))^s,\qquad
 f_i(x)=(1-x)/\phi_i^{-1}(x),\quad 0<x<a_i=\sum_r a_{ir}.
\]
Each $f_i$ is continuous strictly increasing onto $(0,\infty)$. Indeed at $x=\phi_i(s)$ the numerator of the derivative with respect to $s$ of $(1-\phi_i(s))/s$ is $\phi_i(s)-s\phi_i'(s)-1<0$, by $(1+b)e^{-b}\le1$ and $a_i<1$. There is a unique positive normalized chain
\[
 z_1=f_0(z_0),\qquad z_2=f_1(z_1),\qquad z_3=f_2(z_2),\qquad\sum_i z_i=1 .
\]
The permitted interval for $z_0$ ends at $f_0^{-1}(f_1^{-1}(a_2))$, which lies strictly below $a_0$ and is positive. The coordinate sum increases continuously from zero to infinity there. One need not restrict $z_3<a_3$ before forming
\[
 D(W,t)=f_3^{-1}(z_0)-z_3 .
\]
All chain coordinates and $D$ are continuous in $(W,t)$, by strict monotonicity of each inverse and of the scalar sum, using local bracketing inside the open domains. At $D=0$ the fourth row equation also holds.

The physical training time of rank $r$ of owner $j$ is $-\log(1-u_r(t))/z_j$ (with the endpoint-label convention above). At given $(W,t)$ let $B(W,t)$ be the convex hull of all $w(E)$ for strict refinements $E$ of the weak ordering of these times. This nonempty compact convex valued correspondence into $K$ has closed graph: a strict comparison at the limit persists along a converging sequence, and only finitely many linear orders and their mixture coefficients occur. A point $W\in B(W,t)$ is called compatible here solely in the sense of this displayed condition.

Suppose
\[
 \begin{split}
 &D(W,0)\ge0\quad\text{for every }W\in B(W,0),\\
 &D(W,1)\le0\quad\text{for every }W\in B(W,1).
 \end{split}                                                       \tag{1}
\]
In particular it suffices to test the corresponding sign for every $W\in K$ at that endpoint. Apply Kakutani on $K\times[0,1]$ with updates $W'\in B(W,t)$ and $t'=\operatorname{proj}_{[0,1]}(t+D(W,t))$. At a fixed point, interior $t$ forces $D=0$; at either endpoint its projection inequality and (1) give the same conclusion.

Choose a mixture of the compatible strict orders realizing that fixed $W$. In each scenario perturb the tied training times by a vanishing amount to give its specified strict order while remaining in each label's allowable bin. At an interior $t$ this follows from strict bin interiors. At $t=0$ every constrained interior rank is at a *lower* endpoint, so order any tied group using small increasing positive shifts. At $t=1$ use increasing negative shifts instead. The two exterior ranks are in bin interiors. Strict comparisons to all other groups survive small perturbations. Keep all four validation laws at the same independent rates $z$ and use independent systematic validation shifts as in the cited inversion. Interlacing still holds and the raw weights in each scenario are its actual observed-order weights. As perturbations vanish, the chance of a copied deadline preceding all rivals converges to $(1-u_r(t))^{(1-z_i)/z_{i+1}}$. Conditional on a rival arriving first its identity is independent of arrival time, with probability $z_j/(1-z_i)$ at $j\ne i$. Therefore averaging weighted gains over scenarios uses exactly $W$. The four race equations identify the prescribed and tested first-coalition vectors in every row after this averaging. The finite weak-order prior simplex is compact, so a limiting *admissible prior* zeros the 56 coordinates exactly. This requires no self-consistent single training observation and no private game implementation of a public lottery.

For fixed $W$, sending even several ranks later decreases $D$ weakly. It lowers each affected $\phi$, raising the corresponding $f$. If a single $f_j$, $j<3$, increases, normalized $z_0$ decreases, hence the unchanged prefix through $z_j$ decreases. The post-$j$ sum increases, and the unchanged increasing recurrences after $z_{j+1}$ imply each post-$j$ coordinate increases. For $j=3$ only $f_3^{-1}$ decreases. Applying these comparisons successively proves the statement in the unchanged-weight inversion. Variable $W$ need not preserve monotonicity, which is why (1) uses the fixed point.

## A tester requiring more than one deterministic observation from this race family

Take $u_*=1-2^{-1/3}$ and $r_N=\lceil Nu_*\rceil$, which is interior for large $N$. Every row tests only that successor rank and Never, with total load one. In rows 1, 2 and 3 the copy probability is $1/2$. In row 0 it is $2/5$ if owner 0's first training label is earlier than owner 1's and $3/5$ otherwise. There is a neutralizing prior at rates $z_i=1/4$: hold every rank $r_N$ at $u_*$; mix equally two deterministic training orders obtained by switching the first labels of owners 0 and 1 within their first bins. Other ties may be held fixed in both orders. These are actual order observations, and the conditional validation laws are unchanged. The aggregate copy probability in every row is $1/2$, giving win chance $(1/2)(1-u_*)^3=1/4$. This direct example needs no endpoint signs.

For all sufficiently large $N$ no deterministic-training exponential race, at **any** positive rate vector and any permitted quantile positions, can neutralize all 56 weighted coordinates for this tester. Otherwise along an infinite sequence normalize rates to sum one, pass to a convergent subsequence, and keep one of the two actual copy probabilities of row 0 fixed. Each queried quantile converges to $u_*$. A zero limiting rate forces its successor's rate to be zero by the corresponding win equality, since the limiting copy probability is bounded below and $u_*\in(0,1)$. This would propagate around all four owners, impossible. With positive limits, rows 1,2,3 and normalization form the unique normalized chain starting at 1; the constant vector $1/4$ solves it, hence is forced. But then row 0 needs copy probability $1/2$, which is neither of its possible values. Equality of the weighted vectors necessitates its own-win equality: all rivals' singleton coordinates in that row are fixed, their changes sum to the negative of the own-win change. This excludes deterministic neutralization within this exponential-race family, not within every possible validation law. The two-order prior works on every original reward table for this tester alone.
