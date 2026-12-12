# Comparing two sure volunteers on product laws of the outsiders

For word 100400127 and its eleven relabelings there is an all-scale uniform-payoff criterion strictly larger than the [coordinatewise comparison](FIN4_WHOLE_WORD__SURE_OPENINGS_WITH_ONE_ADVERSE_CORNER_PER_PLAYER.md#an-all-scale-comparison-and-a-bounded-scale-interval-in-twelve-words). In the ledger's independent magnitude chart its volume is at least $1/2+1/21870$. It allows all hard singleton matrices, all signed own levels and all sixteen higher passive receipts. The proof also applies to any pattern with two potential volunteers satisfying the hypotheses below. This is ordinary mathematics. The exact criterion for prescribing a designated sure owner still leaves tables outside the stated sufficient region.

## Testing the conditional comparison

Let $i,j$ be the volunteers. Against every nonempty set of outsiders when the other volunteer waits, suppose each volunteer's joining increment is nonnegative. When the other volunteer quits, write $m_i(z)$ for the expected joining increment of $i$ against that volunteer and two independently acting outsiders with probabilities $z=(z_1,z_2)$. Define $m_j$ by interchanging the volunteers. If

$$
       m_j(z)\ge0\ \Longrightarrow\ m_i(z)\ge0
       \quad\text{for every }z\in[0,1]^2,
$$

then the game has a uniform payoff whenever $i$ has a hostile singleton donor. Prescribe $i$ sure and choose any Nash product of the other three on this face. If $j$ plays Quit with positive probability, that action's best-response inequality gives $m_j(z)\ge0$. The product law of the outsiders is the same conditional on $j$ quitting, so it also gives $m_i(z)\ge0$. All nonblank conditions when $j$ waits hold by assumption. On a full rival blank after a refusal use the private hostile clock, spread uniformly over $N$ dates. Its solo receipt is at most $i$'s own singleton and its possible tie premium contributes at most $2M/N$ against any private deadline distribution, with $M$ a reward bound. The intended first-date payoff vector is fixed as $N$ varies. Every deletion by a rival retains the sure quitter, and every deletion by $i$ retains the bounded hostile clock after a blank. The terminal and long finite-horizon comparisons therefore hold in original signed units. The mean insertion consumer is `singleAnchor_uniformPayoff_of_hostileSingleton_and_meanInsertion` (`Research/Quitting/HostileSingletonAnchor.lean`).

## A closed inequality at a single adverse corner

Suppose that, conditional on the other volunteer quitting, both volunteers have a strictly negative increment at the same outsider corner and positive increments at the other three. Exchange the two actions of either outsider in the product-law coordinates as necessary to put this corner at $(0,0)$. Divide each volunteer's row by its own adverse magnitude. In the resulting outsider odds $x,y$ the sign of the conditional mean is the sign of

$$
     -1+a_i x+b_i y+c_i xy,\qquad  a_i,b_i,c_i>0.
$$

The implication above holds **exactly** when

$$
 a_i\ge a_j,\quad b_i\ge b_j,\qquad
 \sqrt{c_j+a_j b_j}\ \le\ \sqrt{c_i+a_i b_i}+
             \sqrt{(a_i-a_j)(b_i-b_j)} .                 \tag{1}
$$

Indeed the two axes give the first two conditions. If $x\ge1/a_i$ the $i$ numerator is already nonnegative. For $0\le x<1/a_i$, each numerator is increasing in $y$. Thus the implication compares the two positive zero thresholds $(1-a_k x)/(b_k+c_k x)$, requiring the $i$ threshold no higher than the $j$ threshold. The case $x=0$ is already in the axis tests. For $0<x<1/a_i$ put $s=1/x-a_i$. Clearing the positive denominators gives

$$
 (b_i-b_j)s^2 + [a_i(b_i-b_j)+b_i(a_i-a_j)+c_i-c_j]s
       +(a_i b_i+c_i)(a_i-a_j)\ge0\qquad(s>0).
$$

For leading and constant coefficients $A,C\ge0$ such a quadratic is nonnegative on $s>0$ iff its middle coefficient is at least $-2\sqrt{AC}$. Completing the square in this condition yields (1), including the cases $A=0$ or $C=0$. The missing infinite-odds edges have strictly positive normalized means, since there at least one outsider surely chooses its nonadverse action. Either ordering of the two volunteers may be tried. For example $(a_i,b_i,c_i)=(2,2,1)$ and $(a_j,b_j,c_j)=(1,1,9)$ pass (1) strictly in the displayed ordering, although $c_i<c_j$.

## A disjoint positive-volume gain in the magnitude chart

The coordinatewise sufficient condition has volume $1/2$, by exchangeability of its four independent ratios. For a disjoint box in the ordering $i,j$, let the two original adverse magnitudes lie in $(1/2,1)$. For the two one-outsider corners put both $i$ entries above $2$ and both $j$ entries below $1/2$. For the two-outsider corner put $i$'s entry in $(0,1/4)$ and $j$'s in $(1/2,2)$. These are the original positive magnitudes before dividing by the adverse entries. After division $a_i,b_i>2$, $a_j,b_j<1$, $c_i<1/2<c_j<4$. The quadratic's middle coefficient is positive, so (1) holds, while coordinatewise dominance fails in both directions. Under $u\mapsto u/(1+u)$ the eight independent interval lengths give volume $(1/6)^2(1/3)^4(1/5)(1/3)=1/43740$. Swapping the two owners gives a second disjoint box of the same volume. The singleton and passive coordinates are unrestricted. The ratio computation is conditional on any hard singleton column. The exact volume of (1) may exceed this lower bound.

## Two or more adverse corners

The same product-law implication is a finite algebraic test for arbitrary conditional corner arrays. At a given outsider probability $x\in[0,1]$ put $L_k(x)=m_k(x,0)$ and $R_k(x)=m_k(x,1)$, both affine. Intersect the interval of second probabilities $y\in[0,1]$ with $(1-y)L_j+yR_j\ge0$. Check $m_i\ge0$ at its endpoints. The two original endpoints require $L_j\ge0\Rightarrow L_i\ge0$ and $R_j\ge0\Rightarrow R_i\ge0$. If $L_j R_j<0$ there is one additional endpoint. Its $i$ value has the sign of $(L_iR_j-R_iL_j)/(R_j-L_j)$. If $L_j=R_j=0$ the two original endpoint tests suffice. Thus checking sign intervals of four affine functions and one quadratic on $[0,1]$, including their roots, decides the exact implication for an arbitrary word. Coordinatewise ratio separation is one sufficient special case. No completeness for uniform-equilibrium existence, or exclusion at product laws that cannot arise in a given rival game, follows from failure of this test. I did not run Lean.
