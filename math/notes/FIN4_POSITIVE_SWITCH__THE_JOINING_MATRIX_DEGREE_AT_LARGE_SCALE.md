# Uniform equilibrium in every joining direction of 33,883,746 residual words

In each hard four-player singleton column there are 33,883,746 residual strict joining words with the following property. Fix **any** magnitudes for their 28 signed joining differences, any singleton matrix in the column and any 16 higher passive receipts. Multiply all the joining differences by a common $K$, holding the other data fixed. Every sufficiently large $K$ gives an original uniform-equilibrium payoff. Each word contains arbitrary relative magnitudes, selected before the scale threshold. The result does not certify any of these words at every finite scale. The generic identification of the outer degree is proved in Lean. The game-level theorem and census are ordinary mathematics and exact computation.

## Inner and outer degrees

Write $G_{ii}=0$, $G_{ij}=r_i(j)-r_i(i)$ for the singleton matrix. For a fixed joining direction let $d_i(T)$ be its signed increment at the nonempty rival set $T$, and let $D_{ii}=0$, $D_{ij}=d_i(j)$ for $i\ne j$. The actual increments are $Kd_i(T)$. Call a matrix $A$ an $R_0$ matrix if $x\mapsto\min(x,Ax)$ has no zero outside the origin, with componentwise minimum. Write $\deg(A)$ for that map's local Brouwer degree at the origin when $A$ is $R_0$.

More generally, on the hard branch it suffices that $-D$ be $R_0$ with $\deg(-D)\ne\deg(G)=1$. All signed own singleton levels and all unilateral behavioral replacements are allowed. The applicable published necessary singleton condition is `finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff` in [FinFourSingletonDegreeCriterion.lean](../../UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean).

Use the stationary residual $E_i=P_i-(1-H_i)Q_i$ in native units, where $P_i$ is the unconditioned passive receipt from nonempty rival sets and $Q_i$ the forced Quit offer. At independent physical quitting probabilities $q$, writing $H_i$ for rival blank probability and $\mu_i(T)$ for the rival product mass,
$$
E_i(q)=\sum_{T\ne\varnothing}\mu_i(T)
    [H_i Z_i(T)-(1-H_i) K d_i(T)] .
$$
Here $Z_i(T)$ is the centered passive receipt and the sum concerns rival subsets. On $q=(t/K)x$, for fixed $t>0$ and $x\ge0$ with $\max_j x_j=1$, expansion of this polynomial gives uniformly
$$
\frac{K}{t^2}E_i((t/K)x)
 = t^{-1}(Gx)_i+B_i(x)+O_t(K^{-1}),\qquad
 B_i(x)=-\left(\sum_{j\ne i}x_j\right)(Dx)_i .
$$
In particular a term involving a higher passive reward needs at least two rival hazards. An increment against two or three rivals has a further factor $1-H_i$, giving the stated error even though its magnitude grows linearly with $K$.

On this nonnegative unit shell $\min(x,B(x))$ never vanishes. Indeed on rows with positive multiplier $\sum_{j\ne i}x_j$, $B_i$ has the sign of $(-Dx)_i$. A multiplier vanishes only at $x=e_i$, and then $(-Dx)_i=B_i=0$ by the zero diagonal. The same argument works along the entire homotopy replacing these multipliers by one. On the boundary of the rest of the cube $[-1,1]^4$ a negative coordinate alone excludes a zero of the minimum map, irrespective of the second argument. Thus the outer minimum map for $B$ on this cube has degree $\deg(-D)$. This compares two complementary maps, without equating the vector fields pointwise.

On the compact nonnegative shell the norm of $\min(x,B(x))$ has a strictly positive minimum. Choose $t$ large enough that the $Gx/t$ term is smaller than one third of that margin, then choose $K$ sufficiently large to control the remainder and make $t/K<1$. The straight-line perturbation from $B(x)$ to $KE((t/K)x)/t^2$ preserves the boundary exclusion. Multiplying the second argument of a minimum map by a positive scalar preserves its zero set throughout the scalar homotopy. The change of variables $q=(t/K)x$ preserves orientation, and a common positive scaling of the output preserves the degree. Consequently $q\mapsto\min(q,E(q))$ on the outer cube of radius $t/K$ has degree $\deg(-D)$. All fields are extended polynomially to negative inputs; those boundary points never need a probabilistic interpretation.

For this same completed table at the fixed finite $K$, $E(q)=Gq+O(\|q\|^2)$ near zero. The inner local degree is therefore $\deg(G)$, comparing to the nonvanishing homogeneous minimum map on a sufficiently small sphere. The inner radius may depend on the entire table and on $K$. Excision gives a nonzero complementary profile in the outer cube, with positive hazards strictly below one. When at least two players act, each deletion faces geometric absorption, and the stationary comparison gives an exact terminal profile and the signed uniform payoff. With one positive hazard, truncate the owner's geometric clock after $N$ dates and use a hostile rival's later private uniform stopping block after a blank. The original owner quits surely at the date just beyond that block. Replacements by that owner cannot earn more than its own singleton plus the vanishing tie error. Replacements by another player reach the modified tail with probability at most $(1-q_j)^N$. The final sure date and hostile clock bound all unilateral absorption times. The prescribed payoff tends to the owner's original singleton vector. This gives the signed uniform payoff even when its own singleton level is negative. [Signed completion and stationary fields](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md#equilibrium-on-the-obstructed-rays-with-all-passive-receipts-fixed)

## A finite test uniform in all magnitudes of the strict word

A residual word has a positive incoming increment at each donor singleton $j$, excluding a size-one complementary support for $-D$. A size-two support is impossible since both reciprocal off-diagonal entries are strict. For a proposed support $S$ of size three or four, a choice of magnitudes can give a homogeneous complementarity zero **exactly** when both conditions hold.

* Each $i\in S$ sees both signs among $D_{ij}$ with $j\in S-i$.
* Each $i\notin S$ sees a negative singleton increment among $D_{ij}$ with $j\in S$.

For necessity, every active row must sum to zero against strictly positive weights on the support and every omitted row of $D$ must sum nonpositively. For sufficiency take $x_j=1$ on $S$ and zero elsewhere. Choose the positive and negative magnitudes of each active row to balance, and enlarge one strictly negative term of each omitted row to make its sum negative. The choices are independent across rows and are realizable with every fixed singleton matrix and fixed higher passive data. A singular direction constructed in this way defeats the $R_0$ test and carries no implication of nonexistence.

When no support passes, the entire open magnitude orthant is $R_0$ for $-D$, giving it one degree by homotopy invariance along compact segments between actual matrices in the orthant. To compute that degree, choose all positive edges large and all negative ones small. Every column sum of $D$ is then strictly positive. For every nonnegative $x$ on the unit shell, some $(Dx)_i>0$, so $\min(x,-Dx)$ has a negative component. Negative-coordinate faces already have a negative component. The boundary misses the entire nonnegative diagonal ray, and movement of the target far along that ray gives degree zero. This particular direction computes the degree of *every* direction in the $R_0$ orthant.

There is an elementary subcase. If $D$ has one row liking every foreign singleton, then either $x$ is supported solely at that player and its invaded donor singleton gives a positive component, or that row itself has a positive component of $Dx$. In the absence of such a row every row has a negative entry; taking all negative magnitudes large makes $Dx<0$ at the uniform $x$. This last construction shows that the simple positive-component check is strictly weaker than the complementary-degree check.

| Singleton joining pattern | Number of 12-edge masks | Residual full words in each column | In the 79,872 three-ratio words |
| --- | ---: | ---: | ---: |
| Some donor has no positive incoming arrow | 1,695 | 0 | 0 |
| Every donor is invaded and one joining row is positive | 1,439 | 28,027,422 | 62,592 |
| No positive row, but every direction is still $R_0$ | 204 | 5,856,324 | 1,152 |
| Some choice of magnitudes admits a nonzero homogeneous zero | 758 | 21,650,542 | 16,128 |

The two middle rows give 33,883,746 of the 55,534,288 strict residual words per column. The last row includes both singular directions and potentially many nonsingular ones of degree zero. For example, all 16,128 three-ratio words in that row have explicit successful nonsingular cones, by the separate certificate. Reproduce the exact disjoint counts with `python3 math/experiments/FIN4_JOINING_RAY_DEGREE_CENSUS.py`. [Census driver](../experiments/FIN4_JOINING_RAY_DEGREE_CENSUS.py) · [Complete baseline scan](../experiments/FIN4_JOINING_RAY_DEGREE_CENSUS.cpp) · [Three-ratio witness cones](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md)

## Dependence on the direction

The estimates are uniform on compact sets of directions with $-D$ uniformly $R_0$ and the same outer degree, with bounded singleton matrices on the hard branch and bounded higher passive and directional coefficients. More general graded perturbations also work after fixing a shell direction and the constants $t$ and $\eta>0$ sufficiently small for that direction: the singleton increments may vary by $\eta K$, centered passive receipts against $r=2,3$ rivals by $\eta K^{r-1}$, and increments against these rival sets by $\eta K^r$ around their respective ray values. Each corresponding change in $KE((t/K)x)/t^2$ is bounded by a constant depending on $t$ times $\eta$ on the nonnegative shell. The earlier graded shell proves existence under lower bounds on marked positive prices and sufficiently small unfavorable coefficients in the controlled rows. The degree argument here allows arbitrary adverse-to-favorable singleton-joining ratios in each universally $R_0$ mask, including ratios for which every row has negative total. The cutoff is chosen after those ratios. [Prior graded estimate and sign restrictions](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md)

Normalizing each row and donor column does not by itself give a uniform nonzero boundary margin. For any negative off-diagonal joining edge, take a derangement of the four labels containing this row-column edge. Give its four edges magnitude one and all eight off-diagonal edges outside it magnitude $\epsilon$. Every row and column has sum of absolute values $1+2\epsilon$, so dividing by this number even makes these sums exactly one. In the limit the donor column of the chosen negative edge has no positive entry; its unit vector is a nonzero complementary zero for $-D$. For each strictly positive $\epsilon$ the original word is respected. This explains the distinction between fixed directions and the boundary of the normalized orthant. The example concerns degeneration of the proof's margin and does not establish a failure of finite-scale equilibrium.

There is also a restriction on the separate least-Never approach at finite scales. If an original signed game fails, passing to its centered table preserves its joining differences and gives strictly positive native absorbing regret infimum, by the same-kernel [default comparison](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md). Perturb the 12 foreign singleton and 12 pair-participant coordinates arbitrarily little to meet the genericity hypotheses of the least-Never theorem, keeping the absorbing gap positive and preserving every strict arrow and singleton sign. The global minimum is reselected on this perturbed table. Its AllNever-only alternative requires degree one throughout the joining pencil, including at its endpoint $-D$. In a universally $R_0$ mask above this endpoint has degree zero. Thus a counterexample there can only produce the alternate all-positive global least-Never branch after genericization. This conclusion need not concern the minimum or singleton magnitudes of the unperturbed table. Eliminating the alternate branch is a distinct argument. [Global least-Never alternatives and generic perturbation](../exports/GLOBAL_LEAST_NEVER_SOURCE_REDUCTION.md#9-a-further-restriction-on-the-global-allnever-alternative)

## Independent row and donor scales

The same degree proof works on rectangles when the relative scales of the four joining rows and four singleton donors vary without ratio bounds. Fix any direction $D$ satisfying the preceding $R_0$ and different-degree hypotheses. Use positive factors $a_i,b_j$ with $\min_i a_i=1$, and let $b_{\min}=\min_j b_j$ tend to infinity. In row $i$ set the actual singleton joining increment at donor $j$ to $a_i b_j D_{ij}$. Keep $G$ and all signed own levels fixed. For each rival set $T$ of size at least two, let the actual higher joining increments and centered passive receipts vary, subject to
$$
d_i^{\rm actual}(T)=o\!\left(a_i\prod_{j\in T} b_j\right),\qquad
Z_i(T)=o\!\left(a_i\max_{j\in T}\prod_{k\in T\setminus\{j\}} b_k\right).
$$
Along every family with these properties all sufficiently advanced original games have a uniform-equilibrium payoff. The little-oh conditions can be replaced by absolute upper bounds with a sufficiently small common coefficient, chosen after $G,D$. Small relative perturbations of the singleton coefficients $D_{ij}$ are permitted as well.

Use the physical rectangle $q_j=t x_j/b_j$, $\|x\|_\infty\le1$. For nonnegative $x$ with at least one rival acting, the exact normalized residual is
$$
\frac{E_i(q)}{1-H_i}
=H_i\sum_{T\ne\varnothing}\frac{\mu_i(T)}{1-H_i}Z_i(T)
 -\sum_{T\ne\varnothing}\mu_i(T)d_i^{\rm actual}(T).
$$
Divide by $a_i t$. The singleton part of the last sum is $(Dx)_i+O_D(t/b_{\min})$ uniformly. The conditional foreign singleton mean is bounded by $\max|G_{ij}|/t$ after division. Higher increments are controlled using $\mu_i(T)\le\prod_{j\in T} q_j$, and higher passive receipts using
$$
 \mu_i(T)/(1-H_i)\le\min_{j\in T}\prod_{k\in T\setminus\{j\}}q_k
 \le \frac{t^{|T|-1}}{\max_{j\in T}\prod_{k\in T\setminus\{j\}}b_k}.
$$
Consequently the normalized residual differs from $-(Dx)_i$ by an arbitrarily small uniform error, choosing $t$ first and then $b_{\min}$ and the higher-coefficient bounds. The estimate concerns each row with positive rival activity and does not divide at the sole-owner vertex.

For the outer homotopy use the continuous, unnormalized fields $E_i(q)/(a_i t)$ and $-(1-H_i)(Dx)_i$. At any complementary boundary zero during their linear interpolation, a row with $1-H_i>0$ would give $(-Dx)_i$ zero up to the uniform error on an active coordinate, and nonnegative up to that error on a quiet coordinate. If $1-H_i=0$, the nonnegative unit shell has $x=e_i$ and $(-Dx)_i=0$. Together these imply $\|\min(x,-Dx)\|_\infty$ at most the same error, contradicting its positive shell minimum. Replacing each $(1-H_i)$ by one introduces no boundary zero by the sign argument above. Positive diagonal coordinate changes and row scalings in the second argument preserve the requisite complementary zero exclusions and degree. The inner degree and original signed-payoff conclusion then follow exactly as in the common-scale proof.

For independent row scales $K_i$ take $b_j=k=\min_i K_i$, $a_i=K_i/k$. This permits higher joining increments of orders $o(K_i k)$ at rival pairs and $o(K_i k^2)$ at rival triples, and higher passive receipts of orders $o(K_i)$ and $o(K_i k)$ respectively. It also shows why normalizing the outer rectangle alone does not handle a general finite-scale table with an arbitrarily small row of singleton increments.

In the 28,027,422 positive-row words one can instead leave two other entire rows free. Take the positive joining row $h$ and a distinct controlled recipient $i$ with $D_{ih}>0$, which exists because donor $h$ is invaded. Every normalized nonnegative $x$ has a positive $(Dx)_h$ or $(Dx)_i$. Compactness gives a uniform positive lower bound on their maximum for these **fixed two directions**. Apply the rectangle estimates just in those rows. At each nonnegative shell point one controlled residual is strictly negative, as its rival activity must then be positive. The outer boundary therefore misses the nonnegative diagonal ray and has degree zero irrespective of the other two rows' field or magnitudes. Thus for each table retaining the fixed hard singleton matrix the other two players' higher receipts may be independently arbitrary, even depending on $a,b$ with no bounds at all. This requires large increments in the two selected rows and does not imply the same result when instead one of these two controlled rows stays bounded.

## A bounded four-row-scale remainder in every column

Keep a hard singleton matrix $G$, signed own levels, **any fixed** direction for all 28 joining increments in a specified word, and arbitrary fixed values for the 16 higher passive receipts. In each row multiply all seven of its increments independently by a common row factor $K_i>0$. For each nonempty subset $S$ of owners form the hollow matrix
$$
 A^S_{ij}=\begin{cases}-D_{ij},&i\in S,\\ G_{ij},& i\notin S.\end{cases}
$$
Suppose each $A^S$ is $R_0$ and has degree different from $\deg(G)=1$. Then there is $K_0<\infty$ such that the original game has a uniform-equilibrium payoff whenever $\max_i K_i>K_0$. The other factors may approach zero, stay bounded, or grow arbitrarily fast relative to the largest. The cutoff can depend on $G$, the fixed joining direction and the passive baselines; no uniform cutoff over all magnitudes in the word is required. The ordinal test below guarantees the hypotheses for **every** choice of those data before the cutoff is chosen.

If no such bound existed, take a sequence of failing games with $\max_i K_i\to\infty$. Pass to a subsequence on which each scale converges in $[0,\infty]$, and let $S$ be the nonempty set of divergent rows. Write $k=\min_{i\in S}K_i\to\infty$ and put $q=(t/k)x$ on the nonnegative unit shell. For each fixed $t$ the bounded rows have
$$
 (k/t) E_i(q)=(Gx)_i+o(1)\qquad (i\notin S).
$$
Their higher coefficients stay bounded, even if the original scale tends to zero. For divergent rows the expansion is
$$
 \frac{k^2}{t^2 K_i}E_i(q)=
 \frac{k}{t K_i}(Gx)_i-\left(\sum_{j\ne i} x_j\right)(Dx)_i+o(1)
 \qquad(i\in S).
$$
The errors are uniform in $x$. For example each higher joining increment in row $i$ is $K_i$ times a fixed coefficient, multiplied by at least three hazards in the residual and thus contributing $O_t(k^{-1})$ after this normalization. The bounded singleton contribution above has norm at most $\|Gx\|_\infty/t$. In the limiting comparison keep $(Gx)_i$ for the bounded rows, and use $-(\sum_{j\ne i}x_j)(Dx)_i$ for the others. Its minimum map has degree $\deg(A^S)$ by the same positive-factor homotopy and hollow-axis observation; only the rows in $S$ need factors. Choose $t$ before taking large $k$ so that the bounded singleton term on the divergent rows, then the vanishing remainders in all rows, preserve its positive boundary margin. The inner degree is again one. A proper nonzero complementary profile and the signed payoff follow as before, contradicting the selected failures. This also proves the corresponding statement for any specified collection of divergent-row subsets by imposing the hybrid degree conditions just on that collection.

For a singleton-sign column and joining word, apply the 12-edge sign test to $-A^S$ at each subset. The next table counts the patterns passing the middle two universally $R_0$ categories for every indicated nonempty choice of divergent rows. Its last column is the weaker guarantee requiring at least three rows to diverge.

| W | 12-edge masks passing all 15 subsets | Residual full words with bounded four-scale remainder | Residual words passing all three- and four-row subsets |
| --- | ---: | ---: | ---: |
| 1 | 4 | 55,395 | 5,796,963 |
| 2 | 4 | 55,395 | 6,315,877 |
| 3 | 4 | 55,395 | 5,346,296 |
| 4 | 6 | 94,329 | 6,346,854 |
| 5 | 4 | 55,395 | 5,346,296 |
| 6 | 2 | 16,461 | 4,776,232 |
| 7 | 3 | 29,802 | 5,098,975 |
| 8 | 2 | 16,461 | 4,325,565 |
| 9 | 9 | 158,856 | 6,927,722 |
| 10 | 6 | 94,329 | 5,700,016 |
| 11 | 4 | 55,395 | 5,150,125 |
| 12 | 4 | 55,395 | 4,719,631 |
| 13 | 4 | 55,395 | 4,699,458 |
| 14 | 4 | 55,395 | 4,503,287 |
| 15 | 2 | 16,461 | 4,580,061 |
| 16 | 2 | 16,461 | 4,149,567 |
| 17 | 2 | 16,461 | 4,129,394 |
| 18 | 2 | 16,461 | 4,149,567 |
| 19 | 2 | 16,461 | 3,719,073 |
| 20 | 3 | 29,802 | 4,472,310 |
| 21 | 2 | 16,461 | 3,698,900 |

The same census driver constructs one histogram of the unclaimed joining words by their 12 physical singleton edges, replaces the bounded rows with the negatives of their printed singleton signs, and sums the corresponding disjoint bins. The 28-dimensional sign word and every within-row ratio of increments stay fixed as the four row factors vary. The remaining bounded set of factors can still contain unsolved tables. [Histogram and all-subset replay](../experiments/FIN4_JOINING_RAY_DEGREE_CENSUS.py)

## Lean boundary

`Math.LinearProgramming.ambientDegree_otherCoordinateSumMinMap_eq_r0Degree` is proved in [R0AmbientDegree.lean](../../MathUE/LinearProgramming/R0AmbientDegree.lean). For a hollow $R_0$ matrix $A$ in any finite dimension and any bounded open neighborhood of zero, it identifies the ambient degree of $x\mapsto\min(x,((\sum_{j\ne i}x_j)(Ax)_i)_i)$ with $\deg(A)$. The proof treats vanishing row sums on axes and uses the ambient homotopy theorem. The module is imported by the production MathUE umbrella. The targeted module build was silent; a direct axiom query for this declaration returned exactly `propext`, `Classical.choice`, and `Quot.sound`.

A formal proof of the game-level theorem still needs the uniform shell expansion of the actual product-payoff residual, its zero-free homotopy on the scaled cube, and transport of the compact inner/outer mismatch to a nonblank physical profile. `ambientDegree_additive` in [AmbientDegreeProperties.lean](../../MathUE/Topology/AmbientDegreeProperties.lean) and `exists_eq_target_of_ambientDegree_ne_zero` in [AmbientDegree.lean](../../MathUE/Topology/AmbientDegree.lean) provide the corresponding abstract degree operations. With at least two active owners the downstream stationary criterion is `isUniformEquilibriumPayoff_of_stationaryEndpointCertificate_contracts` in [EndpointCompiler.lean](../../UniformEquilibrium/Quitting/Stationary/EndpointCompiler.lean); deriving its hypotheses from the physical residual and handling the separate solo cutoff are additional steps. The weighted-row hybrid and the exact word counts are outside the checked declaration.
