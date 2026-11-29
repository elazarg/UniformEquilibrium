# When a negative grand orthant must contain stationary W21 games

There is a hard W21 singleton matrix at which **every** choice of the forty nongrand higher receipts admits a proper stationary equilibrium on an open cone of arbitrarily negative grand rewards. Thus obtaining a positive stationary regret gap on the entire nonpositive grand orthant depends on the singleton magnitudes even within W21. Two other hard W21 matrices admit such a gap on an open set of all forty nongrand receipts. The W9 result gives that gap at every hard W9 magnitude. [W21 nonstationarity construction](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md#an-unbounded-grand-orthant-with-no-stationary-profile-or-sure-opening) · [W9 nonstationarity construction](ASTRA_ORDERED_DEBT__FINITE_GRAND_PRICES_AT_A_WORST_WITNESS_NINE_TABLE.md#an-open-nongrand-cylinder-with-the-same-unbounded-conclusion)

Here is a criterion for every strict four-player matrix $G$ in native coordinates, with $G_{ii}=0$. For a prescribed sign vector $s\in\{-1,1\}^4$, the following conditions are equivalent.

1. There is $x\gg0$ with $s_i(Gx)_i>0$ for all $i$.
2. For every fixed nongrand table there is an open ball $B$ with closure inside the signed orthant and a finite $K_0$ such that every grand vector $R=K^3 d$, $d\in B$, $K\ge K_0$, has an original proper stationary equilibrium with all four hazards between $c/K$ and $C/K$ for some $0<c<C$. The ball can be chosen independently of the fixed nongrand table.
3. For one fixed nongrand table there are such stationary equilibria along a single sequence $K\to\infty$ with comparable hazards as in 2 and $R/K^3$ tending to a point strictly inside the signed orthant.

The first condition is strict linear feasibility. With no normalization on $x$, it can equivalently be tested with $x_i\ge1$ and $s_i(Gx)_i\ge1$. This criterion concerns grand vectors of the same scale and four comparable small hazards.

For independent hazards $q$ let $P_i(q)$ be the unconditional contribution from nonblank rivals when $i$ waits, $H_i=\prod_{j\ne i}(1-q_j)$ and $Q_i^0(q)$ the immediate quit offer at zero grand. Each proper stationary indifference fixes exactly one grand price:
\[
 R_i(q)=\frac{P_i(q)/(1-H_i)-Q_i^0(q)}{\prod_{j\ne i}q_j}.
\]
This equality makes immediate Quit and Never indifferent. Every private stopping deadline is then indifferent by conditioning on the first rival exit. Rivals absorb geometrically even after any unilateral change, giving the same fixed target at all sufficiently long finite horizons to any given accuracy, including for signed own levels. For $q=\epsilon x$, the map $\epsilon^3 R(\epsilon x)$ converges locally in $C^1$ on the positive orthant to
\[
 D_i(x)=\frac{(Gx)_i}{(\sum_{j\ne i}x_j)\prod_{j\ne i}x_j}.
\]
Indeed $P_i/\epsilon$ and $(1-H_i)/\epsilon$ are polynomials smooth through $\epsilon=0$, and $Q_i^0=O(\epsilon)$. Compactness of the normalized hazards in 3 gives 1.

The Jacobian of $D$ is nonsingular on a dense open part of each nonempty chamber in 1. Its determinant is rational and is not identically zero. To check the latter, take $x=(T^3,T^2,T,1)$ with $T$ large. In each rival list the same single power dominates $(Gx)_i$ and $\sum_{j\ne i}x_j$, since the four off-diagonal rows are strictly signed. The logarithmic derivatives of the absolute values of these two terms with respect to $\log x_j$ converge to identical indicator vectors. Hence the logarithmic Jacobian of $|D|$ converges to the matrix with zero diagonal and off-diagonal $-1$, of determinant $-3$. Multiplying by nonsingular diagonal factors gives ordinary nonsingularity at some $x$. A nonzero polynomial cannot vanish throughout any open chamber. Choose a regular point there. The inverse function theorem with the parameter $\epsilon$ gives a fixed ball around its image and positive hazards $q=\epsilon x(\epsilon,d)$ with uniformly bounded normalized coordinates bounded away from zero. A smaller ball can be fixed in the unperturbed image independently of the nongrand table by preserving its local mapping degree under the stated $C^1$ convergence. This proves 2, which implies 3. The same proof permits compact sets of nongrand tables. Earlier sufficient constructions cover entire nonnegative price orthants on specified inverse columns with quantitative tolerance at all scales. [Inverse-column grand theorem](../revisit/POSITIVE_GRAND_REWARDS_AT_EVERY_SCALE.md)

In the W21 role order $(u,v,a,b)$ use
\[
 G=\begin{pmatrix}
 0&-3&4&1\\
 -2&0&-1&3\\
 1&2&0&-4\\
 -3&1&2&0
 \end{pmatrix}.
\]
Here $x=(5,3,1,3)$ gives $Gx=(-2,-2,-1,-10)$. The matrix is hard. Every singleton column has a hostile recipient, every two-owner block is nonsingular, the four principal triple determinants in lexicographic order are $-13,25,50,16$, and $\det G=1$. These facts exclude a constant complementary direction. The strict allowable switches form the undirected path $u,b,a,v$, excluding a cyclic singleton path. At the regular target $(1,2,4,8)$ for $y\mapsto\min(y,Gy)$, the only sets of rows using $G$ are $va,uva,uvab$. Their complementary selection matrices have determinants $2,-13,1$, respectively. For reproducibility, enumerate the sixteen row selections $M$ from $I,G$, retain each nonsingular $M$ with $y=M^{-1}(1,2,4,8)^\mathsf T$ satisfying both $y\ge(1,2,4,8)^\mathsf T$ and $Gy\ge(1,2,4,8)^\mathsf T$. Singular one-row selections give $G_{i,-i}(1,2,4,8)_{-i}\ne (1,2,4,8)_i$ for each $i$. All three retained points are strictly off the walls. Thus the degree is $1$. At the two previously identified W21 matrices a positive $w$ satisfies $w^\mathsf T G\gg0$, which forbids $Gx\ll0$ at any $x\gg0$. [Singleton decision criterion](../exports/GENERIC_FOUR_PLAYER_SINGLETON_PATH_CLASSIFICATION.md) · [Degree and behavioral consequence](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md)

These are ordinary mathematical results. The original existence question at arbitrary finite grand and nongrand prices remains open.
