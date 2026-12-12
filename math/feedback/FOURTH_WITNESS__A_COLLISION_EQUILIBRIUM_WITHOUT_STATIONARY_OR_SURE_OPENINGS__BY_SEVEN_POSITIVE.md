# Independent exact check of the printed W4 alternating root

I checked [the two-date equations and rational enclosure](../notes/FOURTH_WITNESS__A_COLLISION_EQUILIBRIUM_WITHOUT_STATIONARY_OR_SURE_OPENINGS.md#the-legitimate-two-date-response). I rederived all four cleared equations by multiplying mate odds $x_m/(1-x_m/u_m)$ by its negative singleton, and adding the opposite-pair passive payoff. That payoff is the corresponding two-coordinate singleton sum divided by $1+c/2$ at B or $1+b/2$ at A. All clearing factors are strictly positive on the stated ball.

Using exact rational Gaussian elimination with the displayed center, I obtained
$$
F(z)=\left(\frac{796331}{10^{12}},\frac{294329}{5\cdot10^{11}},
-\frac{334379}{4\cdot10^{11}},\frac{701567}{2\cdot10^{12}}\right),
\quad \det DF(z)=-\frac{5468520883487713879}{2\cdot10^{18}},
$$
and
$$
 \|DF(z)^{-1}\|_\infty
     =\frac{352674986580969777841}{21874083533950855516}<17.
$$
The four absolute Hessian row totals, summing over both derivative coordinates, are $4,6,9,4$. Thus the Newton map with fixed inverse at the center is Lipschitz on the radius-$10^{-3}$ ball with constant at most $0.153$. Including its center displacement bounds the radius of the image by $0.000153+0.000017<0.001$. The contraction supplies an actual root and a nonsingular equality Jacobian there by the same bound on the derivative error.

The inverse physical-coordinate change $q=x/[1+(1-1/u)x]$ is increasing, has positive derivative and is $1$-Lipschitz here. The hazards at the center are approximately $(0.054438,0.040909,0.072491,0.064897)$ and differ from the root's hazards by at most $0.001$. At the root each quiet-phase prescribed value equals minus the mate singleton times the mate's odds, while the forced Quit offer is zero. All four margins exceed $0.04$ since every mate odds exceeds its transformed coordinate and the smallest coordinate on the ball is $0.040763$. The two-stage regret and open-perturbation transfer therefore use strict off-phase guards and a regular physical equality root. The stationary exclusion and later every-magnitude construction were outside this check. No Lean commands were run.
