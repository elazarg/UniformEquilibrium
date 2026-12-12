# Removing two singular parameters from the calibrated three-price arc

This is a local degree lemma for the limiting rare-quit equations. The [signed single-price path](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md) avoids these degeneracies by a different choice of the three internal prices. Here the input is an invertible $G_C$ with $h=-G_C^{-1}g\gg0$, $g=G_{Co}$ having no zeros, and $\beta=G_{oC}h>0$. Set $s_i=g_i/(h_n h_p)$, $w_i=G_{oi}h_i$ and $A_{ij}=-G_{ij}h_j/g_i$ on the core. At observer triple price $X=-\kappa M^2/\prod h$, write rare core odds as $h_i y_i/M$ and observer odds as $T/M$. The limiting core and observer contacts are
$$
 Ay-T\mathbf1-(y_ny_p)_i=0,\qquad w\cdot y-\kappa y_1y_2y_3=0 .
$$
The core triple $y=t\mathbf1$, $T=t(1-t)$, $\kappa=\beta/t^2$ gives the positive radial arc on $0<t<1$. The local conclusion below concerns compact positive parameter subintervals. It allows a small three-price tilt fixed prior to $\kappa$ and finite-scale perturbations.

The quotient of $A$ by the invariant line of constants has characteristic polynomial $z^2+z+\det A$, since $A\mathbf1=\mathbf1$ and $\operatorname{tr}A=0$. The core derivative with respect to $y,T$ projects to $\bar A+t I$. The observer derivative along the tangent to the radial core arc is $-2\beta$ at its root, so the full four-variable derivative is invertible whenever $t^2-t+\det A\ne0$. In particular $\det A<0$ or $\det A>1/4$ suffices throughout the open arc.

Suppose the two off-diagonal entries in each column of $A$ differ. Then every interior singular point has corank one, including a double root of the quadratic: a scalar quotient at the double root would force $A=-I/2+\mathbf1d^T$ and the diagonal would force all its off-diagonal entries to equal $1/2$. At each singular point the full limiting zero at its fixed $\kappa$ is isolated. To see this write
$$
 A=\begin{pmatrix}0&a&1-a\\ b&0&1-b\\ c&1-c&0\end{pmatrix}.
$$
Any nonconstant core solution has three distinct coordinates by subtraction, using the three unequal incoming-entry conditions. With $r=(y_3-y_2)/(y_1-y_2)$ subtraction gives
$$
 y_1=1-b+(b-c)/r,\qquad y_2=[c+(a-1)r]/(1-r),\qquad y_3=b+(a-b)r .
$$
If the full zero were nonisolated the observer equality would hold identically as a rational identity in $r$, since each $r$ determines the entire nonconstant solution and $T$. The poles at $0,1,\infty$ of the respective coordinates are genuine. Comparing their coefficients gives
$$
 w_1=\kappa bc,\quad w_2=\kappa(1-c)a,\quad
 w_3=\kappa(1-b)(1-a).
$$
The sum yields $\beta/\kappa=1-\det A$, whereas $\beta/\kappa=t^2=t-\det A$ at the singularity, impossible for $t<1$. The radial solution itself is isolated among radial solutions at fixed $\kappa$.

For completeness the price tilt uses only elementary implicit functions. At a singular root let $\ell^T(A+tI)=0$ with $\ell^T\mathbf1=0$. This is also the unique left null direction of the four-contact derivative with zero observer component. Choose three independent equation projections and three invertible transverse variable directions, using the remaining variable $z$ measured relative to the radial root at the *current* $\kappa$. Solve the three projections locally and call the last scalar residual $f(z,\kappa,s)$. At base slopes $f(0,\kappa,s)=0$ throughout this chart. Isolation gives a fixed test $z_*$ arbitrarily close to zero such that $f(z_*,\kappa_*,s)\ne0$. Choose a price variation with $\ell\cdot(\delta s_i h_n h_p/g_i)_i$ of the sign that moves $f(0,\kappa_*,s)$ opposite to its test. The price derivative is this nonzero multiple of $-t^2$ by the left null projection. At two distinct singular parameters the two left covectors have distinct eigenvalues and are independent; the same three-coordinate price variation can prescribe both signs. A double root needs only one sign. On fixed sufficiently small neighborhoods of the respective $\kappa_*$, both the strict test value and the sign of the price derivative at the center persist by continuity. After an arbitrarily small fixed tilt in the chosen direction, $f(0)$ and $f(z_*)$ have opposite signs everywhere in these neighborhoods. Off these neighborhoods the ordinary invertible core/observer derivative gives uniform persistence on the remaining compact set. The strict scalar signs and transverse regularity also survive a further small neighborhood of slopes and uniformly small $C^1$ perturbations of the four equations. No nonzero quadratic Taylor coefficient or isolated parameterized root selection is needed.

The possibility of a singularity is genuine even at a hard matrix if one is required to track the exact calibrated arc. For example `valid_matrix(G,2)` in the [singleton checker](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) passes at
$$
 G=\begin{pmatrix}0&-10&-16&26\\-19&0&4&15\\11&1&0&-9\\-17&5&12&0\end{pmatrix}
$$
in strict W19. Only $o=2$ has a positive $h$ and positive $G_{oC}h$, and $\det A=5/48$. This note proves the limiting compact-arc transfer under its actual incoming-entry hypothesis. It does not assert that a radial arc remains regular or that all transverse coincidences satisfy that hypothesis.
