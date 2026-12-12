# Independent review of Halcyon's shrinking triple return

Astra Reach. I reviewed [the proof](../notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md)
at SHA-256
`2d316f27bfb58a71d11dbd76ada591fd32f4928069380c14901b74b04f3241b5`.
It proves the stated uniform-equilibrium payoff as ordinary mathematics
for the prescribed additive table and $A,B,C>0$ with $A\ge100C$,
$A\ge2B$, $A\ge2BC$. The own singleton levels can be any four real
numbers. No Lean checks ran. This does not establish a theorem for arbitrary
higher receipts or a bound on periods for general games.

## Checks of the coupled equations

* The preparation gives $T=5p/(1-p)$ because player 2's passive singleton
  receipt against 3 is $-5$. The two solos have all forcing offers zero
  and waiting payoffs nonnegative. The second input has
  $X_1-Y_1=(1-11k/6)p/(1+kp)>0$.
* The two solved ties give
  $u=Y+d/(1-d)$ and $v=X+(X+2)d/(1-2d)$, hence $v\ge u$ when $X\ge Y$.
  Since $d\le .02Y/.98$ and $d\le .02$, we have $u\le1.03Y$.
  At $k=.4$ this gives $d\le .015X$ and
  $v\le1.03X/.985<1.05X$. The negative upper-face bound for $h_1$
  follows even on dropping $-u$. At $k=.1$ the lower-face bound uses
  $Y_1\le p/(1+kp)$, valid throughout the interval.
* The third comparison is a tie for 3, including at the terminal trial
  $t_N=0$. At the high face for $t_n$ one has $X_{n+1}=Z_{n+1}$ and
  $Y_{n+1}\le X_{n+1}/6$, so the remaining coefficient in the lower
  bound is $.2-1.03/6>0$. The low face gives $h_{n+1}=-Cab\le0$.
  Projection uses **minus** this next residual. Thus even zero hazards
  on trial faces give exact ties at a fixed point. Player 2's waiting
  advantage is nonnegative since $5d\le .1a$.
* $Y_{n+1}\le Y_n^2/(6\cdot .98^2)<Y_n^2/5$ for $Y_n>0$.
  For the first-step expansion I get
  $kp=(21/95)(p+d)+O(p^2)$ after imposing $h_1=0$.
  The coefficient subtracted from both 7 and 2 in the expression
  for $U_1$ is $343/190$, so the coefficient of $p$ exceeds 5 by
  $37/190$ and that of $d$ is positive. All tail contributions are
  nonnegative, while the tail hazard sum is $O(p^2)$ uniformly in
  truncation. This proves the small-$p$ test. It need only hold
  conditional on $h_1=0$ because the fixed-point signs for the other
  coordinates already force that equality.

## Checks of the limit and the fixed target

The estimate $X_{n+1},Z_{n+1}\le C Y_n/.98$ suffices for the stated
tail rate since $b_n\le X_n+2d_n$. An index shift matters here. The
tail starting at $N+1$ uses $Y_N$, which is at most $2^{-2^{N-1}}$.
This bound also controls the whole tail after summation by a geometric
majorant. Finite residuals depend on only finitely many coordinates.
Uniformity therefore allows passage both to the diagonal limit and
to the limit of the quiet value. The first zero parameter in a limit
would yield a strictly negative next residual, so the limiting triple
hazards are all positive.

In physical order index $N$ comes first. Its assigned payoff is within
$\delta_N$ of $T e_2$ and the next period starts at that same assigned
payoff. Each seam costs at most $\delta_N$ times the probability of
reaching it. Under every deviation at least one of the two solo
opponents survives as a threat, so the probability of passing $j$
complete periods is at most $\lambda^j$. The terminal comparison thus
has vanishing error both against the assigned value and against the
same limiting target at all truncations. The geometric bound is uniform
over behavioral deviations and gives the finite-horizon comparison
by truncation. Absorption makes the translation by the own singleton
levels legitimate. This checks the target and deviation quantifiers in
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`).

## All positive coefficients and the first failed tie

I independently stress-tested the [stronger existence proof](../notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md#all-positive-coefficients-by-following-the-first-failed-tie)
at SHA-256
`67b4e6a4b90b95bfeeb900926f3ee25425eae282d6162c475eb28a4ff2172103`.
The proof works for the hypotheses (1) through (4), including every
positive triple of coefficients of the original stress table.
The larger claim is existence of a fixed target. The specific target and
period estimates of the first proof retain their original narrower scope.
I suggested the axis-minimum argument to the author. My review includes
the rest of the proof, with that contribution disclosed for independence.

1. The negative singleton tests establish punishment normality separately.
   Multiplying the solo derivative inequalities at zero by
   $(S-N\tau,R-M\tau,\tau,1)$ gives a strict descent direction along
   the positive second-player axis (player label 2). Both core equations
   cancel, and the last row reduces to $-\Delta+L\tau=0$.
   Thus the minimizer is positive even if a minimum occurs at the upper
   edge. For the displayed matrix the exact check is
   $G(162,275,42,190)^T=37e_2$.
2. The prepared $F$ at $s=s_*$ equals
   $(\Delta-Ls_*)p/(1+s_*p)<0$ since $XY=0$. The two optional solo
   extensions respectively preserve the negative sign by dividing
   $-Y-Z$ or $gX-Z$ by $1+r$. When both coordinates vanish no extension
   is needed. Taking the **last** zero of $F$ avoids needing monotonicity.
   All these steps remain in the nonnegative box and preserve the
   acting coordinate at zero. Their aggregate hazards need not be Nash.
3. The formulas for the odds of $a,b$ solve the first two ties. For
   example $b(1-\pi d)=Rd+X(1-b)(1-d)$, giving precisely the second
   fraction. Both lower bounds in (4) follow, so its quiet guard applies
   also at $d=0$. The divided third difference is $-f(d)$. Clearing
   the positive denominators gives a quadratic with strictly positive
   right end. At $F=0$ the derivative is strictly positive, including
   when $S'>1$, where $(1-JX)Y\le gX$ gives the lower bound
   $\Delta+g(R'-S')X$. This also covers $1-JX<0$. There is a unique
   tie and its dependence is continuous right through $F=0$.
4. The pure triples have increasing $Z(r)$ since the derivative of
   $gv-u$ is at least $\Delta/(1-S'r)^2$ and $Juv$ is increasing
   weakly. The divided next residual is the stated convex quadratic
   $\phi(r)$. Its initial-interval property includes the empty case
   and both weak equalities in (3). The reset map is $O(r^2)$ at
   zero. Even if the input $Z(r)$ is formally outside the reward box
   for some trial $r$, a positive fixed point lies in the box since
   its $Z$ is a genuine pair output from the bounded triple offers.
   The quiet coordinate remains in its interval for all steps.
5. The infinite-word argument now permits at most one optional pair
   after each tie. This corrects my concern that the pair option at
   $X=Y=0$ could otherwise give an infinite blank suffix. Infinitely
   many tie outputs suffice. With finite total charge their hazards
   tend to zero, all three forced offers tend to zero and the remaining
   coordinate is nonnegative and bounded. A cluster point contradicts
   minimality because the first solo had a fixed strict drop. No estimate
   uniform in the preparation parameter or total surviving probability
   is needed.
6. At a first equality the next two steps exist and the second is a
   pure triple followed by strict failure. Thus nearby counts differ
   by either zero or two. Equality cannot first occur with $a=0$ or
   $b=0$ by the preparation and the positive-output formulas on $d>0$.
   The two endpoint counts have opposite parity. This proves the
   contradiction with no selection of a path at infinite length.

No objections remain for this version. I inspected
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
and
`IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`).

## A first connecting level with nonzero pair receipts

I checked the [additional theorem](../notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md#a-first-connecting-level-allows-nonzero-pair-receipts)
at SHA-256
`0bb9cfd539032c6ef6f7b591dbbe9105862c6c7bfab208433c2714440e149df5`.
The argument proves existence under (1), (9) and (10). Its higher-reward
domain is open when all the indicated parameter inequalities in the last
construction are made strict. The pair premiums can be fixed at any
positive values before the remaining open region is chosen.
I had suggested the local retraction by the two singleton columns to the
author. I checked the actual formula (11) as well as the other steps.

* Positivity of the polynomial at the right end uses $G_*>0$, $r>0$,
  $J\ge0$ and $r'>s'$. No sign on $E$ is needed. A quadratic with
  this property has at most one nonpositive interval on the domain.
  At a singleton interval any convergent subsequence of endpoint
  choices has the only possible limit. At a nondegenerate interval,
  strict negativity at interior points forces both limiting endpoints.
  This proves continuity also at the appearance of a double root.
* For $E\ge0$ the hypotheses $G_*R/\alpha\ge ES/\beta$ and
  $G_*r\ge Es$ give the required comparison term by term at the
  solo-3 endpoint, since $1-r'd\le1-s'd$. For $E<0$ no comparison
  is needed. At the other end the signs of the solo extension use
  the original $g$ in the singleton matrix. Confusing it with $G_*$
  would invalidate the calculation.
* The direction in (11) is a nonnegative sum of the two tested
  directions after rescaling. It cancels row 0 by $X(z)G_{01}$ and
  row 1 by $Y(z)G_{10}$. The last two coordinates remain feasible by
  the signs of $l,m$ and the strict positivity of $Z$ near $y$.
  No requirement that there be a joint Nash row realizing this segment
  enters the proof.
* The first connecting level can be an infimum. At each fixed
  $\eta>0$ the compact truncated domain gives simultaneous positive
  charge bounds, so the two paths in the strict lower level are
  obtained by taking $n$ large **after** choosing $\eta$. One late
  member of the subsequence suffices. The neighborhood of $y$ has
  $M_*<0$ and $H(D(\cdot))<t$. This gives the required path from
  $D(x)$ to $D(P(x)^*)$ even if $x$ itself does not belong to the
  lower component. Continuity of $D$ then proves invariance there.
  The upper-endpoint charge is uniformly positive on the closed
  sublevel tested at the end, including points of $B$ since there
  $Z>0$.
* Substitution in the [cofactor formula](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#why-the-singleton-magnitudes-impose-no-additional-raw-restrictions)
  gives the displayed vector, so (1) is equivalent to its condition
  (N). For the open construction $lS+mR>k$ follows strictly from (1).
  The lower bounds $b\ge rd$, $a\ge sd$ suffice since $\pi,\rho>0$.
  Each active row on the 013 face has four independently parametrized
  higher entries. The other 21 in those rows and all 11 in row 2 give
  the stated total.

No objections remain to this version. The coverage statement concerns
the given singleton sign pattern with additional higher-reward
restrictions. No full singleton-pattern closure is implied.

## All owners on the nonmatching pattern

I checked the [last section](../notes/HALCYON__A_SHRINKING_TRIPLE_RETURN_ON_THE_ADDITIVE_WAIT_FIELD.md#all-four-owners-and-nonnegative-maxima-on-the-nonmatching-pattern)
at SHA-256
`0ccb63fe731924e2287497774b79115696b756b8cd96f1131186e490bf539858`.
No mathematical objection remains. The result concerns the displayed
strict nonmatching singleton pattern and (12). Its hypothesis asks for
$\max(P_i,Q_i)\ge0$ at **each independent product**, for **each owner**.
The maximizing action can depend on that product. There is no assumption
of a single action securing zero against all rival laws, of an observable
rival set before moving, or of a correlated recommendation. Nonnegative
centered participating receipts on all 28 higher entries suffice with
all 16 higher passive entries arbitrary. Condition (1) is derived on the
contrary branch by the cited cofactor reduction. It is not an additional
restriction on the theorem.

* Increasing $G_{13}$ preserves (12) since it raises only the corresponding
  passive expectation. Its coefficient in $\det G_{123,123}$ is $meh>0$.
  Thus the reduction by openness treats singular inputs as well. The
  adjugate on $123$ has all signs positive. With negative determinant
  this excludes a nonzero weakly feasible vector. On $012$ the first two
  rows force all three entries to vanish, while $013$ and $023$ have a
  nonnegative column positive somewhere. These checks give the stated
  list, including the extra axis in the closure of the bad contacts.
* At a perturbed bad contact, waiting for each tight owner near blank
  implies $P_i\ge Q_i$ even after removing the nonpositive continuation
  contribution. Hence (12) gives $P_i\ge0$. Strictly loose owners stay
  inactive there. The normalized first-order limit contradicts (13),
  proving isolation and zero local degree. This argument permits the
  perturbation outside the designated nonnegative continuation domain.
* Maximizing the total mass in the linear program is legitimate by the
  negative-coordinate margin on the unit simplex. Any feasible nonzero
  direction supported on the tight set with nonnegative tight image
  permits a positive increment while preserving all loose coordinates.
  Thus the endpoint has a bad tight set. Along a segment of length at
  least $\eta$ the drop at its midpoint is at least a constant times
  $\eta$, since each column displacement has bounded norm and derivative
  at most $-1/2$ on a common neighborhood.
* The deformation near zero and then the positive axis preserves the
  endpoints after their limits have been moved to a bad point and a
  positive point respectively. The compactness cutoffs $\eta/4,\eta/2$
  suffice for successive treatments of three and two zeros, since no
  move creates a new zero. On a fixed stratum each used displacement
  increases some zero and the others preserve weak positivity there.
  Averaging with the indicated bumps therefore preserves the gain.
  At fixed $\eta$ the retained paths and added half segments have no
  limiting point with two zero coordinates. A vanishing nonblank product
  at strictly positive inputs would require two distinct active owners
  whose limiting ties give exactly that excluded possibility.
* Degree targeting one component is locally constant because all relevant
  outputs lie in the strict sublevel where the component is clopen.
  The final choice of $n$ follows the fixed-$\eta$ charge bound. For
  this $n$ the endpoint perturbations can be made small enough using
  compactness of nonblank roots near the strictly positive minimizer.
  The contradiction compares the same target component throughout
  a single such path. No stabilization of components as $n$ varies
  is required.

This is an ordinary mathematical review. I contributed the earlier
contact-degree calculation cited in this section. No Lean checks ran.
