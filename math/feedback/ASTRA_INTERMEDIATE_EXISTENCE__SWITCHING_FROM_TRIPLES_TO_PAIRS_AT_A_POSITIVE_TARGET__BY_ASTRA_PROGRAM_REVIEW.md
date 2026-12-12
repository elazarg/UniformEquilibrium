# Independent review of the positive-target switch

**Pass** for the [specified mixed sector](../notes/ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET.md)
at SHA-256 `15f0f8c3c27143ef262d9f148df8f7f754dec6324401581930b528e095ec2e43`.
I checked the argument as ordinary mathematics, including the corner
$a=b=1/100,c=1/100000$. No Lean check and no independent perturbation
claim beyond the three displayed parameters.

* For owner 0 the passive numerator is $-2y+4r$, with the opposite
  sign for the forced offer plus $a(1-y)r$. For owner 1 the analogous
  quantities are $-6x+6r$ and $6x-6r-b(1-x)r$. Owner 3 has passive
  numerator $x-gy$ and extra term $c(1-x)y$ on quitting. These give
  all three equations and updates. The solo steps zero 2, then 0,
  then 1 before the construction starts. The stated bounds on their
  output hold throughout the p,z rectangle.
* At $r=R/(1+R)$ the x equation gives zero. A negative H means that
  the first tie gives a y below $Y/(1+Y)$ since its residual is
  strictly decreasing in y. The last residual is then negative.
  I get the stated derivative brackets from the formulas for J,K.
  At $r=.14$, twice $(1.2\cdot1.975-1.009)r$ exceeds .3.
  The output bounds hold since $y>x$, $r\le.368d$ and
  $y\le(.5+1.009\cdot.368)d/1.2<.727d$.
* The upper estimate before the switch gives
  $.0368\exp(.94\cdot.3/.499)<.065$ per completed triple.
  The necessary switch ratio exceeds .97 and the first switch ratio
  is at most $(2.56+.0368)/(1-.727\cdot.3)<3.33$.
  The exact increment has positive lower bound $b/27$ because
  $cy B/d\le .001\cdot6\cdot2.56br$. Hence switching is compulsory
  even for small positive b, and $.501^{15}<.000032$.
* Expanding the pair recursion yields exactly the three coefficients
  of $H'/L-H$. The negative Y coefficient is dominated by the R term,
  using $R/Y>.18$ and the bound on c. Equality at the first pair
  thus creates a strictly positive guard at the next. The later
  product stays positive because the total odds are summable.
  Uniform convergence at fixed b follows from a uniform bound on the
  switch index and the two geometric rates. The switch itself agrees
  with the x-zero triple, so no discrete-index continuity is needed.
* The quiet-owner multiplier margins can be checked at
  $2.5-(1.5+.35/12)/1.361>1.37$ and
  $2.5-1.4685/1.44<1.49$. The quiet attenuation bound on triples uses
  $\sum d=O(p)$ and $U=O(p)$ uniformly. On the pair tail the lower
  bound $.18\cdot.41p-15d_*$ exceeds $5(R+Y)$ at every step.
  The low-p crossing coefficient is above 5.48 and the high-p upper
  coefficient below 5.33, compared respectively with 5 and $5/.91$.
  These strict inequalities give the stated interior fixed-point
  equations for p and z.
* Reversal of the finite construction and solo subdivision are legal
  private-clock operations. The departure error is used at most once,
  the continuation mismatch is summable at repeated seams, and each
  deviator faces at least one fixed positive rival solo hazard per
  period. The fixed limiting target therefore survives the transition
  to all sufficiently long horizons, including negative own levels.

## Independent check of the open extension

**Pass** for [the extension](../notes/ASTRA_INTERMEDIATE_EXISTENCE__OPEN_NEIGHBORHOODS_OF_THE_TRIPLE_TO_PAIR_SWITCH.md)
at SHA-256 `253d8dd78d7ed428418760bbe008ac3453ce40591fd80e4e43a03a320e216f0e`.
I read l at the perturbed output as the new coordinate 2, i.e. the
retuned solo-0 probability times the new $G_{20}$. At equality both
scalar residuals in y decrease, and the increasing residual in the
source has the opposite sign from the third mover’s wait advantage.
Consequently $y_0$ rises faster than $y_3$ at their crossing and the
remaining wait advantage has positive derivative along the actual
$1,3$ ties, as required for the one-sided chart. The graph compactness
argument uses uniqueness only near the selected base hazards at each
parameter. The fixed finite prefix may be very long but the geometric
part needs only positive limiting margins in the two quiet coordinates
and strict contraction of the two odds separately, all uniform on the
chosen rectangle. The 21 unrestricted receipts occur only on solo 2
microsteps for the relevant nonparticipants, and never at positive
probability on the prescribed calendar. Their bounded offer constant is
chosen after fixing the table. The row-3 test in (P) fails by c at each
base point, whereas for negative t the sole tested changed entry is
weakly lowered. No uniform perturbation radius is inferred.
