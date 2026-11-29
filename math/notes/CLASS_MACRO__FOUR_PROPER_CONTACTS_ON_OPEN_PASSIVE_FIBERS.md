# Two distinct physical phases for arbitrary fixed joining rewards

Ordinary mathematics, unreviewed. Fix any invertible four-player native singleton comparison matrix and **all** native participating rewards. A nonempty open set in the full space of passive higher rewards admits an original uniform equilibrium with two distinct physical phases. Every player mixes strictly at both phases. The proof constructs a nonsingular solution in the eight actual hazards. The open set depends on the participating rewards. A separate completion below shows why continuation with all eight equality contacts cannot cover the full passive space even after admitting boundary hazards.

## Physical equations and inverse construction

Center every nonempty coalition payoff by the recipient's own singleton. In particular the native Quit offer at zero rival hazard is zero. For the component of recipient i write Q_i(u) for the forced Quit offer, P_i(u) for the unconditional passive contribution on rival exit, and s_i(u) for the probability all rivals wait. Each uses the product law of the other three coordinates of u. Let G denote the matrix of native singleton comparisons, with zero diagonal. For physical rows u and v set

$$
F_i(u,v)=Q_i(u)-P_i(u)-s_i(u)Q_i(v).
$$

Solve all eight equalities F(u,v)=F(v,u)=0. When u and v are proper and positive, waiting and quitting have equal value at each phase with successor value the other phase's actual Quit offer. Full and owner-deleted survival are geometrically bounded per cycle. Iterating these identities verifies exact terminal equilibrium against arbitrary behavioral replacements and convergence of long finite Cesàro averages uniformly over those replacements. Adding each original singleton level to the native target restores the original fixed payoff since even permanent unilateral refusal faces rival absorption. The terminal interface inspected was `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_tendsto` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean command was run.

Take uniform hazards p and r on the respective dates, with 0<p<r<1. In each passive row choose two of the three rival-pair rewards arbitrarily. The last pair reward and the rival-triple reward have coefficient rows
$$
(p^2(1-p),p^3),\qquad (r^2(1-r),r^3)
$$
in the two passive expectations. Their determinant is p²r²(r−p)>0, so the eight equations uniquely determine these selected rewards. This affine construction alone gives a lower-dimensional slice.

## Nonsingular forward solutions

For uniform hazard z abbreviate the scalar functions in row i by Q_i(z) and P_i(z). Choose a distinguished recipient i whose singleton row sum g is nonzero. Such a row exists because G is invertible. Write j for the slope of Q_i(z) at zero, which may have either sign or vanish. Choose p=t, r=kt, with k>1 fixed for now, and eventually take t sufficiently small and positive. The distinguished row's passive polynomial is cubic in z, has constant zero and linear coefficient g. As t tends to zero the polynomial P_i(tx)/t in x converges coefficientwise to

$$
f(x)=gx+Bx^2+Cx^3,\quad
f(1)=j(1-k),\quad f(k)=j(k-1).
$$

Indeed the calibrated values at 1 and k converge to the displayed expressions by the two contacts and Q_i(z)=jz+O(z²). These two evaluations uniquely determine the remaining two coefficients at every t, with an invertible matrix independent of t. In particular P_i'(t) and P_i'(kt) tend to f'(1) and f'(k).

Consider the derivatives of the distinguished row's two residuals in the two uniform hazard directions, one per phase. The limiting determinant is
$$
(j-f'(1))(j-f'(k))-j^2 .
$$
Terms involving the derivative of rival survival times the other phase's Quit offer vanish since both offers tend to zero. If j=0, then f(x)=gx(1−x)(1−x/k) and the determinant is nonzero. For j nonzero, the two calibration equations give B+C=−jk+O(1) and B+kC=O(1/k) as k goes to infinity. Thus C=j+O(1/k), B=−jk+O(1), f'(1)=−2jk+O(1) and f'(k)=jk²+O(k). The determinant is asymptotic to −2j²k³. Fix a finite k giving a nonzero determinant, then choose t sufficiently small that kt<1 and the actual radial determinant is nonzero.

In each of the other three recipient rows vary its three passive pair rewards by increments of sum zero. This preserves both calibrated values. At a uniform hazard z the derivative of the passive contribution with respect to rival h changes by minus z times the increment for the pair of rivals opposite h. To see this, the two pairs containing h have combined coefficient derivative z(1−z) times the sum of their increments, while the remaining pair has coefficient derivative −z² times its increment. Consequently any prescribed zero-sum gradient row with zero diagonal can be added with multiplier z to the phase's residual. It affects only derivatives in that phase.

For the three nondistinguished recipient rows choose gradients e_i−e_l, with l ranging over those three owners by a fixed-point-free permutation. These three independent rows span the annihilator of the uniform hazard direction. Scale all increments by the same large number L. In each phase the three altered residuals have independent order-L gradients on a fixed complement of its uniform direction, proportional to p or r. Their uniform directional derivatives are unchanged. In coordinates consisting of the six transverse directions followed by the two uniform directions, order the six altered residuals first. The leading coefficient of L⁶ in the eight-dimensional determinant is the product of the two nonsingular transverse determinants and the actual nonzero radial determinant of the distinguished recipient. Choose finite L making the full determinant nonzero. The implicit function theorem on the physical equations now yields an open neighborhood of the entire table in which distinct strictly proper phase hazards persist. In particular the passive slice of that neighborhood has interior for **each preassigned** participating table, including arbitrarily large bonuses or penalties. All rewards in this proof are finite.

## Boundary of the equality system

Fix the same invertible singleton matrix and now choose zero native participating entries. Assign the passive reward of each nonempty rival set S to be the sum of the singleton comparisons on S. For every physical hazard vector, including any face of the closed cube, exact linearity of expectation gives Q(u)=0 and P(u)=Gu. Thus the eight equalities throughout the compactified product of cubes have only u=v=0. Indeed each phase must satisfy Gu=0 or Gv=0. This rules out a covering argument solely by the degree of the eight equality contacts, including attempts that retain all old equalities when one hazard first reaches zero or one. This example belongs to known restricted-participation families. It supplies no counterexample to unrestricted equilibrium existence.

A nonzero physical boundary root reached at an intermediate parameter still has exact Bellman equalities for all its owners. If every player faces some rival hazard per cycle this already gives equilibrium at that intermediate table. The unproved step is to continue toward an *arbitrary target table* after a contact ceases to be an equality, using the full Bellman inequality for the released mover. No global index or absorbing selection for this enlarged system is established here.

At a regular single lower-face crossing one can compute the exact continuation test. Let only x=u_i reach zero as a scalar table parameter varies. Keep six residuals belonging to the other owners, and retain the single equation
$$
F_i(v,u)+s_i(v)F_i(u,v)=0 .
$$
On the released face the phase-u value of i is its actual waiting offer Q_i(u)−F_i(u,v); the displayed equation requires genuine indifference on its opposite, still proper phase. If the Jacobian of these seven equations in the other seven hazards is nonsingular, fit them smoothly and denote the remaining residual F_i(u,v) by d(x,λ). Interior solutions have d=0. The face x=0 requires d≤0. Suppose d_x is strictly negative and the interior solution extends mathematically to x<0 on one side of the crossing. The mean value theorem gives d(0,λ)<0 there, so fixing x=0 gives a physical two-phase equilibrium on the outward side. All owners still face rival absorption. For strictly positive d_x the face inequality is violated on that side; the first crossing alone supplies no such extension. At a single upper-face crossing use the seven unaltered other residuals because the sure player's value is still its Quit offer. The same negative derivative criterion gives the required inequality d(1,λ)>0 when the mathematical root extends to x>1. These tests include actual continuation updates but do not give the sign of the reduced derivative at every crossing.

The positive derivative case contributes zero local degree across the collision. Indeed the reduced scalar Nash map is x mapped to the interval projection of x+d(x,λ). At a proper root its local fixed point index is the sign of −d_x. A strict pure boundary root has index +1, since the map is locally constant on its relative interval. When d_x>0 the feasible interior root and strict boundary root lie on the same parameter side, with indices −1 and +1. They cancel, and there are no local roots on the outward side. Multiplying by a common orientation of the seven regular equations leaves their total zero. For example, inward proper x=a and the boundary x=0 are both solutions for d(x,a)=x−a and small a>0; neither remains near zero for a<0. This calculation concerns the local index of the physical support switch. Any argument forcing an additional absorbing fixed point at the outward table needs independent information about other roots, such as the accumulated degree of the all-blank component.
