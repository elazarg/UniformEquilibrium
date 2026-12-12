# A collision equilibrium with no stationary approximation or sure opening on W4

At the following original W4 table, alternate joint opportunities for pairs 01 and 23. This produces an exact terminal behavioral equilibrium and a fixed ordinary uniform target. The same game has a positive stationary-regret gap, no first-date equilibrium with a sure owner even with arbitrary refusal continuation, and a collision floor on one physical date for every sufficiently accurate terminal profile. All three exclusions and the positive result persist in an open neighborhood of the full table.

Use printed W4
$$
 G=\begin{pmatrix}0&-1&-2&3\\-2&0&-1&3\\-1&3&0&-1\\3&-2&-1&0\end{pmatrix},\quad
 u=(1,2,2,1).
$$
All original own singleton levels are one. Set every native participating receipt to zero. For i's passive native receipt on each nonempty rival set T put
$$
 P_i(T)=\left(\prod_{j\in T}u_j^{-1}\right)\sum_{j\in T}G_{ij}u_j.
$$
On the empty set use zero in the single-date polynomials. Add the own singleton levels on all finite exits only. This fully specifies the 60 original entries, preserves the prescribed singleton matrix, and gives an original payoff of zero on perpetual survival.

## Exact exclusion on the full stationary cube

For stationary quitting hazards q set
$$
 x_j=q_j/(1-q_j+q_j/u_j).
$$
This is an increasing bijection [0,1]→[0,uⱼ]. The unconditioned native passive payoff in row i, evaluated by product expectation, is the positive factor ∏_{j≠i}(1−qⱼ+qⱼ/uⱼ) times (Gx)ᵢ. This follows by expanding each nonempty coalition and collecting its separate singleton summands. Forced Quit always pays zero. Thus stationary obedience requires (Gx)ᵢ=0 when 0<xᵢ<uᵢ, (Gx)ᵢ≥0 at zero, and (Gx)ᵢ≤0 at uᵢ. If every coordinate is strictly below uᵢ, homogeneous complementarity and the hard W4 R₀ condition exclude nonblank.

For transparency the full remaining finite elimination is given below. For each nonempty upper set U fix x_U=u_U. For each subset S of the remaining players impose x=0 off U∪S and G_SS x_S=−G_SU u_U. The table lists all cases with 0<x_S<u_S, recording for each S a row whose required boundary sign fails. An empty S always passes the interior test. All two- and three-coordinate active matrices here are nonsingular. For |S|=1 its constant opposing upper sum is nonzero in every case, so none is omitted by inversion. Everything in the table uses integer linear equations on at most three unknowns.

| U | Feasible S, followed by a violating row |
|---|---|
| 0 | ∅ → 1; 13 → 0 |
| 1 | ∅ → 0 |
| 2 | ∅ → 0 |
| 3 | ∅ → 2; 012 → 3 |
| 01 | ∅ → 3 |
| 02 | ∅ → 1 |
| 03 | ∅ → 0; 12 → 0 |
| 12 | ∅ → 2 |
| 13 | ∅ → 1 |
| 23 | ∅ → 0 |
| 012 | ∅ → 2 |
| 013 | ∅ → 0 |
| 023 | ∅ → 3 |
| 123 | ∅ → 1 |
| 0123 | ∅ → 2 |

There is a strictly positive original terminal regret floor over stationary profiles. At a nonblank limiting hazard, every player with at least one positive rival hazard has continuous original stationary, immediate and Never offers, since these exits absorb geometrically. If only one player moves in the limit, all the other players still have a positive rival hazard and the mover's native stationary residual is identically zero at that point. Thus stationary regret approaching zero would require the excluded comparison signs at every nonblank limit. All-wait itself loses one to an immediate solo Quit. If instead nonzero hazards tend to blank, normalize by their sum and take a limit y in the simplex. The centered honest expected payoff tends to (Gy)ᵢ. Each original owner can quit immediately and collect its full own level; this requires Gy≥0. For yᵢ<1, waiting forever against its positive rivals yields limiting centered offer (Gy)ᵢ/(1−yᵢ). Thus positive yᵢ<1 forces (Gy)ᵢ=0; if yᵢ=1 then (Gy)ᵢ=0 by the zero diagonal. This again violates R₀. For singleton-only approximants with yᵢ<1 the positive rival absorption used here holds eventually. This proof of a stationary gap uses the positive original levels at blank.

At a true sure opening everyone facing a sure rival has the ordinary one-date best replies. If there is exactly one sure owner i, waiting once and quitting on the next blank guarantees it at least the original level plus the unconditional native passive payoff on that first date. Its prescribed sure action pays just its original level. Hence its native passive payoff must be nonpositive, precisely its missing stationary upper guard. If two or more are sure every row already has a sure rival. Thus any sure opening would give the forbidden stationary comparison point, irrespective of the chosen off-path continuation.

Finally each of the three strictly negative singleton receipts in column 2 has Jₖ₂=0>Gₖ₂. All singleton intervals fail because each column has a hostile observer and all joining offers are zero. The necessary J₁₀≤G₁₀ for a subdivided 013 triangle also fails strictly. The [W4 mass-interval theorem](FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS.md) gives the asserted one-date collision floor for arbitrary behavioral profiles at sufficiently small regret.

## The legitimate two-date response

At date A only 0 and 1 mix; at B only 2 and 3 mix. Repeat both dates. For a player whose active phase is A write m for its mate. Its active-phase native assigned value must be zero, since Quit always pays zero. At B its prescribed waiting value is the unconditioned Pᵢ(B) because the next A value is zero. Thus its sole equation is qₘGᵢₘ+(1−qₘ)Pᵢ(B)=0. The same holds on exchanging the phases. All four mate singleton comparisons are strictly negative. Therefore a proper root of these four equations makes the off-phase value strictly positive and protects every quiet deadline. Iteration of the one-date guards gives exact terminal obedience against every unilateral deadline or private mixture. Every deletion has geometric absorption, so the original shifts are exact and the fixed profile works in all sufficiently long finite averages at its prescribed original target.

In the x-coordinates above write (a,b,c,d)=(x₀,x₁,x₂,x₃). A player's quitting odds are xⱼ/(1−xⱼ/uⱼ). The two-rival passive factors are 1/(1+c/2) at B and 1/(1+b/2) at A. Clearing positive denominators in the four equations gives
$$
 F(a,b,c,d)=\begin{pmatrix}
 b+2c-3d-bc/2+3bd/2\\
 2a+c-3d+3ad\\
 d+a-3b-ad+7bd/2\\
 c-3a+2b+3ac/2-bc/2
 \end{pmatrix}=0.
$$
Use the rational center z=(54438,41763,75217,64897)/10⁶ and the closed sup-norm ball of radius 1/1000. Its coordinates lie strictly between zero and their physical caps. With A=DF(z)⁻¹, direct rational substitution gives
$$
 \|F(z)\|_\infty<10^{-6},\qquad -2.74<\det DF(z)<-2.73,\qquad
 \|A\|_\infty<17 .
$$
For replication the four Jacobian rows are
$$
 (0,1-c/2+3d/2,2-b/2,-3+3b/2),\quad
 (2+3d,0,1,-3+3a),\quad
 (1-d,-3+7d/2,0,1-a+7b/2),\quad
 (-3+3c/2,2-c/2,1+3a/2-b/2,0).
$$
The sum of absolute second derivatives in each scalar equation is at most nine. On the ball, z'↦z'−AF(z') is therefore Lipschitz with constant at most 17·9/1000<0.154. Its displacement of the center is less than 17/10⁶. It maps the ball strictly into itself and is a contraction. This proves existence of the required physical root, and the same derivative bound ensures DF is invertible there. A general-purpose Lean root checker is exists_zero_in_closedBall_of_evalDualDyadic_absRowSum ([PolynomialKrawczyk.lean](../../MathUE/Interval/PolynomialKrawczyk.lean)); the present witness and calculation are ordinary mathematics and were not checked by Lean.

For a nearby general table on the same pair schedule, let Pᵢᴬ,Hᵢᴬ,Qᵢᴬ denote the passive unconditioned reward, rival survival and forced active Quit offer, and similarly at B. The four equations a periodic certificate must actually consume are, for each i assigned to phase A,
$$
 P_i^A+H_i^A P_i^B-(1-H_i^A H_i^B)Q_i^A=0,\qquad
 P_i^B+H_i^B Q_i^A\ge Q_i^B ,
$$
with A,B exchanged for the other pair. The inequality is strict in the constructed table. These are smooth in the actual receipts and four hazards; clearing denominators and the coordinate bijections above preserve the nonsingularity of their four equality derivatives. The implicit function theorem therefore gives proper stationary-per-phase hazards and strict quiet guards on an open neighborhood in all sixty original receipts. This is a finite input-output criterion for the ordinary periodic consumer, such as isUniformEquilibriumPayoff_of_punishmentAdmissibleCycle ([CompletedCycle.lean](../../UniformEquilibrium/Quitting/Punishment/CompletedCycle.lean)); no general producer for arbitrary W4 receipts follows.

The other features persist as well. For the stationary gap, original payoffs and every best-response cap are Lipschitz in the uniform norm on finite receipts, uniformly over all profiles, so decreasing the gap by twice the perturbation preserves a positive floor. For a sure opening in converging perturbations, extract a limiting product head and a common sure owner. Whenever that owner alone may face rival survival, its refusal followed by immediate Quit still guarantees the base original level plus its passive first-date reward up to an error tending uniformly to zero, because all original native participation receipts are zero. Other owners face a sure rival. The limit would therefore pass the stationary face tests excluded above. The strict J and singleton violations, as well as the printed hard W4 branch conditions, hold on a sufficiently small neighborhood; equivalently the collision-free gap e+C itself is uniformly stable under bounded reward perturbations. Thus this separation is not confined to a payoff coincidence.

## The three exclusions and a constructive equilibrium at every hard W4 magnitude

Use the positive lettering in [the W4 triangle calculation](FOURTH_WITNESS__THE_ZERO_COLLISION_TRIANGLE_AT_ORIGINAL_RECEIPTS.md). We first give a two-date equilibrium at zero centered higher receipts for **every** such G. This alone does not exclude stationarity; the subsequent choice of passive receipts does.

Write the two vectors of quitting odds as z_A=(o₀,o₁) and z_B=(o₂,o₃), and D_A=(1+o₀)(1+o₁), D_B=(1+o₂)(1+o₃). Since a pair's joint exit now pays its outsider zero, its unconditional passive payment at an off-phase is the linear singleton sum in the opposing odds divided by the corresponding D. Thus the four equations for proper mixers are
$$
 D_B z_A=A z_B,\qquad D_A z_B=B z_A,\qquad
 A=\begin{pmatrix}-e/d&f/d\\-b/a&c/a\end{pmatrix},\quad
 B=\begin{pmatrix}j/l&-k/l\\-g/i&h/i\end{pmatrix}.
$$
The entries of A and B may have either sign. The hard matrix does supply positive columns of G⁻¹ at 2 and 3. To extract their consequence, for any vector v group its 01 and 23 coordinates as v_A,v_B. The two components of Av_B−v_A are the row-1 singleton sum divided by d and the row-0 sum divided by a. The two components of Bv_A−v_B are row 3 divided by l and row 2 divided by i. At either positive inverse column v the first vector vanishes, and the second is a positive multiple of one of the two coordinate vectors, different at the two columns. Hence N=BA−I has inverse with both columns strictly positive, and AN⁻¹ has both columns strictly positive as well, by v_A=Av_B. In particular N is invertible since its image contains both coordinate axes.

By Perron's theorem for strictly positive two-by-two matrices, N⁻¹ has a positive vector v for a positive simple eigenvalue r. Thus BA v=Λv with Λ=1+1/r>1, this eigenvalue is simple, and Av=(AN⁻¹v)/r is strictly positive. Put z_B=t v and z_A=tAv/D_B. It remains to solve D_A D_B=Λ. The left side is
$$
 D_B+t\sum(Av)_i+t^2(Av)_0(Av)_1/D_B.
$$
It increases strictly from one to infinity as t increases from zero, because D_B=1+tΣv+t²v₂v₃ and 2D_B−tD_B'=2+tΣv>0. This gives unique positive t. At this root the equality Jacobian in all four odds is nonsingular: eliminating z_A using D_B>0 leaves (BA−D_A D_B I)z_B=0. Along the radial eigenvector the derivative has nonzero radial component from the strictly increasing scalar function, while on the quotient by that eigenline the induced derivative is BA−ΛI and is invertible by simplicity. The correction due to differentiating D_A D_B takes values in the eigenline. All four off-phase values are strictly positive since each matched singleton is strictly negative and its mate odds are positive.

Consequently the alternating-pair equalities have a proper local solution on an open neighborhood of zero in just **eight** centered higher entries, the four matched joining receipts and the four passive receipts received from the opposite pair. Only these eight occur in the cyclic equality polynomials above, even for nonzero entries. For each such input, impose the four quiet comparisons at this root. Each is a single affine upper bound in the row's other two crossed joining receipts and its participating triple against the opposite pair. These four row tests hold strictly at zero. The other twenty-four higher receipts can be independently arbitrary at their original values, since a single deviator never encounters the corresponding coalition in that row under this calendar. The fixed-target argument is the same geometric deletion argument given above. The separate supportwise-low theorem also supplies existence at zero participation; the explicit chronological profile here and the open perturbation with positive grand receipts do not use product lowness. [Supportwise-low criterion](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md)

To construct an actual table with **all three exclusions**, choose a box for the same capped linear system at any hard W4 magnitude. First set u₀=1, u₃=r, and let u₁=u₂=L grow. Define t=d/f, v=j/k and
$$
 C=j-kg/h+ld/e,\qquad D=-ki/h-lf/e,\qquad r_3=C/(-D).
$$
One has C+Dt=j−k(g+it)/h>0 by E>0, so r₃>t. Choose any t<r<r₃. For every sufficiently large L there is no nonblank capped linear comparison solution.

To prove this, first an escaping sequence as L→∞ is impossible. If either leaf coordinate 1 or 2 is unbounded along a subsequence then both core residuals are strictly negative since the mate coordinates are bounded and all four core-to-leaf coefficients are negative. Both cores must be capped. An unbounded coordinate 1 forces row 2 strictly positive, hence x₂=0, but then row 1 equals fr−d>0, impossible. An unbounded coordinate 2 would force coordinate 1 to its cap L and thus again be impossible. On any bounded candidate sequence the two leaves are strictly below their caps eventually. We show directly there is no nonblank root with uncapped upper faces on the two leaves (so no passage to a potentially vanishing limit is involved).

Write F=Gx. A nonblank solution must have x₃>0: if x₃=0 then F₁≥0 forces x₀=x₂=0, and F₀ at zero forces x₁=0. Then F₂≥0 forces x₁≥(g x₀+i x₃)/h>0, and row 1 binds, so x₃=t x₀+(e/f)x₂. If x₂=0, x₀>0 and x₃=t x₀<r, so row 3 binds giving x₁=v x₀. Row 0 now has strictly positive residual (ct−av)x₀ at its positive coordinate, impossible.

If x₂>0 both leaf rows bind, giving x₁=(g x₀+i x₃)/h and x₂=(f x₃−d x₀)/e. In these expressions F₃=C x₀+D x₃; F₀ is also linear in (x₀,x₃). At x₀=1, x₃=t, F₀ is ct−a(g+it)/h>ct−av>0. At x₃=r₃>t the substituted vector has four strictly positive entries and F₁=F₂=F₃=0. Since G⁻¹e₀ is strictly negative, F₀ must be strictly negative. Therefore F₀ strictly decreases in x₃ at fixed x₀ and its zero ratio r₀ lies strictly between t and r₃. If x₀=0, F₀<0 at that quiet coordinate. If 0<x₀<1, its equality forces x₃/x₀=r₀, putting F₃>0 at the positive coordinate 3. If x₀=1, x₃≤r<r₃ also gives F₃>0. This exhausts the uncapped-leaf case and proves the box claim.

Multiplying every box cap by a common K>0 does not change absence of nonblank solutions, by homogeneity. Take the original reward formula Pᵢ(T) at these rescaled caps, all native participating receipts remaining zero. Each nonsingleton passive receipt scales by K raised to 1−|T|, hence tends to zero. For all sufficiently large finite K the regular Perron solution therefore continues to a true proper period-two equilibrium with strict quiet guards. Yet the same table's full stationary comparison is exactly the obstruction on the rescaled box. There is no stationary approximation at positive own levels, no sure opening even with refusal punishments, and every sufficiently accurate original profile must use material simultaneous quitting by the triangle theorem (all twelve J are zero versus the required negative J₁₀). Choose any positive own levels for the simultaneous three exclusions; the periodic existence itself works at every signed level. The local-gap and implicit-function arguments give open neighborhoods of these examples at **each** such magnitude. In particular all four native grand participation receipts may be perturbed slightly positive together without affecting the two-date certificate at all, while the three exclusions persist. This removes the simple all-support product-low explanation: at an interior product all four forced offers can now be strictly positive. It does not rule out every other existence theorem.

## Arbitrary matched joining receipts

Fix the four matched joining receipts at any finite real numbers and keep the same hard singleton matrix. There is a nonempty open set in the four opposite-pair passive receipts admitting a regular paired solution. Each of the subsequent four quiet tests can be made strict by choosing its own participating triple low enough even with all eight cross-pair joining receipts prescribed arbitrarily. The remaining 24 higher receipts are free.

Take the positive v, Av and simple eigenvalue Λ from above. Choose s>0 so that (2−1/s)(2−sΛ)≠1, possible since the product is nonconstant. Set w_A=sAv and w_B=v, and choose positive odds z=t w for small t>0. For each row choose the passive receipt at the opposite pair to solve its proper equality. Its coefficient is positive since both opposing odds are positive. To check regularity, put the active row in the order of its matched mate coordinate m, and put d_m=−G_im>0. Denote the two off-phase coordinates by k,l. On multiplying the equality by positive denominators one equivalent form is
$$
 G_{ik}z_k+G_{il}z_l+P_i z_kz_l
 -D_B z_m(J_{im}+d_m)+J_{im}z_m/(1+z_m)=0,
$$
where B denotes the opposing phase for that row. Indeed its off-phase passive value equals the mate odds times (J+d_m) less the mate probability times J times the off-phase survival. At the designed root, with c_n=G_in w_n/(d_m w_m) for n=k,l, this gives P_i t w_kw_l/(d_m w_m)→1−c_k−c_l. Take derivatives with respect to log odds holding the designed receipts fixed, then divide each row by t d_m w_m. Its mate derivative tends to −1, and its off-phase derivatives tend to (c_k,c_l)+(1−c_k−c_l)(1,1). All terms involving the fixed J cancel to first order.

Thus the limiting Jacobian has diagonal blocks −I. Its cross blocks preserve the common-coordinate line and act there by 2−1/s and 2−sΛ because the c-row sums of the respective blocks equal 1/s and sΛ. On the quotient by this line the rank-one corrections disappear (their coefficients are constant across the two rows of each block). The resulting two cross blocks are the induced maps of diag(w_A)⁻¹ A diag(w_B) and diag(w_B)⁻¹ B diag(w_A). Their product is conjugate before passage to the quotient to BA, whose eigenvalue on the common line is Λ. Its other eigenvalue differs from 1 by invertibility of BA−I. Hence the product of the actual limiting cross blocks has neither eigenvalue equal to 1. The four-row derivative is invertible for sufficiently small positive t. The implicit function theorem gives the asserted open neighborhood in the four passive receipts. The four remaining strict quiet tests follow by lowering four distinct triple entries whose coefficients are positive under a proper opposite pair. This construction works for all twelve singleton-joining receipts simultaneously. Its passive pair entries can depend on these inputs and on t; it does not treat an arbitrary preassigned set of those four passive entries.
