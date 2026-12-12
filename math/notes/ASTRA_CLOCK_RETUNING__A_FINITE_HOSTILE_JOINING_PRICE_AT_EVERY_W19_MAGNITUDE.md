# A finite hostile joining price at every W19 magnitude

Use native zero own singletons and rows $(0,-a,-b,c),(-d,0,e,f),(g,h,0,-i),(-j,k,l,0)$
with positive displayed magnitudes. At **every hard W19 magnitude** and every
fixed finite $D>0$, give all passive receipts their additive singleton values,
give player 3 receipt $D$ on exact 03, and give every other participating
nonsingleton receipt $\tau$. For every sufficiently small $\tau>0$ the original
game has a fixed uniform-equilibrium payoff for all signed own levels. The smallness
threshold can depend on $G,D$. This ordinary-mathematical existence claim has an
[independent review](../feedback/ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE__BY_ASTRA_RING_COMPARISON.md). We use the backwards-indifference and diffuse-phase ideas
from the [W1 price construction](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md);
the W19 tail, inverse, and sure-face alternative below use different singleton signs.
The large-$D$ exterior at fixed other entries can already be obtained from the
[named-supplier theorem](ASTRA_NAMED_PAIR__A_POSITIVE_STATIONARY_EXTERIOR_AND_A_FINITE_W19_PRICE_RETURN.md)
since 1,2 have reciprocal positive singleton entries.

We may assume the necessary strict inequalities $L<c<U$, $G^{-1}e_2>0$, where
$L=bjf/(dl-je)$ and $U=afj/(dk)$ with $dl>je$. Outside the necessary tests the
class reduction already gives existence. Put $R=c/b$, $K=cd/(af)$, $H=d/f$,
$A=j-kK>0$, and $C=g+hK-iH$. Use solo 2 of aggregate hazard
$s=Rt/(1+Rt)$, solo 3 of hazard $t$, then a reverse accumulation of joint
013 dates, then a diffuse solo 0, returning to 2. All solo blocks will be
subdivided. The desired accumulation entrance is $(0,0,it/(1-t),0)$.
Working backwards from this entrance gives the value vector at the start of
solo 3 as $(ct,ft,0,0)$, and at the start of 2 as $(0,b_1,0,b_3)$ where
$b_1=es+(1-s)ft>0$, $b_3=ls$. Give solo 0 odds $b_1/d$ so its opening value is
$(0,0,g h_0,B)$, where $h_0=b_1/(d+b_1)$ and
$$ B=(b_3-jb_1/d)/(1+b_1/d)>0.$$
The strict sign is exactly $c>L$. These are actual tail values; in particular
large $D$ is allowed since joining any one subdate of the diffuse 0 phase
has a uniformly vanishing offer.

## Exact backward indifferences and the macro equation

For a 013 triple with hazards $z=(p,q,v)$ let $H_*(z)$ be the diagonal
three by three matrix of rival blank probabilities. Define
$$ Q_\tau(z)=(\tau(q+v-qv),\;\tau(p+v-pv),\; Dp(1-q)+\tau q). $$
The actual next-date input $b_*$ is related to this date's hazards by
$Q_\tau(z)=G_{013}z+H_*(z)b_*$. Starting from $b_*=(0,0,B)$,
solve these three equations backwards and replace $b_*$ by $Q_\tau(z)$.
The quiet-2 scalar recursion is
$W_{\rm prev}=gp+hq-iv+(1-p)(1-q)(1-v)W_{\rm next}$ starting at $gh_0$.
At $\tau=0$ and input $(0,0,w)$ the unique small branch is $q=Kp$, $v=Hp$,
$$ w=F(p)=Dp/(1-p)+Ap/[(1-p)(1-Kp)] . $$
Its derivative is positive. It is used up to the first hazard equaling one.
Subsequent inputs have last coordinate $D p(1-Kp)\le r w$ with
$r=D/(D+A)<1$. Write $W_\infty(t)$ for the resulting quiet-2 entrance.
The scalar equation is $W_\infty(t)=it/(1-t)$.

At small $t>0$ the scalar difference is strictly positive. To first order
in $t$ sum the unconditional hazard contributions (with unit survival at
this order) of every solo and triple. Their vector $m$ per unit $t$ is
strictly positive: it includes solo masses $R,1,(f+eR)/d$ on 2,3,0 and the
positive first-order triple series, whose scalar total is $B'(0)/A$.
The first three active row sums $[Gm]_0,[Gm]_1,[Gm]_3$ vanish, by the
telescoping indifferences and zero target in these three rows. Equivalently,
the 0- and 1-row linear equations hold termwise in the triple block and
its total row-3 change is $-A B'(0)/A$. Hence $Gm=\lambda e_2$ with
$\lambda>0$ by the positive inverse column. Its second-index component
$[Gm]_2$ is the derivative of $W_\infty(t)-it/(1-t)$. The expansions under
the infinite sum follow from the geometric $r$ bound and
$F^{-1}(w)=w/(D+A)+O(w^2)$.

Choose a high cut giving negative scalar difference if the inverse stays
proper through $t<1$: assigned 2-values are bounded by the maximum
absolute receipts and $it/(1-t)$ diverges. Indeed the input $gh_0$ is
bounded and all triple updates are physical convex expectations. Otherwise
the first saturation as $t$ increases is on the last triple and is $v=1$
with $p=f/d<1$ and $q=c/a<1$. The reason is that $F$ diverges if either
$p$ or $Kp$ reaches one and later backwards inputs are strictly smaller.
At the saturation date the blank probability for 2 is zero and its passive
value is $Cp$. If $C\le0$, all preceding backwards updates add $Cp_n\le0$,
so the scalar difference is strictly negative at saturation. Continuity
there follows from $F'>0$ and the same geometric bound, and gives a
strict proper high cut just before saturation. A saturation occurring only
at $t=1$ also admits a proper high cut by boundedness.

If $C>0$ at a first saturation, use a separate sure-3 equilibrium. At zero
small fees, 0 and 1 mix at the displayed $p,q$ with 3 sure and 2 quiet.
Their indifferent mixed replies against 3 depend on the other's hazard by
affine equations of nonzero slopes $-a,-d$, so their proper probabilities
persist for small $\tau$. Player 2's strictly positive passive advantage
$Cp$ persists. Player 3's forced offer is at least $D p(1-q)>0$ at zero
small fees, and its passive contribution from 0,1 is $-Ap<0$.
On a blank following refusal offer a uniform private solo-0 draw over
$n$ dates, with other rivals waiting. Every response of 3 then earns at
most $D/n$ in centered units since it dislikes a solo 0. All unilateral
replacements absorb; for $n$ sufficiently large the strict refusal
inequality holds. This closes the saturation alternative at the actual
signed table, with a fixed first-date law.

## Perturbing the proper inverse and checking every quiet guard

Fix strict low and high cuts in $(0,1)$ as obtained above. For their
closed interval all last inputs $B(t)$ stay inside the proper range:
$B(t)$ is a positive constant times $t/(1+c' t)$ with $c'>0$.
On the compact curve $0\le w\le\max B(t)$ of proper baseline roots,
the inverse derivative is nonsingular, by the two independent linear
equations $q=Kp,v=Hp$ and $F'>0$. Overlapping implicit charts give one
inverse on a neighborhood. Its deviation from the baseline inverse at
$(0,0,w)$ is $O(\tau w+|b_0|+|b_1|)$; this follows from a bounded
mixed derivative and the exact zero root at zero input for every small
$\tau$. The baseline hazards are bounded above and below by positive
constants times $w$. The ratio of its next last input to $w$ lies
between a positive constant and $r<1$, extending by continuity at zero.
On $|b_0|,|b_1|\le M\tau w$, choose $M$ large and then $\tau$ small.
Indeed, on this cone the hazards differ relatively from baseline by
$O((1+M)\tau)$; each of the first two output coordinates is at most
a constant times $\tau w$ while the third lies between $r_0w$ and
$r_1w$ for fixed $0<r_0<r_1<1$. These constants can be chosen from
the baseline bounds before $M$. The cone is thus invariant and all
three hazards are proper and positive at every nonblank input. The
summable geometric estimate makes all entrance sums/products uniformly
convergent, continuous in $t,\tau$. The strict end signs survive, so a
root of the scalar equation exists for each small fixed $\tau$.

On this compact cut interval the quiet passive contributions on triple
dates are $Cp_n+O(\tau p_n)$, uniformly. If $C<0$ they are negative;
at a scalar root the positive entrance $it/(1-t)$ then bounds all
individual quiet values from below: a nonpositive value anywhere would
force a nonpositive entrance, and backwards steps from positive inputs
can only decrease values. For $C\ge0$ every triple value is bounded
below by $gh_0$ times the total triple blank product minus
$O(\tau\sum p_n)$. That product has a uniform positive lower bound on
the proper compact cut interval since every hazard is bounded away from
one and their sums are bounded. Thus in all cases the quiet-2 value has
a uniform positive floor. Its forced joint-date offers are at most
$\tau$, hence are covered. At each solo block the owner's value vanishes
and every other value interpolates between the nonnegative endpoints
computed above. Arbitrary joining rewards there change each immediate
offer by at most the largest absolute joining reward times the largest
subhazard, tending to zero with subdivision.

For the actual finite calendars, retain the last $n$ triples per period
and subdivide each solo phase into $n$ subdates of the stated aggregate
hazard. All these are genuine independent clocks. The omitted tail changes
the entrance annotations by $O(r_1^n)$, and hence changes the true
prescribed values by $O(r_1^n)$ uniformly in phase: at any fixed root
every deleted profile has a rival solo hazard among 0,2,3 in every full
period. One-period contraction therefore also bounds the total effect of
the single splice discrepancy per period, including for deadlines. Every
single-deadline comparison on the retained phases follows by propagating the
exact waiting recursion up to the first stopping attempt, where its
immediate advantage is $o(1)$. Never follows by uniform geometric decay
per period. Prescribed first-exit laws converge (subdividing a solo
preserves its aggregate law); the original signed terminal rewards yield
one limiting target. At each fixed accuracy the uniform absorption tails
over unilateral replacements give the same target and regret estimates
on all sufficiently long finite averages.

## A finite price outside the stationary, sure and earlier 01-word tests

Take the printed rows $(0,-2,-1,3),(-3,0,1,2),(1,1,0,-1),(-3,1,2,0)$.
Take all signed own levels one, $D=10^{-7}$ and any sufficiently small
$0<\tau\le D$. The existence result above applies. No nonblank stationary
comparison root or near-sure opening can supply it. Nor does the earlier
01 mark followed by solos 2,3 work with its two actual quiet tests: in
that construction row 3 must start the 01 date at zero because it mixes
at the preceding solo 3, whereas its actual forced joining offer is
strictly positive at every proper 01 product. This last exclusion concerns
the specified order, not all possible joint words.

Here is a direct certificate of the normalized cube bound. At zero joining
fees the stationary field is $Gq$. It must be nonpositive on every active
owner, zero if proper, and nonnegative on every quiet owner. No nonblank
cube vector passes. Every singleton has a hostile outsider. Every pair
except 01 has a positive internal singleton and therefore a positive
active field. For 01 the two strictly negative fields force $q_0=q_1=1$,
but the quiet row 3 has field $-2$. On triple 012 row 2 is strictly
positive, and on 123 row 1 is. On 023 the positive weights $(3,8,2)$ in
that order give strictly positive singleton coefficients $(2,1,1)$.
On 013, if $q_0=1$ then $-3q_0+q_1<0$ forces $q_3=1$; row 0 then
has field $3-2q_1>0$. If $0<q_0<1$, its equality gives
$q_1=3q_3/2$, hence $q_3<1$; row 3 gives $q_0=q_1/3=q_3/2$.
Row 1 then has strictly positive field $q_3/2$. Finally the positive
row $(2,1,7,1)$ on full support yields singleton coefficients $(1,4,1,1)$.

On the normalized cube $\max q_i=1$, the smallest maximum violation of
these status tests is at least $1/(5!3^5)$. To see this fix some sure
coordinate and assign each coordinate one of the three statuses quiet,
interior or sure. Allow an interior label to use the closed interval
$[0,1]$ while still imposing its equality. Any zero-violation solution
would still satisfy the original cube comparisons, so is excluded above.
Minimize the common nonnegative violation $u$ with $u\le12$; the latter
bound preserves feasibility on every nonempty cell. All constraints are
affine in the five variables $(q,u)$ with integer coefficients of magnitude
at most three, and integer right sides. A vertex minimum exists on each
nonempty compact cell. Cramer's rule and the Leibniz determinant bound give
the stated positive rational floor, including on lower-dimensional cells.

For a nonblank stationary root let $m=\max q_i$. Each centered immediate
offer is between zero and $D$, and $1-H_i\le3m$. Thus the normalized
field $(Gq)_i/m$ violates the cube signs of $q/m$ by at most $3D$:
normalizing only turns some interior coordinates into sure coordinates,
which relaxes their equality. This contradicts the floor. If a sequence
of vanishing-regret signed profiles had an opening hazard tending to one,
extract first products and bounded continuation values. With a sure rival
the first-date comparisons give the same sign tests on its row with error
at most $D$. For the sole sure player, a refusal followed by Quit on the
next date gives at least its own level on a blank, since every native
joining receipt is nonnegative. Its first-date prescribed centered
receipt is at most $D+o(1)$. Its required inequality is therefore again
$(Gq)_i\le D$ in the limit. This is a forbidden normalized face.
All of these arguments concern original deviations. They establish
separation from the indicated known producers, without asserting that
every sufficient theorem in the repository has disjoint hypotheses.

## Higher receipts that the finite-price word never inspects

In the preceding theorem **21 of the 44 higher coordinates can be specified
independently at arbitrary finite values**, at each fixed $D>0$. In rows
0,1,3 retain only the three participating nonsingleton receipts within 013
and the single passive receipt on the other two core owners. In row 2 retain
its four passive higher receipts and seven participating higher receipts
arising when it joins some nonempty subset of 013. Thus the retained count
is $3\cdot4+11=23$. Exactly these data enter the core indifferences and
the quiet comparison on a triple date. The other 21 do not enter any
assigned payoff, since on other phases only one owner is active.
During a subdivided solo phase any remaining positive joining price is
bounded by the fixed table norm times a single subhazard when testing a
deadline. In the sure-3 saturation case, the same retained data determine
all possible first-date tests. Only the 03 price is needed by the diffuse
solo-0 punishment. This proves the assertion without imposing any uniform
bound on the 21 free entries.

Moreover the seven row-2 participating entries can be decreased
independently without bound from their common $\tau$ values. Player 2
only uses these receipts when deviating from Wait at a triple date or a
solo subdate. On its own solo phase it only obtains the native zero
singleton, and the seven changes leave the quiet macro equation and all
other rows exactly as before. This gives 28 independent noncompact
directions, including 21 entire real lines, on the finite-price family.

At these printed data even the infimum of regret over stationary profiles
at the fixed table is positive. A limit with two positive hazards would
give an exact stationary root by uniform geometric absorption after any
single deletion. A limit with a sole positive hazard gives a hostile
quiet recipient a strictly negative passive native value and a nonnegative
immediate offer. Nonblank hazards shrinking to zero can be normalized by
their total $T$ to $u$ in the simplex. The assigned native payoff tends to
$(Gu)_i$ because its probability of first-exit ties tends to zero. Near
obedience against immediate Quit requires $Gu\ge0$. If $u_i<1$ the native
Never offer tends to $(Gu)_i/(1-u_i)$; near obedience to it forces
$u_i(Gu)_i=0$. At $u_i=1$ hollowness gives the same equality for that row.
These are the homogeneous complementarity conditions, impossible here:
a pure column has a hostile outsider, all pair principals are invertible,
all proper triple principals are invertible (or use the triple support
tests above), and the full matrix is invertible. A completely blank
prescription is exploitable because every original own level is one.

## Signed prices at a physical three-owner pulse

More generally assign row 3 the three participating prices
$D=Z_3(03)$, $L'=Z_3(13)$, $T=Z_3(013)$, keeping its passive 01 receipt
additive. Either pair price may be arbitrarily negative. Assume
$$ S=D+K L'>0,\qquad E=T-D-L'\ge0. $$
In the first version let rows 0 and 1 have their additive passive receipts
on the other two core players and put their six participating higher
receipts within 013 in a sufficiently small neighborhood of zero, signed
independently. In the second version choose arbitrary reals
$\lambda_0,\lambda_1$ and set the three participating receipts within
013 of each $i=0,1$ to $Z_i(U+i)=\lambda_i\sum_{j\in U}G_{ij}$
for each nonempty subset $U$ of its two core rivals. There is no
smallness restriction on either $\lambda_i$, and its two pair entries
have opposite signs when $\lambda_i\ne0$. For both versions take
row 2's four passive higher receipts additive and its seven joining
receipts nonpositive, independently and without a lower bound. All
other 21 coordinates are independent arbitrary finite reals. The original
game has a uniform-equilibrium payoff at every hard W19 magnitude.

On the ray $(p,Kp,Hp)$ the two passive means for the active core rows
0,1 are zero. In the proportional version their forced offers are also
identically zero. In the small-fee version they vanish when those fees
are set to zero. The actual offer of 3 on the same ray is
$Q(p)=Sp+KEp^2$. With next input $(0,0,w)$ the scalar inverse is now
$$ F(p)=(Q(p)+Ap)/[(1-p)(1-Kp)]. $$
It is strictly increasing up to the physical face, with positive
derivative even at zero, and the next backward input $Q(p)$ is positive.
On every proper compact part of the ray the ratio $Q(p)/F(p)$ has a
positive lower bound and upper bound strictly less than one, including
its limit $S/(S+A)$ at zero. For small $t$, summing all scalar masses
still gives $B'(0)/A$ to first order: the first input is $B'(0)t$
and the linearized geometric ratio is $S/(S+A)$. The quiet-2 macro
equation, its low-cut sign, its negative high cut or first $v=1$ face,
and the limiting signed target follow exactly as above. In particular
the sure-3 offer there is $Q(p)>0$ even when one of $D,L'$ is negative.
The solo-0 refusal punishment caps a possible tie premium by
$\max(0,D)/n$. Row 2's nonpositive offers are dominated. For the signed
small-fee version apply the same implicit neighborhoods: its two new
input coordinates have absolute size at most a fixed constant times
the fee norm times $w$, and the lower and upper bounds on $Q/F$ give
the same invariant cone and geometric estimate. Passive triple terms
in the quiet check remain exactly additive to first order in the
perturbation. In the proportional version no perturbation or invertibility
of the projections for 0 and 1 is needed: each exact backwards input
continues to have its first two entries zero. Even at the sure face the
two required static indifferences hold exactly by the same zero means.
All three solo blocks are subdivided; no boundedness is imposed on the
fixed joining receipts when evaluating their vanishing per-subdate error.

The earlier 01/solo2/solo3 criterion imposes two nonnegative participating
01 receipts. For example, take both $\lambda_i>1$, $D<0$, $L'>-D/K$,
$T=D+L'$ and any fixed hard magnitude: the two 01 receipts are strictly
negative and row 3 has arbitrarily large joining receipts of both signs.
This separates the stated eight-sign criterion, without excluding other
equilibria on these data. If $S<0$, a backwards ray from zero with row 3
actually mixing would output a *negative* third input at its earliest
small pulses. This signed-pulse proof does not supply such a return.

## A whole real price line by changing the actual return when the offer changes sign

At **every** hard W19 magnitude take the proportional rows above with
$\lambda_i=-u_i\le0$ for $i=0,1$. Retain the same additive passive
data, the seven arbitrary nonpositive row-2 joining entries, the 21
other unrestricted entries and arbitrary signed own levels. Fix **any**
$L'=Z_3(13)\ge0$; $D=Z_3(03)$ now ranges over the **entire real line**,
with $Z_3(013)=D+L'$. It suffices that
$$
\begin{cases}
 u_0\ge u_1,&K\ge1,\\
 K u_0\ge u_1+(1-K)(1+M+M u_1),&0<K<1,
\end{cases}
\qquad M=(f+e c/b)/d .
$$
There is no bound on $u_1$ and no upper bound on $u_0$: these are
actual unbounded joining magnitudes in the two active rows, including
the strictly negative receipts for joining 3 when $u_i>0$. At the
printed matrix $K=9/4$, so only $u_0\ge u_1$ is required.

When $D+KL'>0$ the signed 013 pulse proof above gives the uniform payoff.
For $D+KL'\le0$ use instead the [01 and complementary solo construction](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#a-three--or-four-owner-return-with-36-arbitrary-higher-coordinates),
including its 013 three-owner boundary alternative. Its two active 01
receipts are $a u_0,d u_1\ge0$. The only potentially violated hypothesis
is the actual quiet-3 comparison at its single mixed 01 mark: its assigned
value there is zero. With hazards $p=x/(1+x)$, $q=y/(1+y)$ the actual
offer equals $Dp+L'q$ because the triple receipt is exactly $D+L'$.
We show $q\le Kp$ on the **whole** original field rectangle, so either
type of selected root is covered.

For each choice of the solo hazards $s,t$ in that rectangle put
$\alpha=(1-s)(1-t)$, $\phi(z)=1-\alpha/(1+z)$, and
$F_u(z)=z[1+u\phi(z)]$. The two odds satisfy
$$ F_{u_1}(x)=((1-s)tf+es)/d,\qquad
 F_{u_0}(y)=((1-s)tc-bs)/a\le K F_{u_1}(x). $$
Moreover $0\le x\le M$. The functions $F_u$ are increasing on the
nonnegative line. If $K\ge1$, then $F_{u_0}(Kx)\ge K F_{u_1}(x)$,
hence $y\le Kx$ and $q\le Kp$ (the latter follows also when $y<x$).

For $K<1$ set $z=Kx/[1+(1-K)x]$, so $z/(1+z)=Kp$.
One has $\phi(z)=K\phi(x)+(1-K)(1-\alpha)\ge K\phi(x)$,
and $\phi(x)\ge x/(1+x)$. The stated coefficient condition gives
$$
 (K u_0-u_1)\phi(x)
 \ge (1-K)x[1+u_1\phi(x)]
$$
because $x\le(1+M)\phi(x)$ and $x\le M$. Thus
$1+u_0\phi(z)\ge [1+(1-K)x][1+u_1\phi(x)]$.
Multiplying by $z$ and using the odds equations gives $y\le z$,
again proving $q\le Kp$. In particular the quiet-3 offer is at most
$p(D+KL')\le0$, even at equality, and quiet 2 has its required
nonpositive joining offers. The complementary word supplies a genuine
fixed signed original payoff throughout this half-line. We use the
previous actual-guard theorem for this branch; the new bridge is its
explicit applicability throughout the complement of the signed pulse
criterion under the two unbounded row-proportion hypotheses. Arbitrary
independent 0/1 fees are not claimed here.

## Six independent perturbations at unbounded active fee scales

In the whole-line theorem choose $u_1>0$ and make the applicable
inequality on $u_0$ strict. Fix $L'>0$. There is a full-dimensional
one-sided neighborhood of the six 0/1 core joining entries about their
values $-u_iZ_i(U)$: perturb each of the three row-0 entries upwards
and each of the three row-1 entries downwards, independently. The
unchanged passive entries here are additive. The signed fixed-target
conclusion still holds. For fixed other entries the neighborhood can
be chosen for the **whole** line $D\in\mathbb R$, $T=D+L'$.
Thus the construction permits independent perturbations of potentially
large positive and negative joining prices. This statement is ordinary
mathematics pending independent review of the cone argument below.

First fix $D$ with $S=D+KL'>0$. Write $P_i$ for the passive contribution
on a triple pulse, $B_i$ for the next input, and
$e_i(z)=Q_i(z)+u_i P_i(z)$, $i=0,1$. The sign of each individual
perturbation gives $e_0\ge0$, $e_1\le0$ on all physical pulses.
The indifference implies exactly
$$ B_i^{\rm out}=Q_i(z)=\kappa_i H_i(z) B_i+e_i(z)/(1+u_i),\qquad
\kappa_i=u_i/(1+u_i). $$
The inverse near the compact proper curve of the baseline exists by the
implicit function theorem: at $B_0=B_1=0$ its first two equations are
the original independent zero-passive equations multiplied by
$1+u_0,1+u_1$; the remaining derivative is $F'>0$. Thus its finitely
many initial steps from $(0,0,B(t))$ stay positive for small
perturbations. The following uniform local check controls the entire tail.

Use linear coordinates for the inputs
$$ X=B_0/[a(1+u_0)],\quad Y=-B_1/[d(1+u_1)],\quad
 P=[B_3-(L'-k)(X+KY)]/(S+A). $$
The letters $P,X,Y$ in this paragraph denote scalars. The baseline
linearized hazards are $p=P$, $q=KP+X+KY$, $v=H(P+Y)$:
the first two indifferences give $q-cv/a=X$, $fv/d-p=Y$,
and the last gives $B_3=(S+A)p+(L'-k)(X+KY)$.
Its linearized backward update is therefore
$$
 X'=\kappa_0 X,\qquad Y'=\kappa_1Y,\qquad
 P'=rP+\beta_0X+K\beta_1Y,\qquad
 r=S/(S+A),\quad \beta_i=[L'(1-\kappa_i)+k\kappa_i]/(S+A)>0.
$$
All diagonal coefficients are strictly below one. The linear update
is a strict contraction for a weighted norm $|P|+N(|X|+|Y|)$:
take $N$ large enough to dominate the two off-diagonal coefficients.
For small fixed $\gamma>0$ it also sends the cone $X,Y\ge0$,
$P\ge\gamma(X+Y)$ strictly inside its last inequality away from zero.
Indeed $P'-\gamma(X'+Y')\ge rP+
(\beta_0-\gamma\kappa_0)X+(K\beta_1-\gamma\kappa_1)Y$.
All three baseline linear hazard components are strictly positive on
its compact angular section. The true inverse and update fix zero for
every perturbation. Their relative errors against these linear maps
on a small ball are bounded by a constant times the fee perturbation
norm plus the input norm, by smoothness. The three positivity margins,
the $P'$ margin and norm contraction thus persist. The two potentially
zero faces $X',Y'\ge0$ hold exactly by the signed residual identities
above rather than by a strict derivative bound. This proves that all
tail hazards remain proper and are uniformly summable. It also covers
$\kappa_i\ge r$, when bounding both signed inputs by a small multiple
of $B_3$ at every step would be unjustified.

On the proper compact low/high macro interval choose a common finite
number of baseline steps after which all inputs are well inside the
small ball, by uniform geometric decay. At that step $P>0$ has a
uniform positive minimum on the cut interval and $X=Y=0$, so the
actual finite-step perturbation enters the cone by the exact signs.
All pulse series and quiet values depend continuously on the parameters,
uniformly in the macro parameter. More precisely the conditional quiet
values over all indices do also: finitely many indices are continuous,
and beyond them their common entrance differs from each by a uniform
constant times the geometric tail of the hazards. At every unperturbed
scalar root the quiet values have a uniform strictly positive floor by
the earlier sign argument and compactness of the root set. Any sequence
of perturbed roots converges subsequentially to that set, hence keeps a
positive quiet floor. The strict low/high signs still give such a root.
The solo and finite-period checks are unchanged. If instead a sure-3
opening was used when $C>0$, its two independent static mixing equations
have slopes $(1+u_0)a,(1+u_1)d$ in absolute value at baseline, and the
other comparisons are strict. It too survives small perturbations.

For completeness consider uniformity along the price line with all
remaining data fixed. In the 01 comparison, $q<Kp$ uniformly on its
compact root region in the sense $Kp-q\ge\delta_*>0$: use the fixed
positive low/high cuts of the earlier existence proof, also including
its possible left-edge root. There $x>0$. For $K\ge1$ the strict
$u_0>u_1$ makes $F_{u_0}(Kx)>KF_{u_1}(x)$; for $K<1$ use the
strict coefficient assumption in the comparison at $z$. These bounds
hold throughout the compact rectangle after a small perturbation of the
two positive 01 prices; the root proof can use the same strict cuts,
or one may invoke the earlier 01 existence proof anew and use
$Kp-q>0$ at all its points with $t$ bounded below. For this last
uniform cut, as $t\downarrow0$ the zero of $F_3$ has the same limiting
$r_*>0$ and the strictly wrong $F_2$ sign uniformly over the bounded
fee perturbations; the left edge has $F_3>0$ uniformly near zero.
Thus $Dp+L'q$ is strictly negative on all the required roots even for
$0\le S\le\delta$ with a fixed small $\delta>0$, since $L'>0$.
All further decreases of $D$ only help this guard.

For $S\ge\delta$ on each bounded closed interval the proper or sure
arguments above have open validity around each price (in the allowed
one-sided fee directions), giving a common positive neighborhood by a
finite cover. Finally for all sufficiently large $D$ the named-supplier
stationary exterior at 30 is uniform for the other fees in a fixed
compact perturbation box even with $T=D+L'$. On hazards $x/D$ the
additional order-$D$ triple term has probability $O(D^{-2})$ in the
immediate offer before the rival exit factor $O(D^{-1})$ in the
stationary field. It therefore vanishes in the field after multiplication
by $D$. The limit is the very same named-axis field uniformly on its
compact degree neighborhood. Its nonzero degree supplies the original
stationary solution. The resulting uniform neighborhood may depend on
the other fixed higher receipts; they need not be bounded across tables.

## An actual three-solo side when the two 01 joining fees have arbitrary signs

Here is a separate W19 theorem, without a proportionality condition on
any row. Choose independently $J_0=Z_0(01),J_1=Z_1(01)$ anywhere on
the **entire real plane**, and arbitrary passive $P_2=Z_2(01),P_3=Z_3(01)$.
All 28 higher entries outside the older three-date word's 16 visible
coordinates are arbitrary and independent. On the remaining twelve
visible joining fees the following upper bounds suffice:

* The six receipts $J_{20},J_{21},Z_2(012),J_{30},J_{31},Z_3(013)$
  for entering a 01 mark are nonpositive. If $J_1\le-d$ additionally
  take $J_{30}\le-j$.
* On the solo-2 and solo-3 dates take all six joining fees nonpositive,
  with $J_{13}\le-e c/b$ if $-d<J_1<0$.

In particular the uniform certificate, writing $J_{ij}=Z_i(ij)$,
is $J_{30}\le-j$, $J_{13}\le-e c/b$ and each of
$$
 J_{20},\ J_{21},\ Z_2(012),\ J_{31},\ Z_3(013),\
 J_{02},\ J_{12},\ J_{32},\ J_{03},\ J_{23}
$$
nonpositive. This works on the entire four-price space.
With the 28 invisible entries this gives **32 independent unrestricted
higher coordinates** under fixed singleton-dependent upper bounds on the rest.

All own levels are arbitrary signed numbers. The outcome is an original
uniform-equilibrium payoff, in fact a proper repeated finite word or a
protected sure opening. The signed fees at the 01 mark can be large.
This uses the [existing left-face child and its winding argument](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#a-three--or-four-owner-return-with-36-arbitrary-higher-coordinates);
the extension supplies the opposite side by an actual 023 calendar and
retains the necessary original quiet comparisons on material solo dates.

First, if $J_0\le-a$, a sure 1 with all rivals waiting is protected:
0 prefers its passive $-a$, and 2,3 receive $h,k>0$ against nonpositive
entry offers. On a blank after refusal use a uniform diffuse solo-0
punishment; 1 dislikes its passive singleton and its tie premium is
negligible. Alternatively if $J_1\le-d$, use sure 0: the three passive
comparisons are $-d,g,-j$ and the stated joining bounds suffice.
Punish 0 by a diffuse solo 1. The prescribed payoff is exactly the
corresponding original singleton; taking the punishment length according
to accuracy covers equality and arbitrary signed levels.

Suppose $J_0>-a$, $J_1>-d$. The two scalar equations in the cited
three-date proof have unique nonnegative odds $x=x(r,t),y=y(r,t)$,
with the same uniform first-order limits $X(r),Y(r)$, for every fixed
such pair of fees, since their derivatives are strictly positive.
Keep its fields
$$ F_3=jx-ky-ls-P_3xy,\qquad
F_2=(1+x)(1+y)it/(1-t)-gx-hy-P_2xy. $$
First use its usual rectangle $0\le r\le R=c/b$. Adjoin a strip
$R\le r\le R+1$ on which $s=Rt/(1+Rt)$, $y=0$ and
$x=(R+1-r)x(R,t)$. The fields extend continuously.
On the far right $F_3=-ls<0$ for $t>0$, irrespective of the two
active fees. As $t\downarrow0$ the original bottom field $F_3/t$
has the old unique root $r_*$ strictly inside $(0,R)$; at the seam
its limit is strictly negative by $c>L$. Throughout the new strip
$F_3\le j x(R,t)-ls$, so it supplies no additional bottom zeros.
At every bottom zero $F_2<0$ for sufficiently small bottom cut
by the same positive inverse column. At a sufficiently high cut
$F_2>0$ uniformly on both rectangles since $x,y$ remain bounded
and $it/(1-t)$ diverges. These cuts can depend on the four fixed prices
but none of the other 40 higher receipts. If the left side has
$F_3=0,F_2\le0$, use the cited omitted-2 construction with the same
$x,y$; otherwise its downward-ray winding proof gives a simultaneous
root on the full extended rectangle. In the original part the active
equalities are unchanged and the true quiet 01 tests of 2,3 hold by
their nonpositive joining prices.

On the new strip a root has $0<x\le x(R,t)$ (the far edge has no root).
Play solo 0 on date A of odds $x$, solo 2 then solo 3 with hazards
$s,t$. The true 0-mixing equation is $0=(1-s)tc-bs$. The
2- and 3-mixing equations are precisely $F_2=F_3=0$ with $y=0$.
Owner 1 is now quiet; its true native assigned value is
$$ W_1(A)=\frac{-dx+es+(1-s)ft}{1+x-(1-s)(1-t)}. $$
Its A-date immediate offer is $J_1x/(1+x)$. The sign of the difference
is the sign of
$$ es+(1-s)ft-(d+J_1)x+(1-s)(1-t)J_1 x/(1+x), $$
nonnegative precisely up to the unique fake indifference root $x(R,t)$.
This verifies the actual omitted participant even when its native value
is negative. At A all other quiet tests follow as before, with 2's
assigned value $it/(1-t)>0$ and 3's assigned value zero.

Finally check the material solo dates directly. On the original or
left words row 0 and row 1 have nonnegative B-date values
$(a+J_0)y,(d+J_1)x$. On the right word 0 has B-date value zero, and
the A-date quiet inequality just proved gives
$W_1(B)=(1+x)W_1(A)+dx\ge(d+J_1)x>0$. On every branch
$W_0(C)=[W_0(B)+bs]/(1-s)\ge0$. Owner 3's B-date value is
$ls\ge0$, and on C row 2 has value zero or nonnegative in the
omitted-2 child. These guards admit all the indicated nonpositive fees.

It remains to check 1 at C. In all three words $W_1(A)\ge J_1 p$
where $p=x/(1+x)$; it is equality when 1 mixes. If $J_1\ge0$
the C value is positive. Otherwise $-d<J_1<0$ and $x$ does not
exceed the true or false active root on its slice. Monotonicity of
the active scalar expression and $J_1>-d$ give
$$
 d(1-s)(1-t)p
 \le (d+J_1)x-(1-s)(1-t)J_1 x/(1+x)
 \le es+(1-s)ft .
$$
For the first inequality subtract its left side to obtain
$(d+J_1)x[1-(1-s)(1-t)/(1+x)]\ge0$. Since
$s/[(1-s)t]\le R=c/b$, this gives
$$
 W_1(C)/t \ge f+ J_1(1-t)p/t
 \ge f+(J_1/d)(f+eR) \ge -eR .
$$
Thus $J_{13}\le-eR$ covers this final original deadline even when
the assigned native C value is negative. Omitted phases with zero hazard can be
deleted. Each repeated word contains at least two proper active owners,
and after any unilateral replacement a rival absorbs geometrically per
period. The on-date Wait recursions and each Quit guard bound every
deadline and Never, giving the claimed original signed payoff.

## A final solo atom protecting signed 01 participants

At every hard magnitude take any six nonpositive joining receipts of 2
and 3 on the 01 mark. Fix arbitrary finite $J_{23}$, $J_{03}<c$ and
$J_{13}<f$. There exists $\delta>0$ depending only on these three
receipts and the singleton matrix such that the original game has a
uniform-equilibrium payoff whenever $J_0,J_1\ge-\delta$. Every other
higher receipt is arbitrary independently, including all three entry
fees on solo 2 and both passive 01 awards. This admits both active
premiums strictly negative and all six quiet solo fees strictly positive.

Use the same extended rectangle, left child, and right three-solo
calendar as above. The inequalities on the six 01 receipts verify their
actual deadline tests at A. The proof of the fields and their boundary
signs never uses the solo joining receipts. Fix $0<\alpha<1$ with
$i(1-\alpha)/\alpha>\max(0,J_{23})$. Choose $\delta<\min(a,d)/2$.
The scalar equations imply $y/t\le 2c/a$, $x/t\le2(f+eR)/d$ everywhere,
including the right strip (there $x$ only decreases). Indeed each left
side is at least the corresponding odds times $a-\delta$ or
$d-\delta$, whether the fee is positive or negative.
Consequently
$$
 W_0(A)\ge-\delta(2c/a)t,\qquad
 W_1(A)\ge-\delta[2(f+eR)/d]t.
$$
The second estimate includes the omitted-1 branch by its true A guard.

In chronological order split solo 3 into an early diffuse portion and
one final date of hazard $u=\alpha t$, preserving total conditional
probability $t$. The early portion has total hazard probability
$(t-u)/(1-u)$. On the last date the assigned 0 value is
$uc+(1-u)W_0(A)$; the 1 formula uses $f$. Shrink $\delta$ so that
$\delta(2c/a)<\alpha[c-\max(0,J_{03})]$ and
$\delta[2(f+eR)/d]<\alpha[f-\max(0,J_{13})]$. Both last-date values
are nonnegative and dominate the actual offers. Row 2 here has value
at least $-iu+(1-u)it/(1-t)=i(t-u)/(1-t)>u\max(0,J_{23})$,
including the omitted-2 branch. Row 3 is indifferent throughout.
At the start of the early portion the three quiet rows have nonnegative
values: this follows for 0,1 by mixing their positive solo-3 receipts
with their nonnegative last-date values, and for 2 by the original
zero or nonnegative C-date boundary. All their intervening values are
convex combinations of the two endpoint values. All rows have nonnegative
B-date values by the previous proof, so the entire solo-2 block also
admits arbitrarily fine subdivision. At each refined date the excess
forced offer is at most its hazard times a fixed absolute fee bound.
Only a single first stopping deadline is exercised, so this bound is
uniform over all deviations. Rival absorption per period is unchanged.
The original periodic honest target is common to all refinements.

The last atom addresses a specific sign change. In a solo-3 refinement
with $W_i(A)<0$, a final hazard $u$ gives a quiet comparison
$(1-u)W_i(A)+u(G_{i3}-J_{i3})\ge0$. This fails for every proper final
hazard when $J_{i3}\ge G_{i3}$. An infinite refinement exhausting a
proper total probability also fails: sufficiently late cutoffs have
negative assigned value bounded away from zero and vanishing deadline
offers. This is an obstruction for this prescribed return.
