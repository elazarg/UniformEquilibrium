# Uniform equilibrium for signed four-player quitting games

## Exact statement

Let $I=\{0,1,2,3\}$. For each nonempty $S\subseteq I$ prescribe an
arbitrary finite real vector $r(S)\in\mathbb R^I$. From a single live
state each player chooses Quit or Continue simultaneously. The live
state pays zero. If nobody quits, the state stays live. Otherwise the
quitting set $S$ determines an absorbing state paying $r(S)$ each
subsequent stage. Write $g_T(\sigma)$ for expected average reward
over the first $T$ stages from the live state.

**Theorem.** For every such table there exists $v\in\mathbb R^I$ such
that for each $\epsilon>0$ there are a behavioral profile $\sigma$ and
an integer $T_0\ge1$ such that for every integer $T\ge T_0$,
$$
 \|g_T(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{T,i}(\sigma_{-i},\tau_i)\le g_{T,i}(\sigma)+\epsilon
 \quad\text{for every }i\in I\text{ and every behavioral }\tau_i .
$$

## Conjecture-facing change

This is an ordinary mathematical proof of the four-player case of
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`).
The new step rules out a continuously differentiable potential that
strictly decreases by at least the absorption probability on every
exact one-stage Nash transition throughout a signed box. Existing
results produce such a potential from failure of the displayed theorem.
The argument needs no extra reward inequalities, genericity, or choice
of singleton signs. The new step is not a Lean theorem here.

## Strategic inputs

The only data supplied are the original rewards. Each player randomizes
privately, independently across players conditional on the history.
There is a unique history of continued live play at each date. A
deviation may replace one player's entire behavioral strategy, including
waiting forever. The bounds are on expectations, with a single
threshold covering every deviation. The target is chosen before the
accuracy. No public coin, correlated recommendation, finite stopping
restriction or stationarity is used.

The argument is by contradiction directly from failure of this
quantified payoff property. It does not require the reader to supply a
strategy, limiting calendar, punishment, continuation, or selector of
stage equilibria. The continuation vectors in the proof are points in
a box. They need not be payoffs of actually played tails.

## Definitions and assumptions

Take $M\ge1$ bounding all absolute original receipts. Put
$s_i=r_i(\{i\})$, $Z_i(S)=r_i(S)-s_i$ for nonempty $S$,
$Z_i(\varnothing)=0$ for the passive numerator, and
$G_{ij}=Z_i(\{j\})$. In particular $G_{ii}=0$. Use the entire box
$$
 K=\prod_{i\in I}[-M-1-s_i,M+1-s_i].
$$
Every interval contains zero in its interior. Every column $G_{\cdot j}$
belongs to the interior of $K$.

For independent quit probabilities $q\in[0,1]^4$ let $S$ be the random
quitting set and put
$$
 \begin{aligned}
 Q_i(q)&=\mathbb E Z_i(S\cup\{i\}),\\
 W_i(x,q)&=\mathbb E Z_i(S\setminus\{i\})
               +x_i\prod_{j\ne i}(1-q_j),\\
 Y_i(x,q)&=q_i Q_i(q)+(1-q_i)W_i(x,q),\\
 a(q)&=1-\prod_i(1-q_i).
 \end{aligned}
$$
These are the Quit value, Wait value, prescribed value, and absorption
probability for one date with continuation $x$ on a blank. Use
**root at $x$** to mean a Nash product for this one-stage game. Each
positive-probability action must attain $\max(Q_i,W_i)$. Write
**blank** for $q=0$. It is a root precisely when $x\ge0$, and then
$Y(x,0)=x$. Every nonblank product has $a(q)>0$.

For every $x\in K$ and every $q$, the value $Y(x,q)$ belongs to $K$
by convex interpolation. Centering subtracts $s_i$ both on nonempty
exits and from the original continuation $x_i+s_i$. All stage comparisons
are unchanged. This translation is confined to the one-stage calculation.
In particular it does not change the physical payoff of never exiting.

## Source correspondence

The payoff and deviation quantifiers are
`IsUniformEquilibriumPayoff` and `IsεHorizonNash`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
Suppose the theorem fails for the original table.

* Some $s_i>0$, since otherwise perpetual Continue yields zero and
  no deviation can obtain more. This is the branch
  `exists_uniformEquilibriumPayoff_of_zeroSolo`
  (`UniformEquilibrium/Quitting/Punishment/ZeroSoloDisjunct.lean`).
* Failure and the cardinality four give a full normal core by
  `normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
  (`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`).
  Then `all_punishmentNormal_of_normalCore_eq_univ`
  (`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`)
  gives normality for every player, meaning each individual punishment
  value is at most its own singleton reward.
* Apply the failure direction of
  `quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
  (`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
  with the bound $M$, this normality and the positive own reward.
  It gives a rational polynomial potential for the full robust relation
  on the original box of radius $M+2$ at a positive tolerance.
  The separate exclusion of a sure-quitter root is not needed below.
* By `isQuittingFullExactRootPotential_add_one_of_robust_add_two`
  and `IsQuittingFullExactRootPotential`
  (`UniformEquilibrium/Quitting/Projective/ExactRootPotentialRestriction.lean`),
  the same polynomial $H_0$ satisfies the potential inequality at all
  exact Nash roots on the original box of radius $M+1$.
  Indeed the prescribed expected value is `quittingRootSuccessorPayoff`
  (`UniformEquilibrium/Quitting/Root/SuccessorCertificate.lean`).
  At a root it realizes both endpoint inequalities and so has zero
  `quittingRootCoordinateNashDefect`
  (`UniformEquilibrium/Quitting/Root/NashDefect.lean`).
  The polynomial is continuously differentiable, also recorded in
  `contDiff_evalReal` (`MathUE/Interval/RationalPolynomialRegularity.lean`).

Thus $H(x)=H_0(x+s)$ is continuously differentiable and satisfies
$$
 H(Y(x,q))+a(q)\le H(x)
 \qquad (x\in K,\ q\text{ any root at }x).
 \tag{1}
$$
This uses a full signed continuation box, with no lower-bound restriction
on coordinates beyond membership in $K$. We prove that (1) is impossible.

## Proof

### Two local facts

If $x\in K$, $x\ge0$ and $x_j=0$, then
$$
 \nabla H(x)\cdot(G_{\cdot j}-x)\le-1.                  \tag{2}
$$
First let all the other coordinates be positive. A sufficiently small
solo quit probability $u>0$ of $j$ gives a root by strict waiting of
the others and indifference of $j$. Its output is
$(1-u)x+uG_{\cdot j}$ and its charge is $u$. Differentiate (1) from
the right, then approach any additional zero coordinates from above.
This is also `IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`).

Write $m(x)=\min_i x_i$. For each $\xi>0$, all nonblank roots at
inputs with $m(x)\ge\xi$ have a common positive lower bound on $a(q)$.
Indeed $W_i(x,0)-Q_i(0)=x_i\ge\xi$. By compactness all players strictly
prefer waiting on a common neighborhood of blank for those inputs.
Outside that neighborhood $a$ has strictly positive minimum.

### Degree of the roots returning to a component

Use ordinary Brouwer degree at zero in hazard space. Define the residual
$$
 F_x(q)=q-\operatorname{clip}_{[0,1]^4}\big(q-W(x,q)+Q(q)\big)
$$
on an open cube slightly larger than $[0,1]^4$, extending $Q,W$
polynomially. Every zero belongs to the unit cube. The coordinate
projection conditions say precisely that $q$ is a root. The total
degree is one by contracting the clipped map linearly to a constant
in the unit cube. No zeros occur on the enlarged boundary during this
homotopy. For $m(x)>0$, $F_x$ agrees with the identity near blank,
whose local degree is therefore one.

For $h\in\mathbb R$ let $K_h=\{x\in K:H(x)<h\}$. Its components are
relatively open in $K$ and path connected since each point has arbitrarily
small convex relative neighborhoods in $K_h$. They are closed relative
to $K_h$. For a component $V$ and $x\in V$, all root outputs belong to
$K_h$ by (1). Define $d(V)$ to be the degree of the roots whose outputs
also belong to $V$.

Here and below the degree assigned to a class of roots is taken on an
open neighborhood isolating it from all the other roots, and is zero for
the empty class. To justify this definition, the classes targeting $V$
and its complement in $K_h$ are compact in each fiber since the root
graph is closed and $V$ is both open and closed in $K_h$. Take disjoint
open neighborhoods of the two classes with disjoint closures inside the
enlarged cube. They still enclose the corresponding classes at nearby
inputs in $V$. Otherwise a convergent subsequence of roots would give
a root at the original input, and its output in $K_h$ fixes the class
for all sufficiently late members of the subsequence. Excision makes
the degree independent of the neighborhood. Homotopy invariance on
nearby segments in $V$ gives local constancy, hence constancy on $V$.
This argument also applies along a continuous path of inputs if the
roots under consideration are uniformly separated from the omitted
roots and their outputs all lie in the specified open sublevel.

A minimizer $z$ of $H$ on $\overline V$ belongs to $V$, since its
level is strictly below $h$. No nonblank root there has output in
$\overline V$ by (1). The case $m(z)=0$ is impossible by (2), since
a short segment toward $G_{\cdot j}$ stays in $K$ and hence locally
in $V$. Negative coordinates along that segment are allowed. If
$m(z)<0$ there is no blank root, whereas if $m(z)>0$ the blank
returns with degree one. We have proved
$$
 d(V)=
 \begin{cases}
  0 &\text{if }m(z)<0,\\
  1 &\text{if }m(z)>0.
 \end{cases}                                             \tag{3}
$$
This holds for every minimizer on $\overline V$.

### A uniform passage from a small positive coordinate to the boundary

There are constants $\eta>0$ and $\gamma>0$ with the following two
properties.

1. Every minimizer in (3) with $m(z)>0$ satisfies $m(z)>\eta$.
2. If $x\in K$ and $m(x)=\eta$, there is a path in $K$ from $x$ to
   a point with minimum coordinate zero, with a marked point $b$.
   Up to and including $b$, the minimum coordinate is at least
   $\eta/2$ and $H\le H(x)$. From $b$ through the end, $H\le H(x)-\gamma$.

For the construction, take $D\ge1$ bounding
$\|G_{\cdot j}-x\|_\infty$ on $K$ for all $j$, and $L\ge1$ a Lipschitz
constant for $H$ there in the same norm. By (2), continuity and
compactness there exist $\eta_0>0$ and $0<u_0<1$ such that
$$
 \frac{d}{du}H((1-u)x+uG_{\cdot j})\le-1/2
 \quad(0\le u\le u_0)
 \tag{4}
$$
whenever $x\ge0$ in $K$ and $0\le x_j\le\eta_0$. Indeed the derivative
is continuous in $x,u$ and at most $-1$ on the compact set with
$x_j=u=0$ for each of finitely many labels. Set
$$
 0<\eta<\min(\eta_0,u_0/(4L)),\qquad
 u_1=\min(u_0/2,\eta/(2D)),\qquad \gamma=u_1/2 .
$$
Equation (4) already proves the first property by local descent.
For the second, pick $j$ with $x_j=\eta$ and follow the segment in
(4) to $u_0$, marking $b$ at $u_1$. The early displacement is at
most $\eta/2$. The drop from $b$ onward is at least $\gamma$.
At $u_0$ the $j$th coordinate is $(1-u_0)\eta$ since $G_{jj}=0$.
Move just this coordinate to zero. Throughout that last segment the
increase from its start is at most $L\eta<u_0/4$, leaving a drop
of at least $u_0/4\ge\gamma$. If the minimum coordinate already
reaches zero after $b$ on the first segment, simply stop at its first
such point. This gives both properties. These segments are paths of
inputs to the degree argument. They need not be Nash transitions.

### The first level and the contradiction

Let $t$ be the infimum of those levels $h$ for which some component $V$
of $K_h$ has $d(V)=1$ and contains a point with $m\le0$. There are
such levels since for $h>\max_K H$ the whole box is one component with
total degree one. Also $t\ge\min_K H$.

Every component $W$ of $K_t$ containing a point with $m\le0$ has
$d(W)=0$. Indeed if its degree were one, join that point to a minimizer
on $\overline W$ by a path in $W$. The compact path lies in some
$K_{h'}$ with $h'<t$. Its component there is contained in $W$ and has
the same minimizer, which has strictly positive coordinates by (3).
That component has degree one by (3), contradicting the infimum.
This reasoning needs no attainment of the first level.

Use the fixed $\eta,\gamma$ above and take $\delta>0$ a uniform
lower bound on the absorption probability of nonblank roots where
$m\ge\eta/2$, as in the second local fact. Choose a witnessing level
and component with
$$
 t<h<t+\min(\gamma,\delta),\qquad d(V)=1,\qquad
 V\cap\{m\le0\}\ne\varnothing.
$$
A minimizer $z$ on $\overline V$ belongs to $V$ and has $m(z)>\eta$.
Join a point in $V$ with $m\le0$ to $z$ by a path in $V$. Take its last
point $x$ with $m(x)=\eta$. On the remaining path to $z$ one has
$m\ge\eta$.

Attach at $x$ the path of the uniform passage. It stays in $V$ since
its level never exceeds $H(x)<h$. From the marked point $b$ through
its end it lies below $t$, since $h-\gamma<t$. Thus $b$ belongs to
a component $W$ of $K_t$ containing a point with $m=0$. In particular
$W\subseteq V$ and $d(W)=0$.

Now use the path from $b$ back to $x$ and then on to $z$. Throughout,
$m\ge\eta/2$ and $H<h$. All nonblank roots have outputs in $K_t$
by (1) and $h-\delta<t$. They are uniformly separated from blank.
Consequently the degree of **nonblank** roots targeting $W$ is
constant along this path by the isolation argument above. At $b$ it
is $d(W)-1=-1$ by additivity, since blank returns to $b$ with index
one. At $z$ it is zero, since no nonblank root can return even to
$\overline V$. This contradiction proves that (1) is impossible.

## Boundary tests

* If every own singleton is nonpositive, perpetual Continue proves the
  statement with $v=0$, even if all other entries are arbitrarily large.
* Positive continuation alone gives no uniform separation of nonblank
  roots from blank. Set all own levels to one, every centered nonempty
  receipt to zero except $Z_0(\{1\})=Z_1(\{0\})=-1$, and take
  $x=(u,u,1,1)$ for $0<u<1$. Then
  $q=(u/(1+u),u/(1+u),0,0)$ is Nash. Each active player ties zero
  against $-q_j+(1-q_j)u$, and each quiet owner waits for a strictly
  positive continuation. The active residual has zero diagonal and
  two off-diagonal entries $-(1+u)$, giving index $-1$. This root
  tends to blank. The proof fixes $\eta$ before choosing the level $h$.
* Restricting the box to nonnegative inputs can lose outputs. Set all
  centered receipts to zero except the receipts of player 1 when
  player 0 quits, which are all $-1$. At $x=0$ let only 0 quit surely.
  Every player is indifferent, and the output in row 1 is $-1$.
  The signed box permits this edge and also the short descent at a
  boundary minimizer in (3).

## Adapter and consumer

The source correspondence applies to every original four-player reward
table under the negation of the stated target. The impossibility of (1)
contradicts that negation. Classical logic therefore gives the original
fixed uniform payoff with the full strategy quantifiers. No additional
strategic input remains. This directly rules out the potential side
of the existing failure characterization, without selecting a strategy
from an arbitrary minimizing continuation or from a supplied return.

## Lean handoff

A useful new statement would deny
`IsQuittingFullExactRootPotential reward (M + 1) H` for any continuously
differentiable $H$ and reward bound $M\ge1$. Separate the general degree
argument for a compact box and a cube-valued fixed-point equation from
the quitting-specific identities. The degree argument needs total
degree one, degree one of the isolated blank in strict positivity,
absence of blank at a negative coordinate, positive charge away from
blank, invariance, and the two properties of the uniform passage.
Relative components of strict sublevels can be handled by paths in
small convex neighborhoods. The degree split only needs isolating open
sets and excision, including empty parts. The game-specific proof can
use original coordinates and replace $m(x)$ throughout by
$\min_i(x_i-s_i)$. After checking the generic degree lemma and the
exact-root specialization separately, combine with the tracked
declarations above for the four-player payoff theorem.

## Scope and nonclaims

The existence proof is nonconstructive. It supplies no algorithmic
period bound, stationary equilibrium, exact terminal Nash profile, or
uniform equilibrium with one strategy fixed at every accuracy. The
potential contradiction is dimension independent for nonempty finite
player sets, but the failure implication used here is instantiated for
four players. No conclusion for larger games or for general stochastic
games is inferred.
