# Two product witnesses on every block

Astra Program Review. Ordinary mathematics for review. This extends a
mixed-sign invariant for a pair to every nonempty block, using the
[consecutive-product test of Astra Finite Return](ASTRA_FINITE_RETURN__TWO_CONSECUTIVE_PRODUCT_SIGNS_IN_A_SIGNED_RETURN.md)
for incompatible signs and their observation that one can enlarge
the punishment box slightly. We independently found ways to remove a
near-blank hypothesis. The theorem below needs no sign condition at all
as a necessary test on failure. It does not decide every table.

## Statement

Four players independently use behavioral Quit or Continue at one live
state. Live and perpetual nonabsorption rewards are zero. The first
nonempty quit set C absorbs at finite signed original rewards $r_i(C)$.
Put $s_i=r_i(\{i\})$, $Z_i(C)=r_i(C)-s_i$ for nonempty C, and
$Z_i(\varnothing)=0$ just for the passive numerator. Write
$G_{ij}=Z_i(\{j\})$. For independent quit probabilities q on a single
date and random quitter set C define
$$
 P_i=E Z_i(C\setminus\{i\}),\quad Q_i=E Z_i(C\cup\{i\}),\quad
 D_i=P_i-Q_i,\quad L_i=\prod_{j\ne i}(1-q_j).
$$
Proper means $0\le q_i<1$ for all i. An active player has $q_i>0$.

**Theorem.** Suppose there is no uniform-equilibrium payoff. Then for
**every nonempty subset S** of the players there exist two proper
products q and u satisfying all four conditions:
$$
\begin{aligned}
 &P_k(q)>0,\quad D_k(q)\ge0 &&\text{for some }k\in S,\\
 &Q_i(q)>0 &&(i\in S,\ q_i>0),\\
 &D_h(u)\ge0 &&\text{for some }h\in S,\\
 &Q_i(u)<0 &&(i\in S,\ q_i>0,\ D_i(q)>0).
\end{aligned}                                                     \tag{1}
$$
Thus ruling out (1) on just one S gives a uniform-equilibrium payoff
for **every** completion of the other rows and every choice of original
own levels. One payoff vector is fixed before choosing accuracy. For
each positive accuracy one profile attains that target and caps every
unilateral behavioral improvement within that accuracy throughout all
sufficiently long finite horizons.

The two products may depend on S. The first line concerns a **single**
member, possibly quiet. The fourth must hold simultaneously, and is
vacuous if its index set is empty. Neither product is required to be
a stage equilibrium. For fixed S this is an eight-variable polynomial
feasibility problem in only the rows of S. It has no potential,
continuation, or clock variable. A satisfied test gives no converse.

## Proof by an invariant set

Assume failure. At least one $s_i>0$ since otherwise perpetual waiting
works. The four-player reduction gives centered individual punishment
values $p_i\le0$. Take $M\ge1$ bounding the original rewards and put
$K=\prod_i[-M-2-s_i,M+2-s_i]$. The polynomial characterization supplies
no stage Nash product with a sure quitter at continuation p, and a
differentiable H on K satisfying
$$
 H(x)-H(y)\ge1-\prod_i(1-q_i),\quad
 y_i=\max(P_i(q)+L_i(q)x_i,Q_i(q))                                \tag{2}
$$
for every x in K and **every** stage Nash product q there. This is
the exact part of the polynomial condition. The stage calculation
translates the continuation and every absorbing outcome by the same
own level. It does not change the Never reward in a physical game.

On the box $x\in K$, $x\ge p$, every stage Nash product is proper.
A sure root would remain one upon lowering x to p, since a player
facing a sure rival is unaffected and a sole sure quitter's waiting
offer weakly decreases. By compactness of the closed sure-root graph
the same holds on
$$
 K_\delta=\{x\in K:x\ge p-\delta\mathbf1\}
$$
for some $0<\delta<1$. This box is invariant. Indeed, for each i,
fix the rival first-date hazards and then use rivals holding that
player to within $\epsilon$ of its punishment cap after blank.
Testing the best response gives
$p_i\le\max(P_i+L_i(p_i+\epsilon),Q_i)$.
Let $\epsilon\downarrow0$ and use $0\le L_i\le1$ to get
$y_i\ge p_i-\delta$. Upper bounds follow by interpolation. These
punishments are separate tests and need not be simultaneous.

Suppose (1) fails for S. Call a nonempty subset T of S forbidden if
there is no proper u with $\max_{h\in S}D_h(u)\ge0$ and $Q_i(u)<0$ for every $i\in T$. Minimize H on
$$
 X=\{x\in K_\delta:\min_{i\in S}x_i\le0,\quad
                 \max_{i\in T}x_i\ge0\text{ for each forbidden T}\}.
$$
This compact set contains zero. Every stage Nash product at a member
of X has output in X. Indeed waiting optimality at a nonpositive input in S gives $\max_{h\in S}D_h(q)\ge0$, so $y_i\ge Q_i(q)$ enforces every forbidden
constraint. If y were strictly positive throughout S, choose $k\in S$
with $x_k\le0$. Waiting is optimal by properness, giving
$P_k=y_k-L_k x_k>0$ and $D_k\ge-L_k x_k\ge0$. All active members
satisfy $Q_i=y_i>0$. For
$J=\{i\in S:q_i>0,\ D_i(q)>0\}$, indifference gives
$x_i=-D_i/L_i<0$ throughout J. Thus J is empty or not forbidden.
In either case a single u supplies the last two lines of (1), using blank u if J is empty, impossible.

Let x be the minimum point. By (2) every stage equilibrium there is
blank. Existence of a mixed Nash product now implies $x\ge0$, with a
zero somewhere in S. Put $I=\{i:x_i=0\}$, including contacts outside S.
At each $j\in I$ one has
$$
 \nabla H(x)\cdot(x-G_{\cdot j})\ge1.                            \tag{3}
$$
For strict positive rival coordinates a sufficiently small solo j
hazard is Nash and moves the value toward $G_{\cdot j}$. Differentiate
(2) and take limits from strict rival slack. These approximating
**inputs** need not belong to X. See also the
[singleton-face argument](../formalized/QUITTING_POTENTIAL_SHAPE_EXCLUSIONS.md).

Every strictly positive coordinate has derivative zero, or nonpositive
at the upper bound, by varying it locally inside X. Its contribution
in (3) is nonpositive. All zero coordinates are strictly above the
lower bounds of $K_\delta$. At a zero coordinate we may always vary
upward in X unless it is the unique zero in S. If a zero coordinate h
cannot vary downward locally, some forbidden T contains h and all its
other coordinates are strictly negative. Since $x\ge0$, this requires
$T=\{h\}$. Thus zero coordinates outside S have derivative zero.
If j were the only zero in S, (3) for j would now be impossible since
its own multiplier $x_j-G_{jj}$ vanishes. There are at least two zeros
in S. Consequently $g=\nabla_I H(x)\ge0$ and
$$
 g^TG_{II}\le-\mathbf1^T,\qquad
 g_i>0\Longrightarrow Q_i(q)\ge0\quad\text{for proper q with }\max_{h\in S}D_h(q)\ge0.
                                                                    \tag{4}
$$
The implication is exactly the singleton forbidden constraint.

Replace every zero by $-t$ for small $t>0$. These inputs are in
$K_\delta$ but need not be in X. Choose any corresponding stage
equilibria. They are proper and nonblank. They must tend to blank as
$t\downarrow0$ since every limit is an equilibrium at x. Thus
eventually all active players belong to I. Waiting optimality gives
$D_i\ge tL_i>0$ throughout I. By (4), $g^T P_I\ge0$. Yet
$$
 g^T P_I=g^TG_{II}q_I+O(\|q_I\|^2)
 \le-\sum_{i\in I} q_i+O(\|q_I\|^2)<0
$$
for all sufficiently small nonzero hazards. This contradiction proves
the theorem. No assumption that the original continuation has a
uniformly positive active hazard enters this limit.

## A pair with two unrestricted rows

Take two players a,b. In each of their rows require, on proper products,
$D_i\ge0\Rightarrow Q_i\ge0$ and $Q_i>0\Rightarrow D_i>0$.
Without the other selected player require $P_i\le0$.
An alleged witness on $S=\{a,b\}$ needs a positive passive numerator
somewhere, hence at least one active member. That member has $Q_i>0$,
so $D_i>0$ and $P_i>0$, forcing the other active too. Both must have
negative Q on u, yet one has $D_h(u)\ge0$. This proves existence for
any two other recipient rows. The same propagation around longer cycles
is detailed in [the directed-cycle proof and census](ASTRA_FINITE_RETURN__ISOLATED_SUPPLIER_CYCLES_AND_THE_SINGLETON_CENSUS.md).
I replayed that count. In the project's labeling pairs are available
in W2, W4, W7, W9, W10, W20 and triples in W1 and W15. The same
eligibility test covers 63 of 95 tied classes up to permutation.
These counts concern the extra hypothesis that each selected player
has just one positive singleton donor. They do not settle all higher
rewards in a singleton class.

For a raw family let each selected player's passive centered receipts
against either outsider or both outsiders be nonpositive. Allow every
other passive receipt in these rows to be arbitrary. For every nonempty
rival set T prescribe $Z_i(T\cup\{i\})=\alpha_i Z_i(T)$ with
independent $0<\alpha_i<1$. All thirty receipts in the other two
rows are completely arbitrary. This is a different domain from the
[older alternating test](../revisit/TWO_UNRESTRICTED_RECIPIENTS_UNIFORM_EQUILIBRIUM.md).
For example choose the singleton comparisons on a,b to be $+3$ for
the mate and $-1$ for both outsiders, with both $\alpha_i=3/4$.
At the scheduled date of that older test use just one outsider with
hazard $1/10$, giving $P_o=-1/10$, $Q_o=-3/40$, $H_o=9/10$.
At the other date use just the mate with hazard z. Then
$P_p=3z$, $Q_p=9z/4$, $H_p=1-z$.
Choose $z=(1/36+3/40)/(3+3/40)$. This gives
$P_p+H_pQ_o=(Q_o-P_o)/H_o=1/36$, hence the old A is zero.
Its B equals $(1-H_o H_p)(1/36-9z/4)<0$. This strictly violates the
older implication for these selected rows. It does not exclude every
other equilibrium method or every relabeling after filling the free rows.

## Sources checked

The same-table reduction uses
`normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`),
`all_punishmentNormal_of_normalCore_eq_univ`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`),
`IsQuittingNormalPlayer`
(`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`) and
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`).
These declarations were inspected in their sources. No Lean checks ran.

## A stronger conclusion with consecutive stage comparisons

The following adds continuation variables but keeps both products
on one path. It adapts the [actual image minimum](ASTRA_FINITE_RETURN__TWO_CONSECUTIVE_PRODUCT_SIGNS_IN_A_SIGNED_RETURN.md)
to an arbitrary S. At every failing table, for every nonempty S and
every sufficiently small $\delta>0$, there exist $z,y,w\in K_\delta$
and two proper products u,q such that
$$
 \min_{i\in S} z_i\le0,\quad \min_{i\in S} y_i\le0,
 \quad \min_{i\in S} w_i>0.
$$
The product q is stage Nash at y with output w. Either u is stage
Nash at z with output y, or $z=y$, $\min_{i\in S}y_i=0$ and u is
blank. In the latter case u is optimal for the players of S and
need not be optimal for outsiders. In particular all active i of q
satisfy
$$
 Q_i(u)\le y_i=-D_i(q)/L_i(q)
$$
when u is stage Nash, with equality in the first comparison for
players active at both products. The inequality also holds for active
$i\in S$ in the blank exception. This implies (1) by taking k,h
at nonpositive coordinates of y,z respectively. No assertion of
strict output signs after sending $\delta$ to zero is needed.

Minimize H on $B_S=\{x\in K_\delta:\min_{i\in S} x_i=0\}$, writing
x for a minimum and c for its value. We first produce either the
blank exception followed by a strict crossing, or a stage Nash output
b with $H(b)<c$, $\min_S b<0$ and an input with nonpositive minimum
in S. If there is any nonblank root at x this follows immediately by
(2), since its output cannot be on $B_S$. Otherwise x is nonnegative.
Write I for its zeros and $J=I\cap S$. All derivatives at zeros outside
S vanish by two-sided variations, because $p-\delta\mathbf1<0$.
The same solo probe (3) and the upper endpoint tests therefore give
$|J|\ge2$, $g=\nabla_J H(x)\ge0$ and
$g^T G_{JI}\le-\mathbf1^T$. In particular g is nonzero.

Lower just J to $-t$ within $K_\delta$. The perturbed H is strictly
below c by its first derivative. Every stage Nash product at these
inputs converges to blank as $t\downarrow0$ and eventually uses only
members of I. It cannot be blank. If its output were strictly positive
throughout S, waiting would give $P_i>tL_i$ throughout J. This
contradicts $g^T P_J<0$ by the same linear expansion as in (4).
The output cannot meet $B_S$ either, proving the second alternative.

In that alternative minimize H among stage Nash outputs y from inputs
$z\in K_\delta$ satisfying $\min_S z\le0$, $H(y)\le H(b)$ and
$\min_S y\le0$. This is a nonempty compact image by closedness of the
stage Nash graph. The minimizing y has $\min_S y<0$, and thus cannot
have a blank root. Every Nash root q at y gives an output w with
strictly smaller H, forcing $\min_S w>0$ by the very same minimum.
Taking u at its chosen predecessor completes the proof. The stage
arrows here mean prepending dates. The theorem does not assert that
the input z is an equilibrium payoff of any physical tail.

## A whole-word limitation, even for exact adjacent stages

Fix any singleton matrix G admitting $\lambda\gg0$ with
$G\lambda\gg0$, any signed own levels, and any strict signs for
the 28 joining gains
$Z_i(T\cup\{i\})-Z_i(T)$ on nonempty rival sets T. Suppose each
row has at least one negative gain. Then **one completion of these
data satisfies even the stronger adjacent test simultaneously for
every S**. Its z and y are strictly negative in all coordinates, w is
strictly positive in all coordinates, both products have full support,
and all three vectors strictly exceed centered punishment. No claim of
a sure-root exclusion or of a counterexample is made for the completion.

Here is the order of choices. First fix G and a suitable $\lambda$.
Write $a_i=(G\lambda)_i>0$ and
$b_i=\sum_{j<k,\ j,k\ne i}\lambda_j\lambda_k>0$. Give every row
passive centered receipt $-1$ against its three rivals and a common
within-row value $B_i$ against each rival pair. Use hazards
$u=t\lambda$ and $q=t\lambda/2$ with small $t>0$.
First calibrate $B_i$ so $P_i(u)=0$. This is a linear solve with
coefficient $t^2 b_i+O(t^3)>0$ and constant term $t a_i+O(t^2)$.
Thus $B_i=-a_i/(t b_i)+O(1)$ and
$$
 P_i(q)=t a_i/2+(t^2 b_i/4)B_i+O(t^2)=t a_i/4+O(t^2)>0.
$$
Fix t so all hazards are interior and all these inequalities hold.

Now choose finite signed increments in the given orthant such that
the expected **negative** increment $d_i$ is strictly positive at
both u and q. Simply take magnitudes one except on one negative entry
per row and increase that magnitude enough, since both products give
each nonempty rival set positive probability. Multiply all increments
by $\eta>0$ and retune $B_i$ so
$$
 P_i(u)=\eta d_i(u)-\eta d_i(q)/L_i(q).
$$
The active receipts are always their corresponding passive values
plus the prescribed scaled increments. Thus $D_i=\eta d_i$ identically.
For fixed t the coefficients of the retuning are nonzero constants,
so $Q_i(q)>0$ for all sufficiently small positive $\eta$ by the
strict calibration at zero. The signs of the 28 gains never change.

Take $z_i=-\eta d_i(u)/L_i(u)$ and
$y_i=Q_i(u)=-\eta d_i(q)/L_i(q)$. These are strictly negative.
Every owner is indifferent at u with continuation z and at q with
continuation y. The two outputs are y and $w=Q(q)\gg0$. All three
vectors dominate punishment strictly for sufficiently small $\eta$,
since the sure rival triple permits at most $-1/2$ in centered units,
whereas z and y tend to zero. The vectors are in the physical box
by the reward bound and the small choice of $\eta$.

This covers every word outside the
[strict sure-opening baseline](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md#exact-strict-baseline)
on the hard branch. Indeed if every joining gain in some row is
positive, fixing that player to quit gives an inward face. Take an
ordinary equilibrium for its three respondents on that face. The
fixed owner cannot gain by waiting at punishment continuation since
it would lose on every nonempty rival set and cannot gain on blank.
The hard singleton matrices have a strictly positive inverse column
by the [singleton reduction](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
Perturb its positive vector to $G^{-1}(e_j+\epsilon\mathbf1)$ for
small $\epsilon>0$ to get the required $\lambda$.

Thus (1) and even the displayed adjacent tests on their own cannot
exclude a single additional strict word at arbitrary magnitudes.
A discriminating next test is to require these witnesses on a table
that also excludes every sure root, with the pre-first state itself
obtained by actual Nash stages from a nonnegative contact. Neither
property follows from the raw-sign construction. In particular two
consecutive all-negative states may be unavailable after an initial
contact. A proof of incompatibility would exploit the dynamics
discarded by the last two products.
