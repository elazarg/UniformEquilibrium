# A leaf degree forces a four-player-date and reciprocal-race return

Use the hard strict W2 singleton matrix in the labels of the
[reciprocal-core calculation](../revisit/RECIPROCAL_CORE_AT_RANK_FOUR.md).
The two cores are $1,3$, and the leaves are $0,2$. In block order leaves,
cores, write
$$
 M=G_{LL}-G_{LK}G_{KK}^{-1}G_{KL}.
$$
Assume the hard Schur signs: strictly negative diagonal, strictly positive
off-diagonal, negative determinant. These are precisely the signs used
below. The [forward-race construction](ASTRA_RECIPROCAL_ARM__A_DECAYING_CORE_RACE_AFTER_A_FOUR_PLAYER_DATE.md)
gives the definitions of the geometric arm and its finite truncations.

Here are sufficient raw tests. For core $i$ with mate $j$ set
$g_i=G_{ij}>0$, $J_i=Z_i(13)>g_i$, $p_j=g_i/J_i$. With $x=(x_0,x_2)$
the two leaf hazards at the distinguished date, let $Q_i^-(x),Q_i^+(x)$
denote the core's Quit offer with its mate forced respectively to Wait and
Quit. Require negative participating rewards on nonempty leaf-only rival
sets and positive participating rewards whenever the mate acts. Thus
$Q^-_i<0$ for $x\ne0$, $Q^-_i(0)=0$, $Q_i^+>0$ throughout. Set
$$
 q_j=-Q_i^-/(Q_i^+-Q_i^-).
$$
The two core hazards are now defined continuously over the whole leaf
square, vanish at blank, and are proper elsewhere. Require on every rival
set involving at least one leaf that the passive reward to core $i$ equal
$k_i$ times its participating reward against that set. (The fixed negative
leaf singletons determine the corresponding participating pair entries.)
Require $d_i=k_iJ_i/g_i-1>0$ and
$t_j=d_i q_j/(1-q_j)<1$ on the square. At the distinguished date $Q_i=0$
by construction and $P_i+H_i g_i t_j=0$, with the latter identity valid
even on a sure-leaf face. Indeed $P_i=(1-x_0)(1-x_2)q_j(g_i-k_iJ_i)$
and $H_i=(1-x_0)(1-x_2)(1-q_j)$.

For a leaf $h$ write $Q_h,P_h,H_h$ for its immediate offer, passive
contribution, and rival survival at this date. Let $A_h(z)$ denote its
passive exit contribution over the entire forward race at remaining
attempt probabilities $z$, obtained from $V_h(z)$ in the linked
construction by putting its terminal value zero. Write $S(z)=(1-z_1)(1-z_3)$
and $Q_h^{\rm arm}(z)$ for the offer against core hazards $p_jz_j$.
Require, at all $x\ne0$, the four corner inequalities
$$
 A_h(z)+S(z)Q_h\ \ge\ Q_h^{\rm arm}(z),
 \qquad z_j\in\{0,t_j\},\quad h=0,2.
$$
These are semialgebraic table tests: the universally quantified variables
range over a fixed square and the denominators are positive. In particular
they do not require a given equilibrium or any selected nonzero root.

**A forced nonblank root.** Use the continuous reduced fields
$$
 F_h=P_h+H_h A_h(t)-(1-H_h S(t))Q_h.
$$
A root of $x-\operatorname{clip}_{[0,1]^2}(x-F(x))$ has precisely the leaf
incentives needed at the distinguished date, including on a boundary.
Indeed away from $x=0$ write
$$
 U_h=\frac{x_h Q_h+(1-x_h)(P_h+H_h A_h(t))}
 {1-(1-x_h)H_h S(t)} .
$$
The denominator is positive by the proper core hazards. The difference
of the Wait offer and Quit offer at $U_h$ is $F_h$ divided by that
denominator. Hence $U_h\ge Q_h$ at each such root, and replacing $Q_h$
by $U_h$ in the corner guard only improves it. Bilinearity then protects
all the intermediate dates. The two core values equal zero at the
distinguished date and equal $g_i z_j$ on the arm. The finite truncation
proof applies verbatim even if a leaf is quiet or sure: every player still
has a positive rival hazard at the distinguished date.

At blank $q_j,t_j=O(\|x\|)$. The core passive equalities to first order
give $G_{KL}x+G_{KK}(q+t)=O(\|x\|^2)$. The leaf field to first order
is $G_{LL}x+G_{LK}(q+t)$, since the last term in $F_h$ is second order.
Consequently $F(x)=Mx+O(\|x\|^2)$. The homogeneous leaf
complementarity problem has only zero by the nonzero diagonal and
invertibility. Its local degree is $-1$: after a small strictly positive
target perturbation $\min(x,Mx-\epsilon{\bf1})=0$ only full support
is possible (a singleton's active diagonal is negative), and
$M^{-1}\epsilon{\bf1}>0$ with determinant sign negative. The mean-value
residual near zero equals $\min(x,F(x))$ componentwise because upper
clipping is inactive. Normalization gives the same degree for the nonlinear
field. The whole cube projection has ambient degree one by homotoping
the bounded clipped term to zero on a large ball, extending $F$ outside
the cube via clipping its input if necessary. In using such an extension
all zeros remain inside the cube and the same homogeneous isolation and
positive-target index argument apply there. Thus the remaining index is
two and at least one nonblank root exists. This proves an original uniform
equilibrium at each fixed table meeting the conditions. The proof does
not require the burst to have four proper hazards.

**The test can give a robust solution with a failed stationary core pair.**
The following gives open sets in each fixed hard singleton fiber, even
though the proportionality test used on the full closed square is an
equality. Let $k_i=1+\varepsilon$, $J_i=(1+\varepsilon)g_i$, for small
positive $\varepsilon$. Give core $i$ negative participating rewards when
only leaves act against it, taking for each single leaf $\ell$ the
required $G_{i\ell}/k_i$ and a fixed negative amount against both leaves.
Give it positive participating rewards when the mate acts, bounded away
from zero. Impose the passive proportionalities. The functions $q_j$
depend continuously on $\varepsilon$ down to zero; there are positive
constants independent of small $\varepsilon$ such that
$c\|x\|_\infty\le q_j\le C\|x\|_\infty$ and $1-q_j\ge c$. This follows
from bounded strict negative values for nonempty leaf subsets and bounded
strict positive mate-present values. Hence $t_j\le C'\varepsilon q_j$.
These formulas and the leaf field have continuous limits at
$\varepsilon=0$ (the arm has $t=0$).

Initially give the leaves all higher participating rewards one and bounded
higher passive rewards, say zero. In each leaf row raise by $L$ its two
passive rewards for both cores present (with or without the other leaf),
and by $(1+\gamma)L$ its participating reward when the two cores but not
the other leaf are present. Write $v$ for the other leaf hazard. On the
upper face $x_h=1$ the coefficient of $L$ in $F_h$ is at least
$$
 q_1q_3[1-(1+\gamma)(1-v)(1-H_hS(t))].
$$
The additional arm-passive term is nonnegative. At $\varepsilon=0$ the
continuous factor $(1-v)(1-H_h S(t))$ has maximum strictly less than
one: for $v>0$ this follows from $1-v<1$ and at $v=0$ both cores are
proper and $S=1$. Also $q_1q_3$ is bounded below on this face. Choose a
common small fixed $\gamma>0$, then a fixed finite $L$ large enough to
make every upper-face field strictly positive. Increase $L$, if necessary,
so at the stationary pair the leaf's Quit offer strictly exceeds its
perpetual Wait value for all sufficiently small $\varepsilon>0$. Indeed
$p_1,p_3\to1$ and the limiting difference has coefficient $\gamma>0$
on $L$. All these strict inequalities persist for small $\varepsilon$.

At every nonblank $x$ the four-player-date offer $Q_h$ is at least the
probability of a nonempty rival set, hence at least $\max(q_1,q_3)$.
With the finite $L$ now fixed, the absolute sizes of both $A_h(z)$ and
$Q_h^{\rm arm}(z)$ on the whole rectangle are at most a constant times
$\varepsilon\max(q_1,q_3)$, uniformly in $x$. For sufficiently small
positive $\varepsilon$, the guard with $S(z)Q_h$ is therefore strictly
satisfied on the entire nonblank square. This verifies the tests without
tuning any leaf equality.

Finally the nonblank index lies in a compact region separated from both
blank and the upper faces: there are no upper-face roots because the
corresponding $F_h>0$. Isolate the nonblank root set in this region by
an ambient open neighborhood. Near its zeros the core hazard formulas
for $Q_i=0$ remain smooth on the leaf cube. Without imposing the
proportionality equalities, use the general formula
$t_j=-P_i/(H_i g_i)$ there. Both $H_i>0$ and strict $0<t_j<1$ have
uniform margins on the compact root set. The strict arm guards have
uniform margins there as well. Thus unrestricted small perturbations of
higher rewards preserve a nonzero index in the isolating neighborhood,
and each of its roots still gives a physical equilibrium by the construction.
The ratios, the leaf tests and the Schur signs do not supply the required
guards on arbitrary W2 tables.
