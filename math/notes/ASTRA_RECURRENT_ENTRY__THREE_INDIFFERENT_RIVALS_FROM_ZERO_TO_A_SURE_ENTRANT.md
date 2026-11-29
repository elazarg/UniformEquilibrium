# Three indifferent rivals from a rare entrant to a sure entrant

Independently reviewed ordinary mathematics for four-player quitting games. At every hard magnitude of W1, W3, W4, W11 and W12 there is an entrant and a choice of directions for six passive pair rewards with the following property. Start with any finite original table. Sufficiently far along the selected ray, the original game has a uniform-equilibrium payoff. All eleven higher receipts of the entrant can be chosen arbitrarily even after the threshold is set. The six prices change rewards in the three other rows. Existence at an arbitrary position on the ray, including its starting point, remains open.

## The six receipts and the stopping comparison

Let $Z_i(S)=r_i(S)-r_i(\{i\})$ on each nonempty first coalition, and let $G_{ij}=Z_i(\{j\})$. Assume $G$ is invertible and has a strictly negative inverse column at $h$. Write $C=I-\{h\}$, and fix any order of its three players. For $i,j\in C$, $i\ne j$, the selected entry is $Z_i(\{h,j\})$. Thus $i$ is passive on this pair. At a price $\lambda\ge0$ add $\lambda L_{ij}$ to this entry. Keep the singleton matrix fixed throughout. The direction $L$ can be chosen using only $G$ and the three native joining payoffs $J_i=Z_i(\{i,h\})$ for $i\in C$. The threshold may depend on the base data in the three rows of $C$. It is independent of all higher receipts of $h$ and of all four signed own levels.

The negative inverse column itself supplies a hostile foreign singleton for $h$, by the strict weighted inequality below. The census forces a negative inverse column in the five classes just named. The construction also works at any other matrix satisfying the displayed matrix hypotheses. [Inverse-column census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#negative-inverse-columns-and-reference-rewards-of-both-signs) · [Independent review of the construction](../feedback/ASTRA_RECURRENT_ENTRY__THREE_INDIFFERENT_RIVALS_FROM_ZERO_TO_A_SURE_ENTRANT__BY_CODEX_PRICE_SIMPLEX.md)

At a stationary vector of quitting hazards, let $P_i$ be the unconditioned native receipt from a nonempty rival exit when $i$ waits, $H_i$ the probability all rivals wait, and $Q_i$ the forced Quit offer. Use $F_i=P_i-(1-H_i)Q_i$. Whenever $H_i<1$, Never pays $P_i/(1-H_i)$, and the payoff from any deterministic deadline is between this and $Q_i$. A mixed private clock averages these deterministic offers. A proper mixer is obedient when $F_i=0$, and a sure entrant when $F_h\le0$. Every constructed profile in the main case has three positive proper rival hazards and a positive entrant hazard. Consequently every deletion gives geometric absorption, and restoring the signed own levels adds the same constant under every replacement. The stage average converges uniformly over unilateral deviations by the geometric bound, or one may apply `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`. [Terminal selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

Put $x=-G^{-1}e_h>0$, $b=x_C/x_h>0$, and $g=G_{Ch}$. The principal block $G_{CC}$ is invertible since its determinant is $\det(G)(G^{-1})_{hh}\ne0$. In particular

$$
G_{CC}b=-g,\qquad G_{hC}b=-1/x_h<0.
$$

If $g-pJ\ge0$ entrywise at some $0<p\le1$, use the stationary singleton-$h$ prescription up to a long cutoff, with hazard $p$. Every rival prefers waiting against that stream, since its normalized immediate Quit is $pJ_i$ and its Never value is $g_i$. At the cutoff punish refusal by $h$ using a hostile rival $k$ who draws uniformly from a subsequent long stretch of dates. A replacement by $h$ then receives at most its own level plus $O(1/n)$ on a stretch of length $n$, as it can tie $k$ with probability at most $1/n$. Every other unilateral replacement reaches the changed tail with probability at most the chance that $h$ survived the cutoff. Thus the singleton target is attained to arbitrary terminal accuracy for all signed own levels and all prices. We may choose any direction in this case.

## A matrix choice that keeps all three rivals mixing

Write $A=G_{CC}\operatorname{diag}(b)$, $y_0=-g=A\mathbf1$, $y_1=J-g$, and $y(p)=(1-p)y_0+py_1$. In the remaining case $y_1$ is nonzero and is not a nonpositive multiple of $y_0$. Otherwise $y(p)=0$ for some $0<p\le1$, giving the singleton test above. There exists a vector $\ell$ with

$$
\ell^\mathsf T y_0>0,\qquad \ell^\mathsf T y_1>0,\qquad
\operatorname{sgn}(\ell_1\ell_2\ell_3)=\operatorname{sgn}\det A .
$$

Indeed the first two strict halfspaces intersect because the two nonzero vectors do not lie on opposite rays. Choose any nonzero $d$ orthogonal to both. A full line parallel to $d$ through an interior point stays in the intersection. Choose that point generically inside the open set so that its nonconstant coordinates cross zero at distinct parameters and every constant coordinate is nonzero. The coordinate product changes sign at any one such crossing.

Let $K$ be the hollow skew matrix with cyclic forward entries one and reverse entries minus one. Put $D=\operatorname{diag}(1/\ell_i)K$. Then $D\mathbf1=0$ and $\operatorname{adj}D=\mathbf1\ell^\mathsf T/(\ell_1\ell_2\ell_3)$, as follows from $\operatorname{adj}K=\mathbf1\mathbf1^\mathsf T$. The determinant of $A+tD$ is quadratic with constant $\det A$ and quadratic coefficient $\ell^\mathsf T y_0/(\ell_1\ell_2\ell_3)$. These two coefficients have the same strict sign. Replace $D$ by $-D$ if necessary so the linear coefficient is zero or has that same sign. Thus $A+tD$ is invertible for all $t\ge0$. By the leading adjugate and determinant coefficients,

$$
(A+tD)^{-1}y_1\ \longrightarrow\
\mathbf1\,\frac{\ell^\mathsf T y_1}{\ell^\mathsf T y_0}>0 .
$$

Fix $t$ large enough that this vector is already strictly positive. Set $R=A+tD$ and $L_{ij}=R_{ij}/b_j$. For $0\le u\le1$ define $M(u)=A+utD$. It is invertible and $M(u)^{-1}y_0=\mathbf1$. Also $R^{-1}y(p)>0$ throughout $[0,1]$ by interpolation of its positive endpoints.

## The three simultaneous stationary comparisons

Prescribe the entrant's hazard $p\in(0,1]$. Use the variables

$$
w=\frac p{1+\lambda p},\qquad u=\frac{\lambda p}{1+\lambda p},
\qquad q_j=w b_j z_j\quad(j\in C).
$$

For all $i\in C$, uniformly on bounded $z$ sets and $0<p\le1$, the three comparisons satisfy

$$
\frac{F_C}{p}=M(u)z-y(p)+E_\lambda(p,z),\qquad
|E_\lambda|+\|\partial_z E_\lambda\|\le c w .
$$

To check the estimate, let $j,k$ be the two other incumbents in row $i$. The passive singleton-$h$ term after division by $p$ is $g_i+O(w)$. The singleton-$j$ term has linear coefficient $(1-p)A_{ij}/(1+\lambda p)$ on $z_j$, and the added passive pair term has coefficient $uR_{ij}$. Each still contains the factor $1-q_k=1+O(w)$. Their displayed coefficients sum to $M(u)_{ij}-wA_{ij}$. The other fixed passive pair and triple terms after division by $p$ are $O(w)$ because $w\le p$. Meanwhile $Q_i=pJ_i+O(w)$ and $1-H_i=p+O(w)$. Thus $(1-H_i)Q_i/p=pJ_i+O(w)$. The same estimates after one $z$ derivative follow by differentiating these bounded-degree products; $p$ is held fixed. All coefficients used here belong to the three incumbents.

The proposed linear solutions $z^0=M(u)^{-1}y(p)$ stay in one fixed compact box in the strictly positive orthant for all sufficiently large $\lambda$. To see this, any sequence $\lambda\to\infty$ has a subsequence with $p\to p_*$ and $u\to u_*$. If $p_*=0$ the limiting solution is $\mathbf1$. If $p_*>0$ then $u_*=1$ and the limit is $R^{-1}y(p_*)>0$. Invertibility over the compact interval gives a uniform upper bound as well.

On a fixed small closed ball about each $z^0$, the map $z\mapsto z^0-M(u)^{-1}E_\lambda(p,z)$ takes the ball into itself and has Lipschitz constant less than $1/2$ for all sufficiently large $\lambda$, uniformly in $p$, since $w\le1/\lambda$. The unique solution in the ball varies continuously in $p$ by contraction, including up to $p=1$. For $\lambda$ large its three hazards are strictly between zero and one. At each fixed such $\lambda$, letting $p\downarrow0$ gives $u,w\to0$ and $z\to\mathbf1$, whence $q_C/p\to b$.

Finally impose $h$'s actual row, with any finite higher rewards. Along this physical branch $F_h(p)/p\to G_{hC}b<0$, since $Q_h=O(p)$ and $1-H_h=O(p)$ near zero. Thus a sufficiently rare entrant prefers Quit to Never. If $F_h(1)\le0$, the branch endpoint is an exact stationary equilibrium with a sure entrant. If $F_h(1)>0$, continuity supplies $0<p<1$ with $F_h(p)=0$, giving a proper four-player equilibrium. Both conclusions use the actual table at the specified finite price. In the latter case every nonempty first coalition has positive probability on the initial date.

The procedure recomputes the three rivals' hazards together with entrant admission. The proof uses only the six displayed price directions to continue those three comparisons up to $p=1$. For an arbitrary unmodified table the continuation can encounter a singular incumbent system or lose a positive hazard; no argument here resolves such endpoints. Nearby work gives all-scale results on signed inverse columns and several types of raw reward and characterizes the limits of changing only an entrant clock against a fixed child. [All-scale signed reference results](../revisit/POSITIVE_GRAND_REWARDS_AT_EVERY_SCALE.md) · [Fixed-child estimate](ASTRA_KERNEL_CLASS__WHEN_AN_INVADING_CLOCK_CAN_REPAIR_A_THREE_PLAYER_CHILD.md) · [Strict-class reduction](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)
