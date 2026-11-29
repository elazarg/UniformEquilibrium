# Four three-clock equilibria away from a recurrent grand exit

On every hard W9 singleton matrix, fix any thirty-six nongrand higher rewards,
leaving free each player's passive reward on the opposite matched pair.
Once those four remaining rewards are sufficiently large independently,
**every vector of four grand rewards** admits an original stationary
equilibrium. Each of four three-player equilibria
protects a half-space of grand prices. Their overlap with the pure grand
equilibrium covers the remaining corner. At the constructed central table
there is no attainable sure opening. An additional equilibrium has four
players mixing on the same recurrent date. Decreasing any nonempty set of
its grand awards creates regret bounded below throughout a neighborhood of
that opening, independently of the continuation chosen by all four players.
The three-clock construction repairs this loss elsewhere. This is ordinary
mathematics awaiting review. Arbitrary nongrand rewards on W9 remain open.

## Setting the nongrand awards

The four players have mates in two disjoint pairs. Fix any centered singleton
matrix with positive mate entries, strictly negative crossed entries, and
strictly positive inverse. The necessary inverse-column conditions on W9
reduce the class question to these matrices. Each original own singleton
level is arbitrary. A three-mover solution below permits one literal Never.
Each unilateral deviation still faces geometric rival absorption. Replacing
the waiter by a sufficiently late finite deadline gives arbitrarily small
regret on the all-four-finite carrier. The declarations inspected were
*sSup_range_quittingTerminalPayoff_update_eq_pureTime* in
[BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)
and *quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors*
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
[Singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

Permute columns by mates and divide each row by its positive diagonal
entry, obtaining $I-K$ with $K\ge0$ irreducible. Its inverse is positive.
The Perron eigenvalue satisfies $0<\rho<1$, since multiplying
$(I-K)w=(1-\rho)w$ by the positive inverse forces $1-\rho>0$.
Undo the mate permutation on the positive Perron vector to obtain reference
odds $x^*$, scaled until every $x_i^*>1$. In normalized odds
$y_i=x_i/x_i^*$ divide all centered rewards of row $i$ by
$G_{i,\bar i}x^*_{\bar i}$. The linear coefficients of its passive receipt
divided by rival blank probability are now 1 at the mate and
$-a_{il},-a_{im}$ at the crossed rivals, with $a_{il}+a_{im}=\rho$.
Put
$$
 s=1-\rho,\qquad C=(1+\rho)/2,\qquad b_{il}=C-a_{il}.
$$
The two $b$'s in each row lie strictly between zero and one and add to one.

## Four independent opposite-pair rewards suffice

Fix the other thirty-six nongrand higher entries arbitrarily. Write $D_i$
for the coefficient in normalized odds of the passive opposite matched pair
in row $i$. Fix a prospective waiter $j$, its mate $k$, and the other
pair $l,m$. Of the four prices, only $D_k$ enters the three-player subgame
on $k,l,m$. The opposite pairs of $l,m$ contain $j$.

Set $t=1/D_k$ and give $k,l,m$ normalized odds $tZ,tU,tV$ respectively.
For positive $t$ use the three exact stationary equations
$P_i/H_i-(1-H_i)Q_i/H_i=0$ in that subgame. Divide them by $t$.
They extend smoothly to zero, with limiting equations
$$
 V=a_{lk}Z,\qquad U=a_{mk}Z,\qquad UV=a_{kl}U+a_{km}V.
$$
Indeed every unpriced passive pair contributes $O(t^2)$ before division
and every passive triple $O(t^3)$ or zero. Each active immediate Quit
offer is $O(t)$ since its own singleton is centered at zero and its
nongrand participating awards are fixed. The multiplier $1-H_i$ is
$O(t)$. The priced term in row $k$ is exactly $tUV$. The positive solution
has $Z=a_{kl}/a_{lk}+a_{km}/a_{mk}$ and the first two displayed equations
give $U,V$. It is nonsingular because the remaining scalar equation has
a simple nonzero root. Thus for all sufficiently large $D_k$ the original
three-mover game has an exact positive proper stationary equilibrium
near these scaled odds. Its three prices $D_i$ for $i\ne k$ never enter.

For every $D_j\ge0$, dropping its nonnegative contribution gives the lower
bound
$$
 \liminf_{D_k\to\infty} D_k\,P_j/H_j
 \ \ge\ Z-a_{jl}U-a_{jm}V
 \ =\ Z(1-a_{jl}a_{mk}-a_{jm}a_{lk})>0
$$
uniformly in $D_j$, since $a_{jl}+a_{jm}=\rho<1$ and each crossed
magnitude is less than one. Now $(1-H_j)/t$ tends to
$x_k^*Z+x_l^*U+x_m^*V>0$. Its Never receipt $W_j=P_j/(1-H_j)$ is
therefore uniformly bounded below by a positive constant. Its immediate
Quit receipt at grand award zero is $Q_j^0=O(t)$, and its grand coefficient
is $h_j=\prod_{i\ne j}q_i=\Theta(t^3)$. Neither depends on $D_j$.
At any signed grand award $R_j\le (W_j-Q_j^0)/h_j$, the permanent waiter
obeys and this three-mover solution solves the original game. Only $R_j$
appears in this test. Against each player's fixed rivals every deadline
interpolates between its immediate Quit and Never offers by geometric
absorption; the three movers equalize them by construction.

For all $D_k$ sufficiently large the allowable $R_j$ exceeds $j$'s fixed
passive triple award, uniformly for all $D_j\ge0$. Apply this argument
for each choice of $j$. If any owner weakly prefers its passive triple
to the grand award, choose that owner as waiter. Otherwise the pure grand
coalition is an equilibrium. This covers arbitrary grand prices and all
sufficiently high $D_k$ independently. The thresholds may depend on the
singleton data and the thirty-six fixed entries. Uniform tail convergence
for the four finite-horizon deviation tests follows from the geometric
bound, giving the stationary terminal vector as one fixed uniform target.

For a single designated $j$ the same proof allows $D_j\ge-\eta D_k$
and $R_j\le\eta D_k^3$ simultaneously, for some fixed $\eta>0$.
The removed adverse part of $D_k f_j$ is at most
$\eta(UV+o(1))$; reducing $\eta$ retains a positive Never margin and
then dominates its grand offer. The other two opposite-pair prices and
the other three grand rewards are unrestricted, including arbitrarily
negative values. In particular at any fixed table it suffices to send
one of its four opposite-pair awards to positive infinity. The existing
[shrinking-root and two-recipient exterior](../exports/TWO_SIGNED_REWARDS_FROM_A_SINGLETON_MATRIX.md)
already treat single-price limits and two passive prices on the same pair
with bounds on the remaining rewards by their corresponding powers of the
price scale. Here the quiet owner changes with the original grand vector,
so that all four grand rewards can vary without any scale restriction.

## A completion with a recurrent four-player opening

For the remaining claims take a common large number $B$. Set all centered nonsingleton participating
rewards to zero initially. Choose the passive pair and triple awards via
their coefficients in normalized odds. The opposite matched pair has
coefficient $B$, the pair of the mate and crossed player $l$ has coefficient
$A_{il}=-s-B b_{il}$, and the rival triple has coefficient $s$. A coefficient
of $T$ is its normalized monetary award times $\prod_{h\in T}x_h^*$.
With mate $k$ and crossed rivals $l,m$, the polynomial $f_i=P_i/H_i$ is
$$
 y_k(1+A_{il}y_l+A_{im}y_m+s y_l y_m)
       -a_{il}y_l-a_{im}y_m+B y_l y_m.
$$
Here $P_i$ is the unconditional passive receipt from nonempty rival sets
and $H_i$ is rival blank probability. With a sure rival, the sign of the
passive receipt is obtained by taking its leading odds coefficient. At the
central table every forced Quit pays centered zero, so Wait-now followed
by Quit-next earns exactly the passive receipt for any off-path response.

## Replacing any one clock by permanent waiting

Fix the quiet player $j$, write $k$ for its mate and $l,m$ for the crossed
pair. Give $k,l,m$ normalized odds $Z/B,U/B,V/B$. At $1/B=0$ the three
proper indifference equations, multiplied by $B$, are
$$
 V(1-b_{lk}Z)=a_{lk}Z,\qquad U(1-b_{mk}Z)=a_{mk}Z,
 \qquad UV=a_{kl}U+a_{km}V .
$$
On $0<Z<1/C$ the first two equations give strictly increasing positive
$U,V$, both rising from zero to one since $a_{hk}+b_{hk}=C$.
The remaining equation is $a_{kl}/V+a_{km}/U=1$. Its left side decreases
from infinity to $\rho<1$, with strictly negative derivative. The resulting
three-variable root is nonsingular by these eliminations. At finite large
$B$ the equations are smooth perturbations in $1/B$ (add $-sZV/B$ and
$-sZU/B$ to the two left sides respectively). They yield three proper
hazards and exactly zero passive receipts in the three active rows.

The limit of the quiet player's $Bf_j$ is
$$
 L=Z(1-b_{jl}U-b_{jm}V)+(a_{kl}-a_{jl})(U-V).
$$
Put $p=a_{mk},q=a_{lk},h=1-CZ,d=a_{kl}-a_{jl}$.
Then $U=pZ/(h+pZ)$ and $V=qZ/(h+qZ)$. Factoring out
$Zh/[(h+pZ)(h+qZ)]$ leaves
$$
 h+Z(b_{jl}q+b_{jm}p)+d(p-q).
$$
This affine function of $Z$ is positive on $[0,1/C]$. At zero it is
$1+d(p-q)>0$. At the other endpoint it equals
$q(b_{jl}/C-d)+p(b_{jm}/C+d)$. Both coefficients are positive, since
$$
 b_{jm}/C+d=(C-\rho)/C+(1/C-1)a_{jl}+a_{kl}>0
$$
and interchanging $l,m$ gives the first. Thus $L>0$. The quiet player's
Never return $W_j=P_j/(1-H_j)$ stays bounded below by a positive constant
as $B$ increases. Indeed $Bf_j\to L$, $H_j\to1$, and
$B(1-H_j)\to x_k^*Z+x_l^*U+x_m^*V>0$.

Active movers see zero whenever they quit and their Wait-forever returns
are zero. Every finite deadline interpolates between these two returns
by geometric rival absorption. The quiet player's immediate Quit at grand
award $R_j$ gives $R_jh_j$ where $h_j=\prod_{i\ne j}q_i=\Theta(B^{-3})$.
Its best response is Never whenever $R_j\le T_j=W_j/h_j$. No grand award
enters the three movers' comparisons since their rival $j$ waits. There
are four separate physical equilibria on their respective price half-spaces.
Each $T_j$ grows proportionally to $B^3$ while the corresponding passive
triple award is fixed. For large $B$ all four thresholds exceed those
awards. If every $R_j>T_j$, all four quitting at date one is an equilibrium.
These cases exhaust $\mathbb R^4$.

This whole-fiber conclusion persists on a nonempty open neighborhood of
the forty nongrand data. At fixed sufficiently large $B$ the three active
equations in each restricted game are nonsingular. The general stationary
indifferences $P_i-(1-H_i)Q_i=0$ have the same invertible derivative at the
constructed root as the three displayed equations, up to nonzero row and
variable scalings. Small perturbations give four nearby proper three-clock
roots. Each new threshold is $(W_j-Q_j^0)/h_j$, where $Q_j^0$ omits the
grand award. Its strict margin above the passive triple persists. These
open sets allow both signs of perturbations in every nongrand coordinate.
The fixed uniform target of each solution is its stationary terminal payoff,
by the uniform geometric rival survival bound for every replacement.

## Why the central completion has no sure opening

The exclusion applies to limits of vanishing-regret openings. A person
using Quit with positive probability needs $P_i\le0$ in the limit, by
the two-date test above. In the presence of a sure rival its two actions
pay exactly zero and $P_i$. A quiet player then needs $P_i\ge0$ and a
proper player needs $P_i=0$. These necessary conditions pass to limits
also when a sole sure owner has an arbitrary punishment tail.

Suppose $j$ is sure. If its mate $k$ is quiet, both crossed players
strictly prefer Quit since their singleton and mate-plus-cross coefficients
against $j$ are negative. Then $j$ prefers withdrawing to their positive
opposite matched pair. If $k$ is sure, both crossed players prefer waiting
by their positive opposite-pair and triple receipts, and $j$ prefers its
mate's singleton. Thus $k$ is proper. With $z,u,v$ the normalized odds of
$k,l,m$ respectively, its indifference is
$$
 K_k(u,v)=1+A_{kl}u+A_{km}v+suv=0
$$
with the leading-coefficient convention at infinite odds. When $l,m$
are finite, their signs favoring Wait are the signs of $d_l+e_lv$ and
$d_m+e_mu$, where $d_l=Bz-a_{lj}$ and $e_l=A_{lj}+sz$, and likewise
for $m$.

Three sure owners are impossible. The fourth must wait since its passive
triple is positive, and a sure player facing the opposite matched pair
then strictly prefers withdrawal. If exactly two are sure, they must be
crossed, say $j,l$. Their mates $k,m$ are proper by the preceding argument
applied to each sure player. Indifference of $k,m$ gives $v=-A_{kl}/s$
and $z=-A_{mj}/s$. The waiting receipts of $j,l$ have signs respectively
given by
$$
 -a_{jl}+Bv+(A_{jl}+sv)z,\qquad
 -a_{lj}+Bz+(A_{lj}+sz)v .
$$
Their sum multiplied by $s/B^2$ tends to
$b_{kl}(1-b_{lj})+b_{mj}(1-b_{jl})+2b_{kl}b_{mj}>0$.
They cannot both be sure at sufficiently large $B$.

Consider a sole sure $j$. Both crossed players cannot wait by $K_k(0,0)=1$.
If $l$ waits and $m$ mixes, then $z=a_{mj}/B$ and $v=-1/A_{km}$.
The Wait sign of $l$ tends to
$a_{mj}-a_{lj}-b_{lj}/b_{km}<0$, since
$a_{mj}-a_{lj}<C-a_{lj}=b_{lj}$ and $b_{km}<1$.
The exchanged case is identical. Thus all three rivals are proper, and
their indifferences give
$$
 v=\frac{Bz-a_{lj}}{s+B b_{lj}-s z},\qquad
 u=\frac{Bz-a_{mj}}{s+B b_{mj}-s z}.
$$
For large $B$ positivity places $z$ between the numerator and denominator
zeros of each fraction. Along a putative sequence $B\to\infty$, $K_k=0$
implies either $\max(u,v)=O(B^{-1})$ or $\min(u,v)\ge cB$ on a
subsequence, since $B\min(b_{kl},b_{km})\max(u,v)\le1+suv$.

In the small case the fractions give $z=O(B^{-1})$. Limiting scaled
variables $Z=Bz,U=Bu,V=Bv$ satisfy $b_{kl}U+b_{km}V=1$ and
$Z=a_{lj}+b_{lj}V=a_{mj}+b_{mj}U$. Hence $U-1=(Z-C)/b_{mj}$ and
$V-1=(Z-C)/b_{lj}$ have the same sign. Thus $U=V=1$ and $Z=C$.
The scaled waiting receipt $Bf_j$ tends to $1-\rho>0$, contradicting
sure Quit. In the large case the fractions force $z$ bounded above and
below by positive multiples of $B$. Dividing $f_j$ by $Buv$ and
subtracting $zK_k(u,v)=0$ in its numerator yields
$$
 1+(b_{kl}-b_{jl})z(1/v-1/u)-a_{jl}/(Bv)-a_{jm}/(Bu).
$$
The fractions give $z(1/v-1/u)=b_{lj}-b_{mj}+o(1)$.
The resulting limit is positive because the two differences of $b$'s
have absolute value less than one. This excludes the last case. Finiteness
of the labels gives one common sufficiently large $B$.

## A recurrent opening that no continuation repairs locally

At this central table $f_i(r\mathbf1)=s r(r-1)^2$ in all four rows. Thus
normalized odds $y=\mathbf1$ give an additional proper stationary equilibrium
with zero centered payoff and a positive grand probability on every reached
date. Each finite deadline and Never is optimal. In a neighborhood there
are positive weights $\lambda_i(y)$ bounded below, summing to one, with
$\lambda(y)^\top f(y)\ge0$. Indeed the derivative at $\mathbf1$ has zero
own entries and zero row sums. Its mate entry is $1-s-B<0$, and its
crossed entry at $l$ equals $-a_{il}+B b_{im}>0$. After permuting columns
by mates its negative is an irreducible graph Laplacian. It has rank three,
right kernel spanned by the ones vector and strictly positive left kernel.
Write $y=r\mathbf1+u$ with $\sum_i u_i=0$. Average the derivative between
$r\mathbf1$ and $y$, restricted to this three-dimensional space. By
continuity its three columns remain independent with continuous positive
normalized left annihilator $\lambda(y)$. Integration gives exactly
$\lambda(y)^\top f(y)=s r(r-1)^2$.

Lower the grand award by $v_i\ge0$ in each row's monetary units.
Immediate Quit against the opening now pays centered $-v_i h_i$.
Wait-now followed by Quit-next pays at least $P_i-H_i v_i$ for every
possible continuation. The difference divided by $H_i$ is at least
$$
 f_i(y)+v_i\left(\prod_{k\ne i}x_k-1\right).
$$
All odds products exceed one by a common positive margin near the opening.
The positive weighted average in blank-normalized units is bounded below
by a positive constant times $\sum_i v_i$. At the selected row $i$, full
regret is at least its own hazard times the difference of its full best
Wait offer and immediate Quit. Indeed its assigned payoff is at most its
mixture of immediate Quit and best Wait. Hazards and blank probabilities
are uniformly positive on a sufficiently small closed neighborhood. Restoring
the monetary units changes only the constant. Every calendar opening in
this neighborhood therefore has maximum regret at least $c\sum_i v_i$,
independently of the decrements and of all four subsequent clocks.

The [nearest completion](ASTRA_NEAREST_COMPLETION__ORIGINAL_DEADLINES_AT_RECURRENT_GRAND_EXITS.md)
is selected under failure of the original game. Here original existence
is explicit, so this recurrent source does not meet that global hypothesis.
The example shows why local repair cannot follow from a proper recurrent
grand date, optimal Never and absence of sure openings alone. The
[matched fold](ASTRA_MATCHED_FOLD__A_NEUTRAL_MODE_ON_EVERY_SINGLETON_FIBER.md)
uses two pair dates. The [two-anchor whole-price test](ASTRA_CHILD_INDEX__WHEN_A_SINGLETON_MATRIX_CAN_FORCE_A_GRAND_EXIT.md#selecting-the-two-anchors-for-every-signed-grand-reward)
produces a sure opening, which the central table here excludes. What
restriction on the four restricted-game equilibria follows if the original
game actually fails and all these repairs are unavailable?
