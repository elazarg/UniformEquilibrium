# A positive physical price without any stationary return

At every hard fixed singleton matrix, there are open families of original four-player games with strictly positive regret over all stationary profiles, compulsory collisions on an actual date in all sufficiently accurate profiles, and an original nonstationary uniform-equilibrium payoff. In these same games an absorbing private calendar yields a positive centered payoff and four strictly positive debts satisfying the strict harmonic inequality. All-Continue is the only Nash opening at every price in the entire box between its prescribed payoff and its true unilateral caps. This holds at every hard choice of singleton magnitudes in the 21 strict and 95 tied classes, assuming some positive original own level. The open families in higher rewards extend to full-dimensional neighborhoods of the indicated centers. The argument does not put that calendar at a global debt minimum.

There is also a near-zero version on 17 literal printed strict matrices, including W2, W3 and W12. On the original zero-participation completion a two-date physical calendar has arbitrarily small strictly positive payoff with only all-Continue as its Nash opening. This version uses the local matrix test below. The [fixed-singleton nonstationarity and collision certificates](../revisit/SHARP_SPARSITY_FOR_COMPULSORY_GRAND_EXITS.md#both-requirements-occur-on-all-116-singleton-sign-classes), [fixed-magnitude theorem](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) and [positive physical-hull criterion](ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL.md) supply the starting games and explain why the choice of physical source matters. These are statements in ordinary mathematics.

## A sufficient matrix test for the obstruction

There are four players. Center every finite exit reward at the recipient's own singleton reward and write the hollow singleton matrix as $G$. Assume that at least one original own level is positive, every singleton column contains a negative entry, $G$ is invertible and $\min(x,Gx)=0$ only at zero (coordinatewise minimum). Use any completion with zero centered participating rewards, including the grand outcome, and suppose the native stationary passive field has no nonzero stationary comparison solution. Explicit completions satisfying these assumptions and giving the two positive behavioral gaps above are independently certified at each printed matrix. The same fixed-magnitude construction is available on every hard singleton matrix as in the [classification](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md).

Suppose a vector $v\gg0$ satisfies $d=G^{-1}v\gg0$ and the inhomogeneous complementarity test
\[
 x\ge0,\qquad v+Gx\ge0,\qquad x_i(v+Gx)_i=0\ (i=0,1,2,3)
 \quad\Longrightarrow\quad x=0.                                   \tag{1}
\]
For small $h>0$, prescribe independent first-date hazards $h d_i$, then all quit on the next date. The centered payoff $u(h)$ satisfies $u(h)=hv+O(h^2)\gg0$. The singletons give the displayed linear term, all collisions on the first date have probability $O(h^2)$, and the sure grand pays zero. No obedience assumption on this two-date calendar is used.

On an arbitrary head $q$, let $P_i(q)$ be the unconditional passive award to $i$ on a nonempty rival exit if it waits and $H_i(q)=\prod_{j\ne i}(1-q_j)$. The immediate award for Quit is zero, for every set of rivals. Thus the Wait-minus-Quit difference at the prescribed continuation is
\[
 F_i(q,h)=P_i(q)+H_i(q)u_i(h)
         =(Gq)_i+h v_i+O(\|q\|^2+h\|q\|+h^2).
\]
At a Nash head this difference is nonnegative if $q_i<1$ and nonpositive if $q_i>0$. Suppose, along $h\downarrow0$, that nonblank Nash heads exist. A limiting head satisfies the stationary comparisons for the passive field $P$, so it must be blank. Near blank all hazards are proper or zero, hence $F\ge0, q_i F_i=0$. Write $r=\|q\|_\infty>0$. If $r/h\to\infty$, normalize by $r$ and extract $q/r\to x$. The result violates the homogeneous singleton test since $\|x\|_\infty=1$. If $r/h\to0$, all $F_i/h\to v_i>0$, forcing blank. The remaining subsequence has $q/h\to x\ne0$ and solves (1), also impossible. Accordingly blank is the only Nash head at each $u(h)$ for all sufficiently small $h>0$.

Fix one such $h$ and the actual two-date calendar. Both $u(h)\gg0$ and uniqueness of blank persist under small perturbations of *every* reward. Indeed $F(0,h)=u(h)\gg0$, so a whole neighborhood of the blank cube vertex strictly favors Wait even after small perturbations of the game and assigned continuation. Off that neighborhood the compact cube has positive minimum one-stage regret by uniqueness. Stationary regret changes by at most twice the sup-norm table change, and the lower bound on the probability of a collision in any sufficiently accurate profile persists by the same estimate. Lowering all nonsingleton participating rewards by a sufficiently small common positive amount yields a center at which all its nonsingleton participating rewards are strictly negative in centered units. A full-dimensional open neighborhood of this center satisfies them and all preceding conclusions. The original fixed-target uniform existence here is supplied by supportwise lowness and the absorbing translation theorem. The blank-only calculation by itself makes no equilibrium assertion about its two-date input.

## Exact certificates on the printed matrices

Every principal submatrix of size at least two in the next table is invertible. For a support $S$ of size at least two set
\[
 x_S=-G_{SS}^{-1}v_S,\qquad
 c_S=\min\bigl(\{(x_S)_i:i\in S\}\cup
 \{v_k+G_{kS}x_S:k\notin S\}\bigr).
\]
A negative $c_S$ excludes that support. A singleton support is impossible since its diagonal is zero and its offset is strictly positive. The last column strictly excludes all eleven larger supports on each matrix. The strictly positive second-to-last column gives the physical small hazard in every coordinate. All entries use the literal printed labeling of the [witness array](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).

| Printed witness | $v$ | $\min_i (G^{-1}v)_i$ | $\max_{\#S\ge2} c_S$ |
| --- | --- | --- | --- |
| 1 | (1,1,2,1) | 3/7 | −1/5 |
| 2 | (2,4,3,7) | 1 | −1/2 |
| 3 | (1,2,2,1) | 2 | −1/2 |
| 4 | (3,1,1,4) | 16/3 | −2/9 |
| 5 | (2,1,1,1) | 6 | −1/2 |
| 6 | (1,1,1,1) | 7/4 | −1/4 |
| 7 | (1,3,1,4) | 4/3 | −1/3 |
| 8 | (1,2,1,1) | 1/2 | −1/2 |
| 11 | (1,2,1,1) | 3 | −1/7 |
| 12 | (1,3,2,1) | 1 | −1/3 |
| 13 | (2,2,1,1) | 14/5 | −1/5 |
| 15 | (1,1,2,1) | 1/7 | −1/3 |
| 16 | (1,2,1,1) | 3 | −1/3 |
| 17 | (2,1,1,1) | 1 | −1/2 |
| 18 | (1,1,1,1) | 4 | −1/6 |
| 19 | (1,2,1,1) | 1 | −1/3 |
| 21 | (2,1,1,1) | 5/4 | −2/3 |

For instance W2 gives $d=(6,13/2,1,4)$. In increasing size and lexicographic order the eleven $c_S$ equal
\[
 -1,-4,-1/2,-3/2,-7/4,-1,\quad -4,-1,-14,-1/2,\quad-13/2.
\]
All entries can be reproduced by ordinary rational elimination separately for the eleven displayed principal systems. The strict margins also hold throughout an open neighborhood of each listed matrix. For arbitrary magnitudes the abstract test (1) remains a sufficient criterion, conditional on the indicated stationary exclusion for the zero-participation completion.

The result separates a sufficient condition on *all* positive physically attained continuations from the stronger information at a positive global debt minimum. It leaves open whether a minimizing source at its actual prescribed payoff always gives a nonstationary return when all standard stationary constructions fail. No such minimum is asserted for the two-date input. The semantic interface inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean command was run.

## A change of passive rewards at every hard singleton matrix

Take any four-player singleton data with some positive original own level, no continuous singleton path, and minimum-map degree one at the origin. These are the exact singleton conditions for compulsory nonstationarity and collisions. The fixed-magnitude theorem gives a zero-participation completion with no nonzero stationary comparison solution. The matrix is invertible and has a strictly positive inverse column. Hence there is a probability vector $w\gg0$ with $Gw\gg0$, by perturbing that positive column's image into the open positive orthant and normalizing. In fact such $w$ form a relatively open set of the simplex. This argument includes the tied matrices of the theorem. [Literal matrix construction and inverse-column source](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md)

For $A>0$ multiply each original centered passive award on a nonempty opposing set $T$ by $A^{|T|-1}$. Leave all centered participating awards zero, and keep the original own levels. For a physical head $q$ define $D_j=1-q_j+Aq_j$, $q'_j=Aq_j/D_j$. The product probability of a specific rival set $T$ at $q'$ equals its probability at $q$ times $A^{|T|}/\prod_{j\ne i}D_j$. This includes the empty set and all faces of the cube. The new Wait-minus-Quit advantage in row $i$ at $q$ and default $v$, multiplied by $A/\prod_{j\ne i}D_j$, is exactly the old advantage at $q'$ and default $Av$. The coordinate change is a bijection preserving all active, quiet and sure faces. At zero it preserves the lack of nonblank stationary comparison solutions. Each scaled table still has a positive stationary gap by the same fixed-singleton argument at vanishing hazards, and the collision requirement still follows from its zero participating entries and the absence of a singleton path.

On the old table, for any fixed compact set of defaults $v$ inside the strictly positive orthant, all-Continue is the only Nash head at $Av$ for all sufficiently large $A$, uniformly over this compact set. To see this, suppose there are nonblank Nash heads along $A\to\infty$. With $M$ a bound on the old passive awards, every active owner has $AH_i v_i\le M$ and $P_i\le0$. After extraction some owner is always active, so one of its rivals tends to sure. Calling this latter owner $j$, the bound for $j$ forces a second owner to tend to sure. For every owner whose limiting hazard is below one,
\[
 AH_i= AH_j\,\frac{1-q_j}{1-q_i}\longrightarrow0.
\]
Its Wait comparison passes to the original field $P_i\ge0$. Every owner having positive limiting hazard satisfies $P_i\le0$ by its Quit comparison. Thus the original zero-price passive field would have a nonzero stationary comparison solution with at least two sure players, a contradiction. The preceding exact coordinate change gives the uniform blank-only conclusion on the scaled game. In particular one may use the physical default $Gw$, realized by serial solo dates giving each singleton exit its mass $w_j$. All scaled games have the same centered singleton awards.

## A physical positive box with four debts and strict harmonic inequality

We strengthen the choice of source at every matrix just considered. The first construction below works with the unscaled singletons alone, so its limiting prices are fixed before choosing $A$. Write $a=Gw\gg0$, with $\sum_iw_i=1$, and $b_i=a_i/(1-w_i)$. Independent exponential clocks with relative rates $w_i$ give prescribed native payoff $a_i$ and deletion payoff $b_i$ for waiting forever. At any finite deadline the passive average before that deadline is $b_i$ times the probability of a rival exit by then. The immediate award on survival is zero in this diffuse description, so $b_i$ is the full cap. This construction is only used to choose prices, and a discrete physical realization with strict margins is given below. Its debts $e_i=b_i-a_i$ satisfy $e_i/b_i=w_i$.

Prepend just owner $j$ with probability $p>0$ on a new date. For sufficiently small $p$, Wait strictly maximizes every full-cap offer at the new head, since every $b_i$ is positive. At $j$ the cap is unchanged and the assignment is $(1-p)a_j$. For $i\ne j$ the new cap and payoff are $(1-p)b_i+pG_{ij}$ and $(1-p)a_i+pG_{ij}$. At zero the derivative in $p$ of the sum of the four debt-to-cap ratios is
\[
 h_j=1-w_j-\sum_i \frac{w_iG_{ij}}{b_i}.
\]
It has weighted mean zero since $Gw=a$ and $a_i/b_i=1-w_i$. There exists an admissible $w$ for which some $h_j$ is strictly negative. Otherwise all $h_j$ would vanish on the nonempty relatively open set of admissible frequencies. To verify that this is impossible, use unnormalized positive variables $z$, $s=\sum_i z_i$, and put $w=z/s$. Multiplying $h_j$ by $s$ gives the rational function
\[
 s-z_j-\sum_i\frac{z_i(s-z_i)G_{ij}}{(Gz)_i}.
\]
Some row $i$ has both positive and negative entries. Indeed every row has a positive entry by the existence of $Gw\gg0$. If there were no negative entry in the matrix, a pure singleton law would be a continuous singleton path. In that mixed row choose a column $j$ with $G_{ij}\ne0$. The linear form $(Gz)_i$ is proportional to neither $z_i$ nor $s-z_i$, and no other row form is proportional to it by invertibility. On multiplying by the product of all row forms, then restricting to its hyperplane $(Gz)_i=0$, the only surviving polynomial is
\[
 -z_i(s-z_i)G_{ij}\prod_{k\ne i}(Gz)_k .
\]
It does not vanish identically on that hyperplane. Thus this $h_j$ cannot vanish on the whole admissible open set. Some admissible $w$ has a nonzero vector of derivatives, and its weighted mean then supplies a strictly negative component, possibly at another column. Choose that owner and a fixed sufficiently small $p>0$. The resulting limiting payoff $a'$ and caps $b'$ remain strictly positive, all debts remain strictly positive, and $\sum_i (b'_i-a'_i)/b'_i<1$.

Choose a compact box inside the positive orthant containing the entire product $\prod_i[a'_i,b'_i]$ in its interior. Choose a finite sufficiently large $A$ for the preceding blank-only theorem on this larger box. On this now fixed scaled game, use proper stationary hazards $\tau w_i$ on the tail following the one solo date. Absorption by rivals is geometric after every single deletion. As $\tau\downarrow0$, the tail's assigned payoff tends to $Gw$ and its optimal cap tends to $b_i$. Indeed the one-date rival passive average divided by rival exit probability tends to $(Gw)_i/(1-w_i)>0$. It is the full cap for late $\tau$, since the immediate centered offer is zero at every deadline and the same rival law recurs after a blank. The prescribed value is its passive receipt times $1-\tau w_i$, divided by the total one-date absorption probability, giving the asserted assignment limit. The exact head recursions converge to those just computed. Consequently for sufficiently small fixed $\tau$ this actual discrete calendar has all four debts strictly positive, strict harmonic inequality and its entire payoff-to-cap box inside the blank-only region. It uses an ordinary private solo date followed by an individually absorbing product tail. All original signed level translations are therefore valid under every unilateral change.

At this fixed physical calendar every payoff and every full unilateral cap is continuous in all the table entries. Each behavioral payoff changes by at most the sup-norm perturbation, uniformly also over deviations. Uniqueness of blank is uniform on the slightly larger positive price box, by compactness away from the blank together with strict Waiting near it. Thus all the new properties survive a reward neighborhood. A small decrease of all nonsingleton participating entries within this neighborhood gives strictly negative centered participating entries at its center, and a smaller open neighborhood has the supportwise-low existence property as well as the two behavioral gaps. This selects a nonstationary original uniform-equilibrium payoff on the family but makes no claim that the displayed charged calendar realizes it. In particular the actual strong Pareto minimum used by the positive-hull proof remains a stronger source condition than strict harmonic inequality, positive assignments and the absence of any nonblank Nash opening on the entire physical box.

## The physical refusal guard and recurrent proper joint dates

The same families exclude every physical sure opening, even when the other three players can choose arbitrary mixed responses and the continuation after refusal is unrestricted. On the unperturbed zero-participation game, forced immediate Quit on the date after refusal guarantees the player exactly its own original singleton reward against every rival strategy. Each native cap is therefore nonnegative on any physical tail. If a one-date Nash row at such caps has sure owner $j$, its rivals' comparisons do not depend on any continuation. Lowering $j$'s default to zero can only favor its prescribed Quit. The row would then be a nonblank zero-default Nash row, which the original passive stationary comparison exclusion forbids.

Here is a quantitative version at any date of an approximately optimal original profile. Continuation caps lie in a fixed bounded box and, at the zero-participation center, are nonnegative. The maximum one-date best-response gain has a strictly positive minimum on the compact set of sure rows times that box. Continuity extends this exclusion to a neighborhood of the sure faces, of the cap box, and of the original table. Under such a table perturbation every physical cap is bounded below by the minimum of the participating awards, including the own singleton. This is at least the negative of the centered perturbation size. Consequently there are constants $\eta>0,\gamma>0$ on a smaller reward neighborhood such that on any tail of original terminal regret at most $\eta$ every hazard of its first row is at most $1-\gamma$. Indeed the one-date best-response gain priced at the true next caps is bounded by that player's complete tail regret, by the Bellman recursion. This also rules out exploiting an off-path threat below the physical refusal cap. [General sure-face and restart argument](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#stage-comparisons-and-sure-openings)

Fix a table in this neighborhood that also retains the compulsory collision bound. There are $c>0$ and $e_*>0$ such that any profile of terminal regret at most $e_*$ contains a date with unconditional simultaneous first-exit probability at least $c$, with $e_*\le c\eta$. Its pre-date survival is at least $c$. Following the prescription to that cutoff and deviating thereafter bounds conditional regret by $e_*/c$, so all four hazards on that date are at most $1-\gamma$. At least two are at least $c/6$, by the union bound over the six pairs. Survival through the selected date is at least $\kappa=c\gamma^4>0$. The specified constants may always be decreased so that $\kappa<1$.

Apply the same statement to the conditional profile just after each selected date. For every integer $k\ge1$, original terminal regret at most $e_*\kappa^{k-1}$ gives $k$ distinct dates in increasing physical order, each having at least two hazards in $[c/6,1-\gamma]$ and all four at most $1-\gamma$. At the $j$th such date the unconditional probability of a simultaneous first exit is at least $c\kappa^{j-1}$. Inductively, full survival at the preceding cut is at least $\kappa^{j-1}$ and dividing the original regret by that survival justifies the restart. Thus as regret tends to zero the number of such physical dates is at least logarithmic in the reciprocal of the regret on every one of the hard singleton matrices. Distinct dates of a periodic calendar can share a phase. This counting statement does not bound the period from below. Together the examples require an original nonstationary method even when every sure physical opening and every Nash head on the displayed strict-harmonic box other than blank is excluded.

## All four singleton exits at every hard W9 and W11 magnitude

At every hard singleton matrix in either of these two strict sign classes, the preceding open families can also require that **each** of the four singleton exits has probability at least $d>0$ on every sufficiently low-regret profile. Their prescribed original payoffs stay a positive distance inside the four-dimensional exit hull. Here the calibration can again keep the exact original singleton entries and any signed own levels with at least one positive coordinate.

Use printed labels. For a triple $S$ assign one sign at each $i\in S$ to its passive award $a_{i,S-i}$ and use these signs for the three weights in the full-magnitude triple certificate. The following orders assign the magnitudes $M^2,M,1$, respectively, for sufficiently large $M$. The last column gives an owner who sees both rivals' singleton entries and their joint passive entry with the same strict sign.

| Matrix and omitted owner | Passive signs in increasing order inside the triple | Order of weight magnitudes | Deletion owner |
| --- | --- | --- | --- |
| W9, 0 | $-,+,-$ | $3,1,2$ | 3 |
| W9, 1 | $+,-,-$ | $2,3,0$ | 2 |
| W9, 2 | $-,-,+$ | $1,0,3$ | 1 |
| W9, 3 | $-,+,-$ | $0,2,1$ | 0 |
| W11, 0 | $-,+,-$ | $2,3,1$ | 2 |
| W11, 1 | $-,+,-$ | $3,2,0$ | 3 |
| W11, 2 | $-,-,-$ | $1,0,3$ | 1 |
| W11, 3 | $-,+,-$ | $0,2,1$ | 0 |

In each of the three singleton columns on each triple the first nonzero weight times the corresponding matrix entry is positive. Hence the signed column sums are strictly positive for large $M$, independent of the magnitudes once $M$ is chosen for the given matrix. The full weight $l=G^{-\mathsf T}\mathbf1$ has signs $(+,+,+,+)$ on hard W9 and $(+,+,-,+)$ on hard W11, by the [forced inverse-column signs](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). Give the passive rival triple of $i$ the sign of $l_i$. Every triple has a positive passive pair award, except the W11 triple omitting 2, where the omitted owner's negative passive triple excludes the sure triple.

For clarity, on each mutually negative pair list the two outsider signs in increasing order of outsiders. On W9 these are $(-,+),(+,-),(-,+),(+,-)$ on $01,02,13,23$ respectively. On W11 they are $(-,-),(+,-)$ on $01,02$. In every case there is a negative outsider award and an outsider award whose sign agrees with the corresponding $l_i$. These are precisely the sign choices needed in the [fixed-magnitude completion proof](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md#constructing-the-higher-rewards). Increase the magnitude of a matching outsider entry on each mutually negative pair to make its full weighted coefficient positive. At every other pair use the signed small entries of that proof. Its triple and full identities now exclude every nonzero stationary comparison. Applying the large positive passive scale $A$ above preserves all these signs and the nonstationarity conclusion.

Apply the [deletion test for possible first quitters](../exports/ALL_FOUR_FIRST_QUITTERS_AND_UNBOUNDED_JOINT_DATES.md#a-necessary-test-on-the-identities-that-can-quit-first). The necessary positive-own and no-sure-at-punishment conditions hold. The solo blocking margin is strictly positive because each column has a negative outsider and all participating pair awards are zero at the center. In a limiting low-regret law the set $B$ of possible first quitters has at least two members, each with positive singleton mass. If $B$ has two members, either member sees just one nonzero same-sign rival outcome. If $B$ has three members, the last column above supplies the owner. In either case all nonempty passive rewards of this owner on $B-i$ have the same strict sign, and all its forced participating rewards against these opponents are zero. The deletion comparison therefore rules out that $B$. The signs and strict joining comparisons persist on a sufficiently small reward neighborhood. It follows by compactness that every owner has singleton first-exit probability bounded below by a positive constant at all sufficiently small regrets on the stated open families.

The singleton exit payoffs are affinely independent. In centered coordinates their affine hull is $l^{\mathsf T}v=1$. The grand pays zero at the center and lies strictly below this plane. At a rival triple omitting $i$, only its passive recipient $i$ has a nonzero native reward, of sign $\operatorname{sign}(l_i)$. The passive scale multiplies it by $A^2$, so the triple lies strictly above the plane for all sufficiently large $A$. These strict comparisons also survive small table perturbations, translating the plane with the four singleton rewards when needed. Thus no supporting hyperplane of the exit hull contains all four singletons. Every limiting low-regret law gives all four positive mass, and perpetual survival vanishes by the positive own level. Its assigned payoff is interior. Compactness gives a positive uniform distance for all sufficiently accurate profiles on each fixed table. These are whole-magnitude examples in W9 and W11, while arbitrary choices of their higher rewards remain open.
