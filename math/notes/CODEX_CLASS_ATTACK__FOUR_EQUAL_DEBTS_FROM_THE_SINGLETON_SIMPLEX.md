# A physical four-debtor saddle reached from the singleton simplex

Suppose a four-player native quitting table has positive infimum $A$ of total unrestricted terminal regret over absorbing private profiles. Suppose also its hollow singleton matrix $G$ is $R_0$ and its homogeneous minimum map has nonzero degree at zero, and no singleton column is nonnegative. These conditions apply to every potentially failing strict singleton class. Given arbitrary positive debtor units $c_0,\ldots,c_3$, there is one absorbing physical limit with prescribed payoffs $u_i$, full caps $b_i$ and
$$
 b_i-u_i=L c_i,\qquad L\ge A/\sum_i c_i,\qquad
 u_i>0,\qquad \sum_i Lc_i/b_i\le1 .
$$
The state is a limit of finite Nash grafts over explicit diffuse singleton races. The probability forced at any one head can be prescribed to be arbitrarily small throughout the stacks. All four individual clocks can be taken surely finite on each physical approximant. The result concerns a new minimum of the largest *smallest* scaled debt in complete families of grafts. The earlier [harmonic inequality](../revisit/GENERIC_SCREENED_ROOT_EXCLUSION_AND_SINGLETON_MASS_COLLAR.md) concerns a minimum of the *largest* individual debt over unrestricted states. The [physical two-debtor saddle](CODEX_CENSUS_AUDIT__BALANCED_SADDLE_ON_A_PHYSICAL_TWO_DEBTOR_BRIDGE.md) supplied the forced-floor method underlying this construction. This is a necessary condition under positive gap, not an existence theorem for a full singleton class.

The [singleton degree necessity](../../UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean), declaration `finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff`, supplies degree one on the hard branch. The negative-column requirement follows from the singleton homogeneous exit. A positive absorbing native gap would give a hypothetical counterexample after uniformly raising the own levels, by [signed native transfer](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md). Row scaling by a positive constant leaves physical comparisons intact. It suffices to prove the formula in units $c_i=1$, using the scaled total gap or the lower bound $A/\sum_i c_i$ at a state where all scaled debts agree.

## The entire simplex of physical boundary data

For $z\in\Delta^3$ use the zeros of
$$
 E_z(y)=\min(y,Gy-z).
$$
They are nonnegative, satisfy $Gy\ge z$, and satisfy $(Gy)_i=z_i$ at positive $y_i$. The $R_0$ property bounds all these zeros uniformly, even along the parameter homotopy from target zero: divide a proposed unbounded sequence by its norm and extract a nonzero homogeneous complementary vector. On a ball containing all such zeros, the degree is therefore the nonzero homogeneous degree and each fiber is nonempty. Each solution at a simplex target has strictly positive sum, and has at least two positive coordinates since otherwise its nonzero column would be nonnegative. Compactness gives uniform positive lower bounds on its sum and second-largest coordinate. On the matched class the elementary choice $y=G^{-1}z$ is already continuous and strictly positive, but the argument does not require a selection.

Let $p=y/\sum y_i$. The races with independent geometric hazards $\varepsilon p_i$ give the carrier state
$$
 u_i=(Gp)_i,\qquad b_i=\max(0,(Gp)_i/(1-p_i)).
$$
Indeed the prescribed conditional exit law tends to the singleton lottery $p$, and every replacement faces a positive rival rate. Every finite deadline interpolates the immediate Quit offer and the Never payoff. Both formulae follow by evaluating these endpoints. Any inactive owner's clock can be made finite far in the tail after truncating the geometric clocks; every unilateral replacement still faces another active clock, so the changes in prescribed payoffs and full caps tend to zero. Thus the state belongs to the compact closure $K$ of actual absorbing payoff–cap pairs and to its four-finite subcarrier. If $z_i=0$, then either $y_i=0$, or $(Gp)_i=0$. In both cases $d_i=b_i-u_i=0$, using $Gp\ge0$. This is the boundary condition used below.

For one head $q$ let $Q_i$ be the native immediate Quit offer, $P_i$ the unconditional passive reward from nonblank rival exits, $H_i$ the rival survival and $\alpha=\prod_i(1-q_i)$. The actual child $(u,b)$ gives parent
$$
 u'_i=q_i Q_i+(1-q_i)P_i+\alpha u_i,\qquad
 b'_i=\max(Q_i,P_i+H_i b_i).
$$
Both are continuous in the child and hazards and preserve the four-finite subcarrier by actual prefixing.

## Finite stacks with an equal-debt output

Fix any $0<\delta<1/2$ and constants $0<t_1<t_2<1$. A stack starts from the entire simplex family. Each successive head is an ordinary Nash row at continuation $v=u+t(b-u)$, where $t\in\{t_1,t_2\}$, using action-probability intervals $[\ell_i,1]$. Each floor is a continuous function of the current physical state, at most $\delta$, and zero whenever the minimum debt is zero. Zero floors are permitted. One can restrict to the specific largest-debtor floor functions used below. For each stack take *all* simultaneous solutions for its finitely many heads and axis-target root, and their actual resulting outputs. These form a nonempty compact family. Every simplex face $z_i=0$ retains $d_i=0$ through the stack: its floor is zero, the assigned continuation of $i$ is its true payoff and cap, and its optimal head action gives no new debt.

Each finite stack has an output where all four debts agree, even if its Nash or complementarity solution sets are disconnected. To prove this solve the coupled residual in $y,z$ and all the heads. Include $E_{\pi(z)}(y)$, with $\pi$ Euclidean projection to $\Delta^3$, and include $z-\pi(z-d^{\rm out})$. For each head use its coordinate residual
$$q_i-\operatorname{proj}_{[\ell_i,1]}(q_i+Q_i-P_i-H_i v_i).$$
Here $d^{\rm out}$ is the physical output after the full stack. All physical recursions precede the corresponding head. The functions can be extended continuously outside the true axis-solution set for the degree calculation. For instance compute the seed using $y_+$ with its sum denominator bounded below by half the established minimum, and bound each denominator $1-p_i$ below by half the true minimum on the solution set. Clip head inputs used in recursions to the unit cube. All such extensions agree at actual zeros. Use a large open ball for $y$ and open boxes strictly containing the simplex and all head cubes. Homotope each simplex or head projected output to a fixed point of its simplex or cube, and homotope $\pi(z)$ in $E$ to a fixed simplex point. Every zero stays off the domain boundary by boundedness of $y$ and the projection ranges. At the endpoint the degree is the nonzero degree of the single fixed-target residual times the degrees of identity translations. Thus the coupled residual has a zero. At that zero the simplex projection gives a common value of $-d_i$ on its positive coordinates and a weakly smaller value off the support. Any zero coordinate has $d_i=0$ by the face property, forcing all debts to vanish in that case. Positive gap excludes this, so $z$ is interior and all four debts agree. This simultaneous-equation argument was suggested by CODEX_CENSUS_AUDIT.

For each stack let its height be the largest output $D=\min_i d_i$, and let $L$ be the infimum of the heights over the finite stacks, including the empty one. Every height is at least $A/4$ in native units by the equal-debt output. With scaled debts it is at least $A/\sum c_i$ by the same equality at an output in the original units. The seed gives a finite upper bound.

## A stable limiting state and the four physical caps

At an unconstrained Nash head the actual debt satisfies
$$
 d_i'\le [H_i(1-t)+\alpha t] d_i\le[1-t(1-\alpha)]d_i .
$$
Indeed the full cap at $b_i$ exceeds the stage cap at $v_i$ by at most $H_i(b_i-v_i)$, and the prescribed payoff decreases by exactly $\alpha(v_i-u_i)$ when using the actual child. Imposing floors $\ell_i\le s$ adds at most $Cs$ to each bound on this bounded native table, because a constrained maximizing mixed action loses at most $s$ times the bounded difference of its two offers.

For $s\downarrow0$, $s<\delta$, take a stack of height at most $L+s^3$. Append an unconstrained head at $t_1$, then a constrained head at $t_2$. At the latter head choose a continuous cutoff $\chi(D)$ zero at $D\le L/3$ and one at $D\ge2L/3$. Give each owner floor $s\chi(D)p_i$, where
$$
 p_i=\frac{(d_i-\max_j d_j+s^2)_+}{\sum_k(d_k-\max_j d_j+s^2)_+}.
$$
The denominator is at least $s^2$. Since the resulting longer stack has height at least $L$, select a full history with final minimum at least $L$. By compactness extract limits of the inputs and outputs of the last two heads and of their hazards. The original input has $D\le L+s^3$. The contraction bound through both heads, with additive $Cs$ only on the last, gives limiting input minimum $L$ on each and both limiting heads blank. At the first blank Nash head $u_i+t_1d_i\ge0$, hence $b_i\ge0$ and the actual blank output equals its input. Denote this common limiting input by $(u,b)$. At the second head every $u_i+t_2d_i\ge(t_2-t_1)L>0$. Thus, for sufficiently large indices, each owner strictly prefers Wait there, both at the assigned head continuation and at the true cap. Its actual probability is exactly the floor $s p_i$ and the cutoff equals one.

If the maximum and minimum input debts of the second head differ by at least $s^2$, one minimum owner has zero hazard. Its true output debt is exactly $\alpha d_i$. The input minimum is at most $L+s^3$ by the first contraction, and $1-\alpha=s+O(s^2)$ because $\sum p_i=1$. Thus its output is strictly below $L$, a contradiction. Every input debt is therefore at most $L+s^2+s^3$, and they all converge to $L$. For each owner its exact output debt is
$$
 d'_i=\alpha d_i+s p_i(P_i+H_i b_i-Q_i).
$$
The factor in parentheses tends to $b_i$. Since $d_i'\ge L$ and $d_i\le L+s^2+s^3$, extracting the four limiting proportions gives $p_i b_i\ge L$ for every $i$. All proportions are strictly positive and each is strictly below one. Consequently $b_i>L$, $u_i>0$, and $\sum_i L/b_i\le1$. This proves the claimed equal-debt state for each fixed $\delta$. Taking $\delta\downarrow0$ and extracting again gives one state approached by stacks with all per-date floors tending to zero. No bound on the sum of the floors or the lengths of the stacks is used.

The prescriptions, full caps and grafts in this argument are those of one physical carrier limit; no correlation between different source laws is introduced. Individually small floors may accumulate over an unbounded number of dates. Thus the conclusion does not turn the whole history into an exact-Nash prefix or the terminal law into an original equilibrium.
