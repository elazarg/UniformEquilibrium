# A period-uniform rare-entry test at a proper W2 core pair

Use the reciprocal owners $1,3$ and let $h=0$ enter, with $k=2$ quiet.
Write $G_{ij}$ for centered singletons and $J_i=Z_i(13)$ for each core.
Assume $J_i>G_{ij}>0$, where $j$ denotes its mate. The equilibrium core
pair has opposing hazard $p_j=G_{ij}/J_i$. At this pair require strict
waiting by $k$ and indifference by $h$. Vary only $Z_h(h1)$ by an additive
price $v$ from that tie. The payoff change to $h$ from immediate Quit at
the original pair is $c v$, where $c=p_1(1-p_3)>0$. All prices below use
the original table plus this one real change.

For a stationary leaf hazard $s$ near zero, solve the two core indifference
equations for $p_j(s)$ near $p_j$, with $p_j(0)=p_j$. Each equation depends
only on its opposing core hazard and $s$. For stationary rival survival
$H_i$, immediate Quit offer $Q_i$ and passive payment $A_i$ from nonempty
rival sets, use $(1-H_i)Q_i-A_i=0$. At $s=0$ this is
$p_j(p_jJ_i-G_{ij})=0$ and its derivative at the positive root is
$G_{ij}>0$. Thus both response functions exist and are analytic. Write
$$
 L(s,v)=Q_h(s,v)-A_h(s)/(1-H_h(s))
$$
on this branch, and $D=\partial_s L(0,0)$. This number uses finitely many
entries at the given table. The following alternatives concern a strict
sign of $D$.

* If $D<0$, all sufficiently small positive prices have an exact stationary
  equilibrium with all three $0,1,3$ active. Indeed $L(0,0)=0$,
  $\partial_v L(0,0)=c$ and $s'(0)=-c/D>0$ on the local zero. The quiet
  leaf's strict guard persists. Every unilateral replacement encounters
  geometric rival absorption, giving the original signed uniform payoff.
  The original pair itself solves every $v\le0$ because the entering leaf
  stays quiet and all other payoffs are independent of its price.
* If $D>0$, there is a fixed neighborhood of the original hazards excluding
  exact equilibria on **every finite period** for all sufficiently small
  positive prices, as long as $k$ is quiet. Neighborhood size is independent
  of period and of the fraction of dates where $h$ acts. In fact sufficiently
  near the pair $k$ strictly prefers waiting throughout against all the
  varying clocks, so requiring $k$ quiet does not restrict a nearby
  equilibrium. This alternative does not exclude calendars that leave
  the neighborhood.

Here is the uniform estimate. Write $s_n$ for the hazard of $h$ in phase
$n$, $p_j+x_n$ for that of core $j$, and $T$ for forward shift of phases,
with cyclic indexing. Each proper core obtains its immediate Quit offer
in each phase and is indifferent to waiting. The exact equation is
$$
 Q_i(n)-A_i(n)-H_i(n)Q_i(n+1)=0.
$$
The linearization in $x$ at the constant pair is $J_i[I-(1-p_j)T]x$;
indeed $Q_i=p_jJ_i=G_{ij}$ there. The remaining linear part is
$a_i s_n+b_i s_{n+1}$ for fixed constants. The inverse of the displayed
operator has norm at most $1/(J_i p_j)$ in both the sum and supremum
norms, by the geometric shift series. On a neighborhood of radius $e$ the
remainder at phase $n$ is bounded by a fixed constant times
$e(|x_n|+|x_{n+1}|+s_n+s_{n+1})$, by bounded second derivatives. Absorb
the $x$ terms for small $e$. For each core this gives
$$
 \sum_n|x_n|\le C\sum_n s_n,\qquad
 \sum_n x_n=p_j'(0)\sum_n s_n+O(e\sum_n s_n).
$$
The second identity follows by summing the linearized equation; the
constant-mode coefficient is precisely the stationary derivative by
differentiation at constant $s$. All constants are independent of period.

Let $W_n$ denote the entering leaf's payoff of Never. It satisfies
$W_n=A_h(n)+H_h(n)W_{n+1}$; here its rivals are just the two cores.
Their survival is uniformly below one. The same geometric inverse bound
and bounded derivatives show that the variation of $W$ from its constant
baseline in sum norm is at most $C\sum_j\sum_n|x_{j,n}|$ and in sup norm
at most $Ce$. Linearizing the recursion, then summing phases, gives the
constant-mode stationary derivative of $A_h/(1-H_h)$ applied to the
core hazard sums, with remainder $O(e\sum_n s_n)$. The same argument for
the immediate offer is direct. At the perturbed price its added term is
$v(p_1+x_{1,n})(1-p_3-x_{3,n})$, differing in sum from $Ncv$ by at most
$C|v|\sum_n s_n$ for period $N$. Hence
$$
 \sum_n [Q_h(n,v)-W_n]
 =Ncv+D\sum_n s_n+O((e+|v|)\sum_n s_n).
$$
When $D>0$, small $e,|v|$ make this sum positive for $v>0$. In an exact
equilibrium the entering leaf has positive Wait probability in every phase;
therefore its cap obeys the Wait recursion on every phase and equals the
unique bounded solution $W$. Every immediate advantage in the sum would be
nonpositive, a contradiction. For leaf $k$, its Never recursion is likewise
uniformly stable under sup-norm perturbations of the three rivals, and the
immediate offer is continuous in the current rival hazards. Its old strict
guard consequently persists at every phase, even if its own clock was not
initially assumed quiet. Backward iteration with geometric rival absorption
bounds every deadline by Never, strictly at each finite stopping date.
Every phase has positive prescribed reach in the proper neighborhood.

The local positive-price construction involves a third actual first quitter
at the perturbed original table. The opposite slope requires some macroscopic
hazard change in a periodic equilibrium; it does not settle arbitrary
completions or imply a sign for the slope from W2 singleton entries alone.

In fact the unfavorable slope excludes any infinite exact physical calendar
that stays in this neighborhood, including every eventually trapped
equilibrium suffix with positive reach. On phases $1$ through $N$ use the
same core recursion in forward order, now with end value $x_{N+1}$ bounded
by $e$. Its geometric contribution to the sum norm is at most $C e$.
Absorbing the small nonlinear remainder gives
$\sum_{n=1}^N |x_n|\le C(e+\sum_{n=1}^N s_n)$.
In summing the linearized equations the shift leaves a boundary difference
bounded by $2e$ for both hazards. The analogous Never-payoff recursion has
bounded endpoint deviation $Ce$ by uniform geometric rival absorption on
the infinite tail. Thus the price comparison summed through $N$ has the
same error as above plus $O(e)$ independent of $N$. Its positive $Ncv$
term diverges while the small relative error on the nonnegative hazard sum
is absorbed by $D$. This contradicts the necessary nonpositive comparison
at every materially reached date.

Both strict signs can occur with any fixed W2 singleton magnitudes. Hold
the two pair ratios properly inside the cube and impose the strict quiet
guard for 2 and tie for 0 by choosing their free entries. Modify the passive
entries $Z_3(01)$ and $Z_1(03)$ separately, holding the corresponding
participating entries fixed. The coefficient of each in its core's
stationary residual derivative in $s$ is minus the positive mate hazard,
so the two hazard tangents can, for example, be set to $p_1'(0)=1$ and
$p_3'(0)=0$. Put $B(s)=1-H_h(s)$ on this resulting stationary branch.
Shift $Z_0(13)$ by $L$ and $Z_0(013)$ by $L/B(0)$. The original tie
persists, but its slope shifts by
$L p_1 p_3 B'(0)/B(0)^2$, where $B'(0)=1-p_3>0$. This changes neither
the two core response functions nor the strict guard of 2.
