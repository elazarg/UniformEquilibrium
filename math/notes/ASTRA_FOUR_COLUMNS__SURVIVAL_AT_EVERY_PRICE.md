# Four inverse columns bound every player's survival at every price

In witness order W9 has mates 03 and 12. Its canonical row masks are
$(2,1,8,4)$. The following ordinary-mathematics estimate uses arbitrary
magnitudes in that class with $G^{-1}>0$ entrywise, and arbitrary higher
rewards. The census already gives existence when a required inverse column
fails. The estimate applies in any other class with this stronger positivity.
[Sign census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

Center nonempty rewards at each owner's singleton level. Let $d_i=B_i-U_i$
be native full terminal regret, $N_i$ marginal Never, and $m=\prod_i N_i$.
Use the compact closure of the actual independent profiles' augmented
coordinates $(U,B,N,e)$, where $e_i$ is the payoff of never quitting against
the rival clocks. Write $s_i=\mathbf1^\top G^{-1}e_i^{\rm axis}$. For fixed
positive weights $w_i$ let $F(p)=\min(\sum_i w_i d_i+pm)$, $p\ge0$, and
let $A_w$ be the infimum of weighted debt over actual absorbing profiles.
Every minimizer at every $p>0$ with $m>0$ satisfies
$$
 B_i=e_i,\qquad N_i\le \frac{w_i}{w_i+p s_i}\quad\text{for every }i.
$$
These conclusions concern the same profile limit. In particular
$$
 0\le A_w-F(P)\le
 \int_P^\infty\prod_i(1+p s_i/w_i)^{-1}\,dp,\qquad P\ge0.
$$

For the first assertion apply the complete graft inequality at the chosen
minimum, using the native independent diffuse prefix-of-tail tests there.
In its first variation, with $E=\{i:B_i=e_i\}$ and any $x\ge0$, one obtains
$$
 \sum_{i\in E} w_i (Gx)_i^+/N_i
 \ge w^\top Gx+p\mathbf1^\top x .
$$
The proof only divides by $m>0$ and does not require small price or any
global lower bound on survival. Inserting each $x=G^{-1}e_i^{\rm axis}$
gives both claims. Conversely these four scalar inequalities and $E=I$
suffice for the entire first variation. Indeed $s^\top G=\mathbf1^\top$,
and $(w+p s)^\top(Gx)^+\ge(w+p s)^\top Gx$. Thus every nonnegative
singleton intensity direction is accounted for by the four tests. Even at
one and the same source, the tests are compatible with arbitrarily small
positive marginal survival.
[Augmented carrier and complete graft](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md)

The minimum of these affine functions of $p$ is concave, nondecreasing
and 1-Lipschitz, with $F(0)=0$ from AllNever. At a differentiability point
its slope is the joint survival of any minimizer, by comparing to that
minimizer's affine function on both sides. A minimizer with $m=0$ contributes
slope zero. Since $F\le A_w$, along prices tending to infinity any sequence of
minimizers has $m\to0$. Any cluster point has at least one marginal Never
probability zero. In actual approximants to that point move this owner's
Never probability to a fixed date. All prescriptions and unilateral caps
change by at most twice the native reward bound times the moved probability,
uniformly over tests. This yields actual absorbing profiles approaching the
same payoff and cap pair, so the cluster point's weighted debt is at least
$A_w$. It follows that $F(p)\to A_w$. Integrating the slope bound proves the
estimate. In particular the error at positive $P$ is bounded by
$\prod_i(w_i/s_i)/(3P^3)$. The earlier triple-cover repair already gives
this power for W9 using absolute reward column sums and proves convergence.
Here the marginal survival bounds also govern the derivative at *every*
positive differentiability price.
[Earlier price comparison](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)

In witness labels the four column sums are $(4,11/2,11/2,6)$.
The equal-weight upper integral at zero need not improve a direct approximate
profile. For this matrix $G^{-1}e_3=(2,3/2,3/2,1)^\top$.
Diffuse independent exponential clocks with these rates have only one
positive regret, $1/5-1/6=1/30$ for owner 3: its prescription obtains
$1/6$ and its best deadline is Never. The other three have zero net reward
rate at every time. Discretizing the race on a vanishing mesh gives the
same limiting prescribed and cap values for arbitrary bounded joint rewards,
since per-test collision probabilities are uniformly small and the first exit
has vanishing tie probability. The equal-weight integral is at least
$\int_0^\infty(1+6p)^{-4}dp=1/18$.

For crossed entries $-1$ and mate reward $2+\delta$, $\delta>0$, the matched
column permutation gives a strictly diagonally dominant irreducible matrix
with positive diagonal and nonpositive off-diagonal, hence a positive inverse
after undoing the permutation. All $s_i=1/\delta$.
The equal-weight integral is $\delta/3$, exactly the sum regret of the
equal-rate independent diffuse race. It tends to zero at fixed crossed reward
scale on approach to the singular boundary. Multiplying the whole native
table by a common positive constant scales both this bound and exploitability
by that constant. For each fixed nonsingular table the integral is positive.

The theorem supplies no joint zero of the four debts on the absorbing
carrier and therefore does not settle any remaining full class. The
fixed-target selection interface is
`quittingGame_exists_uniformEquilibriumPayoff_of_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).

## A common physical family realizes every relative debt vector

Fix this same nonsingular $G$ with strictly positive inverse. For each
$a$ in the closed probability simplex in four coordinates, put $x=G^{-1}a$,
$S=\sum_j x_j$. Use independent exponential clocks with rates $x_i$,
realized in the closed physical absorbing carrier by rounding up to dates
on finer grids. Their native prescription, cap and debt are
$$
 U_i=\frac{a_i}{S},\qquad B_i=\frac{a_i}{S-x_i},\qquad
 d_i=\frac{a_i x_i}{S(S-x_i)}.
$$
Indeed, deleting $i$'s clock gives payoff rate
$e^{-(S-x_i)t}\sum_{j\ne i}G_{ij}x_j=e^{-(S-x_i)t}a_i$ up to the
chosen deadline, with own singleton zero at the deadline. The rate is
nonnegative, so Never maximizes the offer. Integrating with the owner's
survival as well gives the prescribed formula. On a grid of width $h$ every
rival rate is bounded on the compact parameter simplex. A fixed deadline
ties a rival with probability $O(h)$ uniformly in its location. Conditional
on the first exponential ring, another clock rings before the end of its
slot with probability $O(h)$ by memorylessness. Consequently prescribed
payoffs and all tested offers converge uniformly in $a$ and deadline,
for any fixed bounded higher rewards. Every actual discrete clock is finite
almost surely, including all rivals after deleting an owner. This gives the
same debts for arbitrary original singleton levels.

Total debt is bounded away from zero on this family. Indeed all $x_i$ are
uniformly positive and $S$ is bounded, while $\sum a_i=1$. Yet every
normalized debt vector is achieved. The continuous map
$a\mapsto d(a)/\sum_j d_j(a)$ preserves each face, and its restriction to
the boundary is homotopic to the identity there by straight interpolation.
If an interior point were missed, radial projection from that point would
extend this boundary map into the boundary over the entire simplex. This
contradicts its boundary degree one. The compact image then contains the
closed simplex. More specifically, $d_i=0$ exactly when $a_i=0$, so every
target on a specified face has a preimage in the same face.

This single family connects the four sole-debtor sources through actual
independent rival calendars in the carrier, for every completion on the
positive-inverse branch. Its four vertices need not minimize sole debt.
It fills the entire simplex of relative debts at strictly positive total
debt. A face-degree argument using these sources would therefore need an
additional physical restriction to force total debt to vanish.

The parameterization above specializes the continuous matched seed in the
[degree construction for four debts](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md).
That construction already gives a saddle with any prescribed relative debts
under the positive-gap hypothesis, including after finite constrained Nash
stacks. Its [marked-law extension](CODEX_CLASS_ATTACK__BALANCED_DEBTS_ON_AN_ACTUAL_JOINT_EXIT_LAW.md)
forces a joint atom. The [ordered-dates theorem](CODEX_CLASS_ATTACK__ALL_FIFTEEN_FIRST_COALITIONS_ON_ORDERED_DATES.md)
forces all fifteen coalitions at the same marked dates. Such marks may occur
in a constrained seed. Selection of a unique race from the relative debts
has a separate obstruction at fixed nonsingular data.

## Three distinct races over the same relative debts

Use mates 01 and 23 in this section. Each crossed comparison is $-1$.
The mate comparison equals 9 for each of 0 and 1, and 3 for each of 2 and 3.
The column permutation exchanging both mate pairs gives a strictly diagonally
dominant irreducible matrix with positive diagonal and nonpositive
off-diagonal. Its inverse and $G^{-1}$ are entrywise positive. This example
is on the singleton hard branch: every column has a negative outsider, all
principal pairs are nonsingular and every triple has determinant $2a>0$
where $a$ is the mate comparison on its internal matched pair. The full
determinant is positive by the matched permutation and strict diagonal
dominance. No homogeneous complementary vector exists by the support tests.
For a positive inverse axis the census triple test has no negative triple
determinants, giving degree one. The switch graph has no opposite-sign
reciprocal pair at all, so the finite singleton path test finds no cycle.
[Degree and path tests](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

Write $p$ for normalized rates and $z=Gp/(\mathbf1^\top Gp)$ for the
simplex parameter above. This is a homeomorphism between the seed rate
polytope and the parameter simplex, with smooth inverse on interiors.
Here $d_i=(Gp)_i p_i/(1-p_i)$. The target relative debts
$(7,7,1,1)/16$ have precisely three preimages. The first has uniform rates
and the other two are
$$
 p_0=(19\pm\sqrt{65})/74,\qquad
 p_1=(19\mp\sqrt{65})/74,\qquad p_2=p_3=9/37 .
$$
Indeed, for pair $i,j$ with mate comparison $a$ and opposite pair mass $t$,
$$
 d_i-d_j=
 \frac{(p_i-p_j)(a p_i p_j-t)}{(1-p_i)(1-p_j)}.
$$
If that pair is asymmetric, both its debts are $t$. Put $s=p_0+p_1$.
When both pairs are symmetric the first pair's debt increases strictly with
$s$ and the second decreases strictly on the interval of positive payoffs,
so the uniform solution is unique there. With only 01 asymmetric we require
$p_0p_1=(1-s)/9$ and $2(1+s)/(3-5s)=7$, giving the displayed two roots.
With only 23 asymmetric the ratio would be $(11s/2-1)/(2-s)=7$, requiring
$s=6/5$. With both asymmetric $s=1/8$ would require $p_0p_1=7/72>s^2/4$.
All three listed roots have strictly positive $Gp$, as follows also from
the positive debts and interior rates.

The uniform root has local degree $-1$ in the $z$ coordinates. At that
root use the two within-pair differences and the between-pair mass as
tangent coordinates. Pair-exchange symmetry separates these directions.
For the two differences the derivatives of $d_i-d_j$ in $p_i-p_j$ have
the signs of $9/16-1/2$ and $3/16-1/2$, respectively. Both corresponding
$z$ differences have negative derivative in the rate differences, since
$(Gp)_i-(Gp)_j=-a(p_i-p_j)$. The between-pair ratios of both debts and
parameters increase strictly with $s$, with positive derivatives, by
differentiating their positive numerator and decreasing denominator.
Normalization preserves these derivative signs. Thus exactly one direction
reverses. Both asymmetric roots are regular as well. The 23 debt-difference
equation has nonzero derivative in the 23 rate difference since
$3(9/37)^2-19/37<0$. On the symmetric 23 slice the 01 equality defines
$p_0p_1=(1-s)/9$ with nonzero derivative in $p_0-p_1$. The remaining debt
ratio has strictly positive derivative in $s$ there.

There is no continuous global choice of seed over the entire relative-debt
simplex on this fixed table. Such a section would be injective. Since the
seed map preserves support exactly, the section would take interior into
interior and boundary into boundary. The image of its interior would be
open by invariance of domain and relatively closed in the interior by
compactness and boundary preservation. It would fill the interior and by
closure the whole simplex, making the original map injective.

The three local choices survive a common actual collision date for *every*
fixed higher-reward completion. Prepend one product row with small hazards
$q_i>0$ to each positive race. The new payoff and full cap are the ordinary
one-row formulas, including the option to quit on the added date. At $q=0$
near each of the above three roots the seed cap is strictly positive, so
the Wait offer strictly exceeds immediate Quit. On these neighborhoods the
perturbed payoff and cap are smooth in the three independent rate coordinates
and in all four $q_i$. The implicit function theorem at each regular root
gives three disjoint local smooth choices for every sufficiently small
common $q$ and every relative target near $(7,7,1,1)/16$. All fifteen
coalitions have positive probability on the identical physical first date
in all three choices. The seed tails remain limits of independent finite
clocks with their full response menus.

One can also prepend a row to the *entire* parameter simplex by setting
$q_i=\varepsilon\prod_j z_j$ for every $i$. It vanishes on every face,
so the original degree-one boundary is unchanged. Every interior owner
still has positive debt: continuing after the row and replacing its
prescription on survival gains at least joint survival times its positive
seed debt by copying the original root mix. The resulting normalized map
again preserves support exactly. For all sufficiently small $\varepsilon>0$
the three regular roots persist by the same local argument, and there is
again no global section. The hole in a proof by continuous selection thus
persists after imposing a common interior product date. Coupled degree can
retain the whole multi-valued family; its existing saddle conclusions leave
the required vanishing of total terminal regret open.

## Multivalued Nash stacks at extrapolated continuations

Let $A>0$ be a hypothetical lower bound on the sum of native debts of actual
absorbing profiles. Fix any $w_i>0$ summing to one. There is a single absorbing
carrier point with positive debts such that
$$
 d_i\le w_i b_i\quad(0\le i<4),\qquad
 \prod_i d_i^{w_i}\ge A\prod_i w_i^{w_i}.
$$
This gives an individually prescribed upper bound on every debt-to-cap ratio
at the same point. The point may depend on $w$. No selection of a branch of
the relative-debt map is used.

From any physical child $(u,b)$ take **every** Nash head at the virtual
continuation $v_i=b_i-d_i/w_i=u_i-\theta_i d_i$, where
$\theta_i=(1-w_i)/w_i$. A virtual continuation is only used to compute the
head. The actual payoffs and caps after prefixing use $u,b$. Write $q_i$ for
the new hazards, $H_i$ for rival survival and $\alpha$ for joint survival.
As the assigned mixture maximizes the two offers at $v_i$, replacing $v_i$
by $b_i$ raises its full cap by at most $H_i d_i/w_i$, and replacing $v_i$
by $u_i$ raises its prescribed payoff by $\alpha\theta_i d_i$. Thus
$$
 d_i'\le H_i(1+\theta_i q_i)d_i.
$$
This includes zero child debts, which remain zero. Consequently the weighted
geometric mean $P(d)=\prod_i d_i^{w_i}$ satisfies
$$
 P(d')\le P(d)\prod_i f_{w_i}(q_i),\qquad
 f_w(q)=(1-q)^{1-w}(1+q(1-w)/w)^w .
$$
Weighted arithmetic-geometric mean gives $f_w\le1$, strictly for $q>0$.
A sure hazard gives $P(d')=0$. This is strict decrease at nonblank heads
when $P(d)>0$, even though a single coordinate can grow.

Start each depth-$n$ stack on the complete matched race simplex. The coupled
degree proof for finite Nash stacks applies to these extrapolations: the head
residual is the usual continuous projection residual at the displayed $v$,
with unrestricted unit cube for every head. All $v$ are bounded at fixed
$w$; the projection homotopy has its zeros in the same simplex and cubes.
The seed's face-zero debts stay zero by the one-head bound. Use the final
simplex equation for relative debt units $w_i$. Its boundary alternatives
give a physical diagonal, excluded by $A>0$. Hence there is a full history
ending at $d_i^{\rm out}=w_i\sum_j d_j^{\rm out}$, so throughout this
history $P(d)\ge A\prod_i w_i^{w_i}$. This step allows disconnected head
solution sets. [Coupled finite-stack degree](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md)

Write $M\ge1$ for a bound on absolute native rewards. On any such history
the total of $-\log f_{w_i}(q_i)$ over dates and owners is at most
$\log(2M/(A\prod_i w_i^{w_i}))$, by telescoping. For each fixed threshold
on head size this bounds the number of heads above threshold independently
of depth. Taking depths tending to infinity, select one head with hazards
tending to zero. Its physical input has a convergent subsequence in the
absorbing payoff/cap carrier, retaining the product lower bound. The blank
limit is Nash at $v$ by continuity, so $v_i\ge0$ in every row. This proves
the assertion. Chronological control here concerns the sum of the displayed
logarithmic charges. At zero hazard their first derivatives vanish, so this
bound allows diverging total exposure spread across sufficiently small heads.

If $w\to e_h$, extraction gives a physical point with sole debt at $h$,
$d_h\ge A$, $u_h\ge0$, and $u_j=b_j\ge0$ for all other owners. Indeed
$d_j\le M w_j$ for $j\ne h$. Along the same subsequence one can retain the
limits of all $d_j/w_j$ in $[0,b_j]$. This supplies neither strict positivity
of the children's limiting payoffs nor minimization of $d_h$ on the
sole-debt face. In particular a comparison with a separately selected
sole-debt minimum cannot equate its rival calendars or its caps.

There is a fixed W9 completion where the entire family of possible Nash
stacks from a positive-debt seed consists of blank repetitions, for every
weight in a nonempty open set. Use the symmetric mate-3 crossed-minus-1
completion with zero participating rewards and a positive stationary gap
described in the [negative-award analysis](CODEX_CLASS_LIMITS__ASYMMETRIC_TERMINAL_AWARDS_ON_THE_MATCHED_CLASS.md).
Its one-stage Nash row at native zero continuation is uniquely blank. For
each positive simplex weight $w$ with $Gw>0$ use the seed race of rates
$p=w$. This is a member of the matched simplex, since its parameter is
$Gw/(\mathbf1^\top Gw)$. It has $b_i>0$ and $d_i=w_i b_i$, hence $v=0$.
The unique Nash head is blank and the true positive caps and payoffs are
unchanged. Induction works at every finite depth, with no discarded
alternative branch. The weight region contains the uniform point in its
interior. The completion itself has a uniform-equilibrium payoff. This
example prevents concluding that iterating all extrapolated heads dissipates
all positive-debt seeds. It leaves possible escape through different seeds
or chronology and does not assert that a balanced output is trapped for
every choice of relative units.

### A connected family of chronological occupation measures

Let $w(t)$ be any continuous path entirely in the open weight simplex,
$0\le t\le1$. Let $K$ be the compact physical absorbing carrier. In
$[0,1]\times K$ call a point eligible if $P_{w(t)}(d)\ge
A\prod_i w_i(t)^{w_i(t)}$. Let $T$ be the closed subset of eligible points
where $b_i-d_i/w_i(t)\ge0$ for all $i$. There is a compact connected subset
of $[0,1]\times\mathcal P(K)$ projecting onto $[0,1]$, all of whose
measures at $t$ are supported on $T_t$. The measures are limits of empirical
distributions over chronological inputs in single physical Nash stacks.

Indeed, at each finite depth use the coupled degree residual above with the
parameter $t$ and units $w(t)$. The same bounded open domain encloses all
zeros and the fiber degree is one throughout. The compact zero set has a
connected component meeting both end slices. For clarity, if no component
met both, the compact-space component separation lemma would split the zero
set into disjoint compact pieces carrying the two slices separately. Isolate
the first piece by a relatively open neighborhood with zero-free relative
boundary. The degree on its fiber sections is locally constant by excision,
compactness and homotopy invariance, yet equals one at the first slice and
zero at the last. This proves the component claim even with disconnected
solution fibers. At every solution the terminal debts are proportional to
$w(t)$, and every input is eligible by monotonicity of $P_{w(t)}$.

Send each history to $t$ and the equally weighted empirical measure of its
$n$ successive inputs. This continuous image is compact, connected and
surjective on $t$. Passing to a Hausdorff-convergent subsequence in the
compact metric space of such measures with parameter preserves these
properties. To see the support assertion, take any open neighborhood $O$
of $T$. Among eligible inputs outside $O$ and Nash heads at their assigned
continuations, each incurs a strictly positive log loss
$-\sum_i\log f_{w_i(t)}(q_i)$ bounded below uniformly. Otherwise compactness
gives a blank Nash limit outside $O$, which would belong to $T$.
The weights stay away from zero and one. The total log-loss bound above is
uniform on the parameter path, so only a bounded number of inputs can lie
outside $O$, independently of depth. Applying this to successively smaller
neighborhoods proves the claim. An occupation measure samples chronological
positions with equal weight; it is not the law of a public random signal or
the physical survival-weighted distribution of first exits.

There is also a finite physical comparison when the *whole* eligible trap
set partitions as disjoint compact pieces $T_0,T_1$ with only $T_0$ at the
initial parameter and only $T_1$ at the final one. Take disjoint open
neighborhoods $O_0,O_1$ of the two pieces, with disjoint closures, chosen
to miss the opposite parameter endpoints. In the preceding connected
finite-depth family, average a continuous function zero on $\overline O_0$
and one on $\overline O_1$, with values in $[0,1]$. For large depth its
mean is close to zero and one at the respective endpoints. At some parameter
it is $1/2$. On that one history both neighborhoods are visited, as there
are at most $C$ inputs outside their union by the uniform log-loss argument.
In the subsequence of inputs visiting either neighborhood choose consecutive
visits of opposite labels. At most $C+1$ actual heads separate them,
in one order or the other. Each owner's hazard is at most $1-\eta$ for
some uniform $\eta>0$, since any individual charge is bounded above by
the total and $f_w(q)\to0$ uniformly as $q\to1$ over this compact weight
range. The intervening physical profile therefore has relative joint
survival at least $\eta^{4(C+1)}$. All its heads compare the true physical
inputs at the same weight. Each finite stack over a diffuse seed belongs to
the carrier by common private-clock approximants. The bound depends on the
neighborhoods and the weight path, and need not survive shrinking them to
the pieces. This alternative neither supplies a single connected family of
individual trap states nor identifies the two endpoints of a payoff return.

### Two continuously varying debtor weights with the same obedient outsiders

Choose two distinct owners $h,k$. Restrict the original inverse-axis race
parameter to their closed edge. Its two other owners have zero debt at
every seed. Use weights $w_h=t$, $w_k=1-t$ for $0<t<1$. Price these two
owners by the preceding extrapolation, and price each outsider at its
actual cap. Exact outsider obedience is preserved throughout every physical
stack: its Nash head uses its true continuation payoff and cap, which
coincide. The degree argument uses one simplex coordinate on the edge
and the usual four Nash coordinates at each head. Its boundary excludes
zero-debt output by $A>0$, since the opposite endpoint debt and both
outsider debts would be zero. Thus there are complete histories with
outputs in the prescribed ratio $t:(1-t)$.

In the geometric-mean inequality the two selected owners still contribute
their factors $f_{w_i}(q_i)$. The additional factor for each outsider $j$
is exactly $1-q_j$, from multiplying the two rival survivals. In particular
on every selected history of every depth,
$$
 \prod_{\text{heads}}\prod_{j\notin\{h,k\}}(1-q_j)
 \ \ge\ \frac{A\, t^t(1-t)^{1-t}}{2M}\ \ge\ \frac{A}{4M}.
$$
This is the joint probability that both outsiders refrain from quitting
throughout the complete prefix when their private clocks are sampled
regardless of physical reach. The bound follows by comparing the final
geometric mean to its initial upper bound $2M$ and discarding the selected
owners' factors, which are at most one. It is uniform over depth and both
weights. The corresponding one-debtor specialization keeps all three
outsiders obedient and multiplies debt by at most their joint survival at
each head.

The preceding occupation argument applies on every compact subinterval of
$(0,1)$. Small total loss at a single head forces all four hazards small
there, using $1-q_j$ for the outsiders. The trap consists of points with
outsiders exactly obedient and nonnegative caps, $d_i\le w_i b_i$ for
$i=h,k$, and
$$ d_h^t d_k^{1-t}\ge A\,t^t(1-t)^{1-t}. $$
Take the connected sets of measures on $[1/n,1-1/n]$, $n\ge3$, as compact
subsets of the *same* $[0,1]\times\mathcal P(K)$, and take a Hausdorff
subsequence. The limit is compact, connected and projects onto the closed
interval. On a compact interior subinterval the product bound and
$d_i\le2M$ bound each selected debt away from zero uniformly. Passing
closed inequalities to supports preserves the two strictly positive debts
at every interior weight. At $t=0$, the uniform estimate $d_h\le Mt$
and $d_h+d_k\ge A$ give supports consisting of sole-$k$ sources, with
$d_k\ge A$ and $u_k\ge0$. At $t=1$ the symmetric conclusion holds for
$h$. For instance, for any sequence of the measures with parameters tending
to zero their supports lie in closed sets approaching these necessary
endpoint inequalities; every weak limit obeys them. No choice of endpoints
from different subsequences is combined. The result connects measures
on two sole-debt faces while keeping the same two outsiders exactly
obedient, even in the represented histories. Individual global sole-debt
minimizers, a continuous path of individual supports, and a common
positive survival bound for the two selected owners across an entire stack
remain outside the conclusion.
