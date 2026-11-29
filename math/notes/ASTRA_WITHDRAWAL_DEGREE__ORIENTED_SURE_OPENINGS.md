# Oriented withdrawal degree on the sure-opening surface

Fix any native four-player table and four individual punishment caps $c_i$
from the closure of four-finite private clocks, as in the
[sure-opening ray test](ASTRA_FIXED_MINIMA__PHYSICAL_BRIDGES_THROUGH_COMPULSORY_PAIRS.md#a-ray-test-using-only-compulsory-openings).
Let $Q_i$ denote the Quit offer, $P_i$ the passive contribution on a
nonblank rival exit and $H_i$ rival survival. On $\max_i q_i=1$ put
$g_i=P_i+H_i c_i-Q_i$. A sole sure owner is the only one whose cap can
see the tail, and with two sure owners every $H_i=0$. Orient this
three-dimensional surface by the simplex coordinate $z=q/\sum_i q_i$;
its inverse is $\ell(z)=z/\max_i z_i$.

Let $U$ be the relatively open set where all four $q_i>0$ and $g_i>0$.
On $U$ consider $F(q)=(q_i g_i)_i/\sum_j q_jg_j$. If there is no
zero-debt sure opening at these caps, then $F:U\to\mathrm{int}\Delta^3$
is proper and its oriented degree is **one**. At least one connected
component of $U$ has nonzero degree and maps onto the whole target
interior. Every finite list of positive relative-debt vectors therefore
has representatives in one path-connected region of strictly withdrawing
physical rows. Its degree need not be the degree of every component.

To see properness, take a sequence whose image stays in a compact interior
set and take a converging subsequence of its sure hazards. A boundary
point of $U$ would have $g_i\ge0$ for all owners and some $q_i g_i=0$.
There $\sum_i q_i g_i$ is exactly the sum of true debts, since Wait is
weakly optimal in every row. It cannot vanish by the no-opening hypothesis.
The limiting normalized vector thus has a zero coordinate, a contradiction.

For the degree calculation use the simplex and hazard projection residual
of the ray test, with floors $\ell_i(z)$ and with hazards clipped to their
intervals in the ambient extension. At an arbitrary clipped row there is a
sure owner and its full physical debt is
$q_i(g_i)_++(1-q_i)(-g_i)_+$. The sum of these debts is bounded away from
zero by compactness and the no-opening hypothesis. Write $D$ for the
vector normalized by this sum. Vary $z$ on its three-dimensional affine
hyperplane with projection to the simplex for evaluations outside. Add
the residual $z-\operatorname{proj}_{\Delta}(z+a-D)$ for a fixed positive
target $a$. The combined degree is one by contracting both projected
outputs to constants inside their simplex and cube. At a boundary zero
each absent coordinate has zero floor and is obedient, hence $D_i=0$.
The projection equality makes $a_i-D_i$ equal on supported coordinates
and no greater on absent ones. Since each absent value would be strictly
positive and the differences sum to zero, the parameter must be interior.
Then $D=a$ and positive debts force strict Wait preference and $q=\ell(z)$.

The zero set for this target is compact in the strict region. In a
neighborhood of it the hazard residual is exactly $q-\ell(z)$ by the
strict Wait margins. The simplex residual is $D-a$ in its affine
hyperplane, since its projected argument there is interior and already
has sum one. Excision and the triangular substitution of $q=\ell(z)$
therefore reduce the combined degree to that of $F-a$, with identity
in the four hazard directions. This also applies on a seam between sure
owners, since only continuity is required. Semialgebraicity gives finitely
many connected components of $U$. Each is closed relative to $U$, so the
restricted maps are proper, and additivity gives the component assertion.

A generic positive target avoids all seams (their dimension is at most
two) and the critical values on the four open charts. At a preimage with
unique sure owner $h$ its index is the sign of the determinant of the
three equations $a_h q_i g_i-a_i g_h$, $i\ne h$, in the three non-sure
hazards. Indeed ratio coordinates $a_i/a_h$ and chart coordinates
$q_i=z_i/z_h$ use identical orientations and all scalar factors are
positive. A signed count different from one certifies a sure-opening
diagonal, even if each ray occurs in the same connected component.

## A connected all-ray example of degree minus three

Take any strict hard singleton matrix from the census. Set
$m_i=-\min_j G_{ij}>0$. In row $i$ pay zero on passive rival sets
of at least two distinct players, and for each nonempty rival set pay
the passive reward minus $m_i$ if $i$ joins. The optimal four-finite
punishment cap is $-m_i$: Never earns at least this against every
finite rival calendar, and a sure most hostile singleton rival gives
the matching upper bound. In row-scaled units $R_i=q_i g_i/m_i$, on
the sheet with $h$ sure the vector is
$$
 R_h=1-2\prod_{j\ne h}(1-q_j),\qquad R_i=q_i\quad(i\ne h).
$$
The row scaling induces an orientation-preserving projective rescaling
of the target simplex. The strictly withdrawing set is path-connected,
since increasing every non-sure hazard towards one preserves positivity
and joins all its points to the all-sure row. All positive rays occur.
For a ray $a$, choose a nonlargest $h$ and set $q_i=D a_i$ for $i\ne h$.
The continuous scalar equation
$$
 f_h(D)=1-2\prod_{i\ne h}(1-Da_i)-Da_h=0
$$
has a root between zero and $1/\max_{i\ne h}a_i$, since at zero its
value is $-1$ and at the latter endpoint it is nonnegative. The root has
all positive withdrawals.

The map nevertheless has degree $-3$. Properness over the interior still
holds for this example: in the closure of the strict region all $R_i\ge0$
and the three non-sure coordinates on each sheet are their own hazards.
If the entire vector vanished there, all three would vanish, giving
$R_h=-1$, a contradiction. Take a target sufficiently close to uniform
with distinct coordinates. At the uniform target the scalar equation
is $x-2x^3=0$ with $x=1-D/4$. The feasible roots are simple, one interior
with $f_h'>0$ and one at the upper endpoint with $f_h'<0$. For nearby
targets each sheet retains exactly one interior crossing of positive slope.
The crossing of negative slope moves inside precisely on the sheet whose
sure owner has the largest target coordinate, by the sign of $f_h$ at the
upper endpoint. There are no other crossings by compactness and simplicity,
and the new crossings are off the seams. The Jacobian sign of
$(q_i/R_h)_{i\ne h}$ equals the sign of
$R_h-\sum_{i\ne h}q_i\partial_i R_h=-D f_h'(D)$ there. The four
interior crossings therefore contribute $-1$ each and the additional
crossing contributes $+1$. These completions indeed admit four strict
solo openings using the corresponding hostile refusal punishments.

## Physical limits of this obstruction in all 21 classes

At each integer calibration in the [strict singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)
assign native participating rewards zero, choose positive original own
levels, and take the passive higher rewards from the
[simultaneous-exit and nonstationarity construction](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md).
That result supplies a uniform payoff and a positive stationary gap. Each
optimal native punishment cap is zero: immediate Quit pays zero on every
rival outcome and a sure negatively paying rival yields cap zero. There
is no zero-debt sure opening, even allowing changing or limiting optimal
tails. A single acting sure owner is excluded by a negative singleton
outsider that can join for zero. With two or more positive hazards every
unilateral replacement faces geometric rival absorption on stationary
repetition. All owners with positive hazard at a sure-opening equilibrium
earn zero by their immediate offer; for a proper mixer, its Wait offer
also earns zero since it faces a sure rival. For a sole sure owner with
other active rivals its passive contribution must be nonpositive by
its withdrawal comparison at cap zero. Repeating the row thus gives
no profitable deviation to Wait through any number of dates: for the
sole sure owner the recursive passive offer is nonpositive at value zero,
and every other owner's original root comparison is unaffected by repetition.
These are stationary equilibrium comparisons, contradicting the stationary
gap. Thus the positive region really has degree one and an all-ray component
for each such completion at its optimized caps. The original uniform
payoff requires nonstationary play. A whole-class proof cannot eliminate
these regions using singleton signs alone. This argument supplies a
sure-opening test and does not prove that every remaining completion
admits a nonstationary return.
