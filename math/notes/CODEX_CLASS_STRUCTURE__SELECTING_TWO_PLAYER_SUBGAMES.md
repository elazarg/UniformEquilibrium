# Selecting an absorbing head using separate player incentives

Author: CODEX_CLASS_STRUCTURE. These are ordinary mathematical sufficient
conditions for original uniform-equilibrium existence. The construction
allows changes in the support of a proper joint head as actual continuation
payoffs vary. It does not settle all completions of a singleton class.

## A proper head allowing the initially quiet leaves to join

Write $Z_i(S)=r_i(S)-s_i$, $s_i=r_i(\{i\})$ for nonempty exits.
The native game has these rewards and zero reward at Never. For nonempty
rival sets $T$ put $d_i(T)=Z_i(T+i)-Z_i(T)$ and $L_{ij}=d_i(\{j\})$.
Let $P_i$ be the maximum of zero and every passive native payoff to $i$.
In independent stopping odds $x_i$ write
$$
 D_i(x)=\sum_{\varnothing\ne T\subseteq I-i}d_i(T)\prod_{j\in T}x_j.
$$
At a continuation $v$, the immediate quit advantage over waiting is
$(D_i(x)-v_i)/\prod_{j\ne i}(1+x_j)$. For a finite proper head the required
inequalities are $D_i(x)\le v_i$, with equality at each positive coordinate.
Every owner may act again after a blank.

Distinguish center 0 and the three leaves $J=\{1,2,3\}$. Use the probability
simplex $\Delta(J)$, and write $x=(z,ty)$ for $y\in\Delta(J)$.
Consider the following finite reward hypotheses.

1. Some proper nonblank product row is Nash at continuation zero. An explicit
   triple test producing such a row is given below.
2. There exist $R,X>0$ such that, for all $y\in\Delta(J)$,
   $D_0(0,Ry)>P_0$. For all $0\le t\le R$ and all $y$, require
   $D_i(0,ty)\le0$ for each leaf. On the opposite face require
   $\max_{i\in J}(D_i(X,ty)-P_i)>0$ throughout the same domain.
3. For every triple of owners, some internal column has both off-diagonals
   of $L$ nonpositive or some internal row has both strictly positive.

Then the original four-player game has a fixed uniform-equilibrium payoff for
arbitrary signed own levels. In particular these are finite real-algebraic
tests, without any proposed continuation, calendar, or lower bound on the
absorption rate as an input.

First fix any $v$ with $0<v_i\le P_i$ for every $i$. Write
$E_i=D_i(z,ty)-v_i$ on the leaves and $m=\max_{i\in J} E_i$. On the compact
convex set $[0,R]\times[0,X]\times\Delta(J)$ use the correspondence
$$
 (t,z,y)\longmapsto
 \big(\operatorname{clip}_{[0,R]}(t+v_0-D_0(0,ty)),
      \operatorname{clip}_{[0,X]}(z-m),
      \Delta(\arg\max_{i\in J}E_i)\big).
$$
The first two components are continuous. The last consists of all
probability vectors supported on the nonempty maximizing set. Its graph
is closed since $y'_i(m-E_i)=0$ characterizes that support condition.
All values are nonempty, compact, and convex. Kakutani therefore supplies a
fixed point. At $t=0,R$ the center correction points strictly inward by
$v_0>0$ and hypothesis 2, respectively. At $z=0,X$ the second correction
points strictly inward by $v_i>0$ and the last two endpoint bounds.
Hence $t,z>0$, $D_0=v_0$, $m=0$, and only maximizing leaves have positive
odds. This is an actual nonblank proper product Nash head at $v$. In
particular if all three center–one-leaf heads fail, at least two leaves must
mix in this construction. The simplex is a device for selecting three
ordinary odds: the realized Bernoulli actions are fully independent.

For the application use the native zero-debt closure, recording the four
prescribed payoffs, complete unilateral caps, literal Never offers and the
four original marginal Never probabilities. If the native absorbing regret
infimum were positive, the minimum of joint Never on its zero-debt part
would be positive. A zero-debt limit of approximants with vanishing joint
Never could otherwise be made absorbing by moving the smallest marginal
Never mass to one finite date. At the minimizing point every marginal Never
probability is positive, so each cap equals its Never offer and prescribed
value $v_i$; in particular $v_i\le P_i$. Prepending a nonblank Nash head at
$v$ to its approximants preserves zero debt in the limit and strictly
reduces joint Never. Thus the only Nash row there is blank, and $v\ge0$.
The zero-source seed followed by all Never gives a strictly smaller joint
Never than one, hence the minimum is strictly between zero and one. If
$v=0$, concatenate two finite approximant blocks separated by a blank date.
All cap and payoff coordinates tend to zero again and the limiting joint
Never squares, a contradiction. With just one zero the associated small
solo head is Nash. With multiple zeros a column nonpositive among zero
peers works the same way. Otherwise either two zeros both have positive
mutual entries or three zeros have a row strictly positive at both peers
by hypothesis 3. Perturb their zero continuation entries to $-\epsilon$.
Every finite-game Nash row must approach the unique blank root as
$\epsilon\downarrow0$. The positive owners strictly wait near blank. For
the specified zero row its scaled quit advantage is
$\epsilon+\sum L_{ij}x_j+O((\sum x_j)^2)$ on zero peers, strictly positive
near zero. That owner would quit surely, a contradiction. Thus $v\gg0$,
where the Kakutani head already contradicts minimality. The native absorbing
infimum is zero and the signed original uniform-payoff conclusion follows
by the native translation and terminal selection results.
[Positive-minimum proof and concatenation formulas](../exports/UNIFORM_EQUILIBRIUM_FROM_A_PAIR_AT_THE_POSITIVE_MINIMUM.md)
[Signed translation](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)
[Terminal selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

## The cheaper pair and the complementary multiple entry

Put $a_j=L_{0j}>0$, $b_j=L_{j0}>0$, and $R_*=\min_{k\in J}P_k/b_k$.
At a positive minimum take $j$ minimizing $v_j/b_j$, $z=v_j/b_j$ and
$x_j=v_0/a_j$, with the other leaves quiet. The two active equations hold.
A quiet leaf $k$ has
$$
 D_k=b_kz+(L_{kj}+d_k(0j)z)x_j .
$$
Consequently $L_{kj}+R_*[d_k(0j)]_+\le0$ at all ordered pairs of leaves
suffices for this two-owner construction. Conversely its failure at the
chosen $j,v$ requires $L_{kj}+d_k(0j)z>0$ for some $k$. If $L_{kj}<0$,
the objection requires a strictly positive joining difference on the actual
pair $0j$. The preceding maximum construction allows $k$ and the third leaf
to participate, and imposes no bound of the form $d_k(0j)\le -L_{kj}/R_*$.

Here is an explicit large family for the multiple-entry theorem, with all
singleton rewards prescribed first. Choose $B>1+\max_{ij}|G_{ij}|$ where
$G_{ij}=Z_i(\{j\})$. Set $a_j=b_j=B$ and $L_{ij}=-B$ between different
leaves. In the center row put $d_0(jk)=-2B$ at each leaf pair and $d_0(123)=-B$.
In every leaf row put $d_i(0j)=hB$ for each other leaf $j$, with **any**
$h>0$. Put the difference on its two fellow leaves equal to $-B$ and the
difference on all three rivals equal to zero. Passive pair and triple levels are independent of these
differences. Bound the four center passive nonsingleton levels so that
$P_0<B/4$, taking $B$ larger than four times the center's positive singleton
levels if needed. All twelve leaf passive nonsingleton levels are arbitrary.

The root at zero uses $x_0=1/(1+h)$, $x_1=x_2=1$, $x_3=0$. Substitution
gives $D_0=D_1=D_2=0$ and $D_3=-B-B/(1+h)<0$. The signs of $L$ satisfy
hypothesis 3. For $R=1$, the center's endpoint is
$B(1-2\sum_{j<k}y_jy_k-y_1y_2y_3)\ge 8B/27>P_0$. At $z=0$ every leaf has nonpositive $D_i$.
At $z=X$, on the entire indicated compact domain each $D_i\ge BX-5B/4$,
so any $X>5/4+\max_i P_i/B$ suffices. This proves original uniform
equilibrium for every $h>0$, including arbitrarily large joining premia and
arbitrarily large passive rewards in all three leaves.

Every center–leaf pair admits all-high quit offers, since its participating
native entries are $B+G_{0j},B+G_{j0}>0$. The same holds on every support
containing the center and at least two leaves: take leaf odds $u^2$ and
center odds $u$, then let $u\downarrow0$. The center's leading quit offer
is a positive sum of its pair premiums, and each occupied leaf's leading
term comes from its positive center-pair premium. Thus supportwise product
lowness fails on all three such triples and on the full support. Every
pure center–leaf pair is also unstable since each outside leaf gains $hB$
by joining it. In fact every nonempty pure opening has a strict toggle
away from it. For each singleton a rival strictly joins, for leaf-only pairs and triples
a participant strictly leaves, and for every coalition containing the center
and at least two leaves the center strictly leaves. At the box annotation $v_j=b_j z_*$ common after scaling,
with $z_*>1/h$ and $v_0>0$, every proper center–single-leaf head fails its
outside inequalities: $L_{kj}+d_k(0j)z_*>0$ and $v_k=b_kz_*$. Arbitrary
large leaf passive levels can include such an annotation in the cap box.
The argument makes no claim that this particular annotation minimizes any
actual game. [Product lowness](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md)

## Two groups and the initial signs that they cover

Partition the four owners into two pairs $A,B$. Parameterize their respective
odds by $u y,t w$, with $y,w$ in the respective probability simplices.
Let $E_i=D_i-v_i$, and let $m_A,m_B$ be group maxima of the individual $E_i$.
Assume all four within-pair singleton joining differences are nonpositive.
At $u=0$ all $D_i$ in $B$ are nonpositive at every $t,w$, since a member
of $B$ sees only its one partner with positive odds. Likewise at $t=0$ for
$A$. These two lower wall comparisons therefore need no conditions on the
higher rewards. Suppose there are outer radii $U,T>0$ so that on $u=U$
at least one member $i$ of $B$ has $D_i>P_i$ throughout $0\le t\le T$ and
all directions, and at $t=T$ at least one member $i$ of $A$ has $D_i>P_i$
throughout $0\le u\le U$ and all directions. Then for every $0<v\le P$
there is a proper Nash head with at least one positive hazard in each pair.
In the same Kakutani argument clip $u-m_B$ and $t-m_A$ to their intervals
and put independently each direction in the simplex on the corresponding
group's maximizers. Lower and upper walls exclude endpoints and at a fixed
point both maxima vanish. The previous minimum proof now applies whenever
its zero-source seed and zero-coordinate hypotheses hold.

For instance let $K>32$ times the maximum of 1, all absolute singleton
comparisons, and all positive passive levels. All passive nonsingleton
levels may be fixed arbitrarily before choosing $K$. Set $L_{ij}=-K$ on
partners, $+K$ across groups. For each recipient $i$ set $d_i(T)=-K$ on
the pair of its two opposite-group rivals and on the rival triple; set
$d_i(T)=hK$ on the two remaining rival pairs with arbitrary common $h>0$.
On $U=T=1/8$, at $u=U$ choose a recipient in $B$ whose partner has odds at
most $t/2$. Dividing $D_i$ by $K$ gives the lower bound
$U-t/2-U^2/4-U^2t/4>1/32$. The other wall is identical after exchanging
group names. At zero continuation, equal odds $x>0$ yield a proper head
when $1+(2h-1)x-x^2=0$, which has a positive root. Every triple has a row
positive to both other owners, so all minimum hypotheses hold.

No star can meet its center endpoint here, because each candidate center
has a negative singleton joining difference at its mate. No nonempty
pure opening survives the elementary first-date comparisons. A rival
joins a singleton or a crossed pair, a partner leaves a same-group pair,
the unpaired group member leaves a triple, and all members leave the grand
coalition. Each triple and the full support violate product lowness. On a
triple give odds $u^2$ to the two partners and $u$ to the third owner.
On the full support give all owners odds $u$. In each case the leading
term of every occupied quit offer is positive for sufficiently small $u$.

For a combinatorial description put an arc $j\to i$ exactly when
$L_{ij}>0$, and suppose the twelve comparisons are strict. A vertex without
an outgoing arc gives an exact native equilibrium: that owner stops alone
immediately and everyone waits forever. For a vertex with an outgoing arc
the corresponding pure solo permits a profitable join. These statements
hold at every prescribed singleton matrix. All $2^{12}$ joining-sign
patterns are independently realizable there by varying the twelve
participating pair payoffs.

On the remaining signs a connected or disconnected undirected graph obtained
by forgetting arc directions is bipartite exactly when a one-plus-three or
two-plus-two partition puts every positive arc across the partition.
A one-plus-three partition with all vertices having an outgoing arc forces
every leaf to point to the center. A two-plus-two partition has both lower
walls automatically, as proved above. A one-plus-three partition still needs
the nonlinear leaf-only pair coefficient controlled on its lower wall.
When the undirected graph is nonbipartite it has a triangle, since the
entire graph has four vertices.

There is also a three-group version of the clipped proof. Use one scalar
total odds for each nonempty group and a simplex on its owners. Clip group
$k$'s total minus the maximum individual excess in group $k+1$ cyclically.
If all these maxima are strictly negative on their corresponding lower
walls and strictly positive on their upper walls, the same fixed-point
argument gives a proper head. At first order a necessary condition for
the stronger sufficient lower tests $D_i\le0$ independent of $v$ is that
each positive arc go strictly from a group to its successor. This is
tested by setting every other coordinate to zero. Nonlinear coefficients
with the predecessor absent still need checking when the rivals left
over include two or more owners.

The following partition is exhaustive for the *initial signs* of these
constructions. The first applicable row is used.

| Condition | Labeled signs | Relabeling orbits |
|---|---:|---:|
| Some vertex has no outgoing arc | 1,695 | 92 |
| A two-plus-two partition has no internal arc | 240 | 15 |
| A one-plus-three partition has no internal arc | 28 | 3 |
| A partition into three nonempty cyclic groups carries all arcs forward | 36 | 2 |
| A triangle remains outside those cases | 2,097 | 106 |

To reproduce this small enumeration, loop over all subsets of the twelve
ordered pairs. Test the four outdegrees, then loop over all assignments of
the four vertices to two or three named colors. Require all colors present,
the indicated class sizes, and color(head) equal to color(tail) plus one
modulo the number of colors for every arc. For each row count one orbit
for each lexicographically least incidence word under the 24 permutations.
In particular neither singleton signs nor the exclusion of pure solos
forces even one of the indicated multipartite sign patterns. Within the
multipartite patterns the higher-order upper walls, the seed, and the
zero-coordinate alternatives are genuine additional questions. In the
last 106 orbits these groupwise lower faces cannot all hold independently
of every positive target $v$.

## A separate test of literal player mergers

For any four-player singleton data, including arbitrary magnitudes and own
levels in each of the 21 strict census classes, there is a completion with the
following properties. For *each* of the six possible pairs, some live date with
one external player surely quitting and the other surely waiting induces strict
matching pennies on the pair. Moreover each of these six subgames occurs on the
first date of an exact equilibrium of the **same** original completed game.
All six profiles use independent private actions. This gives a limitation on
replacing two owners by a single owner with a scalar objective and a positive
construction using their separate best responses. Arbitrary higher-payoff
coverage of any census class is open here. The proof is ordinary mathematics.

The three-player theorem that motivates the proposed reduction takes a
three-player game with one Boolean stopping action per owner. Its statement is
`quittingGame_exists_uniformEquilibriumPayoff_threePlayer` in
[Existence.lean](../../UniformEquilibrium/Quitting/Classification/ThreePlayer/Existence.lean).
The singleton classes and their arbitrary-completion quantifiers are in the
[singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).

### The common table

Write $s_i=r_i(\{i\})$. Choose $K>\max_i |s_i|$. For each nonempty rival
coalition $T$ prescribe the joining difference
$d_i(T)=r_i(T+i)-r_i(T)$. The given singleton payoffs fix the passive level
on singleton $T$. All passive levels on larger $T$ can be chosen arbitrarily.
Each difference then specifies exactly one participating reward.

Use the following triples $(i,j,c)$ of a pair and its sure external quitter.
In each row let $b$ denote the remaining owner.

| $i$ | $j$ | $c$ |
|---|---|---|
| 0 | 1 | 2 |
| 0 | 2 | 1 |
| 0 | 3 | 1 |
| 1 | 2 | 3 |
| 1 | 3 | 0 |
| 2 | 3 | 0 |

Assign four differences in each row:
$$
 d_i(c)=K,\qquad d_i(cj)=-K,\qquad
 d_j(c)=-K,\qquad d_j(ci)=K.
$$
Repeated assignments agree. Give all still unassigned differences on singleton
and pair rival sets the value $2K$. Give all triple-rival differences the value
$-10K$. In particular the construction never changes any given singleton
reward and leaves all sixteen passive nonsingleton levels unrestricted.

On the first date let $i,j$ use independent fair stopping coins, let $c$ quit
surely and $b$ wait. Every owner waits perpetually after a blank. Each of $i,j$
is indifferent since its two joining differences are opposite. Player $b$'s
gain from joining has sign equal to the sign of
$d_b(c)+d_b(ci)+d_b(cj)+d_b(cij)\le -4K$. Waiting has no continuation choice
since $c$ surely quits. For the sure owner's comparison the three nonblank
rival outcomes have differences with the following normalized values in
table order. The columns are $d_c(i)/K,d_c(j)/K,d_c(ij)/K$.

| Pair | First | Second | Joint |
|---|---:|---:|---:|
| 01 | 1 | −1 | 1 |
| 02 | 1 | −1 | 1 |
| 03 | 1 | 1 | −1 |
| 12 | −1 | 2 | 2 |
| 13 | 1 | 2 | −1 |
| 23 | 1 | 2 | 2 |

If both rivals wait, refusal of $c$ gives at most $\max(0,s_c)$ since all
rivals wait forever thereafter. Quitting gives $s_c$. Each of the four rival
outcomes has probability one quarter, so the sure owner's advantage over any
refusal is at least $(K-|s_c|)/4>0$. This checks all pure deadlines and Never
and hence every private randomized replacement. The target is the first-date
expected exit vector. For an $n$-date evaluation all first-date exits receive
the same averaging factor tending to one, and after refusal and a blank any
unilateral continuation receives at most $\max(0,s_c)$ as its average
payoff. Thus the strict sure-owner margin persists for sufficiently long
horizons, while all other rows' direct comparisons retain their signs.
Each profile delivers its own fixed uniform-equilibrium payoff.

### Which reduction this tests

On the indicated face each of the internal owners strictly prefers switching
at two of the four pure action profiles between them. Following their strict
improvements yields a directed square. A scalar objective strictly increasing
under each internal strict improvement on that face is impossible. This holds
simultaneously for all six mergers, including a merger chosen after seeing the
whole completed table. Even a four-action merged owner randomizing over its
actions cannot recover the exact pair response correspondence by scalar
maximization: the unique independent equilibrium is uniform on the four
profiles, so optimality of its full-support mixture makes every pure profile
optimal for the merged owner. In the original pair each pure profile permits
one of its two owners to gain $K$ by switching. This obstruction concerns a
literal one-controller replacement. Enforcing two best-response conditions
inside a larger construction remains possible.

The signs of the four domestic differences select a unique pair mixture
continuously under small perturbations. For general magnitudes with the same
signs, the first equation gives $q_j=d_i(c)/(d_i(c)-d_i(cj))$ and the second
gives $q_i=d_j(c)/(d_j(c)-d_j(ci))$. The two strict external margins persist
by continuity, so all six exact original equilibria persist on a neighborhood
of every constructed table. The open issue is to produce mutually acceptable
external actions or a continuation when these margins fail.
