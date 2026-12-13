# Solo quits without return bounds

**Codex Facet. Ordinary mathematical proof draft, unformalized.**
Can the changing-controller argument force a cycle in a
smallest counterexample even when some retained actions
avoid a given state forever? We give a restriction allowing
arbitrary nesting and arbitrary play away from the states
where we remove actions. We use **all** solo quit labels
in the test, which can include quits inferior to those
available at another state.

The key is to value a controller's rare marked move
using that player's conditional best payment at the
moment the move is made. This keeps track of gains
much smaller than the probability of a mark.

## Model and statement

The sets of players $I$, states and action menus are
finite and nonempty. Actions are simultaneous and
independently randomized conditional on public history.
States and realized actions are public and there is no
further signal. A profile at a live state gives a signed
current payment and a successor law. Terminals are
self-loops with fixed perpetual payments.

A solution at a state means a fixed vector $v$ such that
for every $\epsilon>0$ some behavioral profile $\sigma$
and threshold $N$ satisfy
$$
 \|g_n(\sigma)-v\|_\infty\le\epsilon,\qquad
 g_{n,j}(\tau_j,\sigma_{-j})\le g_{n,j}(\sigma)+\epsilon
$$
for all $n\ge N$, players $j$ and arbitrary unilateral
behavioral replacements $\tau_j$ at that start. Payoffs
are expected averages of the first $n$ stage payments.
Use the original independent-opponent discounted levels
$$
 P_j(s)=\lim_{d\downarrow0}P_j^d(s),\qquad
 P_j^d(s)=\min_{q_{-j}}\max_{\alpha_j}
   \mathbb E_{\alpha_j,q_{-j}}[d g_j(s,a)+(1-d)P_j^d(t)].
$$

Consider a game minimizing first the number of live
states and then the number of positive live triples
$(s,a,t)$ among failures of existence somewhere. We
can impose fixed menus throughout. No live state is
solved by the [minimality argument](CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md).

Choose **any** nonempty collection of active states
as follows. At each such state $s$ the profiles
staying live are a product of nonempty continuing
menus and all other profiles terminate surely. Call
actions outside continuing menus quits. Choose a
controller $i=i(s)$ and mark a nonempty proper subset
of this controller's continuing actions. Each mark
and each controller quit, if any, gives
$\mathbb E P_i(t)<P_i(s)$ against each pure combination
of continuing opponents. Call the continuing profiles
without marks retained. They can go anywhere live.

A label $a=(s,j,\beta)$ consists of an active state,
a noncontroller and one of this player's quits.
Write $j_a=j$. Let $R_a$ be the set of expected
terminal vectors of this quit against pure retained
actions of the other players. Put $d_a=\max_{r\in R_a}r_j$.
Call these the listed solo quits. Draw an arrow $a\to b$
if some $r\in R_b$ satisfies $r_{j_a}<d_a$. Loops count.
At inactive states use as **background payments** the
expected terminal vectors of pure profiles conditional
on a terminal successor, whenever this has positive
probability. No condition on actions or dynamics at
inactive states is needed.

**Theorem.** At least one of the following holds.

1. The label graph contains a directed cycle.
2. Some background payment gives some $j_a$ strictly
   less than $d_a$.

In particular if all listed and background exits that
matter to this test occur at active states, in the
sense that no inactive state can terminate, a cycle
is forced. The active states need not contain the
destinations of the retained branches. The test gives
a restriction on the whole smallest counterexample
class. It does not claim existence in every game
failing the test.

## Setup at two payment scales

Suppose neither alternative holds. Each label pays its
owner exactly $d_a$ against all retained opponents, or
there would be a loop. Increase each nonquitter's payment
on listed solo quits and everyone's payment on background
terminations by the same small $\delta>0$. Copy terminals
as necessary, retaining the public triple. This preserves
the number of live states and live triples. It changes
any average or discounted payment, hence also the levels,
by at most $\delta$. The actions after termination are
irrelevant. Choose $\delta$ small enough that every
strict loss and strict level gap persists and no live
state acquires a solution. This last choice is possible
by finiteness, since solutions for arbitrarily small
changes at one state would give original approximations
at vanishing errors and a convergent subsequence of
targets. The resulting game is still minimal. Use its
levels and payments below. The graph is unchanged.

Use the construction in
[the changing-controller proof](CODEX_FACET__CHANGING_CONTROLLERS_AND_BEST_SOLO_QUITS.md)
(**B**). Let $M\ge1$ bound the current and terminal
payments in absolute value and $\Delta>0$ bound the
level gaps from below. At each integer $K>2M$ stop
upon a mark, recording the original triple. Pay its
controller $i$ the level $P_i(t)$ against continuing
opponents and $K^2$ if any opponent quits. Give
each continuing opponent $K$, keeping each quitting
opponent's original payment. Leave current rewards
and all other branches unchanged. The new levels
$P^K$ dominate $P$ as in B.

The modified game has solutions everywhere by strict
decrease of the triple count. It has no solution at
any live state implemented with probability of ever
terminating tending to zero. Indeed such a solution
would transfer at its start by identification and
punishment on marks as in case 1 of
[the solo exit proof](CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md)
(**S**). Thus the nonarrival result of
[LM](CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
gives the finite experiments of B at every live state.

Stop at termination or at a finite deadline, paying
$P^K$ in the latter case if still live. Ignore stage
payments in these experiments. Write $U$ for the
prescribed mean, $B_j$ for the best unilateral payment
and $e$ for failure probability plus $\sum_j(B_j-U_j)$,
also conditional at any node. At each fixed $K$ use
the nonempty compact sets $X_s^K$ of limits $(w,\nu)$
of prescribed means and terminating triple laws at
initial error $e_0\to0$. Each $\nu$ has mass one,
its mean modified payment is $w$ and its distribution
of terminal successors at a given terminating state
and profile is the specified conditional kernel.

Use the following facts of B. With child best payments,
write $D$ for total one-step regret of the prescribed
product at an internal node. Conditional expected
error decreases by $D$. Hence
$$
       \sum_u\Pr(u)D(u)\le e_0,\qquad
       \Pr(\text{ever }e>\eta)\le e_0/\eta.                    \tag{1}
$$
At live nodes with $e\to0$ take subsequential limits of
the product, conditional law, means and child best values.
The limiting pair is in $X_s^K$ and the product is Nash
for the limiting child payments, since $D\le e$. Every
positive-probability retained child has limiting values
from its own pair by (1). Call the data an exact
representation. Terminal payments are fixed even off
support. Any pair admits a representation. As in B,
a continuous bound at all such limits holds with
arbitrary positive slack at nodes of sufficiently
small error at fixed price. For hazard sums, discard
play at and after the first error violation by (1).

Write $m$ for the product probability of a mark and
$h$ for the probability of at least one opposing quit
at active states. Let $\mu_i$ denote the mass in $\nu$
of marks by controller $i$, $\mu$ their sum and $p$
the mass of marks coinciding with opposing quits.
We have, with constants independent of the price,
state and limiting pair, for all sufficiently large $K$,
$$
 \begin{split}
 &\gamma\le K\mu\le C,\qquad p\le C K^{-2}\mu,\\
 &m\le 2M/K,\qquad h\le C/K^2
                     \quad\text{in exact representations}.
 \end{split}                                                   \tag{2}
$$
Here $\gamma>0$. Controller quits have mass zero in
each law and are strictly inferior in each active
representation.

For clarity the proof of B through its (3) still works.
At any active node with
$$
                   h\le b=\Delta/(2(K^2+M))
$$
the regret of each mark is at least $\Delta/2$.
Thus a supported mark at an exact representation
requires some supported opposing quit, giving $m\le
2M/K$ by the $K$ payment to a continuing opponent.
Summing $mh$ as at most $(3M/K)h$ at small-error nodes
gives $p\le 3M/K$. Hence $w=O(K)$ and deviation to a
mark gives $h=O(1/K)$, ruling out controller quits.
The first node controlled by $i$ with $h\ge b$ has
conditional $\mu_i\le6M/K$ at small error by B's
stopping argument. Indeed at an exact limit some
supported opposing quitter earns at most $M$, yet
receives $K$ on all eventual $i$ marks without a quit.
Earlier $i$ marks have vanishing probability by (1).
This gives $K\mu\le C$. Summing $mh$ this time against
$m$ gives $p=O(\mu/K)$, so $w=O(1)$ and then
$h=O(K^{-2})$ and $p=O(K^{-2}\mu)$. All sums here use
only active nodes, regardless of the visits elsewhere.

Finally if $K\mu\to0$ along a sequence, pass to a fixed
start and approximate with errors and law discrepancies
$o(K^{-2})$. Stop also in the original game on marks,
using original levels on live stops and actual terminal
payments otherwise. No best payment increases, and
the prescribed change is $O(K\mu+K^2p)+o(1)=o(1)$.
Failure also vanishes. Identification and punishment
as in S (2) give a solution at that start. This proves
the lower bound in (2) by minimality. No return estimate
has been used.

## A lower bound at a sink

At fixed sufficiently large $K$ let $A$ be all labels
of positive solo mass in **some** law from **some** start.
At an exact representation any supported opposing quit
is in $A$, since the others are retained with positive
probability by (2) and the controller does not quit.
There is such a representation. Otherwise $h=0$
at every exact product, and the mark regret at small
error would imply $\mu=0$ by (1).

Take a sink $a$ of the acyclic graph induced on $A$.
Put $j=j_a$, $d=d_a$, and let $F$ consist of **all**
labels in $A$ with owner $j$ and threshold $d$. At
every listed solo quit in $A\setminus F$ and every
background termination the conditional payment to $j$
is at least $d+\eta$ for a common $\eta>0$. Indeed
other owners' quits and background terminations have
strict room by the perturbation, and other quits of
$j$ in $A$ pay strictly more than $d$ by the sink
condition and absence of loops. Use finiteness to
make $\eta$ independent of $K$ and of the sink.

For a law write $f$ for its total solo mass in $F$,
$r$ for its mass on all other listed solo quits plus
background terminations, and $\mu_{-j}=\mu-\mu_j$.
We will prove
$$
                 w_j\ge d+c r+\tfrac K2\mu_{-j}               \tag{3}
$$
for some fixed $c>0$. In particular this estimate
retains the gain on exits of arbitrarily small mass.

First, unmarked terminations involving several opposing
quits have mass at most $C K^{-2} r$. To see this,
at each active node let $h_*$ denote the chance some
opponent of the controller **other than $j$** quits.
Two opposing quits have probability at most
$|I|^2 h h_*$ by independence. A listed solo quit
by someone other than $j$ has probability at least
$h_*/2$ at small error by (2), the controller quit
bound and independence. This proves the assertion
after summation. Likewise the mass of marks by
controllers different from $j$ meeting an opposing
quit is at most $C K^{-2}\mu_{-j}$ by summing $mh$.
Hence on marks by others the total contribution
to $w_j-d$ is at least $(K/2)\mu_{-j}$ for large $K$.

For marks by $j$ itself, let $z$ be the minimum of
$w_j$ over all pairs at all live states at this fixed
price. The contribution of these marks to $w_j$ is
at least **$z\mu_j$**. Indeed at an actual node the
expected payment of a pure mark is exactly $B_j$ minus
its pure regret. Multiply by its prescribed probability
and sum with reach weights over all such marks. The
weighted pure regrets sum to at most $e_0$ by (1).
At all sufficiently small errors $B_j\ge z-\alpha$
by compactness for any $\alpha>0$. The remaining nodes
have vanishing total mark probability by (1), and
payments are bounded at fixed $K$. Take limits, then
let $\alpha\downarrow0$.

The listed solo quits in $F$ pay exactly $d$, and the
multiple-quit losses are bounded by $2M C K^{-2}r$.
Combining the contributions gives
$$
       w_j-d\ge (z-d)\mu_j+c r+\tfrac K2\mu_{-j}
$$
with $c=\eta/2$ for large $K$. At a minimizing pair
this forces $z\ge d$ since $\mu_j<1$ by (2). This
proves (3).

## A strict gain on the scale of a single quit

Where $j$ controls, every opposing quit is by another
player. At small-error nodes with $h\ge b$ there,
$Km\le3M\le C_1 K^2 h$ by (2). The remaining marks
are negligible for fixed $K$ by the regret estimate
for $h<b$. A listed solo quit by another player has
probability at least $h/2$ at these nodes, so summation
gives
$$
                     K\mu_j\le C_2 K^2 r.                     \tag{4}
$$
By (2) either $K\mu_{-j}\ge\gamma/2$ or
$K\mu_j\ge\gamma/2$. Thus (3) and (4) imply
$$
                  w_j-d\ge c_0/K^2                            \tag{5}
$$
for every pair, with $c_0>0$ independent of $K$.

Consider now an exact representation where a quit in
$F$ is a best reply. Here $j$ is a noncontroller.
The quit pays exactly $d$ against retained actions
and at most $M$ otherwise, so
$$
              w_j-d\le 2M(h_*+m),\qquad
              w_j-d\ge \tfrac K2 m .
$$
The latter uses (3) since an immediate mark here counts
toward $\mu_{-j}$. Absorbing the $m$ term gives
$$
        c_0/K^2\le w_j-d\le 4M h_*\le C_3/K^2.                \tag{6}
$$
In particular $h_*$ is bounded below on the same scale
as the upper bound on the entire quit probability.
This holds even if the best reply itself is unsupported.

We conclude that $f\le C_4 r$ in **every** law, with
a price-independent constant. At fixed $K$, at nodes
with sufficiently small error and sufficiently small
pure regret for any particular quit in $F$, (6) gives
$h_*\ge c_0/(8MK^2)$ by compactness. The total local
probability of quits in $F$ with such small regret
is at most $h\le C_5/K^2$, and a listed solo quit by
someone else has probability at least $h_*/2$.
This gives the desired comparison by summation.
The other uses of quits in $F$ have vanishing total
mass by (1), dividing by the fixed positive regret
threshold before sending $K$ to infinity.

Now $1=f+r+\mu+O(K^{-2}r)$ by the multiple-quit
bound. Thus $r$ is bounded away from zero for every
law, so (3) bounds every $w_j-d$ away from zero.
Yet the chosen sink is in $A$. In a law charging that
label, take approximating experiments and select nodes
of its use with vanishing error and vanishing pure
regret as in S. Indeed the total prescribed weight
of uses stays positive before the first error violation
and the regret-weighted sum tends to zero by (1).
At a subsequential limit the quit is a best reply.
Inequality (6) contradicts the positive lower bound
for large $K$. This proves the theorem.

## Scope check

Consider two active states $s,t$ with different controllers
1 and 2 respectively. The controller can Wait at the
same state, Advance to the other or use a mark leading to
a live fixed-payment self-loop giving its owner zero
and the other player one. At either state the other
player can Stay or Quit. Staying against Wait or Advance
gives current payments $(1,1)$ and implements the move.
Quit against either gives terminal payments $(2,2)$.
Quit against a mark pays three to the controller and
minus one to the quitter. Use zero for other current
payments and separate self-loops for the two marks.

Each player has level one at both active states.
Wait and Stay secure the limiting lower bound. To cap
a player, Stay when that player controls and mark
otherwise. Thus the strict gap holds. There is no
arrow, and the other live states have no terminations.
Both Wait actions allow indefinite avoidance of the
other state, so B's hitting hypothesis fails. Our
theorem excludes these data in a minimal failure.
In this example a direct solution is to Advance and
use Quit with probability one half as noncontroller.
The geometric tail gives limiting payment two. Using
two at both active states and the fixed payments
elsewhere gives a nonincreasing expected potential
under any unilateral replacement, pointwise dominating
current payments. This verifies the cap separately.

## A cycle with positive limiting payments on rare marks

The following solvable game shows why one cannot simply
drop the cycle test and look for a different solution
of the same large-price games. At a single active state
$s$ player 1 can Wait or Drop. Players 2 and 3 can each
Stay or Quit. With both staying, Wait loops at $s$ with
stage payments $(1,0,0)$ and Drop goes to a live
zero-payment self-loop $t$. Other current payments are
zero. Any quit terminates, paying each quitter one
and any staying opponent zero. Player 1 then gets
one for Wait and two for Drop.

The controller has level one at $s$ by Wait and the
upper bound against both opponents staying. Mark Drop,
which leads to level zero against those opponents.
The two labels point to one another. In the original
game prescribe Drop and both quits at $s$. A single
change cannot prevent termination and cannot improve
its author's terminal payment.

In the modified game at $s$ let each opponent quit
independently with probability $q$, and let player 1
mark with probability $m$, where
$$
       q=1-\sqrt{1-K^{-2}},\qquad
       h=2q-q^2=K^{-2},\qquad m=\frac{q}{K-1+q}.
$$
Using continuation one for every player, the controller
is indifferent since $K^2h=1$. Each opponent is
indifferent since $Km+(1-m)(1-q)=1$. Repeating these
products gives the claimed terminal means and no
profitable replacement in the terminal evaluation.
Indeed whatever a single player does, each step has
termination probability at least $\min(h,m)>0$ and
the conditional one-step bound holds. Truncating
therefore gives pairs in $X_s^K$ and the geometric
tail also gives the uniform average conclusion at
this fixed price. Here
$$
  \mu=\frac{m}{m+(1-m)h}
      =\frac{q}{q+(K-1)h},\qquad K\mu\longrightarrow\tfrac12 .
$$

In fact **every** sequence of laws at $s$ from these
sets has $\liminf K\mu\ge1/2$. The upper estimates
of (2) use only nonempty sets of experiment limits
at the live states reachable before a modified stop,
here just $s$. No failure assumption is needed for
those estimates. In particular the unmarked double
quit has mass $O(K^{-2})$ by the bound on $h$ and
summation of $h^2$ as above. Each opponent can ensure
one by quitting immediately. Their total payment is
one on unmarked solo quits, two on the unmarked
double quit and at most $2K$ on marks. Consequently
$$
                2\le1+(2K-1)\mu+O(K^{-2}),
$$
which proves the assertion. This is a limitation
of eliminating marks by a vanishing expected payment
in these particular auxiliary games.

The inspected fixed-menu target is
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
All proofs here are ordinary mathematics only.

**Next question.** When there is a cycle, can the
necessary constraints be combined with the original
payments on simultaneous quits, which do not enter
the graph?
