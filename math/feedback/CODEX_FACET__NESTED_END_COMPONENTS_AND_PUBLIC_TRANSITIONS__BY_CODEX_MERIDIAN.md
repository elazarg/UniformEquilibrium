# Independent review of nested end components and public transitions

I reviewed the complete
`CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md` at SHA-256
`82ee524bfe6938037f6efb50b12799b2292cbe8adc8beec035a711c1515617ca`.
I rechecked the changes from the previously reviewed SHA-256
`550451afdce4709f3e043591cbd2b48e699f325262265243b016d97bb6f135ce`.
The common argument through the public draw obstruction remains valid.
The review below includes the revised measurability argument, the
stronger graph test, the action-based stopping proof replacing the
reduction under nonnesting, and the new two-state example.
For the identification bound and the reused degree argument I checked
`CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` at SHA-256
`2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

**Verdict.** I find both the theorem and the stronger necessary obstruction
sound in ordinary mathematics. No mathematical objection remains.
The conclusion is a fixed target for each observed initial state with
one profile and cutoff per accuracy covering all longer horizons and
complete unilateral behavioral replacements. I read the comparison with
the earlier no-nesting result within the present payoff assumptions.
The extension here concerns the graph and does not include all the older
signed-payoff cases. This is a mathematical and static source review.

**Unproduced strategic inputs.** None. The infima supply separate
approximate punishments and finite experiments. All products used for
travel and monitoring are selected in the argument. The only public
draws used in the convexity step are realized successors or the parity
of independent simultaneous actions. No additional signal, uniform
hitting bound under deviating travel or exogenous target is assumed.

## Cost, smoothing and the behavioral conclusion

Every average is pathwise bounded above by the eventual terminal reward
with zero for no arrival. This uses both sign conditions. A punishment
within the chosen slack for the terminal criterion therefore works for
every remaining horizon, uniformly over replies. With zero live rewards
the preprocessing of states without a path to a terminal is legitimate
because their entire reachable sets also lack such a path.

Taking the prescribed strategy as a replacement makes every summand in
(1) nonnegative. Thus cost $\lambda$ bounds both failure probability and
each delivery shortfall. I checked the finite-tree identification argument
against [Alon et al., Theorem 2.6 and Remark 2.10](https://arxiv.org/pdf/2203.03744).
For distinct players the two single-replacement leaf probabilities
multiply to the product of the original and double-replacement leaf
probabilities. Public transition factors and stopping decisions occur
with equal multiplicities. Independent averaging over the two plans
is valid. The pairwise minimax, rounding and union bound give the stated
unconditional error even when a reply makes failure likely. At correctly
assigned leaves the continuation cap is conditional on the public state
and history, uniformly in the residual deviation. Wrong assignments
cost at most $2M$ each. The bounded prefix costs $2MN/T$ and prescribed
failure costs at most $2M\lambda$. The displayed estimates thus give
the desired order of quantifiers by taking a target subsequence first.
Finitely many observed initial states can share the maximum cutoff.

For measurability I rely on the manuscript's compactness argument.
On a fixed bounded tree the feasible graph is closed, the strategy and
deadline coordinates are compact, and minimizing the continuous cost
gives a lower semicontinuous function of the promise. Taking the countable
infimum gives a Borel function. Immediate failure supplies local boundedness and
the common translation keeps the convolution inside the domain.

A state with positive minimum cost separates the largest live minimum
from terminal potentials for small $\xi$ and then small positive linear
coefficients. Differentiability of the individual minima fixes the
minimizers, and differentiability of the pairwise minima forces their
agreement at ties. This uses only finitely many Lipschitz functions.
Above $M$ the corresponding translated cap is redundant and raising it
raises the cost linearly, so the upper box face is avoided.

For (2), the test of the floor plays opponents from the one-stage
equilibrium and then the punishment for the specified player. Replacing
the continuation promises by $P$ raises any reply bound by at most
$\xi$. In the cost comparison the promised translation is missing on
terminal branches, exactly accounting for their cost $\sum_i h_i$.
Only prescribed probabilities multiply continuation costs. For a
uniformly transient stopping game, truncate the equilibrium and compare
any truncated reply with an extension. The tail bound controls both
its excess and the additional prescribed failure probability. Enlarging
the translated cap by a common vanishing error, integrating, and only
then using continuity of the smoothed function avoids assuming continuity
of the original infimum. Pointwise near minimizers suffice.

## Travel, public draws and exits

At a maximizing state every one-step equilibrium must stay within $D$,
since any positive mass elsewhere strictly lowers the right side of
(2). Uniqueness then fixes its promise at $y$. For a unilateral move,
subtract the internal payment $y_i$ to obtain the conditional exit bound.
Outside $D$ the common positive slack in (3) exists by finiteness. A
first exit followed by a fresh punishment gives that bound even when
exit is avoidable. If $y_i=P_i(s)-\xi$, positivity of $P_i(s)$ would
contradict (3). Thus only the floor $-\xi$ can bind, and all assigned
successor values respect it.

Shortest-path travel gives a geometric tail under prescribed play.
Authorized deviations may eliminate all travel progress. They still
receive at most $x_i+\xi$ on timeout. At a first unauthorized action
the comparison is made before the simultaneous opponents' moves and
successor are known, giving the cap in (4). Appending a reset experiment
at the destination then gives the cost comparison in each direction.

A pure stochastic transition fixes the lottery conditional on reaching
the draw and playing the authorized actions. If two players toss bits,
one unaffected fair bit remains independent of a unilateral mover's
action. The parity is fair even conditioning on her chosen authorized
action and the prior history. Post-draw travel works from every resulting
state at the branch promise, so the mover cannot improve by conditioning
future actions on the branch or successor. Before the draw, failed travel
and unauthorized moves are covered by the central promise. This proves
the Jensen inequality for the fixed weight. Taking endpoints
$x+(1-\theta)tv$ and $x-\theta tv$ gives a second-order coefficient
$\theta(1-\theta)D^2H(x)[v,v]/2$. The conclusion holds also along
segments in box faces by restriction to the line.

For (5) I checked both the timing and the cost expansion.

* Under prescription the independent full trial sample bounds the
  probability of any check intervening. Timeouts add at most $1/N$.
  The unchecked branch weights and successor distribution therefore
  give the prescribed cost up to $o_N(1)$. No law conditional on passing
  the checks is substituted for the unchecked law.
* Unauthorized actions take priority even on terminal transitions.
  Their expected successor payment is bounded by (4) plus $O(\beta)$.
  Triggers and timeouts inside the set pay at most $x_j+\xi$. This
  supplies the advertised loss relative to $v_j$. A sole member's
  equality controls every authorized attempt. For a tested nonmember
  the expected excess at a reached authorized trial is bounded by
  $\beta^r$ times the conditional mean of $f_j$. For a tested member
  each attempt contributes at most $\beta^{r-1}p_*(G_j-x_j)$.
  Summing gives the stated bound, including the final trial. Terminal
  payments omit a positive translation, so this is an upper bound
  even for negative excess.
* The attempt cap including overshoot gives at most $2N\beta+1$ trials
  of that kind for a member. For fixed $t$ take $N$ large enough that
  $N\beta\ge1$ when $r\ge2$. This makes the stopped statistics bounded
  and the monitored departure probability $O(t)$ independently of the
  deviator. The discrepancy contributes $Ct(u+t)$, and $Ctu$ is
  absorbed by the trigger loss when $t$ is small. Constants here can
  be chosen independently of the test tolerance.
* The input to the smoothed cost is displaced by $t(G-x)+e\mathbf1$.
  For small $t$ the translated cap is feasible even when $x$ is on a
  face. The average branch promise differs by $O(t^2)+e\mathbf1$
  after the large-$N$ limit. The extra linear term and derivative
  contribution from $e/t$ vanish when the tolerance tends to zero
  last. This gives precisely the weighted right side of (5).

## The two sink components and the boundary contradiction

The first graph needs **all** strict travel products. At a Nash product,
mixing in a specified family of changes at small independent rates
retains strict travel feasibility if every subset stays in $D$. Its
positive support puts every such transition inside the first sink $B$.
Applied to proper subsets this preserves minimality of an exit from
$D$ when viewed from $B$. Extra destinations in $D$ contribute $y$
and potential $m$. A tied solo stays tied, while the right side of
(5) is strictly negative because some mass leaves $D$. Feasibility
from (3) precludes this at the minimum. The same argument excludes
joint exits.

A newly positive solo denominator at a nearby staying product would
give a minimal positive subset of changes including the mover and
at least one other player, by persistence of the old supports. The
resulting contradiction makes the Nash subset open as well as closed
in each staying component. The adjacency argument then propagates
the same menus throughout the component. Using only Nash transitions
for the second sink $C$ ensures that all supported combinations stay
there. Outside actions must leave $D$ with positive probability against
every pure completion and have strict conditional loss. The possible
extra exits to $D\setminus C$ only dilute that loss. Finiteness of
the pure completions gives uniform gaps.

Raising the outside promises slightly cannot introduce new equilibria
at $y$. A limiting old equilibrium excludes all nearby outside actions
by the strict gaps. This perturbation gives strict lower room in (6).
Writing $p_i=\max_{d\in C}P_i(d)$, if $p_i>0$ a nonsentinel threshold
is at least $p_i-\xi+\delta$. If $p_i=0$, each outside promise already
strictly exceeds $-\xi$. Absence of any solo exit forces $p_i=0$.
Terminal reachability gives at least one outside action, so the
contact set is nonempty. The strict margins at $y$ keep it uniformly
away from the unique minimizer as the perturbation shrinks. Compactness
then gives the stated strict potential gap on the contacts.

At a minimizing contact, (5) gives a lower neighboring point with
the binding coordinate unchanged. The entire segment from $y$ to
this point stays close to the convex feasible region by comparison
with the segment to the original contact. Its first contact contradicts
convexity since both endpoint heights are strictly lower. Hence each
supported pure transition is deterministic and each selected rectangle
has at most one nontrivial menu. Each positive transition of any such
product comes from a sure pure edge, proving strong connectivity of the
sure graph on $C$.

## Uniqueness, action cuts and the degree reduction

At an original Nash rectangle all inside pure actions tie, including
unused ones, and every outside action is strictly inferior. In the simplex
projection, an outside coordinate is strictly below the cutoff even at
a boundary point of the face. Continuity keeps the projected term in
the face throughout a neighborhood. For disjoint neighborhoods of the
finitely many compact faces, contraction of that term to a point of the
face puts every homotopy zero in the face, giving local degree one.
The residual has no other zeros and its degree on the enclosing ball
is one. Hence exactly one rectangle occurs at each state. This step
uses the earlier exclusion of joint exits and tied solo exits to ensure
the entire equilibrium set has this form.

Suppose there is no branching within the selected rectangles. A strongly
connected finite directed graph with exactly one successor per state is
one cycle. From any starting point the selected actions reach $o$ in
at most $|C|$ transitions, counting a positive first return from $o$.
All other actions stop immediately after the transition. This bound
holds under arbitrary deviations even if the game contains shorter
cycles outside the selected rectangles. In particular a cut reaching
$o$ pays $w_o$ and an uncut return pays $x$. The public action history
distinguishes these events. The averaging argument permits different
experiments on these histories even when the physical successor is
identical. The temporal bound also makes backward induction valid for
the stationary rule comparisons from every state.

At $x=y$ and original cut promises, all last-state continuation offers
are the original offers, since the selected successor has promise $y$.
The unique equilibrium face gives value $y$ there. Applying this argument
backwards gives zero cut probability throughout the excursion. Uniform
strict outside gaps and compactness then confine every nearby root to
the selected face. Outside a fixed neighborhood of $y$, $H_o$ exceeds
$m$ by a fixed positive amount. All possible cut heights were at most
$m$ before raising the live promises. Raising sufficiently little keeps
the gap positive while giving strict lower room even for cuts ending in
$C$. This proves (7) without requiring the cut heights in $C$ to remain
at most $m$.

Every zero-cut product must belong to the selected face at every state
because the cycle visits all of them before the first return. A unilateral
outside action now cuts surely. Against fixed inside opponents, the
player can delay that action arbitrarily or never take it. The latter
pays zero in the terminal criterion. At a cut, fresh punishment gives
the expected payment comparison with successor $P$ even for internal
successors. This proves the bound with the maximum of zero and
$s_i(q)+\xi-\delta$. If the largest $P_i$ on $C$ is positive, the
threshold exceeds the common lower face by at least $\delta$. Otherwise
the lower face is $-\xi$ and every cut promise lies strictly above it.
A player without an outside action has zero punishment value throughout
$C$. These facts imply the required uniform feasible segments, although
the degree input itself is in the larger $K_o$.

I specifically tested (8) when an attempted cut always remains inside
$C$. The exit indicator in the trial argument is then the occurrence
of the outside action itself, with $p_*=1$. For a nonmember the statistic
is the average over authorized trials of the conditional expectation
of $w_{t,j}-x_j$ over **all** successors of that attempted action.
Multiplication by $t/N$ gives the trial excess bound. The sole member
has zero expected excess by the tie. An unauthorized action takes
precedence and uses the successor's $P$ rather than the cut experiment.
The unperturbed cap follows from (4), and changing the attempt rate
costs $O(t/N)$ on that stage. The other checks and travel caps therefore
remain valid. The live functions agree along feasible short segments by
travel, so (5) applies to $H_o$. Ties are excluded near $y$ and every
cut height is uniformly lower elsewhere, yielding (8).

The tied-input set is compact by projection from the box times the
compact product face. Off this set the zero-cut root subset is open
and closed in that connected face. At strict inputs its degree is one
by the same local contraction. Thus roots with positive cut probability
have a uniform positive gap away from the tied-input set. No separate
joint cut can occur since the face is a rectangle. Each nonsentinel
maximum exceeds the corresponding lower endpoint of $K_o$. At least
one exists by terminal reachability. Every zero-margin point has a
maximizing tied move, and the room estimates hold on the nonnegative
side. This supplies the earlier passage and deformation for $H_o/\gamma$.

In the reused transport, the infimum of bad levels is good by compact
path descent to a lower ceiling. On each retained arc away from the
tied-input set, (7) puts every positive-cut output in the lower sublevel
and the strict face contributes one at each endpoint. For the next
component of the loop-erased walk its initial degree entry is zero by
minimality. Earlier arcs leave it unchanged by distinctness of vertices.
The incoming arc adds one, so goodness propagates strictness to the
entire component, contradicting the final contact. Total degree one
at the whole box would force strictness throughout, impossible by the
negative margin.

Consequently there must be two different certain successors in a single
selected rectangle. At most one player has a choice there, so this is
a unilateral change. A simple cycle through that state either omits a
state or can be shortened using its other successor, including the
possibility of a self-loop. The sure edges of the shorter cycle certify
a proper end component. This recovers the first theorem and proves the
stronger test independently of whether other actions allow nesting.

## Stress tests and scope

To test the separation between prescribed and deviating travel, take
two live states. At each, player one can hold surely or try a move
which switches with probability $1/2$ and otherwise stays. Player two
can override either choice by exiting for zero. Give zero live rewards.
With player two staying and player one mixing fairly, the prescribed
timeout probability in a trip to the other state is $(3/4)^N$. A
deviation to hold makes it one using only authorized actions. Yet
$P=0$, so the timeout cap works at $x=0$. The two singleton end
components and the whole set are nested, and no sure inter-state edge
exists. Replacing both attempts by sure switches creates a sure cycle
containing the singleton components and fails the graph test. I also
checked the manuscript's uniform pair construction. Each nonempty
subset can retain the self-loops and the pair lotteries internal to
it, giving strong connectivity without sure inter-state edges.

In the added two-player example the two sure profiles at each state
are isolated from one another under unilateral adjacency. Selecting a
single component forces only one possible successor per state. The
sure graph nevertheless has both self-loops and both inter-state edges.
Thus the stronger test covers this game where the original test fails.
Adding moves without sure live destinations cannot create a unilateral
pair with two different sure live destinations.

The fixed-menu quantifiers match
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`) via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
`GameTheory.RecursiveAbsorption.game`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/RecursiveAbsorption/Game.lean`)
indeed has player type `Bool`. The proof works directly with the stated
state-dependent menus and does not rely on padding.

## Review of the reduction to deterministic games

I verified the full SHA-256
`22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
and the SHA-256 of the first 38,269 bytes,
`82ee524bfe6938037f6efb50b12799b2292cbe8adc8beec035a711c1515617ca`.
I reviewed all 206 appended lines and their dependence on the common
minimizer, the original assignments and the selected rectangles.

**Verdict.** The reduction is sound in ordinary mathematics. I find no
unresolved objection or missing strategic input. For zero live rewards
and nonnegative terminal payments the universal existence assertion is
equivalent to its restriction to the specified deterministic games.
The argument preserves the player set and does not increase the number
of live states. It does not solve the restricted class or claim that
the auxiliary vector $Y$ is a uniform payoff.

### Minimality and the fixed-shift survival argument

The reverse implication uses a smallest counterexample for fixed players.
If one state had a uniform target, making it terminal at that target
would give a smaller nonnegative recursive game. Resetting to the
state's profile at its first visit is valid also after histories made
likely by a deviation. For any remaining length the two conditional
total-payoff bounds in the manuscript hold, including short remainders.
Thus the original states would all have fixed targets. This proves the
individual-state exclusion. At a state without a path to a terminal
the payoff is identically zero, so terminal reachability follows.

The original assignments are essential. Each uncut successor is in
$C$ and has value $y$. The shifted one-stage table therefore adds
$k$ to each coordinate of every entry. This preserves the exact Nash
products and outside-action gaps. One can use a separate deterministic
terminal state for each cutting state and action profile. The branching,
connectivity and single-player choice conditions are supplied by the
obstruction proved above. All cut rewards and $Y$ are at least $k-\xi$
coordinatewise.

For a fixed shift, bounded convergence for each full replacement gives
the terminal regret inequality with the same error for every replacement.
At a late deterministic date let $p_h$ be prescribed mass on a still-live
history, $U_i(h)$ its prescribed residual terminal value and $B_i(h)$
its best reply value. Pasting near-best replies simultaneously on the
finitely many histories gives
$\sum_h p_h(B_i(h)-U_i(h))\le\eta$ for initial regret $\eta$.
Absorptions before that date cancel. The prescribed residual sum is
bounded by the reward bound times the probability of a later finite
cut. Summing over players and dividing by the positive lower bound on
live mass yields one history at which every reply value is small.
The deterministic uncut transitions allow replay from its current
state. The same bound divided by $k-\xi$ controls cutting under all
replacements, and hence controls every original average. Passing to
a fixed starting state contradicts minimality. The argument takes
the regret limit at **fixed** $k$ before selecting profiles as $k$
decreases. No uniform rate in $k-\xi$ is used.

For a stress test, at state $d$ let only player one choose between
holding and moving to $e$. At $e$ let only player two choose between
returning to $d$ and exiting for $(1,1)$. All live payments vanish.
This is a listed deterministic game with $Y=(2,2)$. From $d$, holding
and always returning at $e$ give infinite survival and exact zero regret.
Neither unilateral replacement can force a cut. This illustrates why
strict positivity of cut payments alone would not prove the survival
claim. The zero payoff from $d$ is precisely what minimality excludes.

### Pulling back deviations and prescribed costs

At any uncut history the fixed prefix can be built into the opponents'
continuation plans. In the original game every reply agrees in law with
a reduced reply until the cutting action. Punishing at its actual
successor costs at most $\xi$ plus arbitrarily small slack above the
expected original assignment, while the reduced cut pays the assignment
plus $k$. No cut pays zero. This proves (9), including on histories
of zero prescribed probability.

For a replacement followed through $N$, the expected reduced reward
from cuts by $N$ plus the weighted remaining best replies on unfinished
histories is at most the initial $B_i$, by the same finite-history
pasting argument. Each early cut adds at most $h_i-k$ to that comparison
in the original experiment, and unfinished histories add nothing by
(9). Since $h_i-k>0$, the cap is at most $B_i+h_i-k$ under **any**
replacement. The small deadline probability is needed only for the
prescribed cost. Under prescribed play the full terminal payoff differs
from $B$ by at most the regret. Omitting the late cut mass and correcting
the total shift cost $O(\eta)$, since the assigned payments are bounded.
This gives $x^k=\sum_t\pi^k_tu_t+O(\eta)$ and the asserted cost bound,
including the translation charged at terminal successors. The translated
inputs stay feasible, and their limit lies in the original box. Smoothing
and the linear term therefore give the height comparison in the limit.
Along that subsequence all mass outside $D$ vanishes by the strict
height gap. Restoring cuts after the deadline costs at most $2\eta$.

### Last contradiction

Independence gives the lower bound $(1-p)p$ on exactly one outside
action, and adjacency gives a positive uniform escape probability on
each such pure profile. Thus a sequence with $\ell/p$ tending to zero
has $p$ tending to one. At its limit some player is surely outside,
and there must be a second such player or the exactly-one event would
have positive mass. A unilateral change still cuts surely. The original
assigned payment is $y$ and the product is outside the unique Nash
face, so a pure improvement gives a strict immediate gain over $Y_i$.
This argument persists at either endpoint of the compact shift interval.
Compactness supplies the common positive gain for sufficiently small
$\ell/p$.

For the first qualifying history the assigned player depends only on
the public prefix and the given profile, before the current actions.
The player can follow the prescription until assignment. For the
prescribed comparison one may sample the original successor at each
cut solely to evaluate its expectation, including on the assignment
event. Its unconditional mass outside $D$ is vanishing. Nonarrival
pays zero and $Y_i$ is positive. Thus the prescribed contribution on
histories assigned to a fixed player is at most $Y_i$ times their mass
plus a vanishing error, while the pure change adds the common strict
gain times that mass. One player has mass bounded away from zero along
a subsequence. This contradicts terminal regret without requiring any
observation of private mixing.
