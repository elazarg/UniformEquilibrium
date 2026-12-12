# Independent review of nested end components and public transitions

I reviewed the complete
`CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md` at SHA-256
`550451afdce4709f3e043591cbd2b48e699f325262265243b016d97bb6f135ce`.
For the identification bound and the reused degree argument I checked
`CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` at SHA-256
`2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.

**Verdict.** I find the ordinary proof sound under the stated graph,
payoff and observation hypotheses. No mathematical objection remains.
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
infimum gives a Borel function. Coordinatewise monotonicity alone would
be insufficient in several dimensions. For example, an upper set can
contain the strict upper half-plane above a decreasing diagonal and an
arbitrary non-Borel subset of that diagonal. This caveat does not affect
the compactness proof. Immediate failure supplies local boundedness and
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

## Auditing the degree reduction

Assuming no proper end component in $C$ gives the stronger duration
estimate under arbitrary play by rank deletion. Only here is that
uniform estimate required. At unperturbed $y$, the stopping comparison
from **each** starting state gives potential at most $m$. Root outputs
are in the corresponding boxes and must be their unique minimizers.
This identifies every one-action continuation with the old Nash
assignment. Compactness and strict outside gaps confine nearby excursion
roots to those original rectangles, with neither positive departure nor
a solo tie or joint exit. Outside this neighborhood the strict gap of
$H_o$ above $m$ survives a sufficiently small outside perturbation.
The two requirements on perturbation size are compatible. This proves
(7) and supplies the gap used for (8).

For a staying root, (6) puts the input in the common box $K$ even
though the degree calculation uses $K_o$. The rule supports travel
by irreducibility and has slack in (4). The smoothed functions agree
along the feasible directions, so the directional inequality transfers
to $H_o$. The lower room just checked is uniform, including limits of
exceptional inputs. Every rectangular face has an outside action
somewhere, and a nonsentinel threshold strictly above the lower endpoint
of $K_o$. This strict inequality is all that the earlier passage needs
for lowering the marked coordinate. The new thresholds need not exceed
the unshifted punishment values. At contacts the maximizing rule gives
the required derivative. Elsewhere the projected map sends a whole
neighborhood into the strict face, giving degree one by contraction
within the face. Positive departure is uniformly separated from zero
away from the closed exceptional set.

I rechecked the earlier deformation and degree transport with potential
$H_o/\gamma$. A compact connecting path at the infimum of bad levels
would already fit below it with the same minimizing point. Deforming
the path keeps the tracked margin positive and forces high pieces away
from the exceptional set. A finite subdivision and loop deletion
supply distinct low components. For the next target component the
initial degree entry is zero by minimality in the larger component.
Earlier arcs have zero increment to this entry by distinctness. The
current arc adds exactly its own number of strict faces. Goodness at
the lower level therefore propagates the tracked face even when the
number of other faces changes between arcs. Total degree one at the
whole box forces a globally strict face, impossible by the negative
margin. Thus $C$ must contain a proper end component. Its containing
maximal sure-edge component still contains that proper end component,
as required by the stated test.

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

The fixed-menu quantifiers match
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`) via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
`GameTheory.RecursiveAbsorption.game`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/RecursiveAbsorption/Game.lean`)
indeed has player type `Bool`. The proof works directly with the stated
state-dependent menus and does not rely on padding.
