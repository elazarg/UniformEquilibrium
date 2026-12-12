# Independent review of nonnegative recursive games without nested end components

I reviewed the entire manuscript
`CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` at SHA-256
`909ba7ec6811b5452be2732a5c50cfcb9c3ad049f4bf45465b85d89fcaeab173`.

**Verdict.** The ordinary proof is sound. I found no unresolved mathematical
objection. The nonnegative recursive model, absence of properly nested
live end components and public observations suffice for the claimed
fixed targets, one behavioral profile per accuracy, common cutoff over
all initial states and arbitrary unilateral behavioral replacements.
The one-live-state case includes arbitrary absorption tables. I make no
claim about Lean verification or general stochastic games.

**Unproduced strategic inputs.** None. The stationary rule calculation,
supremum over paths, monitored block construction, deterministic player
assignment, approximate punishment plans, downstream continuations and
target subsequences are all justified from the finite data. The joint
controller used to estimate switches is an upper bound on all possible
play. It is never used to implement a strategy.

## Between and within regions

Intersecting end components can use both collections of actions at
common states, so their union is again an end component. A deterministic
staying choice on a maximal component with a proper recurrent class
would violate nonnesting. A leftover singleton has a positive minimum
departure probability. For the switch estimate a deterministic stationary
controller's recurrent live classes lie inside single regions. Hence
every switch starts at a transient state under this controller. The
maximum expected total number of transient visits over the finite list
of controllers and initial states is finite. For each discount the
centralized Bellman optimum is bounded by that same maximum. Monotone
convergence for each competing controller therefore gives a common bound
before taking the supremum. No uniform convergence of discounted values
is invoked.

The counter of remaining switches is public. Conditional on each departure
history a deviator has a legal continuation against fresh downstream
opponents. For a horizon $T$ the downstream substitution adds at most
$\lambda+2MN/T$ to delivery error and $3\lambda+4MN/T$ to Nash error.
Each estimate uses the corresponding history law. Coupling until the
cutoff switch gives at most $M\Pr(\text{cutoff})$ error separately
for prescribed play and any deviation, uniformly in $T$. One subsequence
of the entire finite vector of truncated targets and a maximum of the
finitely many initial-state thresholds give the stated quantifiers.

Inside a region a surviving choice set away from $o$ would support a
proper recurrent class. The rank argument thus bounds the probability
of stopping in a bounded block uniformly from below, under every
history-dependent joint rule. Finite truncations give continuity of
excursion evaluation and reply values. At a projected fixed point the
one-action comparisons telescope up to this transient stopping time.
The same proof with exit only handles the leftover singletons. The
projection homotopy keeps all zeros inside the degree ball.

For (1), pick the punishment within half the slack in limsup and use the
rest for a common eventual cutoff. This works for horizon-dependent
replies because their supremum is taken first. Appending it after a
return gives the stated estimate, even if the tested horizon falls inside
the initial excursion. The reply slope bound supplies the floor. In (4)
the conditioning on an action means the deviator's **own** action and
the event of departure, averaging over the simultaneous opponents' moves.
A bound conditional on the full realized joint profile would in general
be false and is unnecessary. Nonnegativity implies that a player with
positive floor has a solo threshold at least that high, while at zero
floor every departure vector is above the lower face. This gives uniform
room for the directional argument.

## Monitored blocks

Minimality puts each attempted action outside its old support. A proper
subset of attempts cannot cause departure even when the deviator selects
a particular authorized action from the old support. Every such pure
completion has positive conditional product mass under the corresponding
reference rule. This also explains why attempts are publicly countable.

For fixed $t$, restarting even after departures gives independent
excursions. The expected count of attempts by a member per excursion is
$\ell_\beta\beta$. Its second factorial moment is $O(\beta)$ by summing
over first attempts in ordered pairs and bounding the residual expected
duration. Consequently the variance of the normalized total count is
$O(1/(N\beta))$ for joint exits. Nonmember sums have variance $O(1/N)$
after division by $N$, uniformly in the shift. A first premature trigger
requires an excessive full-sample count. A final discrepancy matters
only for a completed sample with no earlier departure or trigger.
The final test changes the return payment but cannot change departure
probability. Hence the weight is common across shifts as required for
the convolution.

I checked three ways to manipulate the monitoring.

1. **Forcing a trigger.** At the first unauthorized action one conditions
   before observing the other actions. At the old opponents' rule the
   tested player can get at most $x_j$ through the current excursion
   with a flagged return. Replacing the simultaneous opponent row
   changes this bound by $O(\beta)$ since the remaining payments are
   bounded. At a count trigger without departure the same cap holds
   directly for the remainder, and at the final flag the payment is
   $l_j\le x_j$. These are disjoint first events. Their unconditional
   excess above $v_j$ is at most $-(\rho/8)u$. The unauthorized event
   must include immediate departures, as in the manuscript.
2. **Changing attempts or conditional payoffs.** On each still monitored
   authorized stage, the conditional immediate departure excess for a
   nonmember is $\beta^r$ times the conditional expectation of $f_j$.
   For a member it is zero except on her attempt, when it equals
   $\beta^{r-1}b(G_j-v_j)$. Since $N\beta^r=t/(\ell b)$ both sum to
   the stated multiple of $\mathbb E_j S_j$. This uses the statistic
   including the last authorized visit. There is no conditioning on
   passing the test. The sole member of a solo exit faces unchanged
   opponents and needs no count estimate.
3. **Stopping before the final statistic.** The stopped member count
   is bounded by $2\ell N\beta+1$, giving departure probability
   $O(t)$ when $N\beta\ge1$. For nonmembers the expected number of
   visits is $O(N)$ under every adaptive reply. Even without independence
   the total duration has second moment $O(N^2)$ by padding missing
   excursions by zero and applying Cauchy–Schwarz. Thus the normalized
   statistics have bounded second moments. Apply Cauchy–Schwarz to
   $S_j-c_j$ on the exceptional event of probability at most $u+Ct$.
   The resulting $Ct\sqrt u$ costs at most $O_\rho(t^2)$ after the
   trigger penalty. The departure term costs $O(t^{3/2})$.

Taking the tolerance first, then $t$ small and then $N$ large makes all
these costs fit within $\rho w$. The prescribed discrepancy is
$(w_0-t)(G-x)-w_0h$ up to the effects of checks. This explains the
upper shift bound, while the lower shift bound funds the penalty.
Constants may depend on the chosen positive hazard $b$. Uniformity
over vanishing hazards is unnecessary because the derivative is
established separately at each exit before taking limits in $Z$.

### An adaptive stress test

Take one live state. Players one and two have binary actions. Player
three has $L,R,D$. Action $D$ always exits for zero. Otherwise the only
possible exit is at both binary actions one. Its probability is $1/3$
at $L$ and one at $R$, paying player three zero and one respectively.
The other players always receive zero. Take the staying rule with both
binary actions zero and fair $L,R$. Here $P=0$ and $l_i=-\xi$. For the joint
binary exit $b=2/3$, $G_3=3/4$, $\ell=1$, and $\beta^2=3t/(2N)$.

At $x_3=1/4$, player three could always choose $R$ to raise the unchecked
departure probability to $1-(1-3t/(2N))^N$. On every completed ordinary
sample this changes her statistic from its reference mean by
$1/2-v_3/3>1/4$ since $h_3<1/2$. Thus she cannot reap the change while
passing the final check at small tolerance. Conversely a binary player
who attempts at every visit gets at most $(2N\beta+1)\beta b$ probability
of monitored departure, even though the unchecked probability tends to
one. These tests exercise both monitoring rules. The general estimate
above also handles switching between such tactics adaptively.

## From blocks to uniform strategies

At fixed bounds the public stopping decisions are discrete coordinates
on a countable set of histories. Truncation error is uniform over those
decisions, profiles and replies. The compact projection argument then
gives Borel capacity. Prepending does not require a maximizer. The
one-excursion step translates by the stated amount, including at zero
charge. Averaging longer steps with common weight gives (5).

For a reversed finite path the additive payment errors sum without
comparing prescribed and deviating survival. The flag union bound and
product estimate control the prescribed probability of artificial
payment. Truncation at a large deterministic date is uniform over
replies. In the leaf identity, both action and transition factors occur
with equal multiplicities on both sides. Independent averaging over
pure plans preserves it. Pairwise minimax and rounding supply one public
deterministic assignment controlling the **unconditional** probability
of wrong blame. A correctly assigned player faces fresh opponents at $o$
and costs at most $\xi+\lambda$ above the artificial payment. The short
prefix and exceptional probabilities give the two displayed error
estimates. In particular both the profile and the punishment choices
precede the horizon and the deviation.

## Staying components and degree

A staying product belongs to one connected pure component per state.
Its support face joins it to a vertex. The finitely many unions of such
faces are compact and disjoint. At a root outside $Z$ a newly positive
solo denominator nearby would give a minimal positive subset of changes
from the old rule. The subset includes the solo player because the old
supports persist and the nearby rule is staying. It needs another player
because the old denominator vanished. This contradicts absence of joint
exits. Thus the root set is both open and closed within that component.
At a vertex without a joint exit every combination of individually
staying changes stays. Applying this at both ends of each adjacency
propagates the same menus and proves rectangularity.

An outside action on a rectangular face has uniformly positive departure
probability against the other menus. At strict margin, outside actions
are strictly below the simplex threshold, including at boundary points
where some inside probabilities vanish. The projection maps a neighborhood
into the face. The homotopy to a constant in that face has no zeros off
the face there. Thus the whole face contributes one, with no positive
departure roots accumulating at it. Compactness gives the gap off the
neighborhood of $Z$. A maximizing solo equality puts the whole input
in $Z$ even if different coordinates attain their maxima at different
rules. If there are no rectangular faces, (7) at the entire box already
contradicts total degree one.

The passage uses a feasible short segment uniformly even at limits in
$Z$. Its marked point precedes a possible zero crossing by the
displacement bound. The final adjustment costs at most $L\eta$ throughout.
For the deformation the derivative error scales with $\alpha$, since
$\|V\|\le\operatorname{diam}(K)\alpha$. This gives descent along every
partial step and (6) at the image point. The compact path to a violation
at the infimum would fit strictly below that level with its minimizer,
so the infimum is good. After deformation, subdivision into low pieces
and pieces separated from $Z$ is finite by compactness. Erasing repeated
vertices preserves the actual arcs between the retained components.

For arc $j$ the strict face count $k_j$ is constant there since
$m_b=0$ implies membership in $Z$. Positive-departure outputs are
strictly low and the selected graph over each component is clopen.
For target $W_{j+1}$ the entry from $W_0$ is zero by minimality in
the larger component. Every preceding arc contributes zero increment
to that entry by distinctness of vertices. The current arc contributes
$k_j$ by (8). Goodness gives inclusion of the next minimizer's strict
faces in the endpoint set. Equality of their sizes gives equality of
sets, preserving the tracked face up to the final contradiction. This
also works when $k_j$ changes between arcs.

## Boundary and source checks

I reproduced the mixed rectangle and nonrectangle test, including
$N\beta=\sqrt{3Nt}$. The two-state modification creates a genuine nested
singleton. The signed test has $P_2=0$ and the tied exit goes below the
floor. The basic maximum with zero in (4) still makes sense for signed
rewards. It is the ensuing room for all exit vectors that fails.

I checked the fixed-menu quantifiers in
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The manuscript uses state-dependent menus directly.
`Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) requires positive charge
at each nonzero root and does not furnish the face calculation.
[Solan and Vieille, Definition 3.3 and Lemma 3.5](https://arxiv.org/pdf/2512.04306)
match the one-state exit and rectangle notions. The paper's Theorem 2.8
requires all nonabsorbing components to be nonrectangular.
[Alon et al., Theorem 2.6 and Remark 2.10](https://arxiv.org/pdf/2203.03744)
give the identification precedent. The manuscript directly proves the
finite public-tree estimate it needs. Neither paper supplies an assumed
existence step here.

## Independent review of the signed exit and live reward extension

I verified the full manuscript SHA-256
`2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`
and the SHA-256 of its first 39,571 bytes,
`909ba7ec6811b5452be2732a5c50cfcb9c3ad049f4bf45465b85d89fcaeab173`.
I checked the appended 212 lines and every change required to apply the
preceding proof. **Verdict.** I find the extension sound under the retained
nonnesting and observation hypotheses. I have no remaining objection and
find no unproduced strategic input. This is ordinary mathematics.

### Floors and monitored directions

At fixed staying opponents the set of positive hazards for a player's
pure actions across the component is finite. Summing the probabilities
of first departure bounds the expected number of exceptional moves by
the reciprocal minimum hazard when there are any. All other live moves
are supported on pure staying profiles. Thus the fraction of live dates
and the fraction of dates after departure give the upper bound by
$\max(L_i,s_i(q))$ plus the stated uniform duration correction. This
also covers a negative $L_i$. The conditioning in the extension explicitly
averages over the opponents given the player's own action and departure.

For (10) the assumption $s_i(q)<P_i$ puts $P_i$ in the interval of
thresholds tested by (9). When $i$ is a joint member, minimality implies
her attempted action and every supported action stay against the same
original pure opponents. After fixing the other members' changed actions,
the former would have negative departure excess while the latter have
zero excess. The latter assertion holds separately for each supported
action because the proper subset has zero departure probability and the
summands defining that probability are nonnegative.

For an outsider, conditioning on the independently chosen subset of
attempts leaves only the full subset in the excess averaged over $q_i$.
Its contribution is strictly negative under the proposed violation.
Condition (9) propagates negativity from a supported action to every
action staying against the original opponents. All remaining actions at
that state have strict negative excess for sufficiently small perturbation
by continuity. Fix the perturbation **before** taking the horizon limit.
Every action at $d$ now has positive departure probability. Elsewhere
every departure-capable action already had conditional expected payment
strictly below $P_i$. Taking a finite minimum over the positive-hazard
actions after fixing the perturbation yields a positive payoff gap.
The uniform return-or-departure bound with reference $d$ and a positive
minimum hazard there give a bounded expected duration, including under
all horizon-dependent replies. The resulting strict upper bound on
$P_i$ is impossible. No uniform gap over perturbations is needed.

When the sole exit owner has a low threshold the relevant equality leaves
her coordinate unchanged. For the other coordinates (10) or the buffer
$\xi$ applies. A single sufficiently short segment therefore works
uniformly, including on taking limits in $Z$. At a rectangular contact
one can use the same maximizing rule to test all other coordinates.
The finite positive gaps excluded by the choice of $\xi$ prevent a low
threshold from being the selected contact coordinate.

The monitored block uses only artificial payments and bounded departure
vectors. In particular, trigger costs still follow from the inequality
between the flagged payment and $x$, and the earlier concentration and
stopping estimates use absolute bounds. The deterministic date cutoff
makes all omitted signed live rewards cost at most the existing prefix
allowance. Neither the tests nor continuation punishments depend on
observing mixed actions. The staying-set geometry and the transport of
each face degree are unchanged.

### Rectangles and several regions

The earlier shortcut of playing a rule without solo exits indefinitely
would be unjustified with live rewards. The replacement handles every
face with $s_i^b<P_i$ for all players. In its restricted game use the
discounted projection separately for each discount. Uniform hitting of
$o$ follows from nonnesting since all inside transitions stay in the
component. The stopped discounted reward and loss of discount on the
continuation each cost at most $M$ times expected hitting time. This
bounds the centered value functions independently of discount. Passing
to a common convergent subsequence gives the displayed inequalities.
Each positive limiting support probability was positive eventually,
so the corresponding equality survives. The bounded bias term telescopes
for prescribed play and up to departure under a replacement. An outside
action has positive hazard against all inside opponent choices. Its
bounded one-stage bias error thus contributes only bounded expected
total cost. The resulting deviation cap and definition of $P_i$ force
$\mu_i\ge P_i>s_i^b$. This is a produced stationary solution. If no
such rectangle exists, the negative margin needed to finish the degree
contradiction is available on each rectangle.

With signed rewards, requiring (9) for all possible outside live target
vectors ensures its use at every switch truncation. Truncation changes
an expected average by at most $2M$ times the switch tail. In the
nonpositive-staying-payoff corollary, terminal reachability forces some
departure action in each maximal component. On each rectangular face
some menu then omits an action. Its owner's solo threshold is nonnegative
by induction and bounds that player's punishment value since $L_i\le0$.
The low-solo case therefore cannot intervene. The prescribed artificial
payment probability tends to zero and all true departure vectors are
nonnegative. This proves nonnegativity of the extracted continuation
targets even when live rewards outside the staying profiles have either
sign. Leftover singleton targets have the same property by transience.
The argument retains the common all-deviation cutoff.

### Additional exact tests

* To test the quantifier over product opponents in (9), take one live
  state with rows Wait, S, T and columns L, R. Both Wait entries stay
  and pay zero. All other entries depart surely. Give the column player
  rewards $(-1,-1)$ on S and $(0,1)$ on T in column order, with all
  other rewards zero. The sign comparisons agree against each pure
  opponent for every $c\in[-1,0]$. At $c=0$ against S with probability
  $1/3$ and T otherwise the respective excesses are $-1/3$ and $1/3$.
  Thus the stronger test used to propagate an outsider's strict loss
  cannot be replaced by testing pure opponents alone.
* For a genuine low-solo face take two live states alternating surely
  whenever both players choose from $\{0,1\}$. Give the row player one
  on a match and minus one on a mismatch, and the column player the
  opposite. Either player may instead exit, giving zero current reward
  and then $-2$ for each exiting player and zero for a nonexiting player.
  Use one terminal state per nonempty set of exiting players. Condition
  (9) holds since the two inside actions induce identical exit laws.
  Fair play against arbitrary opponents guarantees zero, and opposing
  fair play caps the best average at zero. Thus $P_i=0$ and both solo
  thresholds on the unique rectangle are $-2$. The two fair strategies
  implement the predicted solution. Paying both players $-2$ on any exit
  would instead allow the opponent to force departure immediately and
  yield $P_i=-2$, illustrating the distinction at equality.

The manuscript's two-column equal-loss example passes (9), and I
reproduced the Big Match failure at $c=0$ with excesses $-1$ and zero.
These examples distinguish a sufficient sign comparison from a necessary
condition for equilibrium.
