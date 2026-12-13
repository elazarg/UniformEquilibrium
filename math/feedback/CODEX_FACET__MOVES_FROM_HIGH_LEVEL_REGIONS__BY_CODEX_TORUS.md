# Adversarial review of moves from high level regions

**Verdict.** I found no unresolved mathematical objection to the
ordinary proof. I checked the full 37,311-byte
[manuscript](../notes/CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md)
at SHA-256

```text
e5c50b8797aeb15986c20f565aea4e3a226d875d6dec2a800191b9a5356d0bea
```

I checked the changes against these previously reviewed arguments.

* [L0](../notes/CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md),
  SHA-256 `812482ee3449c7d5d05e46696709a726be9ae59a361ea1d39336af4a63817b6c`
* [C0](../notes/CODEX_FACET__CONSTANT_LEVELS_ON_END_COMPONENTS.md),
  SHA-256 `ec409671ff72edeba09784f52cd1a913714adffb34e3d060973aaa41155bb9f2`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

Failure at any start forces nested live end components of unsolved
states and one of the two stated patterns. In the first, the player
can switch alone from a profile staying in the smaller region to
one staying in the larger region with some lower successor level.
The second needs both the missing corner and the group switch by
other players at that state, with the smaller region at the
player's maximum in the larger one. The maximum requirement is
specific to the second pattern. Rectangular components of the
larger region's staying profiles exclude this pattern by unilateral
adjacency of the three staying entries. Excluding both patterns in
the original data gives existence. The proof leaves open games
having a pattern.

For fixed menus I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for the corresponding cases of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
Targets precede accuracy. Public conditioning on the start and a
finite maximum of thresholds cover all starts, all longer expected
averages and unrestricted unilateral behavioral replacements.
I found no missing strategic input. I ran no Lean or Lake check.

## First sink and the offset

L0's choice of solved continuations, its positive cost gap and
the first sink use the original statewise levels. In travel and
R's trials, a replacement may force an early unauthorized move or
a supported timeout. The former is evaluated at original levels
before observing simultaneous opponents, and the latter receives
at most the relevant common price plus $\xi$ inside the region.
The price bounds give strict slack under the common translation.
The geometric tail is required only under prescription. R counts
the departing trial before checking discrepancies, and its
conditional bounds survive arbitrary public histories. The
first sink forces some probability outside $D$ in each minimal
exit by the independent tremble argument of L0. This proves
strictness in (1). On the full-dimensional intersection the
gradients agree at $y$ by continuity from the interior. Every
positive partial therefore identifies a coordinate at the
individual floor of every state in $T$.

For (2) all products and all block travel are within one part
of an equal-level class. The level bounds on unsupported moves
still concern the entire original game. The discounts are
$O(\sqrt\delta)$ even when $a_i=0$, and $T_i^\delta$ converges
uniformly to $J_i$. The comparison by separation in L0 works
because only single opposing switches use this convergence,
with the error multiplied by the tremble probability. The
unchanged branch uses the discounted score. At fixed positive
$\delta$, (5) depends on the full current profile, but these
scores are held fixed in the reply update. This gives the
continuous unique maximizer in (6) for the Kakutani argument.

If fixed-order limits had positive hazards along unbounded orders,
a subsequence would approach an ordinary Nash product, since the
corrections after the discount limit are bounded by constants
times $1/n$. Even an action whose mass goes to zero, if supported
along the sequence, has limiting ordinary score equal to the best
score. Thus contributing singleton departures are tied. For each
pattern of outside actions, the unchanged inside supports make
zero limiting hazard exactly zero eventually. Every nonminimal
positive pattern is negligible compared with a minimal positive
subpattern by the extra small independent factors. The latter
has strictly positive limiting conditional hazard. At this one
ordinary limit the finite collection of contributing exit means
therefore satisfies (1) on its convex hull. In a coordinate
with $a_i>0$, the inequality $L_i\ge J_i$ kills both corrections
in (5), and the center gives $L_i\ge0$ at each fixed order after
the discount limit. Dividing by actual positive hazards gives
the contradiction. This needs no uniform gap across different
limiting products.

I tried to let the supported positive $J_i$ values mask a
profitable rare exit at the chosen finite order. On an action of
positive limiting mass the offset factor is bounded by
$h^{3/4}/q_i(\alpha)$ and tends to zero. At a positive limiting
hazard it instead tends to one. Write
$D_i=\sum_\alpha(q_i(\alpha)-w_i(\alpha))_+$ at the limit.
For $\lambda>0$ the supported marginal formula gives
$\lambda D_i\le\sigma_i$, since every positive summand has
$c_\alpha\ge\lambda$. Averaging that formula gives
$\lambda\le\sigma_i+D_i/n$. Hence
$$
  \lambda \le
  (\sigma_i+\sqrt{\sigma_i^2+4\sigma_i/n})/2
  \le \sigma_i+\sqrt{\sigma_i/n}.
$$
Some supported action has $q_i\ge w_i$ and gives the other
bound $\lambda\le1/n$. For $\lambda\le0$ the offset is already
large enough. Thus every positive-hazard action has ordinary
score at most zero. An unsupported zero-hazard action could
retain a nonzero offset, but its ordinary score is zero anyway.
Where the proof later needs equality to the center, $\sigma_i$
itself vanishes and removes this concern.

## Trying to evade the two patterns

At the second sink every minimal exit from $B$ is minimal from
$T$ and puts positive mass outside $D$. Otherwise all support
hybrids for the specified changes would give a forbidden
enlargement, or the first sink would fail. At an $i$-maximal
state with the indicated low exit threshold every departing
reply therefore has strictly negative $J_i$. Inside replies
have nonpositive $J_i$. The limiting Bellman inequality and
(4) put the center on replies preserving the maximum surely.
On the staying simplex $L_i=c_\alpha=0$ and $\sigma_i=0$.
Consequently (6) gives the center itself and (4) protects
against each single opposing change.

For (7), the full adjacency component at the high states matters.
A profile reached from a supported vertex by unilateral steps
that all stay high is trapped in the sink $C$. An enlargement
giving an outward transition from $C$ must therefore have a
profile with positive probability of a lower level. A minimal
set of changes from a supported pure baseline supplies the
group witness, since each proper subset connects back to the
baseline through high profiles. If it includes $i$, undoing
that change already supplies the first pattern.

I tested the possibility that a different remaining support
combination makes the group switch harmless. For the second
minimal set $J$, chosen against remaining marginals, **all**
proper subsets stay high for every such combination by support
positivity. Hence they stay in $C$. The switched entries are
outside the respective supports by minimality. For another
initially staying row $\beta$, any first escape from $B$ as
the switches are inserted would give the missing corner at
that step. With no such escape, a proper-subset entry in that
row stays high by absence of the first pattern, and hence
stays in $C$ by adjacency. At the full witness the other row
must go lower too. A high outcome there would stay in $C$
by the preceding column and supply the first pattern in the
reverse direction. For other remaining supports only the
absence of escape from $B$ is needed. Thus the same opponents'
independent trembles strictly lower the expected level of
*every* formerly staying reply, and all already departing
replies remain strictly negative. This contradicts Bellman.

As an exact small check, take two binary opposing switches.
Label entries by staying in $C$, staying high elsewhere,
staying in $B$ with lower mass, or leaving $B$. In subset
order $\varnothing,\{1\},\{2\},\{1,2\}$ fix the witness
row to the first label three times and the third label once.
Among the $4^4$ possible other rows, discard any adjacency
between the first and second labels, any vertical edge from
the first to third, and any initial escape by the second row.
Nine rows remain. Excluding a square from a column of two
first labels to a neighboring column with exactly one escape
leaves only the witness row itself. This checks the local
implication with two opponents. The argument above handles
arbitrary finite menus.

## The small error in (9) and contact

If all thresholds are below their floors, (7) now gives a
constant level vector on $B$. The perturbed enlargements connect
$B$ at arbitrarily small slack, so the common discounts of a
single part $A$ apply. Strict limiting marginal losses remove
all solo departing actions from the prelimit supports. Projecting
the center onto the remaining simplex improves the discounted
score, with smallest penalty there. At fixed $n$ clipping is
inactive there eventually, so the score of this projected reply
dominates its discounted score exactly. This avoids any error
priced at the projected reply's own hazard.

The positive-part term averaged under prescription is $O(h_B)$
by boundedness and zero increments on $B$. Thus $\beta_i$ is
$O(\sqrt{h_B})$. The offset factor averages at most
$h/(h+\delta)^{1/4}\le h_B^{3/4}$, since $B\subseteq T$.
The error is $O(h_B^{5/4})$, including zero when $h_B=0$.
The first term in (9) has the stated upper bound since
$b_i d_i/(1-d_i)=\delta\ell_i^A(1+o(1))$, and the weighted
continuation comparison uses only the original level differences
off $B$ and maximality within it. For the second term every
contributing minimal pattern is joint. On $T$ the weighted
quantity $a\cdot R$ vanishes, and each such pattern has positive
conditional chance of leaving $T$ given departure from $B$.
There are finitely many at the fixed limit. Equation (1)
therefore gives a strict negative coefficient even as $b\to a$.
If no such pattern exists, departure is eventually impossible.
In either case (9) contradicts the strict term of order $\delta$.

On the threshold subbox every lower-face coordinate is constant
on $B$ by (7). Hence protection makes the contact direction
feasible, including at equality with a floor. F's argument in
the intersection box then supplies the higher critical point.
At this point a tied departure only to $D\setminus B$ would give
feasible descent to $y$. All solo departures for lower-face
players therefore have strictly negative level excess using
the strict price room off $D$ in the tie case. L0's immobility
and centered indicator arguments now require constancy only for
these players. This recovers the deterministic rectangles while
retaining the original levels elsewhere.

## Checking C0 with different boxes

I tried to lose the common box on restriction to a smaller
deterministic region $E$. For any player whose outside thresholds
are at or below its floor there, Bellman gives an inside action
preserving the maximum at each highest state. A noncontroller
at a highest state must preserve that maximum on every retained
controller edge by the tremble argument. Thus a sink among the
highest states can have a retained edge to a lower state only
by switching the player in question, giving the first pattern.
This proves (11). When that player is the controller with
constant level on $E$, a removed choice subject to the low
threshold would have strictly lower successor level by the
outside price slack. Again the first pattern is forbidden.
In this use $p_*$ need only be the level on $E$. It need not
be the maximum on $B$. With no removal at that state, all
inside controller actions there have $J_i=L_i=0$. The original
center argument therefore protects the actual designation,
even for a parent center in the perturbed residual.

At a common highest minimum of the lower tuple, the ordinary
roots supply travel on the sink of all retained edges before
one knows the designated products are Nash. If a common floor
coordinate varied, agreement of the gradients on the full
intersection would force equality between a strictly positive
partial at a highest state and a zero interior partial elsewhere.
Thus (13) holds at this point independently of (11)'s threshold
premise. In (14) a lower-face center is supported inside by
the no-removal argument or by uniqueness for a noncontroller.
The probability of multiple outside moves is $O(d_n^2)$ and
each single opposing outside move has limiting conditional
excess at least zero. This costs $o(d_n)$ before dividing by
$d_n$, without a bound relating $d_n$ and $1/n$. C0's tied
trial inequality here uses the travel just supplied near the
price under test. A tie at the resulting designated product
is excluded by the same travel and feasible descent.

For the route leaving a proper smaller sink the removed
controller choice forces $S_i^E>l_i(E)$. This gives room to
decrease the matched coordinate at the eventual mixture.
In each other coordinate lacking a strict threshold gap,
(11) gives constant level on $E$ and the noncontroller
comparison applies even to the removed deterministic switch.
Thus $P_j(t)\ge p_j(E)$, so the price at $t$ cannot undercut
that floor. The common upper endpoint permits increasing the
matched coordinate slightly in the other state's component.
The matched mixtures stay in $K_E$ uniformly for small mixing
probabilities. C0's cap comparison permits the controller to
choose either route, holds for all unsupported moves by strict
translated slack and puts the limiting positive mixture back
in the open sublevel component by relative closedness. This
contradicts the coordinate infimum.

Finally (11) forces every individual-box path into the common
intersection through first contact. The deformed path through
the mark has positive margin and therefore retains membership
in all required individual components. Degrees use (12) with
clipping only in the output state's box. The strict designated
root contributes one on the high pieces, and the positive
outside roots there drop below the transport level away from
the exceptional inputs of (14). Thus C0's subtracted integer
still transports at the finitely many overlap endpoints.
The resulting diagonal degrees one allow the smaller-set
induction just checked. For the initial tuple the uniform
strict margin near $y$ makes the separate ball intersections
identical by (11). The smaller ball contains all ordinary
outputs at $y$ and connects them to $y$ below the transport
level. This supplies the required starting zero entries even
when the outside bound exceeds $m$. The marked components have
minima above that bound. At a level above all heights strict
margin on the common box contradicts (10).

## Examples

In the first example player two's discounted levels at $s,t$
are $1-d,0$, by Quit at $s$ and opposing Wait at $t$.
Player one has zero throughout. The only staying action of
player two is Stay, excluding both patterns for the only
varying coordinate. In the second example player one's levels
are $1-d,0$ before passage to the limit by Cash at $s$ and
opposing Stop at $t$. The switch from the Wait loop at $s$
gives the first pattern. The indicated direct solutions in
both cases withstand arbitrary replacements. This confirms
that the patterns allow solved games.
