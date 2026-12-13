# Adversarial review of uniform equilibrium with two successors

**Verdict.** I found no unresolved mathematical objection in the
20,704-byte [manuscript](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md)
at SHA-256

```text
9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe
```

I checked the mixture lemma for arbitrary finite lists satisfying
its three conditions, the exclusion of live states with only
tied live successors, the affine-dimension restriction in a
smallest failure, and existence under the stated tests on
unmarked states and nesting. The two-successor consequence
counts the union over all profiles. Setting all states unmarked
gives that consequence even with arbitrary nesting.

For fixed menus I checked the target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
Each start has a fixed target before the tolerance is chosen.
At each tolerance the profile and threshold cover all longer
horizons and every unilateral behavioral replacement. This is
an ordinary mathematics review. I ran no Lean or Lake checks.

I checked the dependencies against the following versions.

* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  SHA-256 `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [Controlled states](../notes/CODEX_FACET__SIMULTANEOUS_CHOICES_AT_CONTROLLED_STATES.md),
  SHA-256 `da6eca3a79102f0a461012d4512d388fa1d66846fc9427e18cfc26930b1be3c3`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

## Checking the altered levels

I tried exploiting a slow discount limit compared with the
reward scale $\alpha$. For each fixed product, condition 3 and
semialgebraicity give a finite $c(q)$, and the constant action
table at $u$ has discounted residual
$d c(q)+(1-d)\mathbb E_{\nu_q}P^d-P^d(u)=o(d)$.
Every other state's residual for $h^q$ at $P^d$ is zero.
For the new weight $D$, adding the same vector at every profile
of a state and multiplying by $\rho>0$ commutes with the
independent-opponent comparison. The residual at $P^d$ divided
by $D$ is therefore
$$
 \alpha\,o(d)/d+(1-\alpha)(P-P^d).
$$
It vanishes, and contraction costs exactly the factor $1/D$
already included. For fixed $\alpha>0$ the new weight goes
to zero and the game is fixed. Thus all auxiliary limiting
levels equal the original ones before the limit in $\alpha$.
No uniform approximation of the auxiliary game by strategies
as $\alpha$ varies is required. The values $c(q)$ may be
large but are fixed on the finite list.

## Could public labels defeat the experiment transfer?

An arbitrary solution of the auxiliary game might use public
labels at $u$ as a signal. I checked that the proof chooses
a suitable input by applying E at this constant state. If
$\nu_q(u)=1$, then $c(q)=p$ and the singleton has live data
with target $p$. Otherwise in the auxiliary game every pure
profile at $u$ is Nash for each discounted comparison, with
the same law and current payment. E can select one fixed
pure profile. Its trip has geometric tail and the smaller
game's solution supplies either bounded experiments or live
data by LM. E's bounded lift uses only the constant pure label
during the trip, stopping on an unsupported action. Its live
lift supplies actual auxiliary live data at arbitrarily small
tolerances. This obtains the necessary alternatives without
extracting a random signal from the transition.

For the bounded case, feed the deterministic auxiliary label
into the tree after a supported action at $u$. Under obedience,
future prescriptions depend only on this simulated history
and the genuine successor. Under a replacement the extra
original labels may affect every later choice. At any given
history the acting player's supported actions still give law
$\nu_q$ against the prescribed marginals. Thus averaging the
best simulated child payments gives the same bound as using
the auxiliary pure action. An unsupported move gives expected
successor level at most $Q_i(u,q)=p_i$ before observing the
opponents. The auxiliary best stopped payment dominates
this by the limiting Bellman inequality and backward induction,
even on histories made possible only by a replacement. These
conditional comparisons justify induction over the finite
tree with the extra observations. Failure prices coincide by
(4), and prescribed stopped payments and failure probabilities
agree exactly with the simulated tree. L's identification
bound is unconditional under each replacement, so it applies
even if the replacement makes failure likely. The bounded
prefix and short punishment tails are negligible at all
sufficiently long horizons.

## Vanishing frequency and incompatible policies

For fixed $q$ the actual replacement of the live prescription
at $u$ preserves its transition law in every class and travel
product. At $u$ both one-step level maxima equal $p$ by the
mean condition and condition 2. At other states (4) preserves
them directly. Write $H_\alpha=\int h^q\,d\mu_\alpha$ and
$R_\alpha=\int P\,d\mu_\alpha$. I get, coordinatewise,
$$
 \alpha H_\alpha
 \ge w^\alpha-\epsilon_\alpha
           -(1-\alpha)(w^\alpha+\epsilon_\alpha)
 =\alpha w^\alpha-(2-\alpha)\epsilon_\alpha .
$$
Adding $f_\alpha e(q)$ after division gives (6). Choosing
$\epsilon_\alpha\le\alpha^2$ is possible separately at each
fixed $\alpha$. If the frequency vanishes on a subsequence,
the actual bounded class mixture means themselves are
targets with vanishing level slack, giving a solution. This
also covers a set omitting $u$. Consequently the frequencies
stay bounded away from zero along the chosen sequence.

For positive frequencies the difference
$w^\alpha+\epsilon_\alpha\mathbf1-R_\alpha$ is a sum of
nonnegative differences over states. Its part at $u$ is
$f_\alpha(w^\alpha+\epsilon_\alpha\mathbf1-p)$. The whole
sum is at most $2\epsilon_\alpha\mathbf1+
\alpha(H_\alpha-R_\alpha)$, which tends to zero by boundedness.
Thus the targets converge to $p$, even though the original
stationary means need not converge to $p$.

I tried making different auxiliary games require incompatible
choices at $u$ and other shared states. Each individual class
remains closed under its own rule. Travel uses the union of
edges of available products, which connects the union of
the live sets because every one contains $u$. For a fixed
destination LM can choose one entire product per non-target
state with some chance of decreasing distance. The players
know the destination and block from public history. Different
blocks can use different stationary rules. Averaging the
action laws at $u$ into a single product is unnecessary and
could destroy the support condition.

The time weights satisfy
$z_j^\alpha f_{j,\alpha}=\lambda_j/\sum_l(\lambda_l/f_{l,\alpha})$.
This yields the exact desired relative weights in the
occupation measure at $u$. The common $Q$ bound is $p+o(1)$
and the actual mixture mean is at least $p-o(1)$ if the
proposed nonnegative combination exists. LM can approximate
the class proportions by rational block lengths and make
travel negligible after fixing the rules. Its empirical
alarms, summable timeouts, identification and punishments
apply to arbitrary behavioral deviations. The targets are
bounded original means and the live sets take finitely many
values. A fixed set and converging subsequence suffice for
a fixed solution target. This proves the claimed contradiction
including coordinates of zero excess.

## Ties, graph preservation and scope

In the all-live tied case each **pure** profile satisfies
conditions 1–3, including the bound on every unilateral change
since all possible successors have the same limiting levels.
After centering at $P^d(u)$ and dividing by $d$ the one-stage
values have minmax zero. Entrywise convergence is uniform
on the finite array, so the limiting game has minmax zero.
A Nash product gives all players at least those levels.
Its probabilities are weights on separate pure profiles in
the lemma. The proof makes no support-preservation claim for
the mixed equilibrium. T's local theorem now rules out every
collinear state in an unrestricted smallest failure.

For subclass minimality a reset moves a probability coordinate
linearly into the terminal contribution and preserves single
control. T's reductions before the tied case use E or a
fixed-law redirection with a penalty. In either construction
each retained state's new outcome vector is linear in its old
one. No constraint on the changed current rewards is needed.
If a reduced staying profile enters $u$ in the original game,
the prescribed exit law from $u$ must remain in that reduced
component. Adjoining $u$ lifts paths. Considering every
staying profile preserves inclusion under enlargement, while
the marked intersection is unchanged because $u$ is unmarked.
This checks the graph condition for the smaller games.

For the auxiliary game at a pure profile, any component
containing $u$ uses only edges at $u$ from that original pure
profile. All its other edges are unchanged, so it was already
an original component. The constant state again qualifies as
unmarked and either supplies singleton live data or E reduces
it in the class. Thus the proof does not invoke minimality
to solve a game of the same size. If all states are marked,
the graph condition forbids proper nesting and the nonnested
theorem applies directly.

## Examples

In T's last table the row rewards against column probability
$2/3$ are both zero, and the column rewards against row
probability $1/3$ are both zero. The mass on $11$ is $2/9$.
Any product with that interior mass has a mixing player
facing a positive opposing probability of one, so it fails
support preservation. The four separate pure inputs avoid
this obstacle. For the two deterministic trip lengths,
equal desired visit weights give time weights proportional
to $2,4$, hence $1/3,2/3$ and visit masses $1/6,1/6$.
Two possible destinations across all profiles force a line,
whereas three distinct deterministic live destinations give
three affinely independent unit vectors. The argument does
not furnish a reduction from unrestricted branching.
