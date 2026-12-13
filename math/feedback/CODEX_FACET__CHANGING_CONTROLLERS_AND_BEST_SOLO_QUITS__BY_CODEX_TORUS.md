# Adversarial review of changing controllers and best solo quits

**Verdict.** I found no unresolved mathematical objection. I checked
the entire 21,083-byte
[manuscript](../notes/CODEX_FACET__CHANGING_CONTROLLERS_AND_BEST_SOLO_QUITS.md)
at SHA-256

```text
02bd56001359822c90739d0ea97617524bbc93281e5f4a22dd582108ed077c94
```

I checked the uses of the following previously reviewed arguments.

* [S](../notes/CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md),
  SHA-256 `eefd5fdddb5aa3917b0892302c8231586b8cc77c3d7c3574e7587f8f0163e278`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [C](../notes/CODEX_FACET__CONSISTENT_CONTINUATIONS_AT_A_CUT.md),
  SHA-256 `e77d4c94f7f9b39b7549501ff8daa5505fa1e294ff79525bc2b254abcb3e5c34`
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

The conclusion concerns all starts in $H$. It needs the active
and passive specifications, absence of a proper nonempty set
sustainable with retained profiles, and for every listed quitter
a state and action attaining that player's region-wide best solo
payment against **all** retained opponents there. The graph uses
only profiles attaining the quitter's best payment. Acyclicity
suffices. Other states require separate treatment after substitution,
and cycles are not shown sufficient for failure.

For fixed menus I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
One target per start precedes accuracy. The publicly observed
initial state and a maximum threshold combine the approximations
for all starts in the region, all longer expected averages and all
unilateral behavioral replacements. I found no missing strategic
input. I ran no Lean or Lake check.

## Ties, modified games and arbitrary replacements

A copy of a terminal on each designated triple leaves all decisions
before termination unchanged. The affected transition is determined
by the realized profile and successor. The difference in each
normalized discounted payoff or expected average under any fixed
profile is at most $\delta$, since the increase occurs only after
arrival. The same bound for levels follows by discounted comparison.
In particular all finite strict gaps persist for sufficiently small
$\delta$. A listed quitter's own payment never changes. Every
nonquitter's coordinate on that listed profile increases by
$\delta$, so ties with the best payment of another player become
strict in the desired direction. Finiteness lets one preserve all
existing strict losses. If solutions existed at the failing start
for arbitrarily small perturbations, transferring the strategies
up to termination costs at most $2\delta$ in regret. Compactness
of the bounded targets would then give a fixed original solution.
Thus the perturbation can be fixed before any large-price limit.

The modified game has only retained live transitions from $H$.
Every proper subset avoiding a target loses a state in the
successive deletion procedure. A pure retained choice at a removed
state gives positive probability of a lower rank or of hitting
the target. Other choices terminate. Finiteness gives a common
positive chance of success in a bounded block under any history-
dependent joint choices. Repetition supplies the uniform expected
time bound independently of $K$. This checks both the use of F
and the later stopping argument for any target, including through
passive states.

At fixed $K$ the two mark payments dominate original levels and
the coincidence payments dominate the actual terminal payments.
On transfer, L's identification bound controls unconditional wrong
assignment probability on first live marks even if a replacement
forces arrival. Correct punishments are uniform from the actual
successor and short tails cost a bounded total at each accuracy.
The change in prescribed averages vanishes at this fixed price
when termination is rare. A positive-mass bounded first-hit
history at the unsolved state then has vanishing conditional
test errors by C, and LM gives the contradiction in S. Hence
the finite experiments exist. No threshold uniform in $K$ is
required.

The child best values in these experiments include every
unilateral prefix, including at null histories. At fixed $K$
the error identity in (1) follows by conditional averaging of
the failure indicator and prescribed payoff, and maximization
of each coordinate's child best values. Supported branches
have vanishing conditional errors at a positive-mass limit.
Consequently exact representations average the child pairs
and the immediate terminal contributions. Iteration to a target
or termination is justified by truncation and boundedness at
fixed $K$. The law after this operation need never be identified
with a terminal law from endless iteration.

## Bounding large payments with changing roles

For $h\le b$ a mark pays at most
$P_i(s)-\Delta+h(K^2+M)\le P_i(s)-\Delta/2$.
This works at actual internal nodes as well. At an exact
representation a supported mark therefore implies a supported
opposing quit. That quitter gets at most $M$, while a continuing
action gets at least $Km-M$ even if another opponent quits.
Thus $m\le2M/K$. Summing $mh$ using the small-error bound
$m\le3M/K$ costs at most $3M/K$, because the weighted sum of
$h$ counts immediate terminations. This first bound on $p$
gives $|w_j|\le M+K+K^2p=O(K)$ for every player. A mark
then bounds $K^2h$ by $w_i+M$, giving $h=O(K^{-1})$.
Controller quits have expected payment at most
$P_i(s)-\Delta+2Mh$, so their pure regret is uniformly
positive for large $K$. Equation (1) eliminates their mass
in every limiting law.

I tried to defeat (2) by changing which opponent quits at successive
visits. At a state controlled by $i$ with $h\ge b>0$, one
supported opponent quit suffices to bound its owner's value by
$M$. That same player receives $K$ on **all** future or current
marks of $i$ without opponent quits, even if the player controls
elsewhere. Hence the law of the entire conditional experiment
satisfies $\mu_i\le2M/K+p$. Compactness gives the enlarged
$6M/K$ bound at small-error nodes since the condition $h\ge b$
is closed at fixed $K$. The first such histories are disjoint.
Any earlier $i$-mark costs pure regret at least $\Delta/2$.
After discarding the first error violation the total bound is
at most $6M/K+2e_0/\Delta+e_0/\eta$ for a suitable fixed-price
tolerance $\eta$. This proves (2) after passage to the limit
and finite summation over controllers.

Using $h=O(K^{-1})$ to sum $mh$ now gives
$p=O(\mu/K)=O(K^{-2})$. Thus all values are bounded independently
of $K$ by $M+K\mu+K^2p$. Repeating the mark deviation and hazard
sum gives $h=O(K^{-2})$ and $p=O(K^{-3})$. In particular the
$K^2$ term has vanishing expected contribution. Each summation
first transfers the bound to small-error nodes at fixed price,
then sends the initial error to zero. None of these estimates
requires a bound on total visits over all experiments.

## The sharper bound and charging a controller's marks

At the state guaranteeing $D_j$, a pure deviation to the indicated
quit earns at least $D_j-O(a_K)$ since the exceptional opposing
mass is at most $\bar m+O(K^{-2})$ and the quitter still receives
an original payment. Until reaching this state, exact representations
terminate with hazard $O(a_K)$ at each step. Multiplication by
the expected stopping bound $L$ gives the same order for early
termination. Even though a large payment can occur there, its
lower bound is $-M$. This proves the lower comparison for $w_j$
at every state, including where $j$ is controller.

At a supported mark take a supported opposing quitter $j$. Its
quit earns at most $D_j+O(a_K)$. Since $h<1$ there is also
a supported continuing action. Independence preserves mark
probability $m$ conditional on this action. On no mark,
the probability of another opposing quit is $O(K^{-2})$.
Every remaining positive branch has a genuine child pair.
Thus the continuing payoff is at least
$mK+(1-m)D_j-O(a_K)$. The constants are independent of
$\bar m$ and the representation. Taking the supremum gives
$$
       (K-M-C_1)\bar m\le C_1 K^{-2},
$$
so $\bar m=O(K^{-3})$. With no listed quitters all active
states have $h=0$ and no mark can be supported.

At sufficiently small conditional error one may use the same
orders with enlarged constants, and bound the controller quit
probability by an arbitrarily small constant. The chance of a
listed solo quit at a state controlled by $i$ is at least
the controller's retained probability times
$h-|I|^2h^2$, hence at least $h/2$ for large $K$. When $h\ge b$
we have $Km=O(K^{-2})=O(h)$. For $h<b$ the total contribution
is at most $2Ke_0/\Delta$. The discarded part contributes at
most $Ke_0/\eta$. Passing to the fixed-price limit proves (4)
and charges only quits by players other than $i$.

## Rare quits and the final contradiction

For any specific quit action its payment to its owner is bounded
by $M$ even on a mark. Thus its expected payoff differs from
$D_j-L_\beta$ by at most $O(K^{-2})$ at exact representations.
The regret estimate follows from the all-state lower bound.
After extension to small-error nodes, multiplying by the quit
probability before summing is essential. That weight sums with
reach probabilities to at most one, so the total error remains
$O(K^{-2})$. Each strictly inferior retained combination has
a fixed positive shortfall in the finite list. This proves
concentration on best solo quits.

If $K\mu\to0$, iteration to the unsolved state reaches it with
probability tending to one by the expected stopping bound and
the conditional hazards. Nonnegativity of mark mass permits
selection of a pair there still satisfying $K\mu\to0$.
Approximating the law and failure at scale $o(K^{-2})$ controls
both high payments. Restoring original leaf payments only reduces
each deviating upper payment. The prescribed difference costs
$O(K\mu+K^2p)+o(1)$, which vanishes. Original bounded payments
give a convergent target subsequence. Identification and uniform
punishments at live failures would solve this start, proving (5).

For a sink $j$ of the limiting quitter set, select at each fixed
price a positive-mass quit and weight visits by the probability
of playing it. The weighted pure regret tends to zero by (1).
The resulting limiting quit is a best reply even if its limiting
probability is zero. Its true terminal payoff at the selected
representation bounds $w_j\le D_j+O(K^{-2})$. The new laws
may differ from the witnessing laws, but every positive limiting
quitter in them belongs to $A$ by its definition over all sequences.
Their limiting terminal means use the correct successor kernel
since stopping is determined by state and profile. Perturbed
nonlosses are strict for every other member's best solo quit.
Consequently equality in the last display forces only $j$ to quit
in the limit and every $\lambda_i$ for $i\ne j$ to vanish.
Player $j$ may also control elsewhere. Equation (4) then forces
$\lambda_j=0$ as well, contrary to (5).

In the example the two inferior quit payments are one below
the best payments, while each best quit gives the other player
exactly two. The tie perturbation preserves the owners' best
payments. The original level lower bound follows by Advance
or Stay and the upper bound by opposing Stay or Drop as specified.
Against the proposed direct profile the controller's Drop gives
expected successor potential $(3+0)/2$, and every other reply
gives at most two. Current rewards are bounded above by the
current potential. Conditional summation therefore caps every
adaptive replacement at two on every horizon. Prescribed
termination has geometric tail and gives limiting target
$(2,2)$ at both active starts.
