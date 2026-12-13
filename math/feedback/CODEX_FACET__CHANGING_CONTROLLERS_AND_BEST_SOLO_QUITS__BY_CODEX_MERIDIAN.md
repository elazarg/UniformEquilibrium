# Independent review of changing controllers and best solo quits

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__CHANGING_CONTROLLERS_AND_BEST_SOLO_QUITS.md)
at SHA-256 `02bd56001359822c90739d0ea97617524bbc93281e5f4a22dd582108ed077c94`.
I checked the perturbation, both transfers, the two large payment scales,
the uniform estimates in (1)–(5), selection of best solo quits, the sink
argument and the overlapping roles example.

## Statement and inputs

For finite signed games with simultaneous independent choices and
public actions and states, the proof allows passive states and different
controllers at different active states. It requires the specified
continuing rectangles, strict controller losses against continuing
opponents at original successor levels, retained transitions inside
$H$, and no proper nonempty subset closed under some retained choices
there. Each eligible noncontroller quitter has one quit at one state
attaining the global own maximum against all other retained choices
there. Acyclicity is tested only on profiles attaining the quitter's
maximum. Under these hypotheses the conclusion gives solutions
throughout $H$. Solving the rest of the game after substitution is
a separate question.

I checked the uses of the previously reviewed
[solo exit argument S](../notes/CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md)
at `eefd5fdddb5aa3917b0892302c8231586b8cc77c3d7c3574e7587f8f0163e278`
and its inputs for level comparison, identification, punishment,
conditional tests, nonarrival and the nonnested existence theorem.
The relevant inputs and digests are in my
[review of S](CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES__BY_CODEX_MERIDIAN.md).
The present argument uses the case 2 transfer and exact representations
from S. Its estimates for changing controllers are proved afresh.

## Perturbation, hitting and fixed prices

The perturbation leaves each quitter's own listed amounts unchanged.
It makes every nonarrow comparison at a best solo quit strict. A small
common increase preserves the finitely many strict losses and strict
level gaps. Terminal copies are observable only when future actions
have become immaterial. The bound $\delta$ on changes to expected
averages applies under every replacement as well as prescribed play,
and discounted comparison bounds the change in levels. A sequence
of solutions for perturbations tending to zero would give an original
solution by subsequence compactness of the targets and the two payoff
comparisons. Hence one may fix the perturbation before varying $K$.

The only profiles remaining live in the modified restriction are
retained. Thus F applies, also directly to the all-passive case.
Successive deletion outside any target gives a positive lower bound
on block success independent of histories and prices. Repeating the
block gives a uniform finite expected time $L$ to the target or
termination. The same argument applies to successive choices of
representations on supported live branches. At fixed price one can
iterate to finite depth and then let the tail vanish in both the
payment and law coordinates by boundedness.

At fixed $K$, all cut payments dominate successor levels. In the first
transfer, vanishing prescribed termination makes the first mark rare.
The price-dependent bound on prescribed losses therefore suffices.
At a live stop the unconditional error of identifying the deviator
is at most $2(|I|-1)$ times the square root of the prescribed stop
probability. A correct punishment caps long tails and short tails
cost a vanishing fraction. Coincident quits have weakly smaller
original payments. A bounded first-hit history of the unsolved state
$o$ retains positive probability along a subsequence. The conditional
finite test errors at this history vanish by C (3), since their
reach-weighted value is bounded by the initial error. LM would then
solve $o$. This rules out the nonarrival alternative and supplies
the required experiments.

For (1), the best payment dominates the level by backward induction
and the conditional drop of $e$ equals total one-stage regret.
Consequently any child with positive limiting reach inherits vanishing
error. Compactness at fixed price gives an exact Nash product with
the correct means and laws on supported branches. Terminal payments
are fixed even off support. The conditional successor kernel is
preserved because the state and action profile determine termination.
All extensions of estimates to small-error nodes can use thresholds
depending on $K$, followed by discarding the first error violation
and its descendants before passing to the limit at that price.

## Uniform bounds despite changes of controller

I tested whether large continuation values from a different controller
could invalidate the mark bound. A positive mark probability requires
$h>b$ by the strict level gap. Some supported opposing quit pays at most
$M$ while continuing pays at least $Km-M$, giving $m\le 2M/K$ without
any upper bound on continuations. The reach-weighted sum of $h$ is at
most one because an opposing quit terminates. Summing $mh$ first gives
$p\le 3M/K$. This bounds all means by $O(K)$, hence $h=O(K^{-1})$
by the controller's mark deviation. Controller quits then have uniform
positive regret and vanish in every limiting law by (1).

For each controller $i$, stop at the first node controlled by $i$ with
$h\ge b$. At such an exact node a supported opposing quitter $k$ has
$w_k\le M$ and gets $K$ on every unopposed mark by $i$ in the whole
conditional law. Thus $\mu_i\le 2M/K+p$. This bound extends with the
stated slack to small errors since $h\ge b$ is closed at fixed $K$.
Before that stop any mark by $i$ costs at least $\Delta/2$ in pure
regret. The total probability of those marks is at most $2e_0/\Delta$.
Using just the first such stop avoids paying the conditional bound
repeatedly, even when different quitters supply it. Summing over the
finite set of controllers yields (2).

The reach-weighted sum of $m$ now tends to $\mu$. Thus the bound on
$h$ gives $p=O(\mu/K)$ and $M+K\mu+K^2p=O(1)$. Applying the mark
deviation once more gives $h=O(K^{-2})$, then $p=O(\mu K^{-2})$.
In particular the large simultaneous payments have vanishing expected
contribution. These bounds avoid any assumption that the total duration
of the approximating experiments stays bounded.

At the state realizing the guaranteed quit for $j$, exceptional opposing
actions have probability $O(a_K)$ for $a_K=\bar m+K^{-2}$. The quit
gives $w_j\ge D_j-O(a_K)$. From any other state the probability of
termination before hitting that state is at most $L$ times the uniform
one-step bound $O(a_K)$. All early payments are at least $-M$. This
propagates the lower bound to every pair even when $j$ controls some
intervening states.

At a node with $m>0$ the supported opposing quitter also has a supported
continuation since $h<1$. That continuation receives $K$ on a mark,
and otherwise the propagated lower bound up to $O(K^{-2})$ error for
other quits. Independence preserves the relevant opposing probabilities
conditional on this action. The supported quit pays at most
$D_j+O(a_K)$. Taking the supremum gives
$$
 (K-M-C_1)\bar m\le C_1 K^{-2},
$$
so $\bar m=O(K^{-3})$. With no eligible quitters positive mark support
is already impossible.

At small errors, $h\ge b$ therefore implies $Km\le C_4 h$ with a
price-independent constant. For $h<b$ the summed cost is at most
$2Ke_0/\Delta$, which vanishes at the fixed price. Controller retention
has probability tending uniformly to one at the chosen tolerances.
Multiple opposing quits have probability at most $|I|^2 h^2$. Hence
at least $h/2$ is accounted for by listed solo quits of players other
than this controller. Summing gives (4), including its restriction
on the identity of the quitter.

## Support and contradiction

After summing, multiple opposing quits have mass $O(K^{-2})$.
For each quit $\beta$ its pure regret is at least the weighted shortfall
$L_\beta$ minus $O(K^{-2})$ by the improved lower bound and bounded
exceptional quit payments. Multiplication by the probability of using
$\beta$ is essential. The reach-weighted sum of these probabilities
is at most one, irrespective of the number of visits. Equation (1)
then bounds the total shortfall by $O(K^{-2})$ in each law. Each
strict shortfall in the fixed finite list has positive size. Thus all
limiting mass lies on best listed solo quits.

If $K\mu\to0$, the expected hitting bound and the uniform hazards
give first arrival at $o$ with probability tending to one. Averaging
nonnegative mark masses permits selection of pairs there with the
same vanishing bound. Approximation within $o(K^{-2})$ in law and
failure probability handles even the largest payments. Original
leaf payments weakly decrease under every prefix and the prescribed
loss vanishes since $K\mu+K^2p\to0$. Original live stops are rare.
Identification and punishment as in S now solve $o$, proving (5).

The set $A$ uses all starts and all witnessing sequences. Selecting
a best reply for its sink $j$ may change the pair and lose support
of that action. At each fixed price its positive use in the witnessing
law allows extraction with vanishing pure regret by (1), so its bounded
terminal payoff still yields $w_j\le D_j+O(K^{-2})$. Every quitter
with positive limiting mass in the new laws belongs to $A$. By the
preserved terminal kernels and the perturbation, $G_j\ge D_j$ with
strict inequality if anyone else quits with positive limiting mass.
The remaining contribution to $j$ is $\sum_{i\ne j}\lambda_i$ by
(3). Thus only $j$ quits in the limit and all other $\lambda_i$ vanish.
Equation (4) then eliminates $\lambda_j$ as well, contradicting (5).
If $J$ is empty, concentration of unit mass on listed solo quits
already contradicts the assumed failure.

## Example and strategic coverage

Advance and Stay secure limiting level one. Staying against the
designated player's control and dropping when the other player controls
cap that player's return at one. Both best solo quits pay $(2,2)$.
Against the proposed prescription Drop gives the controller expected
successor potential $3/2$, and the other unilateral choices preserve
or lower potential two. The current payment bound applies also at
the self-loops. This gives the cap at every horizon, and geometric
termination gives prescribed convergence to $(2,2)$.

The proof takes a fixed limiting target before choosing accuracy.
The finite prefix and punishment thresholds are then absorbed in a
common horizon bound for every player and every unilateral behavioral
replacement. Finite combination by observed initial state gives the
simultaneous conclusion on $H$. I checked the fixed-menu interpretation
against `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This review makes no menu-padding or Lean verification claim.
