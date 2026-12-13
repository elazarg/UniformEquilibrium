# Adversarial review of solo quits without return bounds

**Verdict.** I found no unresolved mathematical objection. I checked
the full 19,547-byte
[manuscript](../notes/CODEX_FACET__SOLO_QUITS_WITHOUT_RETURN_BOUNDS.md)
at SHA-256

```text
1309e58db5da18efcf1ffb7537b2613dbd0c979427e08a29d74e16eece1cd713
```

I checked the uses of the following previously reviewed versions.

* [B](../notes/CODEX_FACET__CHANGING_CONTROLLERS_AND_BEST_SOLO_QUITS.md),
  SHA-256 `02bd56001359822c90739d0ea97617524bbc93281e5f4a22dd582108ed077c94`
* [S](../notes/CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md),
  SHA-256 `eefd5fdddb5aa3917b0892302c8231586b8cc77c3d7c3574e7587f8f0163e278`
* [The stopping proof](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  SHA-256 `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`

The result restricts a game minimizing the number of live states
and then the number of positive live triples among failures.
For any nonempty choice of eligible active states, controllers
and marks, either the label graph has a directed cycle or an
inactive conditional terminal payment falls strictly below a
listed owner's threshold. The graph includes all listed quits,
including loops. No travel, return bound or regional closure is
assumed. This reduction by itself gives no existence claim for
an arbitrary game with the same local data.

For fixed menus the target is `IsUniformEquilibriumPayoff` via
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The fixed target precedes the accuracy and one threshold covers
all longer expected averages and all unilateral behavioral
replacements. I found no missing strategic input. I ran no Lean
or Lake check.

## Minimality, ties and arbitrary inactive play

The absence of loops forces each owner's solo payment to equal
its maximum on every retained combination. Increasing only the
nonquitters' coordinates on these profiles preserves these
maxima, even for a player with several labels or controlling at
another state. At inactive states the perturbation applies to
each terminal outcome, so its effect on an expected payment
conditional on termination is still the full $\delta$, even at
a small termination probability. Copying a terminal on the
observed triple preserves the law through arrival. The change
in every expected average or discounted value is at most
$\delta$, also under replacements. The finite strict gaps and
losses therefore persist, and no arrow is added. If arbitrarily
small changes solved some live state, a fixed such state and
converging targets along a subsequence would give a solution in
the original game. The perturbed game thus remains minimal.

Stopping on marks removes at least one positive live triple
and adds none. No information through the stop is lost. At
fixed $K$ the modified payments are bounded and dominate the
old successor levels on changed branches. The strict count
decrease gives solutions everywhere. A solution with vanishing
prescribed termination probability would transfer at its own
start by S. A replacement may force an early mark. L bounds
wrong assignment unconditionally on the first live marks,
and correct punishment costs at most a vanishing per-stage
error plus a bounded short-tail term relative to the assigned
payment. Coincident quits in the restored game only reduce
the payment. Since every original live state is unsolved,
LM therefore supplies the required finite experiments without
any argument about hitting a chosen start.

At an inactive profile allowing both terminal and live outcomes,
conditioning on terminal arrival preserves the kernel conditional
on a terminal successor. Which history leads to the draw may
vary arbitrarily. The conditional kernel at that state and
profile is unchanged in the limiting law because termination
takes precedence over a live deadline. The child best-value
calculation gives (1) also at inactive nodes. In particular a
positive limiting live branch has vanishing conditional error.
All compactness arguments at small error can use the entire
finite live state set.

## Which estimates of B survive

At a low opposing quit probability $h\le b$ the pure mark payoff
is at most $P_i(s)-\Delta+h(K^2+M)$, hence the mark regret is
at least $\Delta/2$. A supported mark at an exact representation
requires an opposing quitter. Its quit pays at most $M$ whereas
continuing pays at least $Km-M$. This gives $m\le2M/K$.
In actual experiments the reach-weighted sum of $h$ over active
nodes is at most one because each such event terminates. Thus
$p\le3M/K$ by the small-error bound on $m$. This gives
$|w_j|=O(K)$ and then $h=O(1/K)$ by the controller's mark
deviation. Controller quits have strictly positive regret for
large $K$, giving zero mass in the limiting laws.

For each controller $i$ stop at the first active node under
that controller with $h\ge b$. In an exact representation there,
some supported opposing quitter has value at most $M$ but gets
$K$ on every eventual $i$-mark without an opposing quit.
Thus the conditional law satisfies $\mu_i\le2M/K+p$.
Compactness at fixed $K$ permits $6M/K$ at small-error nodes.
Earlier $i$-marks cost regret at least $\Delta/2$. Counting only
first such histories gives the bound on $K\mu$ even if the first
node is never reached. Summing $mh$ against $m$ now gives
$p=O(\mu/K)$, then $|w_j|=O(1)$, then $h=O(K^{-2})$
and $p=O(K^{-2}\mu)$. Arbitrarily many inactive visits do
not enter these sums.

If $K\mu\to0$, finiteness gives a fixed unsolved start. Choosing
initial errors and terminal-law discrepancies $o(K^{-2})$
controls both the deadline and high payments. Restoring original
leaves only lowers best payments. The prescribed change is
$O(K\mu+K^2p)+o(1)$, vanishing by the bounds just proved.
Original live failures are rare. Identification and uniform
punishments with a sufficiently large horizon threshold for
each experiment give a solution after subselection of bounded
original means. This proves the uniform positive lower bound
in (2). It uses neither B's sharper local mark estimate nor
its guaranteed best quit at a reachable state.

## The sink inequality at arbitrarily small mass

I tested whether using only positive-mass labels loses a label
that is never used at a positive limiting local probability.
The set $A$ is defined by **total** solo mass at fixed $K$.
Every supported opposing quit of an exact representation belongs
to $A$ by independence, small $m,h$ and zero controller quit
probability. If all exact representations had $h=0$, compactness
at fixed $K$ would give $h<b$ at sufficiently small errors,
forcing $\mu=0$ by regret summation. Thus $A$ is nonempty.

All equal-price labels owned by the chosen sink's player $j$
belong in $F$ when in $A$. Other labels of that owner in $A$
must have higher thresholds by the sink property and absence
of loops. Other owners' labels have strict room after the
perturbation, as do background payments. Finiteness gives a
positive common slack for all these comparisons even though
the sink can change with $K$. If no such comparison exists
its slack requirement is vacuous.

A bound on total multiple quits alone could overwhelm a rare
gain. At a small-error node the probability of multiple opposing
quits is at most $|I|^2hh_*$, since each such event includes
someone other than $j$. Subtracting these events from $h_*$
and multiplying by the independent probability of a retained
controller action gives a listed solo by another player with
probability at least $h_*/2$ for large $K$. Summing before
first error violation gives multiple-quit mass $O(K^{-2}r)$.
Only positive mass in the limiting law counts, so solo labels
outside $A$ add nothing. Similarly the coincidence loss on
other controllers' marks is bounded relative to $\mu_{-j}$
by summing $mh$ only there. Hence their excess over $d$ is
at least $(K-d)\mu_{-j}-O((K+M)K^{-2}\mu_{-j})$.

The key own-mark estimate uses the full conditional best value.
For a fixed price and any $\alpha>0$, small error implies
$B_j\ge z-\alpha$ uniformly over states by compactness.
Each pure mark by $j$ pays its conditional best value less
its pure regret. After multiplication by the mark probability
and reach weight, the regrets sum to at most $e_0$. The
discarded part has vanishing total mark mass since each mark
stops immediately. Payments are bounded at this fixed price.
Passing to the law first and then taking $\alpha\downarrow0$
therefore gives at least $z\mu_j$, including coincident marks.
At a minimizing pair the resulting inequality reads
$$
 (1-\mu_j)(z-d)\ge c r+(K/2)\mu_{-j}.
$$
The left coefficient is positive for large $K$. This proves
(3) with no additive error independent of the rare masses.

## From a single quit to a contradiction

When $j$ controls, $h_*=h$. At $h\ge b$ the bound on $Km$
costs a constant times $K^2h$, and an opposing solo quit has
probability at least $h/2$. At $h<b$ the weighted mark cost
is at most $2Ke_0/\Delta$. This vanishes at fixed $K$ and
proves (4). If $K\mu_j\ge\gamma/2$, then
$r\ge\gamma/(2C_2K^2)$. Otherwise the other mark term in
(3) contributes at least $\gamma/4$. This checks (5) uniformly.

At an exact representation with an $F$ quit optimal, let
$x=w_j-d$. This quit keeps its original payment even against
a mark, and the controlling player differs from $j$ there.
Consequently $x\le2M(h_*+m)$ while $x\ge Km/2$ by (3).
For $K\ge8M$ these imply $x\le4Mh_*$, including when the
best reply has zero prescribed probability. Together with
(5) this forces $h_*$ of order at least $K^{-2}$.

At fixed price, small error and small pure regret thus force
$h_*\ge c_0/(8MK^2)$ by taking limits. If no such exact
representation exists these two smallness conditions cannot
coexist for sufficiently small thresholds. The probability
of all low-regret $F$ quits at that node is bounded by
$h=O(K^{-2})$, while other solo quits have probability at
least $h_*/2$. Summing gives a constant ratio independent of
price. Higher-regret uses cost at most $e_0$ divided by the
fixed positive regret threshold, and the first error violation
again costs vanishing probability. Thus $f\le C_4r$ in each law.
Normalization and $\mu=O(1/K)$ now give a uniform positive
lower bound on $r$, hence on $w_j-d$.

Finally the sink itself has positive solo mass at this fixed
price. Weight visits by the probability of its quit. The
total weight stays positive and the regret-weighted sum
vanishes. Selecting visits before first error violation with
vanishing conditional error and pure regret gives an exact
best reply in the limit. Its upper bound in (6) contradicts
the positive lower bound for large prices. The label need
not retain a positive probability at the selected local limit.

In the example the live fixed-payment loops are left undesignated.
The two solo labels both give $(2,2)$, and neither mark outcome
enters their lists. Wait allows indefinite avoidance and the
controller loses one unit of level on the mark against Stay.
The proposed direct profile has termination probability one
half per active stage. A controller switching to a mark obtains
expected successor potential $3/2$, and all other replies have
expected successor potential at most two. Conditional summation
bounds every adaptive reply as claimed. This example checks
the hypotheses and illustrates the absence of a return bound.

## Can a cycle sustain a positive limiting payment on marks?

I checked the added solvable example for the direct mark
modification of the stated payments. The tie perturbation in
the acyclic contradiction does not apply here. With both
opponents staying, player 1 cannot exceed one. Wait gives at
least $1-d$ in the normalized discounted game even with the
zero current reward on an immediate quit. Thus the level is
one and the Drop gap is one. Each solo quit against Wait
pays the other opponent zero instead of that opponent's
own one, giving a two-cycle. Under the original prescription
one unilateral change always leaves at least one quitter.
Switching Drop to Wait loses one, and switching Quit to Stay
also loses one in terminal payments.

I tried an adaptive strategy waiting for a favorable history
before deviating in the modified game. At every live history,
Wait gives continuation or terminal value one, Drop gives
$K^2h=1$, Quit gives one and Stay gives
$Km+(1-m)(1-q)=1$. Every controller replacement faces hazard
at least $h$, and either opponent's replacement faces at least
$m$. Thus the probability of surviving $n$ rounds is at most
$(1-\min(h,m))^n$ under any replacement. Truncation with
deadline levels changes terminal means uniformly by a quantity
tending to zero at fixed price. The transient cost in average
payoffs is bounded by a price-dependent constant divided by
the horizon. The first termination is marked with probability
$m/(m+(1-m)h)$. Since $q/h=1/(2-q)$, this gives
$K\mu\to1/2$.

I also tried to reduce the limiting mark payment by coordinating
double quits through public histories. Only $s$ is reachable
before a modified stop. The upper bounds in (2) use the mark
gap, the product at each history, and the error estimates for
laws at that state, all available here. In particular no lower
bound from minimality or sink argument is needed. Conditional
double quits have probability at most $h^2$, bounded by
$O(K^{-2})h$ at small errors. The reach-weighted sum of $h$
is at most one, and first error violations cost vanishing mass
at fixed price. Thus unmarked double-quit mass $D$ is
$O(K^{-2})$ for every limiting law. Each opponent can quit
immediately for one, while their total prescribed payment is
at most $1-\mu+D+2K\mu$. Consequently
$K\mu\ge K(1-D)/(2K-1)$. This establishes sharpness for
the stated sets of experiment limits. The example imposes
no obstruction to solving the original game.
