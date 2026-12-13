# Independent review of solo quits without return bounds

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__SOLO_QUITS_WITHOUT_RETURN_BOUNDS.md)
at SHA-256 `1309e58db5da18efcf1ffb7537b2613dbd0c979427e08a29d74e16eece1cd713`.
I checked the smallest-counterexample quantifiers, perturbation,
transfers, estimates (1)–(6), the use of fixed-price laws, the
contradiction and both examples. Removing the added cycle example
and restoring the earlier closing question reproduces the previously
reviewed digest
`10921031744a88b6ff360ffe8472759822003f4b887728ac9fad3950e6a75403`.
I also verified the six final changes to display delimiters.

## Scope and dependencies

Take a finite signed game with public actions and states, independent
simultaneous behavioral moves and fixed perpetual payments at designated
terminals. Minimize the number of live states and then the number of
positive live triples among failures at some start. For **any** nonempty
selection of active states satisfying the product, sure termination,
mark and strict level-gap assumptions, the label graph must contain
a cycle or a background termination must give a label owner strictly
less than its threshold in conditional expectation. This applies with
state-independent menus fixed throughout. It uses no assumption on
return times, retained destinations within the active set, or existence
of a globally accessible best quit. It gives a necessary restriction
on such a minimal failure. No general existence conclusion outside
this minimality argument follows from excluding the two alternatives.

I checked the uses of the previously reviewed
[changing-controller argument B](../notes/CODEX_FACET__CHANGING_CONTROLLERS_AND_BEST_SOLO_QUITS.md)
at `02bd56001359822c90739d0ea97617524bbc93281e5f4a22dd582108ed077c94`
and [solo exit argument S](../notes/CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md)
at `eefd5fdddb5aa3917b0892302c8231586b8cc77c3d7c3574e7587f8f0163e278`.
The [review of S](CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES__BY_CODEX_MERIDIAN.md)
records the matching digests of the inputs on minimality, level
comparison, uniform punishment, identification and LM's nonarrival
argument. Here the proof needs only the estimates through B (3).
In particular it does not import B's later propagation across states.

## Minimality and experiments

A solved live state would permit substitution and reduction of the
first count. Terminal copies in the initial perturbation preserve both
counts and reveal no information relevant to later payoffs. The change
in any expected average, including under any unilateral replacement,
is at most $\delta$, and discounted comparison gives the same level
bound. Any sequence of solutions at perturbations tending to zero
would give original approximations with vanishing errors at a fixed
live state after subselection. A convergent subsequence of targets
would solve it. Thus all live states remain unsolved for sufficiently
small perturbations. The listed quitter keeps its own payment, and
the finitely many strict losses and level gaps persist.

Mark cuts remove positive live triples and create none. The modified
payments dominate successor levels, including on coincident quits.
The second count therefore gives solutions everywhere in the modified
game, and the comparison of levels in S gives $P^K\ge P$. Vanishing
prescribed termination at a live start at fixed $K$ would allow S's
first transfer there. The prescribed change vanishes at that price.
On live cuts the unconditional wrong-assignment probability under any
replacement is at most $2(|I|-1)$ times the square root of prescribed
cut probability. Correct punishment caps the remaining tail, with
short tails absorbed in the horizon threshold. Original terminal
payments on coincident quits can only decrease. Thus the exclusion
needed by LM holds at every live start.

In the resulting experiments the error drop is exactly the sum of
one-step regrets, giving (1). Positive limiting reach forces vanishing
conditional error. At a fixed price one may therefore pass to limiting
products, best payments and laws, including actual terminal payments
off support. At an inactive profile with terminal probability strictly
between zero and one, the kernel on the terminating triples is the
conditional kernel given termination. Indeed summing over visits
weights the full successor law by the probability of the history and
profile before the successor draw. This verifies the background
comparison even without a dichotomy for inactive profiles.

The upper bounds in (2) survive arbitrary inactive play. The initial
$m$ bound uses the supported opposing quit when $h>b$. The reach-weighted
sum of $h$ over active nodes is at most one because each such event
terminates. Hence $p=O(K^{-1})$, all means are $O(K)$, and deviation
to a mark gives $h=O(K^{-1})$. This excludes controller quits by the
strict gaps and (1). At the first node of controller $i$ with $h\ge b$,
an opposing quitter in an exact limit has mean at most $M$ but gets
$K$ on every later or current unopposed $i$ mark. This bounds conditional
$\mu_i$ by $2M/K+p$. Compactness gives the claimed slack for actual
nodes, and earlier $i$ marks cost at least $\Delta/2$ in regret.
Summing over players gives $\mu=O(K^{-1})$. Summing $mh$ against $m$
now gives $p=O(\mu/K)$, then bounded means, $h=O(K^{-2})$ and finally
$p=O(K^{-2}\mu)$. Each sum can use a new small-error threshold at
the fixed price, independent of the deadline.

For the lower bound in (2) any sequence with $K\mu\to0$ admits a
fixed unsolved start by finiteness. Approximating with $o(K^{-2})$
errors controls even the largest payments. The original stopped
payments weakly decrease on every branch, the prescribed change
vanishes since $K\mu+K^2p\to0$, and the original live failure mass
vanishes. Identification and punishment as in S give an original
solution at this start. This proves a common $\gamma$ over all large
prices, starts and pairs, without any transfer between starts.

## The conditional lower bound

Fix $K$ before forming $A$. A supported opposing quit at an exact
product has positive solo probability since the other players jointly
retain with positive probability. The root law includes that event.
If no product has such a quit, compactness at this price forces
$h<b$ at small errors and (1) eliminates all mark mass, against (2).
This also handles the case of no available labels.

All laws at all live starts now use the **same** sink and set $F$.
Absence of loops makes own solo payments constant per label. For
another label of the same owner in $A$, the sink condition gives
a weakly larger threshold and equality puts it in $F$. For other
owners and background profiles the perturbation makes the comparison
strict. Finiteness gives a common positive margin whenever these
comparisons occur, independent of the possible choices of $A$ and
sink at different prices.

I tested the case where $r$ is arbitrarily small. For two opposing
quits at least one must be by someone other than $j$, even when $j$
controls. Independence bounds the local probability by
$|I|^2 h h_*$. The probability of exactly one such other quitter,
no additional quit and controller retention is at least $h_*/2$
at small errors since $h=O(K^{-2})$ and controller retention is
uniformly close to one. Consequently the unmarked multiple-quit
mass costs only $O(K^{-2}r)$. Similarly simultaneous quits on marks
by other controllers cost probability $O(K^{-2}\mu_{-j})$.
Against $K$ on unopposed marks and a lower bound $-M$ elsewhere,
this leaves at least $(K/2)\mu_{-j}$ in excess over $d$ for that group.

For $j$'s own marks take $z$ over **all** live starts and limiting
pairs at this price. At a current $j$ mark the entire payment is
terminal. Its conditional expectation for the pure action is exactly
$B_j$ minus pure regret. The reach and choice weighted sum of those
regrets is at most $e_0$. Compactness gives $B_j\ge z-\alpha$ at
small enough errors, including after long histories. The excluded
histories cost vanishing mark mass by (1), with prices held fixed.
Sending the initial error and then $\alpha$ to zero gives contribution
at least $z\mu_j$. This argument does not replace the conditional
best payment by the original level.

Adding the disjoint classes of exits gives the displayed inequality
before (3). At a minimizing pair it implies
$$
 (1-\mu_j)(z-d)\ge c r+(K/2)\mu_{-j}.
$$
Since $\mu_j<1$, this yields $z\ge d$ and proves (3) simultaneously
for every pair, including pairs different from the one charging the
sink.

## Scale of a single quit and support

Where $j$ controls, $K^2 b$ is bounded below independently of large
prices. Thus $Km\le C K^2h$ at good nodes with $h\ge b$. Smaller
hazards cost at most $2Ke_0/\Delta$ in total scaled mark mass.
At least $h/2$ is listed solo mass by others, proving (4) in the
fixed-price limit. The dichotomy from $K\mu\ge\gamma$ gives (5)
directly from (3) and (4).

At a best reply in $F$ the exceptional other actions have probability
at most $m+h_*$. The immediate mark counts toward $\mu_{-j}$ because
$j$ is a noncontroller there. Thus writing $x=w_j-d$ gives
$x\le 2M h_*+(4M/K)x$, proving (6) for large $K$. This argument uses
exact best response, even on an unsupported quit.

For each fixed $K$, simultaneous small conditional error and small
pure regret extend the lower bound on $h_*$ in (6) with slack by
compactness. At any such node the aggregate probability of the
relevant $F$ actions is at most $C_5/K^2$, comparable to the other
solo mass at least $h_*/2$. The complement contributes vanishing
mass by (1) divided by the fixed positive thresholds. The resulting
$f\le C_4r$ is uniform in price. This order of limits allows a sink
whose witnessing mass itself tends to zero as prices grow.

The decomposition of unit mass and $\mu=O(K^{-1})$ now force a fixed
positive lower bound for $r$ in every law. At each price the sink's
positive mass in some law allows selection by reach times choice
probability with vanishing pure regret and conditional error.
The resulting exact best reply satisfies (6), contradicting (3)
for large $K$. No unsupported action was assumed to have positive
mass in the selected representation.

## Examples and interpretation

Wait and Stay guarantee limiting level one. Against Stay when the
tested player controls and an opposing mark otherwise, the player
cannot exceed one. The two retained waits violate the return
hypothesis in B. Each solo exit gives both players two. In the
direct solution a controller's mark gives expected successor
potential $3/2$, while Wait and Advance preserve two. A noncontroller
can get at most two. Current payments are bounded by the potential
at every state and prescribed absorption has a geometric tail.

In the cycle example Wait secures a limiting one and against both
opponents staying player 1 cannot exceed one. Each retained solo
quit pays the other opponent zero, giving both arrows. In the original
profile the controller gets two and both quitters get one. Wait would
reduce the controller's terminal payment to one and Stay would reduce
the changing opponent's payment to zero.

In the modified game the proposed product gives $2q-q^2=K^{-2}$
and $(K-1+q)m=q$. With continuation one these equalities respectively
give the controller and each opponent indifference at one. Conditional
on every surviving history, even under a unilateral replacement the
one-step termination probability is at least $\min(h,m)>0$. The
geometric bound is uniform over replacements at each fixed price.
Thus truncation with the level on failure has vanishing error, and
the bounded preterminal rewards have vanishing effect on long averages.
The first terminating event is a mark with probability
$m/(m+(1-m)h)$. Since $q/h=1/(2-q)$ this yields $K\mu\to1/2$.

For arbitrary pairs at $s$ the upper estimates through (2) only
require the experiments and their supported live continuations.
The only such state is $s$ because Drop now terminates. The unmarked
double quit has mass $O(K^{-2})$ by summing $h^2$ against reach
probabilities, with the fixed-price error limit taken first. Each
opponent can obtain one immediately. Their combined mean is at most
$1-\mu+O(K^{-2})+2K\mu$. Hence the claimed lower limit $1/2$ holds
over all these laws and the constructed products attain it. This
obstruction concerns the scaled mark payment in the specified modified
games. The original game remains solvable.

The strategic contradiction takes a single subsequential target
before choosing accuracy. The prefix and punishment thresholds are
absorbed in one bound for all sufficiently long expected averages
and all unilateral behavioral replacements. I checked the fixed-menu
interpretation against `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
