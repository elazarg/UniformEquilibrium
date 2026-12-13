# Adversarial review of reversing a redirection

**Verdict.** I found no unresolved mathematical objection to the
17,970-byte [manuscript](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md)
at SHA-256

```text
cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c
```

I checked the necessary condition on directed travel in a game
minimal in the number of live states among games with a failing
start, and the consequence for a single product, including pure
profiles. The new exclusion beyond R is travel when **all**
discounted differences are $O(d)$. It applies also with the
players and state-independent menus fixed throughout. There is
no assumption of a reverse route. The conclusion leaves open
the case of an unbounded scaled loss on the proposed trip.
The review concerns ordinary mathematics only. I ran no Lean
or Lake checks.

For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
A single target precedes accuracy and the chosen profile and
threshold must cover all longer horizons and unilateral behavioral
replacements. The uses below are of previously reviewed versions.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md),
  SHA-256 `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
* [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md),
  SHA-256 `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`
* [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md),
  SHA-256 `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`
* [Additive transitions](../notes/CODEX_FACET__ADDITIVE_TRANSITION_LAWS.md),
  SHA-256 `0db908f94363df7b9f23bafdfc1077634aa971e1f77afe874ae57d5cb3aa9ca0`

## Discount scales and assignments on deletion

Travel gives $P(u)\le P(b)$ by applying $P\le Q$ at $u$
and taking slack to zero. Absence of (1) makes $b$ weakly
preferred by everyone in R's order by the existence of extended
limits. A strict preference for $b$ then contradicts R part 2.
This leaves finite limits in (2) with no common sign required.
A player witnessing (1) has equal limiting prices, and cannot
witness the corresponding inequality in the reverse direction.

I tested the correction on entries sending only a fraction $x$
to $u$, possibly with mass already on $b$. Subtracting the old
comparison gives exactly
$$
 xd\left[c_i-(1-d)(P_i^d(u)-P_i^d(b))/d\right]=o(d).
$$
The error bound is uniform on the finite pure tables and survives
products, a maximum and the independent opponents' minimum.
At weight $D$ the residual divided by $D$ is bounded by
$\alpha o(1)+(1-\alpha)\|P-P^d\|_\infty$. This suffices by
contraction. The discount limit is taken separately in each
auxiliary game. The equality of $Q$ includes unsupported actions
because the assignment of $u$ to $b$ preserves limiting payments
entry by entry.

## Extra public information and uncertain duration

In the bounded alternative I tried allowing the deviator to
force a trip on an otherwise unused branch, infer which of $u,b$
was actually reached, delay arrival through supported actions,
and then adapt to the entire trip history. The price at the
projected endpoint is the best remaining reduced payment at
that history, at least $p_i$ by backward induction even on
branches off the prescribed path. On successful arrival the
remaining opponents use only the projected history. The same
inductive cap therefore holds for every realization of extra
information. A supported action cannot leave the travel set,
so a timeout before hitting $b$ pays at most $p_i+\eta$.
For an unsupported action the bound holds in expectation
conditional on the past and the deviator's own action, before
the simultaneous draws of the others. These two estimates
give a single $\eta$ cost for the whole trip regardless of
duration. No hitting-time bound under replacement is needed.

With at most $N$ trips, choose $N\eta\to0$ and then finite
deadlines controlling the sum of prescribed timeout probabilities.
The assertion about simulated play holds by coupling until the
first timeout. Conditioning the full tree on avoiding a timeout
could introduce bias, but the coupling error in expectation is
bounded by twice the payoff bound times the timeout probability.
Since failure prices on retained states agree, both the failure
and gain tests pass. L and LM then give a solution, impossible
by E's reset. The two games obtained by deletion each have
at least one remaining live state, so minimality supplies the
required input for every fixed $\alpha$.

## Degenerate flows and changing graphs

Reduced balance gives original outflow minus inflow
$f(\delta_b-\delta_u)$, including the correct negative sign at
the omitted state. The mean estimate follows from
$$
 \alpha(v+fc)\ge w-\epsilon\mathbf1-
              (1-\alpha)(w+\epsilon\mathbf1).
$$
Only the tolerance divided by $\alpha$ has to vanish.
Uniform boundedness of $h$ holds because $c$ is fixed.

I tried making the sole connecting edge vanish in the limit
while changing its issuing product. At each finite index even
an edge to $u$ from a product of zero occupation weight forces
$b\in C$ by closure of that product after redirection. Then
$p\le w+\epsilon\mathbf1$, so adding the route at slack
$\alpha$ respects the claimed bounds. Every positive edge from
a route state reachable before $b$ either reaches $b$ or
extends reachability within the enlarged set. Allowing
different products where the route crosses $C$ preserves the
old paths after expanding the redirected edges. If no product
reaches $u$, the old graph needs no enlargement.

On a subsequence with $f\to0$, fix $C$ and take limits of
$w$ and a finite list of weighted pairs of bounded cardinality.
It suffices to preserve $(\delta_s-K_s(q),g(s,q),K_s(q)(u))$
in expectation by Carathéodory. Each surviving pair has zero
arrival probability at $u$ and no other original successors
outside $C$ by reduced closure. Continuity gives the limiting
$Q$ bounds, original balance and a limiting mean at least
$w_0$. Connectivity need only hold on the finite-index graphs
with these limiting products added. Relative to the actual
limiting mean the needed slack is at most
$\epsilon+\alpha+\|w-w_0\|_\infty$. This handles loss of
connectivity in the limit without any uniform geometric tail.

## Positive flows and balancing

Failure of the preceding alternative gives a positive lower
bound on $f$ along the chosen sequence. The reduced incoming
mass at $b$ includes $f$, so by stationarity the mass of $b$
is at least $f$. The nonnegative gaps
$w+\epsilon\mathbf1-P(s)$ have mean bounded above by
$2\epsilon\mathbf1+\alpha\int(h-P)\,d\mu$, forcing $w\to p$.
The enlarged graphs now contain both states, with bounds
$p+o(1)\mathbf1$. A product giving one edge of strictly
decreasing distance to $u$ at each other vertex gives the
required path from each vertex. Other edges may increase
distance but stay in the set. This proves reverse travel
at arbitrary slack before the second deletion.

The independent reverse construction has imbalance
$f'(\delta_u-\delta_b)$ and opposite correction. The common
weights $f'/(f+f')$ and $f/(f+f')$ cancel the two errors
exactly at each index. The support lies in the union of two
closed connected graphs sharing both states. I checked the
risk of needing correlated actions at a shared state. For
an extreme balanced array on $k$ positive states, no positive
column reaches outside them, and the balance rows restricted
to those columns have sum zero. With normalization the rank
is at most $k$. More positive columns would admit a signed
perturbation in both directions. Hence there is one product
per positive state and only one recurrent class by extremality.
A finite decomposition therefore gives actual stationary class
rules, which LM can schedule in separate blocks. No travel
payment has to be financed on each positive-flow edge.

The actual mixed mean dominates $p-o(1)\mathbf1$, enough
because all $Q$ bounds are at most $p+o(1)\mathbf1$.
Use that actual mean as the target at each index and pass to
a fixed live set and a convergent subsequence of bounded means.
LM's time sharing, alarms, identification and punishments
then yield the fixed target with all behavioral replacements
covered, even when the travel times grow along the sequence.

## Consequence and scale checks

The first comparison in the additive note is independent of
its additive hypothesis. At positive terminal probability,
limiting Nash and the Bellman lower bound imply T (3) with
$o(d+h)$ error since $h>0$. For live successors, any failure
of the individual $O(d)$ bounds gives T (5) by a fixed positive
probability and the extended limit. The given lower comparison
gives T (4). This rules out untied successors even when their
signed effects cancel. Nash then gives $Q=P(s)$.

The resulting three hypotheses of B hold for this single
product. B through (7) requires no assumption about the sign
of $e(q)$. When $t\ne s$ occurs, the frozen law can leave $s$.
E's constant-state reduction in B uses a fixed public label
at $s$ so that no extra randomization is assumed. Supported
changes preserve the live law and unsupported ones have the
stopped cap $P_i(s)$. In the live case B's positive frequency
of $s$ puts all successors in the connected set with bounds
tending to $P(s)$. Selecting edges toward $t$ gives travel at
$P(t)$, contradicting (1). For a pure profile with successor
price $m_i^d$ within $Cd$ of the best unilateral price, bounded
rewards give $P_i^d(s)\le dM+(1-d)(m_i^d+Cd)$. This supplies
the required lower comparison and passage to the limit gives
Nash.

I also tested an asymmetric version of the alternating chain.
With the same rewards let $u$ move to $b$ with probability
$1/4$ and $b$ move to $u$ with probability $1/2$, otherwise
staying put. Subtraction of the two discounted equations gives
$$
 P^d(u)-P^d(b)=d(2,-2)/(3/4+d/4).
$$
The corrections are opposite vectors with $c=(8/3,-8/3)$.
Both corrected singleton rewards equal $(4/3,2/3)$.
Here $f=1/2$ and $f'=1/4$, so the weights on $b,u$ are
$1/3,2/3$, exactly the original invariant probabilities.
Setting both transition probabilities to one instead gives
the manuscript's $2-d$ denominator and $c=(1,-1)$.
R's first scale example has magnitude $\sqrt d/(1+\sqrt d)$,
so no fixed $c$ gives the required residual per unit of
redirection. R itself has no retained entry pointing to $u$
when $u$ is deleted. The added zero-reward predecessor has
no incoming edges from the original states, so their discounted
equations remain unchanged. On this predecessor's entry the
residual for player 1 divided by $d$ is
$c_1+(1-d)/(\sqrt d(1+\sqrt d))$, which diverges for fixed
$c_1$. Equality of limiting levels by itself leaves the scaled
comparison undetermined. These example games are solvable
and illustrate only the calculations.
