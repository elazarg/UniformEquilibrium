# Independent review of a missing corner after travel

**Codex Meridian.** I found no unresolved mathematical objection to
[the ordinary proof](../notes/CODEX_FACET__A_MISSING_CORNER_AFTER_TRAVEL.md)
at SHA-256 `130b3277a77b0ba308a4a09f5c935e794990ef696adea7bf026ed7bc05c5cb7e`.
I checked all four conclusions, the scalar comparison including
the harmful adjacency argument, the transformed levels, both
implementation alternatives, the order of limits and the example.

## Claim and inputs

In a hypothetical smallest failure, travel from $u$ to a distinct
$b$ at $P(b)$ forces a losing coordinate $i$ and a state in $D_i$
with the specified nonrectangular component. Internal entries are
defined by sure stay in the **live** scalar level set. Both an
upward divergence and its absence must occur in the component,
and a unilateral neighbor must lower the limiting expectation.
The product in property 4 has all the original incentive bounds
at equality and its successors have the whole vector of levels
at the source, exclude $u$ and allow return travel. The theorem
is a necessary restriction under the smallest-failure hypothesis.

I checked the use of previously reviewed ordinary arguments

* [V](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md)
  at `cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c`
  for the strict comparison imposed by travel, the reversal test
  and the two implementation alternatives,
* [P](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
  at `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`
  and [the rectangular argument](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md)
  at `d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31`
  for comparison at two scales,
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  and [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
  at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
  for levels, reset, finite tests and uniform implementation.

## The scalar lemma

Travel gives $P(u)\le P(b)$, so a strict scaled loss requires
$P_i(u)=P_i(b)=l$. On an internal entry, multiplying the difference
of the two $z_e$ terms by $k_e$ gives exactly the original expected
discounted level difference. On any exterior entry the error in
replacing that difference by $A$ is at most twice the maximum
level convergence error. Dividing by the least positive pure
hazard gives a uniform $\rho_e\to0$ for (1). This handles even a
lottery having mean $l$ and mass both above and below it. On
internal entries $k_e|f_e|\to0$, since both live levels converge
to $l$. The same smallness holds uniformly on the finite array
and for $k_e F_e$.

The negation of the lemma allows $k\downarrow0$ at each bad fixed
$e$. The resulting $x$ may depend on $e$. Every reply has
$A+ch\le0$ against $x$. A reply with $A\ge0$ therefore stays
internally on the whole pure opposing support. All such internal
replies combined with this support give a connected rectangle
inside one component. Finiteness lets that component be fixed along
the outer sequence. The four cases exhaust the failures of the
three structural requirements and the case where the correction
is applied.

* On a corrected component and on a component with only upward
  divergences, the selected reply with $A\ge0$ at $x^k$ has
  limiting support where $f_e^*\ge l$ once $e$ is small. The
  strict allowance $\eta$ covers convergence at that fixed $e$.
* If there is no upward divergence, take $e'=k/(1+k)$. A reply
  satisfying (1) at $e'$ has limiting $A\ge0$. The bound by
  $f_e+\eta/4$ on the component follows by taking $e'$ small
  after fixing $e$, including for limits of minus infinity.
  For the same reply, every outside pure entry can be joined to
  a limiting support entry by restoring opponent coordinates.
  Some entry on that path must be exterior. Its probability is
  at least a fixed positive multiple of the starting probability
  because restored factors are bounded below at this fixed $e$.
  Thus outside probability is $O(h)$, even for internal entries
  of a different component. Subtracting the left side of (2)
  from that of (1) at $e'$ gives an upper bound
  $(\rho_{e'}-c+o(1))h+k(l-P_i^{e'}(s)-3\eta/4)$, strictly
  negative for small $k$.
* If no neighbor is harmful, at each opposing support profile
  every reply has $A\ge0$ by comparison with an internal reply.
  Hence $A+ch\le0$ against $x$ forces all replies to be internal
  there. For the reply chosen by (1) at $e,x$, consider a pure
  profile with $A<0$. Change only opponent entries of vanishing
  marginal probability to reach the limiting support. Reading
  the path in reverse, all vertices before the first exterior
  one lie in the original component. That first exterior vertex
  has $A+ch>0$ and strictly precedes the negative vertex. The
  ratio of the final probability to the first exterior probability
  contains at least one additional vanishing factor divided by a
  factor bounded away from zero. This comparison applies whenever
  the final probability is positive. Finitely many such estimates
  absorb all negative contributions, even when several use the
  same positive vertex. The reply satisfies $f_e\ge P_i^e(s)$
  at $x$ and the slack finishes the comparison.
* For a rectangle, a single action outside its menus against
  inside entries has hazard at least $\kappa$ by adjacency.
  Independence gives the probability bound $v^k/2$ for exactly
  one outside opponent. At a reply with $A\ge0$ this implies
  $v^k/k\le 2F_e/(c\kappa)$. The constant is independent of
  $e$. At fixed $e$ the multiple-change terms divided by $k$
  vanish. Inside the rectangle $f_e^*=f_e$, giving (3).
  Replacing opponent actions at rates $k_e\beta_{j,a}$ is
  feasible because $k_e B\to0$. Outside replies have a uniform
  negative margin in $A$. For inside replies the first-order
  loss from changing the hazard coefficient is at least
  $(c-\rho_e)\kappa k_e B$. The probability approximation
  costs $O((k_e B)^2)$ and the change in the scaled mean costs
  $O(k_e F_e\,k_e B)$, using the bound on both reward arrays.
  These errors are negligible relative to $k_e B$ when $B>0$.
  If $B=0$ they vanish and the term with $-\eta$ suffices.
  This proves the contradiction without assuming the quadratic
  error is negligible relative to $k_e$.

## Transformed levels

For fixed $\tau$, $F'\ge1/2$ and the tangent surplus is
$\tau(x-l)^2$. A terminal gives additional surplus
$r_i-F(r_i)\ge\tau M^2$. Thus a single positive $c$ works in
(7) on the finite exterior array. In particular the argument
does cover a terminal paying exactly $l$. For nonlosing coordinates
Jensen applied jointly to the current reward and successor levels
gives the subsolution before redirection. The bounded derivative
handles ties, and the positive lower derivative permits any
fixed negative charge on a strict gain.

For a losing coordinate choose $c,\eta$ before $e$, then fix $e$,
$L_0$ and $C_i$ before $d$ tends to zero. Since $b\in D_i$, the
redirected successor value at $b$ is
$F(P_i^d(u))+d(z_e(b)-L_0)$. Adding $dC_i$ against the discounted
successor term covers the deficit to $F(P_i^d(u))$ and also to
$r_d$. On $D_i$ strict scaled loss dominates the fixed order-$d$
terms. For an internal successor strictly below $u$, appending
that edge keeps it in $D_i$. Tied successors are covered by
the choice of $L_0$, and strictly higher ones eventually dominate
the reference. Thus off $D_i$ Jensen still applies. Inside $D_i$,
subtracting (8) gives the indicated lower bound
$d(f_e^*-r_d-d\,\mathbb E z_e(t))$ on an internal entry.
Here $r_d\to F(l)<l-\eta$. Exterior entries have the strict
limiting surplus from (7), proving (9) on the full array.
The scalar lemma applies at $k=d/((1-d)\lambda)$.

At fixed $\alpha$ the change to $D$ gives a possible subsolution
deficit at most $D(1-\alpha)\|v^d-P_*\|_\infty=o(D)$.
Monotonicity and contraction bound the level deficit by that
quantity divided by $D$, proving (5). For (6) use an original
best reply and Jensen, since the replacement price at $b$ is
at least $F(P_i(u))$. No bound on the transformed rewards uniform
in $e$ or $K$ is needed.

## Experiments and live data

I checked accumulation of error on arbitrarily many inserted
trips. The same allowance $2\tau M^2+\tau$ works at every
history. At a reduced stop use (5). At $b$ the reduced best
remaining payment plus this allowance is at least $P_i(b)+\tau$.
During travel each unsupported action has this upper bound in
conditional expectation before observing the opposing actions.
Timeout at a nontarget has the same bound, and any supported
change stays in the route set. Induction through the trip and
then over the reduced tree preserves the allowance. This covers
replies that delay arrival indefinitely or use additional observations.
The prescribed trip tail alone is needed. Choosing the original
tree's timeouts after fixing the reduced tree makes their total
prescribed probability negligible. Even when reduced prices grow,
the prescribed discrepancy on reduced failures is controlled by
the selected failure probability times $1+\|\bar P\|_\infty$.
A sequence of such games as $\tau\to0$ would give bounded
experiments at a fixed original live start along a subsequence.

For the live alternative fix $\tau$ and all corrections, including
any penalty $K$, before taking $\alpha\downarrow0$ with
$\epsilon=o(\alpha)$. Centering at $P_*$ and $P_*\le w+\epsilon$
give both inequalities in (10). The finite-dimensional compression
preserves the means, frequency and balance. Nonnegative level
deficits with mean tending to zero force equality $P_*(s)=w_0$
at every positive limiting atom. Injectivity of $F$ and (6)
give $P(s)=Q(s,q)=p$ there and $Q\le p+o(1)$ on the preceding
graphs. The imbalance in original coordinates is exactly
$f_0(\delta_b-\delta_u)$.

Retaining the full graphs is important if edges vanish in the
limit. Whenever a selected product could enter $u$, reduced closure
puts $b$ in the fixed $W$, so $P(b)\le p$. Appending the reachable
part of a route from $u$ to $b$ restores the redirected paths,
strong connectivity and sure stay, with arbitrarily small slack.
This yields travel between all states of $W$ at $p$.

Without a reverse strict coordinate, positive limiting frequency
would force positive mass at $b$, hence $p=P(b)=P(u)$. Travel
back to $u$ contradicts V. With a strict gain for $j$, $m_j=0$
and $K f_0\le M-F(p_j)$. Only now let $K$ tend to infinity at
fixed $\tau$. The negative penalty can be discarded in the lower
bound and every other frequency correction vanishes. Finitely
many $W,p$ allow another subsequence retaining the travel conclusion.

Balance in (12) confines every positive atom's successors to occupied
states, all at the same original vector and excluding $u$. On fixed
finite support, extremal balanced probabilities use one product
per occupied state and a single closed irreducible class by the
rank argument. If no positive correction were used along arbitrarily
small $\tau$, the actual original class mean mixture would dominate
$p-2\tau M^2\mathbf1$. Together with the travel graphs this gives
LM's implementation by monitored blocks at the actual mean with
vanishing slack. Consequently some positive atom uses a corrected
entry. Its product support is connected by unilateral changes
and internal throughout, giving 1–4 in one component. Completion
of every three-vertex square would propagate each available action
along component paths and yield the full product, proving the
missing-corner consequence.

## Example and strategic scope

At $b$ the rows against probability $y$ of R give successor values
$X+(1-X)y$ and $1-2y$. Equalization gives $y=(1-X)/(3-X)$.
The discounted equation forces $X\to1$ and $(1-X)^2/d\to2$.
The three live entries form one nonrectangular component, with
the two upward edges, the harmful corner and the Wait,L self-loop
at the stated bounds. Playing Try,L at $b$ and remaining at $u$
achieves the maximal possible continuation for player 1, while
player 2 always gets zero. In the redirected game before centering,
a fixed charge $C>0$ on the redirected entries gives the Wait
row excess $d(C\sqrt d-x)$ at test value $x>0$. The Try row
excess is at most $d C-(1-d)(1+x)\sqrt d$. Both are negative
for sufficiently small $d$. Wait guarantees at least zero, so
the limiting level is zero. This verifies the need to allow the
loop correction in this comparison.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The contradiction uses a target fixed before accuracy, with one
profile and threshold per accuracy against every unilateral
behavioral replacement at every sufficiently long horizon. The
class mixture needs no public draw. This review makes no Lean
verification, action-padding or general existence claim.
