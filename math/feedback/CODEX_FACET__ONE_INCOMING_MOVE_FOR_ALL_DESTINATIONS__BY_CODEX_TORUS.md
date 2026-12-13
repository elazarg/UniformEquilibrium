# Adversarial review of one incoming move for all destinations

**Verdict.** I found no unresolved mathematical objection to the
27,733-byte [draft](../notes/CODEX_FACET__ONE_INCOMING_MOVE_FOR_ALL_DESTINATIONS.md)
at SHA-256

```text
a15ca8216384b0da2142d7866c14143da28e9b58e3356186c18552956d24bb40
```

I checked (1)–(6), the minimizing products up to hitting $u$, both
versions of the reduction, both strategic transfers, the consequence
for J, and the examples and scope. The entry is common to all allowed
laws. The player, set $C$, limiting opponent products and order constants
can depend on the law. Laws other than point masses require the
stated source of randomization. The additional ambiguity claim uses the broader
minimality class and forbids even a partial self-transition at $u$.
The result is a necessary condition in a smallest failure. It leaves
general existence open.

I checked the applications of the previously reviewed V, J, E, L,
LM, R and the list construction as cited in the manuscript. I
inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean or Lake checks.

## Quantifiers and comparison

Negating the strengthened conclusion chooses one bad law per
targeted riskless entry before varying $k$, $\delta$ or $d$.
Only finitely many laws enter one reduction. Even if loss and gain
cancel exactly in $D$, a single positive mass at a destination
supplies some $A_i\gg d$ by V. This suffices to charge at least
one player on each targeted entry. No common player is needed.

I tried forcing an original best reply to mix good and bad pure
entries. For a fixed player and state the scalar $\lambda_s$ in (3)
is common to all entries. The term centered at $X_s$ contributes
the whole $\theta|x-X_s|$ even at repeated centers. Taking the
comparison first from $s$ to $u$ and then from $u$ to the destination
accounts separately for $H$ and $hA$. Only the latter carries the
extra factor $h$. The current change is on the whole pure entry.
Keeping true terminal values yields the additional $zM\delta$
even at zero terminal spread. This proves (4) with the further
available current surplus $dM\delta$.

For (5) one can reserve half of the spread and terminal terms
along with that current surplus. Positive fixed terminal risk
absorbs all remaining negative terms since $\lim D\ge0$.
The inactive correction can use a common bound independent of
$k,\delta$. For active riskless pairs a divergent $H/A$ or
identically zero $A$ leaves enough spread. In the other
nonexceptional case $A\gg d$ and the negative part of $D$ is
$o(A)$, so the fixed positive $h\theta A$ suffices. On an
exceptional pair $dk=o(A)$ and $|D|\le A$. This proves the
uniform constants for fixed $k,\delta$. The limit of $A$ must
vanish there since otherwise the limiting nonnegative destination
differences give $D/A\to1$.

## Largest drop, rare entries and continuation up to $u$

Fix the charge. A strict drop of a changed limiting level survives
the transformation at a sufficiently small fixed $\delta$, since
$X-F(X)\le 3M\delta$. Hence the maximal transformed drop is
eventually positive and attained at a live state. One can fix an
exact maximizer along a subsequence and take simultaneous limits of
the changed minimizing opponent products at all retained states.
I checked the sign of (6) by changing the price at the source and
the prices on the changed successor law separately. This adds
$(1-d)(\Delta^d-J_v^d)-\Delta_v^d$ to an excess which is
nonpositive against those opponents, for every pure reply.
Terminal increments are zero because both comparisons there use
the true terminal price.

At a limiting maximizer the upper bound on the right tends to zero.
The original excess has limiting expectation equal to the original
successor level minus the level at the source. Positive slopes and
$B\to0$ rule out a positive difference. The original Bellman
equation forces some tie. Every tied reply has limiting expectations
of $H+z$ and $J_v^d$ equal to zero. Thus even a terminal at exactly
the source level is excluded. Every original successor is live at
that level, and every changed successor is a limiting maximizer.
The only original successor which may have disappeared is $u$.

I tried an exceptional profile whose probability vanishes at several
different rates across opponents. The exact maximizer $s$ gives a
strictly negative upper bound $-d\Delta^d$ in (6). Choose an
original maximizing reply against the changed opponents and fix
it along a subsequence. If $m$ is the number of opposing profiles,
the largest exceptional summand gives
$$
 c_0(d+\mathbb E[H+z])+(1-d)\mathbb E J_s^d
      \le mc_1 p_s^d(a_{-i})A_i(\mu_e,d).
$$
In particular an exceptional entry must exist here, so $s\ne u$
even if $u$ was retained. The selected probability is positive.
Replacing any subset of its factors by actions in the corresponding
limiting supports decreases the product by at most a fixed factor,
since each replacement is bounded below and the old probabilities
are at most one. Nonnegativity bounds each hybrid's $H+z+J_s^d$
by a constant times the same $A_i$. Fixed pure transition
probabilities eliminate terminal risk and give all claimed
successor bounds. The ratios of the pure differences to $A_i$
have one-sided limits, so the orders extend beyond the subsequence.

The changed law on **this entry** assigns positive fixed probability
to each member of its chosen destination support, even if several
branches merge. Since $J_s^d$ tends to zero there, all these states
belong to $W$. They tie with $u$ by (2) and limiting dominance.
Likewise every original hybrid successor other than $u$ remains
a changed successor and lies in $W$ at the source level. Restricting
$W$ to this level and removing $u$ therefore gives the claimed $C$.
The same products used for the equalities work at every member and
the same $x^s$ works for all hybrids. This contradicts the choice of
laws and proves the level comparison without requiring the transformed
prices themselves to be subsolutions in this stronger argument.
Discarding states in the proposed finite test preserves $C$ by
inclusion at each step. This neither forces eventual hitting of $u$
nor imposes any condition on replies there.

## Game reductions and strategic checks

* In the deletion version a destination remains, and the retained
  menus are unchanged. In the ambiguity version a remaining incoming
  profile cannot gain a new live neighbor sharing any action. Formerly
  terminal-only profiles are unchanged. There is no cycle on the
  intervening singleton. The list games therefore have fewer live
  states, and their transfer uses precisely the broader menu hypothesis.
* I tried using observed arrival flags, the selected successor of a
  draw, and a refusal to finish an unfavorable route. The draw's
  zero conditional means include nature given a supported own action.
  The two stated constructions both have this property. The bounded
  interpolation hits an endpoint with probability bounded below at
  fixed slack under prescription. Every price during drawing and
  return dominates $P(u)+\eta\mathbf1$. Once the destination is
  selected the higher destination bound applies on the final route.
  Any supported change preserves the draw comparison or the constant
  route price. For an unsupported move condition before the opponents
  and successor are seen. A deadline uses the current level, covered
  by the same bounds. Extra observations are ignored on rejoining
  the changed tree, whose best remaining prices dominate its levels
  even at histories of zero prescribed probability. Backward induction
  thus costs at most $N\eta$ against a whole behavioral replacement.
  Coupling with untruncated play bounds the prescribed errors for
  each fixed charge.
* The probability of any targeted entry is at most
  $\sum_i\alpha_i^k\le |I|(2M+C+2\epsilon_k)/k$. This counts
  multiple charges safely and makes every positive correction
  negligible. Preserving these probabilities, balance and original
  means permits compactness without taking limits of charged rewards.
  Each positive limiting atom avoids all changed entries. Edges
  of vanishing mass still matter for travel. Each selected connecting
  product using an entry puts its entire destination support in $W$.
  Adjoining the original routes at the respective destination bounds
  restores connectivity, also if $u$ itself already belongs to $W$.
  The limiting mean dominates the target and the live implementation
  has vanishing tolerances.

## Applications and limits

For a fixed law on $T$ its least positive mass compares $A_i$ with
$m_i^B$ on its support. A positive limiting ratio to $m_i^T$ would
give a negative leading mean, so the strict scale drop follows.
The positive mass of $u$ in the entry and the triangle inequality
give the source and successor bounds. J supplies at least one law.
The present test applies even to laws outside J's convex hull.
A full-support lottery with negative normalized mean forces equality
of limiting levels at every destination for its witness. Thus two
disjoint tying sets need at least two witnesses for point masses
and rule out the joint lottery test. In J's example the upper left
at $A$ gives exactly the player 1 loss toward $A$ as spread. At
$B$ the larger square-root spread dominates that loss, as claimed.

### Boundary at the first hit of $u$

Consider a two-player zero-sum game with just two live states $u,b$.
At $u$ both current rewards are zero. Player $i$ chooses between a
zero terminal and going to $b$. The other player's action has no
effect there. At $b$ the opponent chooses rows and player $i$ chooses
columns simultaneously. Both diagonal outcomes return to $u$ with
current rewards zero. Upper right pays the opponent one now and at
the terminal forever. Lower left pays the opponent one now and
returns to $b$. All payments to $i$ are the negatives.

The opponent's discounted level is zero at $u$ since $i$ can
terminate and all opponent rewards are nonnegative. At $b$ the
opponent's matrix and its value are
$$
  \begin{pmatrix}0&1\\ d+(1-d)y&0\end{pmatrix},
  \qquad y=\frac{\sqrt d}{1+\sqrt d}.
$$
Indeed $y=(d+(1-d)y)/(1+d+(1-d)y)$. Player $i$ has level $-y$
at $b$ under this discount and limiting level zero at both states.
Travel to $b$ is possible at zero. For the lower-right entry at
$b$, the sole destination is also the source, $H_i=A_i=y$ and
$D_i=-y$. The lower-left self-loop shares the row, so the entry
is ambiguous. Taking row two puts both column replies in
$\{b,u\}$ and verifies the hybrid condition with $C=\{b\}$.
At $u$ the zero terminal remains a limiting best reply against
every opponent product. The condition cannot continue there.

This game is solved. At $u$ player $i$ terminates and the opponent
cannot gain. From $b$, for a fixed small $p>0$ prescribe row one
surely and use column one with probability $1-p$ at each visit
to $b$. Under prescription the opponent gets $p$ in expectation
and $i$ can gain at most $p$, since $i$ has no positive rewards.
Against any opponent strategy the expected number of lower-left
payments is at most $1/p$, by the conditional exit chance on
each stage at $b$. The first use of row one ends the visit, and
the conditional chance of upper right then is $p$. Thus the
opponent's expected average over $n$ stages is at most
$p+1/(pn)$. This gives the zero target by first choosing $p$
small and then taking sufficiently long horizons. The example only
tests whether the stronger continuation at $u$ follows from the
local conditions alone.
