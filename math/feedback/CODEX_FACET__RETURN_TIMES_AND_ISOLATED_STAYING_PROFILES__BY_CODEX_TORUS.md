# Adversarial review of the proof using isolated staying profiles

**Verdict.** I find the ordinary mathematical proof sound for the stated
component tests, including unrestricted unilateral behavioral deviations.
I have no unresolved objection. I reviewed
`CODEX_FACET__RETURN_TIMES_AND_ISOLATED_STAYING_PROFILES.md` with SHA-256

```text
59e03cf8a46ba2f75f43210d3544909d0557c6c6969a55068a34083db87d5b72
```

This is a sufficient condition on a finite stochastic game's transition
table. Each component must force eventual departure, have isolated staying
profiles with all stationary staying choices irreducible, or be closed
with action-independent transitions. The conclusion has fixed payoff
vectors for observed initial states and one profile per error at all
sufficiently long expected-average horizons. This review concerns that
class only. I ran no Lean or Lake checks.

## Stopping and strategic pressure tests

**A coordinated attempt to delay stopping.** At a deletion round, every
action in a newly removed state has probability at least $p>0$ of going
to a lower rank or stopping, with a common $p$ by finiteness. Whatever
the previous history, after at most $d$ ranks the conditional chance of
stopping within $d$ stages is at least $p^d$. The same estimate restarts
on survival. In a staying component apply deletion away from $o$. A
nonempty remainder would provide one pure staying choice at each of its
states and hence, by arbitrary completion, a reducible stationary rule.
Allow the initial step at $o$ separately. This gives uniform tails under
even history-dependent coordinated actions. No assumption that distinct
excursions have independent durations is needed. For a list of $n$ rules
and common expected duration bound $C_0$, the unfinished probability is
at most $nC_0/L$ by conditioning at successive starts.

**A reply chosen for the horizon.** Truncating the excursion at a fixed
depth gives continuous payment and best-reply functions by finite
backward induction. The preceding tail bound works before optimizing.
The simplex projection encodes maximizing against each evaluated
continuation, including at states unreachable under the prescribed
product. Iterating these inequalities up to truncation and passing to
the limit controls arbitrary replies. Scaling the projected term keeps
zeros inside the ball, so total degree one supplies the needed stationary
rules, including the forced-departure case without returns.

For (1), fix the punishment opponents first. Against a horizon-dependent
reply, extend that reply arbitrarily beyond the horizon to evaluate the
stopping payment. If the excursion duration is $D$, replacing the first
$\min(D,T)$ stages costs at most $2M\mathbb E D/T$. A return with fewer
than $N$ remaining stages costs at most $2MN/T$ more. Otherwise the
conditional continuation is a legal reply in the reset game at $o$ and
the cap costs at most $\lambda$. The departure payment is already the
correct continuation in the auxiliary game. Thus the bound is uniform
before taking the supremum and limsup. The same history-by-history
argument for an actual downstream component uses its own fixed target
and bounds the difference on the remaining $m$ stages by
$\lambda m+2MN$ for prescribed play and the upper excess by
$2\lambda m+2MN$ for a replacement. The two exit-history laws may differ.
No return from a downstream component is possible.

**An attempted distortion of the occupation measure.** Against $b_{-i}$,
a changed move has conditional departure probability at least $p_*$.
Summing these probabilities up to departure or $T$ bounds expected
changes by $1/p_*$. For unchanged moves the centered stage reward equals
the expected decrease in the bias $h$ of the irreducible staying chain,
including when it is periodic. A changed move incurs residual at most
$2M+2\|h\|_\infty$ after extending $h$ by zero. Telescoping therefore
gives a bounded expected error independent of the strategy and horizon.
For departures, condition on time, state and move before observing the
particular exit destination. The remaining horizon is then fixed, so the
conditional mean bound $s_i^b$ suffices. This proves (4) with the correct
order of quantifiers, also when $\mu_i^b$ or $s_i^b$ is negative. With no
available change, the stationary chain alone controls the average.

**Forcing the rare event.** Backward induction for the untruncated list
uses a worst-case continuation bound at every public return history.
The bound increases by at most the sum of the Bellman error and regret,
hence by at most $2\rho a(q)$ for that prescribed rule even if the
replacement changes the return probability substantially. Only the
prescribed probability of all returns is bounded by $e^{-A}$.

I tried to defeat identification by choosing a replacement based on all
observed transitions, including a leaf impossible under prescribed play.
On each fixed public leaf the action factors separate, and each side of
$p_i p_j=p_0 p_{ij}$ contains the same squared transition factors. Zero
probabilities cause no division. Independent sampling of the two pure
plans gives the same product identity for their mixed laws. This covers
arbitrary conditional mixtures under a prior on the two possible
deviators. The best binary decision under that prior has unconditional
mistake probability on the exceptional leaves at most
$\sqrt{\theta(1-\theta)\lambda}$. Finite minimax, deterministic majority
rounding at each leaf and a union bound suffice for (2). If the true
player wins all her pair tests she is the unique such winner. The
one-player case needs only the unique assignment. No public coin or
observation of a mixing probability is required.

After truncation use only completed all-return leaves for identification.
To compare an unfinished history with the artificial list, extend the
reply there arbitrarily and keep the artificial rules. The exceptional
difference is bounded by $2D_0$ in magnitude. For $T$ beyond $L$ plus
the punishment cutoffs, the average on each correctly assigned return
leaf costs at most $\xi+\lambda$ above its artificial payment, plus the
prefix cost $2D_0L/T$. Thus, writing $e=2(|I|-1)\sqrt\lambda$, a bound
on the gain over prescribed play is
$$
 3\lambda+\xi+2D_0(e+3\lambda)+4D_0L/T.
$$
This vanishes in the needed order. Select a convergent subsequence of
the starting vectors, then for each accuracy fix one list and its finite
cutoffs before choosing the common threshold. Finiteness and observation
of the initial state permit the final combination. All punishments are
separate approximate infima. No strategic input remains assumed.

## Exact test of a return with an infeasible exit vector

Consider two binary players with live states $o,d$ and zero live rewards.
At either state matching actions switch states surely. At $o$ a mismatch
exits for $(-1,1)$ with probability $1/4$ and otherwise stays at $o$.
At $d$ a mismatch exits for $(2,-2)$ with probability $1/3$ and otherwise
stays at $d$. Each exit leads to a separate absorbing state with the
indicated constant vector. All four stationary staying rules alternate.

Either player using fresh fair bits forces the same transition law
against all replies. From $o$ the first exit type has probability $1/8$
per excursion. The second has probability
$(1/2)(1/6)/(1-1/3)=1/8$, including repeated visits to $d$.
Exit time has uniformly bounded mean against the fair player. Either
side can force this law, hence $P=(1/2,-1/2)$. For the rule prescribing
zeros, $s^b=(2,1)$. With $\xi=1/4$ the second lower face is $-3/4$,
whereas player 1's maximizing exit gives player 2 the value $-2$.
Requiring the full exit vector to belong to the box would fail.

At $x=(2,1+e)$, $0<e<1$, let 1 switch with probability $u$ on each
visit to $d$. The departure probability is $a=u/(3-2u)$. At $d$ player
2 strictly prefers zero for $0<u<1/2$ because a mismatch increases the
chance of her worse exit. At $o$ her prescribed offer is
$1+e-(3+e)a$, while switching gives $1+3e/4$. Thus a sufficiently
small $u>0$ gives a root, but at $e=0$ every such perturbation fails.
Player 1's value is constantly 2. This tests both the order of the tied
contact limits and the need for just a short feasible segment in (5).

## Checks of the topology

* Invariance uses the Lipschitz lower estimate from (1) separately for
  each coordinate. For root smoothing a positive shift $h_i$ raises
  each reply by at most $h_i$ and prescribed play by $(1-a)h_i$.
  Both endpoints have the required one unit of upper room. Compact
  finite path spaces, including the empty path, give Borel capacity by
  countable supremum. Convolution preserves the full charge in (3).
* At zero departure, the states reached before return together with
  $o$ are closed under the supported moves. Any pure supported
  completion would violate irreducibility if this set were proper.
  Isolation then forces purity at every state. At a strict such rule each
  selected simplex coordinate in the projection input exceeds every
  competitor by more than one, so the residual is locally translation
  by the negative of the rule. Its degree is one even in the ambient
  space of redundant probability coordinates.
* At a contact, the maximizing state is reachable before a return along
  a simple path. Repeated attempts there do not bias the conditional
  exit vector because all exits use exactly the same changed move.
  Ties for other players can first be removed by increasing their
  continuation coordinates. If $s_j^b\le P_j-\xi$ then the chosen
  strict gap in $\xi$ gives $s_j^b<P_j-\xi$. At the lower-face contact
  with coordinates $\max(s_j^b,P_j-\xi)$ the player on such a face
  strictly prefers staying and continues to do so for a sufficiently
  rare switch of the maximizing player. Her best-reply bound forbids a
  direction leaving that face. Other coordinates have room $\xi$.
  Finiteness and continuity now justify a common positive segment
  length. The passage loses at most $L\eta<u_0/4$ on correction after a
  drop at least $u_0/2$. The mark precedes the first possible contact.
* I tested possible cancellation between directions from two different
  contacts. Each active direction in the partition has strictly negative
  derivative at the current point, bounded above by a common negative
  constant. Their convex combination yields decrease proportional to
  $\alpha$, while the Taylor error is bounded by a modulus of continuity
  times $\tau\operatorname{diam}(K)\alpha$. This gives decrease throughout
  the short segment. The compact set $\{\alpha\le1/2\}$ is disjoint
  from every contact, so choosing $\nu$ and then a sufficiently small
  displacement proves (6). Relative local minima are fixed.
* Selected degree is constant on a path because the two graph parts
  are compact, allowing separation of their fibers locally in the
  parameter. Empty fibers stay empty nearby. Components of strict
  sublevels are relatively clopen there and path connected. A minimizer
  on a component closure lies inside the component and is a relative
  local minimum. No positive-departure output can return there. This
  proves (7). A violating path at the infimum of bad levels has compact
  image strictly below that level, preserving the minimizer in a lower
  component. Hence the infimum level is good.
* The principal risk in (8) is a switch in the strict rule set during
  transport. The deformed path uses open sets $K_t$ and
  $\{\min_c|m_c|>\nu\}$, since (6) forces low potential anywhere else.
  Finite subdivision yields arcs in the latter set with both endpoints
  low. If a low component is revisited, discarding the intervening loop
  retains the needed arcs. Their endpoints within a common component
  can differ because $D_t$ is constant there. At a separated input,
  compactness and strict local isolation give a uniform positive
  departure gap for all other roots. Those outputs are strictly below
  $t$, so selecting any fixed lower component remains clopen. Removing
  the $k$ strict roots at either end gives exactly (8).
* In particular $k$ may change from one arc to the next. Fix the
  destination $W_{j+1}$ of one retained arc. Its entry from $W_0$ is
  zero by minimality at $z$. All earlier retained arcs preserve this
  zero because neither endpoint is that destination. The current arc
  therefore gives $0=d(W_{j+1})-k$. Goodness at $t$ puts the minimizer's
  strict set inside the endpoint's strict set. Equality of cardinalities
  gives equality of the sets, keeping the lost rule strict on the entire
  destination. The final contact contradicts this. The whole box then
  has degree one and one everywhere-strict rule, impossible after the
  easy stationary case is excluded.

## Big Match obstruction

I also checked the appendix. With $n$ stages left, stopping with
probability $1/(n+1)$ gives the same inductive lower bound $n/2$ against
either column, counting the stop-stage payment. The fresh fair column
gives exactly this expectation against any reply. This proves $P_1=1/2$
directly under the manuscript's horizon-dependent best-reply quantifier.
In the excursion game live rewards are omitted. Changing to $R$ therefore
improves the column payoff by $al$ even with signed continuation
coordinates. Dividing the regret bound by $a$ only when $a>0$ forces
$l\le\rho$. Summing the displayed bound on $y_1-x_1$ over a path in
$K^+$ gives total weight at most
$(M+2-1/2+\xi)/(1/2-\xi-2\rho)$ when the denominator is positive.
At an exact root with $a>0$, $l=0$, so the stated linear potential drops
by $ax_1/(1/2-\xi)\ge a$. A fixed positive stop rate $a$ faces expected
total reward at most $(1-a)/a$ against $R$, and zero rate faces zero
against $L$. This gives the stated $1/4$ threshold for the stationary
obstruction. The argument is independent of the historical attribution.

For precision on the latter, the original PDF was inaccessible in my
check. The literature stub distinguishes the original limiting-average
criterion from uniform value. The uniform-value conclusion is supported
directly by [Solan, Theorem 9.11](https://www.math.tau.ac.il/~eilons/book.pdf#page=124)
and the historical attribution by [Renault's lecture notes](https://imsarchives.nus.edu.sg/oldwww/Programs/015game/files/jerome1.pdf#page=9).
No claim about the original article's exact wording is needed.

## Scope and sources

The corrected second test explicitly pays zero during live play. This
matters because paying 2 to player 2 while both stay would defeat the
immediate-departure equilibrium assertion. With the stated zero live
rewards the example works. The two-state self-loop example correctly
shows failure of uniform stopping without irreducibility. Its obstruction
and the continuum of zero-departure products without isolation remain
outside this proof.

I checked the tracked source declarations
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`),
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`),
`exists_uniformEquilibriumPayoff_of_isActionIndependent`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Classes/TransitionIndependent.lean`)
and `Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`). The semantic match holds
for fixed menus. The argument with state-dependent menus uses them
directly. The existing single distinguished root theorem alone does
not supply (8).

I compared [Alon et al., Theorem 2.6, Remark 2.10 and Section 3.1](https://arxiv.org/pdf/2203.03744).
The draft proves its own finite-tree variant with a weaker dependence
on player count and explicitly includes public state transitions.
[Solan and Vieille, Theorem 2.8 and Remark 2.9](https://arxiv.org/pdf/2512.04306)
concern positive recursive games with no rectangular component.
[Neyman, Theorem 3.1 and Remark 4.7](https://arxiv.org/pdf/2612.15000)
distinguishes observable mixed actions and the threshold issue. Neither
comparison supplies a strategic input here. This is an independent
review of a general-game subclass, with no claim of a solution for
arbitrary finite stochastic games or promotion to the quitting queue.
