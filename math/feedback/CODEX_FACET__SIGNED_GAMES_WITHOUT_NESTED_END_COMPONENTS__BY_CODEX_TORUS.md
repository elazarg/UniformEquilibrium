# Adversarial review of signed games without nested end components

**Verdict.** I find the ordinary argument sound under both structural
hypotheses. I reviewed the full 27,057-byte [manuscript](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md)
at SHA-256

```text
02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe
```

I checked the transfer from the following previously reviewed sources.

* [A](../notes/CODEX_FACET__SIGNED_ABSORBING_GAMES_WITH_RECTANGULAR_COMPONENTS.md),
  SHA-256 `4c76e6c02f7c7ac5d80b2089dbda46585f2321e9e279c670fd81b3c7d5e50a4b`
* [D](../notes/CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md),
  SHA-256 `2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  SHA-256 `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`

There are arbitrary signed live and terminal payments. End components
cannot be properly nested. At each state of each such component,
each connected component of the pure staying profiles under unilateral
adjacency must be a rectangle. For fixed menus the expected-average
conclusion matches `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for this subclass of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
The proof works directly with the actual menus. Profiles use public
states and realized actions with independent behavioral randomization.
Every unilateral behavioral replacement is allowed at every long
horizon. There is no missing strategic input and I found no unresolved
objection. I made no Lean or Lake check.

## Region switches, stopping and discounted replies

Intersecting end components would give their union as an end component.
This proves disjointness here. In the joint control problem for switches,
each deterministic stationary rule has finite expected transient visits
and no live recurrent class crossing regions. Its expected undiscounted
count is thus bounded uniformly over the finite list of rules and starts.
Applying the discounted Bellman comparison to the **unnormalized**
discounted count and then monotone convergence gives the same bound
against arbitrary joint histories. This covers strategies extended
past a switch cutoff as well. With bound $B$ the truncation error in
an expected average is at most $2MB/n$. Downstream play after an exit
can always be reset with the public history as a parameter. A conditional
replacement remains a legal continuation. The threshold error
$2MN_0$ also handles short remainders, and taking the accuracy small
before increasing the horizon transfers both delivery and regret.
Separate targets of truncated games admit a common convergent
subsequence in the finite product over starts. Conditioning on the
observed initial state and taking a maximum of thresholds gives
simultaneous implementation. A leftover singleton has a positive
minimum departure probability so D's stopping argument has bounded
expected length even with an adaptive replacement.

Inside a region, after deleting the destination, any surviving set
of states with a staying choice at every state would contain a smaller
end component. In the resulting deletion order each action has a
positive chance to depart, hit the destination or move to an earlier
rank. The finite minimum works conditionally on every past. A run
of at most $|C|$ such successes suffices, allowing the initial stage
at the destination for positive return. This gives geometric tails
and a common expectation bound for arbitrary play. In particular
the discounted prefix before stopping costs at most
$2M\lambda\mathbb E\tau$ when replacing it by the undiscounted
stopping reward with duration $\tau$. This controls the error also
for negative rewards and when the reply depends on the discount.

## Testing the occupation selection

Any stationary staying chain is irreducible because a proper closed
class would be a smaller end component. An array satisfying the
occupation equations yields a policy by row normalization, filling
zero rows arbitrarily. Its row sums are invariant for that policy.
Irreducibility forces every row positive and compactness gives a common
lower bound. Conversely each such policy has its balanced occupation
array. Multiplying each solo exit condition by the corresponding
positive row mass and hazard is therefore reversible.

I tried to evade strict separation by taking increasingly rare visits
to the states with adverse exit payments. After separation one can
make the live coefficient positive by compactness and strict negativity.
The discounted best reply against the perturbed stationary opponents
can be pure stationary by contraction, so a subsequence fixes it.
If that reply ever chooses outside, any closed class of the limiting
live chain must omit that state, giving a proper end component.
There is consequently a finite block with survival probability bounded
away from one from every state and the same holds for small perturbations
by continuity. The discount limit is then the limiting terminal mean,
a mixture of the strictly sublevel own solo exits. This contradicts
the lower bound from the discounted minmax.

For an inside reply, hazard at most $C_0\lambda$ per stage gives
total discounted live mass at least
$$
 \sum_{k\ge0}\lambda(1-\lambda)^k(1-C_0\lambda)^k
   =\frac1{1+C_0-C_0\lambda}.
$$
The discounted state vector satisfies the flow equation with source
$\lambda\mathbf1_o$ and transition term multiplied by $1-\lambda$.
Thus every limit is a **positive** multiple of a balanced measure.
The live mass includes the departing stage. Its terminal tail starts
one stage later, giving the factor $(1-\lambda)/\lambda$ in the
manuscript. After this multiplication simultaneous outside moves have
vanishing contribution. Each single outside action contributes its
coefficient times (1), with the other inside laws tending to the
specified ones. The normalized limit gives precisely the forbidden
negative separating value, multiplied by the positive limiting mass.
No rate for convergence of discounted minmax values is needed.

For simultaneous choice the domain allows arbitrary arrays with the
common row floor. The images impose balance against the other normalized
rows, with the extra inequalities on the open triggering set. These
values are convex compact and have closed graph. Kakutani applies.
The resulting players' invariant state masses agree since all describe
the same irreducible chain. On a fixed face, wherever player $i$ can
choose, all other players' inside laws at that state are fixed. A local
inequality from a triggering input can therefore be imposed at every
input by reusing that policy and recomputing the stationary masses.
At other states $i$ has only one action and the selection result against
the actual triggering opponents gives the local inequality directly.
This verifies the stronger fixed choice without assuming a live mean
guarantee against all opponents. On the remaining faces averaging
arrays **before** row normalization preserves the closed-graph limit
condition by compactness, convexity of a limiting value and the common
positive row bound.

## Return payments and implementation

For (2), holding the inside opponents until hitting $o$ or departing
bounds every conditional departure payment by $x_i$. After a hit,
discounted minmax opponents cap the continuation at the discounted
level at $o$. The uniform prefix estimate gives the stated maximum
bound in the limit. In particular each unilateral action's expected
successor level is at most $x_i+\xi$ even when different live
successors have different levels. If all thresholds are below their
levels, taking $x=P$ bounds these expectations by $P_i$ and all live
punishment levels by $P_i$. Thus L's stationary average test works
with the selected invariant mean. Supported changes may alter visit
frequencies, but either the tested prefix is within tolerance or the
first failed test ends it. A first unsupported action has precedence
and its cap is evaluated before observing the simultaneous opponents.
The assignment on disjoint stopping histories bounds the unconditional
wrong-blame mass under every replacement. Uniform punishments and the
bounded error for short remaining horizons complete the comparison.
The same identification and duration estimates justify A's use of
small finite-experiment costs at $o$.

For (3) the opponents at a stationary root may leave the staying face.
The discounted lower comparison still works by following them to the
stopping time and then using the discounted punishment on return.
Every reply's change from replacing $P_i$ by $x_i$ on return is bounded
below by $-\xi$. The ordinary root realizes the stopping optimum by
iterating its one-step inequalities with the uniform tail. Truncation
adds a uniformly vanishing cap error and prescribed cost error since
both stopping payments and failure levels are bounded. Smoothing
before taking the limit gives (3). No height separation at another
live state is needed.

For (4) the travel products have slack at every visited state by (2).
During the monitored trials unsupported actions are priced before
checking later statistics. Under a tested replacement the stopped
statistic gives the expected excess bound of R, and the interruption
term of order $tu$ for small trial parameter $t$ and interruption
probability $u$ is absorbed by that slack. The solo mover has zero
conditional excess on attempts. Travel before and after the trials
therefore permits the estimate directly at $o$. For the public draw
at another state, the centered product still has mean zero given
any one supported action. After the draw, travel back works for each
branch cap separately from **every** possible successor. A replacement
that steers the return trip to a timeout gets the slack payment.
Only prescribed timeout probabilities must vanish. Thus the local
convexity and feasible descent argument from A survives the change
of reference state.

## Attacking the visit bound and the perturbed comparison

If excursion departure has probability zero, the states reached
before stopping, including $o$, admit a closed staying rule there.
A proper such set would contain a smaller end component. Thus every
state is reached with positive probability under the limiting staying
rule. Equivalently one can take a simple positive path from $o$ to
each state, without an earlier return. For the approximating rules
let $V_n(s)$ be the expected visits through the stopping stage and
$h_n(s)$ the one-stage hazard. Then
$$
 d_n=\sum_s V_n(s)h_n(s).
$$
Uniform geometric tails give convergence of all $V_n(s)$ to strictly
positive limits, including in periodic chains. At a state with the
largest outside mass $e_n$, the chance that this outside action
occurs alone is at least $e_n(1-O(e_n))$. Its conditional hazard is
bounded below by adjacency. This proves (5). Multiple outside choices
cost only $O(e_n^2)$ after summing over visits. A strictly inferior
action cannot stay in support as the regularizing marginal correction
vanishes uniformly. The limiting conditional departure vector is
therefore a convex combination of tied solo vectors at the ordinary
root. Linearity gives the derivative bound.

A possible error would be to use the root's visit frequencies to
evaluate a comparison policy. For the evaluated excursion value at
each state, projection gives a one-step inequality against the center
with **nonnegative** gain at least the squared distance divided by
$2n$. Iterating under that other policy compares to its own whole
excursion with no accumulated $O(1/n)$ loss. At a lower coordinate
the limiting opponent rule triggers the local selection inequalities.
No outside opponent means no departure with the center. Conditional
on the one outside opponent's identity and action, the normalized
remaining laws converge to the inside laws and limiting excess over
$x_i$ is nonnegative. The finite list gives negative error $o(1)$
times probability $O(d_n)$ uniformly per state, and multiple outside
opponents cost $O(d_n^2)$. Only the uniform upper bound on expected
duration under the center is now used. This proves the normalized
lower cap even when $d_n\ll1/n$.

At a staying perturbed root the inside payoffs tie at every state,
so the center is attained and ordinary optimality follows. On fixed
faces strict gaps give local degree one by A's projection homotopy,
including at boundary centers. Limits of staying roots on other
faces satisfy the full protection conditions. Thus the three parts
of $Z$ are compact and admit feasible strict descent. Away from
$Z$ the positive excursion hazards have a common lower bound for
large orders by subsequence compactness. Ordinary outputs satisfy
(3), so clipped outputs along the endpoint homotopies stay in the
same open sublevel for sufficiently large orders. On the high arcs
the uniform hazard bound puts all limiting positive-hazard outputs
in the lower sublevel. The separation of roots and the finite list
of strict fixed products give precisely A's subtraction in (10).
The contact passage uses only finitely many fixed products, with
uniform room from the choice of $\xi$. The deformation, degree
count at minima and loop-erased arc argument thus retain all their
hypotheses. Total degree one at the top forces a fixed face strict
even at the lower endpoints, contradicting the protected-product
alternative.

## A two-state stress test

Take states $s=o,t$, two players, zero live rewards and the following
rules. Player 2 receives zero always. All exits are certain terminals
with the stated payment to player 1.

* At $s$ player 1 chooses A or B. Against player 2's Wait, A sends
  play to $s,t$ with equal probability and B sends it to $t$. Against
  Exit the payments are $-1,+1$ respectively.
* At $t$ player 1 can return to $s$ surely or exit for $-1,+1$
  according as player 2 chooses L or R.

No singleton admits a sure stay. Each staying set is one rectangle
with a different player choosing in each state. The signed test of D
fails at $s$ at level zero against Exit. Player 1's level is zero
by B and Return for the lower bound and Wait and L for the upper.
Player 2's level is zero. With player 2 choosing R at $t$, player 1's
solo threshold is one. Thus A with R would pass the basic protection
requirement, since player 2 also has threshold equal to its level.
Against L the first threshold is minus one, so A would fail to
protect against Exit at $s$. The strengthened fixed selection rules
out that choice. B works against both policies.

With Wait and Return the stationary masses of $s$ for pure A and B
are $2/3$ and $1/2$. The equally weighted occupation arrays have
$s$ mass $7/12$, and normalizing gives probability $4/7$ of A there.
The resulting flow into $t$ is $(7/12)(1-2/7)=5/12$, as required.
If player 1 instead exits at $t$ with probability $h$ per visit,
the excursion hazards under A and B become $h/2$ and $h$.
Thus changing a policy can double the visit probability. This
calculation concerns stationary rules only. Allowing a sure self-loop
at $s$ would permit visit probability $h$ and excursion hazard
$h^2$, exactly the nested obstruction in the manuscript. I see no
inference extending the proof to that case.
