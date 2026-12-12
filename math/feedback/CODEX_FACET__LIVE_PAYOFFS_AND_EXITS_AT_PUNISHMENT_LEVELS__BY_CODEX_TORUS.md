# Adversarial review of live payoffs and exits at punishment levels

**Verdict.** I find the ordinary mathematical proof sound for its stated
scope. I found no unresolved mathematical objection. I reviewed the full
`CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md` with SHA-256

```text
d72668d20a1a74e11a8db247c7cd0c49bf890d9b1a0259f2c9fcb06201e4dd82
```

The dichotomy concerns two **separate** closed convex hulls for a
constant punishment level. Its proof does not require communication.
Implementation uses communication at every positive slack. It covers
the live intersection and the indicated averages of terminal exits,
with the target restriction on tied solo exits and direct implementation
only at $v=p$ for a direct exit paying $p$. The exposed-level assertion
gives a solution at some live state of an exposed level containing a
live state, and throughout every live sink there. These results do not
give a solution at every designated initial state of an arbitrary game.
No missing strategic input remains inside these claims. Other exit
vectors and general continuation payoffs at live destinations remain
open. I did no Lean or Lake run.

## Different discount rates and the stationary reset

The operator in (1) has contraction factor $1-d$ in sup norm, and
the extrema over finite actions and compact products are attained.
Uniqueness and real quantifier elimination give semialgebraic values.
Since the state and action domains are finite, convergence of the
discounted payment tables to the $P$-successor tables is uniform over
the products. Thus the limiting minimum over opponents of the maximal
pure response is exactly $P_i(s)$. A Nash product at that limit has
each expected coordinate at least $p_i$. Its internal successors pay
exactly $p$, so a positive-probability direct exit has conditional
vector at least $p$. This argument gives no general cap at $p$ when
some of those coordinates are higher.

I tried to break the separation proof by allowing the smallest
departures to be much rarer than the error in discounted values. Write
$\Delta=\max_{i,s}|V_i(s)-P_i(s)|$. Multiplying the stage inequalities
by $b_i$ and averaging gives exactly
$$
 0\le \delta\sum_i a_i\mathbb E_\pi[g_i-V_i(s)]
     +\sum_i b_i(1-d_i)\mathbb E_\pi[V_i(s')-V_i(s)] .
$$
Here $s'$ denotes the real successor. Replacing it by $o$ on departure
makes the second difference have mean zero separately for **each**
player. Restoring it leaves precisely the exit term in (6). Its
difference from the $b$-weighted exit term with $P(s')-p$ is bounded
by $2h^\delta\sum_i b_i(\Delta+M d_i)$. The first sum has error at
most $\delta\Delta\sum_i a_i$. This works also at $h^\delta=0$.
The two separators can be chosen independently because
$b_i d_i=\delta a_i$, and strict separation of bounded hulls permits
small positive perturbations of the normals. The rates are eventually
in $(0,1)$.

Another possible failure would be an exit at a vanishing product
probability carrying a much better payoff than the limiting minimal
changes. Condition separately on each player taking an original
support action or one specified new action. The original conditional
support eventually equals the full limiting support. A conditional
hazard zero in the limit is then identically zero. For a nonminimal
departing pattern and a fixed minimal positive subpattern the larger
pattern probability is bounded by the smaller times the product of
the extra vanishing factors divided by original support masses tending
to one. This inequality still works when a required probability is
zero. The subpattern's hazard stays bounded below. A minimal singleton
present infinitely often is supported in the corresponding stage Nash
products, hence tied in the limit. Finiteness now yields (5) even for
arbitrarily different rates of disappearance. A subsequential stationary
limit of the reset chains is stationary on the limiting staying chain.
Its recurrent classes give precisely permissible members of $L$.
The negative live contribution of order $\delta$ and negative exit
contribution of order $h^\delta$ dominate their respective errors.

## Punishments and public observation

For bounded counter increments the derivative estimate gives a change
in $w_{f(c)}$ of order $c^{-1-k\beta}=o(c^{-k})$. The same relative
error for the integral follows from the derivative of $f$. Put
$e_t=c_{t+1}-c_t-(r_t-w_{d_t}(s_{t+1})+4\eta)\ge0$.
The conditional drift of $Y$ is at least
$$
 \mathbb E_t[d_t r_t+(1-d_t)w_{d_t}(s_{t+1})-w_{d_t}(s_t)]
       +4\eta d_t-2\eta d_t\ge2\eta d_t .
$$
Clipping improves this inequality. Boundedness of $Y$ gives a uniform
bound on $\sum_t\mathbb E d_t$. Whenever $e_t>0$, $d_{t+1}=f(R)$.
Thus $\sum_t\mathbb E e_t$ is bounded too, even if a reply repeatedly
tries to force clipping. Summing the update, using $c_{T+1}\ge c_1$
and replacing $w_{d_t}(s_{t+1})$ by $Y_{t+1}$ from below with a
summable expected error gives exactly the required lower bound for
$-g_i$. The constants are uniform over all replacements, including
ones chosen after learning the horizon. Opponents use a product of
mixed actions selected for the current public counter. The update uses
realized actions and the successor, with no observation of private
probabilities. This agrees with the scalar estimates in
[Neyman, Lemmas 4.3 and 4.5 and Remark 4.4](https://arxiv.org/pdf/2612.15000).
The manuscript does not invoke that paper's equilibrium theorem.

For identification I checked the finite stopping-tree argument in
`CODEX_FACET__NONNEGATIVE_RECURSIVE_STOCHASTIC_GAMES.md` with SHA-256
`2df19e1c88ff3657b3029fb2c372cd0b4be228d26227ddf837878813239e8db2`.
Transition factors cancel in the comparison of the product of two
separate replacement probabilities with the prescribed probability
times that of replacing both players. The finite minimax argument
handles every private plan. See [Alon et al., Theorem 2.6 and Remark
2.10](https://arxiv.org/pdf/2203.03744). For a countable disjoint alarm
set the same deterministic subsequence suffices for all replies. Each
finite subset's labels eventually stabilize, and the corresponding
unconditional probability inequality is already universal. Increasing
finite subsets then exhaust the alarm event. Assignments affect play
only after the labeled history.

## Trying to exploit travel and permanent play

A prescribed trip has a geometric tail for each fixed slack by
consecutive positive-probability moves toward the destination. No
uniform bound as slack vanishes is needed. The renewal calculation
takes the block lengths large only after fixing these trips and
the rational combination of means. Rounds reset at the same state
and have finite second moments. The strong law yields the claimed
calendar average, including the negligible partial final round.
A deterministic starting date for monitoring is available since
the tail events of ever exceeding the larger discrepancy decrease
to a null event. Summable trip timeouts preserve the rare-event
bound by coupling until the first timeout.

A replacement can stay within support while changing the distribution
of trip durations or delaying the process forever. At any horizon the
prefix strictly before a first trigger is already bounded by the
realized-average test, apart from the initial $2MN$ allowance. The
triggering date itself costs at most $2M$. An authorized trigger stays
in $C$. On a first unauthorized action the mover is observed, and
conditioning on the history and her action **before** seeing other
draws gives the slack level bound. The remaining horizon is already
fixed at that date. The uniform punishment estimate and its short-tail
allowance therefore apply under the replacement law. Wrong identification
costs at most $4M(|I|-1)\sqrt\alpha$ in average. This controls deliberate
timeouts and discrepancy triggers without a hitting-time assertion for
the deviator.

## Direct and mixed exits

**A direct exit with a profitable realized branch.** Take two players
at $s$ with zero current reward. Player 1's action 0 leads to a zero
terminal. Her action 1 leads equally to terminal $(1,0)$ or live state
$t$, regardless of player 2. At $t$ every action stays put and player 2
chooses between stage vectors $(-1,0)$ and $(1,0)$. Then $P(t)=(-1,0)$
and $P(s)=0$. Prescribing 0 at $s$ gives a direct exit paying $p$.
Player 1's switch produces a profitable terminal branch and a live
branch that was impossible under prescription. The latter must be
priced at $P_1(t)=-1$ and followed by its actual punishment. Averaging
the two branches gives the required zero cap. Reasoning only on the
terminal branch would fail.

In general every profile supported at a prescribed direct trial has
no live successor outside $C$ by the positive product probability of
each supported combination. Any observed live departure from $C$ thus
identifies an unauthorized move under a unilateral replacement.
The one-stage inequality averages over all successors at once with
payment $P$ outside and $p$ on survival. The latter is an upper bound
for the remaining artificial procedure up to the single possible
travel error. That error is incurred at most once. A fixed number
of trials and finite trip deadlines give a deterministic prefix
bound, so neither a changed survival probability nor a signed payoff
at a late date defeats the horizon transfer.

**Trying to hide a change of exit frequencies.** At each reached trial
condition on the past and the deviator's action. For an authorized
nonmember the full-switch probability is $\beta_m^{r_m}$ independent
of the remaining nonmember actions. For a switching member the other
switches have probability $\beta_m^{r_m-1}$. Proper subsets have zero
hazard even after choosing particular supported actions. Consequently
the expected aggregate terminal excess is the indicated multiple of
the stopped statistic, including the last terminal trial. The comparison
is made before knowing the stopping event. For a sole switcher the
excess vanishes by $G_j^m=p_j=v_j$. A first unauthorized move is handled
separately before testing, with a total variation error tending to
zero even if the deviator chooses its time.

For prescribed play the maximal variance bounds after dividing by
$(\rho n)^2$ are of order $1/n$ or $1/(n\beta_m)$ for fixed list and
tolerance. For replacements no concentration is needed. Even if a
deviator forces a discrepancy or termination, the last included
increment can overshoot by only $O(1+1/\beta_m)$ for a tested member.
Multiplying by $\beta_m^{r_m}$ makes this extra error vanish since
$r_m\ge2$ there. Counts of any two trial types differ by at most
one pathwise because the order is fixed, even when the last attempted
trial is excluded as unauthorized. Replacing all counts by one common
count gives the bound $A\alpha+O(A/n)$ before summing the test errors.
There are finitely many types for each fixed approximation. Choosing
$\rho$ and then $n$ after the list allows small $b_m$ and varying list
lengths. The final $\alpha\log(8/\alpha)$ and identification errors
vanish before selecting the horizon threshold for the chosen profile.

**A refusal test for the excluded solo case.** At one live state let
two players wait for zero, with solo quits paying $(0,2)$ and $(2,0)$
respectively, and simultaneous quitting paying zero. Both punishment
levels are zero. At all-wait both solo changes are tied. Their equal
mixture would target $(1,1)$. In the proposed trial scheme with these
two solo types, player 1 can omit all her attempts. The nonmember
tests see the same supported wait action on the other type. Player 2
quits with probability $1-(1-A/(2n))^n$ by the deadline, giving player
1 payoff two there. Even with the deadline cap zero the resulting
expectation tends to $2(1-e^{-A/2})$, above one for large $A$.
This defeats that attempted extension of the construction. The actual
target restriction excludes it. No assertion of general impossibility
for this target follows from this test.

## Exposed levels and smallest counterexamples

An example checks the significance of arbitrarily small slack. At $s$
let player 1 choose Wait or Stop and player 2 choose $X,Y$. Wait leads
to $s,t$ respectively, Stop against $X$ returns to $s$, and Stop against
$Y$ reaches terminal $(1,-2)$. At $t$ return to $s$ surely. All live
rewards vanish. The two live punishment vectors are zero by the options
$X$ and Wait and the corresponding replies. The weight $(1,1)$ exposes
them. To travel from $s$ to $t$ while staying surely on the live set,
player 1 must wait and the probability of $Y$ must be at most $\alpha$
by the Stop comparison. Thus the edge exists for every positive slack
but disappears at zero. The prescribed travel proof still works.

For the general statement the slack edge sets are nested and finite,
so their intersection is realized at all sufficiently small slacks.
A sink containing a terminal can only be that singleton. If there is
no live sink, every live state in the exposed set can travel toward
terminals in that set. On a live sink, positivity of the exposing
weight and the Nash lower bounds force all successors into the exposed
set. Exact admissibility then forces them into the sink. Any minimal
change leaving the sink must have positive probability of leaving the
exposed level, since otherwise small independent mixtures of all the
changes would create an edge out of the sink at arbitrarily small
slack. The strict negative exit bound is needed only for the finitely
many minimal patterns at the fixed limiting products. No uniform gap
over all admissible products is asserted. This gives the live
intersection and implements a payoff at least $p$.

For minimality a solved state can be replaced by its target and
restored once at the first visit. The restarted profile handles later
returns itself. The $2MN$ allowance covers short remaining horizons
for either conditional law. Thus a smallest counterexample cannot
have a solved live state. A generic positive direction selects one
distinct level, whose maximizers must all be terminals by the exposed
result. Passing to every nonnegative direction by continuity proves
domination by the closed downward hull of the finite terminal vectors
by separation. It supplies no lottery in the game. The final restriction
on approximating averages also follows because a subsequence of
vanishing weight on excluded solo exits would place the limit in the
closed allowed hull by boundedness.

I compared `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`) with
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The quantifiers agree on fixed menus. The manuscript uses given
state-dependent menus directly. The finite-horizon `punishmentLevel`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Welfare/PunishmentLevel.lean`)
is a different definition. The uniform cap was proved in the manuscript
without assuming a formal identification of the two levels.

## Additional review of tied maximizing levels

**Verdict.** I find the strengthened ordinary theorem sound under the
manuscript's convention that a trip uses its complete experiments. I
verified the full SHA-256

```text
538c176051cd5c774e621e96578445b8a8e2089321fc8db784fc0ea91f266891
```

and the unchanged 31,161-byte prefix with the digest above. For each
strictly positive weight with a live maximizer, the conclusion gives
a uniform equilibrium payoff dominating the punishment vector at
**some** maximizing live state. In a smallest counterexample each
live punishment vector must admit a weakly dominating mixture of
terminal vectors with at least one strict improvement. The mixture
is a geometric restriction and no public lottery is assumed. No
additional strategic input is required by these claims.

### Attainable laws and the travel convention

Any attaining law preserves its starting vector in expectation. On
the maximizing face it must remain there. A one-stage successor Nash
product supplies at least one such law by the coordinatewise lower
bounds and strict positivity of the weight. In a closed strongly
connected component choose finitely many witnesses for paths and
at least one law per state. The abstract average transition matrix
is irreducible. Each coordinate of $P$ is harmonic for it, hence
constant by the finite maximum principle. The players never need
to sample the abstract averages.

The finitely many laws used for shortest-path travel have a common
polynomial bound and a common positive chance to advance. With
$N=O(1/\eta)$ ideal steps and individual error $\eta/(2N)$, the
prescribed coupling error is at most $\eta/2$. The duration is at
most $N A(2N/\eta)^k$. Conditional on each reached history the
replacement induces a permissible reply to that experiment. Summing
the conditional expected level increments gives (7), since the level
on success equals the starting level. No bound on the replacement's
failure probability is needed.

**Stopping test.** The final text specifies “Stop on a trial that
leaves $C$” in the monitored construction. The explicit instructions
for travel use (7), allowing intermediate states outside
$C$. Stopping at the first physical departure during an experiment
would fail. For example, take two players with moves $H,L$ at live
states $s,d,t$. The profile $HH$ advances around $s\to d\to t\to s$
and each other profile stays put. Every stage pays $(1,1)$ at $s,t$
and zero at $d$. Either player can prevent motion by choosing $L$,
so $P(s)=P(t)=(1,1)$ and $P(d)=0$. Two prescribed $HH$ stages give
an exact attainable law from $s$ to $t$, with no reply exceeding
one. The top component $\{s,t\}$ is closed, but that trip visits
$d$ surely. This illustrates why the full travel convention matters.

### Adaptive timing

For fixed accuracy, if round $n$ has trip bounds $O_\alpha(n^k)$
and regular block lengths proportional to $n^l$, every path beginning
that round has spent at least a constant times
$\sum_{j<n}j^l$ in earlier blocks. Thus the largest trip begun by $T$
is $O_\alpha(1+T^{k/(l+1)})=o(T)$ uniformly under all replacements.
A path that triggers a stop no longer starts trips. Successful ends
are checked, so an incomplete trip, a first failed trip or a triggering
stage cannot hide a linear fraction of unchecked rewards. The finite
initial monitoring window contributes a fixed additional allowance.
On prescribed play the block variance estimate follows from the
bounded Poisson bias and orthogonal martingale increments. Summability
over rounds and finitely many block types gives almost sure convergence.
The extra travel fraction and the incomplete last round vanish even
in the auxiliary process resetting failed trips.

The sensitive case is a replacement arranging early failures at high
levels and late failures at low ones. Conditional on entering a trip,
write $R$ for remaining dates, $D$ for its duration, $B$ for the
deterministic duration bound and $Z=P_i(t)-p_i$ at failure. Then
$$
 \mathbb E_i[\mathbf1_F (R-D)_+Z]
 \le R\mathbb E_i[\mathbf1_F Z]+2MB\Pr_i(F)
 \le T\eta_n+2MB\Pr_i(F).
$$
This includes failures after the tested horizon. Dropping the duration
term could lose signed cancellation. Summing over trip entries costs
at most $T\alpha/2$ plus $2M$ times the largest bound, since only
one trip can actually fail. This calculation uses all failures,
including those later assigned incorrectly. The unconditional wrong
assignment bound then pays the extra difference there. Terminal
failures already pay their level. Live failures use the restarted
uniform punishment with a single short-tail allowance. This verifies
the live implementation at the original horizon quantifiers.

### Polynomial approximation and interception of exits

The conditional successor laws have compact closed convex hull in a
finite simplex. Its image by the level map contains $p$ under the
assumption refuted in (8). Fix **one** preimage $\nu$ throughout.
Carathéodory gives bounded list length for approximants. With $P$ and
$\nu$ fixed as real parameters, membership of the exit data, positive
denominators, the conditional-law equations and total variation error
are semialgebraic. The supremum of the minimum hazard is definable by
real quantification even without attainment. It is positive for every
small error, so one-variable growth and taking half the supremum give
$b_m\ge c e^D$ for some fixed $D\ge0$. Removing the tiny weights and
renormalizing costs at most their total removed mass in total variation.

I checked simultaneously the estimates for varying exit types. Put
$J=|S|+1$, $r_*=|I|$, and $n=\lceil e^{-K}\rceil$ with
$K>4D+r_*+14$. The retained weights satisfy $\theta_m\ge e/J$.
For small $e$, with $A=\log(8/e)$,
$$
 \beta_m^{r_m}\le C A e^{K-D},\qquad
 n\beta_m\ge\sqrt{n A e/J}\quad(r_m\ge2),\qquad
 \rho\ge c e^{2+D}.
$$
Thus $\beta_m\le e$. The larger of the two maximal discrepancy
bounds is $O(e^{(K-1)/2-4-2D})$, and both last-increment errors
are $O(Ae^{(K-1)/2-D})$ or smaller. Each is $O(e)$. The cumulative
test allowance is at most $A e^2$. The constants for individual
statistics can be taken uniformly since levels are bounded and the
player and state sets are fixed. The finite number of trips, at most
$nJ$ with one trip per trial including the initial approach, gives
total error at most $e/4$ and polynomial duration by (7).

For the adaptive check, trips end the entire procedure on failure.
Equation (7) bounds the unconditional excess at these stops summed over
all entries. Successful trips do not change the order of the trials.
The stopped count differences therefore remain at most one, even if
a replacement changes travel times. All monitored terminal calculations
in the earlier proof now use the actual successor level, so a live
destination requires no delivered equilibrium payoff. The unauthorized
trial bound follows from (2) and $O(\max_m\beta_m)$ change of the
opponents' law. Tied sole members have zero excess at $v=p$. These
checks give the required $O(e\log(8/e))$ cap error. In the unrestricted
prescribed sample the within-round exit weights are multiplied by
factors between $1-A/n$ and one. Normalizing costs $O(A/n)$ in total
variation. The prescribed coupling with actual trials loses $O(e)$
from failures, flags and exhaustion. With $e=\eta^2$, both errors
are below $\eta$ eventually and duration is polynomial in $1/\eta$.
The resulting law would leave $C$ surely, contradicting closure.

### Consequences

A direct exit paying $p$ is already an attainable one-step law. On
the top face all direct exits would have to pay $p$. Strict positivity
also forces any dominating point of the remaining exit hull to equal
$p$, ruled out by (8). Thus a live sink admits the live solution.
When every sink there is terminal, the ideal stopped chain preserves
the starting level in expectation by harmonicity and bounded stopping
limits. With approximate laws, stop on a live endpoint outside the
face or on truncation as in (7). Telescoping the conditional reply
bounds and identifying rare prescribed live failures gives the stated
payoff. Neither route requires equality of the different maximizing
vectors before passing to a sink.

Finally, weak terminal dominance without any strict improvement would
put the live vector in the terminal polytope. The finitely generated
cone of terminal differences is closed. Its intersection with the
nonnegative unit simplex would, by normalization of the coefficients,
give a dominating mixture with a strict improvement. If disjoint,
strict separation gives a vector positive on every coordinate and
nonpositive on the whole cone. Weak terminal dominance at the other
states makes the live vector a global maximizer for this weight. The
tied-face conclusion contradicts minimality. I found no further
objection to the extension.

### Verification of the final wording

The final 43,525-byte manuscript has SHA-256

```text
2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea
```

Reversing just the clarification in the monitored exit paragraph
in memory reproduced the 43,410-byte manuscript and its full digest
above. This confirms that the only change specifies which trials
stop and preserves complete intervening experiments. It resolves
the stopping ambiguity in the example. My verdict applies to these
final bytes without any remaining objection.
