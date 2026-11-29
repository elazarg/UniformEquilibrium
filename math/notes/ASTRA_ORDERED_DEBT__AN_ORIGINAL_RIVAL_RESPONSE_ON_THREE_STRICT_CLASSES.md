# A rival's original stopping test on three strict singleton classes

On strict witnesses 2, 3 and 12 a positive original gap would force the following alternative. Start with private clocks whose gains in four specified directions are small. A player with large full regret can collect most of it in the other direction. On the same calendars either the revision profits materially from an exit by exactly its own pair, or one fixed rival test, already optimal for the small directional gains in the limit, increases in gain along the entire private revision. Four explicit inequalities on the original rewards remove the pair alternative. This is ordinary mathematics awaiting review. The rival response has no established return to the original optimizing source.

## Four directions on the original stopping laws

Use centered finite-exit rewards $Z_i(S)=r_i(S)-r_i(i)$, with $M\ge1$ bounding their absolute values. Use independent prescribed clocks of finite support on the natural dates. Every replacement, including Never, faces certain absorption by a rival. The row translations cancel. A failing signed table has a strictly positive infimum $g$ of maximum terminal regret on these profiles. The relevant declarations are *quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors* in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean) and *sSup_range_quittingTerminalPayoff_update_eq_pureTime* in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean).

Partition the four players into pairs $E,L$. The two members of $E$ each prefer the mate's singleton to their own. The two members of $L$ each prefer their own to the mate's singleton. In the printed witness labels take $E=13,L=02$ on witnesses 2 and 3, and $E=23,L=01$ on witness 12. The remaining eighteen printed strict patterns admit no such partition, by checking the six choices for $E$ on each matrix. [Strict witness arrays](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py)

Call an earlier move forward for $E$ and a later move forward for $L$. A reverse replacement can use the player's original private draw $D_i$ and privately choose any date on its reverse side, including the original date. Let $R_i$ be its largest gain and $R=\max_i R_i$. Both use the original independent rivals. If $V_i(t)$ is the pure offer and $B_i=\sup_t V_i(t)$, then $R_i$ averages the reverse-side maximum above $V_i(D_i)$. On finite-support calendars every private draw admits a maximizing date. All sufficiently late tests, including Never, give identical receipts.

Let $t$ be any full best date of owner $i$, using a late finite representative as necessary. Form $Y=\min(D_i,t)$ for an $E$ owner, or $Y=\max(D_i,t)$ for an $L$ owner. Its gain $a$ obeys $a\ge B_i-U_i-R_i$. Indeed, $Y$ and the complementary clipping reorder the two dates on each sample. Replacing $D_i$ by $Y$, or mixing privately between them, cannot increase $R_i$. On every changed draw the installed date attains the full cap against exactly the same three rivals. Unchanged draws retain their original reverse opportunities. The formula averaging the reverse-side shortfall at each actually drawn date also proves this for mixtures.

## A common score and the two actual alternatives

Give an exiting member of $E$ weight $+1$ and an exiting member of $L$ weight $-1$. Let $f(S)$ be their arithmetic mean on the first coalition. A forward movement makes $f$ weakly increase on every realization. An advancing $E$ owner can add itself to the current first set, replace it by its own singleton, or break a tie in which it was a participant by quitting alone. Delaying an $L$ owner reverses these changes for negative weight. Every strict increase is at least $1/3$, since the possible scores are $-1,-1/3,0,1/3,1$.

At equal scores a positive monetary increment can occur only on a transition into or out of the exact homogeneous pair containing the mover. Indeed if the outcomes change at equal score, both consist entirely of the mover's type. On a direct switch between different singletons, an advancing $E$ owner loses its favorable mate and a delaying $L$ owner receives its adverse mate. Let $P_{\rm pair}$ be the probability on the actual old-to-new private coupling of a strictly profitable equal-score transition involving that pair. With $h=\mathbb E[f(S_{\rm new})-f(S_{\rm old})]$, this gives

$$a\le 6M h+2M P_{\rm pair}.$$

Put $\kappa=8/g$. Take finite-support prescriptions approaching the supremum of $\mathbb E f-\kappa R$. A profile with $R=0$ exists: both $L$ players use the initial date and both $E$ players use a later date. Consequently $\limsup R\le 2/\kappa=g/4$. Pass to a subsequence with fixed largest full debtor $i$ and choose any of its full best dates on each calendar. The forward clipping has $\liminf a\ge3g/4$. Pass to limits of the scalar observations. At least one of the following holds.

1. The limit of $P_{\rm pair}$ is at least $3g/(16M)$. On one of the two prescriptions the exact pair is the first exit with limiting probability at least $3g/(32M)$. The designated transition on the private coupling strictly benefits the reviser.
2. The limit of $h$ is at least $g/(16M)$. A fixed rival label $j\ne i$ and a sequence of reverse-side policies on its original draws have gains converging at the starting prescriptions to $\lim R$. Against a private interpolation installing $Y$ with probability $\theta$, their gains converge to at least $\lim R+\theta g/(16M\kappa)$ simultaneously for all $0\le\theta\le1$.

For the second assertion, comparison with the supremum at the interpolated physical product gives $R(\theta)\ge R(0)+\theta h/\kappa-o(1)$ uniformly in $\theta$. Every fixed rival reverse policy has gain affine in $\theta$, bounded by $2M$ in absolute value. The mover's reverse gain never exceeds its initial value. Let the positive $\theta$ used for selecting a maximizing policy tend to zero slowly, so the supremum errors divided by $\theta$ vanish. Its intercept is at most $R(0)$, hence its slope is at least $h/\kappa-o(1)$. Bounded slopes force its intercept to approach $R(0)$. Extract a fixed rival label and convergent intercepts and slopes. The affine identity on each finite-support prescription proves the simultaneous assertion with the same policies. Nothing requires one limiting infinite calendar.

The original reverse gains can be made smaller still relative to the amplification. Use $\kappa\to\infty$. In the compact closure of scalar pairs $(R,\mathbb E f)$ let $H_0$ be the largest second coordinate at $R=0$. Each penalized supremum is at least $H_0$. On a sequence with supremum errors tending to zero as $\kappa\to\infty$, $R\to0$ and hence $\limsup\mathbb E f\le H_0$. Thus $\kappa R\to0$ on those approximate maximizers. For the affine rival test, first extract the preceding limit at each fixed $\kappa$, then let $\kappa$ grow.

## Paying every forward gain with a single physical statistic

The rival handoff holds without the pair alternative if positive row weights $w_i$ can be selected as follows. Write $G_{ij}=Z_i(j)$, $J_i=Z_i(ij)$ for an owner $i$ and its mate $j$. For both ordered choices $i,j$ in $E$ require $w_i(J_i-G_{ij})\le w_jJ_j$. For both ordered choices in $L$ require $w_iJ_i\le w_j(J_j-G_{ji})$. No other joining or passive reward is constrained.

On the three outcomes $i,ij,j$ of each pair seek a scalar $h_0$ whose increase along every elementary forward move dominates that mover's weighted monetary increment. On $E$, owner $i$ can move $j\to ij\to i$. The increments are $w_i(J_i-G_{ij}),-w_iJ_i$. On $L$ the directions are $i\to ij\to j$, with increments $w_iJ_i,w_i(G_{ij}-J_i)$. The two tests for each pair say exactly that the two bidirected edges of its three-vertex path have nonpositive round-trip weights. Set $h_0(ij)=0$; then the lower and upper bounds for the two endpoints are consistent. Sum the two edge comparisons for a direct singleton-to-singleton jump. Put $h_0=0$ on heterogeneous coalitions. For $K>3(2\|h_0\|_\infty+2M\max_iw_i)$ the statistic $H=Kf+h_0$ satisfies, on every realized forward change including all cross-pair ties,

$$w_i[Z_i(S_{\rm new})-Z_i(S_{\rm old})]\le H(S_{\rm new})-H(S_{\rm old}).$$

Conversely each round-trip inequality is necessary for any coalition score with this pointwise domination at the given weights. Both members of a pair may, for instance, have joining awards of the same nonzero sign: choose weights to equalize the two weighted joining awards. If an $E$ owner values joining above its favorable mate singleton and its mate values the tie below its own singleton, its first inequality is impossible for every choice of weights. The unrestricted two-alternative theorem still applies in this complementary regime.

Maximize $\mathbb EH-\kappa R$ with $\kappa\ge4(\max H-\min H)/g$. At the selected forward clipping, $\liminf a\ge3g/4$ and $\liminf\mathbb E(H_{\rm new}-H_{\rm old})\ge3g\min_iw_i/4$. The rival-test proof applies with the latter bound in place of $g/(16M)$. The original minimizing objective here is the penalty for reverse gains minus the expected physical score. It differs from minimizing full regret.

## One distribution of rival tests for every installation

At each optimizing source in the sequence one can select weights $\lambda_j$ on the four owners and one privately randomized reverse test per owner of positive weight, before choosing the owner and best date to revise. Write $G_j(p)$ for this test's gain on prescription $p$ and $P(p)$ for its expected physical score ($f$ in the unconditional result, $H$ under the four inequalities). For every owner $i$ and every one of its full-best-date forward clippings, let $p^i$ denote the actual product with that clipped clock installed. The same tests simultaneously obey

$$
 G_j(p)\ge R(p)-o(1)\quad(\lambda_j>0),\qquad
 \sum_{j\ne i}\lambda_j[G_j(p^i)-G_j(p)]
 \ \ge\ [P(p^i)-P(p)]/\kappa-o(1).
$$

The errors are uniform in $i$ and in the choice of best date at the finite source. Each gain in the sum is computed against the revised calendar using the unchanged original private draw of tester $j$. On a private interpolation by $\theta$ the very same gains change by exactly $\theta$ times their displayed changes. A randomized test is a mixture of policies of one owner; mixing weights across the four separate gain evaluations takes place only in the inequality.

For the proof let the penalized supremum error be $\eta\downarrow0$ and put $\epsilon=\sqrt{\eta}$, enlarging a zero error slightly. Use the common finite list $A$ of all dates up to the latest prescribed date and one additional late date. On that list let $T$ contain all pairs $(j,\rho)$ of a tester and a deterministic reverse-side replacement policy as a function of its own draw. For a product law on $A$ the true reverse cap may be evaluated with policies into $A$ plus a further late date. Include this last date in tester outputs. With everyone finite, later tests and Never are equivalent against those rivals; any one-sided restriction at a prescribed late draw is respected by that extra date. For every $t\in T$, its gain $G_t$ and the score $P$ are multilinear in the four private marginal laws.

Let $\nu$ be any tuple of four laws on $A$, and let $D_i F=F(p[i\leftarrow\nu_i])-F(p)$ for each of these multilinear functions. Simultaneously mixing fraction $\epsilon$ into all four marginals yields
$F(p_\epsilon)=F(p)+\epsilon\sum_iD_iF+O(\epsilon^2)$.
This follows by expanding over the sixteen independent installation flags. The constant depends on the reward and score bounds only, including uniformly over all policies and calendars. Every maximizing reverse tester at $p_\epsilon$ belongs to $T_0=\{t:G_t(p)\ge R(p)-\sqrt\epsilon\}$ for small $\epsilon$, by this uniform bound. Comparison to the supremum therefore gives, for every $\nu$,

$$
 \max_{t\in T_0}\sum_iD_i(\kappa G_t-P)\ge-O(\epsilon+\eta/\epsilon).
$$

The expression is affine in the tuple $\nu$ and affine in mixtures over $T_0$. Finite minimax yields a single test distribution enforcing the inequality against every $\nu$. Group by owner to obtain the stated weights and private policies. Changing only $i$ to a cap clipping, every tester of that same owner has output gain at most $R_i(p^i)\le R_i(p)\le R(p)$, whereas its starting gain was at least $R(p)-\sqrt\epsilon$. Its own contribution to the change is thus at most $\sqrt\epsilon$. Dropping it gives the asserted rival inequality. Every full best date may use the late representative on $A$. Installing any even later finite date gives identical prescriptions and the same rival test receipts, since whenever $j\ne i$ tests, two unchanged finite rivals have already stopped by the original last date. The initial active-test alternatives therefore survive without changing the test distribution for different best responses.

## A reversal allowed by the same signs

In W2 take $E=13,L=02$. At arbitrary strict singleton magnitudes set $Z_0(012)=-2,\ Z_1(012)=2,\ Z_0(03)=G_{03},\ Z_2(23)=G_{23}$. Set every grand reward to ten and every other higher reward to zero. The four compatibility inequalities hold with unit weights. Set $D_0=D_2=1,D_1=2$, and give $D_3$ probability $v\in(0,1)$ at date zero and the remainder at date two. These are three consecutive physical dates. All reverse gains vanish. For 0 and 2, preempting at date zero receives exactly the same payoff as obeying: the receipt against an early 3 equals its passive singleton reward, and both the solo and late-3 receipts otherwise are zero. Owner 1 cannot change the first coalition by delaying. Every available test of 3 pays zero, including joining both $L$ players at date one.

A full best response of 1 is to advance to date one, gaining $2(1-v)$. At date zero its joining reward against 3 is zero; at every later date it receives only $vG_{13}$ on average, whereas date one adds $2(1-v)$ to this amount. Owner 0's previously optimal reverse test to quit at date zero has the same offer throughout this change. Its assigned payoff falls by $2(1-v)\theta$ along the private interpolation, so this very test gains $2(1-v)\theta$ for every $\theta$. The common score rises by $2(1-v)\theta/3$. The initial test date carries genuine private mass from 3. Thus even a reverse test already attaining the common reverse cap can acquire the claimed strict slope. This prescription has not been identified with the optimizing source. All four quitting on date zero is separately an exact original equilibrium because all four passive triple rewards are zero.

The remaining problem is to repair the selected rival's reverse incentive without losing the entire increase in score. The opposite extreme pair prices also require handling the profitable same-pair transition. No Lean or Lake command was run.
## Simultaneous directional obedience from boundary games on every strict class

Fix **any** original hard strict four-player table, including arbitrary
finite higher rewards. Mark arbitrary disjoint subsets $A,D$ of owners,
at least one nonempty. There are original four-finite private calendars
such that, with errors tending to zero, the following hold simultaneously.

- Every unmarked player obeys against every original unilateral response.
- For each $i\in A$, every weak advance of its own draw is unprofitable
  up to the vanishing error. The probability of a first-exit coalition
  omitting $i$ other than a favorable solitary donor to $i$ tends to zero.
- For each $i\in D$, every weak delay of its own draw is unprofitable
  up to the vanishing error. On events where $i$ participates, deleting
  $i$ reveals a hostile solitary donor to $i$, with total exception
  probability tending to zero.

An advance or delay can use the owner's own random draw and any further
private randomness, independently of all rivals. The deletion conclusion
uses the joint law of the prescribed and deleted outcomes on those same
clocks. All these statements are simultaneous on a single sequence for
the given labeling. Different choices of labels may select different
calendars. Passing to bounded vectors yields one physical limit with zero
directional debts and the displayed exact zero masses. This is an
ordinary-mathematical producer for original directional restrictions.
Unrestricted equilibrium is still open.

Write $Z_i$ for the original native reward, zero at own singleton, and
$G_{ij}=Z_i(\{j\})$. Let $f_i^+$ equal $G_{ij}$ on the favorable
singletons of $i$ and zero on all other coalitions. Let $q_i^+$ be
minus one on rival-only outcomes other than a favorable solitary donor,
and zero elsewhere. Similarly let $f_i^-$ equal $G_{ij}$ on the hostile
singletons and zero elsewhere, and $q_i^-$ be plus one on rival-only
outcomes other than a hostile solitary donor, zero elsewhere. Replace
the marked rows, for the auxiliary existence argument, by

$$ Z_i-f_i^++Kq_i^+\quad(i\in A),\qquad
   Z_i-f_i^-+Kq_i^-\quad(i\in D),\qquad K>0. $$

Every modified row has a weak blocker: an originally favorable donor
now paying zero for $A$, an originally hostile one now paying zero for
$D$. The original unmarked rows also have weak blockers. The foreign
singleton entries of *each* marked row are all nonpositive for $A$
and all nonnegative for $D$. The auxiliary native absorbing gap thus
vanishes. Indeed if it were positive, it would persist on an open
neighborhood of the full table. Perturb every zero foreign comparison
to make the table strict, choosing the zeros of any one marked row
to give that entire row one strict sign. Every one of the
[21 surviving strict classes](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)
has both signs in every row. The native-to-signed argument in the
[single-row boundary proof](ASTRA_CALIBRATION__ONE_CALENDAR_IDENTIFIES_ALL_FOUR_REWARD_ROWS.md#a-single-original-three-obedient-law-on-the-two-maximal-strict-classes)
applies even on the perturbed table: raising all finite receipts by
one adds joint Never probability to the native regret, and vanishing
joint Never allows one marginal clock to be made finite at vanishing
cost. Thus the positive native gap on a strict one-sign row contradicts
the signed census.

On the actual boundary table, use the weak blockers to take four-finite
approximants with unrestricted auxiliary debts at most $1/K$ for each
fixed $K\ge1$. Explicitly an absorbing profile has an almost surely
finite owner. Truncate all clocks far beyond that owner's likely time
and beyond all remaining finite tail mass. On surviving there put one
weak blocker of that owner in a long uniform sure band, then complete
all remaining clocks. Only the sure owner's deletion needs protection
on a nonsmall rival survival event. Its late offers on such survival
are zero or a nonpositive blocker singleton, up to a uniform-band tie
error tending to zero for this fixed table. All known earlier tests are
unchanged. This supplies original four-finite clocks even when the
new numeric reward bound grows with $K$. They may further be truncated
to finitely many dates per input by total variation at each fixed $K$.

For an advancing owner, any pathwise advance makes $q_i^+$ weakly
increase and $f_i^+$ weakly decrease. Only a rival-only outcome can
carry one of these nonzero values, and an earlier own draw can only
remove such an outcome or keep it. For a delaying owner, moving its
own draw later can only add or keep a rival-only outcome. Thus $q_i^-$
weakly increases and $f_i^-$ weakly decreases. For each marked player,
the entire original gain on its indicated class of changes is bounded
by its auxiliary regret. The full regrets of the unmarked owners are
their unchanged auxiliary regrets.

To bound the exceptional masses, the first available date guarantees
$q_i^+=0$ samplewise in the $A$ row. Comparing that test with the
prescription costs at most $2\|Z_i-f_i^+\|_\infty$ in the other
part of the payoff. Hence the probability penalized by $q_i^+$ is
at most $(2\|Z_i-f_i^+\|_\infty+1/K)/K$. The Never test in row
$i\in D$ instead weakly increases $q_i^-$ samplewise. Its increase
is exactly one when the owner participates and the remaining clocks'
first coalition is other than a hostile solitary donor. The same
bound using $f_i^-$ proves the deletion claim. No common equilibrium
or continuation is selected across distinct auxiliary games.

Consequently any limiting singleton $j$ of positive mass is favorably
valued by each owner in $A\setminus\{j\}$. Every nonsingleton of
positive mass contains all of $A$. No coalition of at least three
participants contains a $D$ owner, and if one belongs to a two-person
exit its mate is a hostile donor to it. A $D$ owner acting alone also
reveals a hostile singleton when deleted. The latter condition is on
the genuine coupled clocks and is stronger than a test on the fifteen
prescribed coalition frequencies.

The two private policies $\min(D_i,t)$ and $\max(D_i,t)$, applied
to any original full best date $t$, together rearrange $D_i,t$ on
each draw. Their gains sum to the full gain. Thus all profitable full
gains on these sources can be met or exceeded up to the vanishing
error by a delay for an $A$ owner or an advance for a $D$ owner. One
can pick near-optimal finite representatives of Never in this identity.

For one marked advancing owner $i$ let $\mu$ be the limiting assigned
first-coalition law; the three other players fully obey. Put
$M_i^+=\max(0,\max_S Z_i(S))$ and
$W_i(S)=Z_i(S\setminus\{i\})-Z_i(S)$ when $i\in S$, $|S|\ge2$.
Then

$$ d_i\ \le\ M_i^+\mu(\{i\})+
            \sum_{S\ni i,\ |S|\ge2}\mu(S)[W_i(S)]_+. $$

Indeed delaying after one's own prescribed solitary first draw yields
at most $M_i^+$ above its native zero. Delaying strictly beyond an
originally shared first draw changes the outcome to the same coalition
without $i$. On every other sample a delay leaves the original payoff
unchanged. This estimate together with the advance bound proves the
display, for every original maximizing test at the selected source.
Under a positive original gap it forces an actual positive contribution
from a solitary quit or a favorable withdrawal from a shared coalition.

On W19 and W21 owner 0 has just the favorable donor 3. Thus on its
single marked source players 1 and 2 never have a solitary exit in
the limit. For $k=1,2$, testing Never and using their original obedience
gives $\sum_{S\ni k,0}\mu(S)W_k(S)\le0$. A positive-mass outcome
containing $k$ also contains 0, and deleting $k$ leaves every outcome
omitting $k$ unchanged. On a rare original solitary $k$ event the extra
conditional payoff is bounded by the table. It follows, for example,
that whenever nonnegative $\lambda_1,\lambda_2$ satisfy

$$ [W_0(S)]_+\le
   \sum_{k\in S\cap\{1,2\}}\lambda_k W_k(S)
   \qquad(0\in S,\ |S|\ge2), $$

a positive native gap $g$ would force **solitary** owner-0 first mass
at least $g/M_0^+$. None of these statements guarantees that the
profitable delayed response preserves the other three original
players' obedience.

## A two-player prefix and one closing date on all 21 classes

Every printed matrix has an owner with one favorable singleton donor;
in the printed labels these are $i=0$, donor $j=3$. Mark just that
owner for advances. On the original finite approximants of the
preceding theorem let $\epsilon$ be the probability that the first
exit omits $i$ and differs from the singleton $j$. Write $D_o$ for the
least of the other two owners' private dates and $s_l(t)=\Pr(D_l>t)$.
For every deterministic date $t$,

$$ \Pr(D_o\le t) s_i(t)s_j(t)\le\epsilon. $$

In fact if an outside owner stops by $t$ while both $i,j$ wait past
$t$, the actual first outcome is penalized. The three events use
independent private clocks. Given $0<\eta<1$, let $t_*$ be the first
date on which either $s_i$ or $s_j$ is at most $\eta$. It exists
on these four-finite calendars. The sum of the two outsiders'
unconditional clock masses **strictly before** $t_*$ is at most
$2\epsilon/\eta^2$, by the displayed inequality on the preceding
date. Joint survival past $t_*$ is at most $\eta$. On any original
sequence choose $\eta\downarrow0$ slowly enough that
$\epsilon/\eta^2\to0$. All actual first exits involving either
outside owner are then concentrated, up to vanishing total probability,
on **one selected actual date**. At least one of $i,j$ is marginally
sure to quit by that date in the limit. The entire earlier prefix
uses only $i,j$ up to vanishing *unconditional* mass from the
outsiders. The statement includes calendars whose first selected
date already effects the crossing.

The original donor and both outsiders fully obey on these original
inputs, and the marked owner obeys against all advances. Conditional
versions of all four one-sided or full debt bounds hold at each
cutoff of nonvanishing original joint survival. Copy the original
policy before the cutoff and implement the allowed conditional
change on survival; this is still an advance when the changed owner
was advance-constrained. Only the fourth owner's missing delays
and the conditional refusal tails at a closing date remain as
unrestricted incentive tests.

## The W19 closing-date alternative

On printed W19, $G_{03}>0$ while $G_{30}<0$. Assume

$$ G_{30}<J_{30}\le0,\qquad J_{03}\ge G_{03}. $$

There is no condition on the other 42 higher entries. Use the preceding
original calendars with player 0 advance-obedient, players 1, 2 and 3
fully obedient, and the unique favorable donor 3. If at the start of
their selected closing date joint survival has a subsequence tending
to zero, the original game has a uniform-equilibrium payoff. Thus a
hypothetical W19 counterexample in this price range has a material
closing date. Restarting there produces calendars whose *first* date
has player 0 or player 3 with hazard tending to one, still with the
same three original full obedience conditions and with player 0
obedient to every advance.

To prove the return, if pre-closing survival vanishes, all original
first exits concentrate on $\{0\},\{3\},\{0,3\}$. Writing their
masses as $u,v,z$, respectively, the prescribed payoff of player 3
is $G_{30}u+J_{30}z+o(1)$. Each of players 1 and 2 has vanishing
probability on the initial date since such a draw makes it a first
participant. Writing $x$ for the initial private mass of 0, that
player is likewise a participant whenever its initial clock fires.
Hence $x\le u+z+o(1)$, and player 3's immediate original test
pays $xJ_{30}+o(1)$. Its full obedience and $J_{30}\le0$ give
$(J_{30}-G_{30})u\le o(1)$. The strict inequality forces $u\to0$.

Against any deterministic player-0 test $t$, compare the already
obedient advance $\min(D_0,t)$. On the original events $\{3\}$ and
$\{0,3\}$ the rival-only first exit is the singleton of 3 and
$D_0\ge D_3$. If $t<D_0$ the tests coincide. If $D_0\le t$,
the advance already receives the donor singleton or the joint
receipt when $D_0=D_3$. Since $J_{03}\ge G_{03}$, this is at
least what the later date receives. All other events have vanishing
probability, so the difference bound is uniform in $t$. Thus the
original full regret of 0 tends to zero as well. The four-finite
construction, bounded target selection and terminal criterion give
original uniform equilibrium. On the other arm, survival to the
crossing is bounded below along a subsequence, so conditional
obedience passes there. The individual pre-date survivals dominate
this same bound, while at least one of the two post-date survivals
is at most $\eta\downarrow0$. Its conditional hazard tends to one.
These signs distinguish the W19 donors from W21's $G_{30}>0$.

The residual is genuine for the one-date Nash method. For **every**
hard W19 singleton magnitude there are completions in the strict
interior $G_{30}<J_{30}<0$, $J_{03}>G_{03}$ having no Nash head
with any sure player, at any continuation price. Give each owner
one predecessor around $0\to1\to3\to2\to0$. At every nonempty
rival coalition set each recipient's joining increment relative to
that same passive outcome strictly positive if its desired action
is Quit, strictly negative otherwise. The desired actions of 1, 3
and 0 are the opposite of their respective predecessor's action.
Player 2 copies the action of 3. At singleton 0 set the positive
increment for 3 to $-G_{30}/2$. At singleton 3 set the increment for
0 to one. All other increments can have unit magnitude with the
specified signs. Implement these choices independently by assigning
the four rows their required passive singleton values, choosing
arbitrary passive nonsingleton values, and adding the prescribed
increments for the participating receipts.

If some player is sure, every other player sees a nonempty rival
coalition. Once its predecessor is fixed at a pure action, all rival
realizations require the same unique strict response. Propagating
forward from the sure player fixes all three others. At least one
further player is sure in every such propagation: from a sure 0,
1 waits and 3 quits; from a sure 1, 3 and 2 wait and 0 quits; from
a sure 3, 2 quits; from a sure 2, 0 waits and 1 quits. Thus the
first player too faces certain rival absorption, so its own
prescribed pure action must agree with its predecessor's response
rule. Three reversals and one copy give a contradiction, independently
of all continuation prices.

The same examples can be calibrated to have an exact original proper
stationary equilibrium at hazard $1/2$ in all four rows. For each
owner write $H=1/8$ for rival survival, $P_i$ for the unconditioned
passive receipt on their nonempty outcomes and $D_i$ for the
unconditioned mean of its fixed joining increments on these outcomes.
Immediate quit pays $P_i+D_i$; perpetual waiting pays $P_i/(1-H)$.
Choose any one free passive nonsingleton entry in that row to solve
$HP_i=(1-H)D_i$, shifting its participating mate to keep that
increment fixed. Its coefficient in $P_i$ is positive. The
indifference is exact both for every finite deterministic deadline
and for Never by geometric rival survival. This exhibits original
uniform equilibria in the stated price sector beyond all sure-head
tests. The construction leaves the return from a particular
three-obedient material closing date unresolved for arbitrary
completions.

The calibration can lie **strictly beyond every two-identity
equilibrium**. Write $A_k$ for existence of absorbing original
near-equilibria with first-exit participation tending to zero outside
one fixed set of at most $k$ labels, in native units or on the
positive-own normalization. The vanishing-survival return above
produces $A_2$ for the pair 03. In contrast, the examples just
constructed give a nonempty open subset of $A_4\setminus A_2$
through every hard W19 singleton magnitude, as follows.

Write $d_{ij}=J_{ij}-G_{ij}$. The strict signs of the cyclic response
rule in row-major order off the diagonal are

$$ (+,-,+),\quad (-,+,+),\quad (-,-,+),\quad (+,-,+). $$

For singleton owners $0,1,3$, use their hostile recipients $3,0,2$
respectively. Each such recipient has $d_{ij}>0$ at that owner and
$G_{ij}<0$. Thus no $z\in[0,1]$ can give $zJ_{ij}\le G_{ij}$.
For singleton 2 choose the negative $d_{02}$ small enough that
$G_{02}/J_{02}>1/2$. Choose the positive $d_{12}>G_{12}$, so that
$G_{12}/J_{12}<1/2$. These two constraints on $z$ exclude its
singleton interval strictly. On the six pairs $01,02,03,12,13,23$,
respectively, rows $0,2,3,2,3,2$ have $d_{ij}$ of opposite sign
to $G_{ij}$ on the partner. Thus at least one of the two proper
stationary ratios fails on each pair, including if a denominator
is zero. Pure sure equilibria have already been excluded. The
[two-participant classification](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair)
therefore gives $A_2^c$; equivalently one may apply the
[stationary pair export](../exports/TWO_POSSIBLE_FIRST_QUITTERS_FORCE_STATIONARITY.md)
since the minimum singleton interval violation is strictly positive,
all reciprocal singleton entries are nonzero, and there is no sure
head at any continuation.

For openness use the three rival odds $x,y,z$ in each row. With
$H=[(1+x)(1+y)(1+z)]^{-1}$, write $p$ for the sum of all passive
receipts times their nonempty coalition monomials and $d$ for the
analogous polynomial of joining increments. Dividing the stationary
indifference equation above by its nonzero factors gives
$p-(H^{-1}-1)d=0$. Holding every joining increment fixed, the four
free passive nonsingleton rewards of this row contribute the
monomials $xy,xz,yz,xyz$ directly to the residual. At $(1,1,1)$
the map from their four coefficients to the residual's value and
three partial derivatives is invertible: if the value and all
derivatives vanish, subtract each derivative from the value to
obtain successively the three pair coefficients zero, then the
triple coefficient is zero. We can therefore set each row's value
to zero and choose its three derivatives arbitrarily, independently
over rows. Choose the complete Jacobian to be any four-cycle
permutation matrix. The implicit function theorem gives positive
stationary odds throughout an open neighborhood of the calibrated
native table. All exclusion comparisons remain strict there; the
sign-rule proof of no sure heads uses only finitely many strict
terminal action comparisons. Thus $A_4$ holds and $A_2$ fails on
this entire open family. Whether its least rank is 3 or 4 is
unsettled. No Lean commands ran.

### Four different three-player equilibria at the same W19 table

For every hard printed W19 singleton matrix the strict price sector above contains an open family of **least rank three**. At each table, each of the four choices of a quiet player gives a proper stationary equilibrium on the remaining three. The same table also has a proper stationary equilibrium with all four active. Each active player at the center of the construction uses odds one in a three-player equilibrium and odds two in the four-player equilibrium. These are five original profiles with their own unrestricted best-response checks. Their continuations and payoff targets may differ.

Keep the cyclic rule and the strict singleton increments just chosen. For each row write $g_j=G_{ij}$ and let $d_j,d_{jk},D$ be its joining increments against a singleton rival, two rivals and all three rivals, respectively. Write $p_{jk},P$ for its passive receipts against two rivals and all three rivals. For rival odds $x_j$ the stationary Wait comparison has the sign of

$$
 F=p(x)-A(x)d(x),qquad A(x)=\prod_{j\ne i}(1+x_j)-1,
$$

where $p(x),d(x)$ are the passive and increment polynomials with the matching coalition monomials. For a nonempty rival support an interior player requires $F=0$ and a quiet player requires $F\ge0$. To balance row $i$ at odds one on the triple $i,j,k$, set

$$ p_{jk}=3(d_j+d_k+d_{jk})-g_j-g_k. $$

Each pair price enters exactly one of these three equations for the row. The derivative of its active residual with respect to the $j$ odds at that triple is $-g_k-2d_j+d_k-2d_{jk}$, and the derivative with respect to $k$ is its interchange. The cubic determinant of the three active rows therefore has a nonzero coefficient on the product of their three distinct double-rival increments. In fact that coefficient is $2(-2)^3$, the determinant of the three-by-three off-diagonal matrix with entries $-2$. This holds for every choice of the quiet owner.

To balance the same row at uniform full odds two, put $g=\sum_jg_j$, $d=\sum_jd_j$, $e=\sum_{j<k}d_{jk}$ and $p=\sum_{j<k}p_{jk}=6d+3e-2g$. The required triple passive receipt is

$$ P=26D+(26e-p)/2+(26d-g)/4. $$

Against the three rival odds all one, the residual for staying quiet is then

$$ F(1,1,1)=19D+\tfrac{15}{2}e+\tfrac52d-\tfrac14g. $$

In each row some rival pairs contain its predecessor and another pair omits it. The cyclic rule assigns opposite strict signs to their increments, so $e$ can take any real value while respecting that rule. Choose it sufficiently positive in each row to make the last display strictly positive at an allowed $D$. The resulting allowed increments form a nonempty open subset. The full active determinant is also a nonzero polynomial there. With $P$ assigned by the full balance formula, varying $D$ adds the same coefficient $-72$ to the derivative of $F$ with respect to each rival odds at two. Indeed the derivative of $A$ there is $9$ and the triple monomial is $8$; the direct derivatives of the passive and increment triple monomials cancel by the $26D$ term. The coefficient on the product of the four distinct $D$ variables in the complete determinant is $-3(-72)^4$. The four triple determinants found above and this full determinant are therefore simultaneously nonzero somewhere in the open subset, since the product of five nonzero real polynomials cannot vanish on an open set.

All five profiles at this point satisfy the stated action comparisons, and rival absorption is geometric after any one player is deleted. The five nonsingular Jacobians and the strict outsider inequalities preserve them on a neighborhood of the full table. The cyclic response rule still excludes every sure head, and the same strict pair and singleton comparisons exclude $A_2$. Thus throughout the neighborhood the four minimal three-label sets are all attained. The construction does not impose these five equilibria on arbitrary W19 completions. No Lean commands ran.
