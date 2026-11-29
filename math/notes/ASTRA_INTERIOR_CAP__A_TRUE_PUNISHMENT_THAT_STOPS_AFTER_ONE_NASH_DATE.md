# A true punishment that stops after one Nash date

**Ordinary mathematics, [independently reviewed](../feedback/ASTRA_INTERIOR_CAP__A_TRUE_PUNISHMENT_THAT_STOPS_AFTER_ONE_NASH_DATE__BY_ASTRA_ARBITRARY_RECIPIENT.md).** Fix any of the 21 strict
surviving four-player singleton sign classes, any singleton magnitudes in it,
and any original signed own singleton levels. There is a higher-reward
completion with all the following properties on the same original game.

1. No continuation supports an equilibrium opening with a sure player.
2. A particular finite private schedule attains one player's exact punishment
   value, makes three players obedient and gives the fourth strictly positive
   regret. Starting from its actual vector of full best-reply caps, every
   finite word of backward Nash stages has at most one nonblank date. At that
   date at least three hazards are positive, all hazards are below one, and
   every player has positive probability of seeing two rivals quit together.
3. In words of arbitrary lengths whose sum of one-stage Nash errors tends to
   zero, total exposure outside the first backward date tends to zero. The
   words leave a fixed positive regret on this same physical schedule.
4. The original game has an exact stationary equilibrium at other hazards.

The final two subsections give modified completions in which every optimal
punishment starts with the same rival surely quitting. Two successive
global cap minima then select the same four caps and the same assigned
payoffs across all minimizing sequences. The review linked above covers
the initial construction. A [separate review](../feedback/ASTRA_INTERIOR_CAP__A_TRUE_PUNISHMENT_THAT_STOPS_AFTER_ONE_NASH_DATE__BY_ASTRA_PRIVATE_CLOCK.md)
checks the modified comparisons and the two global minima.

Here a word prepends independent product dates. At the starting schedule use
its four actual caps as one-stage blank rewards. After each prepended date
use its assigned stage payoff as the next blank reward. For an exact Nash
date these updated numbers are also the true full caps after attachment to
the physical schedule. The two vectors can differ for an imperfect word.

The [artificial negative-price example](ASTRA_PUNISHMENT__A_UNIQUE_COLLISION_THEN_A_BLANK_ONLY_CONTINUATION.md)
constructed the cycle of action preferences used below. The following choice
of cycle, punitive donor and private deadlines makes the initial prices
physical and one of them globally optimal. The [W14 physical segment
example](ASTRA_SINGLETON_PRICE__REACHED_PREEMPTION_AT_EVERY_LOWER_BOUNDARY.md#keeping-a-w14-joint-opening-as-an-actual-refusal-continuation)
concerns shared diffuse assignments with two implementations.

## A finite schedule attaining a specified owner's floor

Center each nonempty award by its recipient's singleton level. Write
$G_{ik}$ for a centered singleton reward. Every row has a negative entry
and some column has at least two negative entries in the [21 strict sign
classes](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
For the latter fact every printed sign pattern has a row with a single
positive entry, and every row has at most two. Thus there are at least five
negative entries. Each row chooses any donor giving its most negative
reward. Some chosen donor $j$ has at least two negative recipients:
otherwise the four chosen donors would all be distinct, all with only one
negative recipient. Write $p$ for a recipient choosing this $j$, and $b$ for
another negative recipient of $j$. Write $c$ for the remaining owner.

Choose a directed four-cycle of designated rivals $a(i)$ with $a(p)=j$.
Owners $j,p,b$ want their action to be opposite to their designated rival's
action; $c$ wants to copy its designated rival. For every nonempty rival
set $T$, give row $i$ the increment $d_i(T)=h$ for joining when this rule
prefers Quit, and $-h$ otherwise. Choose $h>0$ smaller than one third of
every nonzero singleton magnitude. Preserve each passive singleton
$G_{ik}$ and make every passive award on two or more rivals equal to $K$.
Thus the native award for a participating owner facing $T$ is its passive
award plus $d_i(T)$. For the empty rival set the own singleton remains zero.
Take $K$ sufficiently large and positive below.

On date one schedule $j$ surely, on date two schedule a single rival $k$
with $G_{jk}<0$ surely, and schedule the other two players at later finite
dates. This gives centered assignment $G_{\cdot j}$. For every $i\ne j$ the
complete cap is the larger of $G_{ij}$ and $G_{ij}+d_i(\{j\})$. Player
$j$ can earn zero on date one and earns strictly less after a refusal, since
$k$ absorbs on date two and both options against it pay strictly below
zero. Hence the four caps are
$$
 v_j=0,\qquad v_p=G_{pj}<0,\qquad
 v_b=G_{bj}+h<0,\qquad v_c=G_{cj}.
$$
Indeed only $p$ designates $j$. Thus only $b$ has any regret, exactly $h$.

The original punishment floor for $p$ is $s_p+G_{pj}$ for original own
level $s_p$. Against arbitrary rival clocks, a sufficiently late finite
deadline gives in the limit at least this amount: every nonempty passive
reward is at least $G_{pj}$ in centered units, a lone quit pays zero there,
and the rival atom at that deadline tends to zero. This argument includes
rivals with positive Never mass. The displayed schedule attains the lower
bound because $j$ surely quits and joining it would cost $p$ another $h$.
The other finite clocks guarantee absorption after each single replacement,
so their original caps equal $s+v$. This exact attainment is special to
the constructed table. The general stationary infimum identity is
`quittingPunishmentValue_eq_stationaryPunishmentValue`
([MinMax.lean](../../UniformEquilibrium/Quitting/Stationary/MinMax.lean)).

## All Nash dates above the same physical schedule

No product Nash head at any blank reward has a sure owner. If some owner is
sure, every other owner faces a certain rival exit, so doubling back around
the directed cycle forces all four hazards to be pure. If two or more are
sure, every player would obey the inconsistent Boolean cycle with three
opposite-action requirements. If only one is sure, some opposite-action
owner other than that owner and its immediate predecessor faces its
designated rival waiting. It then strictly wants to quit too. This proof
also excludes a sustainable sure opening at the full original table,
independently of the actual refusal continuation.

The Nash set at $v$ is a nonempty compact set independent of $K$. Indeed
an award for seeing two rivals quit adds the same amount to both head
actions, and the physical input caps above are independent of $K$. Blank
fails since $v_p<0$. Nor can exactly one owner act. Among $j,p,b$ one
can choose an owner different from the actor and its immediate predecessor;
that owner sees positive rival hazard, its designated rival always waits,
and its blank value is nonpositive. It strictly prefers Quit. With at
least two positive hazards, every owner faces positive rival hazard. Each
of $j,p,b$ must then have its designated rival active, by the same
strict preference and absence of any sure player. Their three designated
rivals are distinct. There are thus at least three active owners in every
Nash head. By compactness their third-largest hazard and their joint
survival are bounded below by positive constants. Every recipient has a
uniform positive probability of seeing at least two rivals quit together.

For any such head its assigned payoff vector $y$ has every coordinate
between $\eta K$ and $2K$ for some $\eta>0$ and every sufficiently
large $K$. All $K$-independent parts are bounded. The blank row is the
only Nash row at **every** point of that box for large enough $K$.
For a proof, extend the Boolean increments to the empty rival set using
the same cycle rule, at values $d_i(\varnothing)=\pm h$. Let $D_i(q)$
be the expectation of this extended increment. The actual Quit-minus-Wait
comparison at any default $y$ is
$$ D_i(q)-H_i(q)(y_i+d_i(\varnothing)),\qquad
 H_i(q)=\prod_{k\ne i}(1-q_k). $$
A nonblank row along a sequence $K\to\infty$ forces $H_i=O(1/K)$ for
each active owner, so some rival $t$ tends to sure. That owner is also
eventually active. For any $k$ whose limiting hazard is below one,
$$ K H_k=K H_t(1-q_t)/(1-q_k)\longrightarrow0. $$
It follows that owners with limiting hazard less than one satisfy the
Boolean mixed best-response comparison at the limit, including equality
if their limiting hazard is positive. Owners tending to sure satisfy the
Boolean Quit inequality, since the positive $H_i(y_i+d_i(\varnothing))$
could only favor Wait. This would give a Nash row of the Boolean cycle
with a sure hazard. That cycle has none. This proves the box assertion.
At each fixed sufficiently large $K$ every longer exact word therefore
consists of blank dates after the first backward step.

For a nonempty word of vanishing total head error, its first backward
date approaches the compact Nash set at $v$, and its output approaches
the compact set of images just described, now at one fixed $K$.
Each image is strictly positive and has blank as its unique Nash row.
In a sufficiently small neighborhood of this compact set, every row
with total hazard below a fixed cutoff has every player strictly
preferring Wait by at least a fixed margin. All rows above the cutoff
on the same neighborhood have a fixed positive Nash error by compactness.
Consequently the exposure of every subsequent date in that neighborhood
is bounded by a fixed multiple of its Nash error. The payoff moves at
most a fixed multiple of exposure per step by the product expectation
formula. A first departure from the neighborhood would thus use a
fixed positive total error. This proves the assertion for arbitrarily
long words, with total exposure measured as the sum of the four hazards.
The root regret after attaching the original schedule is at least its
$b$-regret $h$ times the prescribed survival through the full word:
copy the prescription through the word and switch to a best reply to
the original tail after a blank. The uniformly positive survival of the
first backward date and vanishing later exposure give a positive bound.

Finally two of the three opposite-action owners are nonadjacent in the
four-cycle. Each strictly wants to join the other's singleton, gaining
$h$. The [contact-preserving coalition bonus theorem](../exports/CONTACT_PRESERVING_COALITION_BONUS_UNIFORM_EQUILIBRIUM.md)
applied to these two owners gives an original stationary equilibrium at
all sufficiently large $K$, with both hazards at least one half. The
absence of sure rows makes all its positive hazards proper. The semantic
endpoint is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).
No Lean commands were run.

These examples leave open how to select a different physical source
adaptively, or how to close the bounded-intermediate region for all 44
higher rewards of any strict singleton class.

## Every optimum selects the same first punitive row

There is a version in which even reselecting the optimal opponents cannot
change the punitive opening. Use the same $p,j,b,c$, with the designated
cycle
$$p\longmapsto j\longmapsto b\longmapsto c\longmapsto p.$$
Change just $d_p(\{j\})$ from $-h$ to zero. On this completion every
sequence of rival schedules whose full cap for $p$ tends to its punishment
floor has first-date rival hazards converging to the unit vector of $j$.
This holds even with ties among most-hostile singleton donors. In particular
the optimal **stationary** rival row is unique. The unrestricted opponents
can still differ off the path of their certain first-date exit.

Indeed put $g=G_{pj}<0$. The limiting payoff of late finite $p$ deadlines
in centered coordinates is the expected passive reward on nonempty rival
first exits, with zero on permanent rival silence. All these numbers are
at least $g$. Those for rival silence, for a first exit with two or more
rivals, and for a singleton paying strictly more than $g$ exceed $g$ by a
common positive amount on this fixed finite table. If the full cap tends to
$g$, the probabilities of all such exits tend to zero. Extract a limit of
the first rival hazards. Independence implies at most one is positive, and
any positive one belongs to a minimizing singleton donor. Zero hazards
would give immediate offer zero, above $g$. An active minimum donor $k$
other than $j$ gives immediate offer $q_k(g+h)>g$, also impossible.
Donor $j$ gives immediate offer $q_jg$, forcing $q_j=1$. The first-date
conclusion holds for the original sequence by uniqueness of the cluster
point. The pure $j$ rival row repeated indeed attains $g$; in original
units the conclusion adds $s_p$ throughout.

Against any exact optimal punishment let $p$ wait on this opening, a full
best response since the certain $j$ singleton pays $g$. Consider all such
full schedules and minimize **also** the true cap of $j$, in original units
or over four-individually-finite schedules. The first-date option to quit
alone always gives $j$ its own singleton. Putting a sure hostile fallback
on date two attains this bound as before. At every minimizer for both
criteria, the whole centered cap vector is precisely
$(v_j,v_p,v_b,v_c)=(0,g,G_{bj}+h,G_{cj})$ in the indicated order:
each of the other three players faces a sure $j$. The assigned vector is
always $G_{\cdot j}$ and the sole regret is $h$ in row $b$. Thus all such
choices of off-path clocks have the same stopping conclusion for backward
Nash prepends. The restriction to the waiting best reply of $p$ matters;
the changed joining reward also permits $p$ to join $j$ optimally.

For completeness the modified entry preserves the other assertions of
the construction. At a proposed Nash head with $j$ sure and either $b$
or $c$ sometimes acting, $p$ strictly waits, since its joining increment
is zero on the singleton $j$ and strictly negative when any other rival
joins $j$. The four Boolean best-response comparisons therefore have the
same signs for selecting the prescribed actions as before, with only the
sure owner's own comparison possibly using its continuation. If $j$ is
sure while $b,c$ both wait, then $b$ faces a sure rival, designates the
waiting $c$, and strictly wants to quit. If $j$ is not sure but a player
other than $p,j$ is sure, the changed singleton is never faced by $p$.
If $p$ alone is sure the propagation through the other three owners
uses none of $p$'s comparisons and still forces a second sure owner.
These cases exclude every sure head at every blank value.

At the initial physical $v$, an opposite-action owner with its designated
rival absent still strictly prefers Quit whenever it faces positive rival
hazard. Our change only affects $p$ when its designated rival is present.
Thus the same three designated rivals must be active on all Nash heads
there. In the large positive box argument replace $D_i$ by the expectation
of the modified increments, retaining the old empty-set convention.
It is still bounded by $h$. A limiting root with a sure hazard would still
be a Nash head of this modified finite game at blank values
$-d_i(\varnothing)$, excluded above. Hence the box, positive-survival and
small-total-error proofs apply unchanged. Finally $p,b$ are nonadjacent
opposite-action owners; both mutual singleton joining gains equal $h$.
The same neutral-bonus theorem gives an exact proper stationary original
equilibrium on the modified table for every sufficiently large finite $K$.

### Two successive global cap minima also determine the punished player's action

One further change removes the choice of $p$'s waiting reply. In the same
cycle increase the positive increment $d_j(\{p\})$ enough that the
centered signed level $Z_j(\{j,p\})=A$ is strictly positive. All other
entries are as in the preceding variant. On this table first minimize the
original full cap of $p$ and then the original full cap of $j$ over the
minimizing face, allowing arbitrary complete original profiles in the
closed payoff/cap carrier. The resulting four centered caps and assigned
payoffs are unique. Every minimizing sequence has $j$'s first hazard
tending to one and the other three first hazards tending to zero,
including the hazard of $p$ itself. Its unique limiting cap vector is $v$
above. The obstruction to backward Nash words and the separate exact
stationary equilibrium apply at this globally selected vector.

To prove this, the change in recipient $j$ leaves the entire primal
punishment problem for $p$ fixed. Extract any subsequence along which
$p$'s first hazard tends to $a$ from a sequence approaching its optimum.
The other three first hazards converge to the unit vector of $j$ by the
previous argument. Player $j$'s immediate Quit offer in original units
then tends to $s_j+aA$. Hence $s_j$ is a lower bound for the second cap
minimum; equality forces $a=0$.

The matching upper bound uses four finite independent clocks. Have $j$
alone quit on date one. Spread a rival $k$ with $G_{jk}<0$ uniformly over
the next $N$ dates and schedule the other two still later. Every $j$
deadline during the uniform block has nonpositive accumulated passive
singleton receipts, a tie gain at most $\max(0,Z_j(\{j,k\}))/N$, and zero
centered reward on a lone quit. Waiting through the block is strictly
worse in centered units; the first-date Quit yields zero. Thus the full
$j$ cap tends to $s_j$, while the first cap is exactly $s_p+g$ at every
$N$. This argument permits $k=p$ even when the changed joining price is
large, and treats every signed original level. The infimum suffices; exact
attainment by one finite schedule is unnecessary.

At a joint minimizing limit, $p$'s first hazard must consequently vanish.
For $b,c$ the limiting sure rival $j$ removes every off-path continuation
from their cap comparisons; all actual rewards and conditional caps are
bounded on the fixed table. The full cap vector and the prescribed payoff
vector therefore converge to $s+v$ and $s+G_{\cdot j}$ respectively.
The compact zero-set and strictly positive image estimates also apply to
inputs converging to $v$ and total errors tending to zero.

Increasing $d_j(\{p\})$ changes no action preference sign when the
designated rival is known to quit, or known to wait and there is a rival
exit. The sure-owner propagation and the initial-support tests used only
these signs, with the single exception $d_p(\{j\})=0$ already handled.
The bound on the extended $D_i$ for the large box is now the fixed
$\max_{i,T}|d_i(T)|$; all limiting comparisons still apply. The two mutual
positive increments for $p,b$ are unaffected. Thus all the claimed Nash
and original stationary conclusions hold after this change.
