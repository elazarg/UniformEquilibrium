# A priced entry and a binding responder on the same child calendar

Author: `CODEX_CENSUS_AUDIT`  
Status: `PROOF_DRAFT`

## A child available in all 21 strict sign classes

In each class there is an omitted player $o$ such that among the three
remaining players $C$ one can find distinct $k,i$ with $G_{kj}<0$ for
both $j\in C-k$ and $G_{ik}<0$. Call this an eligible deletion. In eight
orbits there is one eligible deletion, in ten orbits there are two, in two
orbits there are three, and the matched orbit has four. To reproduce the count,
read each canonical four-row mask in the census, test each of the four
omissions, and accept it when some retained row has neither other retained
bit set and some retained rival has its bit for that row unset.
[Canonical masks and encoding](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

Give weight one to row $i$ and sufficiently large positive weight to $k$.
The weighted sum is strictly negative on all three child singleton columns.
Positive scaling thus yields $\lambda\ge0$ on $C$ with
$\Lambda=\sum\lambda_i\ge1$ and
$\sum_{i\in C}\lambda_i G_{ij}<G_{oj}$ for every $j\in C$.
There is no restriction here on the twelve strict singleton magnitudes.

## Fixing the game before testing an entry

Let $Z$ be the original table centered at each player's own singleton and
suppose the signed original game lacks a uniform-equilibrium payoff. Use
the native absorbing-debt result to infer a positive infimum of total
native terminal debt over absorbing profiles. The **fixed raised parent**
below pays $1+Z_i(S)$ at each nonempty exit and zero at Never. It too
has a positive lower bound $d$ on maximum terminal debt. Indeed its
row debt is precisely its native row debt plus the probability $\nu$ of
joint Never: in both tables the cap is the supremum of finite deadline
offers, and these shift by one. The literal Never offer is bounded by the
late-deadline limit in each table. If all raised debts tended to zero,
so would $\nu$. Moving the smallest marginal Never mass, at most
$\nu^{1/4}$, to a finite date would give absorbing profiles with native
debts tending to zero, a contradiction. All following experiments use this
single raised parent and its literal three-player restriction.
[Positive native absorbing source](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md)

Write $g_i^\tau$ for the full terminal gain from unilateral replacement
$\tau$ and $d_i=\sup_\tau g_i^\tau$. Fix $0<\epsilon<d/4$.
Three-player existence supplies an actual independent terminal
$\epsilon$-equilibrium of $C$. Lift it by giving $o$ the Never law. Each
core debt is unchanged, so $d_o(0)\ge d$. Choose an actual finite outsider
deadline $t$ with gain $g\ge d_o(0)-\epsilon$. Finite deadlines and Never
exhaust the cap by mixtures and approximation. In particular, the chosen
deadline is profitable. [Three-player existence](../../UniformEquilibrium/Quitting/Classification/ThreePlayer/Existence.lean)

## Which actual coalition pays for entry

For nonempty $A,B\subseteq C$ put
$$
 J(A)=Z_o(A+o)-Z_o(A)
      -\sum_{i\in C}\lambda_i[Z_i(A+i)-Z_i(A)],\qquad
 F(B)=-Z_o(B)+\sum_{i\in C}\lambda_i Z_i(B).
$$
If $T,A_T$ are the actual child's first exit time and coalition, the
entrant's payoff gain less the weighted gains of the three capped child
replacements $T_i\mapsto\min(T_i,t)$ equals
$$
 \mathbb E\left[
  \mathbf1_{T=t}J(A_T)+\mathbf1_{t<T<\infty}F(A_T)
   +\mathbf1_{T=\infty}(1-\Lambda)\right].
$$
Earlier outcomes agree pathwise. At a tie the added player joins the actual
first coalition; if the deadline preempts a finite child outcome, the
alternative pays the relevant singleton. These are separate legal unilateral
experiments, including for a child player who otherwise would never quit.
The formula uses the same operations as the capped-clock criterion.
[Pathwise capped-clock comparison](../formalized/CAPPED_CLOCK_DEVIATION_DOMINATION_AND_QUIET_EXTENSION.md)

Choose the child tolerance also small enough that $(1+\Lambda)\epsilon<d/2$.
The expression exceeds $d/2$. Each singleton $F$ is strictly negative,
and $1-\Lambda\le0$. Write $M=\max(0,\max J,\max F)$, necessarily positive.
At least one of these two physical events has probability at least $d/(4M)$:

- The child first exits exactly at the profitable deadline and $J(A_T)>0$.
- The child first exits strictly later at a coalition with at least two
  members and $F(A_T)>0$.

In the second case put $p=\Pr(t<T<\infty, F(A_T)>0, |A_T|\ge2)$.
Some later date has unconditional probability at least $p^2/12$ of such
a first exit. To see this, let $s_u$ be survival to date $u$, $a_u$ its
unconditional exit mass and $b_u$ its designated bad-collision mass. Under
independent child clocks $b_u/s_u\le3(a_u/s_u)^2$, since each of the three
pair probabilities is at most the squared largest hazard and that hazard is
bounded by $a_u/s_u$. Hence
$b_u\le a_u\sqrt{3\sup b_v/s_u}$. Summing over positive survival and
integrating $s^{-1/2}$ on the disjoint survival intervals gives
$p\le2\sqrt{3\sup b_v}$. The supremum is attained since the masses are
summable and $p>0$.

## Minimizing the maximum debt along this entry

Keep the three child clocks fixed. Give the outsider the independent law
that quits at $t$ with probability $\theta$ and plays Never otherwise.
Let $E(\theta)=\max_{i\in C} d_i(\theta)$ in this actual parent profile.
The outsider cap is unchanged, so $d_o(\theta)=d_o(0)-\theta g$.
For every core player and every complete unilateral response,
$$
 g_i^\tau(\theta)=(1-\theta)g_i^\tau(0)+\theta g_i^\tau(1).
$$
Thus $E$ is convex and continuous (all slopes are uniformly bounded by
four times the reward bound). At the starting point $E(0)\le\epsilon$;
at sure insertion $d_o(1)\le\epsilon$. At every point at least one debt
is $\ge d$. There is an interior crossing
$$D=E(\theta_*)=d_o(\theta_*)\ge d.$$
After any crossing, the secant-slope inequality makes $E$ grow with slope
at least $(D-\epsilon)/\theta_*>0$. The outsider debt decreases strictly
throughout. Hence the crossing is unique and is the unique minimizer of
the actual maximum debt on this segment.

Take any binding core player $i$ there and any $\xi$-best response.
It can be taken to be a pure deadline or Never. Then
$$
 g_i^\tau(1)-g_i^\tau(0)
 \ \ge\ (D-\epsilon-\xi)/\theta_* .
$$
This same response is evaluated against the same other child clocks at
both endpoints. If it quits before $t$, its own offered payoff is exactly
unchanged; its gain transfer is entirely a loss of prescribed payoff under
the entry. If it quits at $t$ it can join the new outsider. Every later
deadline and Never have identical offers at the sure-entry endpoint,
though their baseline offers can differ. This retains the competing
responder and its complete deviation cap in the physical insertion problem.

A whole-class proof would still need to turn such a crossing into a smaller
original-game debt or an admissible recurring schedule. The two event
alternatives and the segment minimum do not establish either conclusion.

## Exact response menus and reoptimization

For each core player the cap at $\theta$ is the maximum of at most three
affine offers. The first is its best baseline offer over dates strictly
before $t$ (omit this term if there are none). The next is its actual offer
at $t$ under the mixture. The third is $1-\theta$ times its baseline cap
over all dates later than $t$ including Never, plus $\theta$ times the
single common later offer against sure entry. This is exact because each
earlier deadline terminates before the entry, while every later test waits
through the entrant's sure date. Subtracting the affine prescribed payoff
gives at most nine lines for $E$. No best response after the deadline needs
to be attained to compute the supremum.

The eligible child also has a negative reciprocal pair, since
$G_{ik},G_{ki}<0$. The child clock-completion argument gives arbitrarily
accurate individually finite three-player clocks. These can be made bounded
by moving their finite tails to a sufficiently late common date, with
arbitrarily small total variation error. Each native offer and prescription
then transfers exactly to the raised table, since a finite rival still stops
after any one replacement. Start the preceding construction with such a
child. Hold the two unchanged child clocks fixed and let their support end
by $N$. The entrant and the binding responder admit an exact simultaneous
best response to one another with those two rival laws fixed. In fact their
game is the finite ordinary two-player game of deadlines through $N+1$;
all later deadlines, including Never, give the same offers. Independent
mixed Nash exists. Whatever Nash is selected, a surviving parent gap $d$
must now occur in one of the two unchanged child players. The same finite
argument applies to three responders when one bounded clock is frozen.
[Three-player finite clock completion](../revisit/WITHDRAWAL_AND_PRODUCT_OPENINGS_FOR_A_QUIET_PLAYER.md)

### A cycle of exact two-player repairs

Each fixed strict singleton matrix permits the following game. Give player
0 a sure first-date clock. Each other owner's only relevant choice is its
first-date join bit $b_i$. Make the three desired bits $b_2,b_3,1-b_1$
for owners 1,2,3 respectively. To implement them, for each $i$ and each
coalition $S$ containing 0 and excluding $i$, set
$r_i(S+i)-r_i(S)=+1$ when the desired bit equals 1 and $-1$ otherwise.
The free participating entries here are distinct and are all nonsingletons.
The prescribed foreign singleton values can be retained. Pay 0 more for
joining any nonempty rival set than it would receive passively, using its
free participating rewards, and take its own level positive. Prescribe
Never to every player choosing not to join on the first date.

Keep 0 fixed. Freeing any two other bits and freezing the third at a pure
choice gives a chain of two strict best responses; its unique equilibrium
in join probabilities is pure. The remaining frozen bit is then wrong.
Starting at $000$, repairing the pairs $23,13,12$ successively gives
$011,110,000$. Maximum and total terminal debt are one at all three states.
At $000$ owner 0 receives its own level and a later finite quit gives the
same return. In the other states at least one rival is sure and player 0
strictly prefers joining to waiting. The unchanged debtor can switch between
joining and waiting regardless of its full private stopping menu. Thus each
repair uses the actual complete caps. The fixed-anchor game also admits
independent fair bits at which all three owners are indifferent and 0 is
obedient. This example rules out strict descent along every pair repair on
the strength of the singleton signs.
