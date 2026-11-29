# Fixed pair hazards against two unrestricted recipient rows

Fix the original payoff rows of two players $i,j$ in a four-player quitting
game and fix proper stationary quitting probabilities $x_i,x_j\in(0,1)$.
The other two players are $h,k$. Keep all singleton rewards fixed, including
those in rows $h,k$. The following conditions are equivalent.

1. For every completion of the higher rewards in rows $h,k$, there is an
   ordinary uniform-equilibrium payoff with profiles using these same two
   fixed hazards at every live date. The other two clocks may vary with the
   requested accuracy and use arbitrary date-dependent hazards.
2. For every such completion there is an exact stationary terminal equilibrium
   with these two fixed hazards. Each controlled player's prescribed payoff
   equals the reward it receives when its mate quits alone.
3. In each controlled row the following seven equalities hold. In row $i$,
   write $x=x_j$, $G=r_i(\{j\})-r_i(\{i\})$ and
   $Z(S)=r_i(S)-r_i(\{i\})$ at nonempty exits. Then

   $$
   xZ(ij)=G,\qquad
   (1-x)Z(D)+xZ(Dj)=G,\qquad
   (1-x)Z(iD)+xZ(ijD)=G
   \quad(\varnothing\ne D\subseteq\{h,k\}).                 \tag{1}
   $$

   The middle and right identities are required for all three such $D$.
   In row $j$, interchange $i,j$ and put $x=x_i$. Concatenated letters
   denote a union of players.

When the original two-player child is strictly mixed, so that the two first
equations already hold, six specified higher receipts per controlled row
can realize the remaining identities. At an unedited table, (1) is a direct
necessary and sufficient test for this guarantee over the two free rows.
All thirty entries of these two rows can in fact be varied on the sufficient
side. The result applies to every strict singleton matrix and arbitrary
original signed own levels. It does not ensure unrestricted equilibrium at
every table outside this fixed-hazard construction.

## Indifference against arbitrary outsider play

At a live date, conditional on a particular subset $D$ of the two outsiders
quitting, the mate quits independently with probability $x$. When $D$ is
nonempty the game absorbs on that date. The middle and right equations
then say that either of the player's actions pays $G$ in native units in
conditional expectation. When $D$ is empty, quitting gives $xZ(ij)=G$.
Waiting gets $G$ on a solo mate exit, and otherwise the game continues.
Taking $G$ as continuation value therefore makes the conditional expectation
again $G$. Iteration shows that against any two outsider clocks, each
possible replacement by the controlled player gives precisely $G$ in native
units. The error from truncating this iteration after $n$ stages is bounded
by a constant times $(1-x)^n$, since the mate is always active. Thus the
original expected terminal payoff under every replacement is $r_i(\{j\})$.

For the remaining two players, fix the mates' clocks and choose stationary
best responses simultaneously. For each free owner write $P$ for its
unconditional passive contribution on rival exits, $H$ for rival blank
probability and $Q$ for its immediate Quit offer, using original receipts.
Positive mate hazards imply $H<1$. Against stationary rivals the cap over
all deadlines is $\max(Q,P/(1-H))$ by the geometric-series formula, and
all mixed clocks average pure deadlines. Updating each free hazard by
subtracting $P-(1-H)Q$ and projecting on $[0,1]$ gives a continuous map
of the unit square. Its Brouwer fixed point satisfies both best-response
inequalities with equality at proper actions. This proves assertion 2 from
assertion 3. A geometric tail persists on deleting any one clock, so its
terminal payoff is also a uniform-equilibrium payoff for signed stage
averages, proving assertion 1. [Terminal equivalence](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

## Forcing two mixed outsider actions without assuming stationarity

Fix any target outsider probabilities $t_h,t_k\in(0,1)$ and identify Quit
with action $1$. Calibrate a completion of the two free rows such that, at
every live date, conditional on pure outsider actions $(a,b)$, the expected
current terminal reward contribution to $h,k$ is respectively

$$
                    (a-t_h)(b-t_k),\qquad -(a-t_h)(b-t_k).          \tag{2}
$$

A blank contributes zero here. Given the outside set $D$ of quitters, the
probability that both controlled players quit is $x_i x_j>0$, independently
of $D$. Altering the two outside receipts at $ijD$ therefore sets both
conditional contributions to the desired values, regardless of all other
entries. The four choices of $D$ use different coalitions and no singleton.
Thus these eight higher receipts alone suffice for the test, with every
other entry of the free rows prescribed in advance. The algebra uses
original receipts, so any joint-Never convention at negative own levels
is harmless here by certain eventual mate absorption.

Under the two fixed mate clocks the two outside expected terminal payoffs
sum to zero for every pair of behavioral outsider laws. At every live
date (2) has zero sum conditionally, and geometric mate absorption
justifies the sum over dates. If either outsider uses its own fixed target
mix at every date, both expected payoffs are exactly zero against any
opposing clock. Let a sequence of approximate uniform equilibria for this
completion have errors tending to zero, with the two fixed mate clocks.
Taking the horizon to infinity on each profile and each unilateral
deviation gives terminal regrets bounded by the same errors, up to the
factor two if the uniform definition compares both quantities to a fixed
target. This follows by bounded convergence, or the uniform geometric
tail after deleting any owner. Write $\epsilon$ for the resulting maximum
terminal regret bound. Each outsider's assigned payoff lies in
$[-\epsilon,\epsilon]$. Against either prescribed outsider clock, the
opposing outsider can gain at most $2\epsilon$ above zero.

Write $p_h(m),p_k(m)$ for the actual hazards at the unique live history
of date $m$, indexed from zero. For fixed $m$, the opposing outsider $k$
can mix at $t_k$ on all dates except $m$, and there exploit the actual
$p_h(m)$ by choosing one pure action. Its total payoff is at least

$$
  [(1-x_i)(1-x_j)(1-t_k)]^m
  \prod_{\ell<m}(1-p_h(\ell))\,
  \min(t_k,1-t_k)\,|p_h(m)-t_h|.                                   \tag{3}
$$

All other dates contribute zero in expectation by (2). At $m=0$ the reach
factor is one, so $p_h(0)\to t_h$. By induction at every fixed $m$ that
factor has a positive limit, forcing $p_h(m)\to t_h$ by the $2\epsilon$
bound. Interchanging the outsiders gives $p_k(m)\to t_k$ too. This step
allows fully nonstationary clocks in the assumed equilibria.

For either controlled player $i$, its mate bounds the tail even after
replacing $i$'s whole clock. Therefore its assigned payoff, immediate Quit
offer and Never offer converge to those at stationary outsider
probabilities $(t_h,t_k)$. For this statement truncate the expectations
at a fixed date, use the finite coordinate convergence just proved, then
let the truncation tend to infinity using the geometric mate tail. At the
stationary limit $i$'s hazard is proper. Its payoff is a strict convex
combination of the two endpoint offers since its own hazard is in $(0,1)$
and a rival quits with positive probability. Vanishing regret forces the
two offers to agree. The same argument applies to the other controlled
player. As $(t_h,t_k)$ was arbitrary, both stationary indifferences hold
on the entire interior outsider square, hence on its closure by continuity.

## Reading the six affine constraints from the entire square

Use native receipts and fix a controlled row with mate hazard $x$.
Let $w_D$ be the product probability that precisely the outsider set $D$
quits on the current date. Let $P_D,Q_D$ be its conditional passive
contribution and forced-Quit offer after averaging the mate action, with
a blank counted as zero in $P_D$. Their averages are $P,Q$. The rival
blank probability is $H=(1-x)w_\varnothing$. At $D=\varnothing$,
$P_\varnothing=xG$ and $Q_\varnothing=xZ(ij)$.
The stationary indifference $P-(1-H)Q=0$ at the all-quiet outside corner
forces $Q_\varnothing=G$ since $x>0$. At each nonempty pure corner the
same equality gives $P_D=Q_D$. Consequently throughout the square,

$$
          P-(1-H)Q=(1-x)w_\varnothing(Q-G).
$$

Every interior point has $w_\varnothing>0$ and $x<1$. Thus $Q=G$
throughout the interior and extends to each corner, giving $Q_D=G$ at
all four corners. The nonempty corners already satisfy $P_D=Q_D$. These
are exactly (1), completing necessity.

For a proper two-player child, keep its two participating mate-pair
receipts. For each controlled $i$ and nonempty $D$ choose its one passive
entry at $Dj$ and one participating entry at $ijD$, each with coefficient
$x>0$. Solving the two equations independently realizes them over every
choice of the other original rewards. The six pairs of coefficients in
one controlled row use disjoint sets of receipts. Hence when all six
equalities on that row fail, keeping the child while changing individual
coordinates requires at least six edits in that row for this same frozen
pair guarantee. Both rows may simultaneously have all six failures.
The interval construction varies the mates' prescribed hazards with the
free rows and preserves all passive rewards. Here the hazards and the two
assigned payoffs are fixed even against arbitrary outsider laws.
[Variable interior mate hazards](ASTRA_ORDERED_DEBT__TWO_ARBITRARY_RECIPIENTS_AT_INTERIOR_MATE_HAZARDS.md)
