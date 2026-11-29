# Choosing a sure quitter after the two outsiders respond

At every W14 singleton matrix, a condition on only two recipient rows gives a uniform
equilibrium for all choices of the other two rows. It can select different sure quitters
on different completions of the same two rows. This is an ordinary mathematical proof
awaiting independent review. The original class with all higher rewards arbitrary remains
open.

For W14 one can take $A,B$ to be the mutually hostile pair whose singleton exits both
outsiders value above their own solo exits. More generally, each candidate sure quitter
only needs some hostile rival. In every strict census class this allows all six pairs.
Put $O=\{C,D\}$ for the complement of the chosen pair and center each nonempty
outcome at that recipient's own singleton payoff. For a nonempty rival set $R$ let
$d_i(R)=r_i(R\cup\{i\})-r_i(R)$. At independent outsider hazards $z=(z_C,z_D)$ let $E$
be the random subset of outsiders that quit on that date. For $i=A,B$ and its mate $j$, put
$$
 L_i(z)=\sum_{\varnothing\ne T\subseteq O}\Pr(E=T)d_i(T),\qquad
 U_i(z)=\mathbb E[d_i(\{j\}\cup E)].
$$

Suppose that throughout the closed outsider square
$$
 \max(U_A(z),U_B(z))\ge0,\qquad
 U_B(z)\le0\ \Longrightarrow\ L_A(z)\ge0,\qquad
 U_A(z)\le0\ \Longrightarrow\ L_B(z)\ge0.
$$
Then one of $A,B$ can quit surely on the first date of terminal profiles whose full regrets
tend to zero. The entire first-date product and its assigned original payoff can be held
fixed. The selected sure quitter may depend on the outsiders' payoffs.

## A continuous fixed-point problem with a sure quitter on both sides

Use a coordinate $t\in[-1,1]$ and set
$$
 q_A=1-\max(t,0),\qquad q_B=1+\min(t,0).
$$
The outsiders' projected updates add their true one-date Quit-minus-Wait payoff differences
to their respective probabilities and clip to $[0,1]$. These differences are polynomials
in the rivals' hazards. One core player is always sure, so there is no missing continuation
in either outsider's comparison. A fixed point of those two updates makes both outsiders
best respond even against every alternative stopping date.

Fix $0<e<1$. For $t\le-e$ update $t$ by adding $U_B(z)+e$ and clipping to $[-1,1]$.
For $t\ge e$ add $-U_A(z)-e$ before clipping. On $[-e,e]$ interpolate the two increments
linearly in $t$. All three updates together are a continuous self-map of the rectangular
box. Take a Brouwer fixed point and then a convergent subsequence as $e\downarrow0$.

If the fixed points lie at $t=-1$, then $U_B\le-e$, confirming $B$'s waiting action.
The sure player $A$ has $L_A\ge0$. If $-1<t\le-e$, then $U_B=-e$, which gives both
$U_A\ge0$ and $L_A\ge0$. At the limit $B$ is indifferent, and $A$'s quitting increment
at a zero continuation cap is $(1-q_B)L_A+q_BU_A\ge0$. The same arguments at $t=1$ and
$e\le t<1$ exchange $A,B$.

For fixed points with $-e<t<e$, both interpolation weights are positive. The fixed-point
equality makes $U_A+e$ and $U_B+e$ have the same sign, or both vanish. The maximum
hypothesis excludes two negative shifts. Thus both unshifted values are at least $-e$.
Both core players are sure in the limit and both prefer their prescribed action weakly.
Continuity preserves both outsider best-response tests in every case.

If just $i$ is sure, a refusal followed by a first-date blank reaches a history invisible
to the other three players' unilateral tests. There let a hostile rival quit at a uniform
private date in a block of $N$ dates while its other two rivals wait. Against any deadline of $i$
the centered return is nonpositive on earlier rival exits, zero when $i$ quits alone, and
bounded in absolute value by the centered reward bound $M$ on the tie of probability at
most $1/N$. Never receives the negative hostile comparison. Rival absorption is certain,
so these bounds apply after restoring arbitrary original own levels. The resulting full
regret of $i$ is at most $M/N$. When both core players are sure, every unilateral tester
already faces certain first-date absorption. These direct comparisons cover all behavioral
replacements by pure-deadline extremality. The terminal selection theorem supplies the
uniform payoff, and here the first-date assigned original payoff is fixed across $N$.
The declarations inspected were `sSup_range_quittingTerminalPayoff_update_eq_pureTime`
([BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean))
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).

## An open set on every W14 singleton matrix

Fix all singleton rewards and all passive higher rewards arbitrarily. In both core rows
give every nonempty outsider-only rival set joining difference one. For $T\subseteq O$
write $h_T=2\mathbf1_{C\in T}-1$ and set
$$
 d_A(\{B\}\cup T)=h_T,\qquad d_B(\{A\}\cup T)=1/4-h_T.
$$
Both outsider rows remain unrestricted. Here $U_A=2z_C-1$ and $U_B=1/4-U_A$,
so their maximum is at least $1/8$. The strict positivity of the six outsider-only
increments and the strict maximum bound persist under small perturbations of either core
row. Pair hostility is also strict. The resulting open region allows either volunteer to
be needed. If $C$ strictly waits whenever $A$ is sure, then $A$ sure would force $B$ sure
because $U_B(0,z_D)=5/4$. Player $A$ would prefer to withdraw since $U_A(0,z_D)=-1$.
Alternatively let $C$ strictly quit whenever $B$ is sure. Now $B$ sure would force $A$ sure
because $U_A(1,z_D)=1$, and $B$ would withdraw since $U_B(1,z_D)=-3/4$. These two
choices of $C$'s joining differences preserve every one of its singleton rewards.

A product of outside actions at which both $U$'s are strictly negative leaves a different
problem. Even with both $L$'s positive, both core owners can then be indifferent at proper
probabilities. A blank is on path there, so the two separately available withdrawal
punishments no longer justify the continuation. The outstanding construction needs an
actual continuation whose payoffs support that proper pair and whose full response caps
cover the four possible deviators.

## A positive test using the actual two-outsider game

The following test can apply even if both $U$'s are negative somewhere on the square.
For $i=A,B$ and mate $j$, let $Z_i(b)$ be the equilibria of the two outsiders on the date
when $i$ quits surely and $j$ uses probability $b$. It is the equilibrium set of an
ordinary two-player, two-action game on the actual rewards. Require the following on both
arms.

* At $z\in Z_i(0)$ with $U_j(z)\le0$, require $L_i(z)\ge0$.
* At $z\in Z_i(b)$ with $U_j(z)=0$, for $0\le b\le1$, require
  $(1-b)L_i(z)+bU_i(z)\ge0$.

All these are finite real-algebraic tests. Suppose the common two-outsider game when
both $A,B$ are sure is nondegenerate, meaning each equilibrium is a strict pure pair or
an interior pair with nonzero slopes in both indifferences. If it has exactly one
equilibrium, one of the original core players can be prescribed sure. The same positive
conclusion holds for a three-equilibrium game except possibly when the two strict pure
equilibria have opposite strict sign pairs $(+, -)$ and $(-,+)$ for $(U_A,U_B)$ and the
unique interior equilibrium has strict sign pair $(-,-)$.

Indeed a reached arm tie supplies an equilibrium with $i$ sure by the same refusal
calculation as above. If neither sure construction works, no outsider equilibrium on the
$i$ arm has $U_j=0$. At $b=0$ they must all have $U_j>0$, by the first arm hypothesis.
Use a slightly enlarged open square in $\mathbb R^2$ and the continuous projected
two-outsider update, clipping the input coordinates before evaluating the payoff
differences. Its range stays in the original square. The degree of identity minus the
update on the enlarged square is one by homotopy to a constant interior map. On the
open part $U_j>0$ use the same clipped evaluation for $U_j$. There are no fixed points
on its boundary throughout $b\in[0,1]$. Its degree at $b=0$ equals one by excision,
hence also at $b=1$ by homotopy invariance.

At their common endpoint, both $U$'s are nonzero at every outsider equilibrium under the
failure assumption, and none has both positive. The index sums on the two disjoint sets
$U_A>0$ and $U_B>0$ each equal one. The index sum on the equilibria with $U_A,U_B<0$
therefore equals minus one. Each strict pure equilibrium has index one by local
constancy of the projected update. An interior equilibrium has index minus the sign of
the product of the two slopes in the outsiders' payoff comparisons against the mate's
hazard, by the two-dimensional determinant. At most one interior equilibrium exists
in a nondegenerate two-by-two game. A negative index forces two slopes of the same sign
and the two strict pure equilibria. Each of the two disjoint positive sets must then
contain one of those pure equilibria. This proves the stated positive test and identifies
the actual mixed outsider hazards in its surviving case. No regularity along either arm
away from their common endpoint was used.

## Three pairs in one original table

Choose any three owners $A,B,C$ who each have a hostile rival. For each of their three
unordered pairs suppose the two actual-response arm hypotheses in the preceding section
hold in both orientations. Then the original game has a uniform payoff with a sure
first-date quitter, including when the common games are degenerate.
This test permits any signs of the two volunteer increments at any outside product,
including simultaneous strict negativity.

First take the common games to be nondegenerate. Suppose none of the sure openings works.
For each chosen pair the outside game has two
strict pure equilibria. Thus its two players have grand-coalition participation increments
of the same sign. If its pure equilibria are both-quit and both-wait, both strictly prefer
participation at the grand coalition. If its pure equilibria are the two opposite actions,
both strictly prefer withdrawal there. The three outside pairs are $CD,BD,AD$, where $D$
is the fourth owner. These three equalities of signs give one strict sign for all four
grand participation increments. A common positive sign solves the game by prescribing all
four to quit. Hence the common sign is negative, and each of the three outside games has
the two opposite-action pure equilibria.

For the pair $AB$ take the pure outsider equilibrium with $C$ quitting and $D$ waiting.
The preceding index argument says $d_A(BC)$ and $d_B(AC)$ have opposite strict signs.
For the pair $AC$ take $B$ quitting and $D$ waiting, and for $BC$ take $A$ quitting and
$D$ waiting. These are the very same triple in the original table. They imply respectively
that $d_A(BC)$ and $d_C(AB)$ are opposite and that $d_B(AC)$ and $d_C(AB)$ are opposite.
Three real numbers cannot have pairwise opposite strict signs.

For arbitrary original rewards, perturb the higher rewards to make all three common
outside games nondegenerate. It suffices to avoid the finitely many zero differences
between an outsider's two actions against each pure action of its outside mate. All
these differences use a nonempty coalition containing both volunteers, so generic
perturbations of higher rewards suffice. On the six perturbed arms the greatest negative
part of the refusal guards on the specified endpoints and ties tends to zero. Otherwise
compactness supplies a convergent subsequence of the probabilities and of $b$, with the
arm and type of test fixed. The limit is an actual original outside equilibrium and the
same mate comparison holds there, contrary to the original guard. Define the greatest
negative part to be zero if there is no such contact.

For each perturbed table, any of these contacts supplies a profile with all rivals
obedient and at most this vanishing refusal plus the diffuse punishment error. If none
occurs and there is no jointly willing sure pair or grand equilibrium, the preceding
index argument and triple contradiction apply verbatim. Choose a supplied row in each
game and pass to a subsequence with one constant sure label and convergent first-date
hazards. The pure comparisons for all its rivals and the sure player's comparison at
the zero cap pass to the original table. Use the original hostile donor in a growing
finite punishment block. This proves the conclusion without regularity assumptions.

The arm tests still involve the full rewards. When the first one fails, two true outside
responses and a waiting mate leave the proposed sure player a profitable refusal at the
zero cap. When the second one fails, the mate is indifferent at the tested hazard and the
same sure-player comparison fails. A strictly negative attainable punishment cap can
repair some such tests by replacing $L_i(z)$ with $L_i(z)-\Pr(E=\varnothing)\chi_i$,
where $\chi_i\le0$ is a cap attainable to arbitrary accuracy against finite rival clocks.
