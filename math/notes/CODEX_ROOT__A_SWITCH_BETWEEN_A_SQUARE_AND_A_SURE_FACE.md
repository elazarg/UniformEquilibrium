# A switch between a square and a sure face

In 15,744 previously residual strict joining words per hard singleton class, a comparison of two thresholds selects either a square with two mixers or an equilibrium of a full three-rival face. On some completions in each of these words every sure opening with at most two proper mixers fails. The three-rival response therefore uses three proper mixers in the construction on such a table. This is an ordinary mathematical proof at the original signed rewards.

## The reward signs

Call the players $h,A,B,C$. Both prospective volunteers $h,A$ use their physical Quit action when sure. Choose a base physical action independently for each of $B,C$. Write $E$ for the subset of $\{B,C\}$ quitting when both are at base, and $E'=E\mathbin\triangle\{C\}$ when only $C$ flips. Let $d_i(S)=r_i(S+i)-r_i(S)$ for nonempty rival coalition $S$. Use the bookkeeping value $d_i(\varnothing)=0$ solely for a designated sure owner's possible refusal. Assume the following strict signs, with that zero convention when a slot is physically empty.

1. Player $h$ loses by joining $A+E$ and gains by joining every other nonempty rival coalition.
2. When $A$ quits, player $B$ strictly prefers its base action for all four pure choices of $h,C$. When $A$ quits and $B$ is at base, $C$ strictly prefers its alternative action if $h$ waits and its base action if $h$ quits.
3. Player $A$ gains by joining $E$ and $E'$ whenever nonempty. When $h$ quits, $A$ gains by joining precisely at $h+E'$ and loses at the other three $B,C$ corners.

At a possible sole sure quitter assume a hostile rival pays it no more than its own singleton, as holds at all hard singleton matrices. There is then a uniform-equilibrium payoff for any reward magnitudes with these signs, with no restriction on signed own levels.

## The two thresholds

Define the positive numbers
$$
 R=\frac{-d_h(A+E)}{d_h(A+E')},\qquad
 U=\frac{-d_A(h+E)}{d_A(h+E')}.
$$
Both are odds of $C$ taking its alternative rather than its base action. The denominators in these ratios are physical positive edges, including when $E$ or $E'$ itself is empty.

If $R\ge U$, let $A$ quit surely and $B$ stay at base. Give $C$ alternative odds $R$, making $h$ indifferent. Independently choose proper quitting odds $s$ for $h$ to make $C$ indifferent; the stipulated strict reversal makes $s$ positive and finite. Player $B$ prefers its base action pointwise. After multiplication by the positive denominator $(1+s)(1+R)$, the sure owner's expected joining advantage is
$$
 d_A(E)+R d_A(E')+s\big[d_A(h+E)+R d_A(h+E')\big]>0.
$$
The bracket is nonnegative, and the other two terms are nonnegative with at least one strictly positive since $E,E'$ differ by $C$. If $B$'s base action is Quit there are already two sure quitters. If its base action is Wait, the term with $C$ physically waiting and $h$ waiting compares with a physical blank and uses the zero convention.

If $R\le U$, let $h$ quit surely. Have the other three players choose any Nash equilibrium of their finite action game against sure $h$. Put $b=\Pr(B\text{ takes its base action})$ and $z=\Pr(C\text{ takes its alternative action})$. When $A$ quits with positive probability, its expected joining increment is nonnegative. Conditional on $B$ taking its alternative action, both of $A$'s possible increments are strictly negative. Consequently $b>0$ and
$$
 (1-z)d_A(h+E)+z d_A(h+E')\ge0 .
$$
This implies $z\ge U/(1+U)\ge R/(1+R)$, including $z=1$. On the event that $A$ quits and $B$ takes its base action, independence therefore gives $h$ nonnegative expected joining advantage across the two $C$ outcomes. Outside that event every nonempty comparison for $h$ is positive. If instead $A$ waits surely, the adverse corner never occurs. Thus $h$ is willing to quit up to the sole-refusal error in either case. This step needs no restriction on how many rivals mix and no indifference assumption on a pure rival. The two branches agree in sufficiency at equality.

With a sole sure quitter $i$, after a blank let a hostile rival quit uniformly on the next $N$ dates while all other rivals wait. In that continuation any of $i$'s deadlines gives at most $r_i(i)+|r_i(ib)-r_i(i)|/N$ against hostile rival $b$: tying has probability at most $1/N$ and all other outcomes pay at most the own singleton. Never also faces a finite hostile clock. Thus the bookkeeping zero is valid with error tending to zero even if the chosen product has several positive-probability rival outcomes. The opening is the same for all $N$, so take its original expected payoff as the fixed target. Every replacement absorbs within $N+1$ dates, making the horizon-$n$ discrepancy from terminal rewards at most $2M(N+1)/n$ for a bound $M$ on absolute receipts. The opening comparisons and these two estimates give the stated original uniform equilibrium. [Prior hostile-clock argument](ASTRA_DIRECT_ORIGINAL_RETURN__A_SURE_OPENING_FROM_DIRECTED_SQUARES_WITH_A_COMMON_EDGE.md)

## Counting whole words

With $h=3,A=0,B=1,C=2$ and both base actions Wait, word 29816234 in ledger bit order satisfies these signs. In its sure-$A$ branch players 2 and 3 mix and 1 waits. In its sure-$h$ branch $A$ can quit only if player 2's quitting probability is at least $U/(1+U)$, unless $A$ waits surely. Thus the negative joining edge at singleton 0 cannot upset this opening when $R\le U$.

Enumerate all 24 labelings and all four pairs of physical base actions. The 96 placements contain 73,728 distinct words, with no word occurring twice. Removing the earlier sink, closed-face, star and tree words removes 64,512 and leaves 9,216 newly certified strict words. The full residual per W column falls from 55,550,032 to 55,540,816. None of the new words meets the terminal singleton/pair hexagon or either all-sure obstruction screen. The exhaustive two-mixer result applies on the previous residual and gives the necessity of a third proper mixer for a sure opening on some completion of each new word. The argument here establishes existence for all magnitudes by considering both possible owners. It does not assert that one designated owner works for an entire word. Run `python3 math/experiments/FIN4_RETURN_TO_A_SURE_FACE_CENSUS.py`. [Exact count](../experiments/FIN4_RETURN_TO_A_SURE_FACE_CENSUS.py) · [Earlier residual and two-mixer exclusion](CODEX_ROOT__TWO_MIXERS_CANNOT_CLOSE_ANOTHER_RESIDUAL_WORD.md) · [Joining ledger](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md)

## Several adverse corners on the same sure face

The same argument works for several disjoint pairs of corners. Fix $h$, and for each nonempty adverse rival coalition $T$ choose $A\in T$, a different changing rival $C$, and the remaining rival $B$. Use the physical $B,C$ actions in $T$ as base. Require $T'=T\mathbin\triangle\{C\}$ to have positive $h$ increment, with all such targets distinct. Require sign conditions 2 and 3 above separately for each choice, using its own players, base and threshold values $R_T,U_T$. These choices can be read off the finite word before inspecting magnitudes.

If some $R_T\ge U_T$, its alternative square gives a sure opening as before. This square's tests for $h$ depend only on $T,T'$, so signs at other adverse corners are irrelevant. Otherwise choose one three-rival Nash equilibrium on the sure-$h$ face. For each $T$, if its $A$ has zero quitting probability then both paired corners have zero mass. If $A$ acts, its unconditional best-response test forces $z\ge U_T/(1+U_T)$ as above. The total expected $h$ advantage over $T,T'$ is nonnegative, even if $B$'s base event has zero probability. Distinct adverse sources and distinct favorable targets make all these two-corner contributions disjoint. The physically empty corner still has bookkeeping value zero. Summation proves the required sure-owner comparison.

For word 35953849 take $h=3$, changing player $C=1$, and other players 0 and 2. The negative $h$ increments occur at singleton 0 and pair 12. At the singleton choose volunteer 0 and target 01. At pair 12 choose volunteer 2 and target singleton 2. In the first comparison $C$'s base action is Wait; in the second it is Quit. Player 0's active comparison on the sure face gives a lower bound on $C$'s quitting odds, and player 2's gives an upper bound. No comparison between those bounds is assumed. If both owners act, the same chosen rival product satisfies both. Otherwise the inactive owner's adverse event has zero mass.

The count for one adverse corner is unchanged. With two adverse corners, 48 compatible collections of required signs yield 384 distinct words, of which 192 are new after all earlier tests including the 9,216 above. No consistent collection exists for three adverse corners under the stated disjoint-target conditions; there cannot be four disjoint pairs of nonempty corners among seven. Combining the new regions gives 9,408 words beyond the tree census and leaves 55,540,624. Both new sets are disjoint from the 783,018-word union with an all-sure obstruction. Reproduce with `python3 math/experiments/FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS.py`. [Several-corner enumeration](../experiments/FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS.py) · [Independent strategic review](../feedback/CODEX_ROOT__A_SWITCH_BETWEEN_A_SQUARE_AND_A_SURE_FACE__BY_HEXAGON_INDEPENDENT.md)

## The fixed action of A may be Wait

In each corner comparison allow the physical base action of $A$ to be Wait provided the physical base action of $B$ is Quit. Keep $A$ at that base in the alternative square. Write $D_A$ for the gain from taking the base action instead of its opposite. Thus $D_A=d_A$ for Quit and $D_A=-d_A$ for Wait. Impose the previous conditions on $D_A$ and use it for both terms in $U_T$. The switches of $C$ and the base preferences of $B$ are evaluated with $A$ at its prescribed action. The requirement that either $A$ or $B$ physically quits ensures both $T$ and its target are nonempty.

If $R_T\ge U_T$, the same product on the alternative square makes $h,C$ indifferent. The displayed owner inequality with $D_A$ proves obedience by $A$ to its prescribed action. In the newly allowed case this player waits against sure $B$, so all four terms of that comparison are physical nonblank comparisons. The sure player $B$ prefers Quit on each nonblank comparison. When $A,C,h$ all physically wait, give $B$ the hostile-clock continuation after refusal, as in the original proof. This contributes a zero comparison up to the vanishing clock error. In the other branch, positive probability for $A$'s prescribed action entails nonnegative expected $D_A$ against sure $h$, whether that action is Wait or Quit. The same bound on $C$'s alternative probability follows. Zero probability for the prescribed action eliminates both paired corners. Summing disjoint pairs proves the original mean comparison for $h$. Select one of these products per table for all clock accuracies.

The cumulative checker first reproduces the two earlier increments 9,216 and 192 with $A$ required to quit. Allowing $A$ to wait increases the one-corner event count to 144 with 122,112 distinct words, adding 6,144 after all preceding tests. Two-corner events increase to 96 with 768 distinct words, adding a further 192. There are no three-corner events. Thus the full criterion adds 15,744 to the pre-switch census, leaving 55,534,288 words per hard column. The checker verifies zero overlap of these additions with either all-sure obstruction screen. [Cumulative census](../experiments/FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS.py)

## Comparison with the two-volunteer response tests

In ledger bit order choose word 127694822 and positive edge magnitudes
`1,1,3,3,4,3,2,4,1,5,3,4,4,1,4,2,1,3,1,1,4,3,5,1,2,2,2,2`.
These differences can be realized at any fixed hard singleton table by choosing the passive nonsingleton rewards arbitrarily and assigning each joining reward by addition. The word satisfies the original one-adverse sign event with locked mask 229768678 and required value 93353446. The following table uses physical player bits 1,2,4,8. At each row the other three players best respond to the designated sure owner. Its last column is the owner's expected Quit-minus-Wait increment.

| Owner | Opening probabilities in bit order | Owner increment |
|---|---|---:|
| 1 | $(1,2/3,1,2/3)$ | $-1/9$ |
| 2 | $(0,1,0,1)$ | $-3$ |
| 2 | $(1,1,1,0)$ | $-4$ |
| 4 | $(0,1,1,1)$ | $-5$ |
| 4 | $(2/3,1,1,1/3)$ | $-1/3$ |

For each volunteer pair choose a row in which one mate is the displayed owner and the other takes Wait with positive probability. Respectively, pairs $(1,2),(1,4),(1,8),(2,4),(2,8),(4,8)$ use rows 2, 5, 1, 2, 3, 5. The two outsiders are best responding there. A waiting mate satisfies the endpoint hypothesis and a properly mixing mate the tie hypothesis. The required owner guard fails strictly. Thus none of the six pairs passes both actual-response arm tests. Every row has an additional sure rival, so replacing the blank punishment by a lower cap cannot restore these failed comparisons. [Two-volunteer tests](ASTRA_CORE_VOLUNTEERS__CHOOSING_THE_SURE_PLAYER_AFTER_TWO_OUTSIDERS_RESPOND.md)

The integrated sure-root payoff theorem can consume this construction's selected product and coordinate bounds. A formal raw producer would still need to derive the alternative square and the mean insertion inequality from the physical sign tests above. The project-wide comparison with all applicable existential producers and previously accepted existence packets remains open for export purposes.
