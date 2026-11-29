# A toxic singleton default leaves a fixed survival probability at every deadline

Ordinary mathematical result, pending independent review. In strict class $(2,4,3,1)$ there is a single table for which every exact Nash equilibrium of every finite game with default equal to its fourth singleton has the same positive residual survival. The true option to act at the cutoff has a fixed positive price in three rows. The example excludes the standard exact finite-deadline producer, including arbitrary selections of equilibria and unrestricted off-path continuations within each deadline. The same game has an explicit fully mixed stationary equilibrium. Uniform-equilibrium existence for the entire class remains open.

## The original rewards

Players are $0,1,2,3$. Write $C=\{0,1,2\}$, with successor and predecessor in $C$ taken modulo three. Native rewards $Z_i(S)$ are centered at the own singleton. Take
$$
G=\begin{pmatrix}
0&2&-1&-1\\
-1&0&2&-1\\
1&1&0&-2\\
3&-1&-1&0
\end{pmatrix},\quad D=G_{\bullet3},\quad d_i=-D_i\ (i\in C).
$$
These are witness 11 of the strict census after reordering by $(3,1,2,0)$. It passes the listed matrix screens and fails the continuous singleton path test. Use $r_i(S)=1+Z_i(S)$ on every finite exit and zero on perpetual play for one concrete signed original game. The finite deadline calculations use native units and default $D$. [Census and witness array](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py) · [Meaning of the singleton screens](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

For every singleton opposing set use the displayed $G$. For a nonsingleton opposing set $T$ and $i\in C$, use passive reward 64 if $3\notin T$ and $b_i$ otherwise. For player 3 use passive reward $-1$ on $T=\{1,2\}$ and $b_3$ on the other nonsingleton opposing sets. Take
$$
 (b_0,b_1,b_2,b_3)=(-71/3,-319/65,71284/4095,9623/756).
$$ For $i\in C$ put
$$
 Z_i(T+i)-Z_i(T)=
 \begin{cases}-d_i,&i+1\in T,\\ d_i,&i+1\notin T.\end{cases}
$$
For player 3 put $Z_3(T+3)-Z_3(T)=-1/4$ on every nonempty opposing set. Each own singleton is zero. These rules specify all rewards once.

## All finite Nash profiles

There are $H\ge1$ simultaneous dates of independent play, with $D$ paid on joint survival. Write $q_i$ for a live hazard, $h_i=\prod_{j\ne i}(1-q_j)$, and $v_i$ for the continuation payoff after a blank. The immediate Quit offer less the Wait offer with that continuation is
$$
 \Delta_i(v)=d_i(1-2q_{i+1})-(d_i+v_i)h_i\quad(i\in C),
 \qquad \Delta_3(v)=-(1-h_3)/4-v_3 h_3.
$$
The empty opposing set contributes $-v_i$, explaining the second term in the first formula.

No reached date can contain a sure mover in any Nash profile. If $i\in C$ is sure, 3 strictly waits. The predecessor of $i$ strictly waits and the successor strictly quits, since both face a sure rival. Player $i$ now strictly prefers waiting against its sure successor. If only 3 is sure, the other three face the binary best-response rule given by the sign of $1-2q_{i+1}$. Its unique equilibrium has all three hazards $1/2$. Indeed a pure coordinate forces alternating pure predecessors around an odd cycle, and at an interior equilibrium all three differences vanish. After withdrawing and waiting all the way, player 3 gains $1/4$ on a current rival exit and can lose at most one on a blank. Its passive rewards against every subsequent rival exit and its terminal default are at least $-1$. The gain is at least $7/32-1/8=3/32>0$. This argument uses no off-path rationality assumption.

All blank histories therefore have positive probability. At each such history the restriction of a Nash profile is Nash against every continuation deviation, by switching there. At the last date $v=D$. The three child advantages reduce exactly to $d_i(1-2q_{i+1})$, independently of 3. They force their unique half-hazard response, against which 3 strictly waits. Direct averaging of the wait offers yields
$$
 V=(16,16,16,3b_3/8).
$$
For example each child averages the four equally probable outcomes against its other two child rivals, including $D_i$ on their joint wait. Player 3 averages the singleton sum $3-1-1$ and the nonsingleton sum $-1+3b_3$ over eight outcomes.

At $v=V$ player 3 strictly waits for all rival choices. For any active child $i$, its successor must have $q_{i+1}\le1/2$ and its opponents' survival must be at most $d_i/(d_i+16)<1/4$. If all hazards are at most $1/2$, each child faces survival at least $1/4$. Otherwise take $i$ with $q_i>1/2$. Its predecessor strictly waits, hence $i$ faces survival at least $1/2$ from its remaining rival. Both cases exclude activity. The unique Nash head is blank, returning $V$. Backward induction on all reached histories proves that the unique live hazards at every horizon are blank through date $H-1$ and $(1/2,1/2,1/2,0)$ at $H$. They form a Nash profile by the same induction. Joint survival is exactly $1/8$.

## Physical price and other exits

After $H$ put a sure clock for 3 on date $H+1$ and prescribe Never to every surviving child. This realizes $D$ exactly on a prescribed blank. Every child $i$ can instead wait through $H$ and quit on $H+1$. Conditional on survival of its rivals through $H$, its receipt changes from $D_i$ to $Z_i(\{i,3\})=D_i+d_i=0$. In the artificial game waiting all the way was optimal because $i$ mixed at $H$. The resulting initial gain in the original signed game is exactly $d_i/4$ because the other two child clocks survive with probability $1/4$ and 3 always waits at $H$. The row translation by one cancels since 3 compels absorption. Using a diffuse fourth singleton clock starting on $H+2$ gives the same gain by preempting on $H+1$. Thus even the actual deleted-clock price stays bounded away from zero at all deadlines. [Related single-survivor bound](CODEX_FERMAT__ONE_RIVAL_SURVIVAL_AT_A_FINITE_DEADLINE.md)

The game also excludes every stationary sole-owner hazard $p>0$. A waiting outsider $i$ facing sole owner $j$ can immediately quit for native $pZ_i(\{i,j\})$, while the prescription pays $G_{ij}$. For owner 0, row 1 has $G_{10}=-1$ and joining reward zero. For owner 2, row 0 has $G_{02}=-1$ and joining reward zero. For owner 3, all child joining rewards vanish while their passive singleton rewards are negative. For owner 1, row 3 needs $p\ge4/5$ and row 2 needs $3p\le1$. Nor is there a sure head in the original game: the same sure-child contradiction applies, and after a sole sure 3 withdraws it can wait forever for a native payoff at least $-1$ even on perpetual play after undoing the positive translation. On the date of refusal its gain conditional on a current rival exit remains $1/4$.

## A fully mixed equilibrium in the very same game

Use stationary, independent per-date hazards $q=(1/64,1/2,1/2,1/2)$. Let $P_i$ be the unconditional one-date passive payoff of $i$ from nonempty rival exits, with zero on a blank. Let $v_i$ denote the native payoff from always waiting. For these hazards $P_i=A_i+m_i b_i$ by direct product averaging. The following table gives all quantities needed to verify both Bellman equations.

| $i$ | $h_i$ | $A_i$ | $m_i$ | $v_i$ |
|---|---:|---:|---:|---:|
| 0 | $1/8$ | $8$ | $3/8$ | $-1$ |
| 1 | $63/256$ | $63/128$ | $65/256$ | $-1$ |
| 2 | $63/256$ | $1/128$ | $65/256$ | $370/63$ |
| 3 | $63/256$ | $-93/128$ | $3/256$ | $-193/252$ |

In every row the specified $b_i$ gives $A_i+m_i b_i=(1-h_i)v_i$. For the three children, substitution gives $(d_i+v_i)h_i=d_i(1-2q_{i+1})$. For 3 it gives $v_3h_3=-(1-h_3)/4$. Thus $P_i+h_i v_i=v_i$ and $\Delta_i(v)=0$. Quitting immediately earns $v_i$, and every finite deadline earns the same amount by iteration. Always waiting earns $v_i$ since $h_i<1$. Every behavioral reply is a mixture of those deadlines and Never. The stationary profile therefore gives an exact terminal equilibrium with native payoff $v$. In the signed game every rival group forces absorption under any unilateral reply, so the corresponding payoff is $1+v=(0,0,433/63,59/252)$. For a direct uniform-horizon check, the expected number of dates through the first rival quit is at most $1/(1-h_i)$ even if $i$ always waits. For rewards bounded by $M$, the difference between expected average and expected terminal reward is at most $M/[n(1-h_i)]$, uniformly over all replies and under the prescription. This proves the fixed uniform target directly.

This obstruction concerns the exact finite-game selection with terminal vector $D$. Alternative defaults, inexact finite menus, and other physical tails may behave differently. In particular a proof of nonexistence would need a fixed positive terminal gap over all independent behavioral profiles. The declaration inspected for the positive endpoint was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). The unresolved question is whether the joint-exit prices creating the high positive continuation in this construction always admit some different equilibrium producer across the entire sign class.
