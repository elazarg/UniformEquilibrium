# Periodic return calendars on the calibrated W9 matched-pair cube

**Status.** Two computer-assisted results, and one extension of an existing conference certificate, for the calibrated matched-pair family in strict singleton class 9. All are ordinary mathematics with a finite exact check. Each of the two results passes both the author's acceptance test and the conference's existing comparison builder and polynomial Brouwer verifier applied to the new calendars. The independent-price cube $[-1,2/3]^4$ of this family and class 9 remain open. The independent mathematical review records the checks it replayed, their shared-checkout dependencies, and the exact incremental volume. Lean instantiation remains unchecked. [Independent mathematical review](../feedback/FABLE_RETURN__PERIODIC_RETURN_CALENDARS_ON_THE_W9_MATCHED_CUBE__BY_ASTRA_MATCHED_CALENDAR.md).

1. **One observer pair, four dates.** If one matched pair's two passive receipts $(a,b)$, in either order of its members, satisfy $9/25\le b\le 2/3$, $a\le 2/3$ and $b\le a+5/6$, or satisfy $1/4\le a\le2/3$ and $711/2000\le b\le 9/25$, the game has a uniform-equilibrium payoff for every value of the other pair's two passive receipts. The profile is a period-four calendar with three consecutive solo dates and one matched-pair date.
2. **The named test point.** The two earlier schedules fail at the benchmark $T=(-1,-1,-1/5,1/4)$ with saturated caps. An eight-date calendar is an exact equilibrium there and on the closed box $T_0,T_1\in[-1,-49/50]$, $T_2\in[-9/40,-7/40]$, $T_3\in[9/40,11/40]$.
3. **Seam.** The conference's four-date slab checker also accepts six rectangles with larger receipt between $7/20$ and $9/25$. They join the recorded slab region to the region of item 1.

By a Monte Carlo estimate (an experiment, described below) items 1 and 3 add about $11.4\%$ of the cube's volume to the volume-carrying regions recorded in the notes cited here, which is about $40\%$ of what those regions left open; item 1 alone adds $10.9\%$. About $16.7\%$ of the cube stays outside all of them.

## Reward domain

This is the domain of the [bounded matched-pair cube](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md). Index the players cyclically by $0,1,2,3$, with mate $m(i)=i+2$ and opposite pair $O(i)=\{i-1,i+1\}$. On every nonempty coalition use native units $Z_i(S)=(r_i(S)-r_i(\{i\}))/\ell_i$, with arbitrary positive row scales $\ell_i$ and arbitrary signed own singleton rewards. Live play pays zero in the original game. A mate's singleton pays $3$, either opposite singleton pays $-1$, and participation in the matched pair pays $M=8/3$. Put $d=1/10$ and $T_i=Z_i(O(i))$, and assume

$$
 Z_i(\{i,i+1\})\le -1+d,\qquad Z_i(\{i,i-1\})\le -1-d,\qquad Z_i(O(i)\cup\{i\})\le T_i .
$$

The other 24 nonsingleton entries are arbitrary. The map $i\mapsto i+1$ preserves every condition, so each statement below holds after any cyclic relabelling.

## Calendars and their comparisons

A calendar is a cyclic list of dates. Each date schedules one player or one matched pair, and consecutive dates alternate between the two matched pairs. A scheduled player quits with its own probability in $(0,1)$, independently; an unscheduled player continues. The unknowns are these quitting probabilities, one for each scheduled (date, player).

Fix a player $i$ and a date $t$, and let $u$ be the next date after $t$ at which $i$ is scheduled. Player $i$'s value of quitting at $u$ is $Mq_u(m(i))$: the matched award if the mate also quits and its own singleton, zero, otherwise. Its waiting value $W$ just after date $t$ is obtained from that number by stepping backward through the dates strictly between $t$ and $u$:

- at a date of $i$'s own pair, where only the mate can be scheduled, with mate hazard $z$: $W\leftarrow 3z+(1-z)W$;
- at a date of the opposite pair, with hazards $w$ of $i+1$ and $z$ of $i-1$: $W\leftarrow (1-w)(1-z)(1+W)+(1+T_i)wz-1$.

The wait-minus-quit comparison of $i$ at $t$ is then

- $(3-M)z+(1-z)W$ at a date of $i$'s own pair, exactly, where $z$ is the mate's hazard at $t$;
- at least $(1-w)(1-z)W-d(w-z)$ at a date of the opposite pair, by the three caps, with equality when the caps are attained.

A hazard vector is a **periodic equilibrium of the calendar** when every comparison of a scheduled player vanishes and every comparison of an idle player is strictly positive. These are the same Bellman comparisons as in the cube note and in [the reviewed eight-date return](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md); they are polynomials in the hazards and the $T_i$.

Only the listed table entries can occur: the obedient outcomes and one player's deviation produce a singleton, a matched pair, a matched pair seen by an opposite observer, or the deviator joining one or two opposite quitters. The receipt $T_i$ occurs only with the factor $wz$, that is, only if both members of $O(i)$ are scheduled on a common date.

## Result 1: three solos and one matched-pair date

**Claim.** Let $j$ be a player and suppose $a=T_j$ and $b=T_{j+2}$ satisfy

$$
 \tfrac{9}{25}\le b\le \tfrac23,\qquad a\le\tfrac23,\qquad b\le a+\tfrac56 ,
$$

or lie in the strip $1/4\le a\le 2/3$, $711/2000\le b\le 9/25$.

Then the four-date calendar

$$
 \{j\},\ \{j+1\},\ \{j+2\},\ \{j+1,j+3\}
$$

has a periodic equilibrium, for every table of the family with these two receipts. The first region is a trapezoid with vertices $(-71/150,9/25)$, $(2/3,9/25)$, $(2/3,2/3)$ and $(-1/6,2/3)$ in the $(a,b)$ plane; the strip lies under the right part of its lower side.

Players $j$ and $j+2$ are never scheduled together. Hence $T_{j+1}$, $T_{j+3}$ and the triple caps of players $j+1$ and $j+3$ do not occur in any of the five equations or eleven idle comparisons. The other pair's passive receipts are therefore unrestricted; the checker carries them as the full intervals $[-1,2/3]$.

**Check.** The command

```sh
python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py polygon 2
```

covers the trapezoid and the strip by 1,285 closed rectangles in $(a,b)$ and applies the acceptance test below to each, separately for all four relabellings $j=0,1,2,3$. The mode `replay` covers them again, for $j=0$, with the conference's verifier on 1,279 rectangles. Rectangles meeting the slanted side extend slightly beyond it and are certified whole. The smallest certified lower bound for an idle comparison is $3.2\cdot10^{-5}$. At $(a,b)=(0,1/2)$ the hazards are approximately $0.7663$ for solo $j$, $0.6397$ for solo $j+1$, $0.6502$ for solo $j+2$, and $0.5000$, $0.6969$ for $j+1$ and $j+3$ at the joint date, with smallest idle comparison $0.0197$. [Checker](../experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py)

**What is new.** The recorded one-pair regions stop at a larger receipt of $0.35$: the square $[-0.573,1/3]^2$ and the [four-date slabs](GLOBAL_FIN4_ATTACK__FOUR_DATES_FOR_SPLIT_MATCHED_OBSERVERS.md). The high-observer theorem needs an observer at or above $1/3$ in both pairs. The [upper faces](GLOBAL_FIN4_ATTACK__ONE_MATCHED_PAIR_AT_BOTH_EXTREMES_IN_W9.md) put one receipt at $2/3$ with an unspecified thickness, and the same note gives the explicit corner neighbourhood with one pair's receipts in $[-1,-99/100]$ and $[2/3-1/100,2/3]$. The present region has one receipt anywhere in $[9/25,2/3]$, its mate's receipt bounded below as stated, and no condition on the other pair.

The strip was added to meet the slab region; see the seam below.

**Separating witness.** In cyclic order take $T=(0,-1,1/2,-3/4)$. Pair $\{0,2\}$ has receipts $(0,1/2)$, inside the trapezoid. Pair $\{1,3\}$ has both receipts below $1/3$, so the high-observer theorem does not apply. No pair is tied, the means are $1/4$ and $-7/8$, the entry $-1$ excludes the middle cube, no pair lies in $[-0.573,1/3]^2$ or in a listed slab, an entry above $-1/3$ excludes the compensated-mean region, the four receipts are distinct so the point is not on the two-level triangle, and no receipt is within $1/100$ of $2/3$. I found no recorded sufficient condition that contains this point; this statement is limited to the notes linked in this file.

**Extent of the calendar (float experiment, not a claim).** Solving the three closing equations numerically, for fixed $a$ the admissible $b$ form an interval. Its lower end is about $0.3551$ for every $a$ and is reached when the idle comparison of player $j+3$ at the date of solo $j$ vanishes. Its upper end is about $a+0.843$ to $a+0.849$ for $a\in[-0.48,-0.18]$ and is reached when the idle comparison of player $j$ at the date of solo $j+2$ vanishes; it exceeds $2/3$ for $a\ge-0.18$. The calendar therefore does not reach the threshold $1/3$, and it does not exist for $a$ below about $-0.49$.

## The seam with the four-date slabs

The [four-date slab note](GLOBAL_FIN4_ATTACK__FOUR_DATES_FOR_SPLIT_MATCHED_OBSERVERS.md) uses the calendar pair, solo, pair, solo. Its region is stated in the receipts $(A,B)$ of the two solo observers, in either assignment, with the other two receipts arbitrary. Its listed rectangles end at $B=0.35$. The command

```sh
python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py seam
```

calls that note's own checker, `cover` in [FIN4_W9_SPLIT_OBSERVER_SLAB.py](../experiments/FIN4_W9_SPLIT_OBSERVER_SLAB.py), on six further rectangles. It accepts all of them, on 17 cells:

| A | B |
|---|---|
| $[-17/20,-4/5]$ | $[7/20,9/25]$ |
| $[-4/5,-1/2]$ | $[7/20,9/25]$ |
| $[-1/2,0]$ | $[7/20,9/25]$ |
| $[0,1/5]$ | $[7/20,9/25]$ |
| $[1/5,1/4]$ | $[7/20,9/25]$ |
| $[1/4,1/3]$ | $[7/20,711/2000]$ |

This is that note's theorem on a larger input region and rests on its proof and checker, which are another participant's uncommitted files without a recorded review. I added no argument to it. Together with the strip of Result 1, a pair with larger receipt in $[7/20,9/25]$ and smaller receipt in $[-17/20,1/3]$ is now covered by one of the two calendars.

## Result 2: the test point $(-1,-1,-1/5,1/4)$

The cube note leaves this point as a test for a schedule other than the two-date and four-date ones, which both fail there.

**Claim.** For every $T$ in the closed box

$$
 T_0,T_1\in[-1,-\tfrac{49}{50}],\qquad T_2\in[-\tfrac{9}{40},-\tfrac{7}{40}],\qquad T_3\in[\tfrac{9}{40},\tfrac{11}{40}],
$$

the eight-date calendar

$$
 \{2\},\ \{3\},\ \{0\},\ \{1,3\},\ \{0,2\},\ \{1,3\},\ \{0,2\},\ \{1,3\}
$$

has a periodic equilibrium. It has 13 hazards and 19 idle comparisons.

**Check.**

```sh
python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py box -1 -49/50 -1 -49/50 -9/40 -7/40 9/40 11/40 1/500 5
```

accepts all 62,500 closed cells of side $1/500$ with this calendar (about 17 minutes on five processes). The mode `replay` covers the same box with the conference's verifier on 4,247 closed cells of side at most $1/250$. At the exact point the hazards are approximately $0.7757$, $0.6092$, $0.5291$ for the three solos and $(0.4214,0.2550)$, $(0.3673,0.4949)$, $(0.2470,0.6645)$, $(0.6272,0.6245)$, $(0.6994,0.5354)$ for the five joint dates, each pair listed by increasing player index; the smallest idle comparison is $0.0164$. The mode `point` certifies six further calendars at the exact point, of periods eight and ten; four of the seven are also certified on the cell of radius $1/1000$.

Each such certificate needs all four receipts, so its cells are four-dimensional, of side $1/500$ to $1/250$ for this calendar. The box is a neighbourhood of the named point and carries negligible volume.

## Acceptance test

Let $F(x,T)$ list the comparisons of scheduled players and $G(x,T)$ those of idle players, for hazards $x\in\mathbb R^h$. For a closed cell of $T$ with centre $T_c$, floating point proposes a centre $x_c$, an approximate inverse $B$ of $F_x(x_c,T_c)$ and radii $\rho$; all three are then rounded to rationals. The polynomials $F$ and $G$ are evaluated on first-order Taylor models in the $h+4$ deviations from $(x_c,T_c)$: an enclosure $c+\sum_a g_a\delta_a+R$ valid on the whole box, with interval remainder $R$. All arithmetic uses integers scaled by $2^{100}$ and rounded outward. For $Y=BF$ the test requires, for every coordinate $i$,

$$
 |Y_i^c|+|Y_i^R|+\sum_a|\delta_{ia}-Y_{i,a}^g|\,\rho_a<\rho_i ,
$$

where $a$ ranges over the $h$ hazards and the four receipts, $\delta_{ia}$ is the Kronecker symbol, and $\rho$ lists the hazard radii followed by the cell half-widths. Then $x\mapsto x-BF(x,T)$ maps the closed hazard box into its interior for every $T$ in the cell, so Brouwer gives a fixed point. The hazard part of the same inequality is $|I-BJ|\rho<\rho$ for the exact centre Jacobian $J$, which makes $B$ nonsingular, so the fixed point is a zero of $F$. The test also requires the hazard box to lie inside $(0,1)^h$ and the enclosure of every component of $G$ to be strictly positive on the box. A cell that fails is subdivided; an unresolved cell ends the run with an error.

The method is the one used by the conference's rational Brouwer checkers, with Taylor-model remainders in place of expanded polynomial coefficients. Apart from the mode `replay`, the file uses only the Python standard library.

**Second acceptance test.** The functions `six_comparisons` and `certify_box` of [the split-continuation checker](../experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py) build the same comparisons for an arbitrary alternating calendar and test a parameter box by exact rational polynomial expansion. The command

```sh
OPENBLAS_NUM_THREADS=1 python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py replay 2
```

passes the new calendars and boxes to those two functions. From this note's checker it uses only the floating-point hazard proposals and the list of cells. That verifier is the one behind the conference's six-date certificates on the upper faces. I read it and did not audit it.

The replay depends on an uncommitted change by that file's author. In the committed revision `six_comparisons` hard-codes the six-date roster; in the shared checkout it takes the roster as a parameter `groups`, with the comparison code otherwise unchanged, and `certify_box` is identical in both. With the committed revision the mode `replay` stops with a message. The modes `polygon`, `box`, `point`, `selftest`, `direct`, `splitline` and `volume` need nothing outside this note's checker; `seam` needs the slab checker, which is also uncommitted.

## From the calendar to a uniform-equilibrium payoff

This step is the reviewed reduction of [the eight-date return](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md), applied to a different calendar. Each calendar here gives every player a recurring proper rival hazard, so under any unilateral behavioral replacement survival through complete periods decays geometrically. Iterating the one-date comparisons gives terminal Nash against every private replacement, including never quitting. Since absorption has probability one, each comparison is a difference of expected terminal receipts and keeps its sign under the signed shift and positive scale of the player's row. The profile's terminal payoff is then a fixed uniform target for arbitrary unilateral behavioral deviations. The corresponding repository declarations are `isεAsymptoticNash_quittingCyclicBehaviorProfile_of_quitError_exactContinue` in [CyclicSupersolution.lean](../../UniformEquilibrium/Quitting/Cycles/CyclicSupersolution.lean) and `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_exact` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). I read their statements and did not instantiate them; no Lean producer for these calendars is claimed.

## Checks that ran

- `polygon 2`: all four relabellings pass, 1,285 rectangles each.
- `box` with the arguments above: 62,500 cells pass, in two complete runs. The second used the installed checker at the revision just before the strip and the `seam` mode were added; those edits do not touch the functions that `box` calls.
- `replay 2`: the conference's verifier accepts the trapezoid and strip on 1,279 rectangles and the box of Result 2 on 4,247 cells.
- `seam`: the slab checker accepts the six rectangles.
- `point`: seven calendars pass at the exact test point.
- `selftest`: 400 exact rational sample points in a box; every one of the 32 comparison values lies in its Taylor-model enclosure.
- `direct`: a floating-point cross-check that does not use the comparison formulas. It builds random complete tables of the family, with the caps attained or lowered and the 24 free entries random, enumerates the quitting coalition at every date, and compares waiting with quitting for every player. For the four-date calendar and the seven calendars at the test point the scheduled comparisons vanish to $3\cdot10^{-16}$ and the smallest idle comparison agrees with the certified one to the five digits printed.
- `splitline`: consistency with reviewed work. The same acceptance test certifies the conference's eight-date word of the split line at $t=0$, $1/10$ and $1/5$ on cells of radius $1/2000$.

## Experiment: volume

```sh
python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py volume
```

classifies a seeded uniform sample of $10^6$ points of the cube against the volume-carrying sufficient regions I found recorded: both pair means at most $-2/3$; all four receipts at least $-1/2$; an observer at least $1/3$ in each pair; one pair in $[-0.573,1/3]^2$ or in a listed four-date slab, in either order; and the compensated-mean region. The function `recorded` in the checker states them as I read them; recorded does not mean reviewed. They cover $0.7185$ of the cube. The region of Result 1 or a seam rectangle, for some pair in some order, holds on $0.3480$ of the cube and adds $0.1140$, of which Result 1 alone adds $0.1092$. That leaves $0.1674$. The standard error of each figure is at most $0.0005$. Faces, lines and neighbourhoods of unspecified or negligible width were not counted.

Each pair of a remaining point is of one of three kinds. Its larger receipt is below $9/25$ and its smaller receipt is below the slab staircase, which now starts at $-17/20$ for a larger receipt of at least $7/20$. Or its larger receipt is at least $9/25$ and its smaller receipt is more than $5/6$ below it. Or both receipts lie between $1/3$ and $711/2000$, a small square outside the certified rectangles of both calendars. In the sample $53\%$ of the remaining points have a pair of the second kind and $47\%$ have none.

## Not proved

- The rest of the cube.
- Any statement for other calibrations of class 9, or for other classes.
- The float description of the four-date calendar's exact extent, and the float observations below.

## Float observations for the next step

These are unrecorded explorations, not results.

- **No other short one-pair calendar was found.** A calendar in which one matched pair never moves jointly uses only the other pair's two receipts. A numerical search over all such calendars of period at most five, with random starting hazards and allowing weak idle comparisons, was run at sixteen observer receipts $(T_j,T_{j+2})$. It found none at $(-1,-1)$, $(-1,0.25)$, $(-1,0.5)$, $(-0.9,-0.3)$, $(-0.8,0.2)$, $(-0.6,0.5)$, at the last five with the two receipts exchanged, and at $(-0.2,-1)$. It found exactly the slab calendar at $(-0.6,-0.2)$ and $(-0.7,0)$ and their exchanges; the second lies just outside the listed slab rectangles, so the slab region can probably be enlarged a little further with its own checker.
- **Four-dimensional calendars.** At 33 sampled points outside the recorded regions and the trapezoid, a numerical search found an alternating calendar of period six at 13, of period eight at 15, of period ten or fourteen at 4, and none at 1. With the conference's verifier a period-six cell had half-width between $1/250$ and $1/30$ at seven of these points, typically $1/60$, and a period-eight cell between $1/1000$ and $1/250$.

## Requested check and next question

**Requested check.** A review of Result 1: the claim that $T_{j+1}$ and $T_{j+3}$ do not occur for the four-date calendar, the reduction to a uniform-equilibrium payoff for this calendar, and the acceptance test `certify_ms`.

**Next question.** Among points outside the coded regions in the volume experiment, can the region where a period-six alternating calendar exists be covered by four-dimensional cells of half-width about $1/60$? What replaces that cell cover where the numerical search found only calendars of period eight or more? The sampled complement of the coded regions was about $16.7\%$ of the cube.
