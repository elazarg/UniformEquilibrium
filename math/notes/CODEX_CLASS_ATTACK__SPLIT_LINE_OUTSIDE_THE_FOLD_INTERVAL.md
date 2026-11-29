# The real matched-pair split line outside a short fold interval

**Domain.** Use the [eight-date theorem's reward conventions](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md), including mate singleton 3, crossed singleton −1, matched participation $M=8/3$, directed joining allowance $d=1/10$, the four joining triple caps, and 24 unrestricted nonsingleton entries. Here the passive rewards are $T=(-1,-1,t,t)$ for a real $t$. The initial own levels have arbitrary signs. Let $\tau\approx-0.333198490$ denote the sharp proper two-date fold from the [bounded-cube analysis](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md).

**Result.** Every such original four-player game has a uniform-equilibrium payoff for $t\le\tau+10^{-11}$ or $t\ge-331/1000$. The remaining interval has length less than $0.00220$. This is an ordinary mathematical result. The conclusion outside the interval allows arbitrary unilateral behavioral deviations at every accuracy.

| Range of $t$ | Equilibrium |
| --- | --- |
| $(-\infty,-1]$ | A proper two-date matched return, proved below. |
| $[-1,\tau]$ and $[\tau,\tau+10^{-11}]$ | The [sharp two-date construction](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md) and the [saddle-node return](../revisit/UNIFORM_EQUILIBRIUM_ACROSS_A_MATCHED_TWO_DATE_FOLD.md), respectively. |
| $[-331/1000,-1/10]$ | Eight or more alternating joint dates followed by two solo dates, with a finite rational cover described below. |
| $[-1/10,-1/20]$ | Eight alternating joint dates and two solos after a cyclic relabeling. This conclusion also allows all four passive rewards to vary independently by $1/2000$. |
| $[-1/20,1/3]$ | The [eight-date construction](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md) with the same independent widths. |
| $[1/3,2/3]$ | The [high-observer theorem on the bounded cube](CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md). |
| $[2/3,166/213]$ | A six-date return on two rational parameter cells. |
| $[166/213,\infty)$ | Three mixing players on two dates, proved below at the fixed $d=1/10$. |

## Below the cube

Use two dates, scheduling each pair on alternate visits. In both groups let the member with passive reward $-1$ use hazard $A$ and its mate use $B$. At a joint date with mate hazard $s$, the scheduled player's value from quitting is $Ms$. Its wait comparison is an equality precisely when
$$
 A+B-(2+T_i)AB
 =s\left[\frac{c}{1-s}+M(1-A)(1-B)\right],\qquad c=1/3 .
$$
The $T_i=-1$ equation with $s=B$ gives
$$
 A(B)=\frac{B(8B^2-13B+6)}{(1-B)^2(8B+3)} .
$$
With $s=A$, the other equation gives
$$
 t(B)=\frac{A+B-A[c/(1-A)+M(1-A)(1-B)]}{AB}-2 .
$$
These are the same equations used to locate the fold. Here $A$ can exceed $B$, since $t$ can be less than $-1$.

Take the first positive $B_*$ with $A(B_*)=B_*$. It occurs before $7/20$ because the ratio tends to 2 at zero and equals $4860/4901$ at $7/20$. On $(0,B_*]$ we have $B\le A\le 2B$. Indeed $A/B\le2$ reduces to $B(16B^2-34B+17)\ge0$, which holds throughout $[0,7/20]$. At $B_*$ the two contact equations coincide, so $t(B_*)=-1$. As $B\downarrow0$, $A/B\to2$ and $B t(B)\to-3/2$. All $t\le-1$ therefore occur. The two opposite-join caps give the sufficient idle inequality $MC\min(A,B)\ge d|A-B|$ at $C=(1-A)(1-B)$. It holds since $MC\ge(8/3)(1-7/10)(1-7/20)=13/25>d$ and $|A-B|\le B$. Every owner has a recurrent proper rival. This extends the lower end without strengthening the given triple caps.

## Above the cube

Schedule both players of $A=\{0,2\}$ at the same rate $q$ on one date and only player 3 at rate $p$ on the other. Player 1 waits throughout. Set
$$
 q=\frac{2}{t+2},\qquad
 p=\frac{q[c/(1-q)+M]}{1+Mq},\qquad C=(1-q)^2 .
$$
For $t\ge166/213$, $q\le213/296<3/4$ and $0<p<1$. At the joint date player 3's passive head is $-2q+(2+t)q^2=0$; its value when scheduled next is zero. Against two equal hazards its two directed cross increments cancel and the triple cap bounds its quiet quit offer by zero. The two active owners have value $Mq$ and their active contact equation is exactly the formula for $p$. Their opposite-date quiet guards both hold when $(1-p)Mq\ge dp$, equivalent to $q\le213/296$.

Player 1 receives $-(1-C)$ on the passive head at the joint date and has value
$$
 V=\frac{3p-(1-p)(1-C)}{1-(1-p)C}
$$
on player 3's date. Waiting there needs $V\ge Mp$. The numerator of $V-Mp$ over its positive geometric denominator is $cp-(1-p)(1-C)+Mp(1-p)C$. Substituting $p$ gives
$$
 \frac{q(189-693q+900q^2-352q^3)}{3(1-q)(8q+3)^2}.
$$
The Bernstein coefficients of the cubic on $[0,3/4]$ are $189,63/4,45/4,27$, all positive. Thus $V>Mp$. At the joint date equal hazards likewise give player 1 a quiet quit offer at most its passive head, while waiting adds $CV>0$. Every unilateral replacement faces a positive recurrent rival. These comparisons prove exact terminal Nash and give the original uniform payoff as in the eight-date proof. [General three-mixer equations](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md)

## Finite covers and independent perturbations

For an even number $n$ of backward joint dates, the equations in the [eight-date proof](CODEX_CLASS_ATTACK__EIGHT_DATE_MATCHED_SPLIT_RETURN.md) apply verbatim with $n$ pairs of mixing probabilities. The terminal ordering of the groups returns to its initial ordering. The cyclic relabeling $i\mapsto i+a\pmod4$ preserves the mate mapping and the directional sign of each joining allowance. Thus one may test rotated passive centers provided that the corresponding interval widths undergo exactly the same rotation. With $n=8$, rotating the centers to $(-1,t,t,-1)$ yields the ten-date result with all four independent widths on $[-1/10,-1/20]$.

For the six-date check use the chronological groups $\{0\},\{1\},\{0,2\},\{1,3\},\{0,2\},\{3\}$, a word also used in the bounded-cube proof. For each owner at each date start from its next mixing visit with value $M$ times its then-mate's hazard. Iterate the intervening waits back to obtain the child value. On a scheduled group date require the wait-minus-quit comparison $cs+(1-s)V$ to vanish for a mixer and to be positive for an idle mate, where $s$ is the mate hazard. On the opposite date check $CV-d(w-z)>0$ with $w,z$ the successor and predecessor hazards. All nine assigned hazards are proper and positive.

The common [continuation checker](../experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py) imports the original polynomial system and evaluates the same rational Brouwer inequalities. It clears exact matrix denominators before multiplying. Root finding, the choice of even integer period, rotations and trial radii provide proposals; acceptance uses rational polynomial coefficients for every equality and strict guard. For a central line cell both low entries are fixed and both high entries can move independently over its full interval. Strict finite certificates also admit some positive neighborhood in all four passive coordinates around that compact segment. Only the ten-date segment above claims the explicit $1/2000$ independent widths here.

Run the following from the repository root with Python 3 and NumPy.

```sh
export OPENBLAS_NUM_THREADS=1
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py -331/1000 -33/100
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py -33/100 -13/40
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py -13/40 -8/25
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py -8/25 -3/10
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py -3/10 -1/10
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py
python3 math/experiments/CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py high
```

The first five runs accepted 123, 226, 82, 116 and 157 closed cells, respectively, totaling 704. The joint runs used even lengths from 8 to 78 dates, followed by the two solos. The ten-date run accepted 13 closed cells, and the exterior six-date run accepted two. Each leaf closes all contacts and quiet comparisons on its own parameter box; adjacent leaves need not choose the same profile. No Lean check was made of these producers. On the remaining interval every proper two-date matched root is excluded by the sharp cutoff. The existing fold proof controls a variable-length return using a pair of solo dates, passage through a neighborhood of a degenerate two-date root, and a return to the same solo continuation values. On that selected family the period grows like a constant divided by the square root of $t-\tau$. The finite sweep here does not furnish the missing parameter-uniform entrance and exit estimates. Extending those estimates, or finding a different profile family, would address the interval. This period growth concerns the selected calendars; it gives no lower bound for all private equilibria. The full matched class also has independent off-line passive rewards and unrestricted higher completions.
