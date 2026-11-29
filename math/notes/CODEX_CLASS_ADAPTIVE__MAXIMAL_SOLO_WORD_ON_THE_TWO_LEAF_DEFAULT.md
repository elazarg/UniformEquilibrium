# A maximal solo word forces another owner to enter on witness 2

Ordinary mathematics, pending review. For arbitrary higher rewards in strict
witness 2, including joining-price equalities, each of the two reciprocal
core columns admits the following alternative. Either the original table has
a uniform-equilibrium payoff, or a finite physical prefix of one core-column
default reaches a Nash head with a strictly positive hazard on the opposite
core or its leaf. At every stage the same single leaf carries all the debt.
The proof prices an entire variable-length prefix at its true unilateral caps.
Iteration after entry is open.

Use the labels of [the two physical column defaults](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md).
The positive foreign singleton comparisons in rows 0 through 3 are in columns
3, 3, 1, 1 respectively. Write
$G_{ij}=r_i(\{j\})-s_i$, $J_{ij}=r_i(\{i,j\})-s_i$ and
$d_{ij}=J_{ij}-G_{ij}$, where $s_i=r_i(\{i\})$.
Consider the physical default at column 1. Its limiting native prescription is
$g^1=G_{\bullet1}$ and its vector of unrestricted unilateral caps is
$b=(0,0,G_{21},G_{31})$. Only leaf 0 has debt, of amount $-G_{01}>0$.
To realize the default, give 1 a uniformly diffuse finite first stopping window
and a diffuse weak blocker after that window to price its refusal; complete all
clocks at finite times. Each outsider's deadline sees at most a vanishing
joining premium, hence its cap is the maximum of zero and its singleton return.
The blocker pays 1 a nonpositive native singleton and 1 can quit early for
zero. The same construction applies at column 3 after exchanging the two
cores and their respective leaves.

A Nash stage at the cap vector $b$ has intended native stage value $b'$ when
$b$ is used on a blank. Its actual cap vector after prefixing the physical
default is exactly $b'$ in the limit. Indeed each owner chooses optimally
between quitting and waiting for its full tail cap. If the old cap exceeds
prescription by $D_i$, the new excess is $D_i$ times the probability of a
joint blank, since the artificial and physical prescribed recursions differ
only on that event. Thus any sure Nash head completes an original equilibrium
in the limit, with every unilateral deviation included. Likewise a sequence
of finite Nash prefixes whose joint survivals tend to zero suffices. Each
tail has individually finite rival clocks, so restoring the original signed
row levels changes neither debt nor the limiting comparison. Vanishing
terminal regret supplies a fixed uniform-equilibrium target by
`quittingGame_isUniformEquilibriumPayoff_of_terminalNash_tendsto` in
[TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

## Exact finite prefix optimization

Assume $d_{10}\le0$ and take the solo actor $a=0$, its partner $p=1$.
If $d_{01}\le0$ one may instead take $a=1,p=0$. Put $g_i=G_{ia}$ for
$i\ne a$. In both cases $g_i\le b_i$ for every rival. This uses that column
0 is strictly negative off the diagonal, while column 1 equals its default
outside the pair. Also $g_p<0=b_p$ and $J_{pa}\le g_p$.

For total solo stopping mass $0<X<1$, let
$V_i(X)=(1-X)b_i+Xg_i$ for each rival. This is its prescribed artificial
value on the whole word. The solo actor's artificial value is always zero.
A finite nonempty Nash word with only actor $a$ and total mass $X$ exists
**if and only if** there is $0<q\le X$ with
$$
                 q J_{ia}\le V_i(X)\qquad(i\ne a).
$$
Necessity uses the first positive stage (delete initial blanks). For
sufficiency, use the constant hazard $q$ repeatedly until the remaining
required mass is at most $q$, then use that residual $r$. This takes finitely
many stages: after $n$ full stages the required residual is
$1-(1-X)/(1-q)^n$. At each full stage the remaining total mass $Y$ satisfies
$q\le Y\le X$, so $V_i(Y)\ge V_i(X)\ge qJ_{ia}$. On the last stage
$V_i(r)\ge rJ_{ia}$ by linear interpolation from $0$ and $q$, using
$b_i\ge0$ and $V_i(q)\ge qJ_{ia}$. Each waiting comparison and the actor's
indifference thus hold at the actual successor cap.

Write $q=kX$. The feasible closed constraints are
$$
G_{pa}/J_{pa}\le k\le1,\qquad
X(kJ_{ia}-g_i)\le(1-X)b_i\quad(i\ne a),\qquad 0\le X\le1 .
$$
The lower bound on $k$ is strictly positive. A sufficiently small positive
$X$ works at $k=1$ by the partner sign and the other two strictly positive
caps. Compactness gives a largest $X_*$. If $X_*=1$, the same $k$ works
for every smaller $X$: the constraints hold at both endpoints and are affine
in $X$. The remaining physical debt tends to zero, proving original existence.
If $X_*<1$, attain its maximizing word. The new true caps obey
$b'_a=0$ and $b'_p=X_*g_p<0$. Its only possible debtor remains leaf 0,
irrespective of which actor supplied the prefix.

At $b'$ a blank fails for $p$. A Nash head involving only $a$ would extend
the maximal word (or solve the game immediately if sure). If a head with both
outsiders quiet involves $p$, actor $a$'s quit-minus-wait comparison is
$q_p d_{ap}$ because $b'_a=0$. For $d_{ap}>0$ actor $a$ must quit surely.
For $d_{ap}<0$ actor $a$ must wait, so $p$ faces only its strictly negative
continuation versus quitting for zero and must quit surely. If $d_{ap}=0$ but $d_{pa}<0$, exchange the choices of $a,p$ at the
initial default so that the reverse comparison is strict. If both differences
are zero, player $p$ strictly prefers Quit whenever $q_a<1$:
its advantage is $-(1-q_a)b'_p>0$. At $q_a=1$ the head is already sure.
These choices cover every case in which at least one difference is nonpositive.
Every resulting Nash head either solves the original game or activates
an outsider. All Nash heads at this fixed $b'$ form a compact set. If there
is no sure head, the minimum total outsider hazard among them is positive.

## When both joining differences are positive

Suppose $d_{01},d_{10}>0$. Lower the two zero entries of the artificial
cap vector by $\epsilon>0$, retaining the two positive outsider caps.
Take Nash equilibria of those perturbed one-stage games along
$\epsilon\downarrow0$. No sequence can converge to the blank: near the
blank the two outside owners strictly prefer waiting, and then each of
0 and 1 has quit-minus-wait advantage
$q_p d_{ap}+(1-q_p)\epsilon>0$ against the other's hazard $q_p$. Both would
have to quit surely. Take a nonblank limiting Nash head at the unperturbed
physical cap. If both outsiders wait, an acting core or leaf forces the
other to quit surely by its positive joining difference. Otherwise this
head activates an outsider. The perturbation is used only to select a head;
the physical debt recursion runs at the unperturbed $b$.

This proves the stated dichotomy at arbitrary joining prices
for each choice of initial core. No bound above shows how to repeat the
outsider entry at its new cap vector, whose four coordinates can differ from
the initial default.

## Switching the same proper prefix to the other physical default

There is an exact obstruction to obtaining a new one-debtor branch simply by
changing defaults. Consider any finite word of Nash heads computed backwards
from the full caps $b^1=(g^1)^+$. Suppose its joint survival $S$ is positive,
and write $n_i$ for its owner-$i$ survival and $H_i=S/n_i$ for its rival
survival. Replay the same hazards with the column-3 physical tail, whose
prescription is $g^3$ and whose cap vector is $b^3=(g^3)^+$. The following
debts in this new physical profile are exact:
$$
D_0=(H_0-S)G_{03},\qquad D_1=(H_1-S)G_{13},
\qquad D_3=S G_{31}\quad\text{if }n_3<1 .
$$
If $n_2<1$, the new debt of leaf 2 is exactly $S(G_{21}-G_{23})$.

Indeed refusing the whole prefix is a supported pure deadline option in its
finite artificial game with terminal payment $b^1_i$, since $n_i>0$.
Its expected value equals that player's initial artificial Nash value $u_i$.
Every earlier deadline has unchanged payoff when switching tails, and none
exceeded $u_i$. When $n_i<1$, some earlier deadline was supported and
therefore attains $u_i$ exactly. The offered value of refusing the prefix
and optimizing in the new tail is $u_i+H_i(b_i^3-b_i^1)$.
The actual new prescription is $u_i+S(g_i^3-b_i^1)$.
For players 0 and 1 the cap change is strictly positive, so the full refusal
is optimal. For 2 and 3 the cap change is strictly negative, so a supported
earlier deadline realizes the old artificial value when the owner has acted.
Subtraction yields the stated formulas, including the factor $S$ multiplying
the original payment on the physical tail.

Consequently no nonempty proper word with any activity can be switched in
this way while preserving solvency of all three players other than the new
leaf debtor 2. Solvency of 0 and 1 forces $n_0=n_1=1$, and solvency of 3
forces $n_3=1$. If only 2 ever acted, its last active date would have the
other owners quiet and continuation $b^1_2=G_{21}>0$, strictly above its
native solo reward zero. This contradicts the old Nash comparison. The
two core defaults can only be linked by changing the prefix controls as well,
or by carrying additional debts.
