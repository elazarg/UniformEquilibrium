# Prescribed withdrawals with rare or absent labels

At every hard singleton magnitude in the 21 strict four-player classes, every original higher-reward table realizes every prescribed array of withdrawal weights at all sufficiently small positive total period absorption. Period length, ordering, absent labels and the smallest positive weight have no effect on the allowed absorption interval or on the positive lower bound on the loss scale. Some uncharged players may still quit at dates when they are indifferent. The [independent review](../feedback/LIFTED_PERIOD__WITHDRAWALS_AT_ARBITRARY_LABEL_FREQUENCIES__BY_PRICE_MENU.md) checks both the small-absorption theorem and the fixed-period continuation below. This is ordinary mathematics. The calendars have prescribed positive regret. They do not give a uniform-equilibrium payoff.

The [earlier small-lap construction](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#small-total-period-absorption-permits-every-order-on-the-singleton-data) uses solo dates and requires label frequencies bounded below. The [earlier arbitrary-array construction](INFINITE_WORD__GEOMETRIC_WITHDRAWALS_NEAR_SURE_ABSORPTION.md#all-withdrawal-weights-at-every-hard-positive-matching-near-unit-period-survival) assumes a strictly positive inverse, as on W9. Here only the homogeneous complementarity conditions and the hostile column screen are used. The proof also explains the intermediate-survival obstruction on the known solved W11 family.

## Statement and independent clocks

Let the native receipts be the given finite receipts minus the recipient's own singleton. Let the hollow singleton matrix be $G$, with a negative entry in each column. Assume the map $x\mapsto\min(x,Gx)$ has zero set $\{0\}$ and degree one about zero. These are necessary at any unresolved strict magnitude, by the [singleton degree reduction](../revisit/JOINT_RECIPIENT_AND_REVERSE_DEGREE_UNIFORM_EQUILIBRIUM.md#the-index-and-the-original-decisions). Bound the absolute native receipts by $M\ge1$.

There are $a_0,c>0$ depending only on $G,M$ such that for every $0<a\le a_0$, $N\ge1$ and nonnegative $w_{it}$ with $\sum_{it}w_{it}=1$, there is an actual calendar repeating every $N$ dates with period survival $1-a$. Every player faces a rival who eventually quits almost surely. Write $p_{it}$ for player $i$'s unconditional private mass at date $t$ of the first lap, $E_i$ for the native Never offer, and $V_{it}$ for the offer of forcing that date. For one $c\le\lambda\le8M$ the calendar satisfies
$$
 E_i\ge V_{it},\qquad p_{it}(E_i-V_{it})=a\lambda w_{it}
 \quad(1\le t\le N).
$$
A deterministic deadline $k$ laps later pays a convex combination of the corresponding first-lap offer and $E_i$. Thus Never is a best response among arbitrary behavioral deviations. Positive rival reach identifies the same comparison after conditioning to any date. Signed own levels add constants to all these offers.

## Repeating the singleton matrix over the dates

On the $4N$ player-date coordinates let $A_{it,js}=G_{ij}$. For nonnegative $y$ put $B_i=\sum_t y_{it}$. The homogeneous complementarity conditions for $y,Ay$ imply the corresponding conditions for $B,GB$, since all the date coordinates of $Ay$ in the same row equal $(GB)_i$. Hence $y=0$ is the only root of $\min(y,Ay)$.

The degree of this lifted map is the degree of $\min(B,GB)$. To verify it, perturb the residual in the four-dimensional map by a generic small vector $b$, replacing $GB$ by $GB-b$. All solutions have nonsingular active principal matrix and strictly positive inactive slack. Indeed, for a singular active block its image excludes generic $b_S$. For a nonsingular block the finite hyperplanes corresponding to inactive zero slack or to a zero active variable are avoidable (a nonsingular row of the inverse cannot vanish). Smallness and homogeneity keep all roots in the degree domain. At such a root the local index is the sign of the active determinant, including $+1$ for empty support. In the lifted map subtract targets $b_{i1}=b_i$, $b_{it}=b_i-\epsilon$ for $t>1$, taking them all small. Feasibility at the first date forces every later slack to be strictly positive. The roots therefore correspond bijectively to the four-dimensional roots, with the same active minors and local indices. Homotopy of the small shifts computes the original degrees, as zero is isolated. This proves degree one for every $N$.

## The physical residual on a fixed survival surface

For $Y=\sum_{it}y_{it}>0$, write $x_i=B_i/Y$. Set $h_i=1-(1-a)^{x_i}$ and distribute player $i$'s private mass $h_i$ among the dates proportionally to $y_{it}$. At $x_i=0$ all its masses are zero. Equivalently $p_{it}=(h_i/x_i)y_{it}/Y$ with the ratio continuously extended at zero. Independent refusal of the lap triggers another independent draw. The rival lap absorption is $A_i=1-(1-a)^{1-x_i}$. Write $P_i$ for the unconditioned passive payoff in one lap, zero on rival refusal. The following residual is continuous even with a wholly silent group of rivals:
$$
 L_{it}(y)=Y(P_i-A_i V_{it})/a.
$$
Extend by zero at the origin and on the padded space by $L(y)=Ay+L(y^+)-Ay^+$. It is continuous and positively homogeneous. At every nonnegative nonzero $y$, uniformly in $N$ and the $4N$ shares, one has
$$
 \left|L_{it}(y)/Y-(Gx)_i\right|\le C_M a,\qquad 0<a\le1/2.
$$
Indeed $h_j=ax_j+O(a^2x_j)$, the probability that at least two rivals make a finite draw anywhere in the lap is $O(a^2)$, and a single finite rival contributes its singleton. Also $|V_{it}|\le M A_i\le Ma$, since one's own singleton pays zero. These estimates count draws throughout the whole lap regardless of how many dates there are.

Write $L^s=(1-s)A+sL$, where $A$ acts on vectors. On the compact four-coordinate simplex the continuous function
$$
 x\longmapsto\max\bigl(\max_i[-(Gx)_i]_+,\ \sum_i x_i(Gx)_i\bigr)
$$
has a positive minimum $d$ by the homogeneous complementarity exclusion. If $y\ge0$, $Y>0$, and $L^s(y)\ge0$, then $(Gx)_i\ge -C_Ma$. For sufficiently small $a$ this forces $\sum x_i(Gx)_i\ge d$ and hence
$$
 \sum_{it}y_{it}L^s_{it}(y)\ge (d/2)Y^2.
$$
The same normalized inequalities force $1-x_i\ge2k$ for one fixed $k>0$, uniformly in these data. Otherwise the limiting feasible singleton column would be nonnegative, contrary to the column screen. Shrink $a_0$ for both conclusions. Every $\min(y,L^s(y))$ has only its origin as root and therefore $\min(y,L(y))$ has degree one.

## Smoothing and the scale of the resulting losses

First use strictly positive $w_{it}$. On nonnegative normalized shares set
$$
 K_i=\max(k,A_i/a)\,a x_i/h_i
$$
using the continuous ratio at $x_i=0$. Since $ax_i\le h_i\le -x_i\log(1-a)$, these factors lie in a fixed positive interval $[k/2,1]$ (take $k<1$). Extend them continuously to the padded space by using positive parts and interpolating to the constant $k$ inside a radius $\sum y^+<\rho$. All extended factors stay in this interval. Smooth the coordinatewise minimum using
$$
 \tfrac12\left(y_{it}+L_{it}(y)-
 \sqrt{(y_{it}-L_{it}(y))^2+4u w_{it}K_i}\right),\qquad 0\le u\le1 .
$$
For $u>0$ every root satisfies $y,L(y)>0$ and $y_{it}L_{it}(y)=u w_{it}K_i$. Summation and the coercive bound give $Y\le\sqrt{2/d}$, so the degree remains one throughout the homotopy on a sufficiently large ball. At $u=1$, the uniform bound $|L_{it}|\le C Y$ and $\sum w_{it}K_i\ge k/2$ give $Y\ge\sqrt{k/(2C)}$. Choose $\rho$ smaller than this last bound before starting the homotopy. Since $A_i/a\ge1-x_i\ge2k$, every factor at the resulting root is exactly $(A_i/a)(a x_i/h_i)$. Dividing the product equations gives
$$
 p_{it}(E_i-V_{it})=a w_{it}/Y^2.
$$
The scale $1/Y^2$ is at least $d/2$. Every $A_i$ is positive, so the divided expression is physical. One-period renewal gives $(E_i-U_i)(1-S)=\sum_t p_{it}(E_i-V_{it})$, where $U_i$ is the prescribed payoff and $S=1-a$. In detail, when $i$ refuses the lap the assigned future is $U_i$ instead of $E_i$ only if all four refuse it. Summing yields $\lambda=\sum_i(E_i-U_i)\le8M$. Approximation on the fixed $4N$ simplex now allows zero weights. The same uniform lower bounds on $A_i$ ensure continuity of all physical Never offers, including at dates where a label disappears.

Taking $a=1-r^N$ and $w_{it}=(1-r)r^{t-1}\mathbf1_{h_t=i}/a$ gives the repeated-word conclusion with a uniform positive scale even for missing labels. The earlier balanced-frequency theorem gives the stronger feature of solo dates under its hypotheses. None of these positive scales lower bounds the least unrestricted regret of the game.

## What a fixed-period obstruction at intermediate survival would give

Fix $N$ and a target absorption $a_*\in(0,1)$. Suppose in addition that for every donor $k$,
$$
 \min_{0\le q\le1}\max_{i\ne k}(q Z_i(ik)-G_{ik})>0.
$$
If this fails on a hard strict matrix, the [protected solo construction](PRICE_MENU__FINITE_RIVAL_TESTS_AT_A_SINGLE_JOINING_PRICE.md#an-arbitrary-infinite-order-of-strictly-profitable-withdrawals) gives a uniform payoff. The following alternative concerns the original table.

* There is an exact equilibrium, repeating every $N$ dates, at some absorption $0<a\le a_*$ per period, with almost-sure rival absorption after deleting any owner.
* At absorption $a_*$ the entire prescribed-array conclusion holds with a positive scale bound uniform in $w$. This bound may depend on $N$, $a_*$ and the full reward table.

To see this, continuously vary $a$ from a small positive value to $a_*$. All the positively homogeneous padded maps $L_a$ above depend continuously on this parameter. A nonzero root of $\min(y,L_a(y))$ forces $y\ge0$, every $L_{a,it}\ge0$ and equality on every occupied date. No normalized root can have $x_k=1$. At such a point every outsider $i$ faces $k$ alone, so its Never payoff is $G_{ik}$, and its first-date offer is $q Z_i(ik)$ for the conditional first-date hazard $q$ of $k$. The displayed margin makes at least one outsider's residual negative. Otherwise each $A_i>0$, so $L_{a,it}\ge0$ means $E_i\ge V_{it}$ and equality holds whenever $p_{it}>0$. One-period renewal gives an exact terminal equilibrium, with almost surely absorbing rivals against complete unilateral changes. Conversely, in an exact periodic calendar of this kind with $a<1$, all private refusal probabilities are positive; arbitrarily late dates approach Never, and pricing the private refusal in the renewal identity shows Never is optimal. Thus its positive date masses furnish such a homogeneous root after reversing the share parameterization.

In the absence of these roots, the degree remains one from the small-lap range up to $a_*$. At $a_*$ the compact subset of the $4N$-simplex on which $L_{a_*}\ge0$ excludes every concentrated owner by the same first-date margin. On this set the sum $\sum_{it}(y_{it}/Y)L_{a_*,it}(y)/Y$ has positive minimum by absence of a complementary root. If the set were empty, smoothing with a constant positive weight would preserve degree (there could be no positive-parameter roots and no large boundary roots) and give a contradiction. Thus the same smoothing and unclamping proof works at this one absorption, with $k$ now chosen using the new compact set, and a positive lower bound on $a_*x_i/h_i$ given by $a_*/[-\log(1-a_*)]$. This proves the alternative.

Consequently, the [open solved W11 family with no exact equilibrium](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md) can satisfy the exact withdrawal identities at **every** finite period, every intermediate absorption, and every weight array. On the open subfamily excluding protected solo play, the preceding alternative gives this directly. On the cited compulsory-coalition example a protected solo schedule is impossible because its arbitrarily accurate approximants have only a singleton exit up to a tail of vanishing probability. No detection argument using just the nonexistence of a fixed-period calendar of the indicated kind at some parameter can exclude that table. A scale bound uniform as $N\to\infty$ at intermediate total absorption is a different condition. Whether that bound or a varying-period construction decides arbitrary W11 tables is open.

The semantic endpoint inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). The common-level escape producer inspected was `exists_finFourUniformEscapePacket_atCommonSingleton_of_no_uniformPayoff` in [SourcePreservingCompletionAtlas.lean](../../Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean). The constructions here use their original game model and do not identify a withdrawal calendar with a minimum law in that producer.
