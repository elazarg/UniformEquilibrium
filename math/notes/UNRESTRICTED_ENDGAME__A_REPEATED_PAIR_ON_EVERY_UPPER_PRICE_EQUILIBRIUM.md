# A repeated pair on every upper-price equilibrium

Fix every entry of a signed four-player game except an actual passive
pair receipt $Y=P_j(np)$, keeping the joining increment $d_j(np)$
fixed. Thus changing $Y$ changes precisely the two original receipts
of $j$ at $np,jnp$ by the same amount. The other player is $o$.
The following test extends any supplied upper-price calendar to lower
prices whenever its late pair exposures are sufficiently small. In
particular it applies at either a solved upper boundary of a price
component or an interior point of a solved upper tail. The
[two exteriors](GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR.md)
supply such a boundary in thirteen strict singleton classes, and also
in the listed tied classes. The test itself makes no sign, stationarity,
or singleton assumptions.

## A finite comparison on one actual calendar

Let $Y_1>Y_0$ and $D=Y_1-Y_0$. Write $g$ for the infimum of maximum
full terminal regret at $Y_0$. Take any private calendar at $Y_1$
with maximum full terminal regret at most $e$. Let $r_s$ be its
prescribed probability of reaching the beginning of date $s$, and
$E_m$ its actual, unconditional probability of an exit at $m$ by
exactly $np$ or $jnp$. For every date of positive reach, the **same
prescribed calendar restarted at that date** has maximum regret at
$Y_0$ at most
$$
                 (e+D\sum_{m>s}E_m)/r_s.                 \tag{1}
$$
In particular $g r_s\le e+D\sum_{m>s}E_m$. Full terminal regret means
regret against every pure deadline, including literal Never, hence
also every mixed behavioral reply. No tail is chosen off path.

To see this, copy the prescribed prefix before making a conditional
deviation. This bounds every conditional upper-price regret by
$e/r_s$. Only $j$ changes row. On the restart put
$c_m=\Pr(D_n=D_p=m<D_o\mid\text{reach }s)$ for $m\ge s$, with the $D_i$
now denoting the remaining independent clocks. A pure deadline $t$ of
$j$ earns the price coefficient $B(t)=\sum_{s\le m\le t}c_m$; this
formula includes Never as its rightmost endpoint. The honest coefficient
is $\bar B=\sum_{m\ge s}c_m\Pr(D_j\ge m\mid\text{reach }s)$.
Thus $\bar B-B(t)\le\sum_{m>t}E_m/r_s\le\sum_{m>s}E_m/r_s$.
The price change adds exactly $D(\bar B-B(t))$ to the old regret of
this test, proving (1). The weak inequality $m\le t$ includes the
actual $jnp$ coalition on a simultaneous quit by $j$. It is essential
for obtaining the strict later-date sum on the right of (1).

Consequently, if an upper-price $e_k$-equilibrium sequence admits
restarts $s_k$ with $e_k/r_{s_k}\to0$ and
$\sum_{m>s_k}E_m/r_{s_k}\to0$, the same restarts prove a signed
uniform-equilibrium payoff at **every** fixed lower price. Compactly
extract a target at that price and apply the
[original terminal criterion](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean),
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`.
One exact terminal Nash calendar at the upper price suffices if it has
finitely many reached pair opportunities of positive $E_m$: restart
on the last such date or on the initial date if there are none. This
allows positive pair mass before and at the chosen restart, and also
arbitrarily many joint $n,p$ dates on opponents' calendars after $j$
has already stopped. In particular a sure $j$ opening extends downward.
A sure opening by a rival extends both ways: $B(t)$ is constant on
all its possible deadlines when $n$, $p$ or $o$ is sure at the first
date. For the sure branch the qualification concerns the prescribed
actor; after a sole $j$ refusal one must keep its actual punishment
tail. A bound on the number of material dates uniform in accuracy also
suffices, by the quantitative conclusion below.

## Successive paid pair dates if the lower price fails

Suppose $g>0$, put $\delta=g/(2D)$ and $c=\delta^2$, and take $e$
arbitrarily small. Existence at $Y_1$ gives $g\le D$ from (1) at
the initial date. Every restart with $r_s\ge 2e/g$, $r_s>0$, gives
$$
  \sum_{m>s}E_m\ge\delta r_s,\qquad r_{s+1}\ge\delta r_s.
$$
Thus every individual conditional Wait probability there is at least
$\delta$. On that restart, independence of the two rival clocks and
Cauchy–Schwarz give
$\sum_{m>s}\sqrt{E_m/r_s}\le
\sum_{m>s}\sqrt{\Pr(D_n=m)\Pr(D_p=m)}\le1$, where the two probabilities
in the last sum are conditional on the restart. Some single $m>s$
has $E_m\ge c r_s$ and $r_m\ge c r_s$. A positive supremum of the
summable sequence of atom masses is attained. For every integer
$k\ge1$, $e\le(g/2)c^k$ guarantees at least $k$ successive such dates
on this very upper-price calendar, starting at $s=1$ and restarting
on the selected date each time. At each selected date the conditional
$n,p$ hazards are at least $c$ (as $r_m\le r_s$); both are at most
$1-\delta$. In addition $o$ waits with probability at least $c$ there
because it is absent from the marked exit. In the exact Nash case
every selected date is reached with positive probability and the
procedure iterates indefinitely. For finite error this also gives
$r_\infty\le e/g$ by taking $s\to\infty$ in (1).

Both paid actors at a selected date are approximately indifferent
between Quit and Wait followed by the actual prescribed child. Indeed,
the two pure local corrections have regret at most $e/r_m$ at the
upper price. Since each action is prescribed with probability at
least $\min(c,\delta)$, the difference of its two branch values has
absolute value at most $e/[r_m\min(c,\delta)]$. Rows $n,p$ are
unchanged at the supplied lower price; both equalities hold on that
one child, in the original signed units. All three unchanged rows
obey on every materially reached tail. No finite mass contradiction
follows because the initial reaches of successive funded dates may
decay geometrically. When one takes different upper-price equilibria
at different accuracies, an infinite exact law is not asserted.

There is also an ordered restriction on the debtor's true
lower-price cap. At any such restart, whenever $e/r_s<g$, one of the
four lower-price debts is at least $g$ and the other three are at
most $e/r_s$. For every lower-price $a$-optimal pure reply $t$ by
$j$ we therefore have
$$
 \Pr(t<D_n=D_p\le D_j,\ D_n<D_o\mid\text{reach }s)
             \ge(g-a-e/r_s)/D .
$$
A cap-optimal advance may be implemented by replacing the honest
private deadline $D_j$ by $\min(D_j,t)$. Discarding its opposite
half loses at most $e/r_s$ in lower-price payoff: on $D_j<t$ the
replacement by $t$ is a delay, has nonnegative price coefficient
change, and its gain at $Y_0$ is bounded by the upper-price incentive
inequality for the privately selected delay $\max(D_j,t)$. This
argument involves an actual unilateral mixture on the same rivals.

At a compact positive price-gap maximum the conditional-debt method
in [the crossed-pair analysis](CODEX_CLASS_ATTACK__ONE_DEBTOR_AT_A_CROSSED_PAIR_PRICE_MAXIMUM.md)
allows two minimizing laws on opposite sides. Its scalar zero-slope
argument does not force the two laws to have the same opponents. The
quadratic support from [the common-raise argument](FIN4_GLOBAL_MIDDLE__PARTICIPATION_PRICES_MOVE_THE_FUNDED_OPENING_OR_ITS_REACHED_TAIL.md)
is for a different parameter, at selected raise prices. Formula (1)
uses the actual upper-price profile against one fixed failing lower
price and avoids any identification of minimizing laws.

## The exact loss on a proper stationary exterior

On an upper-price stationary terminal equilibrium with $j$ proper
and positive rival absorption, all of $j$'s pure deadlines earn the
same upper-price payoff. This follows either from mixing with
strictly positive mass at each finite date and taking the finite
deadline limit, or from stationary Bellman indifference. Let
$A=q_nq_p(1-q_o)$ and $H=\prod_i(1-q_i)$. The honest coefficient
is $A/(1-H)$, and the smallest deadline coefficient is $A$ on
the first date. Consequently the **exact** full maximum regret at
the supplied lower price is $D A H/(1-H)$, and every conditional
restart has the same regret. Equality holds in (1) when $e=0$.
On the positive rank-one exterior $Y_1=M$ in the
[two-tail construction](GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR.md),
$M q_i\to b_i>0$ and $Gb+e_j b_n b_p=0$. For every fixed $Y_0$
this gives the strictly positive limiting loss
$$
       b_n b_p/\sum_i b_i=-1/(\mathbf 1^TG^{-1}e_j).
$$
The upper-price terminal mass of the designated pair or triple goes
to zero, but multiplying by the actual price change leaves a positive
debt on this explicit family of calendars. This calculation applies
to the positive fully proper branch whenever $-G^{-1}e_j\gg0$;
it makes no assertion about the existence of other paying calendars.
