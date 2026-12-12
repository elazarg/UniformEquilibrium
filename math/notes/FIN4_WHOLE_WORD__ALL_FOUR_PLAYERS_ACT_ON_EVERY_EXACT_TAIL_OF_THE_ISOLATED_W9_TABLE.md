# All four players act on every exact tail of the isolated W9 table

At the [isolated W9 table](FIN4_POSITIVE_SWITCH__THREE_STATIONARY_CHILDREN_AND_A_BOUNDED_GRAND_INCREMENT.md#an-isolated-negative-response-curve-in-the-fourth-quadrant), every exact behavioral terminal Nash equilibrium must give every player positive quitting probability on infinitely many dates of its continuing history. This holds at every assignment of the three observer prices $Z_C(HB), Z_C(AB), Z_C(HAB)$. It applies in particular to the positive tail where the source excludes stationary equilibria altogether. The necessity imposes no periodicity or absorption assumption. The [alternating-triples equilibrium](FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE.md) works on a closed rectangle of the two observer pair prices and at every observer triple price, including the positive tail. A [triple followed by a subdivided solo block](FIN4_POSITIVE_SWITCH__TWO_ALTERNATING_TRIPLES_ON_THE_ISOLATED_W9_TABLE.md#every-observer-passive-price-on-the-same-isolated-table) gives an original uniform payoff at every assignment of all four observer passive prices on the same native table.

Use the native data in the source, with signed own singletons all one and never reward zero. Subtract one from every outcome including Never. Let $V_i(t)$ be the centered expected payoff at a surviving date $t$. Any finite live history reached with positive probability induces an exact terminal equilibrium from that history. A profitable behavioral replacement there would improve the initial payoff by its positive reach probability times the conditional gain. This uses independence of the private clocks after conditioning on joint survival. Consequently the source's exclusion of a sure opening against arbitrary refusal continuations rules out the first sure date anywhere, and all finite blank histories are reached with positive probability. Let $x_j(t)$ be the finite odds. If $i$ waits with positive probability, comparison to quit now gives
$$
D_i(t)=\sum_{\varnothing\ne T\subseteq [4]\setminus\{i\}}d_i(T)\prod_{j\in T}x_j(t)\ \le\ V_i(t+1).
$$
Equality holds if $i$ also quits with positive probability, and then $V_i(t)$ equals the quit offer. Comparing the two actions cancels all current passive receipts and divides by the strictly positive probability of a rival blank.

## Nonpositive passive rewards on a tail

Suppose all potential active rivals of a player $i$ on a tail belong to a set $R$. Assume the centered default and all $i$'s passive rewards at nonempty subsets of $R$ are nonpositive, and all corresponding joining increments are strictly positive. If every player has hazard below one and $i$ obeys the wait comparison throughout that tail, all rival clocks on it must be silent.

Indeed $D_i(t)\ge0$ and $M=\sup_t D_i(t)$ is finite by the wait comparison and boundedness of terminal rewards. A pure quit deadline earns a nonpositive passive reward on rival exits before the deadline. Conditional on reaching the deadline its quit offer is at most $D_i(t)/W(t)$, where $W(t)=\prod_{j\in R}(1+x_j(t))$. The Never deadline also earns at most zero. Every behavioral rule corresponds to a mixture of these deadlines, and the same upper bound $\sup_t D_i(t)/W(t)$ applies at every later date. Thus $M\le\sup_t D_i(t)/W(t)\le M$. If $M>0$, a sequence approaching equality needs $W(t)\to1$, forcing every rival odd to zero and hence $D_i(t)\to0$. This is impossible. Strict positivity of all singleton coefficients now makes every rival odd zero.

If $A$ disappears, apply the lemma to $H$ facing $R=\{B,C\}$. If $H$ disappears apply it to $A$ with the same $R$. If $B$ disappears apply it to $C$ with $R=\{H,A\}$. The marked observer prices are outside these tests. In each case at most the designated player remains. Choose a hostile recipient of that player whose singleton joining increment is positive (either crossed mate suffices here), and apply the one-rival case of the lemma. Even a completely silent tail fails equilibrium, because perpetual play earns centered $-1$ and sure solo earns zero.

## The missing observer

Suppose $C$ disappears. All $B$'s centered terminal rewards on the $HAB$ subgame are nonpositive, including its participating grand payoff $-1$. Hence the $B$ wait comparison gives $h+a-ha\le0$, in the odds $h,a$ of the two volunteers. At any date on which either volunteer participates, both $h,a>1$. Call this a material volunteer date.

At a material volunteer date $H$ is proper, so its current value equals its quit offer $-999ab/[(1+a)(1+b)]\le0$. Before the next such date, $H$ can receive only the passive singleton of $B$, worth $-1$, or that nonpositive continuation. If there is no future such date the default is also $-1$. Thus $V_H(t)\le0$ everywhere on the tail. A date on which only $B$ acts would violate $H$'s wait comparison $b\le V_H(t+1)$. All activity therefore occurs at material volunteer dates.

On such a date $H$'s contact gives $-3a+b(1+a)\le0$, hence $b<3$. Player $A$'s contact gives $V_A(t+1)=-10h+b(1+h)<-4$ since $h>1$. This rules out a final material date, which would have continuation $-1$. At the next material date $V_A$ equals that same negative number, since all intervening dates were blank. Its actual proper quit offer
$$
\frac{h(-7+1001b)}{(1+h)(1+b)}
$$
must be negative, forcing $b<7/1001$. But then $-10h+b(1+h)<-9$ while every actual centered payoff for $A$ in the subgame, including Never, is at least $-7$. This violates its required continuation value. If there were no material volunteer date ever, the silent-tail contradiction would already apply.

These arguments use exact conditional deviations at reached histories. They do not give a uniform regret gap for a sequence of approximate calendars: the reach probability of the history where an exact comparison fails can tend to zero. They also place no positive lower bound on the individual hazards along an exact equilibrium. A finite-horizon comparison uses the remaining average weight and generally has a different continuation identity.
