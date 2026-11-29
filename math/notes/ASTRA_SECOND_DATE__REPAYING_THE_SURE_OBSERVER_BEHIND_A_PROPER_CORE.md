# Paying the sure observer after a proper W19 core opening

Consider a W19 sole-0 minimum of positive debt $m$, with a proper $02$ opening as in the [reached-suffix comparison](ASTRA_PROPER_PRICE__RETIMING_THE_DEBTOR_BEHIND_A_REACHED_CORE_OPENING.md). Assume $J_0>0$, $D=G_{20}-J_2>0$, $J_2>0$, and that the two waiting observers have strict opening guards. Suppose that on the immediately following *reached* date a single observer is sure and everyone else waits. It must be player 1: the assigned suffix payoff of 2 is negative by its mixed root indifference, whereas sole 3 gives $G_{23}>0$. Hence its suffix payoff is $G_{21}<0$, and the payoff of 0 is $G_{01}>0$. Write $s=(1-x)(1-y)$ for prescribed opening survival. By the reached-suffix comparison the opening heads of 0 are tied, and the conditional debt of 0 is $d=m/s>0$. The only profitable suffix change for 0 is to join 1 on this very date, with payoff $Z_0(01)=G_{01}+d$.

Add a probability $p$ of joining to player 0 on that date, retaining the sure 1 and the waiting 2,3. Use a common off-path punishment for 1, with cap $P_1$ the four-finite punishment infimum (through a compact minimizing sequence). The observed original sole-1 obedience already gives $P_1\le0$. The complete suffix guards of the three rivals are the affine inequalities
$$
 g_1(p)=p[Z_1(01)-G_{10}]-(1-p)P_1\ge0,\qquad
 g_k(p)=(1-p)[G_{k1}-Z_k(1k)]+p[Z_k(01)-Z_k(01k)]\ge0
 \quad(k=2,3).
$$
All are satisfied at $p=0$. The debtor's full cap stays $Z_0(01)$, and its debt is $(1-p)d$. Neither its offers nor the two waiting rivals' offers depend on the chosen punishment because 1 is sure.

**The sure observer can always be repaid for a small move.** If $Z_1(01)\ge G_{10}$ its guard holds throughout. Otherwise $Z_1(01)<G_{10}<0$, and a sure 0 on the first punishment date with 2,3 waiting gives player 1 exactly $G_{10}$ as its full cap. Thus $P_1\le G_{10}<0$, and its guard has positive initial slack. This uses a four-finite punishment by assigning the other waiting clocks later finite dates.

If $Z_2(01)<D$, preserving all three guards even for a small $p>0$ would strictly lower global sole-0 debt. Indeed the change leads to endpoint assigned payoffs $w_0=G_{01}+d$, $w_2=Z_2(01)$. While the three guards hold the two opening hazards can be set as in the [priced retiming proof](ASTRA_PROPER_PRICE__RETIMING_THE_DEBTOR_BEHIND_A_REACHED_CORE_OPENING.md), with strictly feasible observer head guards by continuity. Replacing the old punishment after sure 1 at $p=0$ keeps every suffix payoff and cap unchanged, including the zero cap of 1. Therefore in this low-price case there is a $k\in\{2,3\}$ such that
$$
 Z_k(1k)=G_{k1},\qquad Z_k(01k)>Z_k(01).
$$
This identifies both a binding singleton join and its strictly profitable reversal at a specified coalition. On a table avoiding these two singleton equalities, this particular minimizing source forces $Z_2(01)\ge D$.

**A second guard must fail by a known hazard.** This claim applies at every price. Intersect the three suffix guards on $[0,1]$, obtaining $[0,p_*]$. On this whole interval the *suffix by itself* is a legal sole-0 competitor. Thus $(1-p_*)d\ge m$, giving $p_*\le 1-s<1$. Some affine guard $g_j$ has negative slope, vanishes at $p_*$, and has $g_j(1)<0$ with
$$
 -g_j(1)\ge \frac{s}{1-s}g_j(0).
$$
If $j=2$ or 3, it strictly wants to join coalition $01$. If $j=1$, then $Z_1(01)<G_{10}$. At a sure-0 opening both 1 and 2 now strictly prefer Wait, the latter because $J_2<G_{20}$. Thus failure requires $Z_3(03)>G_{30}$. Otherwise a solitary sure 0 gives a zero-debt limit: punish a withdrawal by 0 using a sole rival 2 uniformly distributed over the next $n$ dates, with the other rivals later. Against any deadline, a tie with 2 has mass at most $1/n$, a prior solo 2 pays $G_{02}<0$, and an early solitary quit pays zero. The withdrawal cap has limsup at most zero. This explicitly supplies all full caps at the alternative opening.

The result uses a reached second date with exactly one sure participant and strict first-date entry guards. A proper solitary observer or a second date shared by multiple participants can expose different continuations under the same clock change. The actual-rival theorem does not exclude those cases.
