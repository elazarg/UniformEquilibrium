# Three triangle revisers and one fixed fourth clock in W19

Fix any four finite-support clocks in native W19, fix owner 3's actual clock throughout, and choose any gain threshold $d>0$ (for the global application take $d=m/2$). There is a finite unilateral response procedure on this same calendar. It reaches a point with all three triangle owners' **full** debts at most $d$, or produces one of the timing contacts below with a positive explicit probability. It excludes a recurrent directed improvement cycle made solely of clean crossings on triangle $012$. It allows contacts involving a withdrawal comparison and does not assert that the fixed fourth player's debt decreases.

Let $M>0$ bound absolute rewards. On each triangle edge $(i,j)$ take positive weights $w_i,w_j$ of sum one with $w_i G_{ij}=-w_j G_{ji}$. Write $e>0$ for the smallest of the six weights. Use
$$
 \tau=\min(1/4,d/(8M)),\qquad \xi=\min(\tau,ed/(64M)).
$$
Let $H$ be the last finite date with $\Pr(T_3\ge H)\ge\tau$, and let $L$ be one date after every original support (and after $H$). Call dates through $H$ live here and use $L$ as the late choice. Any pure response later than $H$, including Never, earns within $2M\tau$ of playing $L$, because the fixed fourth absorbs by $H$ except on a set of probability less than $\tau$. Whenever a triangle owner has true debt greater than $d$, choose such an owner and play its best pure deadline among the dates through $H$ and $L$. It gains more than $d-2M\tau\ge3d/4$. Use fixed tie breaking for owner and deadline. Only a finite number of profiles can appear: each coordinate keeps its original marginal or has switched to a pure date in this finite menu. Stop at the debt target or extract an actual periodic orbit. Each step on the orbit is a genuine strict improvement in the full game. The menu is only used to select the revision.

## Contact tests on a recurrent orbit

If precisely two triangle owners revise on the orbit, their two other rivals are held fixed (one could retain an original mixed marginal). For a chosen orientation of this pair, test each step by the second owner against withdrawal of the first from its current clock to $L$. Use the [rectangular contact event](ASTRA_CROSSING__A_THIRD_CLOCK_OR_A_RECIPROCAL_W19_TRIANGLE_RESPONSE.md): the actual mover's before/after interval and the withdrawal interval are nondegenerate and intersect, the earliest unchanged rival is not earlier than the intersection, and it lies in the intersection or two endpoints of different intervals coincide. A probability at least $\xi$ suffices. Only one reviser is impossible on a periodic orbit of strict improvements since its opponents never change.

If all three revise on the orbit, all three are pure there. Permit the following tests:

1. Two chosen live dates coincide at a visited profile. The fourth survives to this date with probability at least $\tau$. Withdrawing the remaining triangle player to $L$, if it stops earlier, exposes that tie.
2. At a profile with a single live triangle player at date $t$, the fourth has atom $\Pr(T_3=t)\ge\xi$.
3. For an actual reviser's clock change, compare one other triangle player's current deadline with withdrawal to $L$, leaving the last triangle player and owner 3 exactly as they stand. The rectangular contact has probability at least $\xi$.

In particular a third clock in an interval is not necessarily a simultaneous quitting coalition under the unmodified prescription.

## Pair increments with the third triangle clock fixed

For a pair with current laws $X,Y$, suppress the other clocks in $u_i,u_j$ and use
$$
 P(X,Y)=w_i[u_i(X,Y)-u_i(L,Y)]
       +w_j[u_j(L,Y)-u_j(L,L)].
$$
For an $i$-revision its change is exactly the weighted own improvement. For a $j$-revision its difference from the weighted improvement is $w_iK^i-w_jK^j$ on the *one* rectangle comparing $L$ with $X$ and the old with the new $Y$. Off rectangular contact, both gains are the opposite singleton coefficients times the same signed strict interlacing indicator. The weight equation cancels them. On contact each rectangular difference is at most $4M$ in absolute value. Thus if the contact probability is below $\xi$, the potential increases by more than
$$
 3ed/4-4M\xi\ \ge ed/2 .
$$
This rules out the two-reviser cycle. The construction uses one actual revision at a time, even when the fixed rival has a mixed clock.

## Order changes force a singleton seam

Suppose there are three revisers and none of the stated contacts. Their chosen live dates are distinct at every visited profile. If a mover has two unchanged live rivals at dates $b<c$, a step staying later than $b$ at both endpoints changes no payoff, whatever owner 3 does. A step going from earlier than $b$ to later than $c$, or in reverse, triggers test 3: withdraw the rival at $b$ to $L$. The two intervals contain $[b,c]$. The earliest unchanged rival $\min(c,T_3)$ is in their intersection whenever $T_3\ge b$, with probability at least $\tau$. Endpoint equalities at either live rival date were already covered by test 1.

Consequently a transition between two and three live players is impossible. Entering or leaving the third live position without passing both live rivals leaves the actual earliest player unchanged at both endpoints and yields no gain (unless the mover was or becomes earliest, which passes both). Within the three-live region a change of latest label must either pass both other players or leave the earlier unchanged player ahead at both endpoints. The latter has zero gain. Thus the latest player would remain fixed: changing its date while it remains latest has zero gain as well. A periodic orbit with all three revising must therefore stay in the region with at most two live players. In the two-live states the pair of labels cannot change without an intervening state with at most one live, since a single coordinate moves. An orbit without such a state would again have a fixed pair.

Divide the cyclic path at *every* state with at most one live player. Each intervening nonempty stretch uses at most one fixed pair of potentially live labels: the third stays at $L$. A one-step move between an empty and a singleton state may use either pair containing that label. On each stretch the pair potential just proved increases by more than $ed/2$. At an empty state it is zero. At a lone-$i$ state its value is $w_i f_i(t)$, for whichever chosen pair, with
$$
 f_i(t)= -G_{i3}\Pr(T_3>t)
          +[Z_i(\{i,3\})-G_{i3}]\Pr(T_3=t).
$$
Indeed playing $L$ alone against 3 earns $G_{i3}$, while the live date pays zero on preemption and its joining reward at a tie. Absence of test 2 gives $f_0(t)\ge-2M\xi$ and $f_1(t),f_2(t)\le2M\xi$ by the three signs in column 3.

Order the seam types from low to high as $\{1,2\}$, empty, $\{0\}$. No stretch can decrease this level: the potential increase of any downward stretch is at most $4M\xi<ed/2$. A cycle would stay on one level. For lone 0 the value $f_0$ itself then strictly increases over every stretch. Consecutive empty seams cannot bound a strictly increasing stretch. For lone 1 or 2, fix their mutual pair weights once. Between different labels the intermediate pair must be exactly $12$, so its weighted seam value strictly increases. Between equal labels the same owner's unweighted $f_i$ strictly increases regardless of the other member of the intermediate pair. Thus the $12$-weighted seam value strictly increases around the purported cycle, also impossible.

No common positive weights on the whole triangle were assumed. In canonical magnitudes a global clean-rectangle potential of this weighted exact form would require $ABC=abc$. Even the sign of $ABC-abc=\det G_{012}$ is not fixed by the hard singleton screens. In canonical order take rows $0=(0,3,-1,-2)$, $1=(-3,0,2,1)$, $3=(-3,2,1,0)$. Rows $2=(1,-1,0,1)$ and $2=(1,-3,0,3)$ give determinants $3$ and $-3$ respectively. Both pass the axis test and have no continuous triangle path under the [exact census tests](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py). The seam argument instead uses the fourth singleton column and private ordering. At $d=m/2$ the stopping branch makes the fourth player carry debt at least $m+\epsilon$ by compactness and four-way balance; on the other branch the specific contacts still have arbitrary higher rewards. Neither branch settles the unrestricted W19 class.
