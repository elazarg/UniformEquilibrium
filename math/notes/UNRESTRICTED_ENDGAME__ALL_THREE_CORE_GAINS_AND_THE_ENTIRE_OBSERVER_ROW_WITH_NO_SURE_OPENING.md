# All three core gains and the entire observer row with no sure opening

Use roles $o$ and three cyclic core players. In each core row $h$
its adverse rival $a$ gives centered singleton receipt $-1$, its
favorable rival $f$ gives $2$, and $o$ gives $-1$. Every higher
passive receipt in every core row is $-100$. The seven core joining
increments, indexed by rival sets, are
$$
 d_h(a)=M_h,\quad d_h(f)=-1,\quad d_h(af)=-1/1000,\qquad
 d_h(o)=d_h(oa)=d_h(of)=1,\quad d_h(oaf)=1/1000 .
$$
The three $M_h>0$ are independently arbitrary. Own levels in the
core are arbitrary. **All fifteen observer coordinates are free
subject only to its seven joining increments being strictly
negative.** These coordinates are four singleton receipts, four
higher passive receipts and seven joining increments. In particular
no observer magnitude, singleton comparison, passive price or row
factor precedes the gains. Neither direction nor multiplier of the
negative observer joining vector needs calibration. This contains
the two printed W1 and W15 singleton matrices when their observer
singleton rows are selected.

At every one of these original signed tables there is a stationary
equilibrium with all three children proper and the observer quiet or
proper. No profile with a sure opening can have arbitrarily small
terminal regret at that fixed table. The theorem covers a fiber of
eighteen coordinates in the same strict joining word, with an
additional three signed core own levels free. Its no-sure property
also holds for the cases in which another mechanism could pay the
game.

## All sizes on one core rectangle

Write $c=1/1000$, $t$ for observer odds, $s,y$ for the adverse and
favorable odds in one row, and $m_t(s,y)$ for the conditional
passive mean. Its physical stationary residual is
$$
 F(s,y,t)=(M_h+t)s+t-(1-t)(1+c s)y-m_t(s,y).
$$
For $0\le t\le1$ the passive mean is no larger than
$$
 m_0(s,y)=(-s+2y-100sy)/(s+y+sy).
$$
Indeed, conditional on $o$ quitting, the mean is
$-100+99/[(1+s)(1+y)]$. The corresponding mean without $o$ is
$-100+(99s+102y)/(s+y+sy)$, and
$(s+y)(1+s)(1+y)\ge s+y+sy$. The contact residual at $t=1$ is
strictly positive everywhere: its passive numerator is
$-1-101s-98y-200sy$ and its joining polynomial is nonnegative.

Let $M$ be the largest core gain and order the other two contacts
first, so their adverse-to-favorable coordinates are $(z,s),(s,x)$,
and the largest-gain row reads $(x,z)$. Choose the lower cut
$z=1$. Suppose the first two true contacts vanish there. The first
one gives
$$
                 s>1/10,\qquad (1-t)c s\le c(M+102).
$$
In fact for $s\le1/10$ its cost is at most $.1001$ and its conditional
mean at most $(-1-98s)/(1+2s)\le-1$. For the upper bound, use
$m_t\ge-100$ in the equality
$(1-t)(1+c)s=M_j+2t-m_t$.

If $x\le1/10$, the second mean obeys
$$
 -m_t(s,x)\ge [1+(100-2/s)x]/[1+(1+1/s)x]
                      \ge (1+80x)/2.1 .
$$
Consequently the second contact forces
$(1+.001(M+102))x\ge(1+80x)/2.1$, hence $.001Mx\ge1/2.1$.
The third residual exceeds zero because the passive mean is at
most $2$ and the cost is at most $1+.001x$. If $x\ge1/10$, its
passive mean is at most $(2-101x)/(1+2x)\le-6.75$. For $M\ge c$
its net joining polynomial is at least $-1$. For $M<c$, the second
contact gives
$$
 (1-t)c x\le c[(M_k+t)s+t+100]/(1+cs)
                    \le M+1+.101 .
$$
This again pays the third residual strictly. These estimates show
$F_i(x,1,t)>0$ on the whole cut whenever the other two true contacts
hold, at **every** triple of positive gains.

Apply the [projected cyclic rectangle](UNRESTRICTED_ENDGAME__THREE_SIGNED_SINGLETON_JOINS_AND_AN_ARBITRARY_OBSERVER_ROW.md#raw-finite-box-criterion)
with this cut. Select a large $U$ after receiving the actual observer
row and gains. For $\max(z,s,x)\ge U/2$ its joining polynomial is
at most minus the smallest absolute observer singleton join times
that maximum; every other term is nonpositive. Thus its true residual
is strictly negative there, independently of the two smaller odds.
At $t=0$ a core row satisfies
$F\le M_h s-(1+cs)y+100$, so $F<-1$ for $y\ge U/2$ uniformly in
$s\ge0$ by increasing $U$. For nonnegative $t$ and $s>0$,
$m_t(s,0)\le-1$ and hence $F(s,0,t)>0$. Compactness first supplies
a small lower bound $\rho_s>0$ on the favorable face of row $j$,
uniformly for $z\in[1,U]$, then a small $\rho_x>0$ on the
favorable face of $k$, uniformly for $s\in[\rho_s,U]$. Use
the continuous projected update from the cited proof on
$[1,U]\times[\rho_s,U]\times[\rho_x,U]\times[0,1]$. On the top
the true contacts cannot vanish, on the outer collar the observer
strictly waits, and at $t=0$ the modified residuals equal their true
values. At every remaining fixed point the first two contacts vanish
and the lower cut computation excludes $z=1$. Hence all three
core contacts hold at finite positive odds, and the observer's
actual inequality or equality holds. Against any unilateral
deviation the stationary rivals absorb geometrically. The fixed
terminal law therefore supplies an original signed uniform payoff.

## The same tables exclude sure openings

At a sure observer date, each child's gain from also quitting is
strictly positive for every possible set of other core quitters,
because each of its increments at rival sets containing $o$ is
positive. Hence in a limiting low-regret sure product all three must
quit surely. The observer then strictly prefers withdrawal since
$d_o(C)<0$, independently of any child continuation. If a core
player $h$ is sure, the observer strictly waits because every
possible rival set is nonempty and every observer join is negative.
The core recipient for whom $h$ is favorable strictly waits, since
its two possible increments against this sure donor are $-1,-c$.
The other child then strictly joins by its positive $M_u$, leaving
the original donor facing only its favorable donor and preferring
to withdraw. That withdrawal also faces a sure rival. These
comparisons use only finite original joining increments and
persist along sequences by compactness of first-date products:
once a limiting rival is sure, the continuation after refusal
has vanishing coefficient and bounded payoffs on that fixed table.
Thus every sequence with some sure opening has terminal regret
bounded away from zero.

## An open choice of higher core data after the supplied singleton matrix

It suffices for each adverse singleton to be negative and
$G_{ho}\le0$ for all three core rows. The favorable singleton
receipts may be arbitrary finite numbers. First scale each core
row positively so its adverse comparison is $-1$; write its
favorable and observer comparisons as $f_h,-g_h$, with $g_h\ge0$.
Set $H=\max(1,\max_h|f_h|,\max_h g_h)$,
$A=100(1+H)$ and $d=1/(1000A)$. The following independent
intervals in these normalized units all work before any $M_h>0$
and before the fifteen observer coordinates:
$$
\begin{gathered}
 -2A<P_h(S)<-A\quad (|S|\ge2,\ h\notin S),\\
 .9<b_h=-d_h(f)<1.1,\qquad .9d<c_h=-d_h(af)<1.1d,\\
 .9<d_h(o),d_h(oa),d_h(of)<1.1,\qquad
 3.9d<d_h(oaf)<4.1d .
\end{gathered}
$$
Unscale each row to get intervals directly on the supplied matrix.
Positive scaling preserves every incentive and restores an original
signed payoff. In particular arbitrary numerical W1 and W15
singleton matrices in the specified roles qualify, regardless of
whether they already admit a universal singleton producer.

Here are uniform checks for this open set. Use the rectangle of the
previous proof with top $T=2$ and the same distinguished cut $z=1$.
At the top the joining coefficients in $x,y,xy$ are all positive
and the passive numerator is strictly negative at positive core
odds: its four terms have coefficients $-2g_h$,
$-1+2P_h(oa)$, $f_h+2P_h(of)$, $P_h(af)+2P_h(oaf)$.
At all $t$ the conditional mean is between the mean without $o$,
$m_0$, and the one conditional on $o$ quitting. The latter is
at most $-A$ times the chance at least one core rival quits.
At $y=0,x>0$ both means are strictly negative. The projected
rectangle therefore has its two small favorable faces, and the
upper collars still work from $b_h,c_h>0$ and the observer's
negative joins.

At the first two contacts on $z=1$, one has $s>.1$: at $s\le.1$
the mean without $o$ is at most $-1/1.2$, the other mean is at most
$-A/2$, and the possible joining losses total at most
$.1(1.1+1.1d)$. If $t\le.5$ the coefficient of $s$ in the first
contact cost is
$b_j-td_j(of)+c_j-td_j(oaf)>.34$. Consequently
$s\le3(M+2A+2)$. For the second contact with $x\le.1$ we have
$$
 -m_t(s,x)\ge (1+.5Ax)/2.1 .
$$
Indeed the mean without $o$ satisfies the bound using
$A-f_k/s\ge A-10H\ge .5A$ and $1+(1+1/s)x\le2.1$;
the conditional-on-$o$ bound follows from
$A/11\ge(1+.05A)/2.1$. At $t\ge.5$ the cost coefficient of
$s x$ is nonpositive, so the contact would require
$1.1x\ge(1+.5Ax)/2.1$, impossible. At $t\le.5$ it instead implies
$$
 [1.1+3.3d(M+2A+2)]x\ge(1+.5Ax)/2.1,
 \qquad 3.3d Mx\ge1/2.1.
$$
This makes the third residual strictly positive since its unpriced
mean is at most $H$ and its cost at $z=1$ is at most $1.1+1.1dx$.

When $x\ge.1$, the third mean is at most $-A/20$: the estimate
without $o$ follows from
$[(1+A)x-H]/(1+2x)\ge[(1+A)-10H]/12$, and with $o$ the chance
of a rival quit at odds $z=1$ is at least one half. If $t\ge.5$ or
$M\ge 1.1d$, its net joining polynomial is at least $-1.1$.
Otherwise $s\le7A$. The coefficient of $x$ in the second contact
cost is at least $.35-1.15d\,s>.34$, so
$x\le3[(M+.55)s+.55+2A]<22A$.
The remaining $1.1dx$ loss is then less than $.025$. These are
strict inward comparisons uniformly over the entire open family.
The no-sure proof applies literally, as it only used signs of joins.

## Matching the two printed strict words and their finite countertests

In the [strict-word edge convention](../experiments/FIN4_MATCHED_CHORD_PARTIAL_WORDS.py)
the word is **77372135** for W1 roles $(o;C)=(0;123)$ and
**149217788** for W15 roles $(1;023)$. For a directed edge
$(S,S\cup\{i\})$ its bit is positive exactly when $i$ is a core
player and either $o\in S$ or $S$ is the singleton of the next
cyclic core donor. This gives the two integers directly by summing
$2^k$ over the corresponding entries of `cube(4)`. The printed
observer's foreign singleton comparisons are $(-1,-1,3)$ on W1
in cycle $123$ and $(-1,1,1)$ on W15 in cycle $023$. These are
monetary inputs; they do not change the joining word.

Stationary existence cannot cover this whole word, even at the
printed core singleton values. Keep the same joining signs, set
the core double-rival passive prices to $1$, take $b_h=c_h=.1$,
give $o$ zero higher passives and all joins $-L$, and take
$L$ large. The [small-gain solo example](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#a-four-gain-transition-from-singleton-exits-to-compulsory-collisions)
has all $M_h=.05$ and requires nonstationary play at the printed
W1 game. Its [finite two-date example](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#a-two-date-equilibrium-inside-the-mixed-region)
has $M_1=M_2=.01$, $M_3=110/19$, no stationary or sure opening
solution, and a physical pair-13 then solo-2 equilibrium.
That example also excludes the source's subdivided three-solo
calendar. Both examples have the *identical* literal W1 word
77372135. In the contrasting negative-price core region above
every supplied game has a stationary solution and still excludes
every sure opening. No conclusion on arbitrary core monetary
entries in these strict words follows from the rectangle.

## An exact stationary test at arbitrary core prices in the same strict word

Return to the cyclic W1/W15 core sign assumptions
$G_{ha}=-k_h<0$, $G_{hf}=f_h>0$, $G_{ho}<0$. Suppose
$\prod f_h>\prod k_h$, $v=-G_C^{-1}G_{Co}\gg0$ and
$G_{oC}v>0$. These hold at both printed tables and at all potentially
failing magnitudes of either of their stated role placements: the
cyclic inverse is strictly positive, and the Schur identity gives
$G_{oC}v=\det G/\det G_C>0$. The claims below also apply directly
whenever the numerical hypotheses hold.

Fix **arbitrary** core higher passive receipts and every core joining
magnitude in the strict word above. Thus $M_h>0$,
$d_h(f)=-b_h<0,d_h(af)=-c_h<0$ and all four joins in every core
row at rival sets containing $o$ are positive. Fix all eight observer
monetary coordinates and fix its negative joining direction $(-a_S)$.
Vary its common magnitude $L>0$, so $d_o(S)=-La_S$.
With at least one strictly positive original own singleton, the
following dichotomy is exact for all sufficiently large $L$.
If all own singletons are nonpositive, AllNever itself pays and
there is no such stationary obstruction.

For $x>0$ let $T_h(x)$ be the unique strictly positive root $y$ of
$$
 (M_hx-(b_h+c_h x)y)[x+(1+x)y]
             =-k_hx+(f_h+P_h(af)x)y .
$$
Compose the three functions in cyclic adverse-to-favorable order to
obtain $S$. Extend $S(x)/x$ at $0$ by $\prod k_h/\prod f_h$
and at $\infty$ by zero. Let $K$ be its maximum on this compactified
half-line. The test uses only the three passive receipts $P_h(af)$,
the nine designated core joins and the six foreign core comparisons.

* If $K\ge1$, every sufficiently large $L$ has a signed stationary
  equilibrium with all three core players proper and $o$ quiet.
* If $K<1$, there are $e>0,L_0<\infty$ such that at every
  $L\ge L_0$ **every stationary profile**, including profiles with
  zero or unit hazards, has full terminal regret at least $e$.
  Every profile with a sure opening also has positive regret bounded
  away from zero at each such fixed table, by the sign comparison
  above. Any uniform-equilibrium payoff in this region therefore
  requires genuinely nonstationary nonsure approximations.

For the scalar test the quadratic has a strictly positive constant
and strictly negative leading coefficient. The root is continuous,
bounded by $M_h/c_h+H/b_h$ for a fixed passive bound $H$, and
$T_h(x)/x\to k_h/f_h$ at zero. For the last assertion substitute
$y=xw$ and divide by $x$. The limiting equation is $f_h w=k_h$
with nonzero derivative, and its local positive branch is the unique
positive root. As both endpoint ratios are below one, a positive
fixed point exists exactly for $K\ge1$. At such a point, the
observer's finite passive mean eventually dominates its joining
polynomial, which tends to minus infinity. All core contacts hold.
The unbounded-horizon signed conclusion follows by geometric
absorption after any unilateral deletion.

To prove the second claim, suppose there are $L_m\to\infty$ and
stationary hazards $q^m$ with maximum full regret tending to zero.
Pass to a limiting product. For a player with rival blank probability
$H_i<1$ put $D=1-\prod_j(1-q_j)$ and let $Q_i$ be its first-date
forced payoff, $m_i$ its conditional passive mean. All monetary
values here are centered: rival absorption is geometric when
$H_i<1$. Its honest payoff is the convex combination of $Q_i,m_i$
with weights $q_i/D,(1-q_i)(1-H_i)/D$ respectively. Its full cap
is their maximum. These identities also cover quiet and sure
actions when there is an active rival.

If some core hazard has a positive limit and the observer also has
a positive limit, the observer's $Q_o$ tends to minus infinity:
its rivals' nonblank probability is bounded below, every joining
increment is at most $-L_m\min a_S$, and passive receipts are
fixed. Since its weight on this offer is at least $q_o$, this
contradicts vanishing regret. If only the observer has a positive
limit, a quiet core rival facing that donor alone gains tending to
$q_o d_h(o)-(1-q_o)G_{ho}>0$ from immediate quitting, again
impossible. At a nonblank limit the observer must therefore be
quiet and at least one core hazard positive. One solitary core
donor is invaded by its adverse recipient by the same calculation.
With at least two positive core hazards, every core row faces
positive rival absorption and its regret passes continuously to the
core-only limit. A sure core row is excluded by the two signed rival
comparisons in the preceding no-sure argument. Two proper core rows
are impossible because one faces a favorable donor alone and gains
by waiting: $(1-q_f)G_{hf}-q_f d_h(f)>0$. A three-proper limit
would give a fixed point of $S$.

It remains to exclude a blank limit, where stationary payoff need
not be continuous. Exact AllNever has positive regret by the own
singleton assumption. For the others normalize the hazards by their
sum and take a simplex limit $w$. If just one $w_i=1$, there is a
different core row whose comparison with that donor is strictly
negative: choose any child if it is $o$, or its adverse recipient
otherwise. Against this row its conditional passive mean tends to
that negative comparison. Its weight on waiting tends to one and
its forced offer tends to zero. Thus each $w_i<1$. For any core
row we now have $Q_h\to0$,
$m_h\to(Gw)_h/(1-w_h)$, and weight on $Q_h$ tending to $w_h$.
Vanishing regret implies $(Gw)_h\ge0$, with equality whenever
$w_h>0$. If a core coordinate vanished, the row for which it is
favorable would force both its adverse donor and the observer to
have zero weight; continuing around the cycle contradicts the
simplex normalization. Thus all three core coordinates are positive,
$w_C=v w_o$ and $w_o>0$. The observer's passive mean tends to
$G_{oC}v/(\sum v_i)>0$. Its forced payoff has limit superior at
most zero, since every unscaled passive receipt is bounded and
every joining increment is negative. Its weight on that forced
offer tends to $w_o>0$. This is the final contradiction.

This equivalence describes the stationary obstruction at actual
finite prices after the observer-loss threshold, including ties
$K=1$. It does not say that every $K<1$ completion has a
nonstationary equilibrium. The explicit two-date and solo games
above show why an additional dynamic argument is needed there.

## Exactly when subdivisions of the cyclic three-player child pay

In the preceding high-$L$ setting keep all supplied numerical
values, including arbitrary signed own levels. On the proper
[three-player solo tour](../formalized/THREE_PLAYER_CYCLE_PASSIVE_ROW_EXTENSION.md)
let $p_h$ be the phase-$h$ hazard and $V_h$ the observer's centered
Never value at its start, so
$V_h=p_h G_{oh}+(1-p_h)V_{h+1}$. Write $u$ for the core player
whose adverse donor is $h$, and $v$ for its favorable recipient.
There are subdivisions of these phases with arbitrarily small
full terminal regret for all sufficiently large finite $L$ **if
and only if**
$$
                 V_h<0\quad\Longrightarrow\quad M_u\le k_u
                 \qquad\text{in every phase }h .               \tag{5}
$$
The hazards and the $V_h$ depend on singleton data only. No
core higher price enters this test, and the three child rows'
joining data against $o$ are irrelevant. This compares arbitrary
finite subdivisions with the same aggregate conditional hazards,
including the choice of leaving a phase unsplit.

At a step of unconditional mass $d$ after $s$ of the phase mass
has gone, its physical hazard is $d/(1-s)$. The adverse child's
unnormalized remaining Wait value is $k_u s$, the favorable child's
is $f_v(p_h-s)$, and the observer's is $V_h-G_{oh}s$. A forced
deadline on that step earns respectively
$(M_u-k_u)d,(f_v-b_v)d,(G_{oh}-La_h)d$ in the same units.
The mixing donor receives centered zero either way. These formulas
test the actual conditional stopping payoff. For necessity, start
at a bad phase with $V_h<0$ and $m=M_u-k_u>0$. Its first date
has $s=0$ and must have both $md\le o(1)$ and
$(G_{oh}-La_h)d\le V_h+o(1)$. They conflict at every fixed
finite $L$. Even an empty initial date would already give a
profitable observer deadline. Each fixed phase has uniformly
positive reach during the first tour independently of its
subdivisions, so the comparison gives strict original regret.

For sufficiency, at a negative phase use a single step $p_h$.
The adverse and favorable children obey and
$(G_{oh}-La_h)p_h\le V_h$ at sufficiently large $L$. At a
nonnegative phase put $m_+=\max(M_u-k_u,0)$ and choose
$0<\alpha<1/4$ with $m_+\alpha\le k_u$. For the early half
of the implementation take successive pieces $d=\xi+\alpha s$,
stopping the first time $s\ge p_h/4$. For all small $\xi>0$ this
happens after finitely many steps with $s\le p_h/2$. The adverse
excess is at most $m_+\xi$. Enlarge $L$ until
$A_h=La_h-G_{oh}>0$ and $A_h\alpha\ge\max(G_{oh},0)$.
Then the observer's inequality holds on every early step. In the
remaining mass choose equal pieces between $d_*$ and $2d_*$ with
$d_*>0$ sufficiently small compared with $p_h$ and
$k_up_h/(1+m_+)$. This pays $m_+d\le k_us$. The observer is
paid when $A_hd_*\ge|V_h|+|G_{oh}|$, a further finite condition
on the same fixed $L$. The favorable child pays every step from
$p_h-s\ge d$ and $b_v>0$. After division by $1-s\ge1-p_h>0$
the single-deadline error tends to zero. The exit-coalition law
is the same across subdivisions and every unilateral deletion
leaves geometric rival absorption over full tours. This gives
one signed target at all accuracies.

Thus at large $L$, on this entire strict word, $K\ge1$ or (5)
suffices from an original stationary or this cyclic source. If
both tests fail, these strategy classes genuinely leave a gap.
At the rational two-date W1 input above, the sole negative
observer phase begins with donor 1, its adverse recipient has
$M_3=110/19>1$, and the three-stationary-core test fails. The
two-date product supplies the missing physical stopping offers
there. The general three-player existence statement alone does
not guarantee a lower bound on rival absorption during a negative
observer phase of an arbitrary approximately optimal calendar.
