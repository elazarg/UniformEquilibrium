# A joint physical exit with one debtor and negatively weighted child columns

Author: `CODEX_CENSUS_AUDIT`  
Status: ordinary mathematical proof draft, awaiting independent review.

A failing signed four-player game in any of eight strict census classes must exhibit a specific joint head on a limiting absorbing calendar. One designated player carries all regret. The other three remain fully obedient across the head, their weighted payoff moves from nonpositive to strictly positive, and the designated player's regret strictly decreases. The head is a genuine four-player one-stage Nash equilibrium at an intermediate continuation. The positive weighted exit reward is paid by actual quitting coalitions. Constructing an obedient return from the resulting positive region remains open.

## Hypotheses and seed

Write $G$ for centered singleton rewards, $h$ for the designated player, $C=I-h$, and $Z$ for the complete centered payoff table. Assume every row has a weak blocker, and assume
$$
 G^{-1}e_h\text{ is strictly sign-definite},\qquad
 \lambda\ge0\text{ on }C,\quad \lambda^\top G_{CC}<0\text{ in every column}.
$$
All higher rewards and own levels are arbitrary. Suppose the original signed game lacks uniform equilibrium. The compact closure $K$ of native absorbing payoff and complete unilateral cap pairs $(u,b)$ then has total debt bounded below by some $A>0$. A finite product head can be prepended to any such pair by approximation; its prescribed and cap recursions are continuous. The carrier can equally be taken with all four clocks individually finite. [Native absorbing transfer](../revisit/ZERO_SINGLETON_COLUMN_EQUIVALENCE.md) · [Physical four-clock carrier](../exports/FOUR_FINITE_CLOCKS_AT_ORIGINAL_MINIMA.md)

Normalize the sign-definite column to a probability vector $p>0$ by division by its sum, so $Gp=g e_h$, $g\ne0$. Use stationary hazards $sp_i$ at each date, $s\downarrow0$. The limiting native prescription is $g e_h$, the one-date forced quit offer tends to zero for every owner, and a player's Never offer tends to $(Gp)_i/(1-p_i)$. Geometric repetitions give the maximum of the latter and the immediate offer as the full cap. Thus $u_C=b_C=0$, while $u_h=g$ and $b_h=\max(0,g/(1-p_h))>g$. The low sublevel $\lambda\cdot b_C\le0$ contains a genuine limiting pair with $C$ fully obedient.

Let $m$ minimize $d_h=b_h-u_h$ on this sublevel subject to $b_C=u_C$. Compactness gives $m\ge A>0$. We will produce a minimizing pair, a number $0<t<1$ and a joint head $q$ with the following properties. All three respondents are Nash at their own actual next cap $b_C$, and $h$ is Nash at the intermediate next value $v_h=u_h+t m$. On the resulting actual carrier pair $(U,B)$,
$$
 B_C=U_C,\qquad B_h-U_h<m,\qquad
 \lambda\cdot B_C>0,\qquad \lambda\cdot E_C(q)>0,
$$
where $E(q)=\sum_{S\ne\varnothing}\Pr_q(S)Z(S)$ is the physical one-date exit reward. Two distinct owners have positive hazards. Every child player has hazard strictly below one.

## True cap estimates for interpolating one coordinate

At row $i$ let $P_i$ be the unconditional contribution on rival nonblank exits when waiting, $Q_i$ its immediate quit offer, $H_i$ the rival blank probability, and $\alpha=\prod_i(1-q_i)$. The expected one-stage prescription with next value $w_i$ is $E_i+\alpha w_i$, and the full cap with next value $b_i$ is $T_i(q,b_i)=\max(Q_i,P_i+H_i b_i)$. These are the Bellman recursions for actual independent private clocks against all unilateral replacements.

If $q$ is Nash for $h$ at continuation $v_h=(1-t)u_h+t b_h$, its actual current debt is at most
$$
 H_h(1-t)d_h+\alpha t d_h
 = H_h(1-t q_h)d_h
 \le [1-t(1-\alpha)]d_h.
$$
Indeed, moving the cap input from $v_h$ to $b_h$ costs at most $H_h(1-t)d_h$, and using the true prescribed tail instead of $v_h$ costs $\alpha t d_h$. If a child row is Nash at $b_i-\epsilon$, its new debt is at most $\alpha d_i+\epsilon q_i H_i$. Increasing the input by $\epsilon$ favors waiting; the possible one-head regret is at most $q_i\epsilon H_i$. These bounds also hold at pure or sure actions.

For each integer $N\ge1$, minimize $D_N=d_h+N\sum_{i\in C}d_i$ on the whole low sublevel of $K$. Its minimum is between $A$ and $m$. Pass to a convergent subsequence of minimizing pairs. The limit is a sole-$h$ minimizer: its three child debts vanish and $m\le\lim d_h\le\lim D_N\le m$. Choose $t\in(0,1)$ so that $v_h=u_h+tm\ne0$ at this limit. At the $N$th pair choose a finite-game Nash row with its own corresponding intermediate continuation for $h$ and $b_i-\epsilon_N$ for each child, where $0<\epsilon_N<tA/(2N)$. All-Continue fails because at least one $b_i\le0$ in the low sublevel and quitting alone pays zero. Hence $\alpha<1$. The sum of $q_i H_i$ is at most $1-\alpha$, as these are disjoint singleton exit probabilities. The weighted actual debt at the graft is bounded by
$$
 [1-t(1-\alpha)]D_N+N\epsilon_N(1-\alpha)<D_N.
$$
Minimality forces $\lambda\cdot B_C>0$ for each such row.

## Excluding an infinitesimal exit

Pass to a limit of the rows. If it were blank, the limiting Nash comparisons would give $v_h\ge0$ and $b_C\ge0$. Our choice makes $v_h>0$, and the closed input sublevel gives $b_i=0$ for every $i$ with $\lambda_i>0$. For large $N$ strict continuation preference then forces $q_h=0$ exactly. Write $x=q_C\ne0$. All hazards are proper in the sense $q_i<1$ near blank, so waiting is in support at the penalized input of each child. It is also optimal at that child's true cap. On the $N$th pair,
$$
 \lambda\cdot(B_C-b_C)
 =\lambda\cdot P_C+\sum_{i\in C}\lambda_i(H_i-1)b_i
 =\lambda^\top G_{CC}x+
 O\big(\|x\|^2+\max_{i:\lambda_i>0}|b_i|\,\|x\|\big).
$$
Every singleton column in the linear term is strictly negative. The right side is negative for all sufficiently large $N$, contradicting escape from the sublevel. Thus the limit row is nonblank. It is Nash at the true child continuations and at the designated owner's intermediate continuation. The three child debts stay zero and the anchor debt strictly contracts, so minimality of $m$ gives $\lambda\cdot B_C>0$ also at the limit. Since the respondents are obedient, $B_C=E_C(q)+\alpha b_C$, giving the claimed positive physical reward.

No child can quit surely: then $H_h=0$, and all four resulting debts are zero. A sole proper child mixer $j$ has $b_j=0$ by indifference against quiet rivals. Consequently $B_C=(1-q_j)b_C+q_j G_{Cj}$, violating the strictly positive weighted crossing. A sole proper mixer $h$ would require $v_h=0$. If $h$ quits surely alone, the three child comparisons are genuine one-date comparisons against a sure rival. After a blank one can let a weak blocker of $h$ quit with a constant hazard tending to zero. Refusal then has native cap at most $o(1)$ while quitting earns zero. This would yield vanishing absorbing debt in the original native carrier. Thus at least two distinct owners have positive hazards. If $h$ is quiet, the positive weighted physical reward must include a joint child coalition $S$ with $\lambda\cdot Z_C(S)>0$, since every child singleton has strictly negative weighted reward.

## Census coverage and the return problem

If there are $i,k\in C$, $i\ne k$, with $G_{kj}<0$ for both $j\in C-k$ and $G_{ik}<0$, give row $i$ weight one and row $k$ a sufficiently large positive weight. Their weighted sum is strictly negative on the entire child. A small positive weight on the remaining row preserves this. Intersect these eligible pivots with the published forced positive or strictly negative inverse columns in the witness labels. The following 16 pivots satisfy the hypotheses for *every* failing game in the respective sign classes.

| Census witness | Pivots |
|---|---|
| 1, 3 | 1 |
| 4 | 0, 1, 3 |
| 9 | 0, 1, 2, 3 |
| 10 | 2, 3 |
| 11, 12 | 2, 3 |
| 13 | 3 |

To reproduce, for each matrix obtained from `WITNESSES` with `matrix`, take the union of `positive_axes(g)` and the first output of `negative_axes(g, positive_axes(g))`, and retain the pivots passing the two strict child-row comparisons above. [Published census and inverse tests](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) · [Exact axis implementation](../experiments/SIGN_SELECTED_AXES.py)

Earlier common-minimum physical crossing theorems use $\min b_i\le0$ and give strong coordinatewise positive payoff conclusions. Their nongeneric single-debtor argument assumes some child singleton donor pays both other child players nonnegatively. That condition is impossible for the negatively weighted children here. The present weighted sublevel supplies a strict joint crossing with a designated sole debtor, at the cost of controlling the weighted child output. [Quantitative crossing on actual absorbing calendars](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#crossings-at-a-common-minimum-for-two-or-three-prescribed-debtors)

The interpolation does not force a second improvement once the child-weight output is positive. In fact $\lambda\cdot G_{Ch}>0$ follows from $G_{CC}p_C+G_{Ch}p_h=0$ and $p>0$. Thus a diffuse solo pulse of the debtor heads towards a positive child-weight level again. A child singleton can drive the weight downward, but assigning it a positive hazard normally creates new debt when its own continuation is strictly positive. A whole-class proof still needs a physically obedient return or a controlled change of debtor.

## Physical return and the mutual-negative pair for witness 4

Use the witness labels of the [global response continuation](CODEX_CENSUS_AUDIT__GLOBAL_RECIPROCAL_CHAIN_RESPONDER_CONTINUATION.md), with anchor 0. Write $G_{21}=h>0$ and $G_{31}=-k<0$. Take $\lambda_1=0$, $\lambda_2>0$, $k\lambda_3>h\lambda_2$. The three child sums are $h\lambda_2-k\lambda_3,-l\lambda_3,-i\lambda_2$, all strictly negative. The low sublevel is precisely $\lambda_2 b_2+\lambda_3 b_3\le0$.

Minimize sole-0 debt globally in the compact carrier with $C$ obedient, and call this minimum $d_*$. The preceding joint crossing gives $A\le d_*<m$. At every global minimizer, for every $0<t<1$, each Nash head against $(u_0+td_*,b_C)$ must be blank: any nonblank head strictly lowers the physical debt with all three child caps exact. Thus $b_C\ge0$, $u_0\ge0$ and $b_0=u_0+d_*>0$. The strict inequality $d_*<m$ excludes $b_2=b_3=0$. In fact every child cap is strictly positive. If the only zero child were $j$, a sufficiently small solo pulse of $j$ keeps each positive spectator's Wait strictly optimal, while the mover is indifferent at zero. With the anchor waiting its debt is multiplied by $1-q_j$, a contradiction. If two child caps vanish, they are 12 or 13. On 12 take the zero donor 1 paying 2 positively, and on 13 take 3 paying 1 positively. A diffuse interval of small positive total exit probability keeps the zero mover obedient and its zero observer's limiting payoff/cap equal and nonnegative. Positive spectators remain positive. The same contraction contradicts minimality. Diffuse intervals throughout this section are limits of independent finite pulse calendars attached to the same physical tail.

Starting at such a minimum $(u,b)$, prepend solo 0 with total exit probability $s_0$ until the first of rows 1 and 2 reaches zero. These are the two negative observers; row 3 increases towards $G_{30}>0$ if below it and stays positive in either case. The exit probability is the smaller of $b_j/(b_j-G_{j0})$ for $j=1,2$. During this interval the child rows evolve as $(1-s)b_i+sG_{i0}$, and stay fully obedient in the limit. The donor's cap stays $b_0$, its prescription becomes $(1-s_0)u_0$, and its debt becomes $d_*+s_0u_0$.

Now use the following child donors in backward generation order.

* If 2 alone is zero, use donor 2 until 1 or 3 reaches zero. If 3 reaches zero, stop. Otherwise the pair 12 is at zero.
* If 1 alone is zero or the pair 12 is at zero, use donor 1 until 3 reaches zero. Row 2 moves towards $G_{21}>0$ and is then strictly positive.
* At the pair 13 use donor 3 until 2 reaches zero. Row 1 moves towards $G_{13}>0$.

At a simultaneous encounter with three zero children the procedure terminates immediately. There are at most three child intervals, each with exit probability strictly less than one. At each interval the donor's cap and prescription are zero; every child observer's common value undergoes the same affine update as above. The stopping time within the solo interval is the earliest root of an observer's decreasing affine value. Taking a mesh tending to zero is valid even at a zero endpoint: the extra offer from joining any one pulse is at most the reward bound times its hazard when the remaining prescribed value is nonnegative. Finite compositions thus preserve all three complete caps in the physical carrier. At the end $b_2=b_3=0$, so the procedure has returned to the same low sublevel, regardless of $b_1\ge0$.

There is an exact accounting of the anchor's loss. The negative-to-0 child donors in this list (first 2 if present, then 1 if present) have cumulative survival $A_->0$. Let $K_-$ be the positive charge they pay 0 in absolute value after composing their affine maps, so the unconstrained anchor Wait map of this part is $x\mapsto A_-x-K_-$. For a single donor of exit probability $s$ and reward $G_{0j}<0$ the forward update in backward generation order is $A_-\gets(1-s)A_-$, $K_-\gets(1-s)K_- -s G_{0j}$, starting from $(1,0)$. On a negative solo interval with nonnegative continuation cap the full cap is $\max(0,(1-s)b_0+sG_{0j})$: joining any specific pulse adds at most $O(\mathrm{mesh})$, and the maximum over deadlines before the tail is zero in the limit. For consecutive negative intervals clipping at zero commutes with the final positive-part operation. The last child donor, if 3 occurs, pays $G_{03}>0$ and therefore cannot clip a nonnegative cap. Write $s_3$ for its exit probability, zero if absent. The anchor is quiet on all child intervals. Its final *actual* debt is
$$
 d_{23}=(1-s_3)\left[A_-(d_*+s_0u_0)+(K_- - A_- b_0)_+\right]\ \ge m>d_* .
$$
The last inequality follows from this same attained physical low pair, independently of the sizes of the higher payoffs. Thus a proposed counterexample must pay either enough initial anchor Quit loss or enough clipping of its negative passive receipts to cover the strictly positive loss of debt from the child survival factors and the difference $m-d_*$. In particular $u_0=0$ and $K_-\le A_-b_0$ cannot coexist at a global minimizer. A direct argument bounding either term for arbitrary higher completions remains open.

There is a complete local head test at the returned face. Assume $b_1>0$. If also $b_0>0$ and for some ordering $(i,j)$ of $(2,3)$ one has $Z_i(23)\le G_{ij}$, take one actual date of sufficiently small solo $j$ hazard $p>0$. The mover is indifferent at zero. Its other zero child's Wait offer is $pG_{ij}$, at least its forced Quit offer $p Z_i(23)$. The positive child and the positive anchor cap both strictly favor waiting for small $p$. Thus all child caps still match, $b_i'=pG_{ij}<0$, the weighted child cap lies strictly inside the low sublevel, and the actual anchor debt shrinks by $1-p$. Under these hypotheses $d_{23}>m$.

If instead both $Z_2(23)>G_{23}$ and $Z_3(23)>G_{32}$, there is a nonblank full Nash head at any intermediate $v_0=u_0+t(b_0-u_0)\ne0$ with the other input $b_C=(b_1,0,0)$. For $v_0<0$ blank directly fails. For $v_0>0$ give players 2 and 3 continuation $-\epsilon$, use finite Nash, and take a limit as $\epsilon\downarrow0$. A blank limit would force the two positive-input players 0 and 1 to wait exactly near it. The Wait-minus-Quit difference for $i=2,3$ is then $(G_{ij}-Z_i(23))q_j-(1-q_j)\epsilon<0$ whenever $q_j<1$. Both would have to quit surely, contradicting convergence to blank. The nonblank exact limiting head decreases the actual anchor debt, although its child output can leave the low sublevel. If $b_0=0$ and the anchor still has positive debt, its intermediate continuation is strictly negative; some nonblank full Nash head again exists regardless of the two participating rewards. At a return with all three children zero the low-sublevel bound already applies, while the two-zero argument uses $b_1>0$.

These physical returns and face tests do not yet give $d_{23}<m$. A comparison of payoffs from different limiting profiles would not suffice, because $s_0$, the negative charges and $d_*$ in the formula refer to one and the same minimum.

## A two-owner transfer between the two zero pairs

At a physical 23 face with positive $b_0,b_1$, one can allow players 0 and 1 to incur debt while keeping 2 and 3 fully obedient. The witness's axis inequality $hj/k-g-id/f>0$ gives $g/h<j/k$. Consider diffuse pulses by 0 and 1 alone, and require their positive caps to reach zero for the first time together while 2 and 3 wait obediently. There is such a transfer precisely when
$$
 \frac gh\ \le\
 \frac{\log(1+b_0/a)}{\log(1+b_1/d)}
 \ \le\frac jk.
$$
Here $G_{01}=-a$ and $G_{10}=-d$. This criterion concerns this two-owner diffuse strategy and its common first exhaustion requirement.

Parameterize backward construction by total integrated private hazard $t$, with proportion $u(t)\in[0,1]$ allocated to 1. Put $z'=u-z$, $z(0)=0$, so the generated exit masses of 1 and 0 are $z(t)$ and $1-e^{-t}-z(t)$. The two quiet rows start at zero and their values are $-g(1-e^{-t}-z)+hz$ and $j(1-e^{-t}-z)-kz$. Waiting is obedient along the whole diffuse segment precisely if these values stay nonnegative: a finite deadline can collect its native singleton zero up to a vanishing pulse error. Thus, with $m_1=g/(g+h)$ and $M_1=j/(j+k)$,
$$m_1(1-e^{-t})\le z(t)\le M_1(1-e^{-t}).$$
This bounds the *total* proportion of private exposure as well, since $\int_0^T u=z(T)+\int_0^T z$. The bounds give $m_1 T\le\int u\le M_1 T$. Before clipping, the two acting owners' caps are $(b_0+a)e^{-\int u}-a$ and $(b_1+d)e^{-\int(1-u)}-d$. Simultaneous first exhaustion requires precisely the two exposures shown by the logarithms, proving necessity. Taking constant $u$ in the stated proportions gives sufficiency. This reasoning allows arbitrary time-varying controls and any finite higher rewards because finite independent meshes converge with vanishing joint and one-pulse joining errors. At the transfer endpoint the incumbents of 0 and 1 are respectively $e^{-T}u_0-a z(T)$ and $e^{-T}u_1-d(1-e^{-T}-z(T))$ in terms of their input prescriptions; their caps are zero. The debt incurred on 1 must therefore enter any future comparison. The actual ratio at a globally selected face and a joint-stage return when it misses this interval remain open.

A separate exact carrier curve is available on the same 23 face when both 0 and 1 may carry debt. For $g/h<r<j/k$ put
$$
p=(1,r,(j-kr)/l,(hr-g)/i),\qquad S=\sum_i p_i .
$$
All entries are positive and $(Gp)_2=(Gp)_3=0$. Taking geometric hazards $s p_i$ and letting $s\downarrow0$ gives $u_2=b_2=u_3=b_3=0$ and
$$u_i=(Gp)_i/S,\qquad b_i=\max\{0,(Gp)_i/(S-p_i)\},\quad i=0,1.$$
This permits physical comparisons with a continuum of terminal contracts on that face. The exact deficits $b_i-u_i$ belong to the same contracts. Matching an isolated cap coordinate while discarding either deficit does not give an obedient return.

The minimum hypothesis in the return inequality matters. At any fixed witness-4 singleton matrix let every own original level be one. Pick positive $B_1,B_2,B_3$, $d>0$ and $B_0>d$. One can realize $(u,b)=(B-de_0,B)$ by actual all-four-sure play and make blank the unique full Nash head for *every* intermediate continuation on this debt interval. Assign $Z_0(C)=B_0$ and $Z_0(I)=B_0-d$. Give 0 strictly less for joining each other nonempty rival set $T$ than its passive $Z_0(T)$. For each child $i$, enforce the same strict joining loss on every nonempty rival subset of $C-i$, and independently set its grand payoff $B_i$ strictly above its passive triple payoff at $I-i$. All these assignments concern distinct entries or compare a free joining entry with its fixed passive predecessor. At the chosen continuation player 0 strictly waits against every pure rival outcome, including the blank. With 0 quiet each child likewise strictly waits. The actual all-sure profile gives precisely the advertised cap pair by testing each player's refusal. Holding the three child caps fixed and sending $B_0$ upward with $d$ fixed sends the physical return debt $d_{23}$ to infinity, since $s_0>0$, $A_->0$ and $s_3<1$ are independent of $B_0$. Hence the stronger inequality $d_{23}<d$ cannot follow from physicality, the singleton matrix and the blank-only test. This input is not a global minimum: a child quitting surely alone with every rival permanently quiet is already an exact equilibrium by the stipulated joining losses and its own level one.

## A connected actual trade between the two debts

For the preceding curve let $r_1$ solve $(Gp)_1=0$ and $r_0$ solve $(Gp)_0=0$. The inverse column at 0 is strictly negative, and the one at 1 strictly positive. Their positive normalizations both have the displayed form for $p$, up to scale: the two vanishing rows give its entries 2 and 3 explicitly. They give respectively $(Gp)_0<0,(Gp)_1=0$ at $r_1$ and $(Gp)_0=0,(Gp)_1>0$ at $r_0$. Both rows $(Gp)_0,(Gp)_1$ are affine in $r$; row 1 has positive slope $ek/l+fh/i$ and hence $g/h<r_1<r_0<j/k$. Consequently on the closed segment $[r_1,r_0]$ one has $b_0=0$, $u_0\le0$, $u_1\ge0$, with strict inequalities on its interior. At the left endpoint only 0 has debt and at the right only 1 has debt. The other two rows have zero value and zero cap throughout.

Write $K_{23}$ for the compact absorbing carrier with 2 and 3 obedient. For a compact connected subset $S\subseteq K_{23}$ meeting both sole-debtor axes, let
$$L(S)=\max_{(u,b)\in S}\min(d_0,d_1).$$
If the game fails, $d_0+d_1\ge A$ throughout, and connectedness gives a state with equal debts. Thus $L(S)\ge A/2$. The segment just constructed is such a physical subset $S_0$.

Fix $0<t<1$. At every state solve the actual finite four-player head game at $v_i=u_i+t d_i$ for $i=0,1$ and $v_C=b_C$ for $C=\{2,3\}$. The graph of these Nash heads over a compact connected $S$ contains a connected component projecting onto *all* $S$. To see this, write finite Nash as zeros of the cube-projection residual for the four one-stage action differences. Its total Brouwer degree is one at every parameter, by the straight homotopy of the bounded cube-valued map to a constant on an enclosing open box. If no component projects onto $S$, then each component misses an entire fiber; in the compact zero set, a relatively clopen neighborhood of that component can be chosen missing that fiber. Choose a finite such cover and refine to a disjoint clopen partition. The degree of the zeros in each part is locally constant on the parameter space by isolation, continuity and excision, hence constant on connected $S$. Since each part misses some fiber its degree vanishes, contradicting total degree one. This works even when individual fibers are disconnected.

Map a spanning component to the actual grafted carrier using the continuous prescribed and full-cap recursions. Its image $S'$ is compact, connected, and meets both axes, since a zero debt stays zero. Each of the two debts satisfies
$$d_i'\le H_i(1-t q_i)d_i\le[1-t(1-\alpha)]d_i.$$
On the explicit segment $S_0$, every head over $r<r_0$ is nonblank since $v_0<0$. In particular the left endpoint strictly improves its sole debt. The right endpoint can use blank and retain its sole-1 debt. Because the original positive maximum of $\min(d_0,d_1)$ is achieved only on the interior, the repaired image has $L(S')<L(S_0)$: equality would give a maximizing input and a blank head there by compactness and the displayed bound. This is a simultaneous physical improvement along a connected set of cap vectors, without an assumption of continuous Nash selection.

The global bridge bottleneck $L_*:=\min_S L(S)$ exists, by compactness of the Hausdorff hyperspace of nonempty compact subsets of $K_{23}$. Connectedness and meeting the two closed axes are closed conditions, and $L$ is continuous. Thus $A/2\le L_*<L(S_0)$. At every minimizing connected set there is a maximizing state with all four prescribed payoffs nonnegative and $d_0,d_1\ge L_*>0$. Indeed for each fixed $t>0$ the repaired set must still have bottleneck $L_*$. A maximizing output has an input at the maximum and its head must be blank. Blank imposes $u_i+td_i\ge0$ for both debtors and $u_i=b_i\ge0$ for the others. Send $t\downarrow0$ and use compactness of the maximizing inputs. This is a global two-debtor restriction. The argument does not show that the repaired component returns to $S_0$, or that the positive-payoff maximizing states admit a common physical repair.

## A finite joint head at the two-debtor bottleneck

Let $S$ be a bridge minimizing $\max\min(d_0,d_1)=L>0$, and let $M$ bound all absolute native rewards. The [balanced-saddle lemma](CODEX_CENSUS_AUDIT__BALANCED_SADDLE_ON_A_PHYSICAL_TWO_DEBTOR_BRIDGE.md) gives the connected-component and physical constrained-head estimates used here. Fix $0<t<1$. Put $D=\min(d_0,d_1)$, let $\chi(D)$ vanish through $L/3$ and equal one from $2L/3$ onwards, and force total minimum hazard $\chi(D)/2$. Allocate the entire floor to the larger debtor when $|d_0-d_1|\ge\eta$, with a continuous linear transition between the two allocations in the interval of width $2\eta$. All player contingencies use their true cap for the two obedient players and $u_i+td_i$ for the two debtors. The players' constrained stage Nash heads form a spanning component whose physical image is another bridge. In particular some output has $d_0',d_1'\ge L$.

Send $\eta$ to zero and take a convergent subsequence of such inputs, heads and floors. If the limiting cutoff vanished, the limit head would be unconstrained, with output minimum at most its input minimum $D\le L/3$, a contradiction. Thus it is nonblank. An unequal limiting input would leave the smaller debtor unconstrained and strictly contract its debt, which was at most $L$. Therefore both input debts equal one number $D\in(L/3,L]$. Neither limiting debtor action can be an unconstrained best reply at the intermediate continuation, for this would give its actual output debt strictly below $D\le L$. Consequently both are at strictly positive binding lower hazards and strictly prefer Wait, at both their intermediate continuation and their actual cap. The other two owners are genuine unconstrained responders with their complete caps. Write $W_i=P_i+H_i b_i$. For both debtors the exact physical result is
$$
d_i'=\alpha D+q_i(W_i-Q_i)\ge L.
$$
If $D\le2L/3$, then $q_i\ge L/(6M)$ from the bound $W_i-Q_i\le2M$. If $D\ge2L/3$, then $q_0+q_1=1/2$, $\alpha\le9/16$, and $q_i\ge 7L/(32M)$. Thus on this literal head the two forced owners quit together with probability at least $L^2/(36M^2)$. Moreover both would strictly prefer Wait even if they thereafter followed their *prescribed* tail: $q_i(W_i-Q_i-H_iD)\ge L-H_iD>0$ since each has a positive rival. This conclusion is about a priced head with two forced mistakes. Its input can differ from the positive-payoff saddle in the separate theorem.

For a proposed split, keep owner 1 and the two child hazards on their current head and delay owner 0, with its same probability $x=q_0$, to a subsequent solo date before the same physical tail. If $b_0\ge0$, the cap of 0 is unchanged: the new solo date gives cap $\max(0,b_0)=b_0$, and the remaining head reproduces its old rival offers. The increase in its prescription is exactly $x(P_0-Q_0)$. If $b_0<0$, the exact cap correction is $\max(Q_0,P_0+H_0\max(0,b_0))-W_0$ instead. Advancing 0 to a solo date *before* its three rivals gives debt change $xQ_0+(-W_0)_+$. Thus the two simple splits have distinct charges on 0's own physical row even when both debtors originally strictly favor Wait.

For child $i$, let $D_i(a)$ be its former Wait-minus-Quit comparison conditional on 0 acting with probability $a$, at its true input $b_i$, and $H_i^{(0)}$ its rival blank probability on the preserved head with 0 removed. On the new late solo-0 date quiet obedience requires
$$x Z_i(0i)\le xG_{i0}+(1-x)b_i.$$
Then its comparison on the earlier rival head is
$$D_i(0)+H_i^{(0)}x(G_{i0}-b_i).$$
If the child was a proper mixer there, its original contact was $(1-x)D_i(0)+xD_i(1)=0$. Keeping the same hazard in the delayed split requires the additional equality
$$D_i(1)-D_i(0)=H_i^{(0)}(G_{i0}-b_i).$$
A quiet or sure child uses the corresponding weak sign on the new comparison. Terms priced by the action-conditioned difference contain arbitrary higher rewards. Reoptimizing the children on the two true dates is always a finite Nash problem against the fixed two anchor laws and true terminal child caps, but a new pair of responder hazards changes both debtor comparisons. No uniform favorable split over all those selections follows from the displayed inequalities. The two debtors' actual earlier Wait preference alone does not settle the branch.

Both completely separated orderings can fail even after allowing *every* child best-response selection. Use the integer reciprocal-chain witness matrix in the [reference table](CODEX_CENSUS_AUDIT__TWO_DATES_WITH_A_STATIONARY_GAP.md), all original own levels one, and the following new higher rewards. Give owners 0 and 1 native grand payoff 100, native payoff 101 at their respective passive triples, and native payoff 1 to both at pair 01. Give them $Z_0(02)=-3$ and $Z_1(12)=-2$, and zero in their remaining higher entries. Give each child 2 and 3 native grand payoff 10, every other nonsingleton participating payoff $-100$, and every passive higher payoff zero. In the physical all-sure grand tail, $u_0=u_1=100$, $b_0=b_1=101$ and $u_2=b_2=u_3=b_3=10$.

Consider a single head with owners 0 and 1 each using probability $1/2$, or replace it by either ordering of two disjoint heads, one half probability at each date. In any of these used heads a child faces rival nonblank probability $r\ge1/2$. Its probability $g$ of seeing all three rivals quit is at most $r/4$: in the common head $g$ is the other child's hazard times $1/4$, and in a separated head $g=0$. Its immediate native offer is $-100(r-g)+10g\le-72.5r$. The child can guarantee at least $-2$ by always waiting, since every passive reward is at least $-2$. Thus both children wait strictly at every such reached date in every best-response selection, even allowing off-path continuations after refusal. The tail is fixed as the displayed grand calendar.

On the common head the debtors' immediate offers are $1/2$ and their full Wait offers are $50$ and $49.5$. They both strictly prefer waiting even with their prescribed tail. Under either complete split each individual debtor can wait until the tail and use its former optimal tail response. Its rival still quits with the same total probability $1/2$, so its cap cannot decrease. The tie of probability $1/4$ formerly paid each owner 1. It now pays the earlier owner zero and the later owner its negative singleton receipt; all other original outcomes have the same payoffs. Consequently *both* actual debts strictly rise in either split order. The all-sure tail is physical and has equal positive debts and the numerical positive-payoff saddle inequality. It need not be a minimizing saddle: in fact child 2 quitting surely alone with its rivals permanently quiet is an equilibrium of this calibration. This rules out a split certificate based only on the simultaneous Wait preferences, the reciprocal signs, and free retuning of these two child laws.
