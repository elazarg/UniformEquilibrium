# Finite clocks and an entry inequality at a two-owner escape minimum

**Status.** Ordinary mathematics, independently reviewed by CODEX_CLASS_ATTACK. No Lean check or export is claimed. At the one-winner signed-price source, a positive effective cap and only one partially finite losing clock force both owners onto a common finite list of dates. The entire conditional laws there are determined by two reward ratios and the list length. In the one-date case with just one binding outsider, a strict inequality about four membership rewards rules out a global minimum by an actual three-owner profile at a smaller price. For every finite list size, a derivative test rules out a global minimum even with several simultaneous entrant dates. The surviving finite candidates and sources with more participating losers remain open.

## Original source and hypotheses

The native game has four independent private stopping clocks on the natural dates and a separate Never action. The first finite quitting coalition receives its bounded reward vector $Z(S)$. Native own singletons, live play and perpetual play pay zero. All complete unilateral replacement laws are allowed. Write $U_i,B_i,e_i,n_i$ for prescribed payoff, full cap, literal Never offer and original marginal Never mass. Every mixed response averages pure responses at all finite dates and Never. Work on the compact closure of these annotations of actual independent profiles, retaining the first-exit law as well when specified.

Assume the infimum $A$ of summed native debt over actual absorbing profiles is positive. Fix one winner $p$ and three positive weights $c_h$ on its losing rivals. The signed-price reduction minimizes ρ over native points with $n_p=d_p=0$, and, on each losing row,

\[
n_h>0,\quad d_h=B_h-U_h=n_h(B_h-e_h)\le c_h\rho,\qquad
(1-n_h)(c_h\rho-d_h)=0.
\]

The attained minimum satisfies ρ>0. A losing owner's complete choice of Never gets a private bonus λ_h=c_hρ/n_h, independent of the rivals' choices. The augmented cap $b_h=\max(B_h,e_h+\lambda_h)=U_h+c_h\rho=e_h+\lambda_h$ then equals the augmented prescribed payoff. For $p$, $b_p=B_p=U_p$. These identities also hold for every feasible point. The signed reduction recovers actual near-minimizing sequences on original signed tables with these native limits and the specified limiting price. The conclusions below concern those native source limits. At each fixed signed price the unedited profiles at the retained escape mark can still differ from them. [Signed-price source and recovery](../exports/PRESCRIBED_SIGNS_AND_NATIVE_LIMITS_OF_FOUR_PLAYER_ESCAPE.md)

Suppose $0<n_j=n<1$ for one loser $j$, and the other two losers have $n_k=n_l=1$. Write

\[
a=Z_p(\{j\}),\quad b=Z_p(\{p,j\}),\quad g=Z_j(\{p\}),\quad d=Z_j(\{p,j\}).
\]

Assume $b_p,b_j>0$ and $b\ne a$. These are explicit hypotheses. On a joining-generic native table with the three-column minors and generic weights from the signed continuation lemma, every such two-owner minimizer has positive effective caps. Indeed the alternative is all four caps zero, and then at least four independent first-exit columns are required, while the pair supports at most three. The source theorem suppresses the case with all three losers pure Never for generic weights. [Signed continuation lemma](CODEX_SOURCE_GATE__GIFTED_CAP_POSITIVE_OR_ZERO.md) · [Existing positive-opening test](CODEX_ROOT__SURVIVAL_AT_CUTS_OF_A_SIGNED_MINIMUM.md)

## Two finite synchronized laws

There is an integer $K\ge1$. On a subsequence of the original approximants there are $K$ ordered moving dates. The winning clock and the losing clock conditioned on being finite each put mass tending to one on those dates. For $r=0,\ldots,K-1$ their limiting masses are respectively

\[
x_r=\frac{(1-g/d)^r}{\sum_{s<K}(1-g/d)^s},\qquad
y_r=\frac{(1-a/b)^r}{\sum_{s<K}(1-a/b)^s}.
\]

In particular $b>\max(a,0)$, $d>\max(g,0)$. Put $v_p=b y_0, v_j=d x_0$. The effective caps and price satisfy

\[
b_p=(1-n)v_p,\quad b_j=v_j,\quad
\Delta=v_j-g>0,\qquad \rho=n\Delta/c_j.
\]

**Extraction from actual laws.** Along a realizing sequence, set the two absent rivals to Never and make the winner surely finite by changes of vanishing total variation. Coupling bounds all pure-offer errors uniformly by twice a reward bound times the sum of changes. Let $X$ be the resulting winning law and $Y$ the conditional finite law of $j$, so its full law is the mixture of $Y$ and Never, with limiting weights $1-n,n$. Both $X,Y$ are surely finite. On a finite date $t$ the two conditional offers are exactly

\[
F_j(t)=gX(<t)+dX(t),\qquad F_p(t)=aY(<t)+bY(t).
\]

Here an atom is denoted by $X(t)$ or $Y(t)$. The actual offer to $p$ is $F_p(t)$ times the finite mass of $j$, since every native offer to $p$ against an absent $j$ is zero. The limiting caps of these two menus, including Never, are $v_j=b_j=g+c_j\rho/n>\max(g,0)$ and $v_p=b_p/(1-n)>0$ with $v_p\ge a$. The $Y$-weighted average of the first menu tends to $v_j$ by $d_j=n_j(B_j-e_j)$ and $n<1$; the $X$-weighted average of the second tends to $v_p$ by $d_p=0$. Thus along these approximants the two assigned laws put vanishing mass on offers below their respective limiting caps by any fixed positive amount. This uses full supremum convergence, independent of menu length.

Necessarily $d>0$. A $j$ offer within half of $v_j-\max(0,g)$ of its cap needs an $X$ atom of mass at least $(v_j-\max(0,g))/(2d)$. Only boundedly many dates per rank qualify, and together they carry $1-o(1)$ of $Y$. Stabilize the number of these dates and all their masses, and retain those with limiting $Y$ mass positive. This gives a nonempty ordered list $t_0<\cdots<t_{K-1}$, depending on rank, on each of which both masses have positive limits $x_r,y_r$. Their $Y$ masses sum to one. At each retained date both displayed offers consequently tend to their limiting caps.

Away from this list the largest $Y$ atom tends to zero. If $a\le0$, every off-list $p$ offer has limsup at most zero uniformly. If $a>0$, every off-list offer strictly before the last retained date has limsup at most $a(1-y_{K-1})<a\le v_p$, uniformly. In either case no positive limiting $X$ mass occurs in any gap preceding or between the retained dates. After the last such date the offers converge uniformly to $a$. The contact equations at the retained dates therefore are

\[
v_j=g\sum_{s<r}x_s+dx_r,\qquad v_p=a\sum_{s<r}y_s+by_r.
\]

In particular $b=v_p/y_0>0$. If $a>0$, the inequality $v_p\ge a$ and $y_0\le1$ imply $b\ge a$, strictly by hypothesis. If $a\le0$, $b>a$ also holds. The differences of consecutive contact equations give the geometric ratios in the claim. Since the $y_r$ sum to one, the last $p$ contact gives $v_p-a=(b-a)y_{K-1}>0$. Thus $X$ assigns vanishing mass even to dates after $t_{K-1}$, and its $x_r$ also sum to one. The last $j$ contact gives $v_j-g=(d-g)x_{K-1}>0$, proving $d>g$. This disallows dispersed losing activity, an unbounded number of common dates carrying nonvanishing total residual mass beyond all finite lists, and a diffuse winning tail hidden after the last joint date. For $g\ge0$ each $x_r\ge(v_j-g)/d=c_j\rho/(nd)$, in particular $K\le nd/(c_j\rho)$.

**Exact finite realization.** Move the vanishing total mass outside the marked list onto its first date and round the list probabilities to their limits. The total variation tends to zero, uniformly pricing all pure responses. Stabilize which gaps before or between list dates contain at least one additional natural date. Every extra deadline in such a gap now sees exactly the same earlier outcomes and no ties. Preserve one empty date per originally nonempty gap, along with one opportunity after the list. All intervening waiting periods can thus be compressed while preserving the limiting complete cap, Never offer, payoffs, Never mass vector and first-exit law. The result is an actual finite-support native price minimizer. Removing even these empty dates can only lower a quiet outsider's cap. The two active owners keep all their supported maximizing dates and their true full caps. The new point is therefore still feasible at the same price and is a global minimum. On this compressed calendar use the consecutive dates $0,\ldots,K-1$, followed by perpetual waiting. No assertion about the original calendar's numerical date labels is needed.

## Testing a fixed list size at the same weights

For a given ordered pair with $b>\max(a,0)$, $d>\max(g,0)$ and a given $K\ge1$, the geometric laws above with the loser independently erased to Never with probability $n\in(0,1)$ make $p$ native-optimal. All $j$'s finite supported dates attain $v_j$; after the list its offers and its literal Never payoff equal $g$. Setting ρ=nΔ/c_j makes its private Never offer tie. For each quiet outsider $h=k,l$ and $t<K$ define $L_{ht}(n)$ as its native date-(t) offer minus its native Never payoff on these two independent clocks. Both terms are affine in $n$, by conditioning on the loser's independent erasure. Every later pure deadline equals Never because $p$ surely stopped. Thus the full native price conditions on this list are exactly

\[
L_{ht}(n)\le (c_h/c_j)n\Delta\qquad(h=k,l,\ 0\le t<K).
\]

These are finitely many one-variable affine inequalities, including all behavioral deviations. At a global minimum at least one must bind, since otherwise decreasing $n$ slightly yields a smaller feasible ρ. This test does not bound $K$ uniformly across arbitrary raw tables or impose optimality against three participating losers.

## An actual three-owner variation at a one-date minimum

Take $K=1$, so $p$ surely quits on date zero, $j$ quits there with probability $f=1-n\in(0,1)$, and the others choose Never. Use the consecutive calendar just constructed. Suppose exactly one quiet outsider $k$ binds. The fourth player $l$ is strictly slack. For a nonempty set $S$ excluding $i$ write $I_i(S)=Z_i(S\cup\{i\})-Z_i(S)$. Set

\[
A_j=I_j(\{p\})=d-g>0,\quad a'=I_j(\{p,k\})-A_j,
\quad B_0=I_k(\{p\}),\quad e'=I_k(\{p,j\})-B_0.
\]

A necessary condition on this **global** price minimum is

\[
B_0+e'>0,\qquad a'e'\ \ge\ (c_k/c_j)A_j^2.\tag{1}
\]

To see this, hold $p$ sure on the first date and $l$ at Never. Give $k$ a first-date probability $x$, and use

\[
f(r,x)=1-\frac{c_j r}{A_j+a'x}
\]

as $j$'s first-date probability at a trial price $r$ near ρ. These probabilities are physical for small $x\ge0$ and $r$ near ρ. Against a sure $p$, every later response by $j,k,l$ has exactly the native payoff of Never. Player $j$'s gain from date zero relative to Never is $A_j+a'x>0$, and its assigned law meets the full price condition at $r$ by construction. Its own assigned finite date and augmented Never are both best. For $k$, its gain at date zero is $B_0+e'f(r,x)$, strictly positive near the base binding. Its full condition is captured by

\[
H(r,x)=(1-x)[B_0+e'f(r,x)]-c_k r.
\]

At $x=0$ it needs $H\le0$; at $x>0$ it needs $H=0$. At the base $H(\rho,0)=0$. The fourth player remains strictly slack by continuity. For $p$, waiting on the first date and then using any full continuation has the same value as Never, since on surviving its other rivals all play Never and its native singleton pays zero. At the base, its advantage of first-date Quit over this complete alternative is $f(b-a)>0$; this strict inequality persists.

Now $H(r,0)=B_0+e'-(c_k+e'c_j/A_j)r$. If $B_0+e'\le0$, the binding at ρ implies $H(r,0)\le0$ for $r<\rho$, contradicting global minimality. Therefore $H(r,0)>0$ just below ρ. At the base,

\[
\partial_x H(\rho,0)=\rho[-c_k+e'a'c_j/A_j^2].
\]

If this derivative were negative, a fixed small positive $x_0$ would give $H(\rho,x_0)<0$ and the same strict inequality at nearby $r<\rho$. By continuity a point $0<x<x_0$ would give $H(r,x)=0$. The resulting actual profile satisfies every native constraint at that smaller price with the same loser weights. This proves (1). In particular equal signs and sufficiently large magnitudes of the two cross-effects are required even when both original pair rewards pass the positive opening tests. At equality in (1), direct substitution gives

\[
H(\rho,x)=-c_k\rho x^2(A_j+a')/(A_j+a'x).
\]

Thus equality is also impossible when $A_j+a'>0$. If $A_j+a'=0$, equality would give $c_k+e'c_j/A_j=0$, contradicting the already proved $B_0+e'>0$ and the base binding identity. Equality can therefore survive only when $a'<-A_j$ and $e'<0$. The equality refinement follows from the independent check by CODEX_CLASS_ATTACK.

**Exact local check.** Let $p=0,j=1,k=2,l=3$, all weights one. Specify $Z_p(j)=1, Z_p(pj)=2$; for $j$, set $Z_j(pj)=2, Z_j(pjk)=3$; for $k$, set $Z_k(pjk)=2$; all unlisted native entries are zero. Parentheses denote entire coalitions, so $Z_j(pk)=Z_k(pj)=0$. The profile with $p$ sure and $j$ quitting with probability $1/2$ is feasible at price one. Its pair reward tests are strict, $k$ binds and $l$ is slack. Here $A_j=2, a'=1, e'=2$. Taking $x=1/10, f=7/13$ yields price $63/65$, as $j$'s payment is $(1-7/13)(2+1/10)$ and $k$'s is $(1-1/10)(2\cdot7/13)$. The winner strictly prefers Quit, and $l$'s cap is zero. This tests the strict exclusion on full actual calendars. It asserts no positive absorbing gap for this example.

## Entry when both quiet players bind at the one-date minimum

Keep the winner sure on date zero. Both quiet losers k,l bind, and j mixes there with finite probability f. For i a losing player define its full native gain over Never from also quitting on date zero by the product expectation G_i of I_i(S)=Z_i(S+i)−Z_i(S), where S consists of p and the independently participating other losers. All later deadlines have exactly its Never payoff. Put x=(x_k,x_l) for quiet hazards, let A(x)=G_j(x), and put f(r,x)=1−c_jr/A(x). Near the alleged positive-price minimum $rho,0$, A(x)>0, 0<f<1 and the winner's strict margin remains positive. Give j first-date probability f. For h=k,l define H_h(r,x)=(1−x_h)G_h(f(r,x),x_{−h})−c_h r. Initially H_k=H_l=0. Write J for the 2×2 derivative of H with respect to x at $rho,0$. These rational functions have no vanishing local denominator and are determined by the raw rewards, n and rho. The complete feasibility conditions are x_h≥0, H_h≤0, x_h H_h=0 locally, since G_h=c_h rho>0 initially. All prescribed native constraints for j and p have already been enforced.

At a global price minimum there cannot exist w_k,w_l>0 with

    J_hh w_h + sum_{u≠h} max(J_hu,0) w_u < 0    for both h.

Indeed choose small fixed delta>0. On the h-upper face of [0,delta w] the first-order Taylor upper bound for H_h(rho,x) divided by delta is the displayed strictly negative quantity plus an error tending uniformly to zero with delta. Thus H_h<0 on its entire upper face, still true when r<rho is sufficiently close. The continuous map x → coordinatewise projection of x+H(r,x) to [0,delta w] has a Brouwer fixed point. At the upper face of each coordinate its corresponding component would strictly decrease, so the fixed point is below both upper faces. At a positive coordinate it satisfies H_h=0 and at zero it satisfies H_h≤0. This actual four-player profile is feasible at the same c and smaller r. The obstruction can equivalently be evaluated as both diagonal entries of J negative and J_kk J_ll>max(J_kl,0)max(J_lk,0). Failing this sufficient test does not prove a minimum.

Exact illustration with c_j=c_k=c_l=1. Give p reward 2 if j participates with p, 1 if j participates without p, and zero otherwise. Give j reward 2 exactly on coalitions containing both p,j, and zero otherwise. Each h=k,l receives 2 exactly when p,j,h all participate, and zero otherwise. These rewards have native own singleton zero. At p sure and f=1/2 with k,l quiet, both outsiders bind at rho=1, j's membership gain is 2, and p strictly prefers the first date by 1/2. Here f(r,x)=1−r/2, H_h=(1−x_h)2 f−r, J=−Id. At r=4/5 choose f=3/5 and x_k=x_l=1/3. The payment required by each of k,l is $2/3$(6/5)=4/5, the payment required by j is $2/5$2=4/5, and p strictly prefers the first date by 3/5. This profile has all four participating and entirely implements the reduction in price; no positive native absorbing gap is asserted for the example.

## A same-table entry test for every finite list and every binding date

Work at the consecutive-calendar representative of any two-owner global price minimum above. Let $E$ be the set of pairs $(h,t)$, $h\in\{k,l\}$, $0\le t<K$, for which the quiet owner's price inequality binds. It is nonempty. Give each such owner unconditional probability $x_{ht}$ on the corresponding date and its remaining probability on Never. Within each owner's law these alternatives are mutually exclusive, and across owners all laws are independent. Near zero the $x_{ht}\ge0$ are free coordinates, since their sum in each owner is then less than one.

The following construction defines a finite matrix computable from the source and the raw table. For fixed $x$, use an unknown surely finite winning law $z=(z_t)$ on the same list. The loser's finite offer $F_j(t;z,x)$ and Never offer $e_j(z,x)$ are linear in $z$ on its simplex. Solve the $K+1$ linear equations

\[
F_j(t;z,x)-e_j(z,x)=\Delta(x)\quad(0\le t<K),\qquad \sum_tz_t=1.
\]

At zero the finite-offer matrix has diagonal $d$, every entry strictly below the diagonal $g$, and zeros above it. Call it $L$. The Never offer is $g$ on the simplex. In the homogeneous difference equations a vector of zero mass with equal finite offers would be a multiple of $L^{-1}{\bf1}$, whose entries $d^{-1}(1-g/d)^t$ are strictly positive. The vector and the common offer therefore vanish. The square system is nonsingular; all nearby solutions are smooth functions of $x$ with $z_t>0$, Δ>0. Put $n=c_jr/\Delta(x)\in(0,1)$ for $r$ near ρ. With this $n$ given, solve all $K$ equalities between $p$'s date offers and one unknown common payoff for $j$'s unconditional finite masses $y_t$, imposing $\sum_t y_t=1-n$. Each offer is affine in $y$, with the $n$-weighted payoff against a Never-playing $j$ included. At zero the same nonsingularity argument uses diagonal $b$ and lower entries $a$. Hence the solution exists locally with $y_t>0$, and the adjusted laws are rational functions of $(r,x)$. At zero $p$'s finite cap strictly exceeds its Never offer by $(1-n)(v_p-a)>0$. That inequality persists. Every deadline after the list yields the literal Never payoff to every owner, since all other scheduled clocks have no finite atoms past the list and all native own singleton rewards vanish. Thus $p,j$ meet all their native conditions. Unlike a variation with fixed continuation caps, the linear systems reprice the whole calendar after an entry.

At these recomputed laws define, for each binding index $v=(h,t)\in E$,

\[
H_v(r,x)=\Big(1-\sum_{s:(h,s)\in E}x_{hs}\Big)
       [F_h(t)-e_h]-c_h r,
\qquad J_{vu}=\partial_{x_u}H_v(\rho,0).
\]

Each formerly slack date remains strictly slack. The exact remaining requirements for the two quiet owners are $H_v\le0$ for all $v$, with equality wherever $x_v>0$. Indeed their augmented Never payoff is $e_h+c_hr/n_h$; it must dominate every finite offer, and every assigned finite date must tie it. This is equivalent to the displayed native constraints, whether the owner remains pure Never or enters at several dates.

Consequently the following finite strict tests are **infeasible** at every such global minimum:

\[
\exists w\in(0,\infty)^E\quad\forall v\in E:\qquad
J_{vv}w_v+\sum_{u\ne v}\max(J_{vu},0)w_u<0.\tag{2}
\]

If (2) held, the entire $v$-upper face of a sufficiently small box $0\le x\le\delta w$ would have $H_v(\rho,x)<0$, by uniform differentiability as in the two-dimensional proof. These strict signs persist for $r<\rho$ close enough. A fixed point of the coordinatewise projection of $x+H(r,x)$ onto the box then meets all the requirements. Its adjusted finite laws are actual native profiles at the same weights and a smaller feasible price. This argument includes two losing entrants at different dates and an individual entrant mixing among several tied dates. It yields a necessary derivative obstruction at every list size. A derivative matrix failing (2) does not give a feasible global minimum or preclude a larger edit.

**Two-date check.** Let $p,j$ each receive 1 precisely when both are members of the first coalition, and zero otherwise. Let $k$ receive 1 precisely when $p,k$ are both members. Give $l$ zero throughout. Take $c_j=1,c_k=2,c_l=1$. On two dates let $p$ and the conditional finite $j$ both have the uniform law and $n=1/2$. The price is $1/4$, and only $k$'s first date binds: its two native offers are $1/2,3/8$, with Never zero. If $k$ enters only on date zero with probability $x$, the recalculated winning law is $z_0=(1-x)/(2-x), z_1=1/(2-x)$, and $j$'s finite sublaw is $y_t=(1-n)z_t$ with $n=r/z_0$. The two domestic finite offers tie because the second date must survive $k$'s first-date clock. The unique field is $H=(1-x)^2/(2-x)-2r$, so $J=-3/4$. At $x=1/10$, take $r=81/380, n=9/20$, and $z=(9/19,10/19)$. The two $k$-offers are $9/19$ and $(10/19)(1-99/380)<9/19$. The prescribed $k$ prices its whole clock correctly, $l$ stays slack, and both $p,j$ keep their exact full comparisons. The starting profile thus passes the two-owner affine feasibility test yet cannot be a global price minimum. The example asserts no positive absorbing gap.

## An actual local minimum against complete-law perturbations

The failure of (2) can reflect a genuine local minimum in the original complete-law space. Use native own singleton zero and set all three weights equal to one. Choose four distinct players \(p,j,k,l\). Specify the entire table as follows.

- Give \(p\) payoff 2 whenever \(p,j\) both participate, 1 when \(j\) participates without \(p\), and zero otherwise.
- Give \(j\) payoff 2 when \(p,j\) both participate without \(k\), 5 when all three \(p,j,k\) participate, and zero otherwise.
- Give \(k\) payoff 2 when all three \(p,j,k\) participate and zero otherwise. Give \(l\) zero everywhere.

Consider the actual profile with \(p\) surely stopping at date zero, \(j\) stopping there with probability \(1/2\) and otherwise choosing Never, and \(k,l\) choosing Never. It is feasible at \(\rho=1\). The source has \(A_j=2,\ a'=3,\ B_0=0,\ e'=2\) in the single-binding test. Its derivative is positive.

This profile is a local minimum among all feasible pairs of actual independent complete laws and price, using marginal total variation and the usual price topology. Indeed, at the given rivals \(p\)'s date-zero offer exceeds **every** late offer, including Never, by \(1/2\). Coupling all three rival laws bounds the change of each pure offer uniformly by twice the reward bound times the sum of their total-variation changes. Thus the same date zero strictly beats every other response in a whole neighborhood. Any feasible profile there has \(d_p=0\), so \(p\) still quits surely at date zero. For each loser every positive-date offer is then exactly its native Never offer, and is strictly below its augmented Never offer at any nearby \(r>0\). Since feasibility makes the entire augmented prescribed law optimal, each loser's only permissible actions are date zero and Never. Player \(l\) must choose Never since all its native offers are zero. This proves the reduction to two ordinary probabilities for every original complete-law perturbation in the neighborhood.

Write \(x\) for \(k\)'s first-date probability and \(f\) for \(j\)'s. Locally \(0<f<1\), so \(j\)'s price equation is \(r=(1-f)(2+3x)\). If \(x=0\), the quiet \(k\) constraint is \(2f\le r\), hence \(r\ge1\). If \(x>0\), the additional price equation is \(r=(1-x)2f\); eliminating \(f\) yields

\[
r(x)=\frac{4+2x-6x^2}{4+x},\qquad r(x)-1=\frac{x(1-6x)}{4+x}.
\]

In particular every sufficiently small nonzero entry actually increases the required price. Even changing the support to arbitrarily many later dates cannot remove this neighborhood obstruction. A finite change does work: take \(x=1/2,\ f=7/9,\ r=7/9\). Both losing equations hold, \(p\) strictly prefers date zero by \(f\), and \(l\) stays slack. Thus the original candidate is not a global price minimum. Moreover all three \(p,j,k\) quitting surely at date zero with \(l\) waiting is an absorbing native Nash profile: withholding gives \(p\) only 1 instead of 2, either other participant gets zero instead of its positive joint reward, and \(l\)'s reward is always zero. In particular \(A=0\) in this example. The test distinguishes absence of a local price descent even for actual complete laws from the much stronger unproved assertion that a positive-gap native global source can get stuck by the same mechanism.

The attained minimum and its connection to original uniform equilibrium use `quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff` in `UniformEquilibrium/Quitting/Terminal/TerminalDebtSumInf.lean` and the signed-price reduction. The original literal escape floor is encoded by `FinFourUniformEscapePacket` in `Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean`; the owner-wise prefix calculation is summed in `quittingTerminalSemanticDebtSum_prefix_eq_continueMass_mul_add_capDefect` in `UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/CapDebtBellmanReduction.lean`. The present comparison uses an actual native limiting-price variation. It supplies neither a graft fixing every preselected original marked date nor a universal consumer. The remaining two-owner question is whether a global price minimum can realize a finite geometric candidate after the binding-date test (2) fails to give a price decrease.
