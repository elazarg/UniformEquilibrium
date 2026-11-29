# A partial last impulse at high curvature on W8

**Ordinary asymptotic exclusion, awaiting independent review.** Use the
[arbitrary fourth recipient](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md)
with the same fixed W8 singleton matrix and three additive recipient rows.
Write $Q(r)=Lr(r-\rho)$ for a strictly upward sign change,
$m=-k-1/5$, and $u$ for the fourth recipient's $03$ reward. Consider any
sequence of these tables for which
$$m\to\infty,\qquad t=L/m\to\infty,\qquad
 \epsilon=t/m\to0,\qquad
 \limsup m\rho<37/340.$$
Every sufficiently late table has an original uniform-equilibrium
payoff. All four own levels and the seven other higher entries of the
fourth recipient are independently unrestricted. The proof supplies
physical returns in each fixed table, with its own positive rival
anchors. The [independent review](../feedback/CODEX_PRICE_SIMPLEX__LATE_PARTIAL_IMPULSES_AT_HIGH_CURVATURE__BY_ASTRA_PULSE_MERGER.md)
covers this result. A final argument gives two simultaneous necessary
limits at the remaining endpoint. It awaits independent review. None
of these results has a Lean check.

Suppose infinitely many tables fail, and pass to that subsequence.
The [negative-passive results](CODEX_PRICE_SIMPLEX__AN_UNBOUNDED_NEGATIVE_PASSIVE_CONE_ON_WITNESS_EIGHT.md)
and the [positive joining-price bound](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#uniform-positive-joining-price-bound-across-upward-small-roots)
imply $u>-(3/4)t$ and $u<100000(1+L\rho)$. Pass to a subsequence on
which $s=m\rho\to s_0\in[0,s_c)$ and $u/t\to v_0\in\mathbb R$,
where $s_c=37/340$. Set $a=7/5$, $c=7/55$, $A=15/11-c=68/55$,
so $2=A(a+2s_c)$. The symbols $U$ and $Z$ below are the actual
centered player-2 and player-3 values.

## Surplus along the full diagonal dates

For the fixed table start with $d_0=0$ and build physical full dates
forward. The next date at demand $d_j$ is the upward solution
$Q(r)=d_j$ (the nonzero root at $d_j=0$); the following demand is
$$d_{j+1}=[d_j+ar+2mr^2]/H(r),\qquad H=(1-r)(1-2r).$$
Writing $q_j=d_j/\epsilon$, its scaled hazard is
$$R_j=mr=\frac{s+\sqrt{s^2+4q_j}}2.$$
For $q_j$ in any fixed bounded interval all these dates are proper
for large $m$. The increments of $d$ are at least $ar$. Every fixed
table reaches any fixed finite $q$ threshold after finitely many such
dates, since $R_j\ge s>0$. The overshoot in $q$ at a bounded
threshold is $O(1/t)$.

Close the prefix of length $j$ with its canonical three solos, erased
demand $d_j$, passive continuation $cd_j$ and target
$T(d_j)=75d_j/(55-34d_j)$. This is feasible whenever $0<d_j=o(1)$.
Let $S_j$ be its head passive value minus $T(d_j)$, with $S_0=0$.
If $J_j$ is the product of the first $j$ passive survivals, and
$J(r)=(1-r)H(r)$, the exact incremental identity is
$$S_{j+1}-S_j=J_j[2r+J(r)cd_{j+1}-cd_j]
                      -[T(d_{j+1})-T(d_j)].$$
Uniformly on bounded $q$ intervals, $J_j=1+O(d_j)$ because
$\sum_{i<j}r_i\le d_j/a$. Also $d_j=O(\epsilon)$ and
$$d_{j+1}-d_j=r[a+2R_j+o(1)].$$
These errors are uniform down to arbitrarily small $R_j>0$:
$(1-H)/r\le3$, and the erased stock and $r$ tend to zero uniformly.
The incremental passive identity now gives
$$\frac{S_{j+1}-S_j}{d_{j+1}-d_j}
       =\frac{2}{a+2R_j}-A+o(1).$$
Indeed the omitted survival cost $[1-J(r)]cd_{j+1}=o(r)$
and $T'(d)=15/11+o(1)$ there.

Since the $q$ mesh is $O(1/t)$ and the displayed square-root field
converges uniformly on compacts, summing gives
$$\frac{S_j}{\epsilon}=
 \int_0^{q_j}\left[\frac{2}{a+2R(y)}-A\right]dy+o(1),\qquad
 R(y)=(s_0+\sqrt{s_0^2+4y})/2.$$
This holds uniformly on every bounded $q$ interval, including when
$s_0=0$. There is a unique positive zero of the integral. Its hazard
$R_*$ satisfies
$$s_c<R_*<2s_c-s_0.$$
Indeed on using $y=R(R-s_0)$ the integrand times $dy$ is
$2A(s_c-R)(2R-s_0)dR/(a+2R)$. The positive weight
$(2R-s_0)/(a+2R)$ is strictly increasing for $R>s_0$. Integrating
between the two points symmetric around $s_c$ therefore makes the
cumulative integral strictly negative at $2s_c-s_0$.

Choose a hazard strictly between $s_c$ and $R_*$. After first reaching
it, choose the first pair of consecutive nodes with
$S_n\ge0\ge S_{n+1}$. Such a pair exists by the two strict integral
signs. Its $R_n$ converges to $R_*$, by uniqueness and the vanishing
mesh. A zero at either node is already an exact original return, so
assume strict inequalities. In particular $d_n,d_{n-1}\sim
\epsilon q_*$, where $q_*=R_*(R_*-s_0)>0$. Define
$$\phi(R,B)=2A R(s_c-R-B).$$
The incremental identity also yields
$$0<m S_n\le-\phi(R_*,0)+o(1).$$

## The last date with two genuine trims

At a prefix of demand $d$, allow a partial date $(x,2r,0,r)$,
$x=r+b$, with two solo-0 trims as in the
[original matching formulas](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#a-continuous-interpolation-of-full-diagonal-dates-for-large-positive-u).
The exact tie is
$$d-Q(r)=(u+1-d+Lr)b.$$
The trim on the physical left has length $l_1=b/(1+b)$, and the
required stocks on the right are
$$I=12b/[(1-x)(1-r)],\quad
 D=\frac{d+ar+2mr^2+(d-2+2mr)b}{(1-x)(1-2r)}.$$
Set $d_e=(6D+I)/(6+I)$,
$\tau=6d_e/(110-14d_e)$, and
$l_2=(14\tau-I)/(6+14\tau)=cd_e-I/(6+14\tau)$.

Take $d=d_n$ or $d_{n-1}$. Uniformly whenever $R=mr,B=mb$ stay in
a fixed bounded set of nonnegative values satisfying the tie,
$D=d+O(1/m)$, $I=O(1/m)$ and $b/d=O(1/t)$. Thus for all sufficiently
late games $D>0$, $(1+b)d-b>0$, $I\le7D/8$ and $0<\tau<1/9$.
These give the original core and erased comparisons and proper solo
probabilities. In particular the feasibility estimates do not depend
on the sign of the coefficient multiplying $b$ in the tie.

Inserting this partial date at such a prefix changes the head surplus
by $[\phi(R,B)+o(1)]/m$ uniformly over the bounded parameters. Here
is the calculation. Since $d=o(1)$,
$$m(d_e-d)=aR+2R^2+2RB+o(1),\quad
 I=12B/m+o(1/m),\quad l_2=cd_e-2B/m+o(1/m).$$
The value seen by player 2 just before the left trim is
$$l_1+(1-l_1)[2r+b+(1-x)(1-2r)(1-r)l_2]
 =cd_e+2R/m+o(1/m).$$
Its change from $cd$ is multiplied by the prefix survival $1+o(1)$.
Subtracting $T(d_e)-T(d)=(15/11+o(1))(d_e-d)$ gives precisely the
stated formula. The finite-$m$ surpluses are continuous along each
of the following exact paths.

If $v_0>0$, use the prefix of length $n$ and let $R$ run from zero
to $R_n$. At each point solve the tie for $b$. Its denominator divided
by $t$ is $u/t+R+(1-d)/t$, uniformly positive. The numerator is
nonnegative, and $B=[q_n-R(R-s)]/[u/t+R+(1-d)/t]$ is bounded.
At $R=0$ the partial date and its two trims compose to the canonical
solo-0 trim, giving $S_n$ exactly. At $R_n$ its extra stock vanishes
and the surplus is $S_{n+1}$. The signs close this case.

If $v_0\le0$, use instead the prefix of length $n-1$ and vary $B$
from zero to a fixed $B_*>0$. Solve the exact quadratic
$$ R^2+(B-s)R+[u/t+(1-d)/t]B-q_{n-1}=0 $$
for its positive root. On each fixed compact $B$ interval the
constant coefficient is strictly negative for all sufficiently late
games, uniformly there, since $q_{n-1}\to q_*>0$. The solutions
are continuous, positive, bounded and converge uniformly to the
positive solution $R(B)$ with constant term $v_0B-q_*$ and
linear coefficient $B-s_0$. At $B=0$ the actual surplus is exactly
$S_n$. If $v_0<0$, then $R(B)\to-v_0>0$ as $B\to\infty$, so
$\phi(R(B),B)\to-\infty$. If $v_0=0$, then $R(B)\to0$ and
$BR(B)\to q_*$. Thus its limit is $-2Aq_*$, which is strictly
smaller than $2\phi(R_*,0)$ because $R_*<2s_c-s_0$. In either
case first choose a finite $B_*$ for which
$\phi(R(B_*),B_*)<2\phi(R_*,0)$. The change from $B=0$ to this
endpoint is
$$[\phi(R(B_*),B_*)-\phi(R_*,0)+o(1)]/m<-S_n$$
for large games in the alleged sequence. The intermediate value
theorem gives an exact original crossing.

At every crossing the two different terminal solo owners have positive
aggregate probabilities for that fixed game. Diffuse subdivision and
the usual geometric rival-survival estimate therefore give the original
all-horizons conclusion with signed levels against every private
behavioral replacement. This contradicts the alleged sequence.

## Two necessary limits at the critical endpoint

**Ordinary mathematical corollary with an additional physical
interpolation.** On every hypothetical sequence of failures with
$m\to\infty$, $t=L/m\to\infty$ and $t/m\to0$, one necessarily has
$$m\rho\to37/340,\qquad u/t\to0.$$
Indeed the first-impulse test requires $G(\rho)>0$, which gives
$a+2m\rho<55/34$, hence $s<s_c$. The preceding theorem and
subsequence compactness force $s\to s_c$. The same bounds as above
keep $u/t$ bounded. Suppose on a subsequence it tends to $v_0\ne0$.

For small $B\ge0$ let $R(B)$ be the larger root of the limiting
quadratic
$$R^2+(B-s_c)R+v_0 B=0.$$
Its starting root $s_c$ is simple, hence this larger root stays
positive and simple on some fixed interval. Differentiation at zero
gives $R'(0)=-(s_c+v_0)/s_c$ and
$$\left.\frac{d}{dB}\phi(R(B),B)\right|_{B=0}=2A v_0.$$

If $v_0<0$, take only the first pulse and float core 1's target
at $6b$, with $b=B/m$. The exact forced tie is
$Q(r)+(u+Lr)b=0$. Its larger scaled root converges uniformly to
$R(B)$ near $B=0$. The closed [first-pulse formulas](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#the-first-interval-has-a-moving-core-payoff)
give, uniformly there,
$$m D=aR+2R^2-(1-2R)B+o(1),\quad
 m I=12B+o(1),\quad
 m\tau=(3/55)(aR+2R^2+2RB)+o(1).$$
The right-trim numerator multiplied by $m$ equals
$14m\tau-6B+o(1)$, positive at $B=0$ in the limit. Thus on a
fixed sufficiently small interval all stocks and probabilities are
feasible and the two terminal anchors are positive. As
$ml_2=(7/3)m\tau-B+o(1)$, the scaled actual head surplus converges
to $\phi(R(B),B)$. At zero its finite-table value is $mG(\rho)>0$,
whereas at some fixed small positive $B$ the limit is strictly
negative by the derivative. The floating first pulse crosses.

If $v_0>0$, find the first strictly negative canonical node after
the positive first one. Equality at any intervening node would
already solve the game. Write $S_n>0>S_{n+1}$ for the adjacent
signs, $n\ge1$. At $s_0=s_c$ the previously proved Riemann integral
is strictly negative for every $q>0$. Therefore $q_n,q_{n+1}\to0$,
since a negative node occurs before any fixed positive threshold for
large indices. Thus $R_n\to s_c$ and
$m(S_{n+1}-S_n)=\phi(R_n,0)+o(1)\to0$, which also gives
$m S_{n+1}\to0$. Moreover
$$m d_n\ge m d_1(\rho)\to s_c(a+2s_c)>0.$$
At that prefix attach the two-trim partial pulse with $b=B/m$, using
the larger root of its exact quadratic. For small bounded $B$ this
root again converges uniformly to $R(B)$, as $q_n\to0$. Feasibility
still holds on a fixed sufficiently short interval: $D=d_n+
[aR+2R^2+(2R-2)B+o(1)]/m$, $I=(12B+o(1))/m$,
and $(1+b)d_n-b\ge d_n-B/m$. The positive lower bound on $md_n$
therefore gives $I\le7D/8$ and nonnegative erased endpoints throughout.
Here $d_n=o(1)$, so the local passive-surplus expansion of the preceding
section still has error $o(1/m)$. Its requirement $b/d\to0$ was
used there only to verify feasibility.
At $B=0$ the actual head surplus is $S_{n+1}<0$. At a fixed
sufficiently small positive $B$ its change multiplied by $m$ tends to
$\phi(R(B),B)-\phi(s_c,0)>0$. Thus the negative node also crosses.
Both alternatives contradict failure, proving the second necessary
limit. The doubly tuned regime itself remains open.

## Two bounded unscaled deviations from the critical limit

**Stronger necessary condition in ordinary mathematics.** Under the
same three growth hypotheses, every hypothetical failure sequence has
$$t(s_c-m\rho)=O(1),\qquad u=O(1).$$
Write $\sigma=s_c-s>0$ and $w=u/t$. By the preceding result
$\sigma\to0$ and $w\to0$. Put $k_0=s_c(a+2s_c)>0$.

Use the [normalized composition](ASTRA_PULSE_MERGER__DOWNWARD_SMALL_ROOTS_ON_WITNESS_EIGHT.md#exact-composition-using-a-finite-reserve-of-core-1)
when changing more than one date. A physical left trim from incoming
stock $6s'$ to chosen stock $6b$ is possible when $b\ge s'$ and
preserves both normalized observables. A joint row produces new
required stock $6s''$, $s''=2b/[(1-x)(1-r)]$.
For bounded $R=mr,B=mb$, normalized demand $d=o(1)$, and a fixed
finite number of changed dates, the exact rational formulas give
$$m(d'-d)=aR+2R(R+B)+O(d+1/m),\qquad
 m\Delta S=\phi(R,B)+O(d+1/m).$$
For the first identity, normalizing $D$ by
$d'=(D+s'')/(1+s'')$ cancels the term $-2B$ in $m(D-d)$.
For the second, the normalized passive constant is
$2r(1+2b)/(1+b)=2r+O(1/m^2)$, and its survival is $1+O(1/m)$.
The prefix survival at any of the changed dates is $1+O(d+1/m)$:
this holds for the common full prefix by $\sum r_i\le d/a$ and
persists over the fixed suffix. Taylor expansion of $T$ then gives
the stated error. The constants are uniform on bounded scaled hazard
and extra-stock intervals. Along every priced partial row there is
also the exact identity
$$\phi(R,B)=2A[\sigma R-q+(w+(1-d)/t)B],\qquad q=d/\epsilon,$$
by its quadratic tie. At the single floating first pulse the same
surplus expansion holds with $d=q=0$ and its tie instead gives
$\phi(R,B)=2A[\sigma R+wB]$.

Suppose first that $t\sigma\to\infty$ on a subsequence. For canonical
nodes with $z=q/\sigma$ in a bounded interval one has $R\to s_c$
uniformly, $d=\epsilon\sigma z=o(\sigma)$ and $1/m=o(\sigma)$.
The increments satisfy
$$t\Delta q=k_0+o(1),\qquad
 m\Delta S=2A\sigma(s_c-z)+o(\sigma).$$
Thus the $z$ mesh tends to zero and the cumulative surplus divided
by $\epsilon\sigma^2$ converges uniformly on compact $z$ intervals
to $(2A/k_0)(s_c z-z^2/2)$. Choose an adjacent positive-negative
pair after, for example, $z=s_c$. At both nodes $q/\sigma\to2s_c$,
and for its last positive surplus $0<mS_n\le2A s_c\sigma+o(\sigma)$.
The pair has arbitrarily many predecessors. At each of the last
finitely many nodes $md\sim2s_c t\sigma\to\infty$.

Pass further so $w/\sigma$ has an extended-real limit. If this limit
is positive, $w\ge\eta\sigma$ for some $\eta>0$. Use the full
underfilled interval from $R=0$ to $R_n$ at the positive node.
Throughout it $B$ is bounded, since
$0\le q-R(R-s)\le q+sR$ and the denominator
$w+R+(1-d)/t\ge\eta\sigma+R$. The two trim stocks are $O(1/m)$,
whereas $md\to\infty$. The two exact endpoint surpluses have opposite
signs, giving a crossing.

For a nonpositive limit of $w/\sigma$, replace the final two dates at
the positive node. Use stocks $b_1=h/m$, $b_2=3h/m$ with $0\le h\le
2s_c$, solving for the positive root successively. The scaled demands
$q$ change by $O(1/t)=o(\sigma)$ on this fixed suffix, uniformly:
starting with $q/\sigma\to2s_c$, the constant term of each quadratic
is at most $-q+o(\sigma)$, so its positive root is bounded; the exact
normalized demand increment then proves the assertion at the next
date. The next stock covers $s''=(2+o(1))b_1$, including at zero.
The final stock and all trim corrections are $O(1/m)$, and the
erased and passive stocks at the suffix are positive of order $d$,
with $md\to\infty$. Hence all the trims and exact comparisons are
feasible along the path.

At $h=2s_c$ each scaled extra stock exceeds $s_c$ by a fixed amount.
Both positive roots now tend to zero: their linear coefficients tend
to positive constants, and their negative constant terms tend to zero.
Compare each new increment to its full counterpart using the exact
formula for $\phi$. The scaled full hazards tend to $s_c$, the
difference of the two $q$ values is $O(1/t)=o(\sigma)$ and
$(w+(1-d)/t)B\le o(\sigma)$ for this one-sided estimate. Therefore
each change in $m\Delta S$ is at most $-2A s_c\sigma+o(\sigma)$.
The two dates strictly overcome the one-adjacent-step allowance
$2A s_c\sigma+o(\sigma)$. At zero extra stock the surplus was
positive. This exact crossing excludes $t\sigma\to\infty$.

Finally take bounded $t\sigma=\kappa$, passing to a subsequence where
$\kappa$ converges. For each fixed nonnegative integer $j$ the
canonical recursion gives
$$tq_j=j k_0+o(1),\qquad
 mt S_j=2A[j\kappa s_c-k_0 j(j-1)/2]+o(1).$$
Indeed $R_j\to s_c$, $t\Delta q=k_0+o(1)$, and multiplying
the surplus error $O(d_j+1/m)$ by $t$ costs $o(1)$ since
$d_j=O_j(1/m)$. A sufficiently large fixed $j$ has negative
surplus, whereas the first node is positive. The first adjacent sign
change is therefore among a bounded number of dates, with both
surpluses $O(1/(mt))$.

If $u\to-\infty$, vary the floating first pulse from $B=0$ to a fixed
sufficiently small $B>0$. As $w\to0$, its larger root stays close
to the positive simple branch $s_c-B$ and the trim remains feasible
by the same scaled positivity as above. At its endpoint
$mt S=2A[\kappa R+uB]+o(1)\to-\infty$.
If $u\to+\infty$, perturb instead the last date of the first negative
node, using a fixed sufficiently small positive $B$. Its incoming
$d$ satisfies $md\ge k_0+o(1)$ and $md=O(1)$, so the larger-root
branch stays positive and both trims fit uniformly as in the preceding
critical-endpoint proof. The change from its full value, multiplied by
$mt$, is $2A[(u+1-d)B+O(1)]+o(1)\to+\infty$; here $tq$ is bounded
and $t(d+1/m)\to0$. Both signs yield original equilibria, proving
the necessary boundedness of $u$. This argument leaves a bounded
pair $(u,\kappa)$ at the critical scale.
