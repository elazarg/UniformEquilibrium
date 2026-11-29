# A three-player return with a sign-changing passive receipt

**Results in ordinary mathematics.** At the W8 singleton matrix
below, fix the higher rewards of recipients 0, 1 and 2 at their additive
values. Write $u,v,z$ for the centered rewards received by 3 on $03,13,013$.
There is an original uniform-equilibrium payoff whenever

$$u+2v\ge0,\qquad v+z\ge0.$$

The other eight higher rewards of 3 are arbitrary independent finite reals.
These include the passive reward of 3 at the actual joint exit $01$;
its size can reverse the sign of the passive receipt partway along the
construction. A second construction covers all three joining entries
nonpositive, again with all eight other higher entries arbitrary.
The positive-offer construction also extends to arbitrary W8 singleton
magnitudes under explicit tests on the three retained rows. An
[independent review](../feedback/ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS__BY_ASTRA_ORDINARY_DEGREE.md)
checks these results at the versions identified there.

An adaptive sequence of solo and three-player dates bounds the four
remaining prices on the entire nonpositive diagonal. The signed
region $u+2v\ge0$, $4(u+2v)+3(v+z)\ge0$ also has a uniform payoff
with all eight other higher rewards of 3 unrestricted. A
[second independent review](../feedback/ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS__BY_ASTRA_INTERIOR_CAP.md)
checks these two proofs. Full coverage of the unrestricted recipient
and the general Fin4 problem remain open. No Lean check or export is claimed.

## Original rewards and a stationary test

Four players use independent private stopping laws. The first nonempty
coalition $S$ pays $r_i(S)=\ell_i+Z_i(S)$, with
$\ell_i=r_i(\{i\})$. Live and perpetual play pay zero. The native
singleton matrix is

$$G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.$$

For $i=0,1,2$, passive centered rewards sum the singleton entries of
their quitters, while a participating reward multiplies that same sum
by $-3,-1,-1$, respectively. Put $k=Z_3(01)$. On dates with hazards
$(h,2h,0,h)$, $0<h\le1/2$, the two core players have zero
passive numerator and zero forced-Quit offer. Player 2 has passive
numerator $2h$, immediate offer $-2h$, and opponent survival
$J=(1-h)^2(1-2h)$. For 3 write

$$\begin{aligned}
 H(h)&=(1-h)(1-2h),\\
 P(h)&=-7h/5+2(k+1/5)h^2,\\
 Q(h)&=(u+2v)h+2(z-u-v)h^2.
\end{aligned}$$

These are its rival survival, passive numerator and forced-Quit offer.
Our two inequalities mean exactly $Q\ge0$ on $[0,1/2]$, since
$Q(h)/h$ is affine and equals $u+2v$ and $v+z$ at its endpoints.

Set $F=(1-H)Q-P$. It is strictly positive near zero, since
$P'(0)=-7/5$. If it reaches zero anywhere in $(0,1/2]$, the
constant hazards there give an original equilibrium. All four one-date
comparisons hold at the stationary values. Every unilateral replacement
faces a positive rival hazard, which bounds its survival geometrically
and justifies use of the stationary Bellman values with every signed
row shift. Hence assume $F>0$ throughout $(0,1/2]$.

## An absorbing return

Choose $0<p<1$ and put $T=5p/(1-p)$. Start with native continuation
$T e_2$ and prepend solo 3 of aggregate probability $p$,
then solo 2 of probability $s=4p/(5+4p)$, then solo 0 of probability
$l=7p/(15+19p)$. In physical order the three blocks run $0,2,3$.
The intermediate values after the first prepend are $(4p,6p,0,0)$.
After the second they are $(0,14p/(5+4p),0,16p/(5+4p))$, and after
the last they are

$$(0,0,l,d),\qquad d=55p/(15+19p).$$

The mover has zero native continuation on each block. Each quiet value
through its diffuse subdivision stays nonnegative by interpolation
between its nonnegative endpoints.

Given continuation $(0,0,U,D)$ with $0<D\le55/34$, choose $h$
from the tie $Q(h)-P(h)=H(h)D$. At zero the difference of the two
sides is $-D<0$; at $1/2$ it equals $F(1/2)>0$. It is a polynomial
of degree at most two and therefore has exactly one interior root.
The root $h(D)$ is continuous at all positive $D$ by uniqueness
and compactness. For $D=0$ put $h(0)=0$. Since
$Q-P=F+HQ>0$ at every $h>0$, the roots tend to zero with $D$.
The new continuation coordinates are

$$U_{\rm new}=2h+JU,\qquad D_{\rm new}=Q(h).$$

Here $0\le D_{\rm new}<D$, since the tie gives
$H(D-D_{\rm new})=F>0$. All four players' one-date comparisons are
exact. Player 2 has nonnegative current value and a negative Quit offer.
Iterating these prepends from $U=l,D=d$ brings $D$ down to zero.
In fact the positive continuous ratio $F(h)/(H(h)h)$ tends to $7/5$
at zero. All selected roots for $0\le D\le55/34$ lie in one compact
subinterval of $[0,1/2)$. Consequently $D-Q(h)\ge c h$
for a fixed $c>0$ there. Also $Q(h)\le M h$ for a fixed $M>0$;
this yields $D_{\rm new}\le M D/(M+c)$ and
the remaining sum of the selected hazards is at most $D/c$.
These bounds do not require that the passive receipts keep one sign.

The coordinates $U$ stay bounded by 4, the largest passive reward
of 2 on subsets of $013$, since every update is an expectation
with the old continuation. Each change of $U$ has absolute value
at most $2h+4(1-J)\le18h$. The limiting value $R(p)$ therefore
exists and is continuous by uniform convergence. As $p\downarrow0$,
all selected $h$ and their sum are $O(p)$, and all $U,D=O(p)$.
The tie gives $D-Q(h)=-P+(1-H)D=(7/5)h+O(h^2+hD)$.
Summing first this equation and then the updates of $U$ gives

$$ R(p)=l+(10/7)d+O(p^2),\qquad
 \lim_{p\downarrow0}R(p)/p=599/105>5.$$

In contrast $R(p)\le4$ throughout and $T\to\infty$ as $p\uparrow1$.
The intermediate value theorem gives a fixed interior $p_*$ with
$R(p_*)=T(p_*)$.

Truncate the prepended rows at successively larger finite lengths,
then subdivide the three solo blocks to maximum hazard tending to zero.
Repeat each resulting finite word in physical order. The seam error
in the displayed values tends to zero, and each full period has
rival survival at most $\max(1-p_*,1-s)<1$, even for a deviator
who never quits. For a deterministic deviating deadline, iteration of
the one-date inequalities costs the seam error times a geometric sum,
and its sole stopping date has at most one additional error of order
the maximum solo microhazard. This last estimate uses bounded literal
joining rewards on that table. The same argument up to infinity covers
Never. Any private behavioral replacement is a mixture of these choices
along the unique live history at each date. Every such law absorbs, so
the signed original shifts are restored also under deviation. For each
finite word its geometric rival bound controls finite-average convergence
uniformly over unilateral laws. This gives one original target
$\ell+T(p_*)e_2$ with the uniform all-horizons and all-deviations
contract. The terminal selection endpoint inspected is
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).

## A shorter interval test and an example

The same proof works if $Q\ge0$ only on $[0,b]$, for some
$0<b<1/2$, provided $Q(b)-P(b)>H(b)55/34$.
One first tests the sign of $F$ on $(0,b]$, and uses this endpoint
in the quadratic root proof. The identity $F>0$ still prices the decrease.
For the endpoint $1/2$ above, $F(1/2)>0$ is supplied by failure of
the stationary comparison itself.

For example take $k=100$, $u=v=z=56$, with all seven remaining
higher entries of 3 free. The diagonal stationary test has no zero,
since $Q=56(1-H)$, $1-H\ge2h$ and $P=-7h/5+(1002/5)h^2$.
The sign of $P$ changes at $h=7/1002<1/140$. As long as $P<0$,
one has $Q<168/140$, $-P<1/100$, and $H>1-3/140$.
Thus $(Q-P)/H<3/2$ throughout its negative segment. Even the smaller
endpoint bound $55/34$ in the shorter interval test exceeds $3/2$.
The earlier three-player test requires a negative passive drift through
a date with $(Q-P)/H>4$, which is impossible here.
[Earlier three-player test](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#the-two-zero-arm-at-arbitrary-singleton-magnitudes)

This comparison concerns the diagonal producers. Other stationary profiles
can depend on the seven freely specified entries.

The [three-price proof](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md)
allows every $u,v,z$ on its additive completion and permits some
coordinated movements of the other entries. Here their independent
variation leaves a sign restriction on the joining polynomial. The
unresolved case includes $u+2v<0$, where a mixed row near zero pays 3
a strictly negative value and the positive continuation iteration breaks.

## A complementary sector with a nonpositive joining offer

Suppose $k\le-1/5$ and $Q(h)\le0$ on $[0,1/16]$. The three
retained rows still have the W8 values. The seven unused higher
entries of 3 are completely arbitrary. Then this table also admits
an original uniform-equilibrium payoff. In terms of the three literal
joining prices, the two tests are $u+2v\le0$ and
$u+2v+(z-u-v)/8\le0$.

Use the finite-simplex construction in the
[three-price proof](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md#free-hazards-on-a-finite-race).
Here are the changes needed in its proof. On a race date with core hazards
$x_j,y_j$ and third hazard $r_j$, the unnormalized passive receipt of 3
acquires $\delta x_j y_j$, where $\delta=k+1/5\le0$. Its forced offer uses
the three literal prices without modification. Propagate the changed
passive receipt when defining the Wait values $Z$, the advantages $D_j$,
and the Brouwer map. The same simplex argument gives $D_j\le\lambda$
with equality on the positive simplex weights.

Write $S_j$ for the cores' initial survival to row $j$ and $S_e$ for
their survival through all race dates. In the notation of that proof
the true starting value now satisfies

$$Z_b=S_e Z_e+\sum_jS_j(g_j/6-f_j/5)-(7/5)L
       +\delta\sum_j S_jx_jy_j.$$

The last term is nonpositive. In the proof of the upper $R$ exclusion,
the two upper bounds on $Z_b$ at $c=0$, and the upper $p$ exclusion
in (1), this extra term strengthens each required inequality.
At $R=0$ the first-date core hazards still decay exponentially in
$N$, so the first forced offer remains $O(p(3/4)^N)$, including when
$c$ is interior. Thus $c=0$ is excluded and $|Z_b|=O(p(3/4)^N)$
at all fixed points as before.

At the small $p$ face the upper bound on $Z_b$ gives $L=O(p)$
and $S_e=1-O(p)$, hence $R=O(p)$. The sums of both $x_j$ and $y_j$
are $O(p)$ by the unchanged core recursions. Consequently
$|\delta|\sum S_jx_jy_j=O_\delta(p^2)$, uniformly in $N$. This
preserves the expansion of (1) and the strict first-order lower $p$
exclusion, after $p_0$ is chosen for the fixed table. The same upper
bound on $Z_b$ proves the strictly positive lower bound on $s$ along
any fixed-point sequence, by the argument at $c=0$.

At $c=1$ the initial value is exactly zero. The balance becomes
$(7/5)L\le S_e Z_e$ and the original calculation still gives
$p<1/40$. All passive receipts there are nonpositive. At the first
positive $r$ one now has
$(7/5)r\le (7/5)r-2\delta r^2=H(r) Z'\le H(r)55/619$.
It follows that $r<1/16$. Its positive simplex weight gives
$\lambda=Q(r)-0\le0$, while the upper $c$ face forces $\lambda\ge0$.
At an interior $c$ the unmodified scalar projection already gives
$\lambda=0$. These exhaust the fixed points. The original proof's
successive finite returns, geometric rival bound, and subsequence of
bounded $p$ now yield the full behavioral uniform conclusion.

This sector includes $u+2v<0$. When $Q$ has both signs near the
hazards required by the two different returns, neither construction
justifies choosing a positive continuation on every active date.

## All nonpositive joining entries, with arbitrary passive rewards

The full negative orthant $u,v,z\le0$ gives an original uniform
equilibrium for every value of $k$ and the other seven higher rewards
of 3. More generally, the simplex works for $-1/5\le k\le0$ when
$Q(h)\le0$ for $0\le h\le9/50$.

For the orthant, if $k\ge0$, the sure pair $01$ works. Its members
want to quit, 2 prefers waiting, and the erased player prefers the
passive payoff $k$ to joining for $z$. If $k<-1/5$, use the
preceding section. At any other $k$ it suffices to prove the more
general claim, because each value of $Q$ averages $0,u,v,z$.

Now $0\le\delta=k+1/5\le1/5$. Keep $p\le1/12$ and $R\le2/5$ as in
the finite-simplex proof. Write $B=\sum S_jx_jy_j$. The estimates
below handle its positive contribution at fixed points. Since $y_j<1$,
$B\le L+G/6\le L+p$. If $Z_b\ge0$, its balance gives

$$ L\le(5/6) S_e Z_e+p,\qquad S_e\ge1-3p-3L. \tag{A}$$

One also has

$$L\ge S_e(e^{3R}-1)/3. \tag{B}$$

Indeed $(1-x_j)(1-y_j)\le e^{-3r_j}$ as $x_j\ge r_j$ and
$y_j\ge2r_j$. Thus $S_j\ge S_e\exp(3\sum_{i\ge j}r_i)$.
The sum giving $L/S_e$ dominates an upper-endpoint Riemann sum
for $\int_0^R e^{3s}\,ds$. At $R=2/5$, (B) implies $L\ge(16/25)S_e$
by the quadratic Taylor lower bound for the exponential. But (A)
and $Z_e<7/25$ give $L\le(7/30)S_e+1/12$ and $S_e\ge5/17$.
These inequalities contradict one another. Thus the upper $R$ face
is impossible.

At $c=0$, the core-only telescope in the three-price proof yields
$\sum S_j f_j/5\ge1.5p-1.2L-(12p/5)(3/4)^N$. Its derivation from
$S_e\ge1-3p-3L$ does not require a sign assumption on $Z_b$. The
extra term in the upper bound on $Z_b$ is at most $(L+p)/5$.
Consequently $Z_b\le-0.3p+(12p/5)(3/4)^N$. This also holds with
an additional $o(1)$ when $s\to0$ and $p$ stays away from zero, by
the same core telescope evaluated at $F=4p+o(1),G=6p+o(1)$.
The first forced offer at $R=0$ still gives the exclusion of $c=0$
and the $O(p(3/4)^N)$ seam estimate. Eventually $s$ is bounded
away from zero in each sequence with $p\ge p_0$ fixed below.
At the lower $p$ face (A) holds up to the seam error, so again
$R=O(p)$ and $\delta B=O(p^2)$. The strict small-$p$ exclusion
is unchanged.

It remains to exclude the upper $p$ face, where $p=1/12$.
The strengthened version of (1) from the exact two passive recursions is

$$U_b+(10/7)Z_b\le
 (1-l)[5p(1-s)+(37/42)s]+(10/7)[\delta B-(1-S_e)Z_e].\tag{C}$$

At this face the seam estimate allows errors $o(1)$ as $N$ grows
in (A) and its consequences. We give strict margins throughout.
Put $E=Z_e$. Always $x_j\le R+1/24$ since
$g_j\le G/2\le3p$, and $y_j\le2R+1/24$ since $f_j\le3F/4\le3p$.
Thus $\delta B\le (R+1/24)(1-S_e)/5$ by
$x_jy_j\le x_j(x_j+y_j-x_jy_j)$. If $E\ge9/100$ the square bracket
in (C) is nonpositive. The original upper $p$ estimate then applies.
When $E<9/100$ we have $l=0$ and $s=E/4$, since a positive $l$
requires $s=1/16$ and $E\ge1/4$.

For clarity write $J_E=5/12+(37/42-5/12)E/4$ for the first term
of (C) on this range. The strict bounds in the table follow directly
from (A), (B) and the series inequality
$(e^{3R}-1)/3\ge R+3R^2/2+3R^3/2$.

| Range of $E$ | Upper bound on $L$, up to $o(1)$ | Lower bound on $S_e$, up to $o(1)$ | Strict upper bound on $R$ |
| --- | --- | --- | --- |
| $[0,1/20]$ | $1/8$ | $3/8$ | $6/25$ |
| $[1/20,7/100]$ | $17/120$ | $13/40$ | $29/100$ |
| $[7/100,9/100]$ | $19/120$ | $11/40$ | $7/20$ |

In the first interval use $B\le(2R+1/24)(L+1/12)$. The right
side of (C) is at most
$J_{1/20}+(2/7)(12/25+1/24)(1/8+1/12)+o(1)<5/11$.
In the second and third intervals bound the square bracket by
$\max(0,(R+1/24)/5-E)$. The respective upper bounds from (C) are
$J_{7/100}+(10/7)((29/100+1/24)/5-1/20)$ and
$J_{9/100}+(10/7)((7/20+1/24)/5-7/100)$.
Both are strictly less than $5/11$. This proves the upper-face
exclusion for all large $N$ and hence $U_b=T$.

At $c=1$, $R>0$, $Z_b=0$ and $B=2\sum S_jr_j^2\le2R L$.
Consequently $(31/25)L\le S_e E$ by the exact balance and $R\le2/5$.
By (B), $R+3R^2/2\le (25/31)E<7/31$.
The left side at $9/50$ exceeds $7/31$, so the first positive
$r$ is smaller than $9/50$. Its assigned Wait value is 0, since
all earlier hazards vanish. As $Q(r)\le0$, its positive simplex
weight forces $\lambda=0$ just as in the preceding section.
This supplies the same absorbing finite-word construction against
all unilateral replacements.

## The retained rows at arbitrary W8 singleton magnitudes

The positive-joining proof extends beyond the additive base. Use any positive
singleton magnitudes in

$$G=\begin{pmatrix}0&-a&-c&A\\-b&0&-d&B\\
 l&m&0&-k_2\\e&-f&H_0&0\end{pmatrix}.$$

For each $i=0,1$ let $j$ be its mate. On the three nonempty subsets of
$\{j,3\}$ assume that its joining entry $Z_i(S\cup\{i\})$ is a common
real multiple of its passive entry $Z_i(S)$. Both multiples and the
two passive pair entries $Z_0(13),Z_1(03)$ are independently arbitrary.
All fourteen higher entries of these two recipients involving 2 are free.
For $y\ge0$ set

$$q_3=y,\quad q_2=0,\qquad
 q_1=\frac{Ay}{a-(Z_0(13)+a-A)y},\quad
 q_0=\frac{By}{b-(Z_1(03)+b-B)y}.$$

Stop at the first $y_*>0$ where one of $q_0,q_1,q_3$ equals one.
This always exists by time 1, since each fraction starts at zero
and increases until its first pole, reaching one before that pole.
Both denominators are strictly positive through the endpoint.
Use actual Bernoulli rival laws on this interval to compute the
passive numerators $P_i$, forced-Quit offers $Q_i$, and deleted
survival factors $H_i$. The only additional retained-row conditions are

$$P_2(y)\ge0,\qquad Q_2(y)\le P_2(y)\qquad(0\le y\le y_*).$$

These are polynomial sign tests of degree at most three after
multiplication by the two positive linear denominators. They include
every one of the seven higher joining and four higher passive entries
of 2, and allow signed joining entries. For the erased recipient 3
the sufficient price assumptions are

$$Q_3'(0)\ge0,\qquad Q_3(y_*)\ge0.$$

The passive pair $Z_3(01)$ and all seven higher entries involving
2 in this row are independent arbitrary reals. The two tests imply
$Q_3(y)\ge0$ throughout the interval since the product of the two
positive denominators times $Q_3(y)/y$ is affine. Under these hypotheses
the original game has a uniform-equilibrium payoff for all own levels.

Here are the details of the changes to the proof. A counterexample
necessarily has $U=fA/a-eB/b>0$, $\det G>0$, and strictly positive
column $G^{-1}e_2$, by the necessary condition (N) of the
[nonmatching-pair proof](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md).
It suffices to assume these conditions. The rational hazards annihilate
$P_0,P_1$ by their bilinear expansions, so also $Q_0=Q_1=0$. One has
$P_3(y)=-Uy+O(y^2)$ and
$P_2(y)=S y+O(y^2)$, $S=lB/b+mA/a-k_2$. Thus
$F(y)=(1-H_3)Q_3-P_3$ is positive near zero. At any positive zero
the stationary profile is an equilibrium, since
$P_2/(1-H_2)\ge P_2\ge Q_2$ and the three mixers are indifferent.
Otherwise $F>0$ on the entire interval. If only 3 is sure at the
endpoint then $Q_3-P_3=F+H_3Q_3>0$ there. Prescribe this endpoint,
and after a blank let 1 alone quit uniformly over the next $n$ dates.
By waiting, 3 then faces the negative singleton $-f$, while an early
stop beats 1 for native zero and ties 1 with probability at most $1/n$.
Its best native punishment payoff is at most $\max(0,Z_3(13))/n$.
For large $n$, 3 prefers the prescribed sure Quit. All other players
face sure 3 and their true comparisons hold as stated. This supplies
an original equilibrium with absorption by time $n+1$ under every
unilateral replacement.

It remains that some core is sure at $y_*$. Use the solo preparation
in [the arbitrary-magnitude return](ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md#the-two-zero-arm-at-arbitrary-singleton-magnitudes).
For completeness put
$L=H_0+fc/a-ed/b$, $V=AL-cU$, $W=BL-dU$. Condition (N)
gives $L,V,W>0$ and $\det G=laW+mbV-k_2abL$.
From $T e_2$, $T=k_2p/(1-p)$, prepend solo 3 of probability $p$,
then solo 2 until the first core coordinate reaches zero, then that
core's solo until its mate reaches zero. If $Bc\ge Ad$, set
$E=Bc-Ad$ and $K=bc+(bA+E)p$. The final values of 2 and 3 are
$lEp/K$ and $bVp/K$ respectively. If $Bc<Ad$, set
$E=Ad-Bc$, $K=ad+(aB+E)p$. Their final values are $mEp/K$
and $aWp/K$. To verify these, the probability of solo 2 is
$Ap/(c+Ap)$ in the first case and $Bp/(d+Bp)$ in the second.
The final solo has probability $Ep/K$ in both cases. These
identities also show that quiet coordinates stay nonnegative
and that 3's initial value $D$ for the race is positive and bounded.

For any such $D$ solve $Q_3-P_3=H_3D$. After multiplying by the
two denominators, the residual has degree at most two and strictly
opposite endpoint signs. The previous uniqueness and contraction proof
applies on the compact interval $0\le D\le\max(e,H_0)$, since
$F(y)/(H_3(y)y)\to U>0$ and $Q_3=O(y)$. In particular $\sum y=O(D)$,
including for every tail. The passive coordinate of 2 stays
nonnegative and covers its true Quit offer by the two retained-row
tests; its updates have uniformly summable variations and bounded
continuous limit $R(p)$.

As $p\downarrow0$ summation gives
$R=(\text{initial value of 2})+(S/U)D+O(p^2)$ just as for the
displayed W8 base. Substitution and the determinant identity give

$$\lim_{p\downarrow0}\frac{R(p)-T}{p}
 =\begin{cases} A\det G/(abcU),&Bc\ge Ad,\\
                 B\det G/(abdU),&Bc<Ad .
   \end{cases}$$

Both signs are strict, while the bounded $R$ is below $T$ near
$p=1$. A fixed interior scalar crossing and the same truncation and
diffusion as in the first section give one original uniform payoff.
The positive solo probabilities of 2 and 3 bound the deleted survival
away from one. These raw polynomial tests leave the nonlinear decision
for arbitrary retained rows and arbitrary erased prices open.

## Bounded remaining prices on the whole nonpositive diagonal

Return to the fixed W8 matrix and its three additive retained rows.
There is a single finite $K$ such that any counterexample with
$Q(h)\le0$ on $[0,1/2]$ satisfies

$$-1/5<k<6/5,\qquad
 \max(|u|,|v|,|z|)<K.$$

The seven higher entries involving 2 in the erased row remain completely
unbounded. In particular neither an upper bound on these seven entries
nor the stationary comparisons on the four-player ray enter the proof.
There is a growing return for the large positive $u$ arm.

Put $\alpha=u+2v$, $\beta=v+z$. The diagonal condition is
$\alpha,\beta\le0$ and $Q(r)=r[\alpha+2(\beta-\alpha)r]$.
If $k\le-1/5$ the nonpositive-offer simplex applies. If $k\ge6/5$
the stationary comparison $F=(1-H)Q-P$ is nonpositive at $1/2$ and
strictly positive near zero. Assume neither conclusion occurs.
Then $\delta=k+1/5\in(0,7/5)$ and $F>0$. At $r=1/4$ one has
$1-H=5/8$, $P\ge-7/20$ and $Q=(\alpha+\beta)/8$.
Thus $\alpha+\beta>-112/25$, and both parameters lie in $[-5,0]$.
We may also assume $z>k$, since otherwise the sure pair $01$ works.
It follows from $u=2(z-\beta)+\alpha$ that $u$ is bounded below.
It suffices to solve all sufficiently large positive $u$ uniformly over
$\alpha,\beta\in[-5,0]$, $\delta\in[0,7/5]$. Indeed $v=(\alpha-u)/2$
and $z=\beta-v$.

Start from $T e_2$, $T=5p/(1-p)$, with $0<p\le1/2$. Prepend the two
diffuse solos 3 and 2 of probabilities $p$ and $4p/(5+4p)$ as in the
first section. Write $\tau=p/(5+4p)$. Their incoming state for the
race is $(0,W,U,Z)=(0,14\tau,0,16\tau)$. At each step first prepend
a diffuse solo 0 of aggregate $l$ to trim $W$ to $I=(1-l)W-6l$.
Then prepend a joint date of hazards $(x,2r,0,r)$ with
$x=r+w/6$. Core 0 has zero Wait and Quit. Core 1 has Quit $w$ and
Wait $-w+(1-x)(1-r)I$, so its tie asks for
$I=2w/[(1-x)(1-r)]$.

Set $\theta=1/u$ and, for $0\le r\le47/100$, define

$$w(r)=\frac{-6\theta Q(r)}{1+2(\beta-\alpha)r\theta},\qquad
 I(r)=\frac{2w(r)}{(1-x)(1-r)},\qquad
 D(r)=\frac{-(x-12r/5+2\delta xr)}{(1-x)(1-2r)}.$$

For sufficiently small $\theta>0$, the denominators are positive and
$w,I\ge0$ throughout. The erased person's literal forced offer equals
$Q(r)+(w/6)[u+2(\beta-\alpha)r]=0$ exactly. Its Wait equals zero
when the trimmed state has third value $D(r)$. Eliminating
$l=(W-I)/(6+W)$ from the two trimming equations, the remaining scalar
residual is

$$G(r)=D(r)-\frac{6Z+W+(Z-1)I(r)}{6+W}.$$

There is a uniform $\theta_0>0$ such that for $0<\theta\le\theta_0$,
every $0\le W\le1$, $0\le Z\le8/7$, and all three bounded reward
parameters above, the following hold on $[0,47/100]$:

$$G'(r)\ge1,\qquad G(47/100)>0,\qquad I(r)\le r/2,\qquad x<1.$$

To check existence of this single threshold, all the rational functions
and their first $r$ derivatives extend continuously to $\theta=0$
on the compact parameter box, with denominators bounded away from zero.
At $\theta=0$ one has $w=I=I'=0$, $x=r$, and

$$D(r)=\frac{(7/5)r}{1-r}
       +\frac{2(7/5-\delta)r^2}{(1-r)(1-2r)}.$$

The second summand is increasing and the first has derivative at least
$7/5$. At the right endpoint the first summand alone exceeds $8/7$,
whereas $(6Z+W)/(6+W)\le8/7$. These strict margins and $I(0)=0$
give all four uniform estimates by continuity.

Now $G(0)=-(6Z+W)/(6+W)$. Its unique zero $r$ is continuous in
the data, with $r=0$ when $W=Z=0$. The derivative bound gives
$r\le Z+W/6$. Initially $Z=8W/7$, and at every later step $Z=0$.
In either case $r\le4W/3$, $I\le2W/3$, and $w\le I/2\le W/3$.
Thus the proposed trim is feasible, $0\le l<1$, and the selected
row gives precisely the next core and erased values $(w,0)$. The
other active core remains zero. The quiet player 2 has passive
numerator $2r+w/6$ and forced offer its negative. The trim preserves
nonnegativity for all quiet owners since $I,Z_{\rm trimmed},U_{\rm trimmed}$
are nonnegative by interpolation with the solo 0. If $W$ reaches
zero the recursion simply stops. Otherwise its geometric decay makes
the total remaining $r,w,l$ bounded by a constant times $W$ uniformly.

The limiting passive value $R(p)$ of 2 is consequently continuous and
bounded by 4. The initial $W,Z$ are $O(p)$, so all hazards and the sum
of all hazards are $O(p)$ near zero. Telescoping $W,Z,U$ gives

$$14\tau=\sum w+6\sum l+O(p^2),\qquad
 16\tau=(7/5)\sum r-\sum w/6-\sum l+O(p^2),$$
$$R(p)=2\sum r+\sum w/6+\sum l+O(p^2).$$

For the first identity use $W-I=(6+W)l$ and
$I=2w+O(w(r+w))$. For the second, the exact passive numerator on
the joint row is $-7r/5+w/6+2\delta xr$, the joint survival is
$1-O(r+w)$, and the trimmed value is $(1-l)Z+l$. The errors
sum to $O(p^2)$ by the total-hazard bound. The same estimate handles
the survival factors in the passive coordinate of 2. Elimination gives
$R(p)/\tau\to599/21>25$, while $T/\tau\to25$.
At $p=1/2$, $T=5>4$. An interior scalar crossing closes the return.
Truncation, diffuse subdivision of every solo, and the two fixed solo
anchors give the original behavioral and finite-horizon conclusion
with target $\ell+T e_2$, as in the first section. A deviating deadline
still tests at most one exceptional solo microdate in the whole play,
irrespective of the number of inserted trims. This proves a compact
residual in the four tested prices on the nonpositive diagonal.

## A broader nonnegative-slope region at every passive price

At the fixed additive retained rows, the original uniform conclusion
also holds whenever $\alpha=u+2v\ge0$ and $4\alpha+3\beta\ge0$,
where $\beta=v+z$. All eight other higher rewards of 3 remain free.
If $\beta\ge0$ this is the first theorem. If $\beta<0$ and $k\ge6/5$,
the stationary comparison at $1/2$ gives the conclusion as before.
Assume $k<6/5$, so $\delta=k+1/5<7/5$.

Take $b=3/14$. The assumptions give $Q\ge0$ on $[0,b]$ by the
affineness of $Q(h)/h$. On this interval the row-2 update
$U_{\rm new}=2h+J(h)U$ is a convex combination of $U$ and
$2/(4-5h+2h^2)$ for positive $h$, and at $h=0$ simply retains $U$.
Thus $U\le M=2/(4-5b+2b^2)$ at every step, since the solo initialization
$l=7p/(15+19p)$ is at most $7/34<1/2$. Choose the upper endpoint
$p=M/(5+M)$ so that $T=M$. Throughout the resulting range the
initialized value of 3 satisfies

$$d(p)\le\frac{55M}{75+34M}<\frac{(7/5)b}{1-b}
 \le\frac{-P(b)}{H(b)}\le\frac{Q(b)-P(b)}{H(b)}.$$

The strict inequality follows by inserting $b=3/14$; the next one
uses $P(b)\le-(7/5)b(1-2b)$. Either the stationary comparison
vanishes on $(0,b]$, or the quadratic tie has opposite endpoint signs
for every positive continuation needed by the first construction.
Its unique-root argument, tail bound and small-$p$ slope remain valid.
At the upper endpoint $R\le M=T$, sufficient for an interior or
upper-endpoint scalar crossing because the small-$p$ inequality is strict.
The same two positive solo anchors and finite returns give the fixed
original target. This sector allows the joining offer to become negative
before the first sure hazard on the diagonal.
