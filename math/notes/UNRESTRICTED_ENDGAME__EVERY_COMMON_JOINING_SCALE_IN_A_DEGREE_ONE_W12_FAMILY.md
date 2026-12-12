# All common joining scales in a W12 family with equal degrees

There is an open family in residual joining word **117244961** with an
original signed uniform-equilibrium payoff at **every** positive common
joining scale. The hard singleton degree and the negative joining-matrix
degree both equal one. At the displayed calibration every $K\ge1$ excludes
every sure opening, and has a proper three-owner stationary equilibrium.
The all-scale payoff conclusion itself allows twelve of the sixteen higher
passive receipts to be fixed arbitrarily before or after the parameters.
This is a family of directions inside the word.

## Fixed inputs

Use the W12 singleton matrix
$$G=\begin{pmatrix}
0&3&8&-3\\4/5&0&8/5&-6/5\\-21/20&189/20&0&-21/20\\
9/10&-9/5&-6/5&0
\end{pmatrix}.$$
The joining direction in increasing binary order of the nonempty rival
sets of each recipient is
$$
\begin{array}{c|rrrrrrr}
0&-1&-1&-1&34&2&-\epsilon/2&-1\\
1&1&-1&-100000&-21&1&1&1\\
2&-4&-10&-1&1&1&1&1000\\
3&-8&1&-1&1&-1&-1&-1
\end{array}
\qquad \epsilon=10^{-7}.
$$
Write $d$ for this fixed direction. At scale $K>0$ keep $G$, the sixteen
higher passive prices and the signed own singleton levels fixed. Add
$K d_i(S)$ to $Z_i(S)$ to obtain the participating receipt at $S+i$.

For the all-scale proof take $Z_2(03)=-9/10$, $Z_3(02)=1/2$,
$Z_2(013)=-1000.5$, and any $Z_0(23)\le8$. The other twelve higher passive prices are unrestricted. For the stronger sure
exclusion and the common-child comparison use all the higher *passive*
prices of the [positive-lone-outsider table](UNRESTRICTED_ENDGAME__TWO_OPPOSITE_REFUSALS_ON_ONE_PHYSICAL_CHILD.md#a-positive-lone-outsider-at-a-mixed-triple).
These obey the just-stated restrictions. Relative to that table the
only direction change is $d_2(0)=-4$. It strengthens the negative
outsider receipt at 02 near $K=1$ and leaves the two-date argument valid.

## Sure 2 at low scales

Owner 2 quits, 0 waits, and 1 and 3 use odds one independently at the
first date. Against sure 2 the two mixed owners are indifferent since
$d_1(2)+d_1(23)=d_3(2)+d_3(12)=0$. All four joins of 0 at rival sets
containing 2 are negative. After a blank prescribe certain 013 next.
The maximum native receipt of a refusing owner 2 on that child is
$-1000.5+1000K$. Its first-date joining numerator in odds coordinates
is $K[d_2(1)+d_2(3)+d_2(13)]=-8K$; the omitted common factor is the
positive rival blank probability. Thus sure 2 is optimal whenever
$K\le1000.5/1008$. All deviations terminate within two dates and gain
the same recipient translation, including deviations by the refuser.

## A sure-1 alternative and a proper 023 response for every $K\ge99/100$

First consider a cheap higher passive receipt in row 1. Against sure 1
there is a proper rival product with odds $a,v,w$ for 0,2,3. Its three
contacts amount to
$$v=(1-a)/(1+a),\qquad
w=(10+a)/(1+1000a)=(1+v)/(2-v).$$
The two expressions for $w$ cross on $0<a<1$: at zero their values
are $10,2$ and at one they are $11/1001,1/2$. At a crossing,
$w\ge1/2$, so $a\le19/998$, while $0<v<1$ and $w\le2$. The joining
numerator of 1 is therefore
$$a-v-21w-100000av+aw+vw+avw>-2000.$$
If any passive receipt $Z_1(S)\le-2100K$, including a foreign singleton, use this rival
product and prescribe certain $S$ after refusal and a blank. The best
native child receipt for 1 is at most $-2099K$, since every corresponding
join of 1 is at most one. This is a signed-payoff equilibrium
terminating within two dates. Otherwise, at $K\ge.99$ every one of its
passive receipts, including singletons, exceeds $-2100K$.

Use $x,y,t$ for the odds of 0,2,3 and keep 1 quiet. At proper odds the
stationary condition for owner $i$ compares $K$ times its joining
numerator $\sum_{S\ne\varnothing}d_i(S)x_S$ to $m_i$, its mean passive
receipt conditional on a nonempty rival set. Equality permits mixing;
$m_i$ above the joining numerator permits waiting. Set $h=1/K$.

For $1/2\le t\le21/10$ solve row 2 first:
$$
 (4-t)x=t-hm_2(x,t),\qquad
 m_2=-21/20+(3/20)xt/(x+t+xt).
$$
The mean is nondecreasing in $x$, lies in $[-1.05,-.9]$, and the
left side is strictly increasing from zero to infinity. The unique
positive solution depends continuously on $t$. At $t=1/2$ it lies at
most $(.5+1.05/.99)/3.5<.447$; at $t=2.1$ it exceeds one. Stop at
the first subsequent $t_*$ at which $x=1$.

On $[.5,t_*)$ solve row 3 at this $x$:
$$ (1-x)y=8x+h m_3(x,y),\qquad
 m_3=\frac{.9x-1.2y+.5xy}{x+y+xy}.
$$
The right side decreases in $y$ and is positive at zero. The unique
positive solution varies continuously. At $.5$, $y\le(8x+.9/.99)/(1-x)<8.12$.
At $t_*$ it tends to infinity, since $8x+h m_3\ge 8x-1.2/.99$.
Throughout the interval $x\ge1/7$ and $y>1/2$. Indeed when $h\le1/2$,
$8x+h m_3\ge8/7-.6>1/2$. When $h\ge1/2$, the row-2 equation gives
$x\ge(.5+.45)/3.5$, so $8x-1.2/.99>1/2$.

The row-0 joining numerator is $-y+34t-(\epsilon/2)yt$. At $t=.5$
this exceeds $8/.99\ge h m_0$ by the bound on $y$ and the upper bound
8 on every passive receipt of 0 against rivals 2,3. As $t\uparrow t_*$
the numerator tends to minus infinity and the mean stays bounded for
each fixed finite $Z_0(23)$. An interior $t$ gives equality. The quiet
owner 1 has joining numerator
$$
 x-y-21t+xt+yt+xyt-100000xy
 \le 3.1+4.2y-(100000/7)y .
$$
For $y>1/2$ this is strictly below $-7000<-2100<h m_1$.
Thus every choice of the twelve free prices is covered by the triple
or the sure-1 alternative. At the calibrated row-1 prices the floor
always holds and the triple works for every $K\ge.99$. In fact
the all-scale existence proof permits all three foreign singleton receipts
of 1 and $G_{01},G_{21},G_{31}$ to range independently over the full real
line. The low sure-2 owner uses only $Z_2(013)$
in its punishment; its rivals' first-date tests use only joins. The
proper 023 branch reads just $G_{20},G_{23},G_{30},G_{32}$ for the
two graphs and uses $G_{02},G_{03}$ only through their upper bound
8 in the row-0 comparison. These latter two therefore also admit
arbitrary values at most 8. This extension concerns the payoff conclusion;
the assertion of hard singleton degree one concerns the displayed
matrix and its neighborhood.

Each player faces geometric rival absorption under every unilateral
replacement. The stationary comparisons consequently give unrestricted
terminal optimality, restoration of arbitrary signed own levels, and
the fixed uniform payoff by geometric truncation. The intervals overlap
strictly since $.99<1000.5/1008$. This covers every common scale.

## Equal degree, no sure opening and openness

For $A=-[d_i(j)]$ the principal determinants in lexicographic support
order, grouped by sizes two, three, four, may be checked directly.
Every donor is invaded. At target $(1,13,191,3331)$ in
$\min(u,Au-v)$ exactly the support 013 is feasible; its determinant
is $134>0$. The exact arithmetic below records the details. Hence
$A$ is $R_0$, its degree is one, and multiplying it by any $K>0$
preserves the degree. The strict W12 matrix $G$ has degree one.

For the specified no-sure calibration the sure 0,1,3 faces are
excluded exactly as in the [equal-degree refusal calculation](UNRESTRICTED_ENDGAME__TWO_OPPOSITE_REFUSALS_ON_ONE_PHYSICAL_CHILD.md#equal-joining-degree-and-an-interval-with-no-sure-opening).
The more negative $d_2(0)$ preserves sure 0's forced refusals. From
sure 1 the joining numerator is below $-300K$ at the only remaining
candidate; its passive child floor is $-3/2$. With sure 2, owner 0
waits and both other rivals must use odds one, leaving its threshold
$-8K$. For $1\le K\le2$ every immediate-Quit receipt exceeds $-8K$:
the potentially low pair at 02 pays $-1.05-4K$, and at 12 it pays
$9.45-10K$. The higher participating entries also exceed the threshold;
their passive values on 01,03,13,013 are respectively
$1+10^{-8},-.9,-1.5,-1000.5$, and their joins are $-1,1,1,1000$.
For $K\ge2$ use the independent constant hazard $1/2$ on the child.
Conditional on reaching any rival cohort $S$ its native expected
receipt is $Z_2(S)+K d_2(S)/2$. Earlier solo Quit gives zero. All seven
cohort expectations are strictly above $-8K$: on 013 the value is
$-1000.5+500K$, on 1 it is $9.45-5K$, and on 0 it is $-1.05-2K$.
The other four values follow from the displayed entries and $G_{23}$.
The deviation terminates almost surely, so its comparison holds at
any signed own levels. Compactness of the closed sure faces excludes
approaching a sure opening with regret tending to zero at each fixed
$K\ge1$.

The all-scale statement also holds on one open neighborhood of the
fixed numerical direction, matrix and used passive inputs, selected
before $K$. Here are details for the stationary construction. Adjoin
$h=0$ to the compact interval $[0,100/99]$. At the fixed data on
$[.5,2.1]$ the derivative of $m_2$ in $x$ has numerator $.15t^2>0$
over $(x+t+xt)^2$. Small perturbations preserve its sign uniformly,
as well as the positive coefficient of $x$ in the row-2 equation.
The two endpoint bounds on $x$ have strict margins. In row 3 the
coefficient of $y$ now vanishes at $X=-d_3(2)/d_3(02)$ near one,
so use the first cut $x=X$. The negative derivative sign of $m_3$
persists by its numerator, and the numerator on the right of the
row-3 equation stays strictly positive near $X$, uniformly in $h$.
All numerical estimates above have spare margin (in using $x\ge1/7$
one can use $x>0.14$ throughout nearby tables and retain $y>1/2$).
At the divergent end of the graph the coefficient of $y$ in row
0 stays strictly negative for $t\in[.5,2.1]$. The quiet row's strict
comparison follows from the uniform affine bound in $y$. The eight
unread prices stay arbitrary. For row 1 the two strict endpoint signs
yield a persistent rival crossing near the original one: on the fixed
interval between, for instance, $a=.003$ and $a=.021$, the signs of the
difference between the two expressions are still opposite, and all
denominators stay uniformly positive. The response equations remain
linear in $v$ at fixed $a$ and in $w$ at fixed $a,v$, giving nearby
continuous rational functions. A crossing has joining numerator above
$-2090$ after shrinking the neighborhood (use a smaller interval
bracketing the crossing with $a<.020$ if needed). The same cheap-price
threshold then works. Thus all twelve free prices stay arbitrary in
the neighborhood; one can also raise the upper bound on $Z_0(23)$ a
little. For the sure
construction at low scales the two rival odds are positive simple
ratios of joining coefficients and vary continuously. The four
strict signs of the waiting owner persist. The strict overlap allows
a fixed cutoff strictly between $.99$ and $1000.5/1008$ to keep the
sure-owner guard valid throughout its compact lower interval including
the limit $K=0$. Degree feasibility and infeasibility have strict
margins as well. For the no-sure assertion use a neighborhood of
the specified *full* calibration. On $1\le K\le2$ compactness and
the strict guards suffice. On $K\ge2$ divide all sure-face comparisons
by $K$ and include $1/K=0$: the sure-2 constant-hazard lower bound
after division has a strict margin above $-8$ on this entire compact
interval, and the other sure-face exclusions have the same strict
response or refusal margins as their centered direction tests. Thus
a common neighborhood can retain the no-sure assertion for every
$K\ge1$, with the additional restrictions on prices used for refusal.

For the degree replay, in each nonempty support $S$ with at least two
members form $u_S=A_{SS}^{-1}v_S$, $u_{-S}=0$. Each row below lists
the support, its determinant and the smallest of the active odds and
the inactive slacks $(Au-v)_j$. A positive third entry selects a
regular zero; the index is the determinant sign. Empty and singleton
supports fail because every coordinate of $v$ is positive.

| $S$ | $\det A_{SS}$ | Minimum |
| --- | ---: | ---: |
| 01 | 1 | $-3436$ |
| 02 | −4 | $-2950$ |
| 03 | 272 | $-58479/136$ |
| 12 | −10 | $-33631/10$ |
| 13 | 21 | $-703534/21$ |
| 23 | −1 | $-7355$ |
| 012 | −6 | $-11240/3$ |
| 013 | 134 | $1718/67$ |
| 023 | 128 | $-326849/64$ |
| 123 | −209 | $-1839842/209$ |
| 0123 | −4188 | $-326849/2094$ |

## Every independent positive row multiplier

Keep the same singleton matrix and direction. Before choosing any row
multipliers change just two fixed passive prices to
$$Z_3(02)=3/2,\qquad Z_0(23)=-20.$$
Use independent multipliers $K_i>0$ in the four recipient rows,
preserving their fixed singleton and passive receipts. **Every**
$(K_0,K_1,K_2,K_3)\in(0,\infty)^4$ has an original uniform-equilibrium
payoff. The same twelve higher passive receipts and six foreign singleton
receipts as above are entirely free. The conclusion is uniform over
one open neighborhood of the other fixed numerical inputs, chosen before
the entire positive orthant. At the specified full calibration every sure
opening is excluded whenever $K_1,K_2\ge1$, with $K_0,K_3$ arbitrary
positive. Positive diagonal recipient scaling of the negative joining
matrix preserves its degree one, via a homotopy with the same homogeneous
complementary zeros.

The low-scale sure-2 comparison uses only $K_2$, covering
$K_2\le1000.5/1008$. The rival products in both sure constructions depend
on the direction and are independent of all four row multipliers. A
passive receipt in row 1 at most $-2100K_1$ still yields the sure-1
alternative. Otherwise all its passive means exceed $-2100K_1$.

Take $K_2\ge.99$ and start the 023 stationary argument at $t=.6$.
As before $x$ has a continuous graph and reaches one before $t=2.1$.
Throughout this graph to its first such cut, $x\ge.6/3.4>.176$;
at $t=.6$ it is below $(.6+1.05/.99)/3.4<.49$. Row 3's passive
mean is now
$$m_3=(.9x-1.2y+1.5xy)/(x+y+xy).$$
For $x<1$ it is decreasing in $y$, so the positive root of
$(1-x)y=8x+m_3/K_3$ is continuous for every $K_3>0$. At the left
endpoint this root lies between the zero of $m_3$ and the zero of
$(1-x)y-8x$: both expressions are strictly ordered on either side
of these two zeros. Hence there $y<7.7$, since $8(.49)/.51<7.7$
and $.9(.49)/(1.2-1.5(.49))<1$. Throughout the graph $y>.16$:
at $.16$ the numerator of $m_3$ is $1.14x-.192>0$ while
$(1-x)(.16)-8x<0$. As $x$ approaches one the passive mean is
positive even at arbitrarily large $y$, because $1.5x-1.2>0$.
Then $y\ge8x/(1-x)$, so it diverges for every $K_3$.

At $t=.6$ the joining numerator for 0 exceeds $20.4-7.7-.01>0$,
whereas its passive numerator is $(8-12)y-1.8<0$. This orders its
two comparisons for *every* $K_0>0$. At the other endpoint the joining
numerator tends to minus infinity and its passive mean stays bounded
at the actual table. Therefore for every fixed positive $K_0$ there
is an interior root. At that root the quiet row's joining numerator
is at most $3.1+4.2y-17600y<-2700$, sufficient for every $K_1>0$
in the absence of the sure-1 alternative. Signed payoff transfer
is identical to the preceding stationary proof.

The cutoff and bracket overlap, and all comparisons at neutralizing
a single scale use separate strict signs. In particular the left
endpoint and $y=.16$ bounds use separate signs of the joining and
passive terms in row 3, and near the pole both coefficients of its
passive numerator stay strictly positive. When the data move, that
pole is the first $x=-d_3(2)/d_3(02)$ as above; it stays strictly
between the two endpoint $x$ values. Thus a single sufficiently small
open neighborhood preserves the proof even with no upper or lower
bound on any ratio $K_i/K_j$. The divergence of $K_0$ times the
negative joining numerator is required only for each fixed $K_0>0$.
The sure-0 and sure-3 exclusions use joins against another sure rival,
the sure-1 refusal uses its own $K_1$ and the sure-2 refusal uses its
own $K_2$. None depends on the changed passive entries of rows 0 and
3. At the full calibration this proves the claimed no-sure region.
This example solves all relative *row* scales in a neighborhood of
fixed within-row directions; arbitrary changes in the seven magnitudes
inside each row are a different question.

## All sixteen passive prices prescribed before one higher join

Suppose a given singleton matrix has $G_{20}<0$ in the indicated
labels. Prescribe **all sixteen** higher passive prices and all own
levels, without bounds. For a direction in word 117244961 keep all
the displayed coefficients except $d_2(13)$, setting this one to
$9-\gamma$ for a sufficiently small $0<\gamma<1$. There is an
original uniform-equilibrium payoff at every common scale $K>0$.
In fact $K_1>0$ is arbitrary throughout. For any fixed $c_0,c_3>0$
the same holds under $K_0\ge c_0K_2$, $K_3\ge c_3K_2$, with
$\gamma$ chosen after the ratios. At the chosen direction and
fixed monetary data, all sufficiently high common scales exclude
every sure opening.

To see the independence of the two cutoffs, use the proper regular
joining-zero branch in the [one-reserve proof](CONSTRUCTIVE_FIN4__NONSURE_EQUILIBRIUM_RAYS_IN_EVERY_RESIDUAL_WORD.md#one-passive-price-funds-every-common-scale-at-every-singleton-matrix).
The altered coefficient is absent in all three 023 equations and
in the quiet row 1. Thus the stationary branch has a finite threshold
$B$ on $K_0,K_2,K_3$ independent of $\gamma$, at the entirely
prescribed active data. At its center root the row-1 joining numerator
is below $-7000$, so shrink that branch if needed to retain this
strict comparison. In this variant an explicit rival response to sure
1 takes 0 quiet and uses odds $v=1$ for 2 and $w=10/(9-\gamma)$
for 3. Their equations are $1-v=0$ and $-10+(9-\gamma)w=0$.
Owner 0 strictly waits since $-2+w<0$. Owner 1's joining numerator
is $-1-20w>-26$. Therefore any passive receipt in that row at most
$-2100K_1$ can again fund sure 1 by prescribing its coalition after
a blank; otherwise 1 waits at the proper 023 response. The threshold
requires no lower bound on $K_1$.

For sure 2 the rival product remains the two unit odds and waiting
0. The refuser's joining numerator is now $-\gamma K_2$. Prescribe
certain 0 after refusal and a blank. Since $d_2(0)=-4<0$, the best
receipt of 2 there equals $G_{20}$ for every multiplier. Thus sure 2
works throughout $0<K_2\le-G_{20}/\gamma$. Take
$\gamma$ so small that this interval contains
$[0,B\max(1,1/c_0,1/c_3)]$. This establishes the asserted quantifiers.
A strict overlap gives a relatively open interval of qualifying
$\gamma$ values after the inputs are fixed.

At high common scales the three sure-face exclusions other than
sure 1 survive. Against sure 3, owner 2 strictly joins even after
changing its 13 coefficient, and then 1 joins and 3 refuses. Sure 0
forces 3 and 2 quiet and 1 sure. With 2 sure the only remaining
rival product again has joining threshold $-\gamma K$; late finite
Quit after refusal guarantees a fixed lower bound, the minimum of
row 2's passive receipts and zero. For sure 1 and no other sure
owner, 3 must be proper: with it absent, 0 and then 2 strictly wait
and 3 invades. Its contact gives $v=(1-a)/(1+a)$ for the odds $a$
of 0 and $v$ of 2, so $0\le a\le1$. If $a=0$, the above response
has strictly negative numerator for 1. If $a>0$, its indifference
forces $w=(1+v)/(2-v)$ with $1/2\le w\le2$. The sure-owner
numerator is bounded above by
$a-v-21w+aw+vw+avw\le7-21/2<0$, even before its negative
$-100000av$ contribution. Thus the fixed row-1 late floor also
defeats sure 1 at sufficiently high common scales. Normalized
single-date comparisons then have strict gaps on the compact sure
faces. This excludes low-regret openings approaching sure at each
such fixed scale.

The other 27 joining coefficients can in fact be taken anywhere in
one sufficiently small open neighborhood of their displayed values
before prescribing the monetary data. At sure 2, with 0 waiting,
the two rival odds $v,w$ for 1,3 remain positive simple ratios
near one, and 0 strictly waits. Choose
$$ d_2(13)=(-\gamma-vd_2(1)-wd_2(3))/(vw).$$
At sure 1 the response with 0 waiting and 2,3 proper still has
both odds given by simple ratios and a strict guard for 0 near
the $\gamma=0$ center. Hence it continues with its strictly
bounded joining numerator, and all the 023 equations stay independent
of the tuned coordinate. The high-scale exclusion of *all* sure-1
products also persists: every rival response at the switching center
has the strict negative numerator established above and no other
sure actor can occur. Compactness of the rival probability cube
therefore gives a common neighborhood in which all such products
remain separated from sure and have strictly negative joining
numerators. For the other sure faces the strict forced actions and
the unique two-proper response survive. Thus the open set of 27
coefficients can be chosen before the monetary inputs, including
all twelve singleton joining coefficients. The final small slack
is the sole subsequent direction choice.

Every one of the 21 hard sign classes has a negative foreign entry.
Consequently at any hard matrix one may first place row 2 and donor
0 on such an entry, relabeling recipients and quitting coalitions
simultaneously. The all-passive theorem then uses the indicated
word **in those labels**. The degree of the negative singleton
joining matrix remains one since the only adjustable coefficient
is a higher join. Its numerical magnitude may depend on the fixed
monetary data and on the prescribed relative scale bounds.

## Independent row scales at every hard singleton matrix after placing the word

The all-four-scale construction has the following quantifier order.
Start with a given numerical singleton matrix having a row with favorable
and unfavorable foreign entries. Label that row 3 and its two donors
0 and 2 so that $G_{30}>0>G_{32}$. Fix the word in those labels, using
the simultaneous permutation on both recipients and coalitions. All
21 strict hard classes allow this step. Indeed each of the four rows
has both signs in each of the 21 printed witnesses; this depends only
on their signs. An exact replay in the project root is

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
assert len(WITNESSES) == 21
for witness in WITNESSES:
    for i in range(4):
        entries = [a for (j, k), a in zip(EDGES, witness) if j == i]
        assert min(entries) < 0 < max(entries)
PY
```

Choose $k_1=k_3=1$ and $k_0,k_2\ge1$ with
$G_{30}k_0=.9A$ and $G_{32}k_2=-1.2A$ for a sufficiently large common
$A>0$. The joining direction in the physical game is
$d_i^*(S)=d_i(S)/\prod_{j\in S}k_j$. It depends only on the indicated
singleton entries. At physical odds $k_j u_j$ all the native joining
polynomials are the original ones in $u$, and the residual word and the
negative singleton joining degree persist. In a rival contact against
sure $i$ the joining numerator has the common additional factor $1/k_i$;
the original rival responses therefore simply have their odds multiplied
by the appropriate $k_j$. The sure owner's own joining numerator is
unchanged.

Thirteen higher passive prices may now be prescribed arbitrarily,
including $Z_2(03)$ and all twelve prices outside
$Z_3(02),Z_0(23),Z_2(013),Z_2(03)$. Choose $Z_3(02)$ in a sufficiently
small open interval about $1.5 A/(k_0k_2)$, $Z_0(23)$ below a finite
threshold, and the reserve $Z_2(013)$ below a finite threshold. Every
four positive row multipliers give a uniform payoff. The choices have
positive width at the fixed singleton matrix. The direction, prices
and the price inequalities are selected before any row multiplier.
After those selections the twelve remaining entries can also be varied
freely; the proof does not read them for a threshold. This construction
does not impose the word in previously fixed labels with incompatible
specified recipients and donor signs.

For details use $x,y,t$ for the normalized odds of 0,2,3. At
$h_2=1/K_2=0$ the row-2 graph is $x=t/(4-t)$ on $[.6,2.1]$, positive
and crossing one with strict endpoint slack. For every sufficiently
small $h_2\ge0$ the actual equation is
$$ (4-t)x=t-h_2 m_2(k_0x,k_3t),$$
where $m_2$ is the conditional passive mean on those two physical
rivals. Since the graph at zero lies in the interior of a compact
rectangle with $4-t\ge1.9$, uniform continuity of this smooth equation
and its $x$ derivative gives a unique nearby continuous graph, uniformly
on the entire interval. In particular one may enforce $x>.175$
throughout and $.175<x<.19$ at the left endpoint, then stop at the first
cut $x=1$. This cutoff on $h_2$ uses the two singleton entries of row 2
and its prescribed $Z_2(03)$; those signs are arbitrary.

The row-3 passive numerator at the exact center of its price interval
is $A[.9x-1.2y+1.5xy]$. The denominator is the positive physical odds
sum $k_0x+k_2y+k_0k_2xy$. For $x<1$ the equation
$(1-x)y=8x+m_3/K_3$ after multiplication by that denominator has
strictly positive leading quadratic coefficient and strictly negative
constant. It has a unique, continuous positive root for every $K_3>0$.
At $.6$ the two individual zeros bound that root as before, yielding
$y<7.7$; throughout $y>.16$ by the two strict signs at $.16$
(using $1.14(.175)>.192$). Near the first cut the passive numerator
is positive for every $y\ge0$, so $y$ diverges. All these sign margins
persist for the indicated open interval of $Z_3(02)$, with the endpoint
bounds uniform across all positive $K_3$.

At $.6$ the row-0 joining numerator is positive. Choose $Z_0(23)$
sufficiently negative that its passive numerator
$$ G_{02}k_2 y+.6G_{03}k_3+.6 Z_0(23)k_2k_3 y $$
is negative uniformly for $.16\le y\le7.7$. At the other endpoint
the joining numerator goes to minus infinity and the passive mean is
bounded at every fixed finite input. Thus every $K_0>0$ works. The
row-1 numerator is still below $-2700$ throughout. For the sure-1
alternative all its physical higher and singleton joining increments
are at most one, since $k_j\ge1$. This pays its guard for all $K_1>0$
by the same cheap-receipt dichotomy, unaffected by arbitrary other
prices. For the complementary bounded $K_2$ interval, the sure-2
threshold remains $-8K_2$. Its deterministic refusal value is
$Z_2(013)+1000 K_2/(k_0k_1k_3)$, so a sufficiently low reserve covers
that interval with strict overlap. None of the three chosen price
thresholds requires an upper or lower ratio bound on the four
multipliers. The fixed strict signs and simple graphs tolerate a
common small perturbation of the direction: the pole in the row-3
coefficient moves slightly, the signs used separately at the left
endpoint, at $.16$ and near the pole persist, and both sure rival
products have the continuous responses described above. These are
ordinary existence and robustness statements for the chosen placement
of the word.
