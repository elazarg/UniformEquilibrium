# A growing three-player arm in witness eight

**Ordinary mathematics.** The positive-player-1 arm, the two-zero arm and its
arbitrary-magnitude extension, and the single-date open-neighborhood proof have an
[independent review](../feedback/ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT__BY_ASTRA_RETURN_PLANE.md).
On the W8 matrix below, a
reverse 01 race can expose prohibitively expensive offers to player 3 near its limiting
end. A three-player race with 0 held at indifference and a diffuse solo-0 adjustment
produces an original uniform equilibrium on an unbounded family where the old 01 race,
the two proportional stationary rays and every pure stationary profile fail. Other
stationary profiles may exist. General W8 remains open.

## Exact family

There are four independently randomizing players on the unique live history. Each
finite first quitting coalition $S$ pays $r_i(S)=\ell_i+Z_i(S)$ and nonabsorption
pays zero. The four $\ell_i$ are arbitrary. The centered singleton matrix is

```
G = [ 0, -2, -5, 4;
     -6,  0, -4, 6;
      1,  3,  0,-5;
      1,-6/5, 4, 0 ].
```

For a concrete initial table, give every recipient the passive reward equal to the
sum of its singleton entries at the coalition, and the participating reward equal
to minus that sum multiplied by $v_i$, where $v=(3,1,1,2)$. To this table add
$(-9L/5,L,-4L/5)$ to player 3's entries at 03,13,013. Assume $L>840/83$.

All nonsingleton entries of players 0,1,3 on coalitions containing 2 may now be
changed arbitrarily. They do not enter any race row, even in a unilateral deviation.
They can enter a solo microdate's offer, which only requires a finite bound for the
fixed table. In row 2 retain all passive rewards and the additive participating
rewards except for increments $D,-2D,-2D$ at 012,123,0123, respectively, with
any $D\ge0$. The family admits one target and, for every positive accuracy, one
profile and threshold capping every behavioral replacement at every larger horizon.

## A chronological race with three indifferent players

On a race date assign current values 0 to player 0, $W>0$ to 1, and $z\ge0$ to 3.
The current player-2 value will be its passive receipt. Write

$$B=(L+14)/5,\qquad k=(9L+10)/(6(L+14)),\qquad
 r=kW+z/B,\qquad x=r+W/6 .$$

Use hazards $(x,2r,0,r)$, so that player 0's two offers are zero whenever its
next value is zero. Assume $x,2r<1$. Player 1's Quit offer is $6(x-r)=W$. Its
passive numerator is $-W$ and thus its next value must be $2W/[(1-x)(1-r)]$.
Player 3's Quit offer is $(-2-9L/5)x+(24/5+2L)r=z$ and its passive receipt
is $x-12r/5=W/6-7r/5$. Thus the following forward recursion supplies exact ties:

$$W'=\frac{2W}{(1-x)(1-r)},\qquad
 z'=\frac{z+7r/5-W/6}{(1-x)(1-2r)}. \tag{1}$$

Here $k>1/6$ and $7k/5>1/6$ on the specified interval. Player 2's passive
receipt is $P_2=x+r$, strictly positive. Its additive Quit offer equals $-P_2$.
The extra part is $D(1-r)x(2r)-2D(2r)r\le0$, since $x/r=1+W/(6r)<2$.
Every positive passive continuation therefore protects player 2.

Start from $W_0=b>0,z_0=0$ and apply (1) for $N$ dates in **physical forward
order**. Denote their end by $(W,z)=(W_N,z_N)$. End the race with a solo 0,
then a solo 2, then a solo 3, with aggregate quitting probabilities $l,s,p$.
Each aggregate may be diluted into arbitrarily fine solo hazards. The intended
period boundary has target $T e_2$.

In reverse order take $p=T/(5+T)$ and $s=4p/(5+4p)$. After prepending solo 3
and 2 the values of 0 and 2 are both zero and the values of 1 and 3 are $14t,16t$
where $t=p/(5+4p)$. After the solo 0 the four values are
$(0,14t(1-l)-6l,l,16t(1-l)+l)$. They match the calculated end of the race if

$$ l=(7z-8W)/55,\qquad t=(W+6l)/[14(1-l)],\qquad T=25t/(1-9t). \tag{2}$$

Thus the last condition is scalar. Let $R$ be the passive player-2 receipt through
the race, using $l$ at its end. We seek $R=T$. On the resulting word all three
solo movers have zero own value throughout their block. All other solo values
are nonnegative by interpolation between the stated endpoints. A unilateral Quit
on any solo microdate exceeds its annotated value by at most $M\eta$, where $\eta$
bounds the individual microhazards and $M$ is a finite bound depending on the table.

## Existence of a positive return independent of the precision

Put $d_j=z_j/W_j$, $d_0=0$. Its recursion is

$$d_{j+1}=\frac{1-r_j}{1-2r_j}\,f(d_j),\qquad
 f(d)=\frac{d+(7/5)(k+d/B)-1/6}{2}.$$

The increasing affine map $f$ has slope $\gamma=(1+7/(L+14))/2<1$ and fixed point
$d_*=29L/[15(L+7)]>8/7$. Thus $d_N\ge f^N(0)>8/7$ for every sufficiently large $N$
throughout its domain. Equation (2) gives positive $l$ until the first $l=1$.

For a small fixed $w>0$ take the seed with $W_N=w$. Each iterate $W_j,z_j$ increases
continuously in its positive seed while the hazards are proper. In fact the numerator
of $z'$ is $(1+7/(5B))z+(7k/5-1/6)W$ with positive coefficients. All denominators
decrease with either coordinate. Both coordinates increase in chronological time,
so the last row reaches the first boundary as the seed increases. At that boundary
$W_N$ diverges if $x_{N-1}\to1$ and $z_N$ diverges if $2r_{N-1}\to1$. The latter
numerator stays positive, since the seed at that fixed-$N$ boundary is positive.
To justify reaching $W_N=w$ before a singularity for all $N$, choose $C>d_*$.
Since $f(C)<C$, for $w$ sufficiently small the region $d_j\le C$ stays invariant
as long as $W_j\le w$. There $r_j,x_j=O(W_j)$, precluding any singularity.
Strict monotonicity supplies a unique seed.

At this small endpoint $W_j\le 2^{j-N}w$, and $d_j=d_*+O(\gamma^j+w)$ with
constants depending only on $L$. Indeed $d_{j+1}=f(d_j)+O(W_j)$ on the bounded
region. Writing $a_*=k+d_*/B=(9L+5)/(6(L+7))$, summation gives

$$\begin{aligned}
 l/w&=l_*+O(w)+o_N(1),& l_*&=(7d_*-8)/55,\\
 R/w&=2a_*+1/6+l_*+O(w)+o_N(1),\\
 T/w&=(25/14)(1+6l_*)+O(w)+o_N(1).
\end{aligned}$$

Here the estimates are uniform in large $N$. Indeed $W_{j+1}=2W_j+O(W_j^2)$ gives
$\sum_{j<N}W_j=w-b+O(w^2)$ and $b\le2^{-N}w$. The weighted error
$\sum_{j<N}W_j\gamma^j/w$ tends to zero by $W_j/w\le2^{j-N}$.
The passive numerator on each date is $2r_j+W_j/6$, and all its previous survival
factors differ from one by at most $O(w)$ because the sum of hazards is $O(w)$.
The difference of the two limiting linear coefficients is exactly

$$2a_*+1/6+l_*-(25/14)(1+6l_*)
 =\frac{37(9L+5)}{825(L+7)}>0.$$

Choose $w$ sufficiently small, then $N$ sufficiently large. At $W_N=w$, $R>T>0$
and $t<1/14$. As the seed increases further, $l$ stays nonnegative. Before $l=1$
or the first singularity, the continuous $t$ must reach $1/14$. Indeed if $W_N$
diverges with $l<1$ then $t$ diverges, and if only $z_N$ diverges while $W_N$
remains bounded then $l$ reaches one. At the first $t=1/14$ one has $T=5$ and
$R\le4$ since player 2's largest passive reward on the race is 4 and $0\le l<1$.
Take a root $R=T$ between the two endpoints. There $W_N\ge w$, $l<1$, and
$w/14\le t\le1/14$, so $T,p,s$ are uniformly separated from zero and $T\le5$.
Also (2) gives $W_N\le1$ from $t\le1/14$, so the starting seed is at most $2^{-N}$.

## Unrestricted behavioral and horizon conclusion

Each $N$ supplies a physical period whose only boundary mismatch is its initial
player-1 value $b$ instead of zero. The race has all prescribed equalities and all
forced-Quit comparisons, including player 2's full offer. The solo subdivision has
exact Wait and prescribed recursions plus a single $M\eta$ error on the chosen
Quit date. Every deleted player's survival per period is at most
$\max(1-p,1-s)$, uniformly below one. The geometric sum of boundary defects bounds
the prescribed-value error and the excess for every complete deadline test by a
constant times $2^{-N}$, plus $M\eta$ for the latter. Never follows by the same
survival bound. Any behavioral replacement is a mixture of deadlines and Never
before absorption. All these profiles absorb almost surely, so adding $\ell_i$
restores the original game even for the Never response. Select a subsequence of the
bounded $T$ converging to a single $T_*>0$. The target is $\ell+T_*e_2$.
For each chosen period, geometric absorption gives finite-average convergence
uniformly over all unilateral replacements. Equivalently one may use
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in
[TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
The exact one-date full-cap decomposition is
`quittingContinuationBestResponseValue_rootThenContinuation_eq_max` in
[TerminalDebtPrefix.lean](../../UniformEquilibrium/Quitting/Root/TerminalDebtPrefix.lean).
No Lean check was run.

## Producer comparisons and remaining question

Take $D>8$ and positive own singleton levels. Choose the otherwise unspecified
entries to be additive apart from $Z_0(012)=-8$, $Z_0(023)=-2$, $Z_1(12)=-5$.
The pure stationary profiles all admit an immediate strictly improving response.
For the prescribed quitting coalitions in the first row, the owner listed below
joins; for those in the third row, the owner in the last row withdraws.

| Coalition | 0 | 1 | 2 | 3 | 01 | 02 |
| --- | --- | --- | --- | --- | --- | --- |
| Joining owner | 1 | 0 | 0 | 2 | 2 | 1 |

| Coalition | 03 | 12 | 13 | 23 | 012 | 013 | 023 | 123 | 0123 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Withdrawing owner | 0 | 1 | 1 | 3 | 0 | 0 | 0 | 2 | 2 |

The empty profile yields a positive singleton deviation. On the two stationary
rays $q=t(41/49,68/49,12/49,1)$ and $q=t(1,2,0,1)$ of the [two-price paper](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md),
player 3's strict additive preference, respectively Wait and Quit, is strengthened
by $L(1-q_2)(q_1-9q_0/5)$. On the [old 01 return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)
the ratio $q_1/q_0$ tends to infinity near its limiting end. The old assigned
player-3 advantage over Quit divided by $q_1$ tends to $6/5$, whereas its extra
Quit offer divided by $q_1$ tends to $L>840/83$. Thus that arm also fails. This is
a comparison with these specified producers. Other mixed stationary profiles,
periodic schemes and previous admissions have not been excluded. The construction
uses exact indifference and reward restrictions for the three acting owners.
Whether arbitrary W8 data can select a race with comparable expansion remains open.

## A second arm with both core values zero

There is a simple criterion on the three original prices of the
[three-price paper](ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.md).
Return to the additive W8 matrix above, and change player 3's entries on
03,13,013 by $A,B,C$ respectively. Unmentioned higher entries of owners
0,1,3 involving 2 may again take arbitrary finite values. The nonnegative
parameter $D$ on row 2 may also be used as above. This criterion has no
restriction of the form $L>840/83$.

Put $Q(h)=(14/5+A+2B)h+2(C-A-B)h^2$, $H(h)=(1-h)(1-2h)$,
$c=7/5$, and $d_c=2035/10183$. Suppose there exists $h_0\in(0,1/2)$ such that

$$Q(h)\ge0\quad (0\le h\le h_0),\qquad
 Q(h_0)+c h_0>H(h_0)d_c. \tag{3}$$

These are univariate polynomial tests on the literal prices. Then there is a
uniform equilibrium, with the same full quantifiers as above. In particular the new
mixed-sign point $(A,B,C)=(6,-3,0)$ is solved, including with all four own levels
one. Its $Q(h)=14h/5-6h^2$ satisfies (3) at $h_0=1/8$. At the original additive
completion, the cited three-price paper proves that this point has no stationary
equilibrium, no equilibrium opening with a sure quitter and no equilibrium of its
original small-01-return form. Those impossibilities are compatible with this result.

**Preparation of the return.** Start at $Te_2$ and prepend the same diffuse solo-3
and solo-2 blocks as above, using $p=T/(5+T)$ and $s=4p/(5+4p)$. Now prepend
diffuse solo 0 with the unique aggregate probability $l$ that exhausts owner 1's
value. The resulting native values are $(0,0,l,d)$ where

$$ l=7p/(15+19p),\qquad d=55p/(15+19p).$$

Indeed after the first two blocks the payoffs of 1 and 3 are $14t,16t$ with
$t=p/(5+4p)$, so $l=14t/(6+14t)$ and $d=16t(1-l)+l$.
All intermediate solo endpoints are nonnegative, with zero for the mover.

**Paying down player 3's continuation.** For each subsequent row, given current
continuation $(0,0,U,d_j)$, prescribe hazards $(h,2h,0,h)$. Both 0 and 1 have
zero passive numerator and zero immediate offer. The passive numerator for 3 is
$-ch$, while the full actual Quit offer is $Q(h)$. Take $h$ to satisfy

$$ Q(h)+ch=H(h)d_j .$$

By (3) there is $\bar d>d_c$ such that for $0<d_j\le\bar d$ the difference
between the left and right sides is strictly negative at zero and strictly positive
at $h_0$. It is at most quadratic, hence has exactly one root on $(0,h_0)$.
This root depends continuously on $d_j$. Take $h=0$ at $d_j=0$; continuity
there follows from $ch\le d_j$. The new player-3 value $d_{j+1}=Q(h)$ lies
between zero and $d_j-ch$. For $M=\max_{[0,h_0]} Q(h)/h$, with the quotient
extended at zero, one has $d_{j+1}\le M d_j/(M+c)$. Thus $d_j$ tends to zero
geometrically and $\sum_{k\ge j}h_k\le d_j/c$.

Player 2 has passive numerator $2h$ and deleted survival
$H_2(h)=(1-h)^2(1-2h)$. Its ordinary Quit offer is $-2h$ and its row-2 price
change is $D(2h)h(1-h)-2D(2h)h\le0$. Consequently its new value
$U'=2h+H_2(h)U$ protects every immediate Quit when $U\ge0$. Starting from
$U=l$, its limiting receipt $R(p)$ is continuous while $d(p)\le\bar d$.
Indeed all finite recursions are continuous and uniformly bounded by 4, the largest
passive reward. Each change of $U$ is bounded in absolute value by
$2h+4(1-H_2(h))\le18h$. The previously bounded geometric tail gives uniform
convergence on the entire compact interval.

**Scalar crossing.** For every $p$ under consideration,

$$ R(p)\le l+(2/c)d=599p/[7(15+19p)].$$

For small $p$ this is sharp up to $O(p^2)$. Summing
$d_j-d_{j+1}=ch_j+(1-H(h_j))d_j$ gives $d=c\sum h_j+O(d^2)$.
Also $0\le U\le l+2d/c=O(p)$ throughout, so summing its recursion gives
$R=l+2\sum h_j+O(p^2)$. Therefore $R(p)/p\to599/105>5$, whereas
$T(p)/p\to5$. At $p_c=37/632$ the displayed upper bound equals $T(p_c)$
and $d(p_c)=d_c$. Choose $p>p_c$ sufficiently close that $d(p)<\bar d$.
Then the upper bound is strictly less than $T(p)$; multiplying denominators
reduces this last strict inequality to $74<1264p$. Continuity supplies a single
$p_*>0$ with $R(p_*)=T(p_*)$. Use this $p_*$ before choosing the accuracy.

Prepending finitely many of the selected 013 rows leaves 0 and 1 exactly zero,
3 tending to zero and 2 tending to $T(p_*)$. Repeat the finite word in physical
order. The mismatch tends to zero, while the two fixed different solo movers
provide a uniform deleted-survival bound. The complete deadline, Never and
sufficiently long horizon estimates above now give the fixed original target
$\ell+T(p_*)e_2$. The special equality $Q\equiv0$ is allowed when (3) holds;
then the first 013 row already exhausts $d$. This supplies an additional
region of the mixed-sign price box, leaving other points such as $(7,-5,2)$
outside this criterion because there $Q(h)=-h/5$ for every $h>0$.

On the original additive three-price fiber, this also proves the complete
halfspace $14/5+A+2B\ge2/5$, by a comparison supplied by the author of the
three-price paper. If its stationary triple fails, that paper gives
$B+C>-21/5$. Put $a=14/5+A+2B$ and $b=C-A-B$, so $b>-a-7/5$.
For $a\ge2/5$, $a+2bh$ stays nonnegative through $h=1/9$, since its endpoint
exceeds $(7a-14/5)/9$. At that endpoint $ch/H(h)=9/40>d_c$. Thus (3) applies.

## The two-zero arm at arbitrary singleton magnitudes

Use the [nonmatching W8 export](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md)'s labels
and matrix $G=[(0,-a,-c,A),(-b,0,-d,B),(l,m,0,-k),(e,-f,H,0)]$ with all
letters positive. Write $U=fA/a-eB/b$, $L_0=H+fc/a-ed/b$,
$V=AL_0-cU$, $W=BL_0-dU$. Its necessary condition (N) under no UE gives
$U,V,W,\det G>0$ and $\det G=laW+mbV-kabL_0$. We may state the sufficient
test directly on this branch; the cited export proves UE for all completions
outside (N). The symbols $D$ and the literal prices in previous sections do not
enter the following statement.

For each $i\in\{0,1\}$, let $j$ be its mate in this pair. Require on each
nonempty subset $C\subseteq\{j,3\}$ the identities
$Z_i(C\cup\{i\})=-v_i Z_i(C)$ for some finite real $v_i$. The identities
are only needed for zero passive receipts; $v_i$ need not have any sign. The
row's other higher rewards are arbitrary. Form a one-parameter 013 row with
$q_3=y$, $q_2=0$ and

$$q_1(y)=\frac{Ay}{a-[Z_0(13)+a-A]y},\qquad
 q_0(y)=\frac{By}{b-[Z_1(03)+b-B]y}.$$

Let $P_i,Q_i$ be the actual passive numerator and forced-Quit offer of player
$i$ in this row, and $H_i$ its rival survival. Assume there is $0<y_0<1$ with
both denominators positive, $q_0,q_1<1$ throughout $[0,y_0]$, and a constant
$u>0$ satisfying the following finite-dimensional raw tests:

$$P_3(y)\le-uy,\quad Q_3(y)\ge0,\quad P_2(y)\ge0,\quad Q_2(y)\le0
 \qquad (0\le y\le y_0),$$
$$Q_3(y_0)-P_3(y_0)>H_3(y_0)\max(e,H). \tag{4}$$

Then the original table has a uniform-equilibrium payoff at arbitrary own levels.
This applies to non-additive passive pair and triple rewards. The requirements
on higher entries are genuine. For every singleton magnitude in (N), there are
higher completions passing them. To see this, let $\beta=B/b$, $\kappa=A/a$ and
$S=l\beta+m\kappa-k$. The small-row derivatives of $P_3,P_2$ are $-U,S$.
The export's positive cofactor identities yield
$l(B-dU/L_0)/b+m(A-cU/L_0)/a>k$, so $S>0$. Choose sufficiently small $y_0$,
give player 2 nonpositive joining entries on nonempty rival subsets, and give
player 3 sufficiently large positive joining entries against the subsets of
$\{0,1\}$. Together with the indicated core identities this verifies (4).

For the proof, the two rational formulas kill $P_0,P_1$ identically by their
bilinear Bernoulli expansions. The row identities then kill $Q_0,Q_1$ as well.
Starting at $Te_2$, prepend solo 3 with $p=T/(k+T)$, obtaining $(Ap,Bp,0,0)$.
Prepend solo 2 just until the first of 0,1 reaches zero. Then prepend that core
owner's solo block until its mate reaches zero (an empty final block is allowed
when they tie). All solo interpolations stay nonnegative. For the final player-3
value this follows from the explicit positive expressions below. Write $r$ for
the last solo probability, and $(0,0,U_2,d_3)$ for the resulting values.

* When $Bc\ge Ad$, put $E=Bc-Ad\ge0$. Solo 2 has probability $Ap/(c+Ap)$.
  Its output for owner 1 is $Ep/(c+Ap)$. The last mover is 0 with
  $r=Ep/[bc+(bA+E)p]$. Then
  $U_2=lr$ and $d_3=bVp/[bc+(bA+E)p]>0$.
* When $Bc<Ad$, put $E=Ad-Bc>0$. Solo 2 has probability $Bp/(d+Bp)$.
  Its output for owner 0 is $Ep/(d+Bp)$. The last mover is 1 with
  $r=Ep/[ad+(aB+E)p]$. Then
  $U_2=mr$ and $d_3=aWp/[ad+(aB+E)p]>0$.

In both cases $d_3\le\max(e,H)$ since its two contributing passive singleton
rewards are $H$ and either $e$ or $-f$ and every survival factor is a probability.
From this point prepend 013 rows. At current third continuation $d_j>0$ choose $y$
solving $Q_3(y)-P_3(y)=H_3(y)d_j$. Multiplication by the two positive linear
denominators reduces the difference to a polynomial of degree at most two, because
both player-3 receipts and its survival are bilinear in $q_0,q_1$. It is strictly
negative at zero and positive at $y_0$, giving a unique interior root, continuous
in $d_j$. Take $y=0$ when $d_j=0$. The new $d_{j+1}=Q_3(y)$ is nonnegative,
and $d_j-d_{j+1}\ge uy$. Since $Q_3(y)\le My$ for a finite table-dependent $M$,
there is uniform geometric decay. The passive player-2 recursion preserves its
nonnegative value and guards every forced Quit. Its limit $R(p)$ is continuous
and bounded: the sum of the remaining hazards is $O(d_j)$, and each updated
value is a convex combination of bounded passive rewards and its previous value.

For $p\downarrow0$, $d_j=O(p)$, $y=O(p)$ and the sum of all $y$ is $O(p)$.
The first-order expansions $P_3(y)=-Uy+O(y^2)$, $P_2(y)=Sy+O(y^2)$ and
$H_i(y)=1+O(y)$ show that $d_3=U\sum y+O(p^2)$ and
$R=U_2+(S/U)d_3+O(p^2)$. Here the passive values stay $O(p)$ because their
increments have total absolute size $O(p)$. Substituting the two explicit
incoming expressions and expanding the determinant identity gives

$$ \lim_{p\downarrow0}\frac{R(p)-kp/(1-p)}{p}=
 \begin{cases}
 A\det G/(abcU), & Bc\ge Ad,\\
 B\det G/(abdU), & Bc<Ad .
 \end{cases}$$

For example in the first case the numerator after multiplying by $U$ is
$(l\lambda-k)U+S(e\lambda+HA/c)$ with $\lambda=(Bc-Ad)/(bc)$.
Collecting the $l,m,k$ terms gives $A(laW+mbV-kabL_0)/(abc)$.
In the second case they give $B(laW+mbV-kabL_0)/(abd)$ from
$(m\lambda-k)U+S(HB/d-f\lambda)$, $\lambda=(Ad-Bc)/(ad)$.
Both signs are strict. As $p$ tends to one, the bounded $R$ is eventually
smaller than $kp/(1-p)$. A fixed interior crossing closes the equilibrium.
Truncating the 013 arm and diluting the solo blocks yields the same independent
calendars and complete behavioral cap as before; solo 2 and 3 each have strictly
positive probability independent of accuracy. The argument is an ordinary
original-table producer under (4), with the singleton magnitudes fully variable.
Selection when (4) and the earlier alternatives fail is open.

## A single three-player date with two positive core payoffs

On the additive W8 fiber, the three prices $(A,B,C)=(9,-13/2,5/2)$ also give an
original uniform-equilibrium payoff. This holds on an **open neighborhood in all
56 centered coordinates**, with arbitrary original own singleton levels. On the
central price input the diagonal three-player arm of the preceding section has
$Q(h)=-6h/5$ at every positive hazard, so its price test cannot be used.

Use a single 013 row, then a diffuse solo 2, then a diffuse solo 3, in physical
order. Its target is $(w_0,w_1,T,0)$ in native units. Prescribe the row
$q=(x,kx,0,\alpha x)$ with $k=70/41$ and the parameters in the closed square
of radius $10^{-5}$ centered at $(0.0345902,0.8503667)$. Player 3's exact Quit
offer is $7x-(41/10)kx=0$. In this box the three active hazards lie strictly
between zero and one. For the two active core owners put

$$w_0=Q_0=(6k-12\alpha)x,\qquad w_1=Q_1=6(1-\alpha)x.$$

Both coordinates are strictly positive; in particular $\alpha<35/41$. The
current passive receipt of 2 is $T=(1+3k-5\alpha)x>0$, and its Quit offer is
$-T$. Its continuation after waiting at the row will be zero. The passive
numerator for 3 is $P_3=x-(6/5)kx=-43x/41$. Thus player 3's Wait value at
the three-player date equals zero when the solo 2 has aggregate
$s=-P_3/[4(1-x)(1-kx)]$. Player 2's continuation between the row and solo 2
is zero if solo 3 has aggregate $p=T/(5+T)$. Both lie strictly between zero
and one everywhere on the square.

It remains to make both core Waits pay their current values. Put $m=T/x$,
$\pi=m/(5+xm)$, $\sigma=43/[164(1-x)(1-kx)]$ so that $p=x\pi$, $s=x\sigma$,
and $J=(1-p)(1-s)$. The two residuals for the core continuation required by
their current ties, minus the continuation delivered by the two solos, divided
by $x$ are

$$\begin{aligned}
 F_0&=(6k-12\alpha)\left[\frac{4}{3(1-kx)(1-\alpha x)}-J\right]
    -4\pi(1-s)+5\sigma,\\
 F_1&=6(1-\alpha)\left[\frac{2}{(1-x)(1-\alpha x)}-J\right]
    -6\pi(1-s)+4\sigma.
\end{aligned}$$

Indeed $P_0=-w_0/3$, $P_1=-w_1$; if $i$ always waits the two solos deliver
$Jw_i+(1-s)pG_{i3}+sG_{i2}$. For $G_0=-96F_0+166F_1$ and
$G_1=-782F_0+457F_1$, the outward signed field component on each of the four
faces exceeds $1/200$. This finite rational inequality is reproduced by
`python3 math/experiments/ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX.py` from the
repository root. The [checker](../experiments/ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX.py)
subdivides the single free coordinate on each face into 256 equal closed
subintervals, and evaluates the two displayed rational formulas by exact
endpoint interval arithmetic; each of the 1024 lower bounds is checked against
$1/200$. There are no fitted coefficients or numerical root assumptions in the
conclusion. The two-dimensional intermediate value theorem gives a common zero
inside the square, which is a zero of $(F_0,F_1)$ because the transformation
has nonzero determinant.

The core payoffs at the end of the 013 date's two-solo continuation are positive
there, since their required values are $(Q_i-P_i)/H_i>0$.
The intermediate solo-3 endpoints are positive for 0 and 1 as well. The movers
2 and 3 each have zero own value during the corresponding solo block, and the
other recipient in $\{2,3\}$ stays nonnegative. The exact comparisons on the joint
date and the usual single-deadline $O(\eta)$ bound on diluted solo dates prove
the full original uniform payoff at this one fixed target. Each unilateral
replacement faces at least one of the two different positive solo owners.

Under arbitrary small perturbations of the centered rewards retain
$q_0=x$, $q_2=0$, $q_3=\alpha x$. The remaining $q_1$ is determined by
$Q_3=0$ since that offer is affine in $q_1$ with derivative $-41/10$ at the
center. It varies continuously and remains proper uniformly on the square.
Let $H_i$ denote deleted survival on this row. Put $w_i=Q_i$ for 0 and 1,
$T=P_2$, $p=T/(T-G_{23})$ and $s=-P_3/(H_3G_{32})$. These continuous
choices preserve properness and the 3 and 2 recursions, including the strict
player-2 guard. At a perturbed table use the exact residuals

$$F_i=\big[(Q_i-P_i)/H_i-(1-s)(1-p)w_i-(1-s)pG_{i3}-sG_{i2}\big]/x.$$

At the center these are precisely the previous formulas. The strict face
bounds and compactness retain opposite signs under the same linear
transformation. Strict core endpoint positivity and solo interpolation also
persist. One obtains at least one physical root in this same square for every
such table. The calculation proves an open sufficient family near the stated
point. The full W8 selection across arbitrary higher rewards remains open.
