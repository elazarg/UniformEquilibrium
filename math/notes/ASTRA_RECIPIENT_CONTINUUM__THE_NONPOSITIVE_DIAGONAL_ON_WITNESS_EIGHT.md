# The entire nonpositive diagonal with an arbitrary W8 recipient

**Theorem in ordinary mathematics.** Fix the singleton matrix

$$G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.$$

For recipients 0, 1 and 2 use the sums of their singleton entries on passive
coalitions and multiply that sum by respectively $-3,-1,-1$ on participating
coalitions. Recipient 3 has eleven independently specified finite higher
rewards. Write $u,v,z,k$ for its centered rewards on $03,13,013,01$.
For every such table satisfying

$$u+2v\le0,\qquad v+z\le0,$$

there is an original uniform-equilibrium payoff. The passive price $k$, the
other seven higher entries and all four signed own levels are unrestricted.
This includes arbitrarily signed and unbounded joining entries. More generally
for $k\le6/5$ it suffices that
$Q(r)=(u+2v)r+2(z-u-v)r^2\le0$ on $[0,1/8]$.

The argument also gives the complementary positive test for $k\le6/5$:
$Q\ge0$ on $[0,1/8]$ suffices. The full eleven-dimensional question
still includes joining polynomials that change sign inside this interval.
An [independent review](../feedback/ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT__BY_CODEX_PRICE_SIMPLEX.md)
checks the normalized and capped simplex arguments, the interval certificate,
the two diagonal tests, the large-positive-$u$ interpolation and both
compactness reductions at the versions recorded there. Separate arguments solve a double cone of
strictly sign-changing diagonals at every passive price and extend the
nonpositive-diagonal sector to moving singleton magnitudes and fourteen
additional free core entries. The final section shows that, for any
$a>0$, all four tested prices in a hypothetical counterexample are
bounded by one constant whenever the nonzero sign-change root is at
least $a$. The seven untested entries remain free, and deciding the
remaining bounded boxes and small-root regime is open. The double cone
and moving-magnitude theorem remain outside the cited review. None of
these claims has been checked in Lean.

## The finite race

The [simplex return](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md#free-hazards-on-a-finite-race)
uses $N$ joint $013$ dates, followed by diffuse solo blocks for 0 (optional),
2 and 3, in physical order. We give new estimates that work up to $k=6/5$.
When $k<-1/5$ its [negative passive premium
extension](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md#a-complementary-sector-with-a-nonpositive-joining-offer)
already applies whenever $Q\le0$ through $1/16$. Hence put
$0\le\delta=k+1/5\le7/5$ in the simplex proof.

Take $0<p_0\le p\le p_H=7/50$, $T=5p/(1-p)$. In reverse order start at
$(0,0,T,0)$ and prepend solo 3 with probability $p$, solo 2 with $s$,
and solo 0 with $l$. The parameter $c$ first increases $s$ from zero to
$s_m=4p/(5+4p)$ at $l=0$, then increases $l$ from zero to
$l_m=7p/(15+19p)$ at $s=s_m$. All nonmovers' endpoints are nonnegative
and the mover has value zero throughout its solo. At the race end let $A,B$
be the core values divided by 2 and 6 respectively. If $t\in[0,1]$
is the share of the way along the current segment, its data are

| Leg | $A$ | $B$ | $Z_e$ for 3 | $U_e$ for 2 |
| --- | --- | --- | --- | --- |
| $s=t s_m$ | $2p(1-t)$ | $p-(p+2/3)s$ | $4s$ | $0$ |
| $l=t l_m$ | $0$ | $(1-t)7p/[3(5+4p)]$ | $l+(1-l)4s_m$ | $l$ |

Set $R\in[0,2/5]$ and allocate $r_j=R t_j$ with $t_j$ in the probability
simplex. At a race date let $a,b$ be the new core values divided by 2
and 6, $A',B'$ those of the continuation. The independent hazards are
$(x,y,0,r)$ where

$$x=r+b,\quad y=2r+a/3,\quad
 a=\tfrac34 A'(1-y)(1-r),\quad b=\tfrac12 B'(1-x)(1-r).$$

Each linear equation for $x,y$ has a unique solution in $[0,1)$.
Both cores are exactly indifferent. Put $H=(1-x)(1-y)$, $J=H(1-r)$.
Player 2 waits, receiving $P_2=2r+b+a$ now and having forced offer $-P_2$.
Its Wait recursion is $U=P_2+JU'$. Assign player 3 its Wait value
$Z=P+HZ'$ with $P=x-6y/5+\delta xy$, and use its true forced offer
$ux+vy+(z-u-v)xy$. These operations are continuous.

Use the cited simplex map, with $p\mapsto p+U_b-T$, $c\mapsto c+\lambda$,
$R\mapsto R+Z_b$ projected onto their intervals. Here $U_b,Z_b$ are the
values at the physical start of the race; $D_j$ is forced Quit minus Wait
for 3 and $\lambda=\sum t_jD_j$. Map $t_j$ to $t_j+[D_j-\lambda]_+$
and normalize. At every Brouwer fixed point $\lambda=\max_j D_j$ with
equality on the positive weights. Indeed a positive sum of corrections
would force every positive weight to have $D_j>\lambda$.

## Two exact changes of coordinates

Use $K=(k-13/5)/5=(\delta-14/5)/5\in[-14/25,-7/25]$. Define

$$\Phi=Z+b-6a/5+Kab,\qquad \Psi=U+b+3a+(14/5)ab.$$

Apply the same definitions with $A',B'$ for the successor and $A,B$ for
the end. Substituting the four core formulas gives
$\Phi=H\Phi'+E_3$, $\Psi=J\Psi'+E_2$, where

$$
\begin{aligned}
E_3/r={}&-7/5+2\delta r+
(2\delta+2/(1-r))b+\delta a/3\\
&+ab\left[-\frac{14}{15(1-r)}
             -\frac{8K(2-r)}{3(1-r)^2}\right],\\
E_2/r={}&2+4(a+b)-\frac{112}{15}\frac{ab}{1-r}.
\end{aligned}
$$

At $r=0$ the two errors are zero. For example $HB'=2b(1-y)/(1-r)$,
$HA'=4a(1-x)/[3(1-r)]$ and $HA'B'=8ab/[3(1-r)^2]$.
All terms independent of $r$ cancel in both errors, including the
terms proportional to $ab$. The term $Kab$ accounts for the actual
passive reward on the pair $01$.

Put $n=2(1+3A/2+B)$. Since the normalized core values decrease in reverse
construction order, $a\le3A(1-2r)(1-r)/4$, $b\le B(1-r)^2/2$
and $E_2\le nr$. For the other error define
$$D(r)=\frac{7/5}{1-r}-B\frac{12/5-7r/5}{1-2r}
                 -\frac7{20}A-\frac{14}{25}(2-r)AB.$$
Whenever $D(r)>0$ we have $-E_3\ge rH D(r)$. To see this, bound the
constant term of $-E_3/r$ below by $(7/5)(1-2r)$, bound the three
remaining losses above with the displayed bounds on $a,b$ and
$|K|\le14/25$, and discard the favorable $14ab/[15(1-r)]$.
This yields $(1-r)(1-2r)D(r)\ge H D(r)$. The minimum $d$ of $D(r)$
on $[0,2/5]$ occurs at one of the endpoints, since
$(1-2r)^2D'(r)=(7/5)[(1-2r)/(1-r)]^2-(17/5)B+(14/25)AB(1-2r)^2$
is decreasing.

Write $S_e=\prod H_j$, $J_e=\prod J_j$ along the entire race.
Uniformly in all simplex parameters and $N$, $S_e$ is bounded below by a
positive constant: $x\le2/5+p_H/2$, $y\le4/5+p_H/2$ and
$\sum (x+y)\le3R+3p$ by summing both geometric core bounds.
Writing $a_b,b_b$ for the initial coordinates gives
$a_b+b_b=O(p(3/4)^N)$. Forward summation after division by $S_e$ gives
$$\Phi_e\ge \Phi_b/S_e+d R.$$
Indeed each term $-E_{3,j}$ has coefficient $1/(H_j\prod_{i>j}H_i)$
after the division.

The second identity yields $\Psi_b\le J_e\Psi_e+nR$. The exact factors
$$
\frac{(1-y)(1+A')}{1+a}=1-r\frac{2-4a/[3(1-r)]}{1+a},\qquad
\frac{(1-x)(1+B')}{1+b}=1-r\frac{1-2b/(1-r)}{1+b}
$$
provide a survival estimate. Since $A\le 2p_H$, $B\le p_H$, the
subtracted coefficients are respectively at least
$(2-2p_H)/(1+3p_H/2)$ and $(1-p_H)/(1+p_H/2)$. Their sum exceeds
two. Including $1-r$ in $J$ and using $1-v\le e^{-v}$ gives
$$J_e\le\frac{(1+a_b)(1+b_b)}
                    {(1+A)(1+B)(1+3R)}.$$

## Closing every face of the simplex

Define $\phi=Z_e+B-6A/5-7AB/25\ge\Phi_e$ and
$V=\Psi_e/[(1+A)(1+B)]$. The
[rational checker](../experiments/ASTRA_RECIPIENT_CONTINUUM__W8_NORMALIZED_RACE.py)
establishes these strict elementary bounds:

* Throughout $0\le p\le7/50$ and both preparation segments, $d>0$ and
  $\phi<(2/5)d$.
* At $p=7/50$ whenever $\phi\ge0$, writing $D_*=\phi/d$, one has
  $\max(V,V/(1+3D_*)+nD_*)<5p/(1-p)$.

It tests the two endpoints of $D$ above, with no joining prices as inputs.
On the upper face the function $R\mapsto V/(1+3R)+nR$ is convex, so
testing both endpoints $R=0,\phi/d$ suffices. For a box with $\phi$
straddling zero the program uses its positive upper endpoint for the
budget and separately tests $R=0$. The rational interval proof covers
both closed parameter rectangles and their upper faces. Reproduce it with

    python3 -B math/experiments/ASTRA_RECIPIENT_CONTINUUM__W8_NORMALIZED_RACE.py

At $R=2/5$ the scalar projection would give $Z_b\ge0$, whence
$\Phi_b\ge-O(p(3/4)^N)$, contradicting the first strict bound for
large $N$ by compactness. At $c=0$ we have $A=2p,B=p,Z_e=0$, hence
$\Phi_e\le-7p/5$. Thus $Z_b\le-c_1p$ for an absolute $c_1>0$ at large
$N$, forcing $R=0$. There the first forced offer is $O(p(3/4)^N)$
and $\lambda>0$, excluding $c=0$. At $c=1$, $R=0$ would instead give
$Z_b=Z_e>0$. At interior $c$ we have $\lambda=0$; if $R=0$ the
first forced offer and $Z_b\le0$ give $|Z_b|=O(p(3/4)^N)$. At all
other remaining fixed points $R$ is interior and $Z_b=0$.
Thus the seam estimate holds everywhere.

At $p=p_H$ take a convergent subsequence in $t,R$, using here the scalar
$t$ of the solo preparation. At the limit $0\le R\le\phi/d$ and
$\limsup U_b\le V/(1+3R)+nR$, strictly less than $T$. This contradicts
the upper-face projection. At the small $p$ face the normalized bound
gives $R=O(p)$ uniformly in $N$ because $d$ has a positive minimum,
$\Phi_b=O(p(3/4)^N)$, and $\Phi_e=O(p)$. All core hazards sum to
$O(p)$. Also $s/p$ is bounded away from zero as $p\to0,N\to\infty$,
since otherwise $A/p\to2$, $B/p\to1$, $Z_e/p\to0$, giving
$\Phi_e/p\to-7/5$ in contradiction with the seam.

For clarity the exact transformed recursions now give
$\Phi_e=(7/5)R+O(p^2+p(3/4)^N)$ and
$U_b=\Psi_e+2R+O(p^2+p(3/4)^N)$. Thus
$$U_b=(1-l)\left[5p(1-s)+\frac{37}{42}s\right]+O(p^2+p(3/4)^N).$$
The expression follows upon inserting the two solo legs; terms quadratic
in $A,B$ are absorbed in the displayed error. Also $l$ cancels at first
order: in $U_e+(10/7)Z_e+(17/7)B+(9/7)A$, its coefficient from $U_e$,
$Z_e$ and the solo-0 payment to $B$ is zero. Therefore $U_b>T$ for all
sufficiently small $p_0>0$ and large $N$. This excludes the lower face,
giving $U_b=T$. For this fixed $p_0$, $s$ remains bounded below as
$N\to\infty$, since $s\to0$ would give the same strict negative
$\Phi_e$ as on $c=0$ along a convergent subsequence with $p\ge p_0$.

Only $c=1$ can still have $\lambda\ne0$. Now $A=B=0$, $Z_b=0$, and
$$R\le(5/7)Z_e,\qquad T=U_b\le l+2R,\qquad
 l=7p/(15+19p),\quad Z_e=55p/(15+19p).$$
The first bound uses $D(r)\ge7/5$. Consequently $p\le37/632$ and
$Z_e\le2035/10183<1/5$. On the first positive date in physical order,
$r>0$, the Wait value is zero. The passive receipts
$-7r/5+2\delta r^2$ are nonpositive, hence its continuation $Z'\le Z_e$.
Its tie to the *assigned Wait value* gives
$$Z'=\frac{(7/5)r-2\delta r^2}{(1-r)(1-2r)}
 \ge\frac{(7/5)r}{1-r}.$$
This shows $r<1/8$. Its positive weight gives $\lambda=Q(r)$, while
the scalar upper face gives $\lambda\ge0$. Under the stated nonpositive
test, $\lambda=0$ as required.

When $k\ge6/5$ and both endpoint coefficients $u+2v,v+z$ are nonpositive,
the stationary diagonal $(r,2r,0,r)$ supplies the result: $(1-H)Q-P$ is
positive near zero and nonpositive at $1/2$, where $P=(k-6/5)/2$ and
$Q=(v+z)/2$. At a nonblank root all three active players are indifferent
and 2 optimally waits. Its rivals absorb geometrically under every deviation.

## Positive offers through the same threshold

For every $k\le6/5$, if $Q\ge0$ through $b=1/8$ the
[positive-offer diagonal construction](ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md#an-absorbing-return)
also closes, irrespective of the later sign. Use its exact preparation
at $c=1$, stopping at $p_c=37/632$. Then $Z_e(p)\le2035/10183<1/5$
while $-P(b)/H(b)\ge(7/5)b/(1-b)=1/5$. Until the first stationary
root, the selected quadratic tie $Q-P=HD$ produces $0\le Q<D$.
At this tie its backward decrease is
$$D-Q=[-P+(1-H)Q]/H\ge(7/5)r/(1-r).$$
The cited proof gives a unique continuous selected root on this interval
and a continuous limiting payoff for 2. Summing here bounds that payoff
by $l+(10/7)Z_e$, which at $p_c$ equals $T$. Near zero its slope is
$599/105>5$, by the same two telescopes. Thus an interior or upper
crossing gives a single fixed return.

## Unrestricted play and the remaining question

At the simplex fixed points the core seam errors and the erased seam
tend to zero, and the other seam is exact. Every nondiffuse date uses
true one-date comparisons with equality on each mixed action.
Subdividing each positive solo root into a fixed aggregate with mesh
tending to zero costs $O(\text{mesh})$ at a single deviating deadline;
all remaining prescribed and Wait recursions there are exact. The
two anchors $s,p$ are bounded away from zero. For every unilateral
replacement at least one anchor belongs to a rival. Thus geometric
summation controls all seam errors, literal Never, and for each finite
word convergence of finite-average rewards uniformly over all replacements.
Private behavioral replacements on the unique live history are mixtures
of deterministic deadlines and Never. The signed original shifts on all
finite exits add their full constants because every such replacement
absorbs. Taking a convergent subsequence in $p$ supplies a fixed
original target $\ell+[5p_*/(1-p_*)]e_2$. The diagonal return has the
same two fixed positive anchors. An arbitrary entry $Z_3(23)$ can enter
its forced offer on a solo-2 microdate, where its contribution is bounded
by the mesh times a table-dependent constant; all other deviations of
3 on joint dates only see the four displayed prices. The semantic endpoint
inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)).

For $k\le6/5$ an unresolved diagonal must now change sign strictly
between zero and $1/8$. For $k>6/5$, the earlier stationary and
positive-offer comparisons leave additional cases with negative
initial coefficient and positive terminal coefficient. Whether
continuing the mixed core race through this first sign change covers
every erased row is open. No full W8 sign-class conclusion follows
from fixing the three retained rows.

## Capping individual dates inside a sign-changing diagonal

There is a further sufficient test that reaches inside the residual sign
changes described above. Fix $-1/5\le k\le6/5$. Choose any
$0<m<2/5$ such that $Q\le0$ on $[0,m]$. Write $C=z-u-v$.
For both preparation segments and all $0\le p\le7/50$, require the
following bilinear polynomial to be nonpositive at the four vertices
of the indicated rectangle:
$$
 Q(m)+(u+1+2Cm)b+
          [(v+Cm)/3-6/5]a+(C/3+K)ab\le0,
$$
$$
 0\le a\le 3A(1-2m)(1-m)/4,\qquad
 0\le b\le B(1-m)^2/2.
$$
One may enlarge the rectangle using $A\le7/25,B\le7/50$.
Under these tests the same unrestricted original equilibrium exists.
The signs of $Q$ beyond $m$ are free. For instance at
$(u,v,z)=\lambda(-8,-1,51)$, $\lambda\ge1$, take $m=1/40$.
Here $Q(r)=\lambda(-10+120r)r$ changes sign at $1/12$.
The coefficient of $\lambda$ in the four-vertex test equals
$-7/40-5b+a/6+20ab$. Since $a\le21/100$, $b\le7/100$ it is
at most $-7/40+(21/100)/6$. The remaining $b-6a/5+Kab$ is at
most $7/100$. Thus every tested vertex has strict slack, simultaneously
in the passive interval, the whole price ray, and the other seven
unrestricted entries.

Here is the change in the simplex proof. Use independent variables
$r_j\in[0,m]$, $R\in[0,2/5]$ and $\lambda\in[-L,L]$ with
$L>\sup_j |D_j|$. This can be taken uniformly in $N$: a Wait recursion
is an expectation over bounded passive rewards and the bounded end
value, and each forced offer is bounded by the largest absolute reward.
Project $r_j+D_j-\lambda$ onto $[0,m]$, and project
$\lambda+\sum_jr_j-R$ onto $[-L,L]$. Use the same $R,c,p$ scalar
updates as before and take $Nm>2/5$. At $\lambda=-L$ every $r_j=m$
and the multiplier update excludes this face. At $\lambda=L$ every
$r_j=0$ and the multiplier update gives $R=0$. Otherwise the interior
update gives $\sum r_j=R$. In every case $D_j\le\lambda$ at zero,
$D_j=\lambda$ in $(0,m)$, and $D_j\ge\lambda$ at $m$.
In particular the first Quit inequality used at $R=0$ survives intact.
The previous $p,c,R$ estimates apply verbatim since they use just the
actual total $\sum r_j$, the nonpositive upper-face multiplier at $c=0$,
and the zero multiplier at interior $c$. At $c=1$ the first positive
$r_j$ has $D_j=Q(r_j)\le0$ and $D_j\ge\lambda$, also giving
$\lambda=0$ there.

At any saturated date in physical order let $S$ be the prefix survival
of 0 and 1. Since every transformed error $E_3$ is nonpositive,
$\Phi_j\ge\Phi_b/S\ge-O(p(3/4)^N)$, uniformly, by $S\ge S_e$.
Thus
$Z_j\ge-b+6a/5-Kab-O(p(3/4)^N)$.
The four-vertex test is precisely the bound of the true forced offer
by $-b+6a/5-Kab$ at $r=m$. Every saturated $D_j$ is consequently
between zero and $O(p(3/4)^N)$. Even though these dates may all mix,
the sum of the discrepancies of *prescribed* values from the assigned
Wait recursions is at most $R\max_j(D_j)_+$ per tour. A pure deviating
deadline can take the surplus only once. The same geometric deleted
survival and signed shifts prove the full conclusion.

A general choice of caps preserving every saturated comparison for all
signed joining rows, especially for large positive $u$ at an incoming
state with $a=0<b$, remains open.

## A full cone of sign-changing diagonals at every passive price

There is also an unbounded region inside the sign-changing case, including
both signs of every price ray. For any finite real $\lambda$ take
$$(u,v,z)=\lambda(U_0,V_0,Z_0),\qquad
 -9\le U_0\le-7,\quad -11/10\le V_0\le-9/10,\quad 50\le Z_0\le52.$$
Then the original game has a uniform-equilibrium payoff, with all eight
other higher entries of 3 independently arbitrary. Unless $\lambda=0$,
$Q$ changes sign strictly between $7/100$ and $1/10$. The diagonal
test through $1/8$ alone covers none of these nonzero rays.

We first give a uniform bound for the [quiet $01$ growing
return](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#two-solo-blocks-then-a-pair-block-in-reverse-construction-order)
at every $k\le10$, without yet assuming obedience of player 3. Thus
$K=(k-13/5)/5\le37/25$ has no lower bound. Choose $0<Y\le1/50$ and put
$$
 X=\frac{275Y}{162-35KY},\quad
 s=\frac67(2Y-X),\quad p=\frac{Y+2s/3}{1-s},\quad T=\frac{5p}{1-p}.
$$
These choices have $0<X<2Y$, $0<s,p<1$. After solo 3 and solo 2 in
reverse order the normalized core values are $X,Y$ and the erased value
is $4s$. By construction $4s+Y-6X/5+KXY=0$. On a $01$ date the two
transformed values therefore satisfy $\Phi=H\Phi'$, $\Psi=H\Psi'$ and
$(1-x)(1+B')=1+b$, $(1-y)(1+A')=1+a$. The initial transformed value
for 3 is zero on every truncated length, and the limiting passive
value for 2 is
$$L(Y,K)=\frac{Y+3X+(14/5)XY}{(1+X)(1+Y)}.$$
For each fixed $K$ one has $(L-T)/Y\to 37/162>0$ as $Y\downarrow0$.
At $Y=1/50$, $L-T$ increases with $X$ because $L$ increases with $X$
and $T$ increases with $s$, which decreases with $X$. Thus its largest
value occurs at $K=37/25$, where
$$ X=1375/40241,\qquad L-T=-972797099/461047475376<0.$$
Choose an interior root $L=T$. It always satisfies $X/Y\ge68/41$.
Indeed $5(Y+2s/3)\le T=L\le Y+3X$ (multiply the last inequality
by its positive denominator), and substitute $s=6(2Y-X)/7$.

In reverse construction order the hazards are exactly
$$
 y_n=\frac{(1/4)(3/4)^nX}{1+X[1-(3/4)^{n+1}]},\qquad
 x_n=\frac{(1/2)(1/2)^nY}{1+Y[1-(1/2)^{n+1}]}\qquad(n\ge0).
$$
In particular $x_n\le1/100$, $y_n<9/1000$, and
$y_n/x_n\ge(X/Y)/(2(1+X))>4/5$, using $X\le1375/40241$.
The seated value of 3 at this date, by the zero $\Phi$ ledger and
$a=3y_n,b=x_n$, is
$$Z=-x_n+(18/5)y_n-3Kx_ny_n\ \ge\ (23/10)y_n.$$
Here $18/5-5/4-3(37/25)/100>23/10$.
This lower bound on the continuing value holds uniformly even as the
passive price tends to minus infinity.

Write $C_0=Z_0-U_0-V_0$, so that $579/10\le C_0\le621/10$.
For $\lambda\ge0$ its forced offer
$\lambda[U_0x_n+V_0y_n+C_0x_ny_n]$ is nonpositive, since
$C_0 y_n<7$ and $V_0<0$. For $-3/20\le\lambda<0$, the offer is at most
$(3/20)[9x_n+(11/10)y_n]<(23/10)y_n$. Thus the quiet return works at
every $k\le10$ for all $\lambda\ge-3/20$. The other three players
use precisely the two solo aggregates and the true two-core indifference
recursions. Geometric survival of the two rival anchors, truncation and
diffusion give the original behavioral and finite-horizon conclusion as
above. In particular $s,p$ are selected for the fixed input $K$
before the requested accuracy even if they are small.

For the remaining prices put
$r_0=-(U_0+2V_0)/(2C_0)$, the common positive root of the unscaled
joining polynomial. The displayed intervals imply $7/100<r_0<1/10$.
For $k>10$, $\delta>51/5$ gives
$P(r_0)=r_0[-7/5+2\delta r_0]>0$. Thus $(1-H)Q-P$ reverses its
positive sign near zero by $r_0$ and gives a stationary equilibrium for
every $\lambda$.

Suppose finally $\lambda<-3/20$. If $k\ge-7$, the sure pair $01$ works
since $z<-15/2<k$. If $k<-7$, then $Q\ge0$ through $b=7/100$. Also
$-P(b)/H(b)>1/5$ because $\delta<-34/5$ and
$[(7/5)b+(68/5)b^2]/[(1-b)(1-2b)]>1/5$.
The positive-offer construction of this note, stopping at $p_c=37/632$,
requires only nonnegativity through $b$ and that this endpoint's
$(Q-P)/H$ exceed $2035/10183$. Both conditions hold. This exhausts
the cone for all real price scales, with the actual joining offer on a
solo-2 microdate controlled by its mesh as before.

## Moving the singleton matrix and releasing both core rows involving player 2

The nonpositive-diagonal result persists on a neighborhood in the
twelve singleton magnitudes, in all eleven higher entries of recipient
2 and in the two core joining multipliers. In addition, **all fourteen**
higher entries involving player 2 in the two core recipients may vary
independently over the whole real line. Here is the precise statement.
Use the singleton matrix
$$
 \begin{pmatrix}0&-a&-c_0&A_0\\-b&0&-c_1&B_0\\
 L&M&0&-s_2\\e&-f&h&0\end{pmatrix}
$$
with positive magnitudes near the matrix at the top of this note.
On coalitions contained in $013$, each core recipient uses its
additive passive rewards and the multiplier $-v_i$ on those sums
when participating, where $(v_0,v_1)$ is near $(3,1)$. Its higher
entries involving player 2 are arbitrary. The eleven higher entries
of 2 lie in a neighborhood of the displayed additive table of 2.
Put $\beta=B_0/b$, $\kappa=A_0/a$. For the arbitrary row of 3 require
$$\beta u+\kappa v\le0,\qquad
 (1-\beta/\kappa)v+(\beta/\kappa)z\le0.$$
There exists one neighborhood of the stated parameters on which the
original uniform-payoff conclusion holds for every $u,v,z$ satisfying
these tests and every value of the other eight higher entries of 3.
All four original own levels are again arbitrary. The neighborhood
assertion is qualitative.

To see this, write $a_j,b_j$ for the current two core values divided
by $a,b$ respectively. These subscripts distinguish normalized values
from the singleton magnitudes. With $r$ the hazard of 3, the perturbed
race is given by
$$
 x=\beta r+b_j/v_1,\quad y=\kappa r+a_j/v_0,\quad
 a_j=\theta_0 A'(1-y)(1-r),\quad b_j=\theta_1 B'(1-x)(1-r),
 \qquad \theta_i=v_i/(1+v_i).
$$
These linear equations in the two separate hazards again give exact
core ties. The two price tests mean the quadratic forced offer at
$a_j=b_j=0$ is nonpositive through $1/\kappa$, the first sure
hazard on that ray. Put $k_M=f(\kappa/\beta-1)$; $\kappa$ remains
strictly larger than $1,\beta$. At this endpoint the passive receipt
of 3 is $-f(1-\beta/\kappa)+k\beta/\kappa$. Thus $k\ge k_M$ gives
a stationary reversal as before, with positive initial sign because
$f\kappa-e\beta>0$. Player 2's passive numerator is nonnegative and
its forced offer nonpositive throughout the ray and throughout the
race. Indeed at the base on every such date their difference from
zero with the indicated sign is $2r+a_j+b_j$; perturbation of each
actual receipt is $O(\epsilon)(r+a_j+b_j)$ when the raw parameters
vary within $\epsilon$. This bound follows by the displayed hazard
identities and multilinearity of both receipts, which vanish at blank.
It applies through the endpoint by continuity.

For the other branch change the two coordinate transforms as follows.
For $i=2,3$ let $C_i,D_i$ be that recipient's singletons on 0 and 1,
and put
$$K_i=\frac{C_i v_1+D_i v_0+Z_i(01)}{1+v_0+v_1}.$$
Add $C_i b_j+D_i a_j+K_i a_j b_j$ to its continuing value. Denote
the resulting coordinates by $\Psi,\Phi$ respectively. Their errors
$E_i$ after subtracting $J\Psi'$ or $H\Phi'$ vanish identically at
$r=0$. This is the pair-return identity: $HB'=(1-y)b_j/\theta_1$,
$HA'=(1-x)a_j/\theta_0$, and the coefficient of $a_jb_j$ cancels
by the formula for $K_i$. For general $r$ the corresponding
identities have extra factors $1/(1-r)$ or $1/(1-r)^2$. The errors
divided by $r$ therefore extend as continuous rational functions of
$r,a_j,b_j$ and the raw parameters. This uses the full actual
multilinear passive numerator of 2, so its additive identities are
unnecessary away from the center.

Only $k$ is unbounded among the passive entries used on actual race rows.
Its derivative has an exact sign:
$$
 \partial_k(E_3/r)=\beta\kappa r + \beta a_j/v_0+\kappa b_j/v_1
 -\frac{(2-r)a_jb_j}
 {(1+v_0+v_1)\theta_0\theta_1(1-r)^2}.
$$
This follows by differentiating $P$ (derivative $xy$) and $K_3$
in the transform. At the base $a_j\le21/100$, $r\le2/5$. The
coefficient $\kappa/v_1$ strictly exceeds
$(2-r)a_j/[(1+v_0+v_1)\theta_0\theta_1(1-r)^2]$ on this entire
box, since $2(21/100)/[5(3/4)(1/2)(3/5)^2]<2$. The strict
bound persists in a neighborhood. Thus $E_3$ is nondecreasing in
$k$ at every race state. Also $\Phi_e$ is nondecreasing in $k$
since its coefficient is $A B/(1+v_0+v_1)\ge0$. All upper bounds
on $E_3$ and $\Phi_e$ may uniformly use just the finite continuously
varying endpoint $k_M$. Individual small-$p$ remainders can still
depend on the fixed input $k$.

Keep $p_H=7/50$, with target $T=s_2p/(1-p)$. The preparation increases
solo 2 until core 0 first vanishes, then solo 0 until core 1 vanishes.
This order persists since $B_0c_0>A_0c_1$ strictly at the base.
The displayed preparation quantities and all their ratios to $p$
extend continuously at $p=0$: the maximum solo-2 probability is
$A_0p/(c_0+A_0p)$, and the maximum solo-0 probability is $G/(b+G)$
where $G$ is the remaining value of core 1 after that solo 2.
On either segment use its proportional parameter $t$ as above. Quiet
solo endpoints remain nonnegative; for the erased coordinate, solo 2
and solo 0 pay positive singletons.

Here are the details of uniformity of the strict bounds in the finite
certificate. On its compact parameter rectangles, at the center
$-E_3/(rH)\ge d(p,t)>0$ and $E_2/r\le n(p,t)$. Uniformly at the
nearby finite worst price $k_M$ these hold with the right sides
$d-\eta$ and $n+\eta$ for arbitrarily small fixed $\eta>0$ after
shrinking the neighborhood. Indeed the allowed new values satisfy
$a_j\le\theta_0 A(1-\kappa r)(1-r)$ and
$b_j\le\theta_1 B(1-\beta r)(1-r)$, with the moving preparation
$A,B$. The conditional probabilities $H$ stay bounded away from
zero on this one-date box. A violating sequence approaching the
center would converge along a subsequence to a point in the base
box, contradicting continuity of the divided errors there. The two
survival factors adjusted by $(1+A')/(1+a_j)$ and
$(1+B')/(1+b_j)$ again have the form $1-r C$.
Their $C$'s are continuous including $r=0$ by the
pair identities and have sum strictly greater than two at the base.
This preserves the bound with $1+3R$. Bounds on $\sum(x+y)$ and
geometric core decay persist since $\theta_i<1$. With these
estimates the two finite-checker bounds still have positive
margins, by the finite cover of compact sets, or by taking a
convergent violating sequence. In particular the projections at
$R=2/5$ and $p=p_H$ are excluded. At $c=0$ the center's bound
$\Phi_e/p\le-7/5$ at $k_M$ has a uniform strict margin and
therefore persists with a negative constant.

For the lower $p$ face the compact estimates again give $R=O(p)$.
Let $U_e,Z_e,A,B$ now denote moving preparation values. Telescoping
at small $p$ gives
$$
\begin{aligned}
 U_b-T={}&U_e+LB+MA-s_2p\\
 &+\frac{L\beta+M\kappa-s_2}{f\kappa-e\beta}
             (Z_e+eB-fA)+O(p^2+p\theta^N)
\end{aligned}
$$
with some $\theta<1$. Indeed the two limiting error slopes at the
origin are $E_2/r=L\beta+M\kappa-s_2$ and $E_3/r=e\beta-f\kappa$,
all hazards sum to $O(p)$, and the limiting lower-face constraint is
$\liminf (Z_e+eB-fA)/p\ge0$. The coefficient of $p$ on the right
is strictly positive on this constraint at the center: as proved
above it equals $(37/42)\lim s/p$, and $s/p=0$ makes the constraint
strictly fail. By compactness of the two preparation segments and the
continuous extensions at $p=0$, these two strict assertions exclude
a zero or negative coefficient throughout a neighborhood. For each
fixed table first take $p_0$ sufficiently small and then let $N$
increase. Terms containing a large fixed $k$ are $O_k(p^2)$ here.
This proves the lower projection exclusion and the same lower bound
on $s$ away from zero for fixed $p_0$. At $c=1$ the first positive
$r$ earns its nonpositive diagonal forced offer, so $\lambda=0$
with no sharper bound on that hazard required. All single-deadline,
truncation and geometric-survival comparisons carry over. The
fourteen free core entries enter their own offers only on solo-2
microdates, and their finite sizes enter only the mesh constant.

## A continuous interpolation of full diagonal dates for large positive $u$

Fix any finite $\alpha<0$, $\beta_0>0$ and $k$, with the original singleton
matrix and three retained rows. Parameterize the prices by
$u+2v=\alpha$, $v+z=\beta_0$. At **every** fixed $(\alpha,\beta_0,k)$,
all sufficiently large positive $u$ give an original uniform payoff,
uniformly in the seven untested higher entries of 3. The threshold can
depend on all three fixed numbers. The construction permits arbitrarily
small positive sign-change hazards. A separate simplex argument below
sometimes removes the lower bound on $u$.

Put $C=\beta_0-\alpha>0$, $Q(r)=\alpha r+2Cr^2$,
$H_0=(1-r)(1-2r)$, $P_0=-7r/5+2\delta r^2$. If the stationary
test has any root use it. Otherwise
$F=(1-H_0)Q-P_0>0$ on $(0,1/2]$, since its sign is positive near
zero. Then $F/H_0\ge c r$ on $(0,1/2)$ for some $c>0$ by its
positive limits after division by $r$ at zero and at the sure endpoint
(the latter is infinite). For a full diagonal prefix in physical order,
let $d$ be its required *successor* value for 3, with $d=0$ before any
such dates. An additional full date that starts from this value must have
$Q(r)=d$ and leaves the required successor
$$D^0(d,r)=(d-P_0(r))/H_0(r).$$
A partial last date will instead permit $Q(r)\le d$. For every such
$r<1/2$, $D^0(d,r)\ge d+c r$ follows from the sign of $F$.

Construct a finite chain of one-dimensional parameter intervals, before
choosing $u$. At each reached $d$, start $r$ at zero and increase it until
$D^0(d,r)$ first reaches $6/5$, or until $Q$ first crosses upwards
through $d$. On hitting $6/5$, end the entire chain. On hitting the
crossing first, convert this last date to a full date and restart at
$d_{\rm new}=D^0(d,r)$ with the new partial hazard zero. At $d=0$
the first upwards crossing is the **nonzero** root $-\alpha/(2C)$,
since the initial slope is negative. At $d>0$ there is at most one
positive crossing and it is no smaller than this root. If there is
no crossing before $1/2$ then $d\ge Q(1/2)>P_0(1/2)$ by $F(1/2)>0$,
so $D^0$ goes to infinity and reaches $6/5$ first. Every converted
full date increases $d$ by at least $c[-\alpha/(2C)]>0$, hence the
chain terminates after finitely many intervals, all bounded away from
$r=1/2$. On the entire chain $0\le D^0\le6/5$.

For a finite $u$, realize its final partial date by hazards
$(x,2r,0,r)$ with $x=r+b$. On its physical left insert a solo-0
trim with probability $l_1=b/(1+b)$ to consume its core-1 value $6b$.
The desired erased value immediately **before** this trim is $d$;
thus its value on the partial row must be $(1+b)d-b$. Its forced
offer there is exactly $Q(r)+(u+2Cr)b$. Equating the offers and
then imposing the two Wait ties gives
$$
 b=\frac{d-Q(r)}{u+1-d+2Cr},\qquad
 I=\frac{12b}{(1-x)(1-r)},\qquad
 D=\frac{(1+b)d-b-[x-12r/5+2\delta xr]}{(1-x)(1-2r)}.
$$
Here $I$ and $D$ are the required values for 1 and 3 immediately
after the partial date. Player 0 has both values zero. Player 2's
passive numerator is $2r+b$ and its forced offer is the negative.

Place a second solo-0 trim on the right of the partial date, before
the usual closing solo 2 and solo 3. Write $\tau=p/(5+4p)$, so the
state before those last two solos is $(0,14\tau,0,16\tau)$ and
$T=25\tau/(1-9\tau)$. Matching $I,D$ across the second trim gives
$$
 \tau=\frac{6D+I}{110+16I-14D},\qquad
 l_2=\frac{14\tau-I}{6+14\tau}.
$$
With positive denominator and $D\ge0$, the condition $l_2\ge0$
is equivalent to $I\le7D/8$. Indeed $14\tau\ge I$ reduces to
$14(6+I)D\ge16(6+I)I$.

All these choices are feasible on the whole finite chain for sufficiently
large $u$. Uniformly there, $0\le d-Q(r)\le M(d+r)$ for a fixed $M$.
Consequently $0\le b,I\le O(1/u)(d+r)$,
$D=D^0+O(1/u)(d+r)$ and $x<1$. Since $D^0\ge d+c r$, this
proves $D\ge0$ and $I\le7D/8$, including at the origin by equality.
We have $0\le\tau<1/9$, and $0<p=5\tau/(1-4\tau)<1$ away from the
origin, because at $1/u=0$ the upper bound for $\tau$ is
$(6\cdot6/5)/(110-14\cdot6/5)=18/233<1/9$, with strict slack.
All required solo-0 erased endpoints are nonnegative **except possibly
its value on the partial row after the first trim**. This latter value
is $(1+b)d-b$. If $d>0$, there are only finitely many distinct positive
$d$ along the chain, and $b\to0$ uniformly, so it too is positive for
large $u$.

### The first interval has a moving core payoff

At $d=0$ the preceding left trim would end at $-b$ for player 3.
Instead omit the left trim on this single interval, keep player 1's
payoff $6b$ at the seam, and start the final solo preparation from
the target $(0,6b,T,0)$. On $0\le r\le\rho=-\alpha/(2C)$, stopping
earlier if $D^0$ reaches $6/5$, the required values are now
$$
 b=\frac{-Q(r)}{u+2Cr},\quad x=r+b,\quad
 I=\frac{12b}{(1-x)(1-r)},\quad
 D=\frac{-[x-12r/5+2\delta xr]}{(1-x)(1-2r)} .
$$
Thus the actual forced and Wait offers of 3 are both zero at the
partial date. Player 1 receives its exact $6b$, player 0 is indifferent
at zero and 2 optimally waits. Solo 3 with probability $p$ and solo 2
with probability $4\tau$ leave the terminal core-1 stock
$W=14\tau+6b(1-9\tau)$, since their joint survival is $1-9\tau$;
the erased stock is still $16\tau$. Matching one right trim
$l_2=(W-I)/(6+W)$ therefore requires
$$
 \tau=\frac{6(1+b)D-6b+I}{110+16I-54b-(14-54b)D}.
$$
Indeed $D=[(6+I)16\tau+W-I]/(6+W)$. On this interval
$b,I=O(r/u)$, $D=D^0+O(r/u)$ and $D^0\ge c r$.
Uniformly, $\tau=6D^0/(110-14D^0)+O(r/u)$. In particular the
denominator is positive, $0<\tau<1/9$ when $r>0$, and
$W-I\ge c' r>0$ for sufficiently large $u$ and some $c'>0$.
Every quiet value on the right solo-0 trim is nonnegative, including
both $D$ and $16\tau$. The two other solo blocks again interpolate
between nonnegative endpoints. The target includes stock $6b$ on 1
alone, so 3 is still free to use the final solo.

At $1/u=0$ along the first interval $D^0=(7/5)r+O(r^2)$ and
the second trim has length $l=(7/55)D^0$. Hence the surplus divided
by $r$ tends as $r\downarrow0$ to
$$ 2+(7/55)(7/5)-(15/11)(7/5)=74/275>0.$$
This uses $U_b=2r+J(r)l$ and $T=75D^0/(55-34D^0)$ in the limit.
Choose a fixed small positive $r$ first and then take $u$ large.
The surplus is strictly positive there also at finite $u$.

On reaching $r=\rho$, $b=0$ and the moving core payoff vanishes.
The last partial date becomes the usual full diagonal date with a
single terminal solo-0 trim. At $r=0$ on the next interval the
partial row and both trims are three consecutive solo-0 dates.
Their aggregate is the unique probability consuming $14\tau$ units
of core 1. The resulting payoff, including $U_b$, and the parameter
$\tau$ determined by the erased end value are exactly the same at this
junction. The same matching holds at every later full-date conversion.
The surplus $U_b-T$ is therefore continuous on the concatenated
intervals, even though the number of dates changes. At the far endpoint
$D^0=6/5$ its limiting $T=25(18/233)/(1-9(18/233))=450/71>4$,
whereas $U_b\le4$ by true passive recursion. This remains a strict
negative surplus for all large finite $u$, including when the far
endpoint is on the first interval. A positive interior crossing
gives exact one-date comparisons and both positive terminal anchors.
Fixing that crossing before the accuracy, subdividing only the solo
blocks and applying geometric deleted survival proves the unrestricted
uniform conclusion. The target is $\ell+(0,6b,T,0)$ on the first
interval and $\ell+T e_2$ on every subsequent interval.

## Paying the opposite first-impulse sign below the passive threshold

For $k\le6/5$ the normalized simplex, or the reviewed $k<-1/5$
simplex, covers the opposite sign **for every $u$**. The complementary
proof follows a first-impulse calculation with the author of the
[three-price simplex](CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md).
On the $c=1$ face write $d_e=55p/(15+19p)$, so $l=7d_e/55$ and
$T(d_e)=75d_e/(55-34d_e)$. A bad multiplier $\lambda>0$ requires
$r>\rho$ at the first positive date because $Z_b=0$ and $Q(r)=\lambda$.
At its successor the required value is
$$d(r)=-P_0(r)/H_0(r),\qquad
 d(r)/r=\frac{7/5}{1-r}
  +\frac{2(7/5-\delta)r}{(1-r)(1-2r)}.$$
This ratio is positive and strictly increasing for $\delta\le7/5$.
All subsequent values of 3 weakly increase in physical order, since
$Z'=(Z-P_0)/H_0$ with $Z\ge0$ and $P_0\le0$. Every positive later
date $s$ has $Q(s)=Z+\lambda\ge Q(r)>0$. The polynomial $Q$
is strictly increasing above $\rho$, so $s\ge r$. Its increase in
the assigned value of 3 is at least $d(s)\ge[d(r)/r]s$.
Consequently $d_e\ge d(r)$ and summing the later costs gives
$$T(d_e)\le 2r+J(r)\left[7d_e/55+
                      (2r/d(r))(d_e-d(r))\right].$$
This bound uses only true positive rewards $2s$ and the nonnegative
terminal $l$ in player 2's remaining recursion.

The first-impulse surplus at a hazard $s$ is
$$G(s)=2s+(7/55)J(s)d(s)-T(d(s)).$$
Whenever $d(r)$ is feasible, $G(s)/s$ strictly decreases up to $r$:
$d(s)/s$ and $75/(55-34d(s))-(7/55)J(s)$ are both strictly
increasing and positive, and their product is subtracted from 2.
In particular, if $G(\rho)\le0$ then $G(r)<0$ at the alleged bad
first date. This implies $2r/d(r)<T(d(r))/d(r)-(7/55)J(r)$.
The slope in $d_e$ of the right side of the preceding upper bound is
therefore at most $T(d(r))/d(r)$, using $J(r)\le1$ and
$T(d(r))/d(r)\ge 15/11>7/55$. At $d_e=d(r)$ the same upper bound
is strictly below $T(d(r))$. Since $T(d_e)/d_e$ is increasing, the
upper bound stays strictly below $T(d_e)$ at every $d_e\ge d(r)$.
This contradiction proves $\lambda=0$. If $d(\rho)$ exceeds the maximal
feasible $d_e$, a bad date is already excluded by $d_e\ge d(r)>d(\rho)$.
Thus if such a bad fixed point is possible then $d(\rho)\le2035/10183$
on the normalized simplex face, and $d(\rho)\le55/619$ on the
reviewed $k<-1/5$ simplex face. In particular it is below $6/5$.
Either the stationary or simplex proof closes, or $G(\rho)>0$ and
the preceding positive-$d$ gluing applies for sufficiently large $u$.
The moving-core first interval handles either surplus sign at every
fixed $k$ when $u$ is sufficiently large. Bounded $u$ in the
positive-first-surplus branch and large negative $u$ generally remain open.

## A compact residual on every compact range of upward sign changes

Let $B$ be any compact subset of $\{(\alpha,\beta_0):\alpha<0<\beta_0\}$.
There exists a finite $M_B$ such that every possible failure of original
uniform-payoff existence with $(\alpha,\beta_0)\in B$ has
$|k|,|u|,|v|,|z|\le M_B$. All seven other higher entries of 3 remain
arbitrary. In particular the entire upward-sign-changing half of the
erased-row problem reduces to bounded four-price tests on a countable
compact exhaustion. These tests have not all been decided.

Write $L=2(\beta_0-\alpha)$ and $\rho=-\alpha/L$.
On $B$, $L$ is bounded above and below by positive constants, and
$0<\rho_-\le\rho\le\rho_+<1/2$. At $k+1/5\ge 7/(10\rho_-)$ the
stationary test applies at $\rho$. At sufficiently negative $k$
the previous exceptional-face argument applies, since $d_1(\rho)$
exceeds $55/619$ uniformly. Hence the remaining $k$ lie in one compact
interval. There, all sufficiently negative $u$ give $z=\beta_0-\alpha/2+u/2
\le k$, so the sure pair $01$ works. It remains to make the positive-$u$
threshold uniform. We may consider only inputs with $F>0$ away from blank,
but now $F$ may approach a zero.

On the positive-$d$ partial intervals with $D^0\le6/5$ we have
$$0\le d-Q(r)=H_0(r)[D^0(d,r)-Q(r)]-F(r)
                  \le H_0(r)[D^0(d,r)-Q(r)].$$
Thus $b/H_0=O_B(1/u)$, including hazards arbitrarily near the sure
endpoint. In the exact formulas $I=O_B(1/u)$ and $D=D^0+O_B(1/u)$:
the numerator for $D$ is $H_0D^0+(d-2-2\delta r)b$ and its denominator
is $H_0[1-b/(1-r)]$. Also $D^0\ge d$. For every fixed $\epsilon>0$
this proves, uniformly on the positive-$d$ intervals with
$d\ge\epsilon$, both $I\le7D/8$ and $(1+b)d-b\ge0$ for all sufficiently
large $u$. The upper bound $\tau<1/9$ and the strict terminal negative
surplus at $D^0=6/5$ are uniform as well. The number of full intervals
may depend on the table; their pure diagonal dates have no feasibility
error to add to these one-date estimates.

The first interval with a floating core is also feasible uniformly.
Here $0\le r\le\rho_+<1/2$, $d=0$ and $Q\le0$. At all sufficiently
small $r$ the compact bound on $\delta$ gives $-P_0\ge7r/10$, while
$-Q=O_B(r)$. At larger $r$, bounded away from zero, the inequality
$F\ge0$ gives $D^0\ge(1-H_0)(-Q)/H_0$. Together these estimates give
$b,I=O_B(D^0/u)$ and $D=D^0+O_B(D^0/u)$ over the entire first interval.
They preserve the two terminal anchors and the right-trim condition
even if $D^0$ becomes arbitrarily small again close to $\rho$.
The positive initial surplus slope $74/275$ is uniform by its formulas
on the compact parameter range. One fixed small $r>0$, below $\rho_-$,
therefore starts the surplus strictly above zero.

Choose a small $\epsilon>0$ depending only on $B$ and its remaining
$k$ interval. If $d_1\ge\epsilon$ then the floating-core first interval
and the positive-$d$ intervals just treated suffice, since all succeeding
full demands increase in physical order. If $d_1<\epsilon$, omit the
first interval and follow the full canonical nodes until their demands
first reach $\epsilon$. From a demand $d<\epsilon$ the full root obeys
$r'\le\rho+d/(L\rho)$. For small $\epsilon$ all such roots therefore
lie in one compact subinterval of $(0,1/2)$. The derivatives of the
rational functions $d_1(r)=-P_0(r)/H_0(r)$ are bounded uniformly on
that subinterval. As $d_1(\rho)<\epsilon$, the following full demand
is at most $C_B\epsilon$, by
$D^0(d,r')=d/H_0(r')+d_1(r')$. Here $C_B$ can be chosen independent
of all sufficiently small $\epsilon$. For each fixed table the increase
on its full positive roots is bounded below by a positive constant as
long as the demand stays below $\epsilon$, since $F>0$ on the compact
root interval. A first kept node exists. Choose $\epsilon$ small enough
that $C_B\epsilon<6/5$ and $T(C_B\epsilon)<2\rho_-$, writing here
$T(D)=75D/(55-34D)$. At the kept node the target is at most this last
bound, and the first pure pulse alone contributes $2\rho$ to player 2,
with every other contribution nonnegative. Thus the kept node starts
the interpolation with strictly positive surplus. Its demand and
all later full demands are at least $\epsilon$, so one common
positive-$u$ threshold now works on all of $B$.

Finally $v=(\alpha-u)/2$ and $z=\beta_0-v$ give the same compact
conclusion for the two remaining tested joining prices. The pure-pair
bound for the negative-$u$ end and the small-demand skipping argument
also appear in the [finite-cone analysis](CODEX_PRICE_SIMPLEX__GLUING_TWO_ORIGINAL_DIAGONAL_IMPULSES.md).

The [opposite-sign proof](CODEX_PRICE_SIMPLEX__GLUING_TWO_ORIGINAL_DIAGONAL_IMPULSES.md#the-opposite-sign-change-at-each-fixed-diagonal-shape)
covers $\alpha>0>\beta_0$ by a different exact adaptive return.
Its constants can likewise be chosen on compact subsets of that
strict quadrant, as detailed in the
[independent review](../feedback/CODEX_PRICE_SIMPLEX__GLUING_TWO_ORIGINAL_DIAGONAL_IMPULSES__BY_ASTRA_RECIPIENT_CONTINUUM.md#downward-sign-changes).
Together with the constant-sign sectors, this leaves a bounded
four-price problem on each compact subset of either strict
sign-changing quadrant. It does not certify any remaining box, give
one common bound as a sign-change root approaches an endpoint, or
settle the arbitrary-row question.

## The small-root boundary is the only possible escape in the four tested prices

For every $a>0$ there is one finite $M(a)$ such that any no-payoff
completion in this erased-row problem with sign-change root $\rho\ge a$
satisfies
$$\max(|k|,|u|,|v|,|z|)\le M(a).$$
There is no prior bound on the diagonal slope, the price scale or the
seven untested entries. Constant-sign diagonals are already solved.
Thus any sequence of hypothetical counterexamples escaping to infinity
in these four prices must have its sign-change roots tending to zero.

First exclude a whole neighborhood of the **other** root endpoint.
For downward crossings already $\rho\ge1/8$ suffices at $k\le6/5$ by
the positive diagonal test, and $k>6/5$ has a stationary reversal at
$1/2$. For upward crossings and $\rho\ge1/5$, the nonpositive simplex
test persists at every $6/5\le k\le6/5+\eta$ for some $\eta>0$.
Indeed all compact strict inequalities used to exclude the upper $p,R$
and lower $c$ faces persist for small changes of $k$, by continuity
of the divided errors on the same closed one-date boxes. The
small-$p$ coefficients are unchanged. At $c=1$ on the entire
$0\le r\le2/5$ interval we now have
$-P(r)/(rH(r))\ge7/5-o(1)>0$ uniformly as $\eta\downarrow0$,
by the identity at $k=6/5$ and continuity including $r=0$.
The same normalized telescope gives $R\le d_e/(7/5-o(1))$,
$T\le l+2R$. Along a sequence $\eta\downarrow0$ this bounds
$\limsup d_e\le2035/10183$ and hence
$\limsup R\le (5/7)(2035/10183)<1/5$. In applying the bound to $p$,
divide $5p/(1-p)\le 7p/(15+19p)+2(55p)/(15+19p)/(7/5-o(1))$
by $p>0$, so it is uniform even if the positive lower $p$ endpoints
vary. No first positive $r$ can then have $Q(r)>0$ when
$\rho\ge1/5$. At every larger $k$ a nonstationary diagonal still
requires $\delta<7/(10\rho)$ by its zero at $\rho$. This upper
limit tends to $7/5$ as $\rho\uparrow1/2$. It follows that an entire
terminal interval $[b,1/2)$, for some $b<1/2$, is solved irrespective
of all four prices. This also supplies a proof for upward crossings
there when $k\le6/5$ by the already reviewed $1/8$ test.

It remains to take $\rho\in[a,b]$, without bounding the slopes.
For an upward crossing set $Q(r)=Lr(r-\rho)$, $L>0$. Its upper
passive bound at $\rho$ and the negative-price simplex bound
$d_1(\rho)\le55/619$ when $\delta\le0$ put $\delta$ in a fixed
compact interval depending on $a,b$. At an unresolved table
$(1-H)Q-P>0$ at $r=\rho/2$, so
$$0<7/5-\delta\rho-L\rho^2(3-\rho)/4.$$
This bounds $L$ above. The compact-residual proof applies to every
closed subinterval of the remaining positive $L$ interval away from
zero. It also works uniformly down to $L=0$ (where the constant-sign
result already applies). Indeed the endpoint stationary inequality
gives $\delta<7/5+L(1/2-\rho)$. For all sufficiently small $L$,
$d_1(\rho)$ is bounded below uniformly by a positive constant,
because at $\delta=7/5$ it equals $(7/5)\rho/(1-\rho)$ and decreases
as $\delta$ increases. Thus only the first, positive-$d_1$ branch of
that proof is needed; the small-demand skipping argument was its sole
use of a lower bound on $L$. On the floating first interval $-Q=O(r)$
still holds uniformly. All subsequent positive-$d$ interval estimates
use an upper bound on $|Q|$ only. If there is no upwards $Q=d$ crossing
before $1/2$, the partial interpolation reaches $D^0=6/5$ directly as
proved above.

For downward crossings write $Q(r)=Lr(\rho-r)$, $L>0$.
Only $\rho<1/8$ need be considered. The positive-diagonal return at
$\rho$ rules out arbitrarily negative $\delta$ uniformly on this
compact root interval, and the stationary endpoint gives
$\delta<7/5+\beta_0$ with $\beta_0=-L(1/2-\rho)$. This bounds both
$\delta$ and $L$. The high-positive-$u$ proof in the
[opposite-sign analysis](CODEX_PRICE_SIMPLEX__GLUING_TWO_ORIGINAL_DIAGONAL_IMPULSES.md#the-opposite-sign-change-at-each-fixed-diagonal-shape)
remains uniform down to $L=0$: its divided functions converge with
their one-sided first derivatives uniformly on both compact pieces,
with derivative lower bound $7/5$ at $1/u=0$. The condition
$\delta\le7/5+\beta_0$ is closed there. For each fixed nonzero
$L$, its small-$p$ initial sign and fixed-table tail convergence
remain valid, with no uniform set of horizons required. In both
orientations the sure pair excludes large negative $u$ uniformly.
Finally bounded $L,u,\rho$ bound $v,z$ by the given linear price
identities. This proves the asserted $M(a)$ without deciding the
remaining bounded boxes or the small-root limit.
