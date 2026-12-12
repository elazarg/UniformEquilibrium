# Four proper actors with twenty-five arbitrary joins and every observer price

In four-player signed quitting games, consider the printed W15 singleton
matrix with $(o,i,j,k)=(3,0,1,2)$. Write passive receipts relative to their
owner's singleton reward. In $(i,j,k)$ order these singleton data are
$$
G_C=\begin{pmatrix}0&-1&-1\\-1&0&1\\2&-1&0\end{pmatrix},
\qquad G_{oC}=(-1,-1,2),\qquad G_{Co}=(2,1,-1).
$$
Write $d_h(S)$ for the original reward increment to $h$ from joining the
nonempty set $S$ of other quitters. Fix
$$
 d_i(j)=-2,\qquad d_k(j)=1,\qquad d_o(j)<-2.
$$
All **twenty-five other joins** are arbitrary finite real numbers, including
their signs. All four own singleton levels and all twelve unmarked higher
passive receipts are independently arbitrary. Mark the three core pair
receipts $P_h(C\setminus h)=Ms_h$ and observer triple receipt $P_o(C)=X$,
where $C=\{i,j,k\}$ and $s^*=(6/5,1/2,1/10)$.

For a closed neighborhood of $s^*$ with nonempty interior, after fixing the
unmarked inputs there is $M_0$ such that **every** $M\ge M_0$, every $s$
in this neighborhood and every $X\in\mathbb R$ have a four-proper stationary
equilibrium with a signed uniform-equilibrium payoff. No rival response or
other condition on the arbitrary joins is needed. The same conclusion holds
on an open neighborhood of the displayed singleton and joining data. In
particular the strict joining signs allow $2^{25}$ labeled words at the
displayed three bits. The statement concerns high core pair prices with the
indicated ratios. A uniform scale cutoff over unbounded unmarked data is
not asserted.

## A compact family of actual core contacts

Write the core odds as $u_i=A/M,u_j=y,u_k=B/M$ and observer odds as
$t=T/M$. For each physical $y>0$ put $r=1/(My)$, so that $1/M=ry$.
In row $h$ the joining numerator is
$J_h=\sum_{S\ne\varnothing}d_h(S)u_S$, with $u_S$ the product of rival
odds (using $t$ for $o$). Put $W_h=\sum_{S\ne\varnothing}u_S$ and
$N_h=\sum_{S\ne\varnothing}P_h(S)u_S$, including singleton terms $G$.
For stationary finite positive odds a proper contact is
$E_h=J_h W_h-N_h=0$. Indeed its two actions have equal payoff at the
passive conditional mean exactly when this equation holds.

Use the three functions $E_i/y,E_k/y,M E_j$. They extend polynomially
in $(r,y,A,B,T)$ across both axes. For the first two, every rival odds
has a factor $y$ after substitution, and the marked terms after division
are exactly $s_iB,s_k A$. In the third, each rival odds has a factor
$ry$, and the marked term after multiplication is $s_j AB$. On the union
of the axes their values at $s^*$ are exactly
$$
 1-2y-(6/5)B+r(B-2T),\qquad
 1+y-A/10-r(2A-T),\qquad
 A-B-T-AB/2.                                                   \tag{1}
$$
In particular no coefficients among the twenty-five free joins or twelve
unmarked higher passive receipts enter either limiting graph.

On $r=0$ take
$$
 B=5(1-2y)/6,\qquad A=10(1+y),\qquad T=A-B-AB/2 .
$$
For $0\le y\le1/2$ one has $A\ge10,T\ge5$ and $B\ge0$.
At $y=1/2$ the derivative of $B$ is $-5/3$ and $A=T=15$. Extend
slightly past $1/2$, keeping the same smooth graph with $B<0$.

On $y=0$ take
$$
 B=(1-2rT)/(6/5-r),\qquad A=(1+rT)/(1/10+2r).
$$
The third contact becomes
$$
 H_r(T)=3/5-3r+(-3/25-2r/5+5r^2)T+r^2T^2=0.
$$
For $0<r<1/10$, $H_r(0)>0$ and $H_r(5)=5r(10r-1)<0$, so the
smaller zero is simple, lies strictly between $0$ and $5$, and yields
$A,B>0$. At $r=0$ the same root is $T=5$, giving the previous axis
point $A=10,B=5/6$. At $r=1/10$ it is again $T=5$ (the other root
is $6$), $A=5,B=0$. Implicit differentiation there gives
$T'=500$ and $B'=-100$. Extend a short distance beyond $1/10$ with
$B<0$. All full Jacobians in $(A,B,T)$ on the resulting compact
union of axis segments are invertible, by the linear eliminations and
the simple scalar zero.

By the implicit-function theorem the joint contact graph extends to
a neighborhood of these segments, continuously differentiably in all
parameters. One can take finitely many overlapping local charts with
solutions restricted to a small tube about the compact graph; uniqueness
on the overlaps gives the joint graph. This applies also to sufficiently
small changes of $G$, $s$, and the displayed joins. For any fixed values
of the arbitrary coefficients the actual curves $ry=1/M$, from $r$ just
above $1/10$ to $y$ just above $1/2$, enter this neighborhood uniformly
as $M\to\infty$. The $C^1$ strict signs at the two transverse zeros and
strict positivity between their neighborhoods give **two physical
endpoints** with $B=0$, $B>0$ between. For example near $r=1/10$
parameterize by $r$, with $dy/dr=-1/(Mr^2)$ tending uniformly to zero.
The other endpoint uses $y$ as parameter and $dr/dy=-1/(My^2)$. The
coordinates $A,T$ stay positive along the entire interval. Both crossings
and their signs hold uniformly on a sufficiently small closed ratio
neighborhood and at every sufficiently large finite $M$.

## The two signed observer guards have opposite signs independently of the price

At both endpoints $B=0$, the exact monomial containing $X$ in $E_o$ is
zero at finite $M$. On the endpoint near $r=1/10,y=0$,
$$
 E_o/y\longrightarrow -G_{oj}-(1/10)G_{oi}\,5=3/2>0 .
$$
Here the observer's joining numerator tends to zero and $W_o/y$
is bounded. At the endpoint near $r=0,y=1/2$, the only rival odds with
nonzero limit is $u_j$, so
$$
 E_o/y\longrightarrow d_o(j)/2-G_{oj}=1+d_o(j)/2<0 .
$$
These are strict conditions on the coordinates that survive the two
limits. Both persist on the stated neighborhoods before $X,M$ are
chosen. Fix any actual $M,s,X$ in the resulting range. By continuity
an observer contact lies strictly between the two endpoints, where all
four probabilities lie in $(0,1)$. Thus every row is indifferent in
the original table. Against any single deviation, the three stationary
rivals induce a strictly positive geometric absorption rate. The terminal
Bellman equalities and the resulting vanishing average preabsorption
error give the signed uniform-equilibrium payoff. The rate may depend on
the individual table and root.

The [other W15 continuation](CONSTRUCTIVE_FIN4__ALL_OBSERVER_TRIPLE_PRICES_ON_A_POSITIVE_DOUBLE_HEXAGON_SECTOR.md)
at slopes $(9/8,1/2,1/4)$ reaches a quiet-observer boundary. The
continuation above meets the quiet-$k$ boundary twice at the original
slopes, paying both tails of $X$ with the same four-proper construction.

## An order test before any of the twenty-eight joining magnitudes

At the printed W15 singleton matrix replace all three displayed joining
conditions with the following inequalities on three entries of the given table:
$$
 d_o(j)<d_i(j)<0,\qquad d_k(j)>d_i(j).
$$
Every magnitude satisfying this order is allowed, including negative or zero
$d_k(j)$. One closed neighborhood of $s^*$ with nonempty interior works
**before any of the twenty-eight joining increments or twelve other prices**.
The cutoff $M_0$ may depend on those inputs. To verify the assertion, put
$L=-d_i(j)$, $f=d_k(j)/L>-1$ and $z=Ly$ on the $r=0$ axis. Here
$$
 B=(1-z)/s_i,\qquad A=(1+fz)/s_k,\qquad T=A(1-s_jB)-B.
$$
On $0\le z<1$ we have $A\ge (1-z)/s_k$ and
$$
 T\ge (1-z)(s_i-s_j-s_k)/(s_i s_k)>0 .
$$
At $z=1$ we have $B=0$, $A=T=(1+f)/s_k>0$ and $B$ crosses with strictly
negative derivative. The far observer sign is $1+d_o(j)/L<0$. On $y=0$
all three joining increments disappear. Restrict the common slope box for
that branch as in (1) and ensure $s_i>s_j+s_k$ throughout. The two
endpoints on each actual table persist as above. The allowed signs in the
three inspected coordinates give another $2^{25}$ strictly signed words by
choosing $d_i(j)<d_k(j)<0$. In total $2^{26}$ strict labeled words admit
this magnitude sector at the printed singleton matrix.

## A criterion for a supplied singleton matrix

The same reduction is finite dimensional for any signed $G$. Let
$p=d_i(j)$, $q=d_k(j)$, $d=d_o(j)$, and form the three polynomials
$$
\begin{aligned}
 F_i&=py-G_{ij}-s_iB-r(G_{ik}B+G_{io}T),\\
 F_k&=qy-G_{kj}-s_kA-r(G_{ki}A+G_{ko}T),\\
 F_j&=-G_{ji}A-G_{jk}B-G_{jo}T-s_jAB .
\end{aligned}
$$
The following interval test suffices for the same conclusion at this
$G,s$. Choose $R,Y>0$. On the segments $(r,0)$, $0\le r\le R$ and
$(0,y)$, $0\le y\le Y$, require continuous solutions of $F=0$ in
$(A,B,T)$ that agree at zero. Require $A,T>0$, $B>0$ except at
$(R,0),(0,Y)$, and $B=0$ at both these endpoints. The determinant of
$D_{(A,B,T)} F$ must stay nonzero on both segments, and the directional
derivative of $B$ toward increasing $r$ or $y$ must be strictly negative
at the corresponding endpoint. Finally require
$$
 (-G_{oj}-R G_{oi}A(R,0))\,(dY-G_{oj})<0.
$$
Under these tests, for the fixed $G,p,q,d$ the three expensive pair prices
in an open cone near $s$ and every $X$ give four proper actors for all
sufficiently large $M$ after the twelve unmarked prices and twenty-five
other joining entries are fixed. The proof uses the two axes to compactify
the very same finite-$M$ path. The exact marked-price cancellation holds
at both physical endpoints independently of every other entry. Both
segments use at most quadratic equations after eliminating $A,B$ or $T$.
For instance, if $G_{io}G_{ji}G_{jo}p\ne0$, set
$$
 c=-G_{ij}/G_{io},\qquad v=-cG_{jo}/G_{ji},\qquad
 A_* = -(G_{kj}+G_{ki}v+G_{ko}c)/s_k.
$$
Necessarily $Y=G_{ij}/p$, $R=v/A_*$ and $A(R,0)=A_*$. Thus the
last sign test involves only $(-G_{oj}-vG_{oi})(dY-G_{oj})$.
On $r=0$ the two first equations give $B=(py-G_{ij})/s_i$ and
$A=(qy-G_{kj})/s_k$ directly. On $y=0$ they are linear equations in
$A,T$ and $B,T$, respectively. Their substitution in $F_j$ gives a
quadratic in $T$ whenever both elimination denominators are nonzero.
