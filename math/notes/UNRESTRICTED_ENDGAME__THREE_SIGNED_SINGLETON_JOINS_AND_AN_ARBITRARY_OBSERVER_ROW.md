# Three signed singleton joins and an arbitrary observer row

Let $o$ be a player and $C$ the other three. In each core row $h$
call one of its two core rivals $a$ and the other $f$, so that
$h\mapsto f$ permutes the three players. The names here refer
only to the placement of the joining gains; there is no sign
restriction on the given singleton matrix. Write $d_i(S)$ for the
increment from joining nonempty rival coalition $S$, with the
original signed own singleton subtracted from all receipts of its
recipient. Centering is harmless on the absorbing profiles below.

Suppose each $d_h(af)\ne0$, and put
$e_h=-\operatorname{sgn}d_h(af)$. At least one core row $h_*$
satisfies $e_{h_*}d_{h_*}(oaf)>0$. Assume $d_o(C)<0$. Fix the
core singleton entries, the twelve core higher passive prices, and
all joins except $M_h=d_h(a)$ in each core row. There is a finite
bound $K$ such that every triple
$$
                       e_hM_h\ge K\quad(h\in C)
$$
has an original signed uniform-equilibrium payoff. The three
magnitudes are independent. The core players all mix properly at
the resulting stationary equilibrium, and the observer waits or
mixes properly.

All eight observer monetary coordinates (its own singleton, three
foreign singleton comparisons and four higher passive prices) are
arbitrary **after** $K$ and the three gains. The six observer joins
below the grand may have arbitrary signs and magnitudes if fixed
before $K$. If those six increments are nonpositive, all seven
observer joining magnitudes and all eight monetary coordinates may
be specified after $K$, with the grand increment strictly negative.
This last version allows the whole fifteen-dimensional observer row
in these coordinates subject only to those signs. No restriction
on a signed own level is needed. The other two core grand increments
and all core joins on singleton $o$ and on pairs containing $o$
are unrestricted. The conclusion is an exterior with three large
magnitudes. It does not give every magnitude on any strict word.

## Raw finite-box criterion

For core row $h$ let $x,y,t$ be the odds of $a,f,o$. Its actual
stationary contact, with this row's joining sum in numerator
units, is
$$
 F_h(x,y,t)=M_h x+d_h(f)y+d_h(af)xy
 +t[d_h(o)+d_h(oa)x+d_h(of)y+d_h(oaf)xy]-m_h(x,y,t).
$$
Here $m_h$ is the actual centered passive mean conditional on a
nonempty rival exit. The formula compares Quit with waiting on the
same stationary rivals: if their blank probability is $H_h$, their
conditional passive mean is $m_h$, the Quit payoff minus $m_h$
is $H_h F_h$. Write $F_o=J_o-m_o$ analogously on core odds $z$;
it is independent of the observer's own odds.

The following directly checkable conditions suffice. Find $r,T>0$
such that

1. $e_h F_h(x,r,t)>0$ for $x\ge r$, $0\le t\le T$ in all three rows.
2. For sufficiently large $y$, $e_h F_h(x,y,0)<-1$ uniformly for
   $x\ge r$ in each row.
3. One $e_{h_*}F_{h_*}(x,y,T)>0$ whenever $x,y\ge r$.
4. $F_o(z)<0$ whenever all core odds are at least $r$ and
   $\max z$ is sufficiently large.

To prove the criterion choose $U>2r$ so large that condition 4
holds for $\max z\ge U/2$, and condition 2 holds for $y\ge U/2$.
Choose a continuous $\beta$ equal to zero on $[r,U/2]$ and one at
$U$, ranging in $[0,1]$. Replace each oriented core residual $S_h=e_hF_h$
by
$$
          W_h=S_h-\beta(y)\max(0,1+S_h).
$$
On $y=r$ this is strictly positive; on $y=U$ it is strictly negative.
On $t=0$ the modification vanishes everywhere, including the collar.
Use the continuous Brouwer update that adds $W_h$ to the coordinate
of its designated $f$, projecting to $[r,U]$, and adds $F_o$
to $t$, projecting to $[0,T]$. The bijection $h\mapsto f$ allows this
coordinate assignment. At a fixed point every core coordinate is
interior and all $W_h=0$. There is no top fixed point: at $t=T$
and $\max z\le U/2$ the specified core residual is positive, and
in the outer collar $F_o<0$. If $t=0$, the modifications vanish,
every true core contact holds, and $F_o\le0$ gives the actual payoff
to the waiting observer. If $0<t<T$, then $F_o=0$, so the point
is outside the collar and all contacts are again physical. Every
unilateral deletion leaves proper rival absorption and hence geometric
tails. Terminal Nash implies the signed uniform payoff of that fixed
stationary law.

## Order of the thresholds

Choose $T>0$ so that
$e_{h_*}[d_{h_*}(af)+T d_{h_*}(oaf)]>0$. Increase $r\ge1$ until
$e_h[d_h(f)+d_h(af)x]\le-\alpha x$ for every $x\ge r$ and
all three $h$, for some $\alpha>0$. In row $h_*$ increase $r$ also
so the coefficient of $y$ at $t=T$ in its oriented joining
polynomial is positive for all $x\ge r$. In the observer's joining
polynomial the leading term is $d_o(C)\prod z_i$. After division by
$\prod z_i$ all six remaining terms are uniformly $O(1/r)$ when
$z_i\ge r$. Increase $r$ until the total is bounded by
$d_o(C)/2<0$. If the six lower joins are nonpositive this last
increase is unnecessary and $r$ uses no observer information.

Every $|m_h|$ is bounded by a finite core-only $H$. On $y=r$,
$t\in[0,T]$, every term in $F_h$ other than $M_h x$ is bounded
in absolute value by $B x$ for a common constant from the fixed
inputs. Choose $e_hM_h>B$ with enough margin for $H$ as well.
At $t=T$ in row $h_*$, its positive $y$ coefficient and a further
finite lower bound on $e_{h_*} M_{h_*}$ make the whole residual
positive for all $x,y\ge r$. At $t=0$ the adverse coefficient of
$y$ is at most $-\alpha x$, proving condition 2 once $y$ exceeds
a threshold that can depend on the actual $M_h$. Finally $J_o$
tends to minus infinity uniformly as $\max z\to\infty$, whereas
$m_o$ remains between the supplied observer passive extrema. Thus
the outer cutoff $U$ can be selected after all observer receipts.
This proves the three-independent-gain assertion.

The [W1 pulse construction](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md)
also treats intermediate magnitudes on its cyclic core with
negative double joins. On the present stationary exterior only the
six pairwise lower signs in the observer row need precede the
cutoff in its late-row version; numerical singleton magnitudes do
not enter as long as the twelve entries in core rows have been fixed.

## A whole observer-price and joining-gain plane at fixed finite data

Use the raw cyclic singleton hypotheses of the
[optional three-pulse theorem](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#optional-pulses-at-all-three-phases-including-zero-observer-phase-values),
including $G_{ho}<0$ for all three core players and the strict
favorable versus adverse product condition. In particular every hard
W1 singleton matrix in the stated placement is eligible. In each core
row let $a$ be its adverse donor and $f$ its favorable one. Fix
$d_h(f),d_h(af)<0$ and fix a negative seven-entry observer joining
direction. Choose the nine higher core joins involving $o$ with at
least one strictly positive grand core increment $d_h(oaf)>0$. Fix
all sixteen singleton receipts and fifteen higher passive prices,
leaving only $X=P_o(C)$ free. Write $\eta_h=d_h(o)$. The following
are two orders of choice on these very data.

* A finite $K_*$ can be chosen before the three $\eta_h$ and the
  observer's joining multiplier $L$. Fix **any two** of the three
  gains $M_h=d_h(a)$ at arbitrary finite values at least $K_*$. One
  can fix a positive triple $\eta$, followed by one sufficiently large
  $L$, so that **the other gain has every value in $(0,\infty)$ and
  $X$ has every value in $\mathbb R$ independently**. This is a full
  two-coordinate fiber with the other entries fixed in these price
  and joining coordinates.
* Given $B\ge1$, there are $\eta,L$ fixed once such that **every**
  triple with $\max M_h\le B\min M_h$ pays for every real $X$.
  In particular any fixed positive ray permits every scale and
  all real observer grand prices after the same calibration.

To choose $K_*$ use the three-large theorem with
$0\le\eta_h\le1$. The choice of $T$ only uses the grand and
double-core signs in one row; $r$ can be taken independently of
this compact triple, and the remaining coefficients of the lower
faces are uniformly bounded on it. No observer magnitude enters
$K_*$ because all seven observer joins will be negative. Thus
$K_*$ works throughout this compact range before any pulse tuning.
For the first claim put $U$ equal to the maximum of the two chosen
gains and $K_*$. For the second take $U=BK_*$. If any gain falls
below $K_*$ in the respective domain, all three are in $[0,U]$.

Apply only the bounded-cube part of the optional pulse proof on that
fixed cube, choosing the $\eta_h$ sufficiently small and $L$ large.
Its contacts, Brouwer bound and deadline checks are independent of
$X$: on each optional date only two of the three core players can
quit, and each remaining date is a subdivided solo phase. Even after
an arbitrary unilateral observer replacement no date has three
core quitters. Changes to $P_o(C)$ also change its participating
grand receipt to maintain $d_o(C)$, and both changed receipts are
absent. The three observer pair receipts and its foreign singleton
comparisons can enter a pulse and are fixed before the tuning. The
same signed target and calendar work for all $X$ in this bounded
case. When all three gains exceed or equal $K_*$, the stationary
theorem handles the actual $X$ directly, including its arbitrarily
negative tail. Here the equilibrium and target can depend on $X$.
The old largest-gain stationary test instead compares the observer's
joining sum with its smallest passive receipt, which can depend on
$X$. No such comparison is needed for this two-coordinate fiber.

## All three positive gains and every real observer grand price independently

Here is a stronger exterior on cyclic data. In row $h$ the adverse
and favorable receipts are $-k_h<0,f_h>0$, the observer singleton
receipt is $-g_h<0$, and $d_h(f)=-b_h<0,d_h(af)=-c_h<0$.
The three joins $d_h(oa),d_h(of),d_h(oaf)$ are strictly positive.
Allow $0\le\eta_h=d_h(o)\le1$. For each row require
$$
        \max(0,P_h(oa))^2\le4d_h(oa)\sqrt{k_h g_h}.            \tag{2}
$$
In particular the three prices $P_h(oa)$ may be arbitrary
nonpositive values. All other core passive receipts are arbitrary.
Alternatively, all twelve may be prescribed first and the three
positive $d_h(oa)$ selected to satisfy (2). All data in (2) are
centered. The observer has three strictly negative singleton joins
and its other four joins are nonpositive.

There is $R$ from these core data, before all $\eta_h\in[0,1]$,
such that **whenever even one $M_h\ge R$**, the other two gains
may be any nonnegative values and the entire observer row may be
set after the gains, subject only to the preceding joining signs.
The three core players mix properly at a signed stationary equilibrium.
This assertion does not require a product condition on the six
singleton comparisons.

For the proof choose a common $H\ge1$ bounding all core passive
receipts. Use the notation $F_h(x,y,t)$ above. There is $T\ge1$
such that $F_h(x,y,T)>0$ for every $x,y\ge0$, every row, all gains
$M_h\ge0$ and $0\le\eta_h\le1$. In fact for $x+y$ sufficiently
small the conditional passive mean is strictly negative uniformly
over $t\ge1$: the unnormalized mass with a core rival present is
at most $(1+t)(x+y+xy)$ and the denominator is at least $t$.
Choose $T$ so $T d_h(of)>b_h$ and $T d_h(oaf)>c_h$. The joining
polynomial is then nonnegative. On the complement of this small
neighborhood, increasing $T$ makes its linear terms in $x,y$
dominate $H$. This chooses $T$ before all three $\eta_h$.

Set $D=x+t+xt$. At $y=0$, the part $d_h(oa)xt-m_h(x,0,t)$ is
at least
$$
       \tfrac12 d_h(oa)xt + (k_h x+g_h t)/(2D),\qquad D>0.    \tag{3}
$$
Indeed after multiplication by $D$ the remaining inequality follows
from $(k_h x+g_ht)/2\ge\sqrt{k_hg_h}\sqrt{xt}$,
$D\ge2\sqrt{xt}$ and (2). For $0\le t\le T$ the last term on the
right is at least a common $u>0$, since $D\le(1+T)(x+t)$.
If $x\ge v>0$, allowing small $y$ changes the passive mean by
at most $2Hy(1+1/v)$ by weighting the added rival events.
Thus throughout this range,
$$
 F_h(x,y,t)\ge M_h x+u+\tfrac12d_h(oa)tx
       -[b_h+c_hx+2H(1+1/v)]y.                                 \tag{4}
$$

Select a maximal gain $M=M_i$ and order the core contacts cyclically
as $j,k,i$, so their respective adverse-to-favorable odds coordinates
are $(z,s),(s,x),(x,z)$. We prove that for a small fixed $z_*>0$,
at $z=z_*$ simultaneous true zeros of the first two residuals
necessarily have $F_i(x,z_*,t)>0$ for every $0\le t\le T$
and all sufficiently large $M$, regardless of both other gains.
All constants below may be made uniform over the three cyclic
placements.

First, (4) with input $s\ge1$ gives $x\ge e/(1+s)$ at a zero
of $F_k$ for some $e>0$ independent of $z_*,M$. Choose
$0<\tau<T$ so small that when $0\le z\le1$, $0\le t\le\tau$,
the coefficient of $s$ in $J_j(z,s,t)$ is at most $-b_j/2$.
On a zero with $z=z_*\in(0,1]$ this gives
$$
              s\le C(Mz_*+1)
$$
with a common $C$ independent of $z_*$ and of the gains. This uses
$|m_j|\le H$ and the uniform upper bound on $\eta_j$.
For $s\ge1,t\le\tau$ we have
$Mx\ge eM/[1+C(Mz_*+1)]$. Select $z_*$ so small that its limiting
lower bound $e/(Cz_*)$ exceeds $4(H+1+\max b_i)$.

With $z_*$ fixed, the first contact and (4) imply $s\ge s_0>0$
uniformly for every $t$ and every gain. If $s\le1$, use (4)
again to bound $x$ below by a fixed positive number. For
$t\ge\tau$, $s\ge s_0$ the same lower bound, possibly decreased,
holds for every $s$: the positive term $d_k(oa)\tau s/2$ in (4)
dominates $c_k s x$ for small $x$, while $u$ dominates the other
terms proportional to $x$. Hence in both remaining cases $Mx$
grows without bound as $M\to\infty$. We have proved
$(M-c_i z_*)x-b_i z_*>H$ in every case for all $M\ge R$ with
one finite $R$. This implies $F_i(x,z_*,t)>0$ because all
observer-containing core joins are nonnegative.

For completeness turn this contact test into an actual equilibrium.
After receiving the observer row select $U$ so large that
$F_o<0$ when $\max(z,s,x)\ge U/2$, with no positive lower bound
on either of the other two odds. This follows from its strictly
negative singleton joins and the nonpositive remaining joins.
Also at $t=0$ each $F_h<-1$ whenever its favorable odds exceed
$U/2$, uniformly over all nonnegative adverse odds; increase $U$
after the actual $M_h$ using the coefficients $-b_h,-c_h$.
Use the former collar modifications and the update on
$$
 [z_*,U]\times[\rho_s,U]\times[\rho_x,U]\times[0,T].
$$
Choose $\rho_s>0$ so small that $F_j(z,\rho_s,t)>0$ throughout
$z\in[z_*,U]$ and then $\rho_x>0$ so small that
$F_k(s,\rho_x,t)>0$ throughout $s\in[\rho_s,U]$. These choices
are allowed **after** $U$ and follow from (4) on the finite boxes.
The projected fixed point has $s,x$ strictly interior. The top
and the modified collar are treated just as in the three-large
proof: at $t=0$ no modification changes any residual, and for
$t>0$ the collar is incompatible with the observer update. At
$t=T$ away from the collar even the $j$ contact is impossible.
The two true contacts therefore hold. If $z=z_*$, the just-proved
strict $F_i>0$ rules out a projected fixed point on that face.
The $z=U$ face was inward by the collar modification. Thus all
three real core contacts hold and the observer waits or mixes as
prescribed. The proof and the threshold $R$ are uniform over
$0\le\eta_h\le1$ and use no observer receipts or magnitudes until
the final finite box.

Now also assume the strict cyclic product condition for the
[optional pulses](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#optional-pulses-at-all-three-phases-including-zero-observer-phase-values).
At every eligible matrix, including both hard W1 and W15 in their
stated placements, fix fifteen higher passive prices, all core joins
as above except $\eta_h,M_h$, and a strictly negative observer
joining direction. Choose small positive $\eta_h$, then a large
finite observer multiplier $L$, using only the compact cube
$[0,R]^3$ and these fixed data. On that cube the optional pulses
never expose the observer to three concurrent core rivals. Thus
$X=P_o(C)$ and the accompanying grand participating receipt are
invisible to all its replies, and $X$ need not precede $\eta,L$.
Outside the cube the new largest-gain theorem pays this very
observer row whatever $X$ is. On the one fixed calibration this
proves the full fiber
$$
                (M_1,M_2,M_3,X)\in(0,\infty)^3\times\mathbb R.
$$
There is no scaling or ratio condition among the four coordinates
and none of the remaining inputs is retuned as they vary. The three
pair passive receipts of the observer, in contrast, are included
among the fifteen preassigned prices for the bounded pulse step.

## Three additional free observer prices at the printed W1 and W15 matrices

Compute the observer's centered values $V_h$ at the three solo-phase
starts of the unperturbed proper core tour, using its foreign singleton
receipts. In the preceding bounded pulse construction omit the pulse
at every phase with $V_h>0$, whether or not the associated adverse
gain exceeds its singleton loss. On that phase the perturbed
observer starting value stays strictly positive once $L$ is large.
For the early subdivision the observer's demand at $s=0$ is then zero.
The same steps $d=\xi+\alpha s$ enforce its remaining guards:
$\alpha(La_h-G_{oh})\ge G_{oh}$. The unpaid adverse child can gain
at most $R\xi$ at any one deadline since $R\alpha<k_u$. The late
pieces have the same fixed lower size and pay all roles. The proper
solo probabilities keep the same uniform implicit-function
neighborhood. In the reduced Brouwer cube only the pulses on
nonpositive baseline phases are eligible, and their true Never
values depend only on the observer pair receipts at those pulse
types. One may evaluate all other pair prices at zero to obtain
the uniform constants: changing those prices affects no event even
under an arbitrary observer stopping rule. The endpoint proof works
unchanged if a used-phase observer value is zero. No zero baseline
phase is counted as strictly positive here.

Thus at any eligible raw matrix with $s$ strictly positive baseline
observer phases one can vary $1+s$ observer passive prices over
$\mathbb R^{1+s}$ after the common tuning, independently of all
three core gains. They are the grand price and $P_o(hu)$ for
each omitted positive phase $h$, where $u$ is the preceding
core donor. In the stationary exterior all observer prices were
already arbitrary.

For the printed W1 calibration the roles are $o=0$, cycle $123$;
the half-hazard tour gives $(-3/7,1/7,9/7)$. Only $P_0(13)$
can be used by a pulse. For the printed W15 calibration the roles
are $o=1$, cycle $023$; all three hazards are again $1/2$ and
the observer singleton row on that cycle is $(-1,1,1)$, giving
$(-1/7,5/7,3/7)$. Only $P_1(03)$ can be used by a pulse.
The free prices are therefore $P_0(12),P_0(23),P_0(123)$ on W1
and $P_1(02),P_1(23),P_1(023)$ on W15. The three prices and
three gains fill $(0,\infty)^3\times\mathbb R^3$ on each single
calibration, subject to the displayed fixed core hypotheses (2).
The three strict baseline signs persist in a neighborhood of the
corresponding printed singleton data. At a general hard magnitude
the actual three values must be computed to obtain this count.
The two printed sets of singleton receipts are the first and
fifteenth entries of the
[integer witness list](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).

At every potentially failing numerical W1 or W15 matrix at least
one observer phase is **strictly positive**. To verify this without
a genericity assumption, write $w^h$ for the row vector of the
three first-quitter probabilities starting at phase $h$ on the solo
tour and $p_h$ for its hazard. The recursion
$w^h=p_h e_h+(1-p_h)w^{h+1}$ shows these three vectors form a basis.
For any core vector $x_C$ its coefficients in that basis are
$$
 t_h=x_h/p_h-x_{h-1}(1-p_{h-1})/p_{h-1}
        =(G_C x_C)_u/(f_u p_h),\qquad u=h+1.
$$
In the last identity $h-1$ is the adverse and $h$ the favorable
donor of row $u$; the baseline contact is
$p_{h-1}/(1-p_{h-1})=f_up_h/k_u$. Indices here are cyclic role
indices. In a putative failure a positive inverse column
$x=G^{-1}e_j\gg0$ exists. The strictly hostile observer gives
$(G_Cx_C)_u=-G_{uo}x_o+\mathbf1_{u=j}>0$ in each core row.
It follows that the three $t_h$ are strictly positive and
$$
                 \sum_h t_h V_h=G_{oC}x_C=\mathbf1_{o=j}.
$$
A positive sum forces a positive phase, and a zero sum does as well
unless all $V_h=0$. The latter would force $G_{oC}=0$ since the
$w^h$ are a basis, impossible in these strict classes. Hence **at
least two observer prices**, one pair and the grand, are independently
free with all three positive gains at every still-relevant singleton
magnitude. The free pair can be selected from the given matrix
before the joining data. If the singleton necessity already fails,
every completion instead has the general signed payoff.
