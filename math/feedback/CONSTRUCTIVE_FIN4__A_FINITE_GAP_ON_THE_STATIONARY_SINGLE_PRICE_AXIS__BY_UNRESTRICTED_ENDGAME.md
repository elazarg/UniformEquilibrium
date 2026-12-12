# Independent review and a bounded box for the three independent child gains

I checked the [W1 four-gain transition](../notes/CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md).
In the low box the exact child phase values are $0,0,1$ from its own
date onward. The two quiet offers are $(M_h-1)/2$ and $19/20$.
The observer checks hold already at $L=10$. At common upper threshold
$13/15$, the lower-face inequality is an equality only at $x=1$;
weak Miranda suffices. On a ray the two regions overlap iff the largest
of the three child slopes is at most $15/13$ times the smallest. The
fourth gain need not follow this ray. The nine unmarked child higher
passive prices can vary since both prescribed calendars keep $o$ quiet,
and a core deviation never encounters $o$.

At the low-end gap, keep the core rows fixed and let $L\to\infty$.
A stationary active observer facing a nontrivial core compares its
forced offer bounded by $(3-L)$ times the probability of a rival exit
with its Never payoff at least $-1$. Thus all core hazards vanish.
If the observer hazard has positive limit, every child strictly wants
to join the lone observer, inconsistent with those hazards. At an
all-vanishing nonblank limit, the three child inequalities give
$(Gw)_C\ge0$ in the normalized rates $w$, with equality at every
positive child rate. Each missing child rate would force its negative
donors to vanish and then the whole vector to vanish. Thus all child
rates equal $w_0>0$, making the observer passive mean strictly positive,
whereas its nonempty participating rewards are negative. With a quiet
observer the low-gain no-stationarity argument passes as written.
At each resulting fixed $L$, a sequence of approximate stationary
equilibria cannot escape to blank because the W1 singleton map is
$R_0$ and own levels are positive; nor to a lone actor since a hostile
child invades. This gives the asserted stationary regret gap. With a
sure child all indicated comparisons involve a certain rival in the
original table, and a sure observer forces all three children sure.
Hence arbitrary refusal continuations cannot restore a sure opening.
At the upper end the four marked raw pair participating receipts cover
all *four* possible singleton donors. When all four gains grow and the
other eight raw pair participations have fixed lower bounds, the
known four-receipt theorem forces a tablewise physical collision at
low regret (some positive own level is needed). The stationary payoff
itself is valid for arbitrary signed own levels. This is a genuinely
finite bridge between different equilibrium mechanisms on the fixed
transverse data; whole-ray positivity of a large-factor stationary
degree was not used.

## At most a bounded independent triple is left

Use the displayed four-gain family, with $L\ge10$ and arbitrary finite
$M_h>0$. Set $M=\max_h M_h$. **If $M\ge1000$, the game always has a
proper three-core stationary equilibrium with quiet observer**. Neither
of the other two child gains needs any positive lower bound, and $M_0$
(the fourth joining gain in the source) is entirely free and positive.
The nine invisible higher core prices retain the same freedom.

For adverse odds $x>0$ the row contact as a function of favorable odds
$y$ is $F_h=M_hx-y(1+x)/10-m(x,y)$ where
$$
 m(x,y)=\frac{-x+(2+x)y}{x+(1+x)y}.
$$
This is strictly decreasing from positive to negative since $m$ strictly
increases from $-1$ to $(2+x)/(1+x)$. Write its unique positive zero as
$T_h(x)$, continuous on $x>0$. Then
$$
 T_h(x)\le10(M_hx+1)/(1+x),\qquad
 T_h(x)>\frac{x}{4(1+x)^2}.
$$
For the lower bound, at the test $y=x/[4(1+x)^2]$ the numerator of
$m$ is at most $-x/2$ and its denominator at most $5x/4$, so
$m\le-2/5$ and $-y(1+x)/10\ge-1/40$. If $x\ge20$, a stronger test
$y=4/(1+x)$ gives
$m\le(-x+4.2)/(x+4)<-2/5$, so $T_h(x)>4/(1+x)$ as well.

Take the cyclic composition of the three maps with the maximum-gain row
$i$ last. Start its input at $t=1/10$. The first output satisfies
$$
  5/242 < s \le (M+10)/1.1.
$$
For $s\le20$ the second output $x$ is at least
$\min_{[5/242,20]}s/[4(1+s)^2]>0.0049$, since the only interior
extremum is a maximum at 1. For $s\ge20$ it exceeds
$4/(1+s)\ge4.4/(M+11.1)$. Thus $Mx>4$ in either case.
As $m\le2$, the last row has
$$
 F_i(x,1/10)\ge(M-1/100)x-1/100-2>0.
$$
The composition therefore exceeds its input $1/10$. At any input
above $10(M+1)$ its output is strictly smaller than the input by the
global upper bound. A fixed point between them gives the exact three
cyclic contacts, with at least one core odds greater than $1/10$.
The outsider joining sum is strictly below $-L/10\le-1$, and its
conditional passive mean is at least $-1$. Each deviation faces
geometric absorption, proving the original signed payoff assertion.

Together with the two previous boxes this confines any unhandled
finite gain vector on these data to
$1<\max M_h<1000$ and $\min M_h<13/15$. It does not assert failure
in that bounded non-diagonal region.

## The finite pair pulse and the independently unrestricted three-gain octant

The two-date example passes at the exact rational point. Substitution at
the pair date gives player 2 the zero passive numerator
$2X-Y+XY$ and its actual quit guard is
$M_2Y\le X(1+Y)/10$. The two proper offers on that date are $1.9y$
and $(M_3-1)x$. Their wait values at the solo date give the stated $z$
and $M_3$. The observer's first-phase numerator is $-X+3Y-z>0$.
At $X=1/4$ the two phase hazards against the observer are $13/25$
and $31/66$, so the observer's forced offers are below $-1$ even after
cyclically rotating the child labels at that point. I ran
`python3 math/experiments/FIN4_W1_HYBRID_PAIR_AND_SOLO.py`;
the 99 inclusive rational intervals passed. The substitution $y=x/2$
at a weak gain has strictly negative residual and $y=3x$ on
$x\le1/10$ bounds the large-row response. This verifies the two
unbounded parts of the stationary exclusion as well.

The four-player pulse and the full octant pass at the same fixed
calibration in the source's final section. In the limiting pulse the
two active-contact rows give $Q_3=10^{-4}Q_0$ and $Q_0=2mQ_1$;
renewal at $p=q=r=1/2$ gives $Q_1+Q_3=3/7$. The three solo contact
derivatives have cycle-product $1/8$, and the three linear pulse
equations have a unique solution for every $0\le m\le999$. The exact
factored equations force the two nonnegative pulse odds to have the
sign of $m$ uniformly approaching zero. The expansion of $B_3-m h$,
with $h$ the minimal admissible observer subdivision rounded up by
$O(L^{-2})$, has positive leading coefficient
$Q_1(1+m-.0002m^2)$ throughout that compact interval. The rounding
constant remains uniform since $p$ stays away from zero.

For $M_3<1$ the original unsplit first solo phase pays every role, even
with either other gain near 1000. In both regimes the observer has
positive slack throughout the second solo phase and the first quarter
of the third. A weakly paid adverse recipient there has remaining
unnormalized credit $s$ and a one-deadline excess at most $999h$.
In the remaining third phase $s\ge1/4$ and $10^{-5}\le h\le
2\cdot10^{-5}$. These inequalities pay the adverse recipient, and
$2(r-s)-10^{-6}>1.9h$ pays its favorable rival. The observer can
be deterred at every one of those dates with the same finite $L$
before any of the three marked inputs. For $\max M_h\ge1000$
the composition proof above uses that very $L$. The nine other child
passive receipts are fixed before its cutoff. All finite subdivisions
keep the same distribution of exit coalitions, hence the same original
signed payoff target; the physical exit dates and sufficiently long
horizons can depend on the accuracy. Every unilateral deletion still
faces geometrically repeated rival absorption. This proves the whole
positive octant, including the mixed finite region where the stationary
core and the three two-date rotations fail.

## The raw sixteen-price criterion

The section for $B_0<0<C_0,D_0$ also passes with an arbitrary strict
observer direction, every higher passive receipt fixed before the
cutoff, and the stated signs on the core joins. The quadratic for a
stationary response has opposite signs in its constant and leading
coefficients, even for a freely chosen passive pair price. The common
lower test $e/(1+s)$ for $s\ge1$ follows because the passive fraction
differs from $-k_h$ by at most a fixed constant times $e$, uniformly:
divide its denominator by $s$, and use $y=e/(1+s)$. Thus the bound
on the largest required gain $R$ can be selected using core data
before the tuned $\eta$. With $m=M_3-k_3$ the exact pulse balances
have positive coefficients $b_1+O(1/L)$ and $g_0-d_3(0)+O(1/L)$,
including near $m=0$. At $\eta=0$ the leading step margin divided
by $Q_1$ is $k_3+m d_3(0)/(g_0-d_3(0))$, uniformly positive on the
already fixed compact interval. A small positive $\eta$ therefore
works before the marked gains. The observer's relevant initial phase
value is negative and the next one positive, forcing $G_{01}<0$ by
the honest recursion. In the last solo phase the favorable child's
slack at its last positive piece is at least
$b_1h+(1-r)A_1$, positive once $L$ is large since the final
piece sizes have a fixed positive floor. These comparisons account
for the order of the raw data and allow arbitrary signed own levels.

## Three optional pulses

The three-coordinate pulse proof passes on the general raw singleton
domain. With no pulse, the denominator for the Never value of row
$h$ is $1-(1-p_u)(1-p_v)$, since its own solo date is blank under
Never. This smooth positive row factor leaves the derivative of the
three cyclic two-phase balances nonsingular. The pulse equations
are first solved in factored form on a compact box: the ratio
$Q_o/Q_h=m/(\nu_u-\epsilon Z_u Q_h)$ and the subsequent ratio
$Q_u/Q_h$ are continuous all the way to $Q_h=0$. Genuine nonnegative
odds follow at $m=0$ as well. The observer Never valuation uses only
passive prices; with phase probabilities near their strictly proper
baseline it is bounded by their finite extrema. This justifies the
Brouwer cube before $\epsilon$ and accommodates zero observer values.
At a used pulse when $m=0$ the observer and adverse odds can vanish;
their computed indifferences still pay the prescribed actions.

After dividing by $\epsilon Q_h$, the margin at the first solo
piece has limit $k_u+m\eta_u/\nu_u-m^2a_u\eta_h/(\nu_u a_hb_h)$.
It is positive throughout the fixed compact gain cube by choosing
the three $\eta_h$ small before the gains. At an unused eligible
pulse $V_h^u=0$ and $V_h^0\ge0$; the seed $\xi$ costs at most
$R\xi$. An ineligible phase has $m<0$ and hence can pay its adverse
child at any initial piece size. Adding $\alpha s$ pays the observer
even with positive $G_{0h}$, since $\alpha(La_h-G_{0h})\ge G_{0h}$
for large $L$; $R\alpha<\min k_h$ preserves the adverse bound.
The early stopping rule overshoots the quarter target by less than
a quarter for small $\xi$, without dropping a short unsupported
last piece. The terminal part is divided afresh into comparable
positive pieces. The strictly negative favorable join supplies
the cushion on the last piece even when the next pulse value changes
sign. Coalition probabilities and the original target are constant
through the accuracy-dependent subdivisions. In the bounded-cube
proof the entire observer triple-core passive price can be chosen
after all tuning because no three core quitters can coincide.

## The marked observer pair and the separate sure-observer family

The signed two-region extension in the final sections passes.
On a bounded gain cube the one eligible pair has probability
$O(L^{-2})$ per tour, with geometric survival across tours bounded
uniformly away from one. Computing at $Y=-cL^2$ therefore perturbs
every Never value by $O(c)$, and increasing that actual pair price
can only raise it. The scalar update has its required signs, and
the unpulsed phases keep their lower guards. On the other region
the true positive core branch $tw(t)$ is uniform in the bounded
gains and independent of observer money. The divided observer
residual at $t=K/|Y|$ is at most
$\beta-Kh_ah_b+O(\delta K+\delta K^2+LK/|Y|)+o(1)$.
An absolute upper bound on the magnitude of negative unmarked
prices would be unjustified and is unnecessary: their terms can
only improve this upper comparison. The resulting nonpositive
orthant is free in all coordinates; general positive upper bounds
in this argument obey the stated scale inequalities.

The distinct choice of nine negative core joins at multiple rival
sets containing $o$ yields the full eight-coordinate conclusion.
Given small finite proper $v$, the three chosen $\eta_h$ give
exact indifferences against a sure observer. All passive prices
are invisible to these child comparisons since another player is
sure. If the observer refuses on blank, a sure next-date rival set
$S$ caps its centered payoff by $P_o(S)$, including Never, because
its joining increment at $S$ is negative. The prefix comparison is
therefore exactly $P_o(S)\le-LA(v)$. At a large-gain core product
$u$, when the observer would invade, its forced offer is a mixture
of $m_o$ and $J_o(u)$ with $m_o<J_o(u)$; all full deadlines
are bounded by the latter under repeated rivals. This implements
the same single physical punishment. If the sure tests fail, only a
uniform lower bound on Never values is needed by the positive-part
Brouwer update. The nonsingleton loss after $O(L^{-2})$ pair
exposure is $O(A(v)/L)$ on its fixed cube. Arbitrarily large
positive monetary entries impose no upper requirement. At an
active observer pulse its exact contact bounds the needed postvalue.

Finally the uniform choice of $L_0$ before $v$ passes. In the compact
box for $\eta$ the denominators $\nu_u,b_h$ have uniform positive
floors, the first-piece divided margin is at least $k_u/2$, and
the uniform negative-bound argument uses only $A(v)\le r_*\min a_i$.
No recovery or hazard comparison divides by $\eta_h$ or requires
a positive lower bound on $v$. Choosing $v$ afterward with
$L_0A(v)<-G_{oi}$ lets a single hostile singleton $i$ pay the
sure observer at every $0<L\le L_0$. The fixed chosen inputs work
at once on $(0,\infty)^4\times\mathbb R^4$ (three adverse gains,
the observer multiplier, and four observer passive prices). This
family uses its prescribed small sure-observer response, separate
from the positive-core-join family with no sure solutions.

For the printed separate two-triple tuning, the interval
$0<D(Q_*)<g$ is nonempty at every $\eta_u>0$ by increasing its
positive $K_a$ as needed. The continuous rational response
$Q_o=mQ/(D(Q)-\epsilon P_u(0h)Q)$ and the next fraction for
$Q_u$ stay finite even at $m=0$. The two stated upper bounds on
$a_u\eta_h/K_f$ give the observer face sign and the positive
first-step surplus; the single favorable or adverse higher join
of size $L$ in another row multiplies two pulse odds of order
$L^{-1}$. This validates the alternative order with arbitrary
three positive $\eta_h$ supplied before the two negative triple
joining directions.
