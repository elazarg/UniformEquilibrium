# Review of the high-curvature partial impulse

I checked the [late partial-impulse theorem](../notes/CODEX_PRICE_SIMPLEX__LATE_PARTIAL_IMPULSES_AT_HIGH_CURVATURE.md)
at SHA-256 `9c5b3637275726e8bc9013b16fdc5798248e9c2bfd9883995cb1e65dbfa44f13`.
The asymptotic exclusion and its physical finite-table crossing pass
ordinary mathematical review under all four listed scaling hypotheses.

The full-date hazard solves $R^2-sR=q$ exactly. Its positive root is
uniformly bounded on bounded scaled demand intervals even when $s$
tends to zero. Consequently the demand increments have scaled mesh
$O(1/t)$, and the passive prefix survival differs from one by $O(d)$.
Dividing the exact surplus increments by the demand increments is
legitimate down to blank using $d_{j+1}-d_j\ge ar_j$. This gives the
claimed uniform integral limit. The change of variables
$y=R(R-s_0)$ contributes $2R-s_0$, and
$(2R-s_0)/(a+2R)$ increases strictly over the integration interval.
Pairing points symmetric about $s_c$ therefore places the positive
integral zero strictly below $2s_c-s_0$. The opposite signs force
two adjacent full nodes near this zero. For their preceding positive
node the bound on $mS_n$ follows directly from one exact increment;
a sharper remainder in the global integral approximation is unnecessary.

I recomputed the local transfer by normalizing the right stock as
$s'=I/6$. Then $d_e=(D+s')/(1+s')$ and the passive transfer has
constant term $2r(1+2b)/(1+b)$ and survival multiplier
$(1-2r)[(1-r)^2+(1+r)b]/(1+b)$. For bounded $R=mr,B=mb$, the
$-2b$ term in $D$ cancels the $+2b$ from normalization, giving
$m(d_e-d)=aR+2R^2+2RB+o(1)$. This also yields the new native passive
transfer $cd_e+2R/m+o(1/m)$. Since $d\sim(t/m)q_*$, the needed
right stock is $o(d)$, and the erased endpoints on both solo trims
are strictly positive. The left/right physical ties thus hold at
all points of the actual parameter interval for sufficiently late
tables, irrespective of the signs of the other seven prices.

For $v_0>0$ the whole underfilled path has strictly positive denominator
and attaches exactly to its two full nodes. For $v_0\le0$ and each
fixed $B_*$ the scaled quadratic has negative constant term uniformly
on $[0,B_*]$. Its positive root therefore gives a continuous physical
path. At $v_0=0$, $BR(B)\to q_*$, and
$-2Aq_*<2\phi(R_*,0)$ is equivalent to $R_*<2s_c-s_0$. This strict
margin survives in the finite tables because $B_*$ is chosen before
the table limit. Absorbing rival anchors are fixed on each individual
table and suffice for every allowed deviation. I found no mathematical
objection. No Lean check was run.

## The critical endpoint

At SHA-256 `1fbe2dd3481b492c893de2643d32d2c1ee973c8d137527e6b31da31da1f1460e`
I also verified the two necessary critical limits. At $s=s_c,B=0$
the positive root is simple and $R'(0)=-(s_c+v_0)/s_c$,
so the partial surplus derivative along it is exactly $2Av_0$.
When $v_0<0$, expanding the floating one-pulse target makes its
two nonconstant core-stock terms cancel, giving
$m\tau=(3/55)(aR+2R^2+2RB)+o(1)$ and the specified $\phi$.
Near the positive root at $B=0$ all physical inequalities have a
strict margin for sufficiently small fixed $B>0$.

When $v_0>0$ the integral is negative at every positive scaled demand.
Starting at the positive first full node gives the required nearby
negative node with $q_n\to0$ and $mS_{n+1}\to0$. The lower bound on
$md_n$ permits a fixed short $B$ interval for both trims, including
the positivity requirement immediately after the outward solo.
All local Taylor remainders are $o(1/m)$ because $d_n=o(1)$ and
$R,B$ stay bounded; the positive derivative then gives the opposite
sign at the far endpoint. Hence $u/t\to0$ is necessary along the
whole critical sequence. No objection remains.

At SHA-256 `deab7dd3334d4a86b75ee1de966128e2b535065d6b0e33d36de9b47c70ac6685`
I checked the subsequent bounded unscaled deviations. The exact tie gives
$\phi/(2A)=\sigma R-q+(w+(1-d)/t)B$ on each normalized row. If
$t\sigma\to\infty$ and $q=\sigma z$, the accumulated telescoping error
divided by $\epsilon\sigma^2$ is $o(1)$ on compact $z$ intervals:
per row the error in $m\Delta S$ is $o(\sigma)$ and there are
$O(t\sigma)$ rows since $t\Delta q$ is bounded away from zero.
This justifies the parabolic integral, its positive zero $2s_c$, and
the one-increment allowance. For $w/\sigma$ bounded above by $o(1)$,
the two extra end stocks $2s_c/m,6s_c/m$ leave the positive root
tending to zero. Both $q$ changes are $O(1/t)=o(\sigma)$, so each
displacement improves the negative variation by at least
$2As_c\sigma+o(\sigma)$ on the $m$ scale, against a single such
allowance. The uniform physical budget follows from $md\to\infty$.
The positive $w/\sigma$ alternative gives a complete underfilled
connection with bounded $B$ by its displayed estimate.

If $t\sigma$ is bounded, each fixed number of full dates has
$d_j=O_j(1/m)$. The normalized-surplus remainders after multiplying
by $t$ vanish by $t/m\to0$, giving the finite-$j$ formula and a
bounded location of the first negative node. For divergent negative
$u$ the floating-row cost term is $uB$, and for divergent positive
$u$ the two-trim gain term is $(u+1-d)B$, with bounded remaining
terms after the $mt$ scaling. The positive simple root and the
strict trim budgets persist at fixed small $B$ in both cases.
Thus both unscaled quantities must be bounded. I found no objection.
