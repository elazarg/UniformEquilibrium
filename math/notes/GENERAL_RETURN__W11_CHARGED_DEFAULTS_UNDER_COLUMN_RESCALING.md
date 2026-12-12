# Two charged defaults under arbitrary W11 column rescaling

For every positive diagonal row and column scaling of the printed W11 calibration, every choice of the 44 higher receipts and all signed own levels pass the all-four-finite fourth order test. The same assertion holds for an open set of singleton shapes saturated by both rescalings. This concerns rank four. A uniform payoff would require unbounded ranks.

Use the reversed local labels $(0,1,2,3)=(3,2,1,0)$ in printed order, from the [W11 sign and column conventions](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md). The rows of $G$ are $(0,-a,b,-c),(d,0,e,-f),(-g,h,0,-i),(j,-k,-l,0)$ with all letters positive. At a hard matrix the local inverse column 2 is strictly positive (printed 1), and the local inverse column 1 is strictly negative (printed 2). Set $y=G^{-1}e_2$ and $\alpha=-G^{-1}e_1$. Both are strictly positive.

Write $E=e/f$, $H=i/h$, $J=j/k$, $D=d/f$. There are three physical diffuse defaults. Each uses independent exponential races, with hazards proportional to its listed masses and absent players appended after truncating the finite players. Let $w$ be the normalized singleton average. At every default each present player has $w_i\le0$. Deleting that player's clock leaves an exponential race with constant expected first type having payoff $w_i/(1-x_i)$ for normalized prescribed mass $x_i$. A deterministic deadline interpolates between zero and this nonpositive number, hence the full cap is zero. For an absent player the same comparison interpolates between zero and $w_i$, so its cap is $w_i^+$. Spread the race into finite slots and truncate sufficiently late; at least two positive rivals remain for every single deviator in each default. The tail truncation changes any payoff by a vanishing geometric error and discretization changes any forced-deadline tie probability by a vanishing error. All four clocks can be individually finite before applying the [hidden-date continuation theorem](../revisit/EVERY_FOUR_PLAYER_QUITTING_GAME_PASSES_THE_THIRD_ORDER_TEST.md#filling-a-continuation-without-observing-the-two-hidden-dates). This supplies the native target and all the caps it requires.

* Full support with masses $\alpha$ gives only the charged row 1 with normalized loss $1/\sum\alpha$. Its neutral hostile helper 3 supplies ratio $R_1=f\sum\alpha$.
* On $123$ take masses $(HE,1,E)$. Rows 1 and 2 vanish, and row 3 loses $(l+kHE)/(1+E+HE)$. Row 0 is strictly positive: $y_3/y_2>E$ by row 1 and $y_1/y_2>H y_3/y_2>HE$ by the charged positive row 2. Then $b=a y_1/y_2+c y_3/y_2>aHE+cE$. Either neutral helper gives $R_3=\max(k,l)(1+E+HE)/(l+kHE)$ after choosing the stronger one.
* On $013$ take masses $(1,J,D)$. Rows 1 and 3 vanish, and row 0 loses $B=(aJ+cD)/(1+J+D)$. Row 2 is strictly positive since $y_1/y_0<J$, $y_3/y_0>D$, and $h y_1>g y_0+i y_3$. Both neutral helpers are hostile to one another. At rank $N\ge3$ let $p=1/(N-1)$ and $t=1-p$. On three hidden dates place owner 0 first, the helper with larger $|G_{0j}|$ second and the other helper last. The neutral second helper benefits by displacing the hostile later one, and the last helper breaks even. The charged owner's prescribed payoff minus its better endpoint is $p^2(\max(a,c)+t\min(a,c))-t^3B$. The [several-hidden-owner theorem](../revisit/EVERY_FOUR_PLAYER_QUITTING_GAME_PASSES_THE_THIRD_ORDER_TEST.md#two-additional-tests-at-rank-four-and-above) applies whenever that expression is nonnegative.

Thus rank $N$ passes if either $R_1$ or $R_3$ is at least $L=(N-2)^2$, or if the third bullet passes. At rank four the third condition reads $3\max(a,c)+2\min(a,c)\ge8B$. Each resulting order distribution tests every training date, Late and Never conditional on the observed order. After every single replacement the validation profile still has finite rivals, so a signed row translation adds the same amount to every score. Only the one-stage Nash head of the hidden-date theorem needs the actual higher awards; it exists for every such finite table.

## The exact boundary for the first two tests under arbitrary column scaling

Set $P=f\alpha_3$ and $Q=e j\alpha_0/(l+kHE)>0$. These are unchanged by any positive row and column rescalings: under $G'=A G D'$ one has $\alpha'= (D')^{-1}\alpha/A_{11}$. The two ratios $R_1,R_3$ are invariant under row scalings and common column scaling. Consider column multipliers $v_s>0$ normalized by $v_3=1$, and put $n=\max(kv_1,lv_2)$. At the resulting matrix,
$$
 R_1-P=f(\alpha_0/v_0+\alpha_1/v_1+\alpha_2/v_2)>f j\alpha_0/n,
 \qquad
 R_3=\frac{n(HE/v_1+1/v_2+E)}{l+kHE}\ge1+\frac{En}{l+kHE}.
$$
Here $k\alpha_1+l\alpha_2=j\alpha_0$. Therefore $(R_1-P)(R_3-1)>Q$ at every finite scaling. The infimum of $\max(R_1,R_3)$ over positive rescalings equals the larger root $r$ of $(r-P)(r-1)=Q$. Indeed each lower bound is sharp in the same limit $kv_1=lv_2=n$ and $v_0\to\infty$, and the decreasing expression $P+fj\alpha_0/n$ and increasing expression $1+En/(l+kHE)$ coincide for a unique $n>0$. In particular all finite scalings pass by these two tests whenever $r\ge L$, including equality; if $r<L$, some finite scalings miss both tests. The third default and other order constructions can still pass there.

At the printed calibration in the indicated reversed labels, $(a,b,c,d,e,f,g,h,i,j,k,l)=(1,2,1,1,1,2,1,2,1,3,1,1)$ and $\alpha=(1,7/5,8/5,9/5)$. Thus $P=18/5$, $Q=12/5$, and $(4-P)(4-1)=6/5<Q$. This gives rank four throughout its entire positive row and column rescaling orbit and throughout the open invariant region $r>4$ at hard W11. The remaining orbit shapes for which the first two tests can fail at rank four have $P<4$, $Q<3(4-P)$; individual remaining scalings must also satisfy $R_1,R_3<4$ and the strict opposite third-default inequality. The earlier [comparable-column result](../revisit/COMPARABLE_SINGLETON_ROW_TOTALS_AT_RANK_FOUR.md) already covers the printed calibration and a neighborhood. The present family admits arbitrarily ill-conditioned column scalings. A further [exact order constraint from common cap deadlines](GENERAL_RETURN__CAP_DEADLINES_IN_THE_INTERLACED_ORDER_TEST.md) applies to the unrestricted global minimum, with a different quantifier.

For an explicit hard shape outside the invariant inequality take the four local rows
$$
 (0,-5,12,-7),\ (5,0,8,-13),\ (-7,19,0,-3),\ (18,-10,-8,0).
$$
This matrix passes the exact singleton census predicate `valid_matrix(G,2)` in [the sign checker](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py), including the singleton-path and degree tests. Its negative inverse column gives $\alpha=(772,520,1087,1492)/6840$. Here $P=4849/1710$ and $Q=2509/1385<3(4-P)$. At the finite column scaling $(100,5/2,25/8,1)$, $R_1=668057/171000$ and $R_3=752/277$ are both below four. For the third test $B=15200/1449$, whereas its stronger and weaker helpers have magnitudes $25/2$ and $7$. Hence $3(25/2)+2(7)<8B$ as well. This leaves a strict region missed by the three sufficient default tests. It does not show a rank-four failure.

The specific missed matrix above **does pass rank four** for every higher completion and signed own level. A separate single-observation prior uses the five training dates with owner masks $4,f,f,f,b$ (hexadecimal, bits in reversed local labels). The [seven-word integer certificate](../experiments/GENERAL_RETURN__W11_CHARGED_DEFAULT_ORDER.py) checks each cut of each owner's two lists and enumerates all 256 independent validation draws on each order. The least prescribed-minus-tested margin at the given input is $106767200/(8\cdot256\cdot99999)>0$, among all four owners, five observed deadlines and the shared Never/Late test. No validation date is shared across players or with a training deadline. The strict margins also cover a neighborhood in the singleton magnitudes. The finite-rank problem throughout the rest of the invariant gap remains open.

## Projecting all three default failures

For any fixed hard shape, normalize the column multipliers to $(v_0,y,z,1)$. Put $L_0=l+kHE$, $U=3l+4kHE$, $C=(4-P)/f$. Outside the first two sufficient tests one must have
$$
  f\alpha_1/(4-P)<y<3L_0/(kE),\qquad
  f\alpha_2/(4-P)<z<3L_0/(lE).
$$
Indeed $R_1<4$ forces both lower bounds and $P<4$; in $R_3$, the terms $\max(ky,lz)(HE/y+1/z)$ are at least $l+kHE$, giving both strict upper bounds. Thus after eliminating row scales and common column scale only $v_0$ can tend to infinity in the remaining set at a fixed shape. It is also bounded below by $\alpha_0/C$. In each $(y,z)$ box requiring a sufficiently high $v_0$ is equivalent to lowering $R_1$. The third default becomes harder as $v_0$ grows.

More exactly, some finite scaling misses all three defaults if and only if a positive $y$ satisfies
$$
 y\big[U C-\alpha_2 l E\big]>U\alpha_1+\alpha_2 lHE,
 \qquad y<3L_0/(kE),\qquad
 [3\max(ay,c)+2\min(ay,c)](J/y+D)<8(aJ+cD).
$$
To prove it, send $v_0$ to infinity in the three strict failure inequalities. If they hold in that limit, their strict versions hold for sufficiently large finite $v_0$. Conversely a finite failure yields the strict limiting inequalities by monotonicity. The first asks $\alpha_2/z<C-\alpha_1/y$. Expanding the maximum in $R_3<4$ supplies the strict upper bound $z<U/[l(E+HE/y)]$ and the lower bound $z>ky/(4l+3kHE-kEy)$ with positive denominator. Comparing the first lower bound for $z$ against the upper gives the first displayed inequality. Comparing the second against the upper bound simplifies to $y<3L_0/(kE)$, which also forces that lower-bound denominator positive. The last inequality is exactly the third default at the limit. This gives a one-variable test for whether a shape is settled on its entire scaling orbit by these three defaults. It does not decide the order criterion when they all miss.

## The whole second scaling orbit also passes rank four

For the displayed second hard shape, **every positive row and column rescaling** passes the fourth order test, for all 44 higher receipts, every signed own level, and with all four owners finite. This also holds for all rescalings of every sufficiently nearby hard reference shape. The analytic invariant for the first calibration is strictly violated here.

Keep $v_3=1$ and use the previous $(y,z)=(v_1,v_2)$. A possible failure of $R_1,R_3$ lies strictly inside
$$
       4/5\le y\le 9/2,\qquad 17/10\le z\le11/2 .
$$
The [exact orbit verifier](../experiments/GENERAL_RETURN__W11_SECOND_ORBIT.py) partitions this rectangle by alternating midpoint bisections. The [49 labeled leaves](../experiments/GENERAL_RETURN__W11_SECOND_ORBIT_CERTIFICATES.jsonl) cover its boundary as well. For each leaf $[y_0,y_1]\times[z_0,z_1]$ compute
$$
 w_{\max}=\frac{(4-P)/f-\alpha_1/y_1-\alpha_2/z_1}{\alpha_0}.
$$
A strict negative value proves that $R_1>4$ everywhere. A separate strict lower bound $\max(ky_0,lz_0)(HE/y_1+1/z_1+E)>4L_0$ implies $R_3>4$. In every other leaf, $w_{\max}>0$ and the first test covers $v_0<1/w_{\max}$. The verifier supplies consecutive closed intervals of $v_0$ starting at or below that threshold, ending in a half-line to infinity.

Each interval has a single training observation and a positive integer mixture of complete validation orders obeying the count condition. Their validation dates are all distinct from one another and from the training dates. For each tested player, deadline and fixed prior, conditionally on that training observation the exact assigned-minus-tested payoff is proportional to an affine expression
$$
                C_0v_0+C_1y+C_2z+C_3.
$$
The coefficients combine literal counts of first winners on the prescription and before the deadline after deleting that player, weighted by the reference singleton row. The terminal cut prices both Never and Late, as all three opponent clocks are finite. On a bounded interval the affine expression is strictly positive at all eight vertices. On a half-line it is strictly positive at the four lower vertices and its coefficient $C_0$ is nonnegative. The latter inequality is exact, including the cases where the two first-winner counts coincide. Thus one prior obeys all the observed tests over its entire designated region, for every higher completion. The 59 priors use 523 weighted validation words. The verifier checks all 256 independent choices of labels for each word and 7,584 vertex tests. The flow programs used to propose priors are dispensable for verifying the result.

The outer rectangle bounds and the leaves using just an analytic default have strict margins. On each other leaf the computed initial endpoint and the final lower cutoff can be moved continuously by multiplying all its stored $v_0$ endpoints by the ratio of the new $1/w_{\max}$ to the old one. All finitely many vertex surpluses stay strictly positive under small changes in the reference matrix. Each unbounded-end slope is one fixed count difference times $G_{i0}$, hence keeps its weak sign when the strict singleton signs stay fixed. The all-scales conclusion therefore persists on an open neighborhood in shape space. All 44 higher receipts and the four original singleton levels remain arbitrary independently. The construction supplies no test at arbitrarily high rank throughout these neighborhoods.

At the *first* printed calibration itself $R_1=58/5$, which also passes rank five. The geometric shell of all its row and column scalings proved above uses rank four. At sufficiently high rank, [compulsory validation coincidences](../revisit/COMPARABLE_SINGLETON_ROW_TOTALS_AT_RANK_FOUR.md#what-a-higher-rank-certificate-must-contain-on-the-same-calibrations) at a protected completion rule out any proof using exclusively observations and validation orders of the tie-free kind used in the 49 leaves.
