# A full-support stationary return at every matched W9 observer price

Ordinary mathematics. The two mixed-gain covers (47,531 and 288,539
closed boxes) and the 39,800-box limiting-branch cover have been
independently replayed with verifier SHA-256
`7b082f1ca55c589e3d492b755bbf9a9e4b76284d163b6bdf47f7c82f0a90f4b4`.
The final section also gives a separate analytic W10/W20 result with four
independent row factors. No Lean check.

For the initial stationary price-line result use roles
$0,1$ and $2,3$ before the relabelling into printed W9 word 1639724.
All four singleton mate comparisons are 3 and the crossed comparisons
are $-1$. Use the joining rows of the [sixteen-price table](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md)
with $K=4,\tau=100$, changing the two actual outsider mate gains to $-1$.
These are the rows of the [simultaneous-outsider example](FIN4_POSITIVE_SWITCH__A_VOLUNTEER_PAIR_AND_TWO_SOLO_CONTACTS_AT_EVERY_HARD_W9_MATRIX.md).
Set the centered higher passive receipts to zero apart from the two volunteer
receipts against $23$, both equal to any prescribed real $P$.

**Claim.** Every game on this entire price line admits a full-support
stationary uniform-equilibrium payoff. The volunteers use common odds $x$,
the outsiders common odds $b$. The own singleton levels are arbitrary.

For any row let $B$ be the product of one plus the rival odds, $L$ the
passive receipt sum over nonempty rival sets weighted by their odds monomials,
and $D$ the joining sum with those same weights. Indefinitely waiting has
centered receipt $L/(B-1)$, and quitting immediately has receipt $(L+D)/B$.
Thus the stationary contact is $D(B-1)=L$. If every row satisfies it with
strictly positive finite odds, even an arbitrary unilateral replacement faces
a recurring positive rival hazard. Iteration gives exact terminal indifference
and a geometric finite-horizon error. Each signed own level can be restored.

For either outsider the contact is $f(x,b)=0$, where
$$
 f=(-96x+8x^2-b(1+8x+4x^2))((1+x)^2(1+b)-1)+2x-3b.
$$
Let $h(x)=2+(-96x+8x^2)(2+x)$. On $[0,1/80]$ this is strictly
decreasing, with $h(1/100)>0>h(1/80)$. Its unique root there is denoted
by $x_*$. For $0<x<x_*$, $f(x,0)=xh(x)>0$, $f$ is strictly decreasing
in $b\ge0$ (the joining sum is negative and decreasing), and tends to
$-\infty$. Its unique positive root $b(x)$ varies continuously, tends to
zero at both ends, and $b(x)/x\to2/3$ at zero by the implicit function
theorem ($f_b(0,0)=-3$, $f_x(0,0)=2$).

For either volunteer the joining sum is
$$
 D=4000x+800b-44000xb-4000b^2-4000xb^2.
$$
Its contact asks that $P$ equal the continuous function
$$
  \frac{D((1+x)(1+b)^2-1)-3x+2b}{b^2}.
$$
At the left endpoint the numerator is $(-3+4/3)x+O(x^2)$, giving limit
$-\infty$. At the right it tends to $x_*(4000x_*-3)>0$, giving limit
$+\infty$. The intermediate value theorem proves the claim.

**Additional free inputs.** Each other volunteer higher passive price and
each of its joining increments except the mate gain may also be assigned
arbitrarily, preserving the symmetry under $(01)(23)$ for these rows.
Indeed, at the right endpoint only the mate terms survive. At the left every
higher passive term is quadratic or smaller and the entire product $D(B-1)$
is quadratic or smaller. The outsider curve is unchanged. The volunteer mate
gain can itself be any common $D_0>3/x_*$. These extensions permit departures
from the specified strict word when a free joining sign changes.

The terminal-to-uniform declaration inspected was
`quittingGame_isUniformEquilibriumPayoff_of_terminalNash_exact`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
This note does not instantiate it.

## All sixteen prices and all four row scales at every hard singleton matrix

This is a separate ordinary-mathematics result. Use **any strict hard four-player centered
singleton matrix**, in any labeling. Its blank minimum map must have isolated
zero with nonzero local degree, and each potential sole mover must have a
hostile donor. These properties hold in all 21 hard columns.
Let $g_{jf}=-G_{jf}$ for an outsider $j=2,3$ and volunteer $f=0,1$.
Use the two original joining directions in the introduction of the
[sixteen-price table](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md),
and their transposes under the simultaneous label swap, multiplying each of
the four rows independently by any positive factor. Every higher passive
receipt and every signed own level can be prescribed independently. Then
the original game has a uniform-equilibrium payoff. The two outsiders'
negative mate gains may even be replaced by **any** strictly negative
numbers independently. The conclusion includes the unmodified direction at
$m=3$ throughout the previously remaining interval of scales. Relabeling
gives all six placements of the joining direction separately in every
column, including 1639724. It does not exhaust other directions in a word.

**Sure openings first.** On a sure-$j$ face, choose the proper volunteer
rival equilibrium with volunteer odds $1/10,1/100$ in the role order of
that outsider (interchange for the other outsider). Indeed the volunteer
gains change sign between its positive singleton join against $j$ and its
negative join against its mate and $j$, giving these two reciprocal ratios;
the remaining outsider strictly waits at every product since every gain
against a set containing $j$ is negative. At this rival product the sure
owner's mean increment divided by rival blank probability is
$-\lambda_j\ell$, where $\ell=299/500$ and $\lambda_j$ is its own row
factor. If any nonempty rival coalition $S$ satisfies
$$
 Z_j(S)+\max(0,d_j(S))\le-\lambda_j\ell ,
$$
prescribe exactly $S$ to quit surely one date after a blank. Refusal gives
at most the left side conditional on that blank, and on a nonblank the
acceptance gain averages to the aforementioned increment. Other players
face a sure owner on the first date even if they deviate. All replacements
terminate within two dates. Thus suppose this test fails for both outsiders
and every coalition. For each $j$, this gives
$$
 g_{jf}<\lambda_j\ell,\quad Z_j(01)>-\lambda_j(\ell+2),\quad
 Z_j(fj'),Z_j(01j')>-\lambda_j\ell
$$
where $j'$ is its mate. The last three bounds use negative joins at their
respective coalitions. The singleton test with $S=\{j'\}$ also gives $G_{jj'}>-\lambda_j\ell$,
even for a hostile mate.

**The shell.** Write $x,y$ for volunteer odds, $0\le x,y\le1$,
and take $\max(x,y)=1$. Put $s=x+y$, $t=xy$. For each outsider with finite
mate odds $c$, write $B=(1+x)(1+y)(1+c)$. Its passive and joining sums obey
$$
 L\ge-\lambda_j\ell s-\lambda_j(\ell+2)t+
 c[G_{jj'}-\lambda_j\ell(s+t)],\qquad -D\ge3\lambda_j s .
$$
Indeed its joining sum against volunteers is at most
$\lambda_j(-4s+2t)\le-3\lambda_j s$ since $2t\le s$,
and every additional term involving its mate is negative. Its stationary
wait field $L-D(B-1)$ is strictly positive: use $B-1\ge s+t+2c$,
$s\ge1$, $t\le s$, $G_{jj'}>-\lambda_j\ell$, $3>\ell+2$, and $6>3\ell$. The field stays strictly
positive in its probability normalization at a sure mate because the
limiting joining expectation then averages strictly negative gains.
Consequently in any stationary complementary solution on this shell both
outsiders must wait. These conclusions permit every finite higher price
above the displayed lower bounds, with no upper control.

**A sole volunteer or an interior solution.** If either volunteer $i$ has
$d_i(i')\le G_{ii'}$, its mate $i'$ can act alone at odds one. Every
outsider waits since $g_{jf}<\lambda_j\ell<4\lambda_j$; volunteer $i$
waits by the stated comparison. The signed single-clock completion uses
a hostile donor as in the [signed stationary construction](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md).
Otherwise assume $d_i(i')>G_{ii'}$ for both volunteers.

In probability coordinates $q$ let $F_i=P_i H_i-(1-H_i)J_i$, where
$H_i$ is rival blank probability and $P_i,J_i$ are the unconditional
passive and joining sums (zero for blank). For proper rivals this has the
sign of $L-D(B-1)$, since it equals that quantity times $H_i^2$. Use the
two volunteer fields $\min(q_i,F_i)$ and the two outsider fields
$q_j-\operatorname{clip}_{[0,1]}(q_j-F_j)$. Take the open rectangular
domain with lower ends slightly negative, volunteer upper ends $1/2$
(odds one), and outsider upper ends slightly greater than one. The fields
are defined by their polynomial formulas also outside the physical cube.
At any zero even after the homotopy below the minima enforce nonnegative
volunteer coordinates, and outsider coordinates are physical by projection.

At the $q_0=1/2$ face the outsiders must wait by the shell calculation.
Then $F_1<0$, since its only rival has odds one and $d_1(0)>G_{10}$.
The $q_1=1/2$ face similarly has $F_0<0$. Homotope just $F_0$ linearly
to $-1$ inside its minimum: the same strict face obstructions persist,
and at the end that minimum cannot vanish. Lower faces and the outsider
upper faces have no zeros throughout by the range constraints. Thus the
outer degree is zero. Near blank all coordinates have the usual minimum
map, and $F_i=(Gq)_i+O(\|q\|^2)$. The strict hard minimum map has isolated
blank with nonzero degree (the project hard index is $+1$); see the
[hard singleton reduction](INTEGER_LCP_DEGREE_CRITERION_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
Excision gives a nonblank stationary solution with volunteer probabilities
strictly below $1/2$. At least two active players ensure absorption against
each deletion, giving the signed uniform target by the stationary
comparisons. A single active player uses the signed single-clock completion
cited above. If it is a sure outsider, a blank after its first-date refusal
can be punished by any hostile singleton donor since the outsider's join
against each singleton is negative. This handles the boundary without requiring
indifference of a sure owner.

## Two independently arbitrary volunteer rows above fixed singletons

At any strict hard singleton matrix choose any two volunteers, and prescribe
the outsider joining rows as above. Take scales so large that every outsider
singleton reward is strictly greater than $-\lambda_j\ell$ in centered
units. The shell proof applies verbatim **without the sure-opening step**
whenever the eight higher outsider passive receipts are independently
nonnegative or, more generally, exceed the four displayed coalition floors
in each row. Thus all 22 higher coordinates of the two volunteer rows may
be independently prescribed in the whole real line, after fixing the
outsider joins, and all eight higher outsider passive prices may vary
independently above the floors. No volunteer symmetry or joining sign is
assumed. A mate gain at or below its singleton comparison is covered by
the odds-one solo test, and the complementary case by degree.

Earlier two-row theorems include the
[interior face test](../exports/OPPOSITE_SIGN_CORE_WITH_TWO_UNRESTRICTED_ROWS.md),
the [W9 square](ASTRA_NEUTRAL_DATES__A_STATIONARY_RETURN_OUTSIDE_A_SQUARE_OF_OUTSIDER_HAZARDS.md),
the [compact core surface](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md),
and the [hostile-pair test](GLOBAL_CLASS_RETURN__TWO_FREE_ROWS_AND_BOTH_RECIPROCAL_PRICES.md).
The present test gives explicit shell floors for the published adverse
joining direction, then removes those floors at that direction by covering
all alternative sure-refusal cases for independently specified scales.

The price-line result above gives full support and explicit scalar selection
on a smaller symmetric family; the degree result allows missing owners.

## An open set of joining directions chosen before any singleton rewards

In the same labeled joining word, pick any base direction $e$. For each
outsider $j$ let $u_j,v_j$ be the proper volunteer odds on its sure face,
given by the ratios of each volunteer's positive join against $j$ to the
absolute value of its negative join against its mate and $j$ (the ratio
in each volunteer's row sets its mate's odds). Define
$$
 a_j=\min(-e_j(0),-e_j(1)),\quad h_j=e_j(01),\quad
 L_j=e_j(0)u_j+e_j(1)v_j+h_j u_jv_j,\quad \ell_j=-L_j .
$$
If some $L_j\ge0$, its sure opening works with a hostile donor on refusal
(the outsider's join against any singleton is negative). Otherwise suppose
both rows satisfy
$$
                    a_j-h_j/2>\ell_j+h_j.                 \tag{1}
$$
Then the preceding all-scales, all-prices theorem holds. In the shell proof
replace $3$ by $a_j-h_j/2$, $2$ (the positive pair join) by $h_j$, and
$\ell$ by $\ell_j$. The mate-odds coefficient is strictly positive since
$1+s+t=2s$ on the shell and $a_j-h_j/2>\ell_j$. The same inequality gives
the necessary solo bound. At the published direction $3>299/500+2$
strictly. All inputs of (1) vary continuously inside the sign word,
so the recognized open set is fixed before any singleton magnitudes,
row factors, own levels or passive receipts. The elementary criterion does
not hold identically across the sign word; arbitrarily large positive
outsider pair joins can violate it even when both sure-face means are
negative, by choosing sufficiently small proper sure-face odds.

In fact both this theorem and the exact published-direction theorem hold
for **every** singleton matrix, including ties and singular matrices. On
a strict counterexample, the needed hard properties follow from
`finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff`
(`UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean`)
and `finFourSingletonMatrix_rowColumnSigns_of_noUniform`
(`Research/Quitting/FinFourStrictSingletonReduction.lean`).
They supply precisely the blank index and a negative foreign singleton
in every row. For a tied table perturb the foreign singleton levels
to strictness holding all joining increments, higher passive receipts
and own levels fixed. Terminal tables converge uniformly. Each profile's
expected payoff and each deviator's payoff change by at most the native
sup-norm perturbation, uniformly in the horizon. Uniform targets are
bounded; take a convergent subsequence and transfer its approximate
profiles to the limit table at each requested accuracy. This also makes
the two-arbitrary-row result applicable with all **30 raw receipts** of
the two volunteers unrestricted after fixing outsider rows with strict
singleton and higher passive floors: those floors depend only on the
two outsiders, and can be preserved when perturbing ties.

The remaining whole-word question is whether the two negative proper
sure-face means suffice, without (1), after all unsuccessful sure-refusal
floors are taken into account. The joining ratios cannot be perturbed
away to settle this question.

## Why the symmetric price line changes the two-date schedule

On the modified $K=4,\tau=100$ table of the first section, hold the original
own levels at one. At all sufficiently large common prices $P>0$ there
is no nonblank exact repeated two-date equilibrium with only volunteers
scheduled at the first date and only outsiders at the second, allowing
individual omissions and unequal probabilities. Nevertheless the first
section produces a full-support stationary equilibrium. This exclusion
concerns this schedule only. It complements the ordered-solo exclusion at
$T_k=T_l=0$ in the [two-solo proof](FIN4_POSITIVE_SWITCH__A_VOLUNTEER_PAIR_AND_TWO_SOLO_CONTACTS_AT_EVERY_HARD_W9_MATRIX.md).

No reachable sure date can occur: on a sure volunteer face its gain per
blank is $-179\cdot400$, on a sure outsider face the two pure responses
give a strictly negative gain at zero rival blank and the proper face
gives $-4(299/500)<-1$ per blank. The exact rival-face classification
is in the [sure-face proof](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md).
The modified outsider mate gain is absent on the sure volunteer faces,
and leaves the mate strictly waiting on the sure outsider faces. For a
refuser playing Never after a blank, all centered passive receipts and
the perpetual receipt are at least $-1$ for $P\ge0$ at own levels one.
This strictly defeats any proposed sure opening regardless of continuation.
Starting from the first date of a repeated schedule, every phase up to
the first sure date has positive survival probability.

Write $x,y$ for volunteer odds and $b,c$ for outsider odds.
At least one volunteer must act. If only outsiders act repeatedly, the
volunteers face either one outsider, giving a negative singleton and a
positive join, or two active outsiders whose own stationary comparisons
cannot both hold: each strictly prefers waiting given its positive mate
singleton and negative join. With any volunteer active, both outsiders
must act. Indeed a lone active outsider, facing no mate arrival and a
strictly negative passive numerator $-x-y$ on the volunteer date, cannot
be indifferent to quitting at its own solo date. If neither acts, each
outsider sees strictly negative passive continuation and could take its
own singleton at the blank outsider date.

With both outsiders active their return contacts, as derived in the
two-solo proof for the simultaneous slot, reduce to
$$
 x+y=cW+2c/(1+c)=bW+2b/(1+b),\qquad W=(1+x)(1+y).
$$
Thus $b=c=z$, with $0<z<1$. The volunteers' active contacts, for mate
odds $u$, are
$$
 u(3-4000u)/(1+u)-2(4000u+1)z+(P-4000u)z^2=0.          \tag{2}
$$
If a single volunteer acts then $u=0$ there, giving $z=2/P$. Its
next volunteer-date quit offer is zero, but it needs $800z-4000z^2$
to wait against the outsiders, which is positive when $P>10$.

Suppose both volunteers act along an unbounded sequence $P\to+\infty$.
The second outsider's quit offer at its own date is $2z/(1+z)\le2$.
On the volunteer date its quiet comparison therefore requires
$8xy-16x-80y\le2$ (interchange outsider labels if needed).
Hence $\min(x,y)<13$, since at $x,y\ge13$ the left side is
increasing in both arguments and already exceeds two. Apply (2) at the
smaller mate odds to see $Pz^2$ is bounded, so $z\to0$.
As $(x+y)/W\le3z$ and one volunteer odd is bounded, both volunteer
odds must tend to zero. The outsider contact now yields
$(x+y)/z\to3$. Adding (2) at $u=x,y$ gives
$$
 0=(3+o(1))(x+y)-(4+o(1))z+2Pz^2 .
$$
The right side is strictly positive eventually. This contradiction
proves the exclusion throughout a half-line of finite prices. For signed
own levels other than one the stationary existence assertion of the first
section still applies; the sure-face exclusion here uses the stated level.

## An explicitly bounded two-price remainder for every direction in the word

Fix the 26 base joining magnitudes in this word other than $h_2=e_2(01)>0$ and $h_3=e_3(01)>0$. All bounds below are
chosen now, before the two omitted gains, all four independent row
factors, any singleton matrix, all sixteen higher passive receipts, and
all signed own levels. This is a projection of the entire strict word,
including directions outside (1).

Write $A_{jf}=-e_j(f)>0$, $a_j=\min_f A_{jf}$, with $u_j,v_j$ as
above. Set $S_j=A_{j0}u_j+A_{j1}v_j$ and define
$$
 U_j=S_j/(u_jv_j),\quad R=2+4\max_j S_j/a_j,
 \quad \delta_j=a_j/R.
$$
Write $\alpha,\beta$ for the smaller and larger of
$A_{20}/A_{30},A_{21}/A_{31}$, and put
$$
 B_2=\min(\delta_2,\alpha\delta_3),\qquad
 B_3=\min(\delta_3,\delta_2/\beta).
$$
All four bounds $B_j,U_j$ are positive and finite. A counterexample must
lie strictly inside the clipped rectangle
$$
             B_2<h_2<U_2,\qquad B_3<h_3<U_3,\qquad
             \alpha<h_2/h_3<\beta.                         \tag{2}
$$
Every boundary equality is solved, including $\alpha=\beta$. Relative
row rescaling in a base representation rescales each row's two bounds
and the prescribed gain by the same factor. In particular no upper or
lower restriction on the subsequent four actual row factors is needed.

If $h_j\ge U_j$, then $L_j\ge0$. The three-ratio theorem handles the
closed exterior of the strict wedge by the common minimizer of
$A_{jf}/h_j$ for the two volunteers; see the [sure-volunteer proof](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md#an-all-scale-ratio-test-free-in-every-higher-passive-receipt).
It uses a hostile donor for a sole sure owner, available on the strict
counterexample branch. The limiting argument above applies also here.

It remains to show both $h_j\le\delta_j$ suffice, since in the strict
wedge either $h_j\le B_j$ then implies both smallness inequalities.
Use volunteer odds cap $R$ in both coordinates. If the sure tests have
failed, every passive sum per nonblank mass satisfies
$$
 L/(B-1)>-\lambda_j\ell_j-\lambda_j h_j xy/(B-1)
          \ge-\lambda_j(\ell_j+h_j).
$$
Here $B=(1+x)(1+y)(1+c)$, and the pair $01$ alone has a positive join,
so only its passive-floor term carries the additional $h_j$ loss.
On $\max(x,y)=R$ one has $xy\le R(x+y)/2$, so the negative joining
sum is at least $\lambda_j(a_j-h_jR/2)(x+y)$. This is strictly larger
than $\lambda_j(\ell_j+h_j)$: indeed $a_j-h_jR/2\ge a_j/2$,
$\ell_j\le S_j$, $S_j\le a_j(R-2)/4$ and $h_j\le a_j/R$ with
$R\ge2$. This proves the shell guard for finite mate odds, and a sure
mate still gives strictly negative pointwise joins. A sole volunteer of
odds $R$ meets both outsider guards by $A_{jf}R>\ell_j$. Its mate
either waits, when $R d_i(i')\le G_{ii'}$, or strictly wants to join;
if both possible mates strictly want to join, the two degree face
obstructions apply at probability $R/(1+R)$ exactly as above. This
proves (2) for all the promised data.

The earlier [compact four-scale box](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md#a-compact-remaining-box-for-every-fixed-direction-in-w9)
takes the singleton matrix, the entire joining direction and the sixteen
passive prices first. Here the bounds concern two entries *of the direction*
while the other data may still vary arbitrarily. Neither compactness
argument proves existence throughout the interior of (2).

Only six positive ratios determine the normalized remainder. Four are the
proper volunteer odds $u_2,v_2,u_3,v_3$, using eight volunteer joining
magnitudes only through four ratios. Four other inputs are the two
singleton joining losses in each outsider row. Normalizing $A_{j0}=1$
independently for each outsider leaves only $A_{21}/A_{20}$ and
$A_{31}/A_{30}$. The normalized pair coordinates are then $h_j/A_{j0}$.
The other fourteen of the 26 fixed-sign direction entries are unrestricted
in magnitude even after the rectangle has been chosen.

For comparison, fixing all 26 magnitudes first also gives a qualitative
small-$h_2,h_3$ exit by letting both volunteers quit surely. The outsider
odds are then determined by their mates' ratios of $h_j$ to the magnitude
of the negative grand join. Both outsider odds tend to zero as both gains
vanish, whereupon each sure volunteer strictly prefers its positive
singleton join against its mate. That argument's threshold can depend on
the grand joins and the volunteers' mate gains. Bound (2) is uniform over
those entries and all other omitted magnitudes.

## Stationary refusal and the optimal rectangle for the joining-sum test

Keep the two negative sure-outsider means $-\ell_j$ at base scale, and let
$d_j=\lambda_j e_j$. On refusal of sure $j$ allow any prescribed stationary
rival product with a positive rival hazard. Denote its rival blank mass by
$1/B$, and let $L,D$ be the unnormalized passive and joining sums in
actual units, with finite rival odds. The exact centered cap is
$$
 \max\{w,q\},\qquad w=L/(B-1),\qquad q=(L+D)/B.
$$
An arbitrary deterministic deadline gives a convex combination of $w,q$,
and any private behavioral deviation mixes such deadlines. Since
$q=(1-1/B)w+D/B$, if $F=L-D(B-1)\le0$ then $w\le q\le D$. Thus
$F\le0$ and $D\le-\lambda_j\ell_j$ fund the original sure opening,
including both equalities. The original product on the sure face is
unchanged, so the other players only need their first-date comparisons.
The refuser faces geometric absorption regardless of its deviations during
the punishment. This gives one fixed opening payoff in signed units with
uniform finite-horizon comparison. See the [stationary punishment cap](CODEX_ROOT__FINITE_MENU_PUNISHMENT_COMPLETION.md).
The new use of the cap is that after failure of *all* such funded openings,
every product with $D\le-\lambda_j\ell_j$ has $F>0$.

Put
$$
 X=\max_j\ell_j/A_{j0},\qquad Y=\max_j\ell_j/A_{j1}.
$$
A finite, scale-invariant, price-independent sufficient test for all
singleton matrices, signed levels and row factors is
$$
 A_{j0}X+A_{j1}Y-h_jXY\ge\ell_j\qquad (j=2,3).             \tag{3}
$$
On the two outer edges $x=X$ or $y=Y$ of the volunteer odds rectangle,
the two axis endpoints give the required bound by construction; the shared
corner is (3). The joining sum is affine along each edge, and adding mate
odds only decreases it by strictly negative joins. At zero mate odds these
facts give $D\le-\lambda_j\ell_j$, hence $F>0$ after the refusal
alternative. The same reasoning applies at any finite mate odds, and a
sure mate independently forces strictly positive physical wait field.
On a solo volunteer axis at its cap the two outsiders also strictly wait.
If the volunteer's mate waits there too, use the signed single-clock
completion; otherwise the two strict degree face obstructions apply.
The rectangle stays intact even at equality in (3).

The two inequalities are exact for existence of a rectangle on whose outer
edges *both unscaled negative joining sums* dominate their respective
$\ell_j$, with the mate absent. Any feasible caps must be at least $X,Y$.
If one row fails (3), both partial slopes $A_{j0}-h_jY$ and
$A_{j1}-h_jX$ are negative: a nonnegative slope would give a corner
value at least its opposite axis endpoint. Increasing either cap only
worsens this row. This equivalence concerns this joining-sum test. Actual
wait comparisons can be favorable even at a smaller negative joining sum.

For an interior application, fix the other 26 joining directions at the
published adverse table, with $h_2,h_3$ independent. The closed exterior
of the three-ratio wedge is already solved. Inside it the two canonical
sure-volunteer faces have per-blank gains $1-360/h_2$ and $1-360/h_3$ in
base units. For instance at sure 0, the mate and outsider 2 have odds
$4/h_2$ and 1. The owner's joining sum there is
$10(4/h_2)+1-100(4/h_2)$. Outsider 3 strictly waits against a sure 0
and this product, by $4/h_2<20/h_3$ when outsider 2 waits, and strictly
negative joins when 2 acts. Hence a gain $h_j\ge360$ solves the table
with the usual diffuse blocker after a blank. Assume both $h_j<360$.
Then $\ell_j=3/5-h_j/1000\in(6/25,3/5)$, so $X=\ell_2/4$,
$Y=\ell_3/4$. The two instances of (3) are exactly
$h_j\ell_j\le80$. Each quadratic inequality holds up through $h_j=200$
and again from $400$ onwards. Thus the entire square
$0<h_2,h_3\le200$ and both outer strips $\max(h_2,h_3)\ge360$ are solved
at arbitrary scales, all singleton matrices and all sixteen prices.
Within the open wedge a remaining point must satisfy
$200<\max(h_2,h_3)<360$. The square includes, for example, the
exact diagonal $h_2=h_3=150$ far from the unit-cap small-price test.

The positive result on the square does not depend on the fourteen unused
magnitudes or the common scales: the same four proper odds and four
outsider losses give exactly the same rectangle test. The high-price strip
uses additional volunteer entries. At $h_2=h_3=250$ both canonical sure
volunteer gains are negative, both sure outsider means are negative, and
(3) fails in both rows. This identifies the precise gap between these
mechanisms and is not an exclusion of every equilibrium.

## Four dates in the remaining scale square at pair gains 250

Fix $h_2=h_3=250$ on the published direction, with unmodified outsider
mate gains. Fix the W9 singletons $G_{i,i'}=3$ and all crossed entries
$-1$. Let $K_2,K_3$ be the outsider row factors and let $A_i=10\lambda_i$
be each volunteer's actual mate join. The two prices used are
$T_j=Z_j(01)$. Other higher passive prices are independently arbitrary.

First, outside the **open** square $20/7<K_2,K_3<3$, all prices are
covered. The proper sure-outsider gain per blank is $-(7/20)K_j$, so
$K_j\le20/7$ permits punishment by a hostile singleton. If neither
volunteer solo works then both volunteer mate upper odds $3/A_i$ are
strictly below $p=7/80$: the hostile outsider thresholds on that donor
are at most $1/(4\min K_j)<p$. On the rectangle of these odds the
outsider pair joining sums are nonpositive, since $250p<4+20$.
If some $K_k\ge3$ put it first in the [volunteer pair and two-solo theorem](FIN4_POSITIVE_SWITCH__A_VOLUNTEER_PAIR_AND_TWO_SOLO_CONTACTS_AT_EVERY_HARD_W9_MATRIX.md).
Its final solo cost $K_k$ covers the favorite singleton 3, and the two
volunteer bounds hold since their solo joins are $A_i/10$ and
$(A_i/10)\,3\cdot3\le K_k A_i$. This proves both boundary inclusions.

Within that square there is a new four-date calendar for **independently**
prescribed $T_k,T_l\le1513/70$, with no lower limits. The same proof
gives a larger upper bound using the actual volunteer scales. Again pass
to the case in which both proper solo tests fail, so $A_i>3/p$. Alternate
the volunteer pair, solo $k$, the volunteer pair, solo $l$. Write $x_r,y_r$
for volunteer odds at pair phase $r=1,2$, and $s_1=t,s_2=u$ for the
following solo odds. Subscripts $r$ cycle modulo 2. For each volunteer
$i$ let $z_r$ denote its mate odd and $Q_i(z)=(3+A_i)z/(1+z)$.
Its contacts are
$$
 Q_i(z_{r+1})=A_i z_r(1+s_r)+s_r.                          \tag{4}
$$
Indeed $Q_i$ is its quit offer at a pair and $A_i z_r$ is its required
successor value there. Put $E_{jr}=x_r+y_r-T_j x_ry_r$ and
$W_r=(1+x_r)(1+y_r)$. A pair at which $j$ waits transforms continuation
$v$ to $(-E_{jr}+v)/W_r$. Each active solo requires zero continuation.
The two remaining contacts, with weak tests for possible zero solo odds,
are the vanishing of
$$
 \min(t,3u-(1+u)E_{k2}-E_{k1}/W_1),\qquad
 \min(u,3t-(1+t)E_{l1}-E_{l2}/W_2).                        \tag{5}
$$

**Degree.** For each volunteer use both left-minus-right fields of
(4), indexed by $z_{r+1}$, initially replacing $z_r$ on their right
by $\max(z_r,0)$. The other two outputs are (5). Take a bounded open
box about the nonnegative physical region, with each lower end slightly
negative, each pair of same-mate odds having a common upper cap greater
than $3/A_i$, and large upper solo caps. At zeros (5) forces both solo
odds nonnegative. A negative own output coordinate $z_{r+1}$ gives a
strictly negative field there. At a maximum cap of a given volunteer
odds pair, $Q_i(z_{r+1})\le Q_i(z_r)<A_i z_r$ in the field for which
the capped odd is $z_r$. At either sufficiently large solo cap the
corresponding field in each volunteer pair is negative uniformly. These
boundary exclusions survive homotoping *both* volunteer fields of one
fixed player, linearly, to $-1$; the other player's two fields stay
unchanged. At the end there are no zeros. Hence outer degree is zero.

Near blank one may remove the positive part by a homotopy interpolating
it with identity. At any zero throughout this homotopy, if one mate odd
is negative choose the smallest in its own pair, say $z_{r+1}$. Its
left side is strictly less than $A_i z_{r+1}$, whereas its right side is
at least $A_i z_{r+1}+s_r(1+A_i z_{r+1})\ge A_i z_{r+1}$ in a
sufficiently small neighborhood. Thus all local zeros are physical and
unchanged. In the smooth volunteer equations the linear block has
diagonal $A_i+3$ and off-diagonal $-A_i$ with positive determinant.
After eliminating it, $z_1+z_2=(t+u)/3+O(\|(t,u)\|^2)$ for each
volunteer. Therefore the two reduced minimum fields are a quadratic
perturbation of $\min((t,u),S(t,u))$ where $S$ has both diagonal
entries $-2/3$ and both off-diagonal entries $7/3$. This homogeneous
map has an isolated blank of index $-1$: for the small perturbation
$\min(w,Sw-\epsilon\mathbf1)$ the zero and the two singleton supports
are impossible, and the only full root is positive with negative
Jacobian determinant. Local elimination is legitimate also for the
clipped fields, by first using the four smooth fields as new coordinates
with the solo odds and then setting those four coordinates to zero inside
the last two outputs by homotopy. Quadratic errors are dominated on a
small sphere by the isolated homogeneous minimum map. Thus the original
blank has nonzero degree, and excision gives a second physical zero of
(4) and (5).

**Incentives.** At a physical zero each volunteer mate odd is at most
$3/A_i$ by its largest-odd equation. Let $Q=1+p=87/80$. Equations (4)
also give $z_r\le(1+3/A_i)z_{r+1}\le Qz_{r+1}$ in either direction.
Consequently, when a pair is nonempty, both pair dates are nonempty.
For $T_j\le0$, the positive sums $E_{jr}$ are within a factor $Q^2$
of one another. For $0<T_j\le1513/70$, one has
$$
 E_{jr}\ge (1-T_jp/2)(x_r+y_r),\qquad
 E_{jr}\ge (1-T_jp/2)E_{j,r+1}/Q\ge E_{j,r+1}/20 .
$$
Here $xy/(x+y)\le p/2$ and $(1-(1513/70)p/2)/Q=1/20$.
A nonblank root must have a nonempty pair, since (4) with all volunteer
odds zero forces both solo odds zero. Hence both $E_{jr}$ are positive,
and (5) makes both solos positive: if either solo vanishes, the other
minimum has a strictly negative second argument. In turn (4) forces
every volunteer mate odd to be strictly positive. Thus both contacts in
(5) are equalities. This proof of positivity is specific to this price
region and does not assume an omitted player's true wait values.

For player $k$ the values at the first pair, its own solo, the second
pair and the mate solo are $-E_{k1}/W_1,0,0,E_{k2}$. For $l$ use the
rotated formulas. The pair guards follow from nonpositive joining sums
and nonnegative next solo values. On the mate solo the vulnerable next
value is $-E_{k1}/W_1$. Since
$$
  3u=(1+u)E_{k2}+E_{k1}/W_1
     \ge (1+1/20)E_{k1}/W_1,
$$
the joining loss $K_k u$ covers it at $K_k>20/7$; likewise for $l$.
For a volunteer, (4) yields $s_r\le(3+A_i)Qz_r-A_i z_r$ when
$Q$ here is replaced by its row-specific $1+3/A_i$, so
$s_r\le(6+9/A_i)z_r<7z_r$. Its mate odds $z_r$ therefore fund the
quiet comparison on that solo: $(A_i/10)s_r<Q_i(z_{r+1})$, since
$Q_i(z_{r+1})\ge A_i z_r$. These are all off-slot incentives.
Every unilateral replacement faces strictly positive rival absorption per
period. Exact terminal comparisons and the resulting geometric tail
give a signed fixed uniform payoff.

For actual row scales let $X,Y$ be the upper odds $3/A_i$ of the two
volunteers and $Q'=1+\max(X,Y)$. In the positive-price estimate one can
replace $p/2$ by $XY/(X+Y)$ and $Q$ by $Q'$. Thus all
$T_j\le(1-Q'/20)(1/X+1/Y)$ also work under the same other hypotheses.

## Bounding the two remaining physical prices after normalization

Keep the scale-square hypotheses of the preceding section and assume no
sole volunteer works. Set $A=\max A_i$, $a=\min A_i$, $X=3/A$, $Y=3/a$,
and $P_*=1/X+1/Y=(A+a)/3$. In this paragraph relabel the volunteer odds
so that $x$ is the mate odd in the $A$ row. Let $p'=\max(X,Y)<7/80$.

A sharper four-date condition is that both $T_j/P_*\le 1-p'/19$.
For positive $T_j$ put $H_r=x_ry_r/(x_r+y_r)$. At nonempty pairs
$H_r\le1/P_*$, $H_{r+1}\ge H_r/(1+p')$, and the sums $x_r+y_r$
are within the factor $1+p'$. With $v=T_j H_r$ the contact loss ratio
is bounded by
$$
 \frac{E_{jr}}{E_{j,r+1}}
 \ge\frac{1-v}{1+p'-v}\ge1/20
$$
since $v\le1-p'/19$. For clarity, the first inequality uses
$E_{jr}=(x_r+y_r)(1-v)$ and an upper bound on the other loss.
All previous comparisons then hold. When both prices are large enough
the repeated volunteer pair alone works at its exact stationary odds
$(X,Y)$ in the appropriate label order. For each outsider its criterion
is $T_jxy\ge x+y+D_j(x,y)(x+y+xy)$ at these odds, by its true
stationary wait residual. In particular $T_j\ge P_*$ for both suffices
as both joining sums $D_j$ are nonpositive.

There is also a one-solo solution if **either** $T_k/P_*\ge35$, with the
other price unrestricted. If no pure-coalition refusal already works,
$T_l>-(250+7/20)K_l>-752$. Use the [matched volunteer sweep](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md#four-independently-prescribed-row-factors-at-a-hard-w9-matrix):
for $0\le x\le3/A$, set $B=R_A(x)$ with
$R_A(x)=x(3-Ax)/((1+x)(1+Ax))$. Choose the continuous increasing-branch
solution $y$ of $R_a(y)=B$. It satisfies $y\le x$, $y/x\to1$ at the
origin and $y\ge B/3$.

Take $r=1/(5A)$, so $r<7/1200<1/160$ and $Ar=1/5$.
On $0<x\le r$,
$$
 B/x\ge (14/5)/[(161/160)(6/5)]>23/10.
$$
Therefore $1/r+1/y(r)\le (1+30/23)/r=265A/23<35P_*$.
For $T_k\ge35P_*$, $E_k=x+y-T_kxy$ is positive near zero and is
nonpositive by $x=r$. Choose a positive zero. At this point the pair
and solo $k$ repeated at odds $B$ give both volunteer contacts and the
owner's zero solo continuation. For omitted $l$ one needs
$3B/(1+B)\ge E_l$ to ensure its pair and solo values are both
nonnegative. Indeed $E_l\le 2x+752x^2$; the sufficient inequality
$3R_A(x)/(1+R_A(x))\ge2x+752x^2$ reduces exactly to
$$
 (5A+760)x+752(A+4)x^2\le7 .
$$
At $x\le1/(5A)$, $A>240/7$, the left side is bounded above by
$1+152(7/240)+(752/25)(7/240)(1+28/240)<7$.
Both outsiders' pair-date joining sums are nonpositive on the rectangle
of volunteer odds. On the solo date the omitted outsider's mate join is
negative, and each volunteer's positive solo join $(A_i/10)B$ is covered
by its successor $Q_i(z)\ge A_i z$ because $B\le3z$. The repeating
proper volunteer hazards protect the signed payoff under every unilateral
replacement.

Consequently, after the already solved scale and solo alternatives, a
counterexample at this signed singleton matrix and the two joins 250 must have
$$
 -33<T_j/P_*<35\quad(j=2,3),\qquad
 \max_j T_j/P_*>1-p'/19,\qquad \min_j T_j/P_*<1.           \tag{6}
$$
The lower endpoint follows from $P_*>(2/3)(240/7)=160/7$ and
$T_j>-752$. It improves to $T_j/P_*>-752/P_*$ at the actual scales.
The upper-pair test above cuts out a larger part of the square than
the condition $\min_j T_j/P_*\ge1$ alone. The cap $35$ is uniform as
either volunteer scale diverges. One may keep $3/A, a/A$ in bounded
intervals when charting (6); inclusion of an endpoint of their closure
does not furnish a finite-game strategy there.

On the diagonal $T_2=T_3=T$ the entire price axis is solved. The two
volunteer pair slots can have identical odds $(x,y)$ on the same sweep,
and both solo slots then have odds $B$. Put $E=x+y-Txy$ and
$W=(1+x)(1+y)$. Both equations (5) ask for the same equality
$$
                      3B=(1+B+1/W)E .
$$
Near zero the left side divided by $x$ tends to 9 and the right to 4.
At $x=3/A$ the sweep has $B=y=0$, $E=x>0$, reversing the inequality.
Thus there is an interior root with $B>0$ and necessarily $E>0$.
The pair guards hold on the original rectangle and each vulnerable mate
solo has $E/W=3B/(1+(1+B)W)\le3B/2<K_jB$. All volunteer guards still
use $B\le3z$. This covers arbitrary signed $T$ at the two equal prices
while all fourteen other higher passives remain independently free,
including on the compact middle (6).

## Every physical price at equal volunteer scales and the two joins 250

At the same $G=(+3,-1)$ and $h_2=h_3=250$, let the two volunteer factors
be equal, so $A_0=A_1=A$, with **all other factors, all sixteen higher
passive prices and all signed own levels arbitrary**. This entire family
has a uniform-equilibrium payoff. The overlap calculation below uses a
finite exact closed-box certificate. No Lean instantiation is asserted.

Only $20/7<K_2,K_3<3$, with both proper volunteer solo tests failed,
remains. Then $3/A<7/80$. For each outsider $j$ a stronger sure-refusal
test is available. On a blank after its refusal, prescribe the volunteer
against whom its joining loss is $20K_j$ to be sure, the other volunteer
to quit at odds $2/25$, and the fourth player to wait. The joining mean
vanishes since $-20+250(2/25)=0$. Refusal at that stage gives exactly
$(-1+(2/25)T_j)/(1+2/25)$. Thus in a surviving game
$$
 T_j>25/2-(27/2)(7K_j/20)>-67/40.                         \tag{7}
$$
This improves the price floor in (6) even without equal volunteer scales.

In (4) take identical volunteer odds at each pair visit, $x$ on the first
and $y$ on the second. A nonblank root still exists for **every** $T_k,T_l$:
use just one volunteer block in the degree proof. Each outsider now has
$E_{j1}=2x-T_jx^2$, $E_{j2}=2y-T_jy^2$ and the reduced Schur matrix stays
the same since $E_{j1}+E_{j2}=2(x+y)+O((x+y)^2)$. Thus this symmetric
selection does not require equality of the fourteen unused higher prices.
Both volunteer odds are positive at a nonblank root, since (4) propagates
any zero backwards and would otherwise give blank. Put $Q'=1+3/A<87/80$,
$W_1=(1+x)^2,W_2=(1+y)^2$. As before $1/Q'\le y/x\le Q'$.
Throughout this odds square the actual outsider joining sums satisfy
$$
 D_j(z,z)=K_j(-24z+250z^2)\le -(17/16)K_j(2z).
$$

**Physical comparisons at zero slots.** With both solos zero the increasing
map $Q_i$ and (4) force $x=y=3/A$, and (5) gives $E_j\le0$, so the
volunteers alone work. Suppose just $u=0$, $t>0$; the other case is a
rotation. Delete the all-blank slot. The active outsider has true values
$-E_{k1}/W_1,0,0$ at pair 1, solo $k$ and pair 2. Its contact gives
$E_{k2}=-E_{k1}/W_1$, so $T_k>0$. The only potentially negative
pair successor is $-E_{k1}/W_1\ge-2x$, above $D_k(y,y)$ by the odds
ratio bound. For omitted $l$ let $v_1,v_2$ be its two pair values.
The renewal equations give $W_2v_2=-E_{l2}+v_1$ and
$W_1v_1=-E_{l1}+(3t+v_2)/(1+t)$. The weak l comparison in (5)
therefore gives $v_1\ge0$. Here $y>x$, since subtracting the two
equations (4) gives
$$
 (y-x)\{(3+A)/[(1+x)(1+y)]+A(1+u)\}=(t-u)(1+Ax).
$$
Put $\gamma=y^2/x^2\ge1$; then $E_{l2}=2y(1-y/x)+\gamma E_{l1}
\le\gamma E_{l1}$. Substitution into the weak contact gives
$$
 E_{l2}/W_2\le 3\gamma t/[(1+t)W_2+\gamma]
 \le 3(Q')^2t/[1+(Q')^2]<2t.
$$
Thus $v_2\ge-2t>-K_l t$ and the mate-solo value is nonnegative. Both
pair guards now hold at nonnegative successors. The volunteer guards
use the same odds bound from (4) as before.

**Positive slots.** For $t,u>0$ all on-slot contacts are equalities.
Only a mate-solo comparison can fail. To see the pair guards, put
$\alpha=x^2/y^2$ and $D_0=2x(1-x/y)$. Eliminating the shared price in
$E_{k1}=D_0+\alpha E_{k2}$ gives
$$
 E_{k2}=\frac{3uW_1-D_0}{(1+u)W_1+\alpha},\qquad
 E_{k1}/W_1=\frac{(1+u)D_0+3\alpha u}{(1+u)W_1+\alpha}.
$$
In particular $E_{k2}\ge-2x>D_k(y,y)$, and the other pair successor is
zero. Rotate for $l$. If a mate-solo guard fails, call its owner $k$ so
that $E_{k1}/W_1>K_k u$. The last formula forces $x<y$: when $x\ge y$,
$D_0\le0$ and $3\alpha/(1+\alpha)\le3(Q')^2/(1+(Q')^2)<2$.
The preceding subtraction then forces $t>u$.

Write $a=1/A$, $X=Ax$, $s=(3-X)/(1+x)$, and
$y=vx$ with $v=1+asd$, $0<d<1$. Those bounds follow from (4) and $u>0$.
Here and below $X$ and $a$ are coordinates for this calculation.
Failure of the guard implies
$$
 2(1+u)asd/v >
    [K_k(1+u)W_1-(3-K_k)/v^2]\, u/x
 \ge(19/7)(1+u)\,u/x.
$$
Since $u/x=s(1-d)/(1+Xv)$, we can set $d=1-ar$, with
$0\le r=(14/19)(1+X)w$, $0\le w\le1$. The certificate covers the
entire closed rectangle $0\le a\le7/240$, $0\le X\le3$, $0\le w\le1$.

**Switch to the one-solo calendar.** Define $H=T_k x$, $L=T_l x$,
$U=u/x=asU_0$, $V=t/x=sV_0$. The following formulas are substitutions
in (4) and (5), with positive denominators:
$$
 U_0=r/(1+Xv),\qquad V_0=[d+v(1+x)]/[(1+xv)(1+X)],\qquad
 N=2/W_1+2(1+xU)v-3U,
$$
$$
 H=N/[1/W_1+(1+xU)v^2],\qquad
 L=2-sL_0,\quad L_0=[2avd/W_2+3V_0]/[v^2/W_2+1+xV].
$$
The certificate verifies $N>0$. Choose the one-solo volunteer odds
$z=2/T_k=xb$ so $E_k(z)=0$; the new solo odds are $B_{\rm solo}=R_A(z)$.
Use the identities
$$
 \eta=[2(1+xU)vd+3U_0]/N,\quad b=2/H=1+as\eta,\quad C=1+x-x\eta,
 \quad Z=\frac{bC}{(1+xb)(1+Xb)},\quad B_{\rm solo}=xB,\ B=sZ .
$$
Indeed $3-Xb=sC$. Checking $C>0$ ensures $0<z<3/A$ and a proper solo.
In the new calendar the omitted outsider's actual pair value is
$$
 v_{\rm pair}=\frac{3B_{\rm solo}-(1+B_{\rm solo})E_l(z)}
                        {(1+z)^2(1+B_{\rm solo})-1}.
$$
Its mate-solo guard $v_{\rm pair}\ge-K_l B_{\rm solo}$ makes its value
on that solo nonnegative since $K_l<3$, hence pays its pair guard too.
It suffices to verify, with $K_0=20/7$,
$$
 E_l(z)\le3B_{\rm solo}/(1+B_{\rm solo})+
 K_0 B_{\rm solo}[(1+z)^2-1/(1+B_{\rm solo})].              \tag{8}
$$
Volunteer and active-outsider comparisons are the previously checked
one-solo comparisons. For each unilateral replacement the two recurring
proper volunteers ensure geometric absorption. This funds the same
fixed terminal target at every requested horizon accuracy.

**Exact compact check.** The input bound (7) rules out $L+(67/40)x<0$.
In the other boxes the checker proves $C>0$ and strict positivity of
the right side of (8) minus its left side, divided by $xas$.
For a stable formula put $J=3Z/(1+xB)-b^2L_0$. At $a=0$, with $X,w$
fixed, $b=1$, $Z=1/(1+X)$, $L_0=3/(1+X)$ and $J=0$. The expression
to bound is exactly
$$
 [J(a)-J(0)]/a
   +K_0 Z X[2b+xb^2+B/(1+xB)]+2b\eta.                    \tag{9}
$$
This uses $E_l(z)/x=b^2(H-L)$ and $H=2-2as\eta/b$. Only actual
positive slots require division by $xas$. Formula (9) extends to all
the boundary faces with no numerical division by these three factors.

Run the [closed-box verifier](../experiments/CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP.py)
from the repository root:
`python3 math/experiments/CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP.py`.
It accepts 8,822 closed dyadic boxes at maximum subdivision depth 17.
Each interval endpoint is an integer divided by $2^{70}$, rounded outward
after each product and positive division. For a rational expression $f$
the verifier carries enclosures for $f(a)$, $f(0)$ and its divided
difference at fixed $X,w$. The product slope for $fg$ is
$f[a]g(a)+f(0)g[a]$, and the quotient slope for $f/g$ is
$(f[a]-(f(0)/g(0))g[a])/g(a)$. These identities also give the
continuous extension at $a=0$. Every unresolved box is bisected into
two closed children, and an unresolved depth bound aborts rather than
asserting success. No floating-point proposal, external package or
precomputed accepted list participates in verification.

This exhausts both physical outsider prices, and therefore all sixteen
passives, on the stated equal-volunteer-factor family. The argument for
(8) at equal volunteer factors uses coincident odds of the two volunteers,
which the asymmetric-scale degree construction does not guarantee.

## Independent pair gains above 200 and the full diagonal of base gains

Keep $G=(+3,-1)$, the other 26 published base gains and independent outsider
factors. At equal volunteer factors the conclusion now holds for
**every pair $h_2,h_3\ge200$**, and also on **the entire diagonal
$h_2=h_3>0$**. All sixteen higher passive prices and signed own levels
are free. In fact a gain at least $800/3$ suffices at equal volunteer
factors regardless of the other gain. At arbitrary volunteer factors,
every diagonal point outside $(200,800/3)$ works, and so does
$\min h_j\ge200$, $\max h_j\ge800/3$.

Use the closed exterior of the three-ratio wedge and the canonical sure
volunteer if $\max h_j\ge360$ inside that wedge. The lower square
$\max h_j\le200$ has already been proved at independent factors.
For $h_j<360$, one has $6/25<\ell_j=3/5-h_j/1000<3/5$. After failure
of both pure sure and both single-volunteer tests, each $K_j>1/\ell_j$,
and the two upper volunteer odds satisfy $X<\ell_2/4$, $Y<\ell_3/4$
in the corresponding role order. Indeed the alternative $\ell_{j'}/20$
is smaller even at the two opposite ends of this range. For equal volunteer
scales this gives the common upper odds $3/A<\min_j\ell_j/4$. Hence
$h_j(3/A)<(\max h_j)\ell(\max h_j)/4\le22.5<24$, while for unequal
volunteer scales on the diagonal the same elementary pair guards hold.
When $h_2,h_3\ge200$, even unequal volunteer caps give the nonpositive
pair guard for each outsider, because
$$
 h_j\ell_j\le80+16\ell_j/\ell_{j'}
$$
follows from $\ell_{j'}\le.4$ and $(h_j-40)\ell_j\le78.4$ (maximum
at $h_j=320$). These are exactly the corner bounds for the two bilinear
joining sums. If $\max h_j\ge800/3$, the failed sure test gives $K_j>3$
for that owner (or at equality, still strictly greater), and the existing
two-solo theorem applies for the indicated equal or unequal factor cases.

It remains to justify the equal-volunteer middle square
$200\le h_2,h_3\le800/3$ if both $K_j<3$. The failed sure tests give
$K_j>5/2$, $a=1/A\le1/30$. On the four-date pairs or a calibrated
one-solo pair, $D_j(z,z)=K_jz(-24+h_jz)\le-1.5K_jz$, uniformly stronger
than $-2(1+3/A)z$. This suffices everywhere the preceding proof used its
pair guards. Its omitted-solo estimate still gives $3(1+3/A)^2/
[1+(1+3/A)^2]<2<K_j$. The sure-donor punishment uses the companion
volunteer odds $20/h_j$, so $T_j>h_j/20-(1+h_j/20)K_j\ell_j>-4$.
In the guard-failure parametrization use $K_0=5/2$ instead of $20/7$:
the bound becomes $r\le2(1+X)/(2K_0-3)=1+X$. Everything else in
(7)–(9) uses only the lower price bound and $K_0$. Running the same
[verifier](../experiments/CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP.py)
with `--general-pair-joins` verifies 38,983 closed boxes to maximum depth
23 using these three enlarged input bounds. These proofs do not settle
every two-gain choice at unequal volunteer factors.

## The mixed pair-gain region with equal volunteer factors

The two verified mixed-gain cases complete the proof for
**all** positive $h_2,h_3$ at the fixed calibration of the previous section.
The additional calendar has one solo and two consecutive volunteer-pair
visits. It pays some comparisons where collapsing the two pair visits
into a single visit at the same physical table fails.

It suffices to handle $h_{\min}<200<h_{\max}<800/3$ in the strict
three-ratio wedge. Thus $h_{\min}>40$. The proper sure-outsider test
still gives $K_j>1/\ell_j>25/14$, and the owner of $h_{\max}$ has
$K_j>5/2$. Both unsuccessful volunteer solo tests give
$3/A<\min\ell_j/4<1/10$ and $h_j(3/A)<22.5$. If either $K_j\ge3$
the earlier two-solo construction applies. Otherwise both factors are
strictly below 3. The single-date punishment with a sure adverse
volunteer and its companion at odds $20/h_j$ ensures
$$
 T_j>h_j/20-(1+h_j/20)3\ell_j
     =.00015h_j^2-.037h_j-1.8>-41/10 .
$$
Every equal volunteer odds $z\le3/A$ gives $D_j(z,z)\le-1.5K_j z$.
This is strictly below $-2(1+3/A)z$. The omitted-slot and nonfailing
active-slot comparisons of the preceding degree proof remain valid:
in particular $3(1.1)^2/(1+(1.1)^2)=363/221<25/14$, including the
weak contact for a missing solo. No assumption $K_j\ge2$ is needed.

Keep the notation for a failed mate-solo guard of $k$ and write
$k_0,l_0$ for chosen respective lower bounds on $K_k,K_l$. Use either
$(k_0,l_0)=(25/14,5/2)$ or $(5/2,25/14)$ according as the larger
pair gain belongs to $l$ or $k$. The actual failure gives
$r\le2(1+X)/(2k_0-3)$ and, without any division by a possibly zero
parameter on the extended chart,
$$
  2(1+xU)d/v-
    [k_0(1+xU)W_1-(3-k_0)/v^2]U_0\ge0.
$$
First try the preceding one-solo test with cost floor $l_0$. If it
does not certify the completion, retain two distinct pairs.

Let $c=1+3a$. Repeat pair 1 at odds $z_1$, solo $k$ at odds $t'$,
then pair 2 at odds $z_2$. The pair odds are shared by the volunteers.
The last pair goes directly to the first. The volunteer contacts give
$z_2=c z_1/(1+z_1)$ and
$$
 t'=\frac{z_1(1+c)(3-Az_1)}
             {(1+(1+c)z_1)(1+Az_1)} .
$$
The active outsider needs
$E_k(z_1)/(1+z_1)^2+E_k(z_2)=0$, $E_j(z)=2z-T_jz^2$. Substituting
the relation between $z_1,z_2$ gives the explicit price match
$z_1=2(1+c)/[(1+c^2)T_k-2c]$.

For the exact check let $z_i=xb_i$, $b_i=1+as\eta_i$, and use
the preceding one-pair chart's $b,\eta$. Direct substitution gives
$$
 \eta_1=\frac{-c(1+x)+\eta(1+c+cx)}{1+c^2-cxb},\quad
 C_1=1+x-x\eta_1,\quad
 \eta_2=\eta_1+b_1C_1/(1+xb_1),
$$
$$
 Z_2=\frac{b_1(1+c)C_1}{(1+(1+c)xb_1)(1+Xb_1)},\quad
 B_2=sZ_2,\quad t'=xB_2,\quad \omega_i=(1+xb_i)^2 .
$$
Since $3-Xb_1=sC_1$, $C_1>0$ ensures both positive volunteer odds
are below $3/A$ (the map $z\mapsto cz/(1+z)$ preserves that interval).
Both positive volunteers can wait on the solo, as $t'\le3(1+c)z_1<10z_1$
and their next pair's offer is at least $Az_1$ by contact. On pair 1
outsider $k$ sees its own zero solo successor. On pair 2 its successor
is $-E_k(z_1)/\omega_1\ge-2z_1>D_k(z_2,z_2)$ since $T_k>0$ and
$z_2\ge z_1$.

Set $g_i=b_i^2 L_0-2ab_i\eta_i$, so $E_l(z_i)=xs g_i$. At the two
pair visits the omitted outsider's actual values $v_i$ satisfy
$$
 \omega_2v_2=v_1-E_l(z_2),\qquad
 \omega_1v_1=(3t'+v_2)/(1+t')-E_l(z_1).
$$
Its solo guard $v_2\ge-K_l t'$ holds if
$$
 E_l(z_1)+\omega_1 E_l(z_2)
   <3t'/(1+t')+l_0t'[\omega_1\omega_2-1/(1+t')].
$$
The value at the solo is then nonnegative. The remaining pair-2 wait
guard $v_1\ge D_l(z_2,z_2)$ follows if
$$
 s g_2+K_l[(24-h_l z_2)b_2-B_2\omega_2]>0 .
$$
For this last term the verifier uses $K_l\in[l_0,3]$ and the lower
bound $24-h_l z_2\ge\max(3/2,24-(800/3)z_2)$. Every proof branch
therefore uses the actual continuation values, and recurring proper
volunteers give the geometric signed endpoint.

For the solo guard its right-minus-left difference divided by $xas$ is
the divided difference in $a$ of $3Z_2/(1+xB_2)-g_1-\omega_1g_2$, plus
$$
 l_0 Z_2 X\{2b_1+xb_1^2+\omega_1(2b_2+xb_2^2)+ B_2/(1+xB_2)\}.
$$
The unperturbed difference at $a=0$ is zero since $Z_2=2/(1+X)$ and
both $g_i=3/(1+X)$. With `--whole-pair-plane` the same verifier covers
the closed domain twice, once with each pair $(k_0,l_0)$. The weak-first
orientation closes on 47,531 boxes to depth 25, and the strong-first
orientation on 288,539 boxes to depth 26. The verifier may
exclude a strict violation of the necessary guard-failure or price
conditions. Otherwise it proves the one-pair inequality or the full
two-pair inequalities just given. This disjunction uses no approximating
equilibrium at a parameter boundary.

The switch matters already at $h_k=43,h_l=208$, $K_k=1796/1000$,
$K_l=2552/1000$, $A=300$. Put $X=7/5$, $d=39/40$ and define
the two prices by the two four-date contacts at the resulting $x,y$.
Rational substitution gives $422<T_k<423$, $7<T_l<8$ and
$E_{k1}/W_1-K_ku>1/20000000$. At $z=2/T_k$, the one-pair
right side of (8) using the actual $K_l$ is smaller than its left
side by more than $1/100000$. Nor does the pair-only criterion hold
for $l$, which requires $T_l>87$ at the stationary volunteer odds.
These failures concern these contacts and these alternative schedules,
not all equilibria of the table.

## An unequal-volunteer neighborhood uniformly over both observer prices

Return to $h_2=h_3=250$ and $G=(+3,-1)$. For every finite $M$ there is
an $\epsilon_M>0$ such that $\max(A_0,A_1)\le M$ and
$|A_0-A_1|<\epsilon_M$ suffice for every pair of positive outsider
factors, all sixteen physical prices and all signed own levels.
This gives a neighborhood of each bounded segment of the diagonal, with
no symmetry of the prescribed hazards assumed. Its width is existential.
The argument below does not give one width for unbounded $M$.

Suppose instead a sequence of failures has $A_0,A_1$ converging to the
same finite number $A$. The compact-remainder and prior sure/solo
alternatives ensure $A\ge240/7$, both outsider factors have limits in
$[20/7,3]$ and both used prices have finite limits, satisfying the weak
form of (7). No bounds on the fourteen other prices are needed, since
they do not enter any of the following comparisons. For each table use
the nonblank contacts from the degree construction with *both* distinct
volunteer blocks. Their volunteer and solo odds are uniformly bounded by
(4). A convergent subsequence cannot limit to blank: if it did, divide
by the maximum odds. The linearized volunteer relations and the two
homogeneous outsider minimum relations are those of the blank-index
calculation, with the limiting finite $A$. They have no nonzero
homogeneous solution, whereas at least one normalized coordinate is one.

If all solos vanish at the limit, the positive volunteer blocks have
both odds $3/A$. A zero block beside a positive one would violate (5).
Both outsider losses at the limiting whole pair are nonpositive, so
the nonblank pair-only solution has strict outsider comparisons since
$D_j<0$. Its explicit upper volunteer odds $3/A_i$ vary continuously on
the original sequence, giving physical solutions there.

For positive slots allow different volunteer odds $x,z$ on pair 1 and
$y,b$ on pair 2. Denote the sums by $s_1,s_2$ and products by $p_1,p_2$.
Equations (4) imply both volunteers' odds are positive and each changes
in the direction of $t-u$ from phase 1 to phase 2, by the subtraction
used above. Their phase ratios are bounded by $1+7/80$. With
$\alpha=p_1/p_2$ replace $2x(1-x/y)$ in the active outsider
calculation by $D_0=s_1-\alpha s_2\le s_1$. The lower bound
$E_{k2}\ge-s_1$ suffices for the pair guard, since on the full odds
square $D_j\le -(17/16)K_j s_r$ by bilinear interpolation. The
volunteer quiet bounds hold separately in their individual rows. When
$u=0<t$, rotate if necessary and use exactly the omitted-slot renewal
proof, now with $\gamma=p_2/p_1$, $s_2-\gamma s_1\le0$ and
$\gamma\le(1+7/80)^2$. It gives strict actual quiet margins at every
omitted-player comparison: its $v_1\ge0$, $v_2\ge-2t>-K_l t$, and
the pair joins are strictly negative. The active outsider likewise has
strict pair guards.

The physical solution in this last boundary case persists under small
changes in the used prices and volunteer factors, as follows. For
arbitrary $A_i$ let $c_i=1+3/A_i$. If a mate has successive odds
$x_i,y_i$, the blank second solo forces $y_i=c_i x_i/(1+x_i)$.
Eliminating the nonblank solo from the two volunteer contacts gives
its odds $R_{\widehat A_i}(w_i)$ with
$w_i=(1+c_i)x_i$, $\widehat A_i=A_i/(1+c_i)$. The active outsider's
two-pair zero-loss equation reduces to
$$
  1/w_0+1/w_1=
  \frac{(1+c_0c_1)T_k-c_0-c_1}{(1+c_0)(1+c_1)}
  =\widehat T.
$$
This follows on multiplying $E_{k2}+E_{k1}/W_1=0$ by $W_1$ and using
$W_1y_0y_1=c_0c_1x_0x_1$. These are the ordinary one-pair volunteer
equations with transformed gains and price. A similar persistence
argument applies to the untransformed one-pair solutions below.

Specifically put $r=1/w_0$, $r'=\widehat T-r$. At equal transformed
gains $D$, their one-solo contact difference, with a strictly positive
common denominator removed, is
$$
       (r-r')[D(r+r')+D(D+4)-3rr'].
$$
At unequal $r,r'$ the quadratic factor has simple root (the sum is
fixed); at $r=r'$ the root is simple or triple. Thus at every proper
root there are arbitrarily close admissible values of $r$ giving strict
opposite signs. Those signs persist when the original two gains and price
are perturbed, so the intermediate value theorem supplies a nearby proper
root and all the strict quiet margins persist. This proves persistence
without assuming differentiability of an equilibrium selection.
It also applies directly to any strict one-pair switch, putting
$\widehat T=T_k$ and $\widehat A_i=A_i$.

We may therefore suppose both solos have positive limiting odds. If
each original root is unusable, some mate-solo guard fails, say $k$'s
on a subsequence. No other guard can have failed by the preceding bounds.
It gives $E_{k1}/W_1\ge K_k u$ at the limit. As the formula with
$D_0=s_1-(p_1/p_2)s_2$ shows, $t\le u$ would imply $D_0\le0$ and
$E_{k1}/W_1\le 3(1+7/80)^2u/[1+(1+7/80)^2]<K_ku$. Hence $t>u$.

If the two limiting volunteer odds agree at the first pair, (4) forces
them to agree at the second as well, so the equal-volunteer verifier
applies to the limiting root, including a weak mate-guard failure.
It produces a proper one-pair switch with strict omitted guard and
strict pair/volunteer quiet comparisons. The preceding sign bracket
transfers this switch to the allegedly failing sequence.

It remains to check the distinct limiting volunteer responses at equal
$A$. Select the smaller first-pair odd $x$, with second-pair odd $y$ and
$a,X,d,U,V$ as in the certificate; here $0\le d\le1$ is used directly.
Let $aZ$ be the larger first-pair odd and $aP$ its second-pair odd.
Each first-pair odd solves the same quadratic obtained by eliminating its
second odd from (4). Its root product is
$$
 \frac{u(A+3-t)+A(1+u)t}{A(1+t)[2A+3+(A-1)u]} .
$$
Dividing by $ax$ to recover $Z$ and using (4) again gives
$$
 Z=\frac{U(1+3a-at)+(1+u)V}{(1+t)[2+3a+(1-a)u]},\qquad
 P=\frac{(1+3a)Z/(1+aZ)-u}{1+u}.
$$
Take $X\le Z\le3$, $Z\le P\le3$, $Y=Xv$. Compute $H=aT_k$ and
$L=aT_l$ directly from the two outsider contacts, dividing all odds by
$a$: the numerator of $H$ is $(X+Z)/W_1+(1+u)(Y+P)-3XU$ and the
denominator $XZ/W_1+(1+u)YP$. Rotate the phases and the slots for $L$.
The switch disjunction checked on $[0,7/240]\times[0,3]\times[0,1]$ for
$(a,X,d)$ is as follows. Either $H,L>2/3$ and the stationary volunteer
pair is strictly protected; or $L<-(67/40)a$, which is excluded; or the
$k$ mate guard holds strictly at cost $20/7$, which is also excluded;
or the symmetric one-pair switch has a strict positive solo odds and a
strict omitted-guard surplus in (8), at cost $20/7$. For the last test
its normalized volunteer odds are $R=2/H$ and normalized solo odds
$B=R(3-R)/[(1+aR)(1+R)]$. The physical surplus divided by $a$ is
$$
 3B/(1+aB)+(20/7)B[(1+aR)^2-1/(1+aB)]-(2R-LR^2).
$$
The verifier's `--unequal-limit` command accepts this disjunction on
39,800 closed boxes, maximum depth 21. It uses the same rational interval
arithmetic and exact subdivision as the other modes. Positive denominators
are checked before division; the two price-above-$2/3$ comparisons and
the price-floor comparison are performed first after multiplication by
the nonnegative denominators, which are strictly positive at physical
roots. Every surviving solution now transfers by a strict same-table
pair guard or the sign bracket already proved. This rules out the
postulated sequence and proves the stated neighborhood.

## Uniform variation of the remaining joining directions

The full-plane conclusion of the two strict mixed-chart covers holds on an open neighborhood of the other joining directions,
chosen before the two positive gains, the row scales or any passive prices.
Use the calibrated singleton comparisons throughout. Normalize each
volunteer's mate gain to 10 and each outsider's mate loss to 1 in the
direction, and impose equality only on the two **actual** volunteer mate
gains. After choosing that neighborhood and before assigning any row factors,
the four volunteer joins with both outsiders present and six
nonsingleton outsider joins containing the outsider's mate may take any
magnitudes of their prescribed signs. They enter the sure-opening and shell
arguments only through those signs. The other normalized entries are taken
in one common neighborhood of the published values.

For a contradiction take directions tending to the published ones with
failing tables. Use the actual pure-outsider rival odds and losses in the
rectangle test above. Those odds converge to their positive published
values, so failure of the sure-outsider test bounds both positive gains.
Pass to a convergent subsequence of gains. Inside the strict three-ratio
wedge the two canonical minimizing outsiders are distinct, as the two
singleton-loss ratios tend to 1/5 and 5. Their sure-volunteer comparisons
are continuous at every positive limiting gain, including a wedge boundary
approached from its interior. The published value is positive for a gain
above 360. Hence the limiting maximum is at most 360. The costs
$\ell_j=.6-.001h_j+o(1)$ stay uniformly positive. If the limiting maximum
is below 200 the optimal rectangle works: its true axis caps enforce the
axis inequalities by construction and the two remaining corner inequalities
at the limit have strict slack $80-h_j\ell_j>0$. These arguments also
apply when both gains tend to zero using the rectangle alone.

The crossed-singleton sure refusal now gives $K_j>1/\ell_j$ and the solo
tests give $p=3/A\le\min_j\ell_j/4+o(1)$, since the two loss ratios
remain near 5 and the ratio of the costs is bounded strictly below 5.
Consequently $h_jp\le22.5+o(1)$. At the equal-odds visits the true pair
loss per odd is at least $K_j(1.5-o(1))$. For the older unequal-odds
two-solo test the same strict negativity on the entire square follows
by bilinear interpolation from the axes and the shared corner. Its
volunteer quiet comparisons retain strict slack since the crossed joins
divided by $A$ tend to $1/10$. Thus either outsider factor at least
3 gives the older solution. Otherwise both factors are below 3, the
limiting maximum gain lies in $[200,800/3]$, and the limiting minimum
is at least 40 by the wedge. The larger-gain owner's factor has lower
limit at least $5/2$, the other's at least $25/14$. In particular
$p\le .1+o(1)$. The sure-refusal price bound above uses the actual adverse
singleton loss in place of 20, so its lower limit is at least $-4.1$.

The four-date contact equations and both switch equations depend only on
the calibrated singletons, $A$, and the two prices. They are unchanged.
The physical estimates independent of contacts retain slack: for example
$3(1+p)^2/(1+(1+p)^2)$ is bounded strictly below $25/14$ and the
volunteer crossed joins divided by $A$ are below $1/7$. A failing
four-date root must therefore have a weakly failed mate guard on the
expensive visit. Fix the label and orientation along a subsequence. Its
normalized variables converge along a further subsequence to the closed
mixed chart, since $r/(1+X)\le2/(2K_k-3)$. All chart rejection tests and
switch tests use strict signs, including at $a=0$ or $X=3$. The actual
perturbed lower bounds can be used in the same continuous normalized
scores: $K_l$ multiplies a bounded divided difference in the omitted
solo guard, and the final pair loss uses the lower bound
$K_l\max(1.5-o(1),24-o(1)-(800/3+o(1))z)$ per odd. Thus any strict
limiting exclusion contradicts the sequence, and any strict limiting
switch pays on the sequence. This contradiction gives a single
neighborhood with the asserted order of quantifiers.

## Independent splits of the two observer singleton receipts

The uniform neighborhood above can also be chosen **before** prescribing
two independent splits of the singleton matrix. Keep the volunteer
singleton rows and each outsider's mate singleton comparison as specified.
For each outsider write $g_{jf}=-G_{jf}$ at the two volunteers and
require $g_{j0}+g_{j1}=2$. Let $b$ be the volunteer against whom the
published joining loss is 20. Independently allow
$$
                        499/500\le g_{jb}<\infty.
$$
This is in the original monetary units with mate singleton comparison 3.
The other crossed comparison can be zero or positive.

Here are the changes in the proof. A sure
outsider refusal can prescribe either hostile volunteer, so failure gives
$K_j\ell_j>\max_f g_{jf}\ge1$. Consequently *both* proper singleton
thresholds satisfy $g_{jf}/(K_j A_{jf})<\ell_j/A_{jf}$ for normalized
singleton joining losses $A_{jf}$. The axis caps, the resulting bounds
on $p$ and $h_jp$, and the lower bounds on $K_j$ all still follow.
The two-ordered-solo theorem with $K_k\ge3$ uses the incoming singleton
losses of volunteers in its final volunteer guard; those remain 1. To extend that theorem across a sign change, apply its displayed degree
proof. The volunteer fields and boundary homotopy are unchanged. At
blank their linearization gives $x=y=(U+V)/3$ and hence the outsider
Schur matrix has diagonal $-2/3$ and off-diagonal $7/3$, using only
the sum of the losses. For $U=V=0$ a single volunteer at its upper
odds would give strictly positive loss for its corresponding strong
outsider, which violates the minimum field. The strong volunteers for
the two outsiders are distinct. These observations give a nonblank root
with both volunteers proper. The physical off-slot proof uses exactly
the three conditions of the cited two-solo theorem, all already paid. The optimal rectangle and canonical sure
exits already worked for arbitrary singleton data.

On equal volunteer pair dates the sum of the two singleton losses is
exactly 2. Thus the reduced four-date contacts, their blank degree,
the two switches, and their physical comparisons at positive and zero
slots are identical. Finally the actual sure refusal with volunteer $b$
sure and its companion at odds $A_{jb}/h_j$ only leaves
$$
 T_j>(h_j/A_{jb})g_{jb}-(1+h_j/A_{jb})K_j\ell_j.
$$
At the limiting calibration the conservative lower bound on this
expression exceeds $-4.1$ precisely when
$g_{jb}>1.74-.003h_j-46/h_j$, using $K_j\le3$.
The maximum of the right side over all positive $h_j$ is
$1.74-2\sqrt{.138}<499/500$. This gives strict, uniform slack before
perturbing the other joins, uniformly over this half-line. In any surviving
sequence with both factors below 3, the strong losses are automatically
bounded by $3\ell_j$. With both outsider factors below 3 and limiting maximum
gain at least 200, the larger-gain owner has limiting factor at least
$5/2$ and the other at least $25/14$, whether the smaller gain lies
above or below 200. The two mixed-chart orientations therefore cover
the entire remaining region using this single price bound. All sixteen
higher passive receipts and the four signed own levels are still arbitrary.

These splits reach strict numerical instances in two other surviving
singleton classes. In the order $0,1,2,3$, take the same volunteer rows
as before, outsider 2's crossed entries $(g_{2b}-2,-g_{2b})$ in $G$,
and outsider 3's $(-g_{3b},g_{3b}-2)$. With strong losses $(21/10,1)$
the canonical masks are $(2,1,8,5)$, printed W10; with $(21/10,21/10)$
they are $(2,1,9,6)$, printed W20.
For direct reproduction using
[the singleton census](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py),
multiply $G$ by 10. For either matrix, `actual_axis(G,canonical(G))` is
true and `has_triangle(G)` false. For each of the four omitted-row
indices $h$, its cofactor column $v_i=(-1)^{h+i}\det G_{-h,-i}$ is
strictly positive and `valid_matrix` returns true on the matrix with
column $i$ multiplied by $v_i$ and axis $h$. These are exact tests of
the singleton necessary conditions. They establish genuine calibrated
coverage in those classes, with the same joining-family restrictions.

## Crossing either singleton wall removes the equality of volunteer scales

If either strong loss $g_{jb}\ge2$, **all four row factors vary
independently**. This statement uses no interval certificate. It suffices
to treat the crossing in row 2. Write $X,Y$ for the upper volunteer odds
at 0,1, and use the role labels of the first section. The preceding sure
exits are independent of singleton magnitudes and leave $h_j\le360+o(1)$
in a sequence of purported exceptions approaching the published joining
directions. Thus $.24-o(1)\le\ell_j\le .6+o(1)$.

Outsider 2's singleton comparison against donor 0 is nonnegative. This
outsider cannot block a solo clock by 0 since its joining increment there
is negative. Outsider 3 has loss $g_{30}>0$ against donor 0. Failure of
the solo-0 test and its sure-refusal alternative therefore yield
$X\le\ell_3/(20+o(1))$. At donor 1 the two possible thresholds give
$Y\le\max(\ell_2/(20+o(1)),\ell_3/(4+o(1)))=\ell_3/(4+o(1))$.
Here the strict separation of the two entries in this maximum is uniform
on the displayed cost interval. Each outsider's pair joining polynomial
is nonpositive on this whole rectangle. For row 2, already the term
$(20+o(1))/X$ at its upper corner exceeds 600. For row 3 the sum of the
two terms at that corner is at least $(160-o(1))/\ell_3$ while
$h_3\ell_3\le90+o(1)$. The axes have negative singleton increments.
Row 2 has $K_2\ell_2>g_{2b}\ge2$, hence $K_2>3$. Choose that outsider
first in the two-ordered-solo argument proved above. The two volunteer
last-solo inequalities remain strict at independent volunteer row scales
because in each row only the ratio of its last-solo join to its own
mate join enters. These strict bounds prove the crossing result also in
one open neighborhood of the other normalized joining directions, chosen
before the two gains, either singleton split, all factors, and all signed
higher passive receipts. For this crossing proof the other outsider's
strong loss need only be positive with its two losses summing to 2:
when its strong loss is below 1 its other loss is positive and the bound
$K_3\ell_3>\max g_{3f}$ is unchanged.

For the W10 example above the map from role order to printed player
labels is $(2,1,3,0)$, sending word 197577 to 418323; for W20 it is
$(0,3,2,1)$, sending that word to 1639724. Under the integer scaling
used solely for the singleton classification, both determinants are
450000. For $h=0$ the cofactor columns are respectively
$(9300,24300,11200,16700)$ and $(6000,21000,3500,14500)$. The proof
uses the original singleton rewards in role order throughout.
Both words are permutations of 197577 and thus miss the inset-face,
fan, tree and packed-adverse baseline by its
[orbit check](../experiments/FIN4_TWO_CORE_OWNERS_SMALL_SCALES.py).
At the printed signs none of the four free-row sign templates matches
either word. In the active-row subset order $1,\ldots,15$, the
[hybrid singleton census](../experiments/FIN4_HYBRID_SOLO_COLUMN_CENSUS.py)
returns the respective class arrays
$(0,1,1,1,0,1,1,2,0,1,0,1,0,1,1)$ and
$(1,0,0,0,1,0,0,1,1,1,1,0,1,0,1)$.
These are properties of the printed **word** and sign template.
A magnitude-dependent producer can overlap the present crossed family;
the comparisons above do not exclude every previous equilibrium construction.

The same analytic argument also enters the strict W9 singleton region.
It suffices that **both strong losses exceed or equal 1.21**, or that one
is at least 1.81 with the other strictly positive. These particular
bounds allow one uniform neighborhood of the other joining directions.
For the first assertion use the optimal rectangle whenever a sequence
of allegedly failing directions has limiting maximum gain below 200.
Otherwise its larger-gain owner's limiting cost is at most .4, yielding
$K>3$ with uniform slack from $g_b\ge1.21$. The ratio of the positive
part of its weak singleton loss to its strong loss is less than $2/3$
in either row. The solo caps therefore give
$X\le\max(\ell_2/(6+o(1)),\ell_3/(20+o(1)))=\ell_2/(6+o(1))$
and $Y\le\ell_3/(6+o(1))$. Each row's expensive singleton bound alone
gives a corner bound at least $(120-o(1))/\ell_j>h_j$. For the
single-strong-row case take row 2 strong. Then $K_2>3$ and its weak
singleton can block solo 0 only up to odds $.19/(3(4+o(1)))$.
Combining the other possible blocker gives $X\le.03+o(1)$ and
$Y\le\ell_3/(4+o(1))$. Row 2's expensive singleton again suffices;
row 3 obtains $(80-o(1))/\ell_3+4/.03-o(1)>h_3$ since
$h_3\ell_3\le90+o(1)$ and $\ell_3\ge.24-o(1)$. Thus all four
factors vary independently in both cases.

For example, set both strong singleton losses to 1.21 and both weak
losses to .79. In role order the singleton census tests on $100G$
give determinant $4500000000$ and row-0 cofactor column
$(6000000,21000000,7950000,10050000)$. The canonical masks are those
of W9, `actual_axis` holds, `has_triangle` fails, and `valid_matrix`
holds after the same cofactor-column multiplication at $h=0$.

For each of the three displayed hard examples (W9, W10 and W20) all
twelve centered singleton entries may themselves vary independently on
an open neighborhood, chosen together with the joining-direction
neighborhood before the two pair gains, the four independent factors
and all passive prices. For the W10 and W20 examples a crossed sign is
strictly favorable, hence stays so, and each column retains a strictly
hostile designated outsider. For the W9 example use the strict margins
in the 1.21 proof. If the individual singleton entries have additive
error at most $e$, then in all the preceding caps and corner tests their
numerators and the solo threshold 3 change by $O(e)$, uniformly on
the bounded remaining $h$ interval. The cost $\ell_j$ is unchanged by
the singleton perturbations. In the two-solo proof the smooth
volunteer derivative at blank remains invertible, the Schur entries
remain close to the fixed matrix with negative diagonal, positive
off-diagonal and negative determinant, and each volunteer still faces
its strict hostile outsider at the one-volunteer endpoint. The
homotopy uses strictly positive volunteer crossed singleton losses
throughout. The two relative volunteer last-solo comparisons have strict
slack, and the first outsider's mate loss exceeds its actual favorable
mate singleton value with strict slack in these three examples. This
proves the assertion without preserving a fixed row sum or making the
two volunteer responses equal. The size of the neighborhood may depend
on the chosen example.

### Comparison against sure punishments and elementary stationary criteria

At each of these two strict crossed singleton examples take $h_2=h_3=250$,
volunteer factors 1000, outsider factors 20, all own levels one,
all higher passive receipts zero in native units. More generally one may
raise any of those passive receipts while retaining $T_2=0$.
No sure opening survives **any** punishment at any of these tables.
After a blank Never loses at most 3 in native units against any history
of play, since each passive exit receipt is at least $-2.1$ and perpetual
waiting pays $-1$ in those units. Thus a necessary condition on the
opening is a nonnegative sure-owner joining gain after replacing its
empty-rivals increment by $+3$. This modifies only the owner's gain.
For a sure opening every other player must be a best response in the
induced one-date product game regardless of continuation. For a pure
profile at least one forced action violates its comparison, checked
directly over the 15 nonempty coalitions. Exactly one proper rival is
impossible because all unmodified joining increments are strict. For
two or three proper rivals the existing exact
[sure-face checker](../experiments/FIN4_THREE_RATIO_SURE_OBSTRUCTIONS.py)
reproduces the exclusions. Its `differences` input is word 197577 with
cube-ordered magnitudes
$$(10,4,20,10,20,4,250,250,1,1,1,10,1,100,1,1,1,1,1,100,1,10,1,1,10,10,10,10).$$
Multiply the two volunteer rows by 1000 and the two outsider rows by 20.
For each owner separately set its empty-rival entry to 3. In increasing
rival order `surviving_square` returns false and `three_mixers_excluded`
returns true for all four owners. This tests all proper supports on the
sure face, including arbitrarily asymmetric products. In particular a
stationary sure equilibrium and every sure first-date opening with an
arbitrary continuation after refusal are excluded.

For a stationary proper pair containing a volunteer and outsider, the
volunteer's crossed singleton is negative whereas its join is positive.
For the two outsiders the positive singleton and negative join also have
opposite signs. Only volunteer pair 01 can remain, with both odds
$p=3/10000$. The native outsider 2 loss there is $2p$ since $T_2=0$.
But its stationary waiting threshold is at most
$20(24p)(2p+p^2)<2p$, so this pair also fails. Neither proper solo
volunteer can be used: its mate requires odds at most $3/10000$
whereas its strong hostile observer requires odds at least
$1/(20\cdot20)$ in the two examples. Either sole outsider has a
hostile volunteer with positive join. Thus all singleton/pair
stationary and sure-tail tests fail. Raising one higher passive pair
per player with row 2's choice different from 01 can additionally rule
out all four single-owner shells by the connected positive-field arc in
[the simultaneous shell limit](FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER.md#a-simultaneous-limit-of-the-shell-tests).
Higher-support stationary producers and more general induced Nash tails
are separate issues for export review.

## Ordering the two solo outsiders at printed W2, W4 and W7

Let $H,A$ be volunteers with positive reciprocal singletons and positive
mate joining increments, and let both volunteers dislike both outsiders.
For printed W2, W4, W7 respectively use physical role orders
$(H,A,2,3)=(1,3,2,0),(0,3,2,1),(1,3,2,0)$. In each case the physical
word is 197577, hence the printed word is respectively 6424101,
1639724, 6424101 by the binary coalition-edge permutation. In these
role labels the centered W2, W4 and W7 singleton matrices respectively
have rows
$$
\begin{array}{c|rrrr|rrrr|rrrr}
 &\multicolumn{4}{c|}{W2}&\multicolumn{4}{c|}{W4}&\multicolumn{4}{c}{W7}\\
 H&0&3&-2&-1&0&3&-2&-1&0&3&-2&-1\\
 A&4&0&-1&-3&3&0&-1&-2&3&0&-1&-2\\
 2&2&-1&0&-1&-1&-1&0&3&1&-1&0&1\\
 3&-2&4&-1&0&-2&3&-1&0&-2&3&-1&0
\end{array}
$$
They are literal permutations of the three integer witnesses in the
[singleton census](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).
At all three examples one common neighborhood of the other normalized
joining directions and of the original singleton entries can be fixed
before $h_2,h_3>0$, the four **independent** row factors, all sixteen
signed higher passive entries, and the four signed own levels. Every
resulting original game has a uniform-equilibrium payoff. This uses no
finite interval cover.

**Raw contact criterion.** Use order $k=3,l=2$. Put $p=G_{HA}$,
$q=G_{AH}$, $g_{ir}=-G_{ir}$ and $m_{ij}=G_{ij}$ for outsider mates.
For $r=k,l$ let $B_{Hr}=g_{Ar}/q$, $B_{Ar}=g_{Hr}/p$, and set
$S_{jr}=G_{jr}+G_{jH}B_{Hr}+G_{jA}B_{Ar}$, with $G_{jj}=0$.
Require negative diagonal, positive off-diagonal and negative determinant
of $S$, and at least one strictly hostile outsider against each lone
volunteer. The preceding degree proof then gives proper volunteer-pair
odds $x,y$ and solo odds $t=U/(1+V), u=V$, including the clipped
contacts for $U=0$ or $V=0$. These are independent of any sign condition
on outsider reciprocal singletons. Besides the W9/W10/W20 positive-mate
cases, the conditions hold here. The Schur matrices in the opposite
order $(2,3)$ for W4 and W7 are respectively
$((-1,2),(1/3,-1/3))$ and $((-1/3,4/3),(1/3,-1/3))$;
W2 has the signs by direct substitution. The existence proof and
physical prescriptions use the original row entries without reweighting.

**Why order matters.** In these examples $m_{kl}<0$.
With both solos active the first owner's pair value is $-m_{kl}V>0$
and its value at either solo entrance is zero. The second owner's
values are zero at its own solo and on the pair, and
$m_{lk}U/(1+U+V)$ at the first solo entrance. At W4 and W7 $m_{lk}>0$.
Consequently all successors relevant to either outsider's quiet action
are nonnegative, provided neither tries to join the pair for positive
gain. The mate singleton joining increments are negative. No favorite
mate singleton needs to be covered by a large outsider row factor.
If $U=0,V>0$ the clipped equation gives $e_k\le m_{kl}VW$; the
omitted player's two renewal equations give pair value at least
$-m_{kl}V$ and solo value at least zero. If $V=0,U>0$ then
$e_l\le m_{lk}U/(1+U)$ and the same equations give pair value at least
zero, solo value at least $m_{lk}U/(1+U)$. If both vanish each observer
has nonpositive pair loss $e_j$ and hence nonnegative value.

At W2 the second owner instead has $m_{lk}=-1$. Whether both act or
only the first acts, the second owner's value on entry to the first
solo is at least $-U$, and the value after that single unsplit date is
nonnegative. The volunteer contact gives $g_{Hk}U\le p y$, so $U\le3y$
at the reference table. It suffices that $D_l(x,y)\le-3y$ for the
second owner to wait on the pair. The first owner's pair value is still
nonnegative. When its solo is absent the clipped comparison above still
holds; when the second solo is absent its owner can wait against the
first solo since continuation on its pair is nonnegative.

Keep both solo dates unsplit in all three examples. A volunteer $i$ with
mate odds $z$ has value $d_i(\mathrm{mate})z>0$ entering the solo
block and a nondecreasing continuation conditional on further survival,
because every acting outsider gives it a negative singleton. Its quiet
test at either physical solo of odds $s$ is paid if
$d_i(r)s\le d_i(\mathrm{mate})z$. Indeed $s\le U$ or $V$ in its
respective slot, and the volunteer contact gives $g_{ir}s\le G_{i,m}z$.
Here $d_i(r)/d_i(m)=.1$, $G_{i,m}\le4$, and $g_{ir}\ge1$, with
strict slack. Recurring proper volunteers give the earlier signed
finite-horizon endpoint for every unilateral replacement.

**All factors.** Outside the previously covered sure cases
$h_j\le360+o(1)$, $.24-o(1)\le\ell_j\le.6+o(1)$ and
$K_j\ell_j>\max_f g_{jf}$. Donor 1 can be blocked only by outsider 2,
at its expensive singleton, so $Y\le\ell_2/(20+o(1))$. At donor 0
one has $X\le\ell_2/(4+o(1))$ since its alternative threshold
$\ell_3/(20+o(1))$ is smaller. Thus $4/Y+20/X\ge(160-o(1))/\ell_2>h_2$,
while $20/Y>600>h_3$ before small perturbations; the two outsider pair
joining polynomials are nonpositive on the cap rectangle by bilinear
interpolation. For W2 the stronger $X\le\ell_3/(20+o(1))$ gives
$X,Y\le.03+o(1)$. Consequently
$$
 -D_2(x,y)\ge K_2[(4-o(1))x+(20-10.8-o(1))y].
$$
Since $K_2\ell_2>1-o(1)$ this strictly pays the second owner's extra
$3y$ bound, including under perturbation. This settles all physical
comparisons. The printed W7 calendars in the
[research guide](../FIN4_RESEARCH_GUIDE.md#w7-calibrated-tables-by-joining-word)
for instance work at words 241050385 and 241050261 with different
joining signs. The older reciprocal-core Schur reduction recognizes
the six singleton classes but the
[two-free-row proof](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md)
restricts the core directions and their passive rewards or the core scale.
These differences identify the input domains, without ruling out
overlap at particular tables.

## A full two-gain plane before every singleton matrix

There is an open set of the other normalized joining directions chosen
**before the entire real singleton matrix** on which every choice of
$h_2,h_3>0$, all four independent positive row scales, all sixteen
higher passive receipts and signed own levels has a uniform payoff.
This applies to all 21 strict hard columns and their boundaries. It is
a different directional family from the asymmetric published 4:20
calibration above. The open family can be centered at any of the
following directions. Use $t>0$, positive volunteer mate gains $M_i$,
arbitrary losses $B_{ij}>0$ for volunteers joining their mate together
with outsider $j$, and positive volunteer joins $t B_{ij}$ against
that outsider alone. Normalize each outsider's two negative singleton
joins against volunteers to $-1,-1$ at the center. Allow its mate
and all joins involving its mate to be negative with arbitrary
magnitudes. Other entries retain their word signs.

Only two general producers are needed: the optimal rectangle (3) after
failed sure refusals, and one sure volunteer with two mixing rivals.
No six-class Schur condition or calendar is needed. Suppose to the
contrary that failing normalized directions tend to this center, with
all other data, including $G$ and the two gains, free along the sequence.
Denote the two normalized outsider singleton losses by $a_{jf}\to1$,
the proper sure-outsider rival odds by $u_j,v_j\to t$ and
$\ell_j=a_{j0}u_j+a_{j1}v_j-h_ju_jv_j$. We may assume $\ell_j>0$,
since otherwise the sure outsider gain is nonnegative. Thus the two
gains have bounded upper limits. The closed exterior of the
three-ratio wedge is solved by the earlier all-matrices theorem. In
the interior the ratio $h_2/h_3$ lies between two ratios tending to
1, hence after extraction $th_2,th_3\to w$ with $0\le w\le2$.

Put $C=\max(\ell_2,\ell_3)>0$ on each member of the sequence. The
actual rectangle caps $X=\max_j\ell_j/a_{j0}$ and
$Y=\max_j\ell_j/a_{j1}$ satisfy $X/C,Y/C\to1$, even when $C\to0$.
The lower limit of $(a_{j0}X+a_{j1}Y-\ell_j)/C$ is at least 1.
Meanwhile $h_jXY/C\to w(2-w)$, using $C\to t(2-w)$.
Thus whenever $w\ne1$, both true rectangle corners satisfy (3) with
strict slack for sufficiently late tables. The axes satisfy the true
bounds by definition. This covers $w=0$ and $w=2$ too.

At $w=1$ choose a sure volunteer $f$ and the outsider $j$ minimizing
$a_{jf}/h_j$; pass to a constant choice of labels. Its mate has odds
$a_{jf}/h_j\to t$, outsider $j$ has odds
$r=M_{f'}/B_{f'j}>0$ at the limit, and the other outsider waits by
the strict minimizing property and its negative mate-containing joins.
These odds solve both proper rivals' indifferences on the sure face.
The sure volunteer's per-blank joining gain, before its positive row
scale, tends to
$$
             M_f t + tB_{fj}r - B_{fj}tr = M_f t>0 .
$$
It therefore quits, with the earlier diffuse hostile-donor punishment
after refusal. On a putative counterexample such a donor is available
in the actual table; alternatively pass from strict to tied singleton
data by the uniform continuity of payoffs in all reward entries.
This contradicts every possible limiting failure and gives an open
neighborhood that is simultaneous in all the claimed inputs. The
two-gain family at the published W2/W4/W7/W9/W10/W20 examples involves
a different, asymmetric joining direction, for which these two simpler
tests can both fail. An entire joining sign word still ranges over
all the other directions and remains open.

### A quantified cylinder with twelve sign-only coordinates and a nonsure table

A sure opening alone also covers some neighborhood of proportional
outsider rows when all negative mate-containing outsider joins are
fixed in advance: a nonminimizing observer's small excess against the
volunteer can be paid by its strictly negative gain when the other
outsider moves. The following explicit cylinder chooses its bounds
**before any** of those six mate-containing gains or the two outsider
mate gains. They can be arbitrarily close to zero independently. The
four volunteer joins involving both outsiders are likewise unrestricted
within their signs. In particular the cylinder contains tables at which
every sure opening, including choices involving three proper rivals or
arbitrary continuations following refusal, fails.

Normalize each outsider row in arbitrary positive units. Require all
four singleton losses $a_{jf}$ in $(.998,1.002)$ and the four volunteer
ratios $\alpha_{fj}=d_f(j)/B_{fj}$ in $(.998t,1.002t)$ for any common
$t>0$. Assume $B_{fj}M_{f'}/(M_fB_{f'j})<4$ at both volunteers and both
outsiders. These strict conditions allow opposing volunteer ratio orders
at the two outsiders. They refer to none of the two $h_j$, none of the
row factors or passive receipts, and no singleton payoffs. Every such
table has an original uniform payoff.

Indeed take $L=.998,U=1.002,R=U/L$ and $w=t\max h_j$. At the remaining
strict wedge, $t\min h_j\ge w/R$. With $C=\max\ell_j>0$, the
costs and caps satisfy
$$
 C/t\le 2U^2-L^2 w/R,\quad C/U\le X,Y\le C/L.
$$
Failure of a rectangle corner implies
$h_j XY>a_{j0}X+a_{j1}Y-\ell_j\ge LC/U$, since each term on the
right before subtracting $\ell_j$ is already at least $\ell_j$.
Combining gives $w^2-2R^3w+1<0$. Thus $w+1/w<2R^3<2.04$, implying
$.8<w<1.25$. In particular $th_j>.79$. At a minimizing outsider on
a sure-volunteer face its mate odds $x=a_{jf}/h_j$ satisfy $x<1.27t$.
The owner's gain divided by $M_f$ is
$$
 x+[B_{fj}M_{f'}/(M_fB_{f'j})](\alpha_{fj}-x).
$$
This is strictly positive: if $x>\alpha_{fj}$ the fractional shortfall
$(x-\alpha_{fj})/x<1-.998/1.27<1/4$. Thus a sure opening pays all
remaining tables. In the rectangle branch no uniform negative bound
on the outsider mate-containing gains was used: only their signs enter.

For a same-table comparison use the role-order W9 singleton matrix
$(+3,-1)$ with own levels one and all native higher passive receipts
zero. Specify $t=.01$, $M_0=M_1=1$,
$B_{02}=B_{13}=3$, $B_{03}=B_{12}=1$, and $d_f(j)=tB_{fj}$.
In outsider rows use singleton losses $(1,1.001)$ and $(1.001,1)$,
respectively, $h_2=h_3=50$, and every join involving the outsider's
mate $=-.0001$. Set the remaining volunteer joins to $-1$. Finally
multiply each row's joining increments by $10^4$. This is interior
to all the displayed open bounds and the volunteer ratio order is
opposite at the two outsiders. The table has no sure opening.
With the current row magnitudes and binary edge order specified above,
the exact absolute joining increments are
$$
 (10000,10000,10010,10000,10010,10000,500000,500000,300,100,1,10000,
 1,30000,1,1,100,300,1,30000,1,10000,1,1,10000,10000,10000,10000).
$$
Use `differences(197577,cube(4),values)`. For each possible sure owner
replace its one empty-rival increment by $+3$ and leave the other
entries intact. This bound favors the sure owner and is necessary since
Never after refusal loses at most one in these native units. Every
nonempty pure profile has a violating action, one proper rival is
impossible by strict unmodified gains, and in increasing rival order
`surviving_square` is false and `three_mixers_excluded` is true on
every sure face. The [exact checker](../experiments/FIN4_THREE_RATIO_SURE_OBSTRUCTIONS.py)
tests the two- and three-rival supports before examining any punishment.
The rectangle branch supplies the uniform payoff for this table.

Conversely, retaining these normalized directions and setting both
$h_j=100.05$ gives $X=Y=\ell_j=.010005$. Here
$h_j\ell_j=1.00100025>1.001$, so the corner of (3) fails in both
rows. The canonical minimizing sure volunteer covers this point.
Thus neither single mechanism explains the whole quantified cylinder.

The same explicit constants allow arbitrary positive units $t_0,t_1$
for the two volunteer odds and $c_2,c_3$ for outsider joining losses.
Require only $.998<a_{jf}t_f/c_j<1.002$ and
$.998<\alpha_{fj}/t_{1-f}<1.002$, together with the same ratio bound 4.
Use $X/t_0,Y/t_1$ as rectangle caps, $\ell_j/c_j$ as costs and
$w_j=h_jt_0t_1/c_j$ as the two gains in the proof above. The wedge
compares the ratios of the normalized singleton losses and the
normalized gains. The mate odds at a sure $f$ are now
$t_{1-f}(a_{jf}t_f/c_j)/w_j$, and the shortfall bound is identical.
Thus the choice of units is an existential numerical *test on the
given directions*. No change of the actual singleton rewards or
substitution of a different stopping game is involved.

## Two dimensionless ratios necessary for every counterexample in the word

The following raw exclusion applies to **all** directions of word
197577, with arbitrary magnitudes. It uses the factorization of the
matched-odds rectangle from the
[matched-odds proof](GLOBAL_INDEPENDENT__AN_OUTSIDER_MIXING_BRANCH_ACROSS_EVERY_VOLUNTEER_SHELL.md).
No alignment of the two rows of outsider singleton joining losses is
required. For volunteer $f$ write
$\alpha_{fj}=d_f(j)/B_{fj}$ and $M_f=d_f(1-f)>0$ as above. Put
$$
 R=\max_{f=0,1}\frac{\max_{j=2,3}\alpha_{fj}}
                         {\min_{j=2,3}\alpha_{fj}}.
$$
Outside the strict three-ratio wedge the earlier sure theorem applies.
Inside the wedge let $j_f$ be the unique minimizer of $a_{jf}/h_j$
over the outsiders. The two labels are different and their order is
determined by the order of the two ratios $a_{20}/a_{30}$ and
$a_{21}/a_{31}$ before the pair gains are given. Write
$$
 b_f=\frac{B_{f j_f} M_{1-f}}{M_f B_{1-f,j_f}}.
$$
A counterexample requires
$$
 b_0>1,\qquad b_1>1,\qquad
                         (R-1)(b_0b_1-1)>1.                 \tag{10}
$$
In particular choose the positive directions first. If any one of these
strict necessary inequalities fails, *all* positive $h_2,h_3$, all
singleton matrices, all four independent scales, all higher passive
receipts and all signed own levels have a uniform payoff. In testing a
direction with equal ratios $a_{20}/a_{30}=a_{21}/a_{31}$ the strict
wedge is empty. The product $b_0b_1$ is the cross ratio of the four
losses $B_{fj}$ selected by the minimizer order; the mate gains cancel.
The result is invariant under interchanging the two volunteer labels,
the two outsider labels and any choice of positive monetary row units.
The role pair itself is determined by which rows prefer joining a
singleton. Thus these ratios are intrinsic to every labeled copy of
this word. Inequality (10) is necessary; surviving it gives no negative
equilibrium conclusion.

To prove this, test the two minimizing sure-volunteer faces at the true
data. The $f$ owner's gain divided by $M_f$ is
$x_f+b_f(\alpha_{f j_f}-x_f)$ with $x_f=a_{j_f f}/h_{j_f}$.
If either is nonnegative its sure opening is already funded. If both
are negative, then $b_f>1$ and all $a_{jf}/h_j$ are larger than
$\min_j\alpha_{fj}(1+1/(b_f-1))$. Set
$u=\min_j\alpha_{1j}$, $v=\min_j\alpha_{0j}$ and write the proper
volunteer odds on the sure-$j$ face as $u_j=u(1+e_j)$,
$v_j=v(1+n_j)$. Thus $e_j,n_j\in[0,\epsilon]$ with
$\epsilon=R-1$. Let
$$
 p_j=a_{j0}/(h_jv)-1,\qquad q_j=a_{j1}/(h_ju)-1,
 \qquad d_f=1/(b_f-1).
$$
Here $p_j>d_0$, $q_j>d_1$. The normalized cost of sure $j$ is
$$
 \ell_j/(h_juv)=1+p_j+q_j+\Delta_j,\qquad
 \Delta_j=p_je_j+q_jn_j-e_jn_j.
$$
Suppose $\epsilon\le1/(b_0b_1-1)=d_0d_1/(1+d_0+d_1)$.
Since $pq/(1+p+q)$ is increasing in both positive arguments,
$\epsilon(1+p_j+q_j)\le p_jq_j$. In particular
$\epsilon\le\min(p_j,q_j)$ and
$0\le\Delta_j\le\epsilon(p_j+q_j)\le p_jq_j$.

The actual rectangle caps satisfy $X=u(1+U),Y=v(1+V)$ where
$$
 U=\max_j (q_j+\Delta_j)/(1+p_j),\qquad
 V=\max_j (p_j+\Delta_j)/(1+q_j).
$$
They are nonnegative. The corner in row $j$, after division by
$h_juv$, asks for $p_jU+q_jV-UV\ge\Delta_j$.
Set $U_0=\max q_j/(1+p_j)$, $V_0=\max p_j/(1+q_j)$.
The strict wedge gives opposite order to the $p$ and $q$ values,
so the two maxima belong to different outsiders. For each row,
$\Delta/(1+p)\le\epsilon(1+q/(1+p))$, giving
$U\le U_0+\epsilon(1+U_0)$. In the row attaining $U_0$,
$pU_0=pq/(1+p)\ge\epsilon(1+U_0)$, hence
$U\le(1+p)U_0=q$. Also
$pU\ge p(q+\Delta)/(1+p)\ge\Delta$.
Its corner now holds. Interchanging $p,q$ and $U,V$ proves the
other row's corner. The axes have the correct bounds by construction.
The original-data punishment rectangle proves the uniform payoff,
including the endpoint of (10).

The explicit nonsure witness in the previous section has $R=1$ and
opposing preferred volunteer orders, and hence meets this more general
criterion. On the published 4:20 calibration $R=10$ and the two
adverse volunteer ratios are both 10 under the original role order;
there (10) leaves a substantial region for other producers.

### Ninety-six labeled residual words

The four volunteer joins against both outsiders together, with or without
the volunteer's mate, are arbitrary **real** entries in (10), including
ties. The sure-outer and sure-volunteer products involve at most one
outsider; this also holds for the common-minimizer fallback. An individual
hostile donor and a solo volunteer do not test those four signs. The
sure-outsider stationary refusal test uses the refuser's own row. In the
outer rectangle homotopy each required volunteer boundary sign is tested
only after both outsiders have been forced quiet there by their own rows.
At the end the chosen negative constant volunteer field excludes any
zero. The original blank index is supplied by the same-table no-payoff
singleton reduction; arbitrary higher entries do not alter its linear
part. An interior original clipped root has its original physical
best replies, including any of the free joins that occur there. Thus
the entire proof goes through without those four sign hypotheses.

In the labeled cube order these are exactly bits $24,25,26,27$. The
strict words in this role order are $197577+2^{24}k$ for
$k=0,\ldots,15$. The six possible volunteer pairs have disjoint
images (only the volunteers gain from joining singletons). Thus (10)
gives a necessary shape inequality on 96 distinct strict labeled
words in every singleton column. Each of the 96 fails all four
whole-word baseline masks (faces, fans, trees, packed adverse corners).
To replay, construct the 16 integers just given, apply all permutations
using `relabel` from
[the tree census](../experiments/FIN4_JOINING_TREE_CENSUS.py), and
apply the four lists of masked comparisons in
[the residual word check](../experiments/FIN4_TWO_CORE_OWNERS_SMALL_SCALES.py).
The union has size 96 and rejecting every matching mask leaves all 96.
These are conditional shape exclusions within those words.

## Exact polygonal remainder for both joining gains

Fix all other joining directions of this word or its 95 companion
words. The portion of the positive $(h_2,h_3)$ quadrant missed by the
three-ratio exit, both proper sure-outsider nonnegative-mean tests, all
four sure-volunteer/two-proper-rival nonnegative-mean tests, and the
optimal stationary-refusal rectangle (3) is a **finite union of explicit
convex polygons** with open or closed edges as specified below.
The coefficients use only the true joining directions. This describes
the uncovered set of these price-independent tests, including all
parameters on the boundaries. Other sure supports, punishment caps and
payoff methods may give further solutions inside it.

Keep $u_j=\alpha_{1j}$, $v_j=\alpha_{0j}$,
$\ell_j=a_{j0}u_j+a_{j1}v_j-h_ju_jv_j$. A candidate point must have
$h_j>0$, $\ell_j>0$ and lie strictly between the two ratio rays.
On either of the axes in the volunteer odds rectangle mark the
outsider attaining the maximum cap; either or both may attain it in
a tie. The corner for *each marked outsider* $j$ holds exactly when
$$
 h_j\ell_j\le a_{j0}a_{j1}.
$$
For instance if $X=\ell_j/a_{j0}$, its corner after cancellation reads
$Y(a_{j1}-h_jX)\ge0$ and $Y>0$. If the marked outsiders on the axes
differ, these are both original corner comparisons. If $j$ alone
attains both, its passing comparison gives $h_jXY\le\ell_j$. Inside
the wedge there is a donor $f$ with
$a_{ef}/a_{jf}\ge h_e/h_j$ for the other row $e$. Thus
$h_eXY\le(a_{ef}/a_{jf})\ell_j$, which equals that donor's full
corner contribution in row $e$. The other donor's contribution is
already at least $\ell_e$ by cap construction, so the remaining
corner passes as well. This also proves the assertion in case of
tied cap ownership.

Consequently rectangle failure is equivalent to the following finite
union of intersections of affine half-planes. Choose $j=2,3$ and
$f=0,1$ and require
$$
 \ell_j/a_{jf}\ge\ell_e/a_{ef},\qquad
 \min(a_{j0}/v_j,a_{j1}/u_j)<h_j<
 \max(a_{j0}/v_j,a_{j1}/u_j).
$$
Indeed $a_{j0}a_{j1}-h_j\ell_j
=(a_{j0}-h_jv_j)(a_{j1}-h_ju_j)$. An empty interval produces no
failure. In particular at least one marked row must pass strictly
*between its individual sure-odds thresholds*, irrespective of the
other pair gain or either row factor.

Finally for each $f,j$ test its two proper rivals with odds
$x=a_{jf}/h_j$, $r=M_{1-f}/B_{1-f,j}$. Multiplying the sure owner's
and quiet outsider's per-blank comparisons by $h_j>0$ gives the
following two closed half-planes:
$$
 a_{jf}(M_f-B_{fj}r)+h_jd_f(j)r\ge0,
 \qquad
 a_{jf}h_e-a_{ef}h_j+r[d_e(fj)h_j+d_e(01j)a_{jf}]\le0.
$$
A candidate left over from every such sure face must satisfy the
strict opposite of at least one comparison in each pair. Intersect
these four two-way disjunctions with the preceding cap-owner union
and the strict cost/wedge conditions. Every resulting cell uses only
affine bounds, with at most $4\cdot2^4$ choices after fixing the wedge
order. Empty cells can be removed by elementary interval elimination:
for a fixed first gain all lower bounds on the second must be below
every upper bound (allow equality only if both endpoints are closed).
This yields scalar affine bounds on the first gain and an explicit
interval for the second. Rational input data give rational vertices
and a rational point in each nonempty cell. No high-degree search
over the two pair gains is required.

For a quick necessary screen, a failed canonical face at donor $f$
implies $a_{j_f f}/h_{j_f}>\alpha_{f,j_f}b_f/(b_f-1)$.
A marked bad row is the minimizer on exactly one donor and already
has $a_{jf}/h_j>\alpha_{fj}$ there. Its strict threshold interval
forces $a_{jg}/h_j<\alpha_{gj}$ at the other donor $g$. Since this
last ratio exceeds the minimum at $g$, surviving either polygon
requires for at least one donor
$$
 \frac{\alpha_{g,e}}{\alpha_{g,j_g}}\,(1-1/b_g)>1,
 \qquad e\ne j_g.
$$
This directional condition and (10) can be tested before either gain.

### The surviving polygon at the published 4:20 direction

In role coordinates the exact remainder of the specified tests is
$$
 h_2,h_3<360,\quad \max(h_2,h_3)>200,\quad
 200h_2>41h_3+20,\quad 200h_3>41h_2+20 .
$$
The last two bounds imply positivity and the strict original ratio
wedge. Inside that wedge the two minimizing sure volunteers pass
exactly for their respective $h_j\ge360$. The other two faces have
strictly positive owner gain and their quiet-observer half-planes
are $200h_e\le41h_j+20$. Below 360 both
$\ell_j=3/5-h_j/1000$ lie between $.24$ and $.6$, so their ratio
is strictly less than 5 in either order and different outsiders
attain the two caps. The bad unary interval is $(200,400)$ in both
rows. These calculations give the displayed inequalities including
equalities on the solved side.

This is one open, nonconvex polygon. Its closure vertices in cyclic
order are
$$
 (200,411/10),\ (360,739/10),\ (360,360),\
 (739/10,360),\ (411/10,200),\ (200,200).
$$
Its area is $71{,}200$ in the two normalized joining-gain units.
For example sort $x=\max h_j$, $y=\min h_j$. The sorted half has
$200<x<360$ and $41x/200+1/10<y\le x$. Its diagonal is present
in the interior before sorting. The six boundary edges all belong
to at least one solved test. The [exact fraction check](../experiments/CONSTRUCTIVE_FIN4__TWO_GAIN_POLYGON.py)
recovers the two unary cutoffs, all four sure-face coefficients,
the cap ownership and the shoelace area directly from the printed
joining entries. The area measures this particular finite menu.
It is not the area of games for which a uniform payoff is unknown.

At this particular 4:20 direction all other sure supports can also be
excluded at **every** interior point of this polygon after increasing
a common factor on the joins. On a sure-0 face a sure outsider forces
the other outsider and volunteer 1 to wait by their strictly negative
joins against the two sure players, and then itself wants to wait.
If 1 is sure and neither outsider is sure, they must both mix: each
wants to join 01 when its mate waits. The two outsider odds are
$h_3,h_2$ and the other sure volunteer's joining sum against 0 and
those outsiders is strictly negative (both gains exceed 41 throughout
the polygon, while the positive mate gain is only 10). If 1 waits
surely, both outsiders want to wait and then 1 strictly wants to join.
Hence 1 is proper. For both outsiders proper let $x$ be 1's odds and
$c,e$ the odds of 2,3. Their contacts force
$c=(h_3x-20)/(1+x)$ and $e=(h_2x-4)/(1+x)$ with $x>20/h_3$.
The polygon gives $e>(20h_2-4h_3)/(h_3+20)>.1$, violating
1's contact $10-10c-100e-10ce=0$. With just one outsider proper
the preceding two face tests are exhaustive. If both wait, 1 is
strict. Interchanging the two pairs of labels proves the sure-1
exclusion. On a sure outsider's face its mate strictly waits, and
the two volunteers must either play one of the two opposed pure
equilibria or both mix at the stated fixed odds. Every induced rival
equilibrium gives negative sure-owner mean under these hypotheses
(or violates its own required action when two owners are sure).

Consequently, for fixed singleton matrix, signed own levels and any
fixed finite higher passive receipts, a sufficiently large common
multiplier on the joining gains at this point excludes every sure
opening, even allowing arbitrary continuations after refusal. Indeed
each induced rival Nash set is compact with a strictly negative
maximum of the owner's unscaled joining mean. The original lower
bound on its receipts after indefinite refusal is finite, independent
of the common joining multiplier. This also rules out limits of
approximate profiles with this sure first-date prescription by
compactness of the one-date products. These exclusions still permit
the stationary punishment rectangle on the portions of the broader
parameter plane where that construction succeeds.

### A spectator sign change is not by itself an all-magnitude solution

At fixed joining data the rectangle proof needs only negative values
of the joining polynomial conditional on the other outsider's action,
at the three outer rectangle corners $(X,0),(0,Y),(X,Y)$; affine
interpolation pays both edges. The two proper sure-outsider products
also require the quiet outsider's same conditional polynomial to be
nonpositive at the actual volunteer odds there. A designated
sure-volunteer alternative must still meet the two exact half-plane
tests above. In the ratio exterior a proposed common-minimizer product
now requires its actual spectator inequality too. These are finite
tests permitting some positive mate-containing terms.

For a concrete limitation take the W10/W20 no-sure integer table above
with $h_j=250$, volunteer factors 1000, outsider factors 20. Replace
exactly one actual joining increment in row 2 at rival set $3$, $03$,
$13$ or $013$ by $+1$. The resulting words are respectively 459721,
1246153, 4391881 and 8586185, all outside the four ordinal baseline
lists. Repeating the same four strengthened sure-owner tests (empty
entry $+3$) gives `surviving_square` false and
`three_mixers_excluded` true in all sixteen cases. No pure profile
is protected and strict rival joins exclude a single proper rival.
Failure of the bare volunteer corner (3) is unchanged, since it uses
none of the four modified entries. Thus the combination of all sure
openings and the optimal quiet-rectangle test still fails on every one
of these alternative sign patterns, even allowing arbitrary
punishment after refusing a sure opening. This is an obstruction to
that producer menu, rather than to equilibrium.

## Every point of the polygon obstructs a curved quiet boundary as well

Inside the strict wedge a failed rectangle gives a marked $j$ with
$h_j\ell_j>a_{j0}a_{j1}$. At $x_*=a_{j1}/h_j$ the normalized
joining sum $-a_{j0}x-a_{j1}y+h_jxy$ with its mate absent is the
constant $-a_{j0}a_{j1}/h_j$ for all $y\ge0$. Thus no region forcing
this sum below $-\ell_j$ can pass from a protected point of the
positive $x$ axis to the $y$ axis. This is an exact geometric
obstruction to joining-sum guards beyond axis-aligned rectangles.

On the published direction the obstruction is physical, on a *single*
complete game also missing all sure openings, for every point of the
71,200-area polygon. Keep the same calibrated W9 singleton matrix
$(+3,-1)$ throughout and own singleton levels one. Take
$$
 a_{j0}a_{j1}/h_j<\kappa<\ell_j,\qquad K_j=1/\kappa,
 \qquad T_j=-1.
$$
All other higher passive receipts can be zero. Make the other three
joining row factors sufficiently large. At any nonblank volunteer pair
with $j$'s mate quiet its passive odds sum is $-(x+y+xy)$. Its true
wait field has sign $-1-D_j$, where $D_j$ is its *actual* joining sum.
This is strictly negative on $(x_*,y)$ for every finite $y\ge0$ and
on $(x,0)$ for $0<x\le x_*$. The combined horizontal segment and
unbounded vertical half-line exits every bounded neighborhood of blank
in the nonnegative odds quadrant; at the exit the two outsiders cannot
both be quiet. This argument uses the actual receipts and applies to
every bounded volunteer boundary, not just a predetermined shape. At
fixed volunteer odds on that path at least one positive volunteer
forces absorption under outsider deviations; the two outsider stationary
complementary fields always have a clipped fixed point by projection,
and their common zero-action endpoint fails. It does not follow that
every such fixed point solves the volunteers' own equations.

For the selected outsider the proper sure product costs
$-\ell_j/\kappa<-1$ per rival blank, whereas refusal followed by Never
guarantees at least $-1$ in its native units. Its two pure-rival
equilibria give strictly negative mean with no rival blank. The
earlier exhaustive support proof applies unchanged to the other three
sure faces: the rival best-reply sets depend on the row directions
alone, and their strictly negative maximum mean now dominates the
fixed native Never bound after increasing their own factors. Thus the
loss of every sure opening and the continuous physical obstruction
hold on the same raw game. The other factors can further be chosen
large enough that both volunteers' stationary upper odds are small,
both outsiders' pair joining sums nonpositive there, and the other
outsider's mate loss at least 3. The pair with two ordered solos, with
this latter outsider first, then gives the original uniform payoff.
Its two observers have strictly positive losses $x+y+xy$ and $x+y$
at the nonblank volunteer pair, so both clipped solo owners must
participate in that construction. This supplies genuine paying
observer branches on examples for which no fully quiet boundary or
sure product can do the job.

On the same selected games outsider participation is necessary for
**every sufficiently low-regret calendar**, even outside the contour
and sure strategy classes. Apply the
[two-possible-first-quitters theorem](../exports/TWO_POSSIBLE_FIRST_QUITTERS_FORCE_STATIONARITY.md)
in original payoff units. Own levels one are positive. The minimax
continuation is bounded below by the actual Never payoff guarantee
in each row, so the preceding strict sure exclusions apply there.
For a volunteer donor $f$, at trial hazard $z$ the selected observer's
sole-blocker expression $zJ_{jf}-G_{jf}$ is
$1-z(1+K_ja_{jf})$. The volunteer mate's expression is
$z(3+A_m)-3$, with $A_m$ its actual mate join. Choose
$A_m>3K_j a_{jf}$ so these two open positive ranges cover $[0,1]$
jointly. At either outsider donor every volunteer has blocker
$1+z(d-1)>0$ since its singleton join $d>0$. Compactness now gives
the strictly positive required joint margin over donors and hazards.

The only possible stationary proper pair is 01, with odds
$3/A_1,3/A_0$ (indices give the respective donor). Every other pair
has at least one player whose joining increment has the sign opposite
to its nonzero singleton comparison. At the 01 pair every rival
outcome pays the selected observer $-1$ in native units. Its quit
gain over waiting forever is $(1+D_j)/W>0$ for both volunteer factors
sufficiently large, since $D_j\to0$. With this final choice the
stationary test fails for all six pairs. The cited classification
therefore gives a positive, table-dependent lower bound on terminal
exploitability plus the probability of an outsider among the first
quitters. In fact the theorem yields a positive lower bound on
exploitability plus the third-largest of the four *individual singleton
first-exit probabilities*. The bounds include arbitrary behavioral
replacements and allow infinite calendars and nonabsorption in the
profiles being tested. They do not supply a constant uniform across
different points of the polygon.

## The asymmetric two-gain plane at every hard W4 and W7 singleton magnitude

Keep the printed W4 or W7 signs and the exact role permutations above,
but now let **every** singleton magnitude vary on that strict column.
One neighborhood of the other asymmetric 4:20 joining directions is
chosen before the singleton matrix, the independent gains $h_2,h_3$,
all row factors and all higher passive receipts. Every table so obtained
has a uniform payoff. The statement includes the entire previously
identified open polygon at the published direction, where every sure
opening can fail simultaneously. The direction neighborhood is not
claimed to reach the whole sign word.

Only a putative counterexample requires the hard matrix branch. For
these two sign chambers the [reciprocal-core sign theorem](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior)
gives $B=-G_{CC}^{-1}G_{CL}>0$ and the outsider Schur matrix negative
on its diagonal, positive off it, with negative determinant. Take $C=03$
printed in W4 and $C=13$ printed in W7. These are exactly the volunteer
derivative and Schur conditions in the two-ordered-solo degree proof.
In either column each donor has an outsider with strictly negative
passive singleton comparison. The sole-blocker proof of
$Y\le\ell_2/(20+o(1))$ and $X\le\ell_2/(4+o(1))$ uses only those
signs, because the sure-refusal comparison bounds *each* hostile
singleton threshold by $\ell_j/a_{jf}$ regardless of its monetary
magnitude. Both negative pair joining polynomials on the resulting
rectangle follow with the same uniform strict direction margins as
before. In particular the compactness proof need not extract a
converging subsequence of singleton matrices.

In actual order $k=3,l=2$ one has $m_{kl}<0<m_{lk}$ throughout both
strict columns. Accordingly the omitted or active owner's continuation
at either end of its rival's solo is nonnegative, by the renewal
inequalities above. This sign remains valid after splitting a rival
solo into shorter private trials: conditional values are convex
combinations of the final conditional value and the singleton award.
For an adverse award they increase from the nonnegative entrance value
toward the exit value; for a favorable award they stay nonnegative
because the exit value is nonnegative. A materially active owner on
its own solo block remains indifferent at zero on each subtrial.
If the block is absent it requires no subtrials. The existing aggregate
survival of each block can be retained exactly by dividing its negative
log survival into equal parts. Joining an opposite solo incurs a
negative singleton increment, so those outsider comparisons are paid
at every subdivision. On the pair both outsider next values are
nonnegative, including at boundaries with a missing solo.

For volunteer $i$ the entry value on the two-solo block is the strictly
positive $d_i(m)z$ from its positive mate join at nonzero mate odds.
Its continuation only increases conditional on further survival, since
both solo awards are strictly negative in this volunteer's native
units. Thus for each table finitely many subdivisions of **both**
blocks ensure $d_i(r)s<d_i(m)z$ simultaneously for both volunteers
at each subtrial of odds $s$. Subdivision may depend on the actual
singleton and joining data. It dispenses with any constant comparison
between a volunteer's mate singleton and the two crossed singleton
losses. The original pair still recurs with both hazards proper, so
both the prescribed calendar and every unilateral replacement have
a geometric absorption tail per period. This proves the full order
of raw-input quantifiers claimed for W4 and W7.

## Opposite volunteer singleton signs at every hard W3, W8 and W16 matrix

At these three printed columns take volunteers $H=0,A=3$, physical
outsiders $2,3$ in printed positions $1,2$ respectively. This is
printed word 1639724 in each column. Use the exact published 4:20
joining directions, independent $h_2,h_3>0$ and all sixteen signed
passive prices. Write $p_i=G_{i,m}$ for the mate singleton and
$D_i=d_i(m)>0$ for the actual mate joining gain. In these columns
$p_H>0>p_A$; $H$ dislikes both outsiders and $A$ likes both.
The two outsiders have opposite reciprocal singleton signs. If
$$
 D_A\le |p_A|/1.78\quad\hbox{or}\quad
 D_A>\max(|p_A|,100G_{A2},100G_{A3}),
$$
every positive choice of the other three factors and the two pair
gains works at every strict hard singleton magnitude. The result
includes arbitrary signed own levels. Only the indicated bounded
interval in this one physical gain is left by these tests.

The universal return already applies outside the displayed exact
4:20 polygon. Inside it, both $h_j>41$. The proper canonical sure
$A$ face (minimizing outsider 3 in these physical labels) has gain
per blank $(D_A/10)(1-360/h_3)>-.78D_A$. The native value of refusal
against a certain next-day stop by its hostile mate is at most
$p_A+D_A$. Thus the first bound funds this sure opening.

For the high branch take the same four aggregate contact equations as
in the two-ordered-solo proof. For a volunteer with $p_i,g_{ir}<0$
the field at a small negative mate odd $z$ is strictly positive:
both $z(p_i-D_i z)/(1+z)$ and each
$-(D_i z+g_{ir})$ are positive. At an upper edge strictly above
$\max_r|g_{ir}|/D_i$ the whole field is strictly negative.
The other volunteer has its old negative boundary fields. At a large
solo coordinate this latter field is strictly negative, uniformly over
the volunteer rectangle. Homotope only this latter field to $-1$.
The total degree is zero. Near blank use smooth volunteer elimination
as before. The [opposite-core degree computation](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#opposite-signs-at-the-two-core-entries)
gives $B>0$ and the outsider Schur minimum degree $+1$ on the surviving
hard branch in each of these columns; the volunteer derivative is
invertible. The blank has nonzero degree, giving a second root.
Each volunteer is strictly proper when $U+V>0$, since its field at
zero has a strict sign. If both solos vanish only $A$ can act, at
odds $p_H/D_H$; the clipped outsider comparisons give nonnegative
passive singleton against $A$ for each. Its own mate waits
indifferently and all outsider singleton joins against $A$ are
negative, so the signed solo completion applies in this case.

In the proper branch the odds $x$ of volunteer $H$, the mate of $A$,
are at most $\max_r G_{Ar}/D_A<.01$. Every outsider pair joining
sum is strictly negative: its $y$ coefficient is at most
$-4+h_jx<-4+3.6<0$, in addition to its negative $x$ term.
Order the disliking outsider first, obtaining the nonnegative outsider
continuations proved for W4/W7. Volunteer $H$ still has a positive
entrance and increasing values through the solo blocks. For $A$
the final pair quit offer is $(p_A+D_A)x/(1+x)>0$. The two outsider
singleton rewards are positive for $A$, so every conditional value
during the blocks is a convex combination of strictly positive
receipts and that strictly positive terminal pair value. Both solo
blocks may therefore be subdivided enough to cover every original
volunteer quiet comparison, regardless of singleton ratios. Active
contacts and all other comparisons persist, and the two proper
volunteers supply the original signed equilibrium target.

There is a sharp lower obstruction on the proper branch of this ordered
schedule. For any finite number of solo subdivisions, consider the
last nonblank solo before the pair. Its actor is an outsider $r$ with
strictly positive joining increment $d_A(r)$. If $A$ waits, the
necessary quiet inequality in odds $s>0$ is
$d_A(r)s\le Q_A$, where the next pair's prescribed value for its
proper volunteer is the quit offer
$Q_A=(p_A+D_A)x/(1+x)$. Thus when $D_A\le|p_A|$ this
inequality fails strictly for every $x>0$ and every subdivision.
Interchanging the two outsiders or changing their positive odds has
no effect on this obstruction. In the same interval the canonical
sure-$A$ test can continue to hold pointwise up to
$D_A\le |p_A|/[1+(360/h_3-1)/10]$, with equality included,
by its displayed exact gain. The gap to $|p_A|$ persists strictly at
each $h_3<360$. These statements concern the specified two constructions.

The two obstructions can occur on the **same original table**. Fix any
strict hard singleton matrix of these three columns and any interior
point of the exact polygon. Set own singleton levels to zero and
$D_A=|p_A|$. For every rival coalition $S$ of size at least two
set the passive receipt of $A$ to $\max(0,-d_A(S))$. At any refusal
history $A$ can quit immediately and receive at least zero for every
realized rival set. This includes the empty set, the hostile mate
alone (receipt $p_A+D_A=0$), and either favorable outsider alone.
The exact support enumeration in the polygon section makes every
induced-rival Nash opening with sure $A$ have strictly negative
joining mean. The refusal guarantee of zero rules all of them out.
For the other three owners keep the higher passive receipts zero and
increase each owner's joining factor until its strictly negative
maximum opening mean falls below its finite Never guarantee.
The induced rival Nash conditions depend on the signs of rival
joining means and are unchanged by any positive row multiplication.
Changing $A$'s passive receipts likewise leaves them unchanged. Thus
the three other exclusions and the last-solo obstruction hold together.

For $0<D_A<|p_A|$ the same receipt choice guarantees at least $p_A+D_A$
by immediate stopping for all rival actions. A certain next-date stop
by $H$ caps both actions by $p_A+D_A$, so this is the exact optimal
refusal punishment in those monetary rows. For each fixed interior
point compactness gives a strict negative maximum over sure-$A$
openings at $D_A=|p_A|$. Continuity in that one row factor gives a
nonempty one-sided interval below $|p_A|$ with the same simultaneous
exclusions, choosing the higher passive receipts as above. This
construction establishes a limitation of these particular producers.

### A positive-own W3 table with three proper stationary owners and no smaller stationary support

Take physical labels $(H,A,2,3)=(0,3,1,2)$ in the printed W3
representative. In physical order the centered singleton matrix is
$$
 G=\begin{pmatrix}0&2&-1&-1\\-2&0&1&2\\-1&2&0&-1\\-1&-1&2&0\end{pmatrix}.
$$
Set all own levels to $+1$. Use $h_2=h_3=250$, the reference joins,
and row factors $(10000,1/5,100,100)$. Thus $D_A=2=|p_A|$.
Use odds $(1,1,1/1000,0)$. For each active owner $i$, let $b,c$ be
the other two active owners; $z_b,z_c$ their displayed odds. Set
$$
 T_i(bc)=
 \frac{[d_i(b)z_b+d_i(c)z_c+d_i(bc)z_bz_c]
             (z_b+z_c+z_bz_c)-G_{ib}z_b-G_{ic}z_c}{z_bz_c}.
$$
These three receipts are positive: the bracket equals respectively
$10000(10-99/1000)$, $(10-9/1000)/5$ and $22600$. The second price
exceeds 3000, so also exceeds $-d_A(H2)=2$.
Set $T_3(HA)=100000$. Of the remaining higher native passive
receipts set $T_A(S)=\max(0,-d_A(S))$ and set all others zero.
Restore each row's own level on every nonempty outcome.

The price equations are precisely the stationary contacts $L=(B-1)D$
from the opening section. For the quiet outsider $D\le22600$,
$B-1=3.004$ and $L\ge99998$. Thus it strictly waits. For all
four owners the rivals stop with positive recurring probability, and
the native profile delivers an original signed uniform payoff. This
uses the usual stationary support-three producer on the given inputs.

AllNever permits a unilateral stop for $+1$. In the open polygon
all sure openings fail as above. More explicitly, the two-volunteer
mixed face on either sure outsider has gain $-35$ per blank, and
the canonical volunteer faces have gains $-.44$ times their owner
factor per blank. In the other rival products in the support
enumeration either the quiet rival fails or absorption leaves no
blank and the sure owner's actual gain is negative. The sure $A$
has refusal guarantee zero in native units by immediate quitting.
The other rows obtain at least $-2$ in native units by Never
(including no absorption). This exceeds their respective per-blank
gains. These bounds use the actual specified prices.

For a stationary proper single donor $f$ every waiting owner $i$
needs $G_{if}\ge z_f d_i(f)$. Either outsider donor violates this
for $H$, and donor $H$ violates it for $A$. Donor $A$ requires
$z_A\le2/100000$ from $H$ but $z_A\ge1/400$ from observer 3.
For two proper donors $i,b$ each requires $z_b=G_{ib}/d_i(b)>0$.
The only eligible pair is $A,3$, giving $z_A=1/400$, $z_3=10$.
The quiet $H$ then has $L=2/400-10<0$ and strictly positive joining
sum (in base units $10/400+10-10(10/400)>0$). Thus two owners
never suffice at this benchmark within the stationary class. The
last nonblank outsider-solo obstruction also applies. This comparison
makes no assertion about stationary supports of size four or other
nonstationary schedules.

### A three-proper branch sweeping the active observer's entire pair-price axis

The triple construction admits a direct producer from inequalities on
raw receipts. Work on any of the above W3/W8/W16 physical signs
with $G_{2A}>0$, and use active owners $H,A,2$. Write $z$ for
observer 2's odds, $y$ for $A$'s and $x$ for $H$'s. In volunteer
row $i$, abbreviate the positive mate and observer joins to $D_i,E_i$,
the negative mate-plus-observer join to $-B_i$, the mate and observer
singletons to $p_i,g_i$, and its passive mate-plus-observer price
to $T_i$. Its contact is $F_i(w,z)=0$ for mate odds $w$, where
$$
 F_i(w,z)=[(D_i-B_i z)w+E_i z](w+z+wz)-p_iw-g_i z-T_i wz .
$$
Put $d=D_H/B_H=1/10$, $w_0=p_H/D_H>0$. Assume
$g_A>E_A d$ and $D_A>B_A d$. The reference joins always give
the second condition. Take $T_H$ sufficiently high that
$F_H(w_0,z)/z<0$ on $0\le z\le d$ (use its continuous extension
at zero) and $E_H d(1+d)-p_H-T_H d<0$. These are finite explicit
linear tests: the first quotient is affine in $z$ with coefficient
of $T_H$ equal to $-w_0$. Take $T_A$ sufficiently high that
$F_A(a_{21}/h_2,d)<0$, where $a_{21}=20$ at the reference.
The three remaining joining factors are arbitrary positive under these
tests and $G_{2A}>0$.

For $0<z<d$ the upward quadratic $F_H$ has exactly one root
$y>w_0$, continuous and simple. It tends to $w_0$ at zero and to
infinity at $d$ by the strictly negative limiting linear coefficient
and strictly positive constant at $d$. More explicitly the larger
root diverges by the quadratic formula. The upward quadratic $F_A$
has a negative constant $z(E_A z-g_A)$ and hence one positive
simple root $x$, tending to zero at zero and to some
$x_d>a_{21}/h_2$ at $d$. The active outsider's contact is
$$
 [(h_2xy-a_{20}x-a_{21}y)K_2](x+y+xy)
       -G_{2H}x-G_{2A}y-T_2(HA)xy=0 .
$$
At zero its limit is $-K_2a_{21}w_0^2-G_{2A}w_0<0$.
At $d$ the coefficient of $y^2$ tends to
$K_2(h_2x_d-a_{21})(1+x_d)>0$. Thus *every real* $T_2(HA)$
has an interior contact. Choose its least root (it exists by the
strict endpoint signs). None of the quiet owner's four higher prices
enters these equations. At this root its wait condition is the single
linear inequality $L_3\ge (B_3-1)D_3$. In particular for arbitrary
other quiet prices there is a finite lower threshold on $T_3(HA)$
because its coefficient $xy$ is positive. All nine higher active
prices involving the quiet owner are unrestricted. This yields an
original signed uniform payoff with any own levels. The argument
provides a raw unbounded family across the previously adverse
middle interval, while leaving prices on the unfavorable side of
the quiet owner's inequality open.

In fact the restriction $g_A>E_A d$ can be removed **for all four
independent joining factors**. Set $q=g_A/(2|p_A|)>0$ and add to the
lower price threshold on $T_A$ the requirement
$F_A(qz,z)/z<0$ on $0<z\le d$. This is finite: at $T_A=0$ the
quotient is a polynomial in $z$, with value $-g_A/2$ at zero.
Changing $T_A$ subtracts $q z T_A$. Thus any upper bound on the
absolute derivative of the initial polynomial over $[0,d]$, divided
by $q$, suffices. Now take the larger root of $F_A$ throughout;
strict negativity at $qz$ and positive leading coefficient make it
simple and greater than $qz$. Its limit at zero is zero because the
other root tends to $p_A/D_A<0$. At $d$ it exceeds $a_{21}/h_2$
by the same additional pointwise price test. The remaining proof is
unchanged. Neither the $250$ calibration nor an upper bound on either
positive pair gain is used for this unbounded-price family.

### Two observer pair prices bound the exterior before all singleton and other price data

This criterion applies at every singleton matrix with the earlier
volunteer-rectangle sign pattern (including the 96 role-labeled
words), with independently prescribed positive joining magnitudes.
Use the sure-observer openings from the optimal rectangle section.
If either $\ell_j\le0$ the previous sure test applies. Otherwise,
write $a_{j0},a_{j1},m_j>0$ for the unscaled singleton joining losses
against each volunteer and the other observer. Keep the positive
pair join $h_j$ and row factor $K_j$. Let $X,Y$ be the maximal
ratios $\ell_j/a_{j0},\ell_j/a_{j1}$ respectively, as in (3).
Define
$$
 C_j=(1+X)(1+Y)(1+h_jXY/m_j)-1,\qquad
 U_j=K_j(h_j C_j-\ell_j),\quad L_j=-K_j(h_j+\ell_j).
$$
If either observer's passive price $T_j(HA)\le L_j$, or if
**both** $T_j(HA)\ge U_j$, the original game has a uniform payoff.
Thresholds precede the singleton matrix, signed own levels, volunteer
scales and all fourteen other higher passive prices. Only the
corresponding observer factor enters a threshold in original monetary
units. The original all-sixteen-price result in the introduction
places restrictions on the joining directions. Here any adverse
joining magnitudes in the indicated rectangle sign pattern are
allowed. A row already passing the old corner test (3) may be
omitted entirely from the upper tests.

For each observer, refusal followed by a certain rival coalition
$S\ne\varnothing$ caps its native payoff by its passive receipt
plus $\max(0,d_j(S))$. Failure of this sure completion thus gives
strict lower bounds $P_j(S)>-K_j\ell_j$ for all $S\ne HA$, because
all those joins are negative. For $S=HA$ it gives exactly the lower
threshold above. The certain one-date punishment reaches absorption
against every deviation. This argument controls even the singleton
receipts of the observer and needs no monetary bound selected after
the other fourteen prices.

On either exterior edge consider volunteer odds $x,y$ and observer
mate odds $t\ge0$. The signed stationary wait field is
$F=P-D(B-1)$ where $B=(1+x)(1+y)(1+t)$ and $P,D$ are the
weighted native passive and joining sums. At least one volunteer
has positive odds on either edge, giving the strict inequality
$$
 F>(T_j(HA)+K_j\ell_j)xy-(D+K_j\ell_j)(B-1).
$$
Since $a_{j0}x+a_{j1}y\ge\ell_j$ on each edge and every
mate-containing join is negative,
$D+K_j\ell_j\le K_j(h_jxy-m_jt)$. If $D+K_j\ell_j\le0$
the earlier stationary refusal test already gives $F>0$.
Otherwise $t<h_jXY/m_j$ and $B-1\le C_j$; the upper price
threshold implies $F>0$. A sure mate forces waiting by all
mate-containing joins being negative. Thus both observers strictly
wait on both outer edges and both volunteer axis endpoints, exactly
the hypotheses used in the original rectangle degree proof. The
same signed solo, boundary homotopy and same-table blank-index
conclusions apply, including singleton ties by the earlier closure
argument. This proves inclusive endpoint coverage.

On the triple branch alone a high quiet threshold *cannot* precede
the active price in the open reference polygon. Fix the other prices.
As $T_2(HA)\to+\infty$ every contact on the graph must approach
$z=d$ (at zero the price goes to negative infinity). There
$y\to\infty$, $x\to x_d>20/h_2$. The necessary quiet price
divided by $T_2(HA)$ tends to
$$
 \frac{K_3(1+d)[h_3 x_d-4-d(1+x_d)]}{K_2(h_2x_d-20)}.
$$
Indeed the quiet joining sum divided by $y$ tends to the bracket
times $K_3$, its blank denominator divided by $y$ tends to
$(1+x_d)(1+d)$, and the non-$HA$ passive terms grow at most
linearly in $y$. The numerator bracket is strictly positive:
$200h_3>41h_2+20$ and $d=1/10$ give positivity already at
$x=20/h_2$, and it increases thereafter. Thus the selected graph
alone needs unbounded quiet funding. Combining it with the two
universal exits produces a **single finite threshold on $T_3(HA)$
before every real $T_2(HA)$**, after the indicated volunteer prices
and other quiet prices are fixed. Only $L_2\le T_2(HA)\le U_2$
needs the graph. Strict endpoint signs put all roots for this compact
price interval on a compact interior portion of the graph, where
the required quiet price is bounded. Taking the maximum of this
bound and $U_3$ proves the claim without selecting a continuous root.

In this last whole-axis corollary the quiet threshold actually
precedes **all three other higher receipts of the quiet owner** as
well. When its sure opening is unfunded, $P_3(S)>-K_3\ell_3$ on
all non-$HA$ subsets by the same certain-coalition test. Therefore
the quiet threshold needed at a compact graph contact is at most
$(D_3+K_3\ell_3)_+(B_3-1)/(xy)-K_3\ell_3$.
This continuous bound has a finite maximum since $xy$ stays positive
on the compact contact set. The nine higher prices in the active rows
involving the quiet owner still never enter. Thus the two volunteer
pair prices and the quiet $HA$ price need lower tests, while the
other thirteen higher prices can all be prescribed subsequently.

For reference the monetary coordinates in the remaining mixed strip
can be further bounded on the reference polygon. Let
$J_H=\lambda_H(1-360/h_2)$ and $J_A=\lambda_A(1-360/h_3)$
be the two original per-blank canonical sure gains. Both induced
rival products are valid throughout that polygon. For either
volunteer $i$ and every nonempty rival subset $S$, certain refusal
punishment gives a uniform payoff whenever
$P_i(S)+\max(0,d_i(S))\le J_i$. In particular the two passive
mate-plus-2 entries $T_H,T_A$ used in the graph each exceed $J_i$
in a putative remaining game, since their joins are strictly negative.
This observation applies separately to the opposite observer-3
pair prices as well. Consequently, after the two observer exits,
a large observer-3 price can still be obstructed by a failed volunteer
lower test only in the finite intervals between $J_i$ and the stated
graph threshold for the corresponding mate-plus-2 receipt. Other
higher prices in the volunteer rows do not enter the graph.

### Small three-player contacts at one large observer pair receipt

There is a separate mixed-strip producer requiring only
$B_{Hj},B_{Aj}>0$, $M_{jj}<0<M_{kj}$, where
$B=-G_{CC}^{-1}G_{CL}$, $M=G_{LL}+G_{LC}B$,
$C=(H,A)$, and $L=(2,3)$. At fixed joining data and singleton
matrix admit arbitrary own levels. Fix just two higher prices,
$T_H(Aj)$ and $T_A(Hj)$. A sufficiently large $T_j(HA)$ gives
a uniform payoff before any of the other thirteen higher prices
are set. There is no lower or upper bound on those two fixed prices.
This applies with **either observer** on each of the six hard
positive-core columns of the earlier role census, by the
[Schur sign theorem](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior).
It uses no magnitude condition on the split singleton losses in
those six columns. For fixed four volunteer mate-plus-observer
prices, both potential upper cutoffs can therefore be selected
before the other ten prices; a failing observer-price pair belongs
to a bounded rectangle using the earlier certain-$HA$ lower exits.

Take observer $j$'s odds $z>0$, observer $k$ absent. Solve
$L_i-(B_i^{\rm blank}-1)D_i=0$ for the two volunteer odds near
zero. Here $B_i^{\rm blank}$ denotes the product of one plus rival
odds. The derivative in the two volunteer odds is exactly $G_{CC}$,
invertible, and the other derivative is $G_{Cj}$. Thus these odds
are $x=B_{Hj}z+O(z^2)$ and $y=B_{Aj}z+O(z^2)$, strictly positive
for small $z$. Only the two fixed volunteer prices enter. The exact
active observer price at this contact is
$$
 T_j(HA)=\frac{(x+y+xy)D_j-G_{jH}x-G_{jA}y}{xy}
 =\frac{-M_{jj}}{B_{Hj}B_{Aj}z}+O(1).
$$
The positive coefficient and continuity sweep every sufficiently
large real price. For a quiet $k$ with unfunded sure opening every
nonempty rival subset except $HA$ has passive receipt above
$-K_k\ell_k$; the $HA$ receipt exceeds $-K_k(\ell_k+h_k)$.
Hence its true stationary wait field, keeping the actual singleton
terms, is bounded below by $M_{kj}z-O(z^2)$ uniformly over all its
remaining prices. This is positive on one fixed small interval.
Every contact in that interval gives an original signed payoff.
The earlier exterior theorem at the cited source allows an arbitrary
other leaf but bounds both complete core rows at weighted scales.
Here all volunteer higher prices involving the quiet leaf are
uniformly free, by prescribing its absence. This comparison concerns
the hypotheses of the two constructions.

The opposite-core degree in W3/W8/W16 does **not** imply these entry
signs. At the printed W3 benchmark the exact matrices in the physical
order above are
$$
 B=\begin{pmatrix}1/2&1\\1/2&1/2\end{pmatrix},\qquad
 M=\begin{pmatrix}1/2&-1\\1&-3/2\end{pmatrix}.
$$
Neither column meets the two-sign test. In particular the explicit
three-proper benchmark above uses a different branch.

The seventh same-sign core chamber, printed **W14**, also satisfies
both leaf-column sign tests on its hard branch: its core reciprocal
singletons are negative and both cores like both leaves. The joins
still use the same volunteer/observer role signs. The complete list
of printed applications for the base word is as follows.

| Column | Physical role order in printed labels | Printed word |
|---|---|---:|
| W2 | $(1,3,2,0)$ | 6424101 |
| W4 | $(0,3,2,1)$ | 1639724 |
| W7 | $(1,3,2,0)$ | 6424101 |
| W9 | $(0,3,1,2)$ | 1639724 |
| W10 | $(2,1,3,0)$ | 418323 |
| W14 | $(2,3,0,1)$ | 50594870 |
| W20 | $(0,3,2,1)$ | 1639724 |

Each row also covers the sixteen role-fixed choices of the two
volunteers' joins against both observers with or without their mate.
The numerical words are obtained by permuting endpoints of
`cube(4)` edges in the earlier census. At fixed singleton and
joining data the small-root argument is uniform when the two
volunteer prices range in any compact set, by the implicit function
theorem with those prices as parameters. In the strict three-ratio
interior the canonical sure-volunteer openings give finite lower
bounds on these two prices by certain-coalition refusal. Thus a
surviving sequence with $T_j(HA)\to+\infty$ must have the maximum
of $T_H(Aj),T_A(Hj)$ tending to positive infinity. This assertion
also holds along every subsequence on which the observer price
diverges.

### Separating the pair date removes all fourteen other prices

On **every hard singleton matrix in the six positive-core columns**
of the preceding table, with any fixed positive joining magnitudes
in the displayed role words and arbitrary own levels, there are
finite intervals $[L_2,V_2]$, $[L_3,V_3]$ chosen **before all
sixteen higher passive receipts** such that every table outside
their product has a signed uniform payoff. The lower exits hold
at equality and the upper constants can include equality. Either
leaf can control either upper exit independently of the other
fifteen prices. This includes arbitrary simultaneous growth of
the volunteer prices. The same holds in the negative-core W14
column provided $p_i+D_i>0$ for both volunteers. If either
$\ell_j\le0$ the existing sure exit already solves every table.

Fix active observer $j$ and quiet observer $k$. Repeat a date with
only $H,A$ proper at respective odds $x,y$, followed by a block
with only $j$ active at aggregate odds $t$. Write $p_i=G_{im}$,
$D_i=d_i(m)>0$, $g_i=G_{ij}$, $w$ for the mate odds.
A proper volunteer receives pair quit offer
$Q_i=(p_i+D_i)w/(1+w)$. Its required entry value on the solo
block is $D_i w$. These agree through renewal exactly when
$$
 w(p_i-D_i w)/(1+w)=t(D_iw-g_i).
$$
The implicit function theorem at $(w,t)=(0,0)$ gives positive
mate odds $w=-g_i t/p_i+O(t^2)$. Thus $(x,y)/t\to
(B_{Hj},B_{Aj})=(b_H,b_A)>0$. These two contacts see **no higher
passive price**. On its solo block the active observer has native
value zero, and its value at the pair date is also zero exactly for
$$
 T_j(HA)=-G_{jH}/y-G_{jA}/x
        =-M_{jj}/(b_H b_A t)+O(1).
$$
Since $M_{jj}<0$ this continuous price function takes every
sufficiently high value on any sufficiently short positive interval.
On the pair $j$ strictly waits: its joining sum is
$d_j(H)x+d_j(A)y+d_j(HA)xy<0$ for all small positive $t$ since
both singleton joining increments are negative.

All conditional values for each volunteer throughout the solo block
lie between its entry $D_iw>0$ and exit $Q_i>0$. Indeed the value at
any subtrial is a convex combination of the singleton receipt $g_i$
and $Q_i$ with remaining survival between $1/(1+t)$ and one. The
entry and exit bound this entire line segment, whichever endpoint
is larger. With $n$ equal subdivisions each subtrial's odds are
$s=(1+t)^{1/n}-1$. Take $n$ finite so $d_i(j)s<\min(D_iw,Q_i)$
for both volunteers. At every solo subtrial they now strictly wait
since the subsequent native value exceeds their joining sum.
The active $j$ stays indifferent throughout its own block at zero.

Here is the uniform check for omitted observer $k$. A failed
sure-$k$ punishment by $HA$ gives $T_k(HA)>L_k$, with $L_k$ as
in the preceding section. No other higher passive receipt of $k$
ever occurs. Let $W=(1+x)(1+y)$ and replace $T_k(HA)$ by $L_k$
for a lower bound on every prescribed conditional value of $k$.
The resulting pair entry and block entry are exactly
$$
 V=\frac{(1+t)(G_{kH}x+G_{kA}y+L_kxy)+G_{kj}t}
             {W(1+t)-1},\qquad
 U=(G_{kj}t+V)/(1+t).
$$
Both tend to $M_{kj}/(1+b_H+b_A)>0$. Every subtrial value is
between them by the same surviving-block formula. On the pair
and on each subtrial $k$'s fixed joining sums tend to zero
uniformly in $n$ (each $s\le t$). A sufficiently small $t$ thus
pays all its quiet tests before any passive receipt is specified.
Higher prices above the reference only increase the prescribed
continuation at every phase. Even if each of the other higher
prices tends to negative infinity nothing changes in this bound.

The contacts and inequalities are at every phase, including the
last subtrial and the next pair. Iterated one-step replacement
therefore caps every pure stopping deadline and hence every
behavioral deviation. For each owner the probability that all its
rivals survive a whole period is strictly below one, independently
of its own deviations. The geometric tail passes the terminal
inequalities to the fixed original signed uniform payoff. No
uniform lower bound on absorption over the input family is needed.

The general pair-and-two-solos source proves aggregate contacts but
imposes additional conditions on off-slot incentives. The branch here
sets one solo absent, uses the strictly positive off-diagonal Schur
entry to pay that owner's every phase, and subdivides the other solo.
The earlier bounded four-price W9 construction requires negative
crossed singleton joining increments in each core row; both are
positive here. Neither construction is needed as an assumption.

The horizontal and vertical upper tails need not meet at a common
continuation. In the two constructed small-block families the active
leaf has value zero at every phase and its quiet mate has value
bounded away from zero at every phase. Swapping their roles gives
disjoint sets of original native phase values even on the same
high/high table. A transfer using a common continuation would need
another family or a finite-odds endpoint. The boundary result
[for one calendar's solved prices](ASTRA_UNRESTRICTED_FIN4__WHICH_PRICES_ONE_W14_CALENDAR_CAN_SOLVE.md)
allows different sequences on a crossing. It does not identify
the two upper-tail continuations.

### Zero terminal volunteer offers are admissible in the uniform limit

The one-solo W14 upper exits hold at $p_i+D_i=0$ as well as at
positive values, provided both volunteers satisfy $p_i+D_i\ge0$.
The [W3 active-observer upper exit](FIN4_GLOBAL_MIDDLE__BOTH_OBSERVERS_ACTIVE_AT_A_LARGE_W3_PAIR_PRICE.md)
likewise holds at $p_A+D_A=0$. This gives a signed uniform payoff
on the exact W3 scale $D_A=|p_A|$, where the last-solo obstruction
excludes every exact finite subdivision with one recurrent proper
volunteer pair and a nonempty final outsider solo. The two statements
use different equilibrium requirements at the finite subdivisions.

Fix a physical aggregate root from either construction. Subdivide each
positive solo block into $n$ equal survival factors. The original
entrance payoff vector is independent of $n$ because the aggregate
first-exit probabilities, rewards and cycle survival are exactly
preserved. Each volunteer's prescribed conditional values throughout
the blocks are nonnegative. For the one-block construction this
follows by interpolation between $D_iw>0$ and $Q_i\ge0$. In the
W3 two-block construction the endpoint-zero owner has positive
singleton awards on both intervening blocks and terminal value zero.

Let $s_n$ be the largest subtrial odds and
$c_i=\max_r(d_i(r))_+$. At any volunteer solo-phase deadline the
native return from stopping immediately exceeds the prescribed
conditional value by at most $c_i s_n$, since its successor is
nonnegative. At every earlier date a player switching to wait gets
exactly the prescribed current value if it resumes the profile on
survival: it was either already waiting, or mixing at an exact
contact. Iterating through the dates strictly before the deadline
leaves only its single stopping comparison, weighted by survival
probability at most one. Truncation and geometric rival survival
give the same conclusion for the Never deadline. A behavioral
replacement on the unique unabsorbed history is a mixture of these
deadlines. The other owners satisfy their previous exact comparisons
(or the same bound when a second volunteer is at equality).
Hence the terminal regret is bounded by $\max_i c_i s_n\to0$.
Iteration does not charge this error at every quiet date.
For each fixed $n$ every deviation faces geometric absorption in
periods, giving uniform finite-horizon approximation as before.
Selecting $n$ after the accuracy retains the same target in the
original signed game.

### A root estimate across the middle of the unequal-scale 250 price plane

Use the published W9 $+3,-1$ singleton matrix and 4:20 directions,
$h_2=h_3=250$, arbitrary independent four row factors, own levels,
and all sixteen higher passive prices. In the only surviving scale
square $20/7<K_2,K_3<3$ let $X,Y$ be the positive caps of the two
volunteer odds, $p'=\max(X,Y)<7/80$, $P_*=1/X+1/Y$, $Q=1+p'$.
Write $T_-\le T_+$ for the two passive observer receipts at the
volunteer pair. The original game has a uniform payoff whenever
$$
 T_+\le P_*+\tfrac{3}{20}(P_*-T_-)_+.
$$
When $T_-\ge P_*$ the volunteer-only stationary endpoint already
solves the game regardless of $T_+$. In particular, failure requires
$T_-<P_*<T_+$ with the high excess more than 15 percent of the
low deficit. This extends the earlier four-date upper bound
$T_+\le P_*(1-p'/19)$. The argument applies to independently varying
volunteer factors, even at ratios far from the equal-scale interval
certificates.

Take a nonblank root of (4),(5), known to exist at all prices.
For one volunteer row write $Z=3/A$ for its mate's cap. Besides
the phase comparability of the mate odds $z_1,z_2$, their *slacks*
$Z-z_1,Z-z_2$ are within the same factor $Q$. Indeed (4) implies
$z_r\le(1+Z)z_{r+1}/(1+z_{r+1})$, so
$Z-z_r\ge(Z-z_{r+1})/(1+z_{r+1})$ in either order.
At $T=P_*$ the pair loss equals
$$
 E^*_r=x_r(1-y_r/Y)+y_r(1-x_r/X).
$$
Both summands, and the product $b_r=x_ry_r$, are within factor
$Q^2$ between phases. For every $T\le P_*$ the loss
$E_r=E^*_r+(P_*-T)b_r$ has the same comparability.

Suppose $T_-<P_*$, let $d=P_*-T_->0$, and put $s=t+u$.
The weak comparison for the lower-price leaf at any contact root
bounds three times the mate's solo odds below by
$(1+\text{mate odds})E_{-,a}+E_{-,b}/W_b$ in its proper phase
order $a,b$. Since $E_{-,r}\ge db_r$, $W_b\le Q^2$ and
$b_a,b_b$ are within factor $Q^2$, we obtain
$3s\ge 2db_r/Q^2$ for either $r$. For $r=a$ use
$1+Q^{-4}\ge2Q^{-2}$; for $r=b$ use $b_a\ge b_b/Q^2$.
A nonblank root cannot have $s=0$: (4) then forces each row's
two odds to be either zero or both at cap, and at any such
nonblank choice $E_{-,r}>0$, contradicting the weak comparison.
Both volunteers' odds are therefore positive.

Summing the two equations (4) for one volunteer gives
$$
 3\sum_{r=1}^2\frac{z_r(1-z_r/Z)}{1+z_r}
   =t(1+Az_1)+u(1+Az_2)\ge s .
$$
Applying phase comparability to $z_r(1-z_r/Z)$ gives the lower
bound $s/[3(1+Q^2)]$ at each phase in each volunteer row.
By the arithmetic-geometric mean inequality,
$$
 E^*_r\ge2\sqrt{x_r(1-x_r/X)y_r(1-y_r/Y)}
 \ge\frac{2s}{3(1+Q^2)}
 \ge\frac{4d b_r}{9Q^2(1+Q^2)} .
$$
If $0<T_+-P_*\le3d/20$, subtracting $(T_+-P_*)b_r$ from
$E^*_r$ still leaves at least $(Q^2/20)E^*_r$, since
$\tfrac{3}{20}\le4(1-Q^2/20)/(9Q^2(1+Q^2))$ for
$Q\le87/80$. The upper-price loss is at most $E^*_r$.
Thus either phase's loss is at least $1/20$ of the other and both
are positive. When $T_+\le P_*$ the previous positive comparability
gives the same conclusion directly. If $T_-=T_+=P_*$ the cap-pair
endpoint suffices. Equation (5) forces both solo odds positive when
both losses are positive. All actual four-date pair and mate-solo
comparisons now follow from the earlier $1/20$ argument. This proof
uses the phase contacts themselves, beyond intersecting previously
sufficient tests.

For comparison, combining the old lower-price estimate with the
actual pair-only endpoint alone already gives the uniform strip
$T_+-T_-\le(85/28-1/19)p'P_*$. Indeed the stationary endpoint
requires $T_j/P_*\ge1+D_j(X,Y)(X+Y+XY)/(X+Y)$. Bilinear
interpolation at the four corners of $[0,p']^2$ gives
$D_j(X,Y)\le-(17/16)K_j(X+Y)$ since $250p'\le175/8$.
Hence both stationary guards pass when
$T_-/P_*\ge 1-(85/28)p'$. The stated strip ensures that either
this inequality or the old four-date inequality holds. It covers
the whole equal-price line, which had its own earlier proof.

For an exact interior point take the physical volunteer caps
$X=3/100$, $Y=3/40$, equal observer factors $29/10$, and
$(T_2,T_3)=(50,-1)$ in the physical $4:20,20:4$ row order.
Then $P_*=140/3$ and $50-140/3<3(140/3+1)/20$. The preceding
wedge gives an original uniform payoff for all fourteen other
passive prices. The earlier four-date bound fails since $50>P_*$.
The only-volunteers stationary candidate fails in row 3: its
required price is exactly $31/2400>-1$. The simple earlier strip
does not apply either. At all remaining higher passive prices zero,
take own levels one. Each row's native Never guarantee is at least
$-1$. The canonical sure-observer gains are both $-203/200$.
The two canonical sure-volunteer gains are $-.44$ times their
own factors $4$ or $10$, both below $-1$. The exact support
enumeration in the polygon section excludes all other candidate
sure openings at this point. Thus a sure opening cannot fund the
displayed table. Stationary supports containing an observer have
not been eliminated here.

At the zero-remaining-prices member of the last example a stationary
triple also works. Put observer 2 quiet, observer 3 at odds
$z\in[.0085,.0086]$, and use $y$ the smaller root and $x$ the
larger root of the two volunteer quadratics from the earlier graph
section. The respective $(D,E,B)$ triples are $(40,4,40)$ and
$(100,10,1000)$, with $p=3,g=-1,T=0$ in both rows. Direct
substitution brackets $y$ in $[.0035,.0036]$ and $x$ in
$[.017,.018]$ throughout this interval: the $y$ quadratic changes
from positive to negative and the $x$ quadratic from negative to
positive. At $z=.0085$ the same substitutions bracket $y$ in
$[.003533,.003534]$ and $x$ in $[.017413,.017415]$; at $z=.0086$
use $[.003585,.003587]$ and $[.017176,.017179]$. These terminating
decimals are rational endpoints. The observer-3 wait field
$$
 -x-y-xy-(29/10)(-20x-4y+250xy)(x+y+xy)
$$
is positive on the first narrow rectangle and negative on the
second. The two continuous volunteer roots therefore give a
three-player stationary contact. On the full interval observer 2's
passive sum exceeds $-.018-.0036+3(.0085)>0$, while its joining
sum is negative since $250x<20$ and all mate-containing joins
are negative. This exhibits a second physical equilibrium and
precludes using this example to exclude all stationary producers.

### Two additional single-price exits inside the 250 observer rectangle

At every fixed choice of the four row factors in the same calibrated
250 family, a potential failure belongs to a bounded box in **four**
of the sixteen higher passive receipts, before the other twelve are
selected. The marked coordinates in physical labels $(H,A,2,3)$ are
$$
 P_2(HA),\quad P_3(HA),\quad P_A(H2),\quad P_H(A3).
$$
Every price outside any of the four intervals yields an original
signed uniform payoff regardless of all other higher prices. The
first two intervals come from the separated pair/solo theorem.
The last two lower bounds are the canonical sure-volunteer gains
$-.44\lambda_A,-.44\lambda_H$, by the certain mate-plus-observer
punishment. The new upper exits produce a proper stationary triple,
or an earlier sure opening. The four marked coordinates are specific;
there is no choice between two coordinates in either observer column.

It suffices to treat $j=2$, $k=3$, the other proof interchanging
$H,A$ and $2,3$. Assume the universal and scale alternatives failed,
so $20/7<K_j<3$ and each observer price is in its already bounded
interval. Let $x,y$ be $H,A$'s odds. With $j$'s odds $z$ and $k$
absent use the two volunteer quadratics $F_i(w,z)$ displayed above,
with $w$ the mate odds, $p_i=3,g_i=-1$. Their observer prices
are $T_H=P_H(A2)$ and $T_A=P_A(H2)$. Failure of the canonical
sure-$H$ and sure-$A$ punishments gives $T_i>-.44\lambda_i$.
For $z$ greater than both $D_i/B_i$ each quadratic has strictly
negative leading coefficient and strictly positive constant
$z(E_i z+1)$. It consequently has exactly one positive simple root
$w_i(z,T_i)$, continuous, decreasing in $T_i$ since the derivative
in $w$ at the crossing is negative. At fixed $T_i$, division by
$z^2$ gives the limit polynomial $(E_i-B_iw)(1+w)$ with simple
positive root $E_i/B_i$. The positive roots tend to this root, by
sign bracketing. At fixed finite $z$, the positive root tends to zero
as $T_i\to+\infty$, again by sign bracketing at every fixed $w>0$.

In this orientation $\lim y=1/100$ and $\lim x=1/10$. Choose
$y_c$ strictly between $1/100$ and $1/(20K_2)$, and $x_c>1/10$.
For all sufficiently large $z\ge z_0$ both roots are bounded by
these caps **before either volunteer price is set**, using monotonicity
and convergence at the two lower price bounds. Increase $z_0$ until
$D_k\le K_k(h_kx_c y_c-m_k z_0)\le-K_k\ell_k$, with $m_k=1$.
Then at every $z\ge z_0$ the absent observer strictly waits; if it
does not, stationary repetition of those same rivals funds its
canonical sure opening by the earlier stationary refusal lemma.

The active observer's required wait field depends on $x,y$ and its
own bounded price $T=P_2(HA)$ only:
$$
 f(x,y)=-x-y+Txy-K_2(x+y+xy)(-4x-20y+250xy).
$$
For $x=0$, $f(0,y)=y(-1+20K_2y)<0$ on $0<y\le y_c$.
At the origin, $f=-x-y+O((x+y)^2)$ uniformly in the compact $T$
interval. By compactness there is therefore a fixed $\eta>0$ with
$f(x,y)<0$ for all $0<x\le\eta$, $0\le y\le y_c$ and all these
$T$. At the single date-odds parameter $z_0$, $x=w_A(z_0,T_A)$
lies below $\eta$ when $T_A$ exceeds a fixed cutoff. No bound from
above on $T_H$ enters.

At the opposite end $z\to\infty$, the limit $(x,y)=(1/10,1/100)$
is the actual canonical sure-$2$ volunteer product. Its joining sum
is $-K_2\ell_2$. If $f(1/10,1/100)\le0$, repetition of that
volunteer product provides the stationary punishment for sure 2.
Otherwise $f$ tends to a strictly positive value at the *actual*
$T$. Starting from its strictly negative value at $z_0$, continuity
gives a finite zero on the two volunteer graphs. All three owners
then mix properly and $k$ strictly waits. Every unilateral
replacement faces geometric rival absorption. This proves the
physical equilibrium with the four independent row scales and signed
own levels, including all the stated price quantifiers.

For a numerical instance on the surviving side of the four-date wedge,
use the preceding $X=.03,Y=.075,K_2=K_3=2.9$, but now set
$P_2(HA)=100$, $P_3(HA)=-1$ and $P_A(H2)=2000000$.
All thirteen other higher prices can be prescribed arbitrarily.
After sure alternatives, take $z_0=10$, $y_c=.012$, $x_c=.13$.
At $T_H=-1.76$ the $H$ quadratic is negative at $w=.012$ for
all $z\ge10$: before the price term the joining factor is
$.48-.8z$, and
$F_H(.012,z)=(.48-.8z)(.012+1.012z)-.036+1.02112z$.
For $A$ at $T_A=2000000$ the joining factor at $w=.13$ is
$13-3z$, giving a negative quadratic for all $z\ge10$.
At $z=10,w=.0001$ its field is already negative, so $x<.0001$
at that endpoint. Before any choice of quiet prices the bound
$250 x_c y_c-10<-.35$ gives the quiet guard or a sure opening.
At the first endpoint
$$
 f(x,y)\le-(x+y)+100xy+2.9(x+y+xy)(4x+20y)<0,
$$
since $100xy\le .01y$ and $2.9(1.0001)(.0004+.24)<.70$.
At the canonical far endpoint its sign is positive since
$-.11+.001(100)+.35(2.9)(.111)>0$. Thus the stationary triple
or an earlier sure construction pays. The former four-date wedge
fails its price inequality and the only-volunteer product fails
at $P_3=-1$. At all other higher prices zero the same native Never
floor excludes every sure opening as in the preceding example, so
the triple actually occurs there. This is a projection bound on
possible failures; arbitrary changes to an active recipient's
unmarked passive receipts need not preserve a particular solving
profile.

### Many consecutive volunteer pairs and one observer solo

At the $+3,-1$ calibration consider a cycle consisting of $n$
consecutive proper volunteer-pair dates and a single proper observer
$j$ block of aggregate odds $t$. Let $i$ index the volunteer clock
whose odds are determined by its *mate's* row parameter $A_i$.
Put $\rho_i=A_i/(A_i+3)$, $N_i=\rho_i^n$, and let $p_i$ be the
clock's total private probability of acting during the pair run.
The consecutive pair contacts $A_i z_r=Q_i(z_{r+1})$ give
unconditional private masses $p_i(1-\rho_i)\rho_i^{r-1}/(1-N_i)$.
The remaining contact $Q_i(z_1)=A_i z_n(1+t)+t$ now gives exactly
$$
 t=\frac{3p_i(1-p_i-N_i)}
          {(1-N_i)(1-p_i)+3N_ip_i}.
$$
In particular $0<p_i<1-N_i$. Set $P_*=(A_H+A_A)/3$,
$c=1/(1+P_*)$ and
$c_n=c(1-N_HN_A)/[(1-N_H)(1-N_A)]$.
The probability of an exact $HA$ exit during the run is $c_np_Hp_A$
by summing the products of the two private masses. The active
observer's pair-run entry is zero precisely when
$$
 1/p_H+1/p_A=1+(1+T_j)c_n .
$$
Only the two observer pair receipts enter the financial contacts.

If $T_j>P_*$ the branch with both limiting private masses below one
gives the unique limiting values
$$
 p_H=p_A=p=\frac{2(1+P_*)}{T_j+P_*+2},\qquad t=3p .
$$
This is an algebraic contact, with independent volunteer scales.
It has actual finite-$n$ contacts at the **same exact price** for
every sufficiently large $n$. On a neighborhood of $t=3p$ the two
scalar equations for $p_i$ have continuous roots converging uniformly
to $t/3$, by the implicit function theorem at $N_i=0$. The resulting
price functions converge uniformly there to
$(6/t-1)/c-1$, strictly decreasing. Applying the intermediate
value theorem on any fixed small bracketing interval produces exact
finite contacts with $t_n\to3p$ (equivalently apply the implicit
function theorem to the last equation as well).

The following checks distinguish a true return from the limiting
price contact. In the limit, let $x_r,y_r$ be the conditional odds
on pair date $r$. For each volunteer the total conditional probability
of a *later* clock arrival, conditional on surviving date $r$, is
$(A_i/3)z_{ir}$ by the geometric formula. The active observer's
successor value at $r$ is therefore
$$
 -A_H x_r/3-A_A y_r/3+
 [1+c(1+T_j)] A_H A_A x_ry_r/9 .
$$
Subtract $D_j=K_j(-a_{jH}x_r-a_{jA}y_r+h_jx_ry_r)$ to obtain
its exact quiet guard at every pair. If the rates are distinct, the
slower clock $f$ has $A_f=\max A_i$; after division by its odds the
guard tends to $K_j a_{jf}-A_f/3$. Thus a *negative* coefficient
rules out this whole low branch for all sufficiently large finite
$n$, by first taking a fixed late date with strict loss.

Conversely suppose this coefficient is strictly positive and every
limiting pair guard is strictly positive for both observers.
For the inactive observer $k$ put
$$
 U=\frac{3t+(T_k-T_j)cp^2}{1+t-(1-p)^2},\qquad
 V=(T_k-T_j)cp^2+(1-p)^2U .
$$
These are respectively its entries on the solo and the pair run.
Assume $U,V>0$. All limiting strict guards then persist on the exact
finite contacts just constructed. To see uniformity in late date $r$,
the finite active observer's remaining private masses are
$(A_i/3)z_{ir}(1-\rho_i^{n-r})$. Their product term in its
successor value has nonnegative coefficient
$1+c_{n-r}(1+T_j)$, or is absent at $r=n$. Dropping that term
bounds the pair guard below by
$\sum_i(K_j a_{ji}-A_i/3)z_{ir}-K_j h_j x_ry_r$.
On this branch $z_{ir}$ is within fixed positive factors of
$\rho_i^{r-1}$ uniformly in $n,r$. Thus the positive slow
coefficient pays the full tail. For the quiet observer the future
arrivals have uniformly vanishing probability on late dates;
its continuation approaches the positive solo entry uniformly there.
The finitely many earlier dates retain strict inequalities by
convergence. Both volunteer successor values during the solo
interpolate between $A_i z_{in}>0$ and $Q_i(z_{i1})>0$; choose
sufficiently many subtrials for this finite $n$. The quiet observer
also stays positive at every subtrial. Bellman iteration and
geometric rival absorption give an actual signed uniform payoff.

There is an additional possible limiting branch: one $p_i$ tends to
one. Both cannot tend to one when $T_j>P_*$. The other stays in
$(0,1)$ by the reciprocal-mass identity, so $t$ tends to a limit
strictly below 3. The scalar contact for the first row then forces
$1-p_i=O(N_i)$, since otherwise $t\to3$. At date $\lfloor n/2\rfloor$
this volunteer consequently has odds tending to $3/A_i$ and its
conditional probability of acting later in the block tends to one.
The other clock's remaining probability tends to zero. On that
date each observer has successor value tending to $-1$, including
$k$ since the probability of reaching its later solo tends to zero.
Their necessary guards give $A_i/3\le K_j a_{ji}$ and
$A_i/3\le K_k a_{ki}$. Both inequalities together are exactly the
quiet-observer conditions at the sole-volunteer endpoint with odds
$3/A_i$. Hence if both original sole-volunteer tests failed this
branch cannot furnish equilibria along an unbounded sequence of $n$.

For a concrete obstruction set $A_H=200,A_A=400$, both $K_j=2.9$,
and $(T_2,T_3)=(250,0)$. These $A$ parameters index *clock* caps
$(3/200,3/400)$ as defined above. Both possible sole volunteers
fail at a weak-loss observer, and the slow coefficient is strictly
negative for either active observer (both $A_i/3>20K_j$). With
$P_*=200$ the 15-percent four-date wedge also fails. The
volunteer-only pair fails on row 3, whose pair joining gain is
$2.9(-20(3/200)-4(3/400)+250(3/200)(3/400))>-1$; its actual
wait threshold at these odds is positive. Observer 3 cannot be
the single active one in the long-run limit at its zero price,
because the reciprocal-mass identity would require its limiting
left side to be $1+c<2$. The preceding two limits exhaust every
subsequence of $n\to\infty$. Thus this table admits no
equilibria of the specified fully proper pair-run and one-solo
form for all sufficiently large $n$, with any assignment of the
other fourteen prices. This does not exclude bounded pair runs,
the interlaced two-observer calendar, or stationary equilibria.

For an attained strict example choose clock parameters $A_H=37$,
$A_A=35$, $K_2=K_3=29/10$, $j=3$ (the strong singleton loss
on $H$), $T_3=422/3$, $T_2=0$. Then $P_*=24$, $p=3/10$,
$t=9/10$, $c=1/25$, and the displayed formulas give $U>1.55$,
$V>.25$. The quiet observer's conditional pair values are
$$
 -m_H-m_A+(1+c)m_Hm_A+U(1-m_H)(1-m_A)
$$
at remaining private masses $0\le m_i\le p$. This decreases
in each $m_i$ and is therefore at least its initial value $V$.
Its pair joining sum is negative since $x_r\le x_1<.024$.
For the active observer the linear part of the guard is
$(58-37/3)x_r-y_r/15$. The geometric odds formula gives
$y_r/x_r\le(40/38)/(1-p)<1.51$, and the quadratic coefficient
$(20/3)(37)(35)/9-725$ is positive. This verifies the hypotheses
at every date with no numerical search. At these exact prices all
sufficiently long runs admit signed uniform payoffs, before the
fourteen other prices are set. The 15-percent wedge fails, and
the quiet row 2 requires a strictly positive price at the
stationary volunteer-only caps $(3/37,3/35)$.

A shorter calendar works here too. In the one-pair, one-solo
sweep let $.014\le x\le.015$, $y=1/(422/3-1/x)$.
The sign of $R_{37}(x)-R_{35}(y)$ is negative at the first
endpoint and positive at the second, by direct substitution.
Its zero gives common $t>.02$ with $3t/(1+t)>x+y$; this pays
the omitted observer under the one-solo test. The long-run
example distinguishes the four-date wedge and the volunteer-only
endpoint, without establishing a need for many dates on this table.

### At the mixed table every one-solo length fails and two solos suffice

Strengthen the obstruction at $(A_H,A_A)=(200,400)$,
$K_2=K_3=29/10$, $(T_2,T_3)=(250,0)$. For **every integer $n\ge1$**
the $n$ fully proper consecutive pair dates followed by a single
proper observer solo block fail, including all finite subdivisions
of that block. On the very same data the interlaced four-date
schedule (4),(5) gives a signed uniform payoff before any of the
fourteen other higher prices or signed own levels are chosen.

For the negative result write $r_i=(1-N_i)/p_i-1>0$. The price
and the two volunteer contacts become
$$
 (1-N_A)r_H+(1-N_H)r_A=(T_j-P_*)c(1-N_HN_A),\qquad
 t=\frac{3(1-N_i)r_i}{(1+r_i)(r_i+4N_i)}.
$$
Thus $T_j>P_*=200$ is necessary at every finite length: only
$j=2$ is possible. Put $d=50/201$ and parametrize the entire
closed segment by $r_H=v d(1-N_HN_A)/(1-N_A)$,
$r_A=(1-v)d(1-N_HN_A)/(1-N_H)$, $0\le v\le1$.
Let $s=(1-p_H)(1-p_A)$ and $e=c_np_Hp_A$.
The true quiet observer's first pair-entry value is
$V=[3ts-250(1+t)e]/(1+t-s)$. At the last solo subtrial its
next value is $V$, so $V\ge-K_3t$ is necessary whatever the
subdivision. On the first pair it must satisfy
$(1+x)(1+y)V\ge D_3(x,y)-x-y$, with first odds
$x=(1-\rho_H)/(\rho_H+r_H)$ and $y=(1-\rho_A)/(\rho_A+r_A)$.
For $1\le n\le999$ the [exact dyadic verifier](../experiments/CONSTRUCTIVE_FIN4__ALL_LENGTHS_ON_THE_MIXED_250_TABLE.py)
covers each full parameter segment, discarding a closed subinterval
only when the two volunteer contact ranges are disjoint or one of
these necessary guards fails strictly. It terminates with 19,185
tested intervals at maximum depth five.

For $n\ge1000$ take $r=\lfloor n/2\rfloor$, $m=n-r$.
The exact integer powers checked by the verifier give
$\rho_H^{499}<1/1000$, $\rho_A^{499}<1/40$.
At least one $r_i>.12$ by the price equation. Its current odds
$(1-\rho_i)\rho_i^{r-1}/(r_i+\rho_i^r)$ are less than $1/600$.
The active observer's guard at this pair equals
$$
 (4K_2-b_H)x+(20K_2-b_A)y+
 [(1+251c_m)b_H b_A-250K_2]xy,
 \qquad b_i=A_i(1-\rho_i^m)/3 .
$$
Here $b_H-4K_2>54$, $b_A-20K_2>54$, and
$c_m<1/190$. The quadratic coefficient is below $21000$;
hence the guard is less than $(-54+21000/600)(x+y)<0$.
This proves the exclusion at every remaining length.

For the positive result the verifier uses an explicit rational
six-dimensional cube of radius $10^{-9}$ for (4),(5) with both solos
positive. The inverse of the exact central Jacobian preconditions
the polynomial equations after clearing their positive denominators.
Outward interval derivatives give a contraction taking the cube
strictly into itself. Both observers' pair joining sums are negative,
both losses on both dates positive and both true mate-solo guards
strict. The volunteer odds/solo odds bounds checked there fund their
two wait comparisons. Consequently the cycle is an exact terminal
equilibrium and has geometric absorption under every unilateral
replacement. The center is approximately
$(.001065175,.003005923,.001066784,.003007391,.002713258,.002178871)$
in the order $(x_1,y_1,x_2,y_2,t,u)$. The proof addresses this
specific calendar distinction. Stationary equilibrium is not excluded.
