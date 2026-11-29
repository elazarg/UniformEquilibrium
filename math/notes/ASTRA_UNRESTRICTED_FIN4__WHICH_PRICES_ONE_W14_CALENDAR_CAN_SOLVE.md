# Which prices one W14 calendar can solve

Fix any original hard W14 table, all 44 higher rewards and all four signed
own levels. Use the printed labels, with core recipients 0 and 1 and observers
2 and 3. Suppose the original table fails to have a uniform-equilibrium
payoff. Write `Z` for its finite exit rewards centered at own singleton.
For each core recipient \(h\) add \(p_h\ge0\) to its receipts on exactly
\(23\) and \(23h\). Exactly four of the 44 higher entries receive
payments. The other 40 keep their original values.

Let a sequence solve a price if its prescribed private clocks are each
finite almost surely and its four unrestricted terminal regrets tend to
zero there. Certain rival absorption makes the subtraction of the four
own levels legitimate for every deviation. Compact payoff selection yields
a fixed ordinary uniform-equilibrium target on each solved signed table.
[Terminal payoff selection](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)

**Prices of one sequence.** If an actual sequence solves any nonnegative
price \(p\), pass to a subsequence as below. Its prices of solution in the
whole nonnegative quadrant form a Cartesian product \(J_0\times J_1\).
For each core recipient \(h\) precisely one of the following holds.

* If the limiting probability that \(h\) participates in the first exit
  is positive, \(J_h=\{p_h\}\). Changing its price by any fixed amount
  causes limiting regret at least a positive constant times the absolute
  change on this very sequence. For a raise the slope is exactly the
  probability of the marked rival exit missed by the assigned clock.
* If that participation probability is zero, \(J_h=[a_h,\infty)\)
  for some \(0\le a_h\le p_h\). A formula below computes its endpoint
  from the rival deadline offers on the sequence.

Both observers have uniformly positive first-exit incidence. Consequently
the two intervals distinguish exactly two, three and four participating
players on the selected sequence. The set of prices admitting at most
three first quitters is a union of horizontal and vertical closed rays
and upper quadrants, taken over solving sequences. The set admitting just
two is an upper set. These descriptions concern the same matched changes
starting from the putative failure. Distinct sequences may solve a price
with different numbers of participants.

**A single boundary price.** There is a solved price approached by
unsolved prices with the following alternative. Either a solving sequence
has *equal* limiting original regrets for 0 and 1, each at least the
original four-finite gap, or there are two solving sequences at this
same price with opposite strict orderings of those original regrets.
Every positive original regret here can be realized, up to vanishing
error, by advancing the assigned private draw. The other two players
obey all original responses. The marks and Never comparisons below hold
on each individual sequence. Their numeric values may differ across
sequences. In the equal-regret case both profitable replacement tests
exist on the same sequence at the same accuracies.

## Facts at every solved price in the quadrant

Write \(g>0\) for the original infimum of maximum four-finite regret.
The price-dependent infimum is continuous, since every player's regret
changes by at most the absolute change in its coordinate price. Every
sufficiently large price in the quadrant is solved by the stationary
exterior. The original W14 argument gives three properties on each
solving sequence, also on any suffix of joint reach bounded below.

1. Conditional first-exit probability of exactly \(23\) stays bounded
   below, and some single date carries a positive conditional floor on
   that exact coalition.
2. The four hazards at the initial date of any such suffix stay bounded
   away from one.
3. Every player's priced Never offer approaches its priced full cap.

Although stated for the upper boundary, the proof of these properties
uses only a solved price, a bounded price box containing it and the
positive original gap. Indeed all nonnegative prices exclude every
singleton interval and physical sure opening by downward transfer to
the failing table. Returning from any solved price to zero leaves an
original gain at least \(g-o(1)\) at a priced owner, and therefore a
marked rival exit after its best original deadline. Positive restart
reach and the absence transfer give property 1. The sure-opening
exclusion gives property 2. Repeating the marks with positive joint
survival and testing dates later than these marks proves property 3.
These are the same conditioning, deleted-clock and repeated-date
arguments with no change to the payoff table at a restart.
[W14 proof and uniform constants](ASTRA_GLOBAL_CLASS_RETURN__A_THREE_PLAYER_EQUILIBRIUM_AFTER_THE_SHARED_W14_OPENINGS_STOP.md#two-actual-sole-debtor-laws-with-recurring-exits-by-23-at-any-w14-failure)

## A participating recipient loses under either price change

Write \(D_i\) for the four independent clocks. For \(h\in\{0,1\}\) and
the other core player \(k\) set

\[
 K(d)=\Pr(D_2=D_3<D_k,\ D_2\le d),\quad
 \bar K=\mathbb E K(D_h),\quad
 \Delta=K(\infty)-\bar K.
\]

All four-finite clocks have finite rival dates. The first two expressions
are exactly the coefficients of the price in the deadline and prescribed
payoffs. Moreover \(0\le\Delta\le I\), where \(I\) is the first-exit
incidence of \(h\). Indeed a missed mark requires \(D_h<D_2=D_3<D_k\),
which makes \(h\) first alone.

Let \(d_h(s)\) denote this calendar's row regret at coordinate price
\(s\). After extraction the incidences and \(\Delta\) converge, and these
nonnegative convex 1-Lipschitz functions converge locally uniformly for
each row. Boundedness at the solving price suffices for this extraction.
For each \(u\ge0\) the limiting regret at \(p_h+u\) equals
\(u\lim\Delta\). The upper bound uses \(K(d)\le K(\infty)\) for every
deadline. The lower bound tests Never, optimal at \(p\) in the limit.

Suppose along the sequence \(I\ge\delta>0\). Cut through the first date
\(t\) at which cumulative first incidence of \(h\) reaches
\(\delta/2\). Joint reach before that date is at least \(\delta/2\),
since at least that much incidence remains from that date onward.
Property 2 bounds reach through the date positively below. Property 1 on
the surviving suffix supplies a later date \(j>t\) whose *unconditional*
probability of prescribed exact \(23\) is at least \(b>0\), uniformly
along the sequence. Hence

\[
 \Pr(D_h\le t)\ge\delta/2,\qquad \Pr(D_h\ge j)\ge b,\qquad
 K(j)-K(t)\ge b .
\]

The last bound uses the event \(D_2=D_3=j<D_k\), containing the actual
exact-23 event at \(j\). In particular \(\Delta\ge b\delta/2\).
For a decrease by \(u\in(0,p_h]\), give \(h\) a second independent draw
from its original marginal. If its prescribed draw is at least \(j\)
and the second draw is at most \(t\), substitute that earlier draw.
Otherwise keep its prescribed draw. The resulting law is bounded as a
measure by twice the prescribed marginal. Its priced shortfall from the
full priced cap is thus at most twice the prescribed regret. Its marked
receipt decreases by at least \(b^2\delta/2\). At the lower price the
policy gains at least \(u b^2\delta/2-o(1)\). This proves both-sided
strictness using actual private responses. It also shows that material
participation necessarily entails material *solo* incidence on these
solving laws, since \(\Delta\) counts a subset of solo outcomes.

For zero incidence, \(\Delta\to0\), so all raises preserve row obedience.
The zero set of its limiting convex regret is a closed interval and must
then be an upper ray. To calculate its endpoint, write \(V^0(d)\) for
the original payoff of the deadline and extract the compact limit of the
closed sets of pairs

\[
 (z,w)=\big(K(\infty)-K(d),\ V^0(d)-V^0(\infty)\big)
\]

over all deadlines including Never. The sets are uniformly bounded
and contain \((0,0)\). Priced obedience and optimality of Never at
\(p_h\), together with \(\Delta\to0\), give
\(U^0-V^0(\infty)\to0\) for the original assignment. The limiting
regret at any \(s\ge0\) is therefore \(\max(w-sz)\) on this compact
set. All points at \(z=0\) satisfy \(w\le0\) since \(p_h\) works.
The endpoint is the supremum of \(\{0\}\) and the ratios \(w/z\) for
points of the limit with \(z>0\). It is at most \(p_h\). The two core
rows' regrets depend only on their respective prices, and the two
observer rows are unchanged. This proves the product formula.

## Taking the two original gains at a genuine price boundary

Parametrize prices by \(p=t(s,1-s)\) for \(0\le s\le1\),
\(0\le t\le T\). Choose \(T\) so the entire top is in the solved
exterior. Let \(f(s,t)\) be the infimum of maximum four-finite regret.
It is continuous, equal to \(g\) on the bottom and zero on the top.
There is a compact connected subset of \(f=0\) joining both vertical
sides every point of which is a limit of positive \(f\).

For an elementary proof, triangulate the rectangle ever more finely.
Interpolate \(f\) affinely at the vertices, with uniform error
\(o(\epsilon_n)\) for a sequence \(\epsilon_n\downarrow0\). Choose a
level in \([\epsilon_n,2\epsilon_n]\) different from every vertex value.
Its polygonal contours are simple loops or arcs ending on vertical
sides. On each side the endpoint signs differ, so it has an odd number
of crossings. Arcs with both endpoints on the same side account for an
even number, leaving an arc between the two sides. A Hausdorff limit
of these spanning compact arcs is connected and meets both sides.
Every point is approximated by points with strictly positive true
\(f\) tending to zero. As the limit stays away from \(t=0\), the price
image is a connected set of genuinely critical solved prices.

At a price of this continuum retain all limiting pairs of original row
regrets obtained on sequences solving that price. This correspondence
has compact graph. If pricings and pairs converge, choose from the
respective approximants calendars of error tending to zero whose
original regret pairs tend to the prescribed limit. Uniform
price-Lipschitz continuity makes this sequence solve the limit price.
At each pair the maximum coordinate is at least \(g\). The sets of
prices having some pair with first coordinate at least the second,
and conversely, are compact, cover the continuum and contain its
opposite axis endpoints. They must intersect. At a shared price the two
weak orderings either give one equal pair or two different pairs with
opposite strict orderings. The common price lies off both axes.
Alternatively, either there is one sequence with both regrets at least
\(g/3\), or the two sequences at this price each have one regret at least
\(g\) and the other below \(g/3\).

Finally lowering nonnegative prices can only make a delay less
profitable. Clipping the prescribed draw to the earlier of that draw
and an approximately best original deadline attains full original gain
up to vanishing error, by pairing it with the complementary delayed
clipping. These are separate unilateral replacements on the same
prescription. If both original gains are at least \(g/3\), take their
two best deadlines and consider the later one. Its owner's price loss
forces a materially reached suffix strictly beyond it, as in the W14
proof. A single material exact-23 date on that suffix is later than
*both* original deadlines.

These necessary conditions retain independent private calendars. When
two solving laws occur at the same critical price, their public mixture
does not supply a private prescription. Producing an equilibrium at
the original price in the entire W14 class remains open. This is an
ordinary-mathematical result.

## Arbitrary marked pairs and the other six reciprocal sign classes

The price-set result holds on **every hard strict singleton class**,
for each choice of an unordered pair \(C\). Start from any failing
signed table and pay each outsider \(h\notin C\) on the two outcomes
\(C,C+h\). If there is any solved price in the nonnegative quadrant,
the same product formula, quantitative price changes and rank
classification apply there with \(C\) in place of \(23\). In
particular absence of a prescribed marked exit cannot be implemented
only through an attractive off-path opportunity to receive the payment.

Here is the sign-independent reason that the three facts used above
still hold. The four single-donor tests use only singleton and
participating-pair entries, so stay fixed. In a first-stage comparison
both the Quit and Wait actions of priced recipient \(h\) receive the
same added amount when its exact rival set is \(C\); all other rival
sets give no addition. A true refusal cap at a sole sure owner's blank
can only fall on removing the prices. A sure opening at the higher
price would therefore solve the failing original game. This also
excludes any nearly sure owner at materially reached rows of solving
sequences, by the single-stage extraction. At every materially reached
restart the original gap forces a row-\(h\) near-best deadline with
positive loss of marked payments from its assigned clock. This gives
positive deleted-\(h\) probability of an exact rival \(C\) exit later
than that deadline. The arbitrary-pair absence transfer converts the
deleted mass into prescribed exact-\(C\) mass on the suffix, since both
the singleton-\(h\) and sure-\(h\) tests fail. Independence of the
two members of \(C\) puts a material fraction on one date. Repetition
gives all four optimal priced Never offers, exactly as above. This proof
requires no signs in the pair or its outsiders in addition to the hard
domain for the cited finite-clock reductions.
[Arbitrary named-pair transfer](ASTRA_ORDERED_DEBT__OPPOSITE_PHYSICAL_STOPPING_TESTS_AT_THE_WITNESS_NINETEEN_PRICE_BOUNDARIES.md#transporting-an-absent-original-coalition-even-when-all-four-owners-act)

The existence of a connected boundary reached from failures also holds
without an extra condition on any higher reward in the following
printed classes. The listed pair \(C\) is the one receiving neither
payment.

| Witness | W2 | W4 | W7 | W9 | W10 | W14 | W20 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| \(C\) | 13 | 03 | 13 | 03 or 12 | 12 | 23 | 03 |

Indeed on the entire hard branch the listed pair has a Schur complement
with negative diagonal, positive off-diagonal and negative determinant,
and its two induced core rates are positive in each nonzero leaf
direction. The reciprocal-pair exterior theorem allows the two prices
on the passive pair and the participating triple in the row of the
largest outsider payment, and the other outsider's entire row is
arbitrary. The other nine higher entries of the selected row and both
core rows are fixed, so the whole sufficiently distant nonnegative
quadrant is solved. This verifies the only additional hypothesis in the
contour and same-price alternatives above. The other fourteen classes
retain the price-set conclusion wherever a solved price is given.
[Reciprocal-pair exterior and labeled census](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior)
