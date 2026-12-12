# One joining row and the full axis of its owner

Let $G$ be a hard singleton matrix with nonzero homogeneous minimum-map index at blank (in particular $R_0$ and degree one in the original four-player failure reduction). For a named player $h$ use centered passive receipts $Z_i(T)$, joining increments $d_i(T)$ and physical probabilities $q$. The native stationary wait field is
$$
E_i(q)=H_i\sum_{T\ne\varnothing}\mu_i(T) Z_i(T)-(1-H_i)\sum_{T\ne\varnothing}\mu_i(T)d_i(T),
$$
where $H_i,\mu_i$ are the rival blank probability and coalition masses. This field is independent of $q_i$. Assume each player has a weakly hostile singleton donor as on the hard branch.

Choose $0<r<1$ and suppose the following two original-data tests hold.

* On $0\le q_{-h}\le r$ with $\max q_{-h}=r$, one has $E_h(q)<0$.
* Throughout $0\le q_{-h}\le r$ at $q_h=1$, the three rival equations have no physical stationary response with their hazards strictly below one. Equivalently at least one rival $j$ has positive expected joining increment with $q_j=0$, or a nonzero expected joining increment with $0<q_j\le r$. A sufficient condition is that one specified rival strictly wants to join throughout the cap.

Then the original game has a uniform-equilibrium payoff. The test extends to rectangular caps with three unequal side lengths by the same proof.

## Degree on the full owner axis

Use the physical fixed-point update $B_i(q)=\operatorname{clamp}_{[0,1]}(q_i-E_i(q))$. A negative wait field moves every hazard strictly below one upwards. Take a bounded open box whose $h$-interval is $(-\epsilon,1+\epsilon)$ and whose rival intervals are $(-\epsilon,r)$. Extend the defining polynomials to real variables, retaining the output clamp. Every fixed point is physical. Deform just the $h$ update to $(1-s)B_h+s$, $0\le s\le1$. On a boundary with a negative coordinate or owner coordinate above one there can be no fixed point. On the other boundary $\max q_{-h}=r$ the first inequality forces $q_h=1$ at a fixed point for every $s$, including both endpoints. There all three rival updates remain the original ones, so the second test forbids a fixed point. At $s=1$ every fixed point anywhere in the box would have $q_h=1$ and would again fail the second test. Thus the degree of the original fixed-point residual $q-B(q)$ on the box is zero.

At zero the upper output clamp is locally inactive. Hence $q-B(q)=\min(q,E(q))$ there and $E(q)=Gq+O(\|q\|^2)$, giving the stated blank local index. Excision supplies a nonzero physical stationary root with $\max q_{-h}<r$. Indeed $q_h<1$ by the same cap test. If at least two players act, each unilateral deletion leaves geometric absorption and the stationary best replies give an original signed uniform payoff. With exactly one mover, the physical rival guards suffice for the standard truncated solo clock with a late weakly hostile punishment. The target is the original mover's singleton vector. This uses the [signed solo consumer and stationary fields](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md). The inner neighborhood is allowed to depend on the entire final table.

## A single large factor before the other rows

Suppose $d_h(j)>0$ for each of the three individual rivals. Write $d_h(T)=K e_h(T)$ for its seven increments and fix the four centered higher passive receipts in this row. If some $j\ne h$ satisfies $d_j(h)>0$, its true mean join on the sure-$h$ cap stays strictly positive for sufficiently small $r$. This last choice uses only the four increments of $j$ against sets containing $h$, up to a common positive multiplier. If those four increments are all positive, **every** cap works before any of their magnitudes are chosen.

On the three-rival shell of sufficiently small fixed radius $r$, the sum $\sum\mu_h(T)e_h(T)$ is strictly positive: its first order part is $\sum_j e_h(j)q_j\ge r\min_j e_h(j)$ and the remainder is $O(r^2)$. The actual $1-H_h$ is bounded below by $r$ there. Compactness gives a finite upper bound for
$$
\frac{H_h\sum \mu_h(T)Z_h(T)}{(1-H_h)\sum \mu_h(T)e_h(T)}
$$
on this shell. Any positive $K$ greater than that bound passes. Lowering any of the marked row's passive receipts or increasing any of its joining increments only improves the shell inequality while the other rows stay as chosen. Unlike a shell shrinking all four hazards, this construction encounters only the chosen row on the curved-outward boundary and only joining comparisons on its sure face. The three other stationary fields can be arbitrarily large throughout the rest of the box. [Comparison with the two-controlled-row shell and the all-subsets hybrid](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md#independent-row-and-donor-scales)

In all twelve relabelings of the single-adverse-corner word represented by 100400127, the four respective adverse coalitions are $A,H,HA,HAB$ in roles $H,A,B,C$. Either $h=B$ or $h=C$ qualifies, and either volunteer is a rival with all four required joins positive. For each of these choices the large-scale cutoff can be taken before every joining magnitude or higher passive receipt of the three other players, before all signed own levels, and before all their singleton comparisons subject to the hard matrix condition. It only uses the three foreign singleton comparisons, seven joining directions and four higher passive baselines of the marked recipient. The conclusion holds on every hard singleton column at every placement. No universal result throughout the bounded-scale region of these words follows from this sufficient test.

The three positive singleton joins and the four positive sure-face joins of one rival involve seven distinct bits. Across all owners and protecting rivals this test applies on **5,571,636** distinct baseline-residual words in every hard singleton column. The numbers with exactly one, two and three eligible owners are respectively 5,410,860, 159,624 and 1,152. None has four. For a fixed named owner there are 1,433,391 distinct residual words. Every eligible owner gives its own sufficient exterior separately with the other three rows free as above. If only the strictly positive singleton join of the protecting rival is used, every positive-singleton-joining row in a residual word has some invading rival by absence of a singleton sink. This recovers a one-factor exterior on the [28,027,422 positive-row residuals](FIN4_POSITIVE_SWITCH__THE_JOINING_MATRIX_DEGREE_AT_LARGE_SCALE.md), with the four relevant face increments of one rival chosen beforehand up to common scale. [Exact census](../experiments/FIN4_ONE_JOINING_ROW_AXIS_CENSUS.py) · [Independent proof review](../feedback/FIN4_WHOLE_WORD__ONE_JOINING_ROW_AND_THE_FULL_AXIS_OF_ITS_OWNER__BY_FIN4_GLOBAL_MIDDLE.md)

## Only gains against favorable singleton donors need grow

For a strict hard singleton matrix write $F_h=\{j:G_{hj}>0\}$. Give all four higher centered passive receipts of $h$ arbitrary finite upper bounds and all its nonmarked joining increments arbitrary finite lower bounds. There is a finite $K_0$ such that the original uniform payoff exists if $d_h(j)\ge K_0$ for every $j\in F_h$, with no upper bounds or required ratios among these marked gains. The other three rows can be chosen subsequently if a rival has all four positive joins against sets containing $h$. Otherwise one positive $d_i(h)$ suffices after the protecting rival's four sure-face increments up to common multiplier have been chosen. In both formulations the three magnitudes $G_{hj}$ in the marked row precede $K_0$. All signed own levels and all nine foreign singleton comparisons in the other recipients’ rows can follow $K_0$, subject to the hard matrix condition.

By monotonicity it suffices to set the marked increments to $K$, the other increments to their lower bounds, and the higher passive rewards to their upper bounds. In the rival probabilities take $q_j=(t/K)x_j$, $0\le x_j\le1$, $\max_j x_j=1$. For fixed $t>\max_{j\in F_h}G_{hj}$ the stationary wait field satisfies uniformly
$$
\frac Kt E_h(q)=
\sum_jG_{hj}x_j-t\Big(\sum_j x_j\Big)\Big(\sum_{j\in F_h}x_j\Big)+O_t(K^{-1}).
$$
The limit is strictly negative everywhere on the compact shell. Indeed $\sum_jx_j\ge1$, every unfavorable coefficient is strictly negative, and each favorable coefficient is strictly less than $t$. This proves the first finite test for $r=t/K$ and all large $K$; the local or global rival condition gives the second. Arbitrarily raising any nonmarked increment or lowering any passive receipt preserves both inequalities. For $|F_h|=1$ the increase changes only a singleton joining receipt in the raw table when other quantities are kept fixed, since its passive counterpart is fixed by $G$.

Every one of the 21 hard strict singleton columns has a row with $|F_h|=1$. W1, W2, W4 and W9 have four such rows. W3, W5, W6, W7, W10, W11 and W15 have three. W8, W12, W13, W14, W16, W17, W18 and W20 have two. W19 and W21 have one. For the one-coordinate exterior the word needs the positive sign on the sole marked increment. The following are unions over distinct possible owners after baseline subtraction, counted separately in each column. The middle column also requires one rival's four positive signs. The last uses only a positive joining increment against $h$ in one rival, present for every donor of a residual word, with its four conditional gains up to scale chosen before the cutoff.

| Hard class | One input, no other-row magnitudes chosen | One input, one rival face chosen up to scale |
|---|---:|---:|
| W1 | 16,527,888 | 53,251,889 |
| W2 | 16,632,968 | 54,158,175 |
| W3 | 13,112,668 | 51,163,369 |
| W4 | 16,556,488 | 53,719,641 |
| W5 | 13,112,668 | 51,163,369 |
| W6 | 13,090,826 | 50,860,997 |
| W7 | 13,088,392 | 51,751,489 |
| W8 | 9,249,884 | 46,419,081 |
| W9 | 16,508,176 | 53,518,119 |
| W10 | 13,033,946 | 50,640,647 |
| W11 | 13,003,794 | 49,751,447 |
| W12, W13, W14 | 9,163,044 | 43,670,887 |
| W15 | 12,970,776 | 49,612,027 |
| W16, W17, W18 | 9,125,362 | 43,343,143 |
| W19, W21 | 4,816,050 | 29,856,587 |
| W20 | 9,119,816 | 44,933,379 |

The [census](../experiments/FIN4_ONE_JOINING_ROW_AXIS_CENSUS.py) also reports the larger union when a row has several favorable singleton donors and they all receive sufficiently large joining gains. The [two-sided one-receipt exterior](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md) selects an entry by opposite target degrees, and its bounds compare the other 43 higher receipts with that entry. The present single-coordinate statement increases the specified favorable donor's receipt, allows arbitrary other players' higher receipts subject to the cap test, and bounds the marked row's other ten higher coordinates only on their adverse sides in passive/increment coordinates. A negative-tail result for a differently selected entry does not imply a lower cutoff in this same positive sign chamber.

## A positive bounded interval for the same literal input

Suppose $f$ is the unique favorable singleton donor of $h$, and $h$ is the unique rival gaining from joining $f$ alone. Thus $G=G_{hf}>0$, $d=d_h(f)>0$, and $d_j(f)<0$ for $j\notin\{h,f\}$. Put
$$
 L=\max_{j\notin\{h,f\}}\max(0,G_{jf}/d_j(f)).
$$
This is positive because the hard matrix has a negative entry in column $f$. For every $d\le G/L$, including zero and negative $d$, the properly mixed solo clock of $f$ at odds $L$ has all the true rival wait comparisons $G_{jf}-L d_j(f)\ge0$. The signed solo continuation supplies $f$'s fixed original singleton vector. No higher passive price enters this low endpoint. The two ratios in $L$ use different joining entries from those used to control the sure-$h$ face, even when a protecting rival is one of these two players.

There is an explicit high endpoint. Use the odds of the three rivals on the shell $\max x_j=r$. Set
$$
 g=\min_{j\notin\{h,f\}}(-G_{hj}),\quad
 M=\max(0,\max_{|T|\ge2}Z_h(T)),\quad
 m=\max(0,\max_{T\ne\{f\}}[-d_h(T)]),
$$
where $T$ ranges over nonempty rival subsets. Take $r=g/[2(g+2M+21m)]$. If the protecting rival only satisfies $a=d_i(h)>0$ with arbitrary conditional gains, replace $r$ by the smaller of its current value and $a/[2(a+3b)]$, where $b$ is the maximum of zero and the negative parts of its other three increments containing $h$. This makes the unnormalized sure-$h$ gain at least $a-b(2r+r^2)>0$. With all four gains positive this second bound is unnecessary.

For $u=\sum_{j\notin\{h,f\}}x_j$, the sum of the four higher rival monomials is at most $2ru$ when all odds are at most $r\le1$. The full sum $S$ of nonempty monomials satisfies $r\le S\le7r$ on the shell. The odds numerator of the marked passive field is at most $Gx_f-gu+2Mru$, and the joining sum apart from $dx_f$ is at least $-3mu$. Consequently
$$
 P_h-SD_h\ \le\ (G-rd)x_f-[g-r(2M+21m)]u
$$
for $d>0$. The last coefficient in brackets is positive. For $d>G/r$ this is strictly negative on the whole shell. The probability cap used in the degree proof is $r/(1+r)$. Continuity of the original uniform-payoff-existence set in reward data includes $d=G/r$: in a bounded game uniform error and unilateral gain are stable under a sup-norm perturbation, and the bounded fixed target vectors have a convergent subsequence. The strict inequality by itself suffices at a coincident low endpoint because that endpoint also has the solo solution.

Thus any failure must have **$G/L<d<G/r$**. Both bounds are explicit in the original data. In particular if $L\le r$ the whole real line of marked joining gains works. After arbitrary choices of the marked row's transverse data and any optional protective face ratios, this overlap can always be enforced by choosing $d_j(f)\le -|G_{jf}|/r$ for each of the one or two hostile recipients $j$ of $f$. All other prescribed negative $d_j(f)$ can have any magnitude. The 12 higher passive rewards in the three other rows stay jointly free. Increasing any other marked-row joining increment or decreasing any of its higher passive receipts preserves the same overlap bounds. This gives a family across all magnitudes of one coordinate. It still imposes inequalities on transverse magnitudes in the positive strict word.

For W1 through W21 the distinct residual-word counts for this finite positive interval, with all four protective joins positive, are respectively
$$
(6154496,6191872,4638640,6133440,4638640,4678448,4697200,3143968,
6053696,4598832,4620016,3085408,3085408,3085408,4659696,3125216,
3125216,3125216,1571984,3143968,1571984).
$$
For the local cap the corresponding counts are
$$
(29106293,30490568,24326579,29566705,24326579,24059763,24394403,
18230414,29055009,23469765,22951241,16854301,16854301,16854301,
22742537,16587485,16587485,16587485,9115207,16922125,9115207).
$$
The [same replay](../experiments/FIN4_ONE_JOINING_ROW_AXIS_CENSUS.py) fixes both negative bits at the marked donor, checks intersections with the four positive protective bits, and takes unions over all admissible roles. The lower-side ratio always precedes both cutoffs when the two bounds are used together. A separate raw-receipt sufficient shell and cap test is proved in Lean as `exists_uniformEquilibriumPayoff_of_oneOwner_finiteShellAndCap` ([FinFourSingletonDegreeCriterion.lean](../../UniformEquilibrium/Diagnostics/Quitting/FinFourSingletonDegreeCriterion.lean)). The explicit one-favorite bounds and their census here are ordinary mathematics and exact arithmetic.

## A simultaneous limit of the shell tests

Suppose row $h$ has one positive singleton comparison and one strictly negative joining increment $d_h(T)$. Hold all singleton entries and joining increments fixed. Choose **any** one higher passive pair of $h$ and increase it, shifting its companion participant receipt equally. After a finite increase the physical field $E_h$ is strictly positive on a connected arc starting arbitrarily close to the rival blank and ending at the pure adverse coalition $T$. This defeats every rival shell enclosing blank whose closure lies strictly below rival probability one, including rectangles with unequal side lengths. Thus the four shell tests can all be defeated on a single table even when each owner's shape is chosen after the prices.

To prove this, leave blank along an axis of strictly positive $G_{hf}$ up to a sufficiently small positive $q_f$. The field starts strictly positive there by its nonzero slope and is unaffected by a passive pair. At the other end, $E_h=-d_h(T)>0$ at the pure adverse coalition, independently of passive prices. Connect the axis endpoint to the adverse endpoint by a polygonal arc with all three rival probabilities strictly between zero and one at every internal point. Small endpoint neighborhoods already have positive field. Throughout the compact intervening segment the coefficient on the marked pair is its exact rival coalition probability times the probability of a rival blank, uniformly positive. A finite raise therefore suffices on the whole arc, and further increases preserve it. Concatenate the initial axis segment. At every full-axis cylinder containing blank in its interior and excluding the adverse pure endpoint from its closure, this arc encounters the boundary where a strictly negative owner field was needed. The argument does not exclude methods using other boundary inequalities, multiple owners in the homotopy, or a cap which includes the adverse pure endpoint. On any baseline-residual word the four raises can be made independently: every hard row has a positive singleton comparison, and a row with all seven gains positive already belongs to the sure-owner baseline.

There is also a way to defeat all the stated *low* scalar tests at once. At each donor $f$ with a unique positive invading owner $h$ who sees $f$ as its sole favorable donor, the inequality at issue is $d_h(f)>G_{hf}/L$. It can be imposed by raising this one entry, since the denominators defining $L$ are negative entries in that same donor column. Separate donors use disjoint entries. This direction choice alone carries no sure-face exclusion.

For a simultaneous example including the sure-face obstruction, use the [strictly adverse 197577 direction](FIN4_WHOLE_WORD__A_SOLO_DONOR_IN_THE_HYBRID_ROW_SCALE_TEST.md#every-one-of-the-295-words-also-has-an-all-sure-obstruction) at a hard W9 matrix with favorable pairs $01,23$. Thus in the usual printed W9 labels the joining word is **1639724**, obtained by swapping 1 and 3. Owners 0 and 1 gain against every singleton and lose against every larger rival set. Owners 2 and 3 gain just against $01$. At donors 0 and 1 the unique invader is its mate. Multiply both volunteer rows 0,1 by a sufficiently large common factor; their two marked gains then both exceed their respective $G/L$, as the two outsider rows remain fixed. No lone donor 2 or 3 can work since volunteer 0 is hostile and gains by joining it. Positive row scales preserve every best reply on a prescribed sure face and the sign of the owner's zero-blank gain. A subsequent common multiplier preserves all four solo failures. Make it large enough that the existing strict negative sure-face gaps dominate the cost of refusing on a rival blank and subsequently playing Never. This can be done before raising any of the four higher passive prices from zero: the centered lower bounds for the original Never deviations only improve as those prices rise.

Raise one pair receipt in each row to defeat every shell at the same table. For rows 2,3 choose $Z_2(01),Z_3(01)$ respectively. At the true proper $01$ pair the two volunteer odds are $x_0=G_{10}/d_1(0)$ and $x_1=G_{01}/d_0(1)$. Each outsider's wait numerator at that profile has coefficient $x_0x_1>0$ on its marked price, so both can strictly wait after a further finite increase. Both volunteer deletions leave geometric absorption. This positive original equilibrium on the same table verifies that the combined exclusions concern the stated constructions. For the proper pair alone, the needed price lower bounds can be chosen uniformly on each prescribed compact positive rectangle of the two marked gains, at fixed other singleton and relevant outsider joins. All fourteen other higher passive prices are then free. Taking the two outsider prices high is one way through this middle. Arbitrary outsider prices and all other magnitudes of the word remain open.

## An incompatible pair price can recruit an outsider

Use the [small symmetric direction for 197577](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md#a-no-sure-direction-inside-the-interval) instead of the integer seed above. In the same role labels its outsider 2 has singleton gains $-4,-20$ against 0,1 and pair gain 2 against $01$. Outsider 3 has the reversed singleton gains and the same pair gain. Each volunteer has mate gain 10 and singleton gain 1 against each outsider. Use own singletons one and the W9 matrix with paired singleton comparisons 3 and all crossed comparisons $-1$. Multiply all rows by $K=4$ and both volunteer rows by the further factor $\tau=100$. The reference sure-face odds and negative gains $-179$ for the volunteers and $-299/500$ for either proper outsider face remain as in the source before the owner's row factor. The outsider pure responses give gains $-4$ or $-20$ in that same normalization. Hence refusing and playing Never defeats every sure opening even after arbitrary nonnegative increases in any of the sixteen passive prices. The possible centered blank continuation loss is at most one.

The only possible proper stationary pair is $01$. Every volunteer-outsider pair has opposite singleton comparison and joining signs in the volunteer row. In pair $23$ both comparisons are positive and both joining gains negative. Pair $01$ requires equal odds $p=3/(10\tau K)=3/4000$. Neither volunteer can act alone, because its mate's upper odds bound $p$ is below the hostile outsider's required lower bound, and neither outsider can act alone against a volunteer. If $Z_2(01)=0$, the $01$ pair fails as well. Write $S(x,y)=x+y+xy$. Row 2's field there is
$$
 F_2(x,y)=-x-y+KS(x,y)(4x+20y-2xy).
$$
At $(p,p)$ this is strictly negative since $20K(2p+p^2)<1$. Raising a different pair price in row 2 preserves this exclusion while defeating all its shells. The matching case, where both outsider prices at $01$ grow, gives the proper pair as above. Thus failure of all four one-owner shell tests can coexist with exclusion of every proper pair and every sure opening.

There is a positive replacement which also works when the fourth player's price increases at an arbitrarily different rate. Keep $Z_0(12)=Z_2(01)=0$, and raise the single price $Z_1(02)=T$. The degree-two polynomial $F_2(x,p)$ has leading coefficient $K(1+p)(4-2p)>0$. Its value at $x=p$ is negative, so it has a simple zero $x_*>p$ with positive derivative. Set $z_*=10\tau K x_*-3>0$. Seek odds $(x,y,z/T,0)$. In the unknowns $(y,x,z)$ at $1/T=0$ the three volunteer/entrant equations in rows $(0,2,1)$ are
$$
 3y-10\tau K y^2=0,\qquad F_2(x,y)=0,\qquad
 3x-10\tau K x^2+xz=0 .
$$
They extend polynomially in the variables and $1/T$ through this endpoint, since the only divergent entry contributes exactly $xz$. The Jacobian is triangular at $(p,x_*,z_*)$ with nonzero diagonal $-3,\partial_x F_2(x_*,p),x_*$. The implicit function theorem gives strictly positive finite odds of all three children for every sufficiently large $T$, with their exact original indifferences. At zero observer passive prices the limiting wait field in row 3 minus that in row 2 equals $16KS(x_*,p)(x_*-p)>0$. Thus outsider 3 strictly waits for all sufficiently large $T$. Every coefficient on one of its four passive prices is nonnegative at the actual stationary profile, so **all four prices of 3 may be independently nonnegative after this cutoff**. All nine child higher passive prices outside the three named child entries are also free after it, without sign restrictions. No uniform upper bound on any of these 13 free inputs or on the ratios of their growth rates enters the proof. The three proper hazards give geometric absorption against every unilateral replacement, hence one original signed uniform payoff per table.

The same triangular test works at arbitrary singleton magnitudes and joining increments whenever the proper $01$ pair has odds $x_p,y_p>0$, row 2's wait field $F_2(x,y_p)$ has a simple root $x_*>x_p$, the mate gain $d_1(0)>0$, and the observer's limiting wait field at $(x_*,y_p,0)$ is strictly positive. Here take $z_*=d_1(0)x_*-G_{10}$, and use $\partial_y F_0(y_p,0)=-G_{01}\ne0$ for the first diagonal. Nonnegative increases from the observer baselines remain free. This is a stationary existence proof at a boundary pair with an additional active player, using an actual price and the full child equations. The general [physical-entry comparison](CODEX_CENSUS_AUDIT__PHYSICAL_ENTRY_FROM_A_THREE_PLAYER_CHILD.md) identifies physical payers and response gaps for selected entrant clocks. Here the singular mark produces exact indifference of the entering owner and both incumbents.

For a finite check of the transverse scope in this example, mark one of the three pair prices in each of the four rows, holding unmarked higher passives zero. There are $3^4=81$ possible assignments. The pair branch covers the nine assignments where both outsider marks are $01$. The recruited child covers the twelve assignments where row 1 marks $02$, row 0 marks either $13$ or $23$, row 2 marks either $03$ or $13$, and row 3 marks any pair. Its mirror under $(01)(23)$ gives twelve more, with four in the intersection. None of these twenty belongs to the first nine. Thus **29 distinct assignments** are covered for all sufficiently large marked prices simultaneously, before any relative growth rates. Every one of the 81 admits the four no-shell arcs. The 52 remaining assignments are outside this count. The comparison makes no equilibrium exclusion there.

## A compatible small three-player branch at every hard W9 matrix

For any hard W9 matrix, let $i,j$ be mates and $k,l$ the other pair. Fix all 28 joining increments arbitrarily. As the three named passive pairs grow, put $T=Z_i(kl)>0$, $a=Z_k(il)/T$, $b=Z_l(ik)/T$. Let $g_{uv}=-G_{uv}>0$ denote crossed singleton losses. Fix $\delta>0$. Assume $a,b\ge0$ and
$$
 \frac{g_{ik}}{g_{ki}}a+\frac{g_{il}}{g_{li}}b\le1-\delta .
$$
For every sufficiently large $T$ there is an original stationary equilibrium of $i,k,l$, with $j$ quiet. The cutoff is uniform on the displayed closed set of ratios. The nine other higher passive prices in these three recipients are entirely free. Give the omitted recipient's four passive entries any fixed lower bounds before the cutoff; they may rise arbitrarily afterward. Signed own levels are arbitrary. In particular other designated prices may grow at arbitrary speeds when they do not enter the three child equations or increase the omitted recipient's waiting field.

Write scaled proper odds $x,y,z$ for $i,k,l$, respectively, so the physical odds are divided by $T$. At $1/T=0$ the three waiting equations, multiplied by $T$, are
$$
 -g_{ik} y-g_{il} z+yz=0,\qquad
 -g_{ki}x+G_{kl}z+a xz=0,\qquad
 -g_{li}x+G_{lk}y+b xy=0 .
$$
The last two give $z=g_{ki}x/(G_{kl}+ax)$ and $y=g_{li}x/(G_{lk}+bx)$. Dividing the first by $yz$ gives $1-g_{ik}/z-g_{il}/y=0$. After substitution its constant term is at least $\delta$ and its term in $1/x$ has strictly negative coefficient. Hence there is a unique positive solution, with positive derivative in $x$. The other two pivots are strictly positive. These solutions and their invertible Jacobians vary continuously over the compact ratio domain. The scaled original polynomials extend to $1/T=0$; the implicit function theorem on a finite cover gives physical roots for all sufficiently large $T$ uniformly in those ratios.

At the stated observer lower bounds the limiting wait residual divided by $1/T$ is $G_{ji}x-g_{jk}y-g_{jl}z$. This is strictly positive even at the largest possible $y/x=g_{li}/G_{lk}$ and $z/x=g_{ki}/G_{kl}$. Indeed take a positive vector $v$ with $Gv\gg0$. Its $l$ and $k$ inequalities respectively give $v_k/v_i>g_{li}/G_{lk}$ and $v_l/v_i>g_{ki}/G_{kl}$. The $j$ inequality completes the strict comparison. Compactness again makes this guard uniform, and raising observer passives only helps. Thus the actual stationary profiles have three proper movers and geometric absorption following every unilateral deletion. This derives a three-owner specialization of the positive matched-pair mechanism in [the eight signed rewards theorem](../exports/EIGHT_SIGNED_REWARDS_ON_MATCHED_PAIRS_AND_JOINING_TRIPLES.md). Its finite-coordinate ratio condition explicitly allows competing positive pair slopes of order $T$; the other nine child passive entries never enter its equations.

For the preceding four-price experiment this branch works independently of every relative rate whenever some owner marks its two enemies and neither of those two enemies marks the pair consisting of that owner and its own mate. Other selected prices then affect only invisible child entries or increase the quiet guard. This covers 33 out of the 81 assignments, 13 already among the earlier 29, so their union is **49 out of 81**. In particular there are 20 additional simultaneous exits. The remaining 32 have not been excluded or solved by this union. Additional directions within particular assignments satisfy the weighted inequality above.

## Two alternating calendars enlarge the simultaneous cover to 73 assignments

Retain the symmetric $K=4,\tau=100$ example and write $A=10\tau K=4000$. First suppose every marked pair contains its recipient's matched partner. The schedule alternating the paired volunteers and the paired outsiders is independent of all these prices, since any deviator faces at most its partner alone or the opposite pair together. Prescribe equal odds $a$ to both volunteers at the first date, equal odds $c$ to both outsiders at the second, and repeat after blanks. The two distinct active equations are
$$
 A a(1+c)^2=-2c+(3+A)a/(1+a),\qquad
 2a=c[K(1+a)^2+(3-K)/(1+c)].
$$
For each $a>0$ the second has a unique $c>0$: the derivative of its right side is $K(1+a)^2+(3-K)/(1+c)^2\ge3$. In particular $c\le2a/3$ and $c/a\to2/3$ as $a\downarrow0$. The right side of the first equality minus its left side, divided by $a$, equals
$$
 3/(1+a)-2c/a-A[a/(1+a)+2c+c^2].
$$
Its limit at zero is $5/3$. At $a=2/A$ one has $c/a\ge2/[4(1+a)^2]$ and the displayed expression is strictly negative. Thus a positive root has $a<2/A$. At this root the volunteer's next active offer $(3+A)a/(1+a)$ strictly exceeds the idle joining sum $\tau K(2c-10c^2)$ by $c\le2a/3$. Each outsider's active offer $-c/(1+c)$ strictly exceeds $K(-24a+2a^2)$ at its idle date. This gives the original equilibrium for all sixteen mark assignments of this type, even at arbitrary signs and sizes of marked prices.

Next let one outsider $k$ mark $T=Z_k(01)$ and increase it. Alternate the simultaneous pair $01$ and solo $k$, keeping its mate quiet. At the pair date use the odds $s=2/T$ for each volunteer. At the solo date use
$$
 b=s(3-As)/[(1+s)(1+As)].
$$
The odds are positive for all sufficiently large $T$, with $b/s\to3$. The solo owner is indifferent since the passive sum at the pair date is $-2s+Ts^2=0$, and its own solo quit offer is zero. The two volunteers' active contacts are $As=[-b+(3+A)s/(1+s)]/(1+b)$ by construction. A volunteer can wait on the solo because its active offer $(3+A)s/(1+s)$ exceeds the idle joining sum $\tau K b$ for small $s$, using $A=10\tau K$. The solo owner can wait against the pair because $K(-24s+2s^2)<0$. At the omitted outsider's lower price $Z_{m(k)}(01)=0$, the passive rewards are $3b/(1+b)$ on the solo and $-2s/(1+s)^2$ on the pair. Its conditional value at either phase therefore tends to $(3\cdot3-2)/(3+2)>0$, by the two-date renewal identity. Its waiting tests require the next value to exceed the actual joining sums $-Kb$ and $K(-24s+2s^2)$. Increasing $Z_{m(k)}(01)$ only improves those tests through the passive value. All fourteen other passive prices are invisible. This covers all 45 assignments having $01$ marked by one or both outsiders, irrespective of the other prices' relative growth. The construction is a specialization of the [three-player alternating high-price strategy](GLOBAL_FIN4_ATTACK__A_BOUNDED_FOUR_PRICE_REMAINDER_AT_EVERY_HARD_W9_MATRIX.md#a-single-rising-price-with-31-entirely-unrestricted-higher-coordinates). Here the matched volunteer award $3+A$ exceeds the mate comparison of 3, and the explicit small-odds root verifies its contacts in that case.

Both profiles leave recurring positive hazard after each unilateral deletion, so the original signed Bellman consumer applies. Of the previous 49 assignments, 33 involve an outsider's mark on $01$, and four have every mark containing its recipient's favorite. The two new families are disjoint, of sizes 45 and 16. This yields $49+(45-33)+(16-4)=73$ assignments, each throughout a full positive upper orthant of all four marked coordinates. A fixed finite list of such orthants admits one common maximum cutoff. No conclusion for the other eight arbitrary-rate assignments follows from this union.

## Mutual entry of the two outsiders on the remaining double price marks

Suppose both volunteers mark $23$ and both outsiders mark pairs consisting of the other outsider and either volunteer. This includes the two unresolved double-volunteer assignments. Write $T_0,T_1$ for the two volunteer prices and $N,R$ for the outsider prices in rows 2,3 respectively. There is a common finite cutoff above which these four positive prices work at **all relative rates**.

At the genuine $01$ odds $(p,p)$ both outsider residuals are strictly negative. Seek four proper odds $(x,y,u/R,v/N)$. Introduce $t=1/R$, $s=1/N$, $\lambda_i=T_i/(NR)$ for $i=0,1$. In these coordinates every original odds residual is polynomial in $(x,y,u,v,t,s,\lambda_0,\lambda_1)$, since the marked volunteer terms are $\lambda_iuv$ and each outsider marked pair gives $v$ or $u$ times the corresponding volunteer odd. At the parameter origin the volunteer fields are $3y-Ay^2$ and $3x-Ax^2$. The two outsider fields there are $F_2(x,y)+v\xi_2$ and $F_3(x,y)+u\xi_3$, with $\xi_2,\xi_3$ equal to one of $x,y$ according to the marked labels. The solution $x=y=p$, $v=-F_2(p,p)/p$, $u=-F_3(p,p)/p$ is strictly positive. The two volunteer pivots are $-3$ and the two outsider pivots $p$, after ordering the variables. The implicit function theorem gives a strictly positive original equilibrium whenever $t,s,\lambda_0,\lambda_1$ are all sufficiently small. This includes arbitrary imbalance between the two outsider prices.

Otherwise, after taking $N,R$ sufficiently large, one volunteer price obeys $T_i\ge\epsilon NR$ for a fixed positive $\epsilon$. Since $1/N+1/R$ tends to zero, $T_i$ then exceeds $2(N+R)$ uniformly. That volunteer satisfies the weighted small-triple test with $\delta=1/2$ because the crossed singleton magnitudes at this calibration are all one and the two possible competing slopes sum to at most $(N+R)/T_i$. Thus the small triple gives the original equilibrium throughout the second regime. The finite union now covers **75 of 81** assignments at every relative rate. The six mark assignments outside it have exactly one volunteer marked at $23$, and neither outsider marked at $01$. The six are outside this particular union of full upper orthants. There are also ratio-dependent proper profiles in some of them.

The [pair and ordered solo construction](FIN4_WHOLE_WORD__ALL_SIXTEEN_PASSIVE_PRICES_AT_THE_MATCHED_W9_WORD_1639724.md) covers all sixteen signed passive prices at the common calibration, including every one of the 81 assignments at all finite magnitudes. The partial counts above distinguish the individual stationary, recruitment and two-date producers that gave alternative equilibria in their domains.
