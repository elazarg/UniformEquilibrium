# An interior security threshold in a hard W12 word

At the printed hard W12 singleton matrix, the [negative mate example](FIN4_GLOBAL_MIDDLE__A_NEGATIVE_MATE_JOIN_AT_A_SAFE_QUIT_ROW.md) in strict residual word 117376035 already admits a stationary equilibrium with players 0,1,3 proper and player 2 quiet. It persists at **every** real passive and participating price for 0 against the rival pair 12, including prices for which the security argument fails and games admitting no sure opening. After fixing twelve higher receipts in a neighborhood of the original values, 31 more higher receipts can be specified independently before choosing the final receipt on a half-line. The [stationary construction](#a-proper-stationary-equilibrium-on-the-entire-signed-plane) proves these claims. The complementary exact threshold below explains when a fully mixed rival product first violates the original security test even though all its proper faces pass. These are ordinary mathematical results on supplied payoff ranges. The whole word remains open.

Use the W12 table in that example with own levels one. Keep rows 1,2,3 exactly as in its first construction. In row 0 write P for the centered passive receipt and Q for the centered receipt upon joining. The nonempty rival columns and the entire row are
$$
\begin{array}{c|rrrrrrr}
T&1&2&12&3&13&23&123\\ \hline
P&3&8&1&-3&1&2&2\\
Q&2&7&-B&1&3&1&1
\end{array}
$$
Take any real $B>0$. The singleton matrix is fixed and the only changing joining increment is $d_0(12)=-(1+B)$. The other six increments agree with the first W12 example. The table therefore stays in its printed strict residual word.

With positive odds $y,z,x$ for players 1,2,3 respectively, put $D=3-y-2z-2yz$ and
$$
 B_* = \inf_{y,z>0,\ D>0}
 \left(\frac{2}{z}+\frac7y+
 \frac{(1+3y+z+yz)(3y+8z+yz)}{Dyz}\right).
$$
The finite private deadline punishment value of 0 is at least its own singleton exactly when $B\le B_*$. Indeed, a product on any proper cube face omits at least one of the antipodal vertices $3,12$. Then one entire expectation is nonnegative. On the interior, the passive numerator equals $3y+8z+yz-Dx$. The Quit numerator equals $2y+7z-B yz+(1+3y+z+yz)x$. Both can be negative just when $D>0$ and the upper bound on $x$ from Quit exceeds the lower bound from waiting. This gives exactly the displayed strict threshold. The [finite-deadline security formula](CODEX_ROOT__FINITE_MENU_PUNISHMENT_COMPLETION.md) or the direct truncation proof in the negative mate example identifies this product test with the claimed floor. In particular repeating a violating product limits the optimized centered payoff to the larger of its forced-Quit expectation and its passive expectation conditional on a rival exit, both negative.

The threshold is finite (take $y=z=1/2$). It is at least $(2+\sqrt7)^2/3>7$, by Cauchy–Schwarz on $2/z+7/y$ and $y+2z<3$. Thus for every $0<B\le B_*$ the secure-mate theorem gives an original signed uniform-equilibrium payoff: the mate is 1, $d_0(1)=-1$, and outsiders 2,3 lose upon nonsingleton participation as in the source. The exact checked consumer is
`exists_finFour_uniformPayoff_of_joint_outside_loss_and_secure_mate`
(`Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean`).
The previous two-cross-outcome AM–GM estimate, even retaining its actual coefficients on 1 and 23, can exclude simultaneous negativity only up to $3B\le(\sqrt{2\cdot2}+\sqrt{1\cdot3})^2$. In particular it misses $B=5$. This bound follows by minimizing $(2u_1+u_{23})(3u_1+2u_{23})/(u_1u_{23})$; independence gives $u_1u_{23}=u_{12}u_3$. The other antipodal pair 2 and 13 alone gives $(\sqrt{7\cdot1}+\sqrt{3\cdot8})^2/3$, which *does* pay 5. To exceed either individual two-cross test, observe that on $D>0$ the final term in the definition of $B_*$ is at least $(3/z+8/y)/3$. This gives $B_*\ge(\sqrt{6}+\sqrt{29/3})^2/3$. A stronger combination follows directly by using both disjoint antipodal pairs: summing their geometric means gives $3B_*\ge (2+\sqrt3+\sqrt7+\sqrt{24})^2$. At equality in the price bound just obtained, an unsafe limiting product is impossible: the displayed objective diverges when $y$ or $z$ tends to zero or $D$ tends to zero. Its minimum is attained in the interior, where every omitted positive term is strictly positive. Equivalently at a minimizing product, choose $x=(3y+8z+yz)/D$, so both expected numerators vanish. The cross terms are strictly smaller than each total favorable numerator there. Thus $B_*>(2+\sqrt3+\sqrt7+\sqrt{24})^2/3$. More explicitly the favorable Quit term at 3 and the favorable Wait term at 12 each have coefficient one. Pair them as well in Cauchy–Schwarz, using the same antipodal identity, to get $3B_*\ge(1+2+\sqrt3+\sqrt7+\sqrt{24})^2>150$. Thus the concrete price $B=50$ passes security although it exceeds the pooled bound from all four cross outcomes. Price above $B_*$ disproves face-only security certification, without deciding equilibrium by other methods.

## Sure openings at moderate prices

For $2\le B\le5$ even a limiting sure opening fails. Use the [four sure-face calculation](FIN4_GLOBAL_MIDDLE__THREE_STATIONARY_OWNERS_AND_THE_QUIET_MATES_TRIPLE_PRICE.md) with its original printed odds and the updated join. Post-refusal centered floors for owners 1 and 2 exceed or equal $-1$ by immediate Quit, as in the W12 construction; owner 0 has floor zero by the calculation above. Sure 3 forces sure 1,2, then 3 refuses. Sure 0 forces 3 quiet. Its two pure rival responses give negative joins for 0, and at the unique proper response its joining numerator is $-1-(2+B)/100000<0$. Sure 2 forces 0 quiet since all its joins against 2 are negative. Players 1,3 then have odds one and 2 refuses with numerator $-8$.

For sole sure 1 write $a,v,w$ for odds of 0,2,3. The argument forcing $w>0$ is unchanged (at $w=0$ all row-0 joins against 1 are negative). Then $v=(1-a)/(1+a)$. At $a=0$ the required $v=1,w=10$ give player 0 joining numerator $8-B>0$. At $a=1$ the required $v=0,w=1/2$ force 2 to join. Otherwise
$$
w=(10+a)/(1+1000a)=(1+(1+B)v)/(2-v).
$$
Hence $1/2\le w\le7$, $3/6999\le a\le19/998$, and $v>.96$. Player 1's numerator is $a-v+w-100000av+aw+vw+avw<-1$: the negative product has magnitude above 41 and the positive terms sum to less than 15. Compactness of each sure face, using those same lower bounds under a blank refusal, excludes arbitrarily accurate profiles approaching sure openings at each fixed table. This conclusion is independent of the sharper high-price security boundary. The following second construction covers all higher prices.

## A sure response covers the whole remaining ray

For $B≥8$, prescribe sure 1, quiet 0 and odds 1 and 10 for 2 and 3. Against sure 1 the joining numerators of 2 and 3, after removing their sure rival's probability factor, are respectively $-10+10=0$ and $1-1=0$. The quiet player's numerator is $-1-(1+B)+20-10=8-B$. For 1, divide its excess from quitting rather than refusing by its rivals' blank probability. Its joining numerator on nonempty rival sets is $-1+10+10=19$. After a blank prescribe certain 3 alone, giving 1 a maximal centered child payoff of $-1/5$, including its option to join 3. Thus 1 strictly prefers quitting. All unilateral paths end within two dates and the terminal equilibrium gives the original signed uniform payoff. Since $B_*>8$, the two branches cover all $B>0$, including every price where the full security test fails. At $B≤0$ every participating receipt of 0 is nonnegative and the same secure-mate theorem pays directly.

More generally choose $P(12)=H$ and $Q(12)=-B$ independently. Every $H≥0$ and every real $B$ is paid. Indeed for $B>0$ the four cross terms used in the pooled bound are unchanged and all omitted favorable terms are nonnegative, giving security for $3B≤(2+\sqrt3+\sqrt7+\sqrt{24})^2$. The quiet-0 numerator at sure 1 becomes $9-B-H$ and hence that branch pays whenever $B+H≥9$. Their union includes the whole stated half-plane. With unrestricted $H$ the cases $B≤0$ or $B+H≥9$ still pay. The strict word is preserved on $B+H>0$. The part of that sign cell left over by these two particular tests lies at $B>0,H<0,0<B+H<9$. There both actions lose at the *certain* product 12. All higher passive receipts of player 1 may also be independently prescribed after these two coordinates (holding its directed gains fixed): the secure-mate theorem never reads row 1, while the sure response reads only its three directed gains and the two singleton-3 refusal receipts. The four choices in its row thus multiply the half-plane by four free real coordinates. The stationary equilibrium below pays the entire negative-$H$ strip as well.

## A proper stationary equilibrium on the entire signed plane

In fact the original W12 calibration pays **all real $B,H$**, even if their variation changes the word. Leave 2 permanently quiet and give 0,1,3 stationary odds $a,y,w$. Against any rivals' odds, let $S$ be the sum of nonempty subset monomials, $L$ their passive-reward sum, and $D$ their joining-increment sum. Waiting forever against stationary rivals yields $L/S$ centered, while quitting now earns $(L+D)/(1+S)$. Thus $F=L-SD$ is zero for a proper incumbent and nonnegative for a quiet owner. A stationary strategy achieving the larger endpoint is optimal over every private deadline by the geometric recursion.

Here the three active fields, with all decimals denoting rationals, are
$$
\begin{aligned}
F_0&=3y-3w+yw-(y+w+yw)(-y+4w+2yw),\\
F_1&=.8a-1.2w-(a+w+aw)^2,\\
F_3&=.9a-1.8y+.5ay-(a+y+ay)(-a+y-ay).
\end{aligned}
$$
For $.077\le a\le .079$, both $F_1,F_3$ have positive constant term and negative quadratic coefficient in their respective unknowns $w,y$, hence a unique positive simple root varying continuously with $a$. Both roots increase: expanding $F_3$ gives constant $.9a+a^2$, linear coefficient $-1.8+.5a+2a^2$ and quadratic coefficient $a^2-1$, all increasing. For $F_1$ the derivative in $a$ is $.8-2(a+w+aw)(1+w)>0$ throughout $0\le w\le .041$ and $F_1(.041)<0$ throughout the interval (even using $.8\cdot.079-1.2\cdot.041-(.077+.041+.077\cdot.041)^2<0$). Direct substitution brackets the roots at the two endpoints:

| $a$ | Bounds for $y$ | Bounds for $w$ | Resulting sign of $F_0$ |
|---|---|---|---|
| .077 | (.041994,.041996) | (.039437,.039439) | negative |
| .079 | (.043184,.043186) | (.040188,.040190) | positive |

The intermediate value theorem gives three simultaneous contacts. At every point between these endpoints the outsider has
$$
\begin{aligned}
L_2&=-1.05a+9.45y-1.05w+.5ay-1.5(aw+yw)-1000.5ayw,\\
D_2&=a-10y-ay+w+aw+yw+1000ayw.
\end{aligned}
$$
Using $.04199<y<.04319$ and $.03943<w<.0402$ separately on each monomial gives $L_2>.128$ and $D_2<-.161$. Thus 2 strictly waits, independently of $B,H$. Every unilateral replacement leaves at least two geometric rival clocks, giving a common geometric tail bound and the original fixed signed uniform payoff.

Exactly 24 raw coordinates are unread in the equilibrium verification: $r_i(T)$ for $i\in\{0,1,3\}$ and $2\in T$. Such exits can occur only through a unilateral replacement by 2, when solely its own reward matters. At fixed singleton matrix 21 of these are higher receipts, including the arbitrary signed pair $(H,-B)$. Every other entry of an incumbent is reachable when it acts or waits against both proper rivals. The quiet player's entire own row enters one inequality $L_2-S_2D_2\ge0$, where its singleton centers all comparisons. In particular at fixed singleton matrix one may choose all seven quiet-player joins first, then meet this inequality by increasing any one higher passive receipt at fixed joins (its coefficient in $L_2$ is positive). The remaining three higher passive receipts in its row are independent as well. At the fixed singleton matrix there are twelve higher incumbent receipts on coalitions avoiding 2. After fixing these twelve at the given calibration, choose the 21 unread higher receipts and any ten of the eleven higher receipts of 2 freely in original coordinates. Then the eleventh receipt of 2 has an explicit closed half-line of successful values from the one guard. Indeed in $L_2-S_2D_2$ the coefficient of a higher passive receipt is its positive monomial times $1+S_2$, and that of a participating receipt is its positive rival monomial times $-S_2$. This gives **31 independent unrestricted higher receipts, followed by one half-line**, after only twelve higher entries are fixed. In addition all strict brackets and guards survive in a neighborhood of the read calibration, so the twelve need only lie in a sufficiently small open neighborhood. This description covers the very prices that cause the funded-mate security test to fail, including two strictly negative actions against certain 12.

The [three-owner graph](FIN4_GLOBAL_MIDDLE__THREE_STATIONARY_OWNERS_AND_THE_QUIET_MATES_TRIPLE_PRICE.md) uses hub 0, proper mates 1 and 2 and quiet 3 at a W9 singleton matrix. Its occurrence of 117376035 counts this joining word among fourteen, and its explicit simultaneous obstruction to a graph and sure openings is at 117310499. The safe-mate W12 example borrowed the joining pattern and sure-face exclusions; the strict W12 equilibrium above omits 2 and uses the unedited safe-mate example's rows. The earlier [opposite W12 triples](ASTRA_TWO_PRICE_TAILS__STATIONARY_THREE_OWNER_ROOTS_IN_W12.md) construct affine directions through each matrix and prove stationary contacts at sufficiently distant points. Here the contacts hold *at the original* table, including with zero change in every read price. The secure-mate obstruction still exhibits an interior product phenomenon but is unnecessary for existence throughout this two-price plane. Resolving the whole word would require handling arbitrary magnitudes also on the read entries and arbitrary hard singleton matrices.

In the labeled census this last choice realizes stationary equilibria in **225,026 residual strict words at the printed matrix**. Precisely nine edges, those wholly within the nonempty subcube on 013, retain their signs; the other nineteen are free. For an incumbent the four edges with 2 present are disjoint pairs of receipts in its row, so their required differences can be assigned independently even holding its singleton-2 receipt fixed. For the outsider use the passive-price adjustment above. To reproduce the count, generate the 597 baseline masks as in [the census script](../experiments/FIN4_MATCHED_CHORD_PARTIAL_WORDS.py). Keep bits for ordered edges $(s,h)$ with $h\mathbin{\&}4=0$, obtaining mask 2818221 and value $117376035\mathbin{\&}2818221=2818081$. Enumerate its $2^{19}$ completions and discard a completion $w$ if $w\mathbin{\&}m=v$ for some baseline $(m,v)$. This counts words with a paid family, without changing the whole-word residual.

[Independent audit of the threshold, sure responses and fully proper 013 support](../feedback/WHOLE_WORD_RETURN__AN_INTERIOR_SECURITY_THRESHOLD_IN_A_HARD_W12_WORD__BY_UNRESTRICTED_ENDGAME.md).

## At every hard W12 matrix, one of three signed core prices can carry the other two

Keep the reversed W12 labels of the original example. Fix **any** hard singleton matrix in that chamber and arbitrary original own levels. Fix every joining increment of every row at its actual magnitude, with arbitrary signs or ties. Also fix all thirteen higher passive receipts except
$$
p=(P_0(13),P_1(03),P_3(01)).
$$
There is a finite cutoff $M_0$ such that **every** $p_0\ge0$, $p_1\le0$, $p_3\ge0$ with $M=|p_0|+|p_1|+|p_3|\ge M_0$ gives a proper stationary 013 equilibrium with 2 quiet. In particular either other price may be zero or bounded, and no ratio is bounded away from zero. Any fixed finite offsets can be added to these three prices, with a possibly larger cutoff. This result applies inside every strict joining word, holding every joining magnitude fixed. The twelve-entry open calibration at the printed matrix is unnecessary on this exterior.

To prove it, put $A=(0,1,3)$, $o=2$, $G_A=G_{AA}$. In the order of $A$ its off-diagonal signs are
$$
\begin{pmatrix}0&+&-\\ +&0&-\\ +&-&0\end{pmatrix},\qquad
\operatorname{sgn}(G_{oA})=(-,+,-).
$$
The [hard W12 inverse-column classification](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force) gives full inverse columns 0,2,3 positive and column 1 negative in these reversed labels. In particular $\det G_A=(\det G)(G^{-1})_{22}>0$. For a core row $i$ with rivals $j,k$ set $(Nu)_i=-G_{ij}u_k-G_{ik}u_j$. Thus $\det N=-\det G_A<0$. Write $\sigma=(1,-1,1)$. For each $i\in A$,
$$
                       v^i=\sigma_i N^{-1}e_i>0.
$$
Indeed the diagonal cofactors of $N$ have signs $(-,+,-)$ by the two-by-two products. Division by the negative determinant gives diagonal signs $\sigma$. The two homogeneous rows in each column force all three entries to have the same sign, since each row has opposite off-diagonal signs.

Write $b^i_h=1/v^i_h$. Multiplying the homogeneous rows by $b^i_jb^i_k$ gives $(G_A b^i)_r=0$ at $r\ne i$. Hence $b^i=\lambda_i G_A^{-1}e_i$ with $\operatorname{sgn}\lambda_i=-\sigma_i$: the diagonal cofactors of $G_A$ have signs $(-,+,-)$ and its determinant is positive. Block inversion gives
$$
 G_{oA}G_A^{-1} e_i=-\frac{(G^{-1})_{oi}}{(G^{-1})_{oo}},
$$
whose sign is also $-\sigma_i$. Therefore $G_{oA}b^i>0$ at all three price axes.

The passage from the axes to the whole triangle uses the **single positive entry in the quiet row**. Every $v=\sum_i s_i v^i$ with $s_i\ge0,\ \sum_i s_i=1$ is strictly positive. Normalize it by $v_1$; then $(v_0/v_1,v_3/v_1)$ lies in the convex hull of the correspondingly normalized vertices (weights $s_i v^i_1/v_1$). For $G_{oA}=(-a,b,-c)$, positivity on the reciprocal odds is exactly
$$
                      a/(v_0/v_1)+c/(v_3/v_1)<b .
$$
The left side is convex on the positive quadrant. The previously proved three strict inequalities give a uniform strict margin everywhere in the closed triangle. All coordinates of $v$ stay in a compact positive interval.

For completeness let the three actual odds be $x_h=1/(M u_h)$ with $u$ near that triangle, and set $s_i=\sigma_i p_i/M$. For a core row use $S=x_j+x_k+x_jx_k$, $D=d_i(j)x_j+d_i(k)x_k+d_i(jk)x_jx_k$. Its exact contact is
$$
              p_i/M=(Nu)_i+{SD\over M x_jx_k}.
$$
On a fixed compact positive neighborhood the final term and its first derivatives in $u$ are $O(1/M)$, uniformly in the direction $s$. In particular the exact equations have a solution near $v=N^{-1}(p/M)$: the continuous map $u\mapsto v-N^{-1}(SD/(M x_jx_k))_{i\in A}$ maps a closed ball of radius $K/M$ around $v$ into itself for a uniform finite $K$. Apply Brouwer. A fixed finite shift in the three prices adds only $O(1/M)$ to the scaled equation. In the quiet row the wait field $L_2-S_2D_2$, multiplied by $M$, tends uniformly to $G_{2A}(1/u_h)_{h\in A}>0$. Thus 2 strictly waits and the proper active contacts give the original signed uniform-equilibrium payoff against all behavioral deviations by geometric rival absorption.

Relative to the [supplied-matrix price cone](UNRESTRICTED_ENDGAME__A_THREE_CORE_PRICE_CONE_AT_THE_SUPPLIED_SINGLETON_MATRIX.md), the same limiting reciprocal-odds matrix appears. The earlier cone chooses a compact ratio box about one strictly positive quiet-slack direction and allows its quiet triple price to decrease quadratically. Here the W12 cofactor signs and convex quiet comparison prove that the **entire oriented price simplex, including its axes**, pays. The [doubled-hexagon negative exterior](CONSTRUCTIVE_FIN4__THREE_LARGE_PAIR_PRODUCTS_ABOVE_A_SURE_OBSERVER_RESPONSE.md#one-large-negative-price-suffices-under-three-separate-upper-ceilings) can also use one large price and bounded others, under its required joining orientation and additional donor signs, by switching to a sure observer if needed. The present signed (+,−,+) exterior uses no joining sign restrictions and retains the three proper actors throughout.

### Allowances chosen after the cutoff

In this orthant the adverse terms of the quiet row may grow with the prices themselves. There are $c>0$ and $M_1$ depending **only on $G$** with the following original-payoff test. Take any price vector on the signed orthant with $M\ge M_1$. In the three active rows require $|d_i(T)|\le cM^{|T|}$ for each nonempty $T\subset A-i$ (nine increments altogether). The twelve active increments involving the quiet owner and all nine other higher passive prices in the active rows are unrestricted. In the quiet row require only
$$
 d_o(T)\le cM^{|T|}\quad(\varnothing\ne T\subseteq A),\qquad
 P_o(T)\ge-cM^{|T|-1}\quad(|T|\ge2).
$$
These upper and lower bounds are independent. In particular joining gains may be arbitrarily negative and passive prices arbitrarily positive. Every fixed set of the unmarked data eventually meets these bounds. To verify the cutoff, choose a fixed positive-radius neighborhood of the reciprocal triangle with a uniform strict quiet margin. There $S=O(1/M)$, $1/(Mx_jx_k)=O(M)$, and the three core joining monomials give $|D|=O(c)$. The core correction in the ball map is uniformly $O(c)$, with constants depending only on $G$. Choose $c$ small enough that the ball stays in the chosen neighborhood. In the observer comparison $M(L_o-S_oD_o)$ the three singleton passive terms give the strict margin, the four higher passive contributions total at least $-O(c)$, and $MS_oD_o\le O(c)$. Reducing $c$ pays all eleven independent adverse allowances at once. This retains the quiet actor throughout and includes the $-cM^2$ triple-price tolerance from the earlier ratio box.

### An intrinsic test and the strict classes it selects

For any invertible singleton matrix of positive determinant choose an omitted player $o$. Require all three active rows to see opposite signs on their two core rivals, and the quiet row to see precisely one favorable singleton. Write $A$ for the triple, and impose
$$
 (G^{-1})_{oo}\ne0,\qquad
 (G^{-1})_{oi}G_{jk}G_{kj}>0
       \quad (i\in A,\ \{j,k\}=A-i).
$$
These conditions depend only on the supplied singleton matrix. The full orthant conclusion and all the preceding allowances hold for the core-price signs $\sigma_i=\operatorname{sgn}((G^{-1})_{oo}G_{jk}G_{kj})$. Indeed the diagonal cofactor of $N$ has sign $-\operatorname{sgn}(G_{jk}G_{kj})$ as for $G_A$, whereas their determinants have opposite signs. The two homogeneous rows give strictly positive signed columns of $N^{-1}$, and the block identity above gives strictly positive quiet slack on each reciprocal generator precisely under the three displayed inequalities. Normalize by the quiet row's single favorable donor and apply the same convexity proof.

In the original [printed labels](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py), the test selects W4 with $(o,A)=(2,013)$ and orthant $(-,+,+)$, and W12 with $(o,A)=(1,023)$ and orthant $(+,-,+)$, for **every hard magnitude**, including when arbitrary nonspecified minors might otherwise vanish. Use the forced full inverse signs $(-,+,+,+)$ in W4 and $(+,+,-,+)$ in W12 together with the directly printed singleton signs. For the 21 particular integer matrices the successful pairs (column, omitted owner) are $(2,0),(3,2),(4,2),(10,0),(12,1)$. This last enumeration tests an original matrix, without the class-wide quantifier.

For clarity W4 and W12 are the **only** strict classes in which the stated one-favorable-donor test must select some observer at every hard magnitude. The printed witnesses already exclude all sixteen outside the five just listed. For the other three use the following strict hard matrices, given by the twelve off-diagonals in row-major order.

| Class | Off-diagonal entries |
|---|---|
| W2 | $-2,-2,6,\ -1,-4,6,\ -3,4,-3,\ -5,4,-1$ |
| W3 | $-1,-2,5,\ -1,-6,5,\ -6,6,-6,\ -4,2,5$ |
| W10 | $-2,-1,4,\ -2,5,-6,\ -1,4,-4,\ 5,-4,1$ |

To reproduce both claims use `matrix` and `column_numerators` from [the exact axis checker](../experiments/SIGN_SELECTED_AXES.py). All printed and added matrices pass `actual_axis(G,canonical(G))` and fail `has_triangle(G)` from the [singleton checker](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py); their signs in each class agree. For each omitted $o$, test the two incidence conditions and use column $i$'s numerator at $o$ in place of $(G^{-1})_{oi}$, since the determinant is positive. The added matrices give no qualifying omission. This classification is specific to the one-favorable-donor sufficient test. Alternative signs, stationary supports, and other constructions can pay further games.

### Sharp open sectors for a three-proper quiet product tending to blank

In the W12 labels write $G_{2A}=(-a,b,-c)$ with $a,b,c>0$. For normalized nonzero prices $p/M\to s$ put $u=N^{-1}s$. In fact any compact set of directions satisfying
$$
 u_1>0,\qquad b u_0-a u_1>0,\quad b u_3-c u_1>0,\qquad
 (b u_0-a u_1)(b u_3-c u_1)>ac u_1^2
$$
admits the same proper 013 stationary product with 2 quiet at all sufficiently large $M$, uniformly on the set at fixed unmarked inputs. The inequalities are equivalent to $u>0$ and $G_{2A}(1/u)>0$. The displayed region is convex, since its quadratic condition on the two positive factors is a rotated second-order cone. It contains every normalized direction of the preceding signed price simplex. The same bounded-error Brouwer proof applies using this compact set in place of the triangle.

Conversely, outside the **closure** of that sector no sequence on this support can have all three hazards tending to zero as $M\to\infty$, even if their ratios are unbounded. Let $z_i=1/x_i$, $Z=\max_i z_i$ on a purported sequence. In a core row, the error in $p_i=(Nz)_i+SD/(x_jx_k)$ is $O(1+z_j/z_k+z_k/z_j)=o(Z)$ since $\min_i z_i\to\infty$. Nonsingularity gives $M$ comparable to $Z$ and $z/M\to u\ge0$. The quiet field on the same sequence implies
$$
 (b+\epsilon)x_1\ge(a-\epsilon)x_0+(c-\epsilon)x_3,
 \qquad\epsilon\downarrow0,
$$
because all nonsingleton and $S_2D_2$ terms are $o(x_0+x_1+x_3)$ at the fixed unmarked table. After multiplication by positive reciprocal odds this gives $bu_0\ge a u_1$, $bu_3\ge c u_1$, and $bu_0u_3\ge a u_1u_3+c u_0u_1$. These are exactly the weak cone inequalities together with $u_1\ge0$. They define its closure: adding any positive multiple of an interior point to a point of the closed rotated cone makes the inequalities strict, including $u_1>0$. Thus the interior and exterior tests meet at an explicit boundary. A boundary direction can depend on lower-order prices. This argument leaves other stationary supports, hazards bounded away from zero, and general private calendars free.
