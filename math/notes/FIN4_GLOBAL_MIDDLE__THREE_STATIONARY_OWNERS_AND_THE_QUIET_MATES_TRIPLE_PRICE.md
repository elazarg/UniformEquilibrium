# Three stationary owners and the quiet mate's triple price

Write centered singleton receipts as G, higher passive receipts as P and directed joining increments as d. Use four distinct roles h,j,k,l. Fix all singleton entries and joining increments, and arbitrary signed own levels. For i in {j,k} let n be the other of j,k. Suppose
$$
 G_{ih}<0<G_{in},\quad d_i(h)>0,\quad d_i(n),d_i(hn)<0,\qquad G_{hj},G_{hk}<0 .
$$
Take h's odds x>0, l absent. Against x and its mate's odds w, i's stationary wait-minus-quit field in odds units is
$$
 F_i=G_{ih}x+G_{in}w+P_i(hn)xw-(x+w+xw)[d_i(h)x+d_i(n)w+d_i(hn)xw].
$$
This quadratic in w has negative constant and strictly positive leading coefficient for every x. There is one positive simple root. Let the resulting odds of j and k be y(x),z(x). At zero they are asymptotic to
$$
 y/x\to r_j=-G_{kh}/G_{kj},\qquad z/x\to r_k=-G_{jh}/G_{jk}.
$$
At infinity the mate's odds in row i converge to d_i(h)/(-d_i(hn)), by dividing the field by x squared and bracketing the simple limiting root. Both endpoints are independent of the active pair prices. Each mate odds decreases as its own defining price increases.

Near zero h's field is negative by the signed singletons. At infinity use the limiting two-rival product. If h's field there is positive, the intermediate value theorem gives a finite three-proper stationary product with all three active owner guards. Otherwise that same two-rival product, independently repeated after refusal, supplies the punishment for sure h at that limiting product: writing S for the sum of nonempty rival odds monomials, L for their passive sum and D for their joining sum, the refuser's centered cap is max(L/S,(L+D)/(1+S))≤D when L−SD≤0. The two rivals' sure-h contacts follow from their limiting odds above. The fourth owner's guards are additional in both alternatives.

## Uniform positive passive-price exterior

Suppose also that G_lh>0 and
$$
 G_{lh}+\min(G_{lj},0)r_j+\min(G_{lk},0)r_k>0,\qquad
 d_l(h),d_l(hj),d_l(hk),d_l(hjk)<0.
$$
Fix any finite lower bounds for the two active prices P_j(hk),P_k(hj) and the two quiet-row prices P_l(jk),P_l(hjk). Then sufficiently large P_l(hj) and P_l(hk), with unrestricted ratios, pay the fourth owner on the entire curve. All other higher passive receipts, including the hub's P_h(jk), can be chosen subsequently without bounds. The preceding alternatives give actual uniform payoffs. Every proper triple leaves two recurring rivals under each deviation. On the sure opening only the refuser can reach the stated stationary punishment. In both cases geometric absorption gives the signed finite-horizon result.

Indeed y,z have bounded upper envelopes from the two active price floors, tending to the same slopes at zero. These envelopes are bounded on the entire half-line. Take the two marked quiet prices nonnegative. Near zero the quiet passive sum has a positive linear lower bound by the displayed strict inequality and the envelopes, uniformly before all permitted prices. The joining sum times the nonempty odds sum is O(x²) there. At large x all terms of the quiet joining sum carrying h are strictly negative, including the linear d_l(h)x, while its other terms are bounded. Thus minus the joining sum times the nonempty odds sum grows at least quadratically; the potentially negative passive terms are bounded below by −O(1+x). On a compact intermediate interval of x, at y=z=0 the quiet field is x(G_lh−xd_l(h))>0. By compactness the lower-bound field with both marked prices zero is positive whenever y+z is sufficiently small. On the remaining compact rectangle x(y+z) is bounded away from zero, so increasing both marked prices raises the field uniformly. At sure h the quiet player's four comparisons conditional on h are all strictly negative.

This differs from weighted collision dominance, whose hypotheses control the other higher entries, and from the dominant passive matched-pair theorem, whose marked pairs consist of two singleton donors unfavorable to their recipient. Here the two marked pairs both contain h, a favorable donor to l. The two scalar graph equations use the same ordinary stationary fields as the three-child and Schur constructions. The raw sign hypotheses and endpoint/punishment choices here are specified individually.

## A residual-word obstruction to transferring the fourth guard

Use printed W9, mates 03 and 12, +3 on favorites and −1 on nonmates, h=0,l=3. For i=1,2 and its mate n, take d_i(h)=1, d_i(n)=−3, d_i(hn)=−1 and P_i(hn)=1. Set all four of its joins containing 3 positive, of magnitude one. For h set d_h(1),d_h(2),d_h(12) equal to −1. For l set d_l(1)=d_l(2)=1 and the other five joins equal to −1. Set all unspecified higher passive receipts to zero except P_l(012)=−1000. Remaining h joins can have either sign, for instance magnitude one according to printed word **117310499**. Own levels may be arbitrary.

Each mate contact now factors as minus (1+x+w+xw) times x−3w−xw. Thus y=z=x/(3+x). The h field is −2y+(2y+y²)². Its unique positive zero satisfies y(2+y)²=2, whence 1/3<y<2/5 and 3/2<x<2. The l passive sum is 3x−2y−1000xy²<6−1000/6. Its odds sum is less than 5, the absolute joining sum is at most this odds sum, and hence its stationary wait field is negative. If P_l(012) is instead sufficiently positive, the very same three-owner product strictly pays the fourth guard. This is a direct dependence on one unused payoff of the active triple.

The limiting sure h product has both mate odds one and normalized joining numerator −3. Every h passive receipt is at least −1, so its optimized post-refusal cap is at least −1 even against arbitrary punishment (take increasingly late deterministic quits). Hence it refuses. The other two pure rival responses at sure h each have a sole sure rival with joining increment −1, so h refuses there too. Since l strictly waits against any sure h, these are all sure-h products. At any sure l both 1 and 2 strictly join since every one of their gains conditional on l is positive. Then l strictly prefers waiting regardless of h, excluding sure l. There is no alternative graph by a change of roles: for pair 12 a hub 3 violates d_i(hn)<0; for pair 03 either hub 1 or hub 2 violates d_0(h)>0. Only favorite pairs can serve as the positive-reciprocal entrants. Other stationary or sure equilibria are not tested.

For the four-test baseline use cube, masks, face_events, fan_events, tree_events and pack_events from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND.py in math/experiments. Enumerate the sixteen assignments of h's four joins containing l, holding the other signs as displayed. In each case compute the 28-bit word and discard it if word & mask equals value for any baseline mask. The surviving fourteen are
117310499, 117376035, 131990563, 132056099, 134087715, 134153251, 249431075, 249496611, 251528227, 251593763, 266208291, 266273827, 268305443, 268370979.
Each such word contains both the displayed obstructed three-owner product and, after increasing only the quiet triple price, a paid three-owner product. This is an obstruction to the proposed graph exhaustion; the status of unrestricted Fin4 is open.

## The union with all sure openings still misses a completion of 117310499

On the first calibration of this word a different opening does pay: 2 is sure, h waits, and 1 and 3 have odds 1 and 3. Their indifferences follow from their two relevant joins. All h gains conditional on 2 are negative. The joining numerator of 2 against that product is −3+3+3=3, and after refusal certain h caps its centered receipt at zero.

Here are changed magnitudes preserving that same strict word. All rows are listed as gains against increasing nonempty binary rival masks (bits are printed player labels). Use the same singleton matrix, and let the own levels be one.
$$
\begin{array}{c|rrrrrrr}
0&-1&-1&-1&-1&2&-1&-1\\
1&1&-1&-100000&1&1&1&1\\
2&1&-10&-1&1&1&1&1000\\
3&-1&1&-1&1&-1&-1&-1
\end{array}
$$
Set all higher passive receipts to zero except P_3(012)=−M. Every owner other than 3 can obtain at least −1 in centered units after refusing any sure action: wait for an increasingly late deterministic date and quit there. The probability of a simultaneous rival draw on that date tends to zero, and all passive receipts and the own singleton exceed or equal −1.

If 3 is sure both 1 and 2 are sure, whereupon 3 strictly refuses. If 0 is sure then 3 strictly waits. The two rivals 1 and 2 have anti-coordination best replies. At either asymmetric pure response 0 leaves the pair. At their only proper response the odds are 1 for player 1 and 1/100000 for player 2. The joining numerator for 0 is −1−2/100000<−1, which fails even with optimized punishment. If 2 is sure then 0 strictly waits. The reduced 1,3 game has unique proper response, both odds one: 1 wants to join exactly when 3's odds exceed one, whereas 3 wants to join exactly when 1's odds are below one. For 2 the joining numerator is −10+1+1=−8, again too low.

Suppose 1 is sure. The previous exclusions permit treating only the case in which its three rivals have finite odds. Write a,v,w for the odds of 0,2,3. Player 3 must participate: with w=0, first 0 and then 2 strictly wait, whereupon 3 wants to join. Its indifference now requires v=(1−a)/(1+a), hence 0≤a≤1. At a=0, this gives v=1 and 2's indifference gives w=10; player 0 strictly joins with numerator −1−v+(2−v)w>0. At a=1, v=0 and 0's indifference requires w=1/2. Player 2 then strictly joins, because its numerator is −10−a+(1+1000a)w. In the remaining interior 2 and 0 enforce
$$
 w=(10+a)/(1+1000a)=(1+v)/(2-v).
$$
Thus 1/2≤w≤2, 8/1999≤a≤19/998 and v>.96. Player 1's joining numerator is
$$
 a-v+w-100000av+aw+vw+avw<-1.
$$
This excludes every sure opening for every M, with arbitrary punishment after refusal.

On the original graph, positive odds of 1 and 2 still tend to zero linearly as x decreases to zero, giving F_0<0 there. At infinity their limit is (1,1/100000). The resulting F_0 equals
$$
 -1-1/100000+(1+2/100000)^2>0 .
$$
Its roots therefore lie in a compact subinterval of (0,∞) independent of M, and every coordinate of every such product is bounded away from zero there. The quiet field decreases by Mxyz when its originally zero passive triple price decreases to −M. All its other terms are bounded on that compact interval. Consequently some finite M₀ excludes every quiet-3 root for all M>M₀. No relabeling supplies another graph under the required singleton and join hypotheses. This example excludes the union of these three-owner graph profiles and every sure opening. The sign word itself and other original equilibria remain open to other producers.
