# A changing second phase on the negative reciprocal core

**Result.** On literal census witness 14, a proper two-pair calendar, a period-two calendar with five occupied player-date positions, and a sure opening with a refusal punishment fit together across an entire signed participating-price line. No pure first-quitter coalition equilibrates anywhere on this line. The whole-line conclusion persists under independent small perturbations of the other rewards. The interval of the middle construction can have arbitrary length on the given singleton matrix. The general sign class has arbitrary higher rewards, for which existence remains open. These are ordinary mathematical proofs.

## Which two-phase boundary is available from the sign class

In the original witness labels the positive donors in rows \(0,1,2,3\) are respectively \(3,2,01,01\). Thus the pairs \(L=01,H=23\) are both mutually negative internally, and both core owners in \(H\) receive positive singleton payoffs from either leaf. The [sign-class census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) and the [reciprocal-core calculation](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md) apply on the hard singleton branch, including a positive inverse column at both leaves. This is the unique census class with a mutually negative reciprocal pair whose two members see both outside singleton donors positively.

Center every row at its original own singleton. For a proposed period of two alternating \(L,H\), let \(x_i\) be positive stopping odds at the owner's scheduled date, \(a(i)\) its same-date partner, \(B_i\) the other pair, \(\Pi_i=Z_i(i a(i))\), \(c_i=\Pi_i-G_{i,a(i)}\), and \(K_i=Z_i(B_i)\). With \(\Pi_i=0\), the [two-pair degree producer](../exports/TWO_PAIR_JOIN_CAP_UNIFORM_EQUILIBRIUM.md) gives a nonzero complementary root of
\[
 E_i=G_{ij}x_j+G_{ik}x_k+K_i x_jx_k
       -c_i x_{a(i)}(1+x_j)(1+x_k),\qquad \{j,k\}=B_i .
\]
On the hard branch nonzero roots exist and form a compact set separated from zero. The active-date indifferences determine these roots without using any participating rewards from the other date. To implement the root one must also compare each owner's unrestricted option of quitting on that other date.

At zero scheduled-pair premiums every nonfull root uses both core players and just one leaf \(i\). A pair of active players in opposite blocks would require a nonzero singleton comparison to vanish on either active row. A pair in the same block would require cancellation of its strictly negative internal singleton, while singleton supports are impossible by the degree producer's feasibility argument. With one owner \(i\) active alone in its block and \(j,k\) in the opposite block, the equations in rows \(j,k\) require \(G_{ji},G_{ki}>0\), hence \(i\) must be a leaf. In this case put
\[
 r=x_i/(1+x_i),\quad a_j=G_{ki}/(-G_{kj}),\quad a_k=G_{ji}/(-G_{jk}).
\]
The only candidates have \(x_j=a_jr,\ x_k=a_kr,\ 0<r<1\), and
\[
 G_{ij}a_j+G_{ik}a_k+K_i a_ja_kr=0
\]
with the missing leaf's inequality \(E_{a(i)}\ge0\). The constant term is the diagonal at \(i\) of the leaf Schur complement after eliminating the core, strictly negative on the hard branch by the reciprocal-core calculation. Each leaf therefore gives at most one candidate and only if \(K_i>0\). All full roots have positive quiet-date values \(c_i x_{a(i)}>0\) at zero scheduled premiums. Their quiet-date joining prices can nevertheless exceed these values.

For comparison, let \(G\) be any hard matrix. In the [stationary-gap construction](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) all participating native rewards are zero, and no nonzero stationary comparison root exists. Opening with a sure owner cannot work there even with an arbitrary tail: owners facing a sure rival compare Quit against its passive receipt, and the sure owner can wait and then secure zero native by a finite quit. These necessary comparisons are precisely the same stationary inequalities at a sure vector because the forced offers vanish identically. Strict compactness excludes near-sure opening hazards at positive reach in vanishing-regret profiles as well. Hence a uniform strategy of using stationary profiles or a sure opening with a punishment cannot decide any of the 21 classes. The construction below uses finite proper collision probabilities.

## The actual reward line and the two outside regions

Take literal witness 14
\[
 G=\begin{pmatrix}
 0&-1&-2&3\\-1&0&3&-2\\1&3&0&-3\\2&1&-3&0
 \end{pmatrix}.
\]
Its determinant is one. Fix \(D>2\). Use the following centered higher rewards and set remaining higher entries to zero. Below \(123\) denotes the set with those three labels.

| Recipient | Nonzero higher rewards |
|---|---|
| 0 | \(Z_0(23)=7,\ Z_0(023)=T,\ Z_0(123)=1,\ Z_0(012)=Z_0(013)=-1\) |
| 1 | \(Z_1(23)=2,\ Z_1(03)=5/3,\ Z_1(02)=(9+5D)/6,\ Z_1(123)=5/2,\ Z_1(0123)=1\) |
| 2 | \(Z_2(01)=2,\ Z_2(03)=-2,\ Z_2(012)=3,\ Z_2(123)=-1\) |
| 3 | \(Z_3(01)=9,\ Z_3(02)=-D\) |

All four original own levels can be chosen arbitrarily. Each player may replace its entire private stopping law, including by Never. No pure nonempty first-quitter set works. At each singleton some negative outsider strictly joins. Each cross pair has a participant receiving zero who would earn a positive singleton by withdrawing. At \(01\) player 2 joins and at \(23\) player 1 joins. In \(012,013\) player 0 withdraws. In \(123\) player 2 withdraws. In \(023\) player 1 joins and at the grand player 0 withdraws. These strict pure comparisons are independent of \(T\). For at least one positive original own singleton the all-Never prescription also fails.

On date \(A\) use odds \(x_0=x_1=1\) and both core owners wait. On date \(B\) use odds \(x_2=1,x_3=1/2\) and both leaves wait. The two pairs' native values at the two phases are
\[
 V^A=(0,0,3/2,3),\qquad V^B=(1,1,0,0).
\]
The three quiet tests other than player 0 are strict. On \(B\), player 0's immediate offer is \(T/6\); its quiet value is one. Hence this exact calendar works for all \(T\le6\).

There is a sure opening for \(T\ge 3+3D/2\). Take player 0 sure, player 1 quiet, and players 2,3 with odds \(2/D,1/2\) respectively. A refusing 0 then faces only player 1 quitting surely at the next date on a joint blank. This caps its remaining native reward at zero. At the opening, against the core odds \(z=2/D,1/2\), its passive and joining offers after multiplication by their odds denominator are \(3/2+(3/2)z\) and \(Tz/2\). The two core owners get zero from Quit. Their Wait numerators against sure 0 are \(1-2(1/2)=0\) and \(2-Dz=0\). Player 1 strictly prefers to wait by the comparisons below. Thus all four complete caps hold. The open gap between the two thresholds has length \(3(D-2)/2\).

## The intermediate physical branch

On \(A\) keep the same odds \((1,1,0,0)\). On \(B\) use odds
\[
 (\sigma,0,z,1/2),\qquad z=\frac{3+2\sigma}{3+D\sigma},\qquad T=3+3/z .
\]
As \(\sigma\) increases from zero to infinity, \(T\) increases from 6 to \(3+3D/2\). The date now actually has an additional private quitter. The intended values remain exactly \(V^A,V^B\) above.

At \(A\) the two moving players' forced offers vanish; waiting has value zero since each faces its negative mate with probability \(1/2\) and next gets one after a blank. The core observers' waiting values are \((1+3+2)/4=3/2\) and \((2+1+9)/4=3\). Their joining offers are \(3/4\) and zero.

At \(B\), owner 0's waiting numerator in the core odds denominator is \(-2z+3/2+7z/2=(3/2)(1+z)\); its joining numerator is \(Tz/2\), the same. For owner 1 multiply the difference between Wait and the proposed value one by \((1+\sigma)(1+z)(3/2)\). With its next value zero the resulting expression is
\[
 \tfrac52(z-1)+\sigma[-5/3+(5D/6)z]=0 .
\]
Its joining offer is below one. Conditional on 0 being absent it is \((5/2)q_2q_3\le5/12\); conditional on 0 being present it is \(q_2q_3\le1/6\). For player 2 its Wait numerator after clearing the probabilities of the rival 3 and clearing \(1+\sigma\) is \(-3/2+3/2+\sigma[1-2(1/2)]=0\). For player 3 the corresponding numerator is \(3-3z+\sigma(2-Dz)=0\). Both core joining offers vanish. These are the four owners' complete phase comparisons.

With finite positive odds each player faces positive geometric rival absorption per period even after deviating. Iterating the inequalities bounds every finite deadline and Never by the stated values. Adding the original row levels back and taking horizon averages gives a fixed uniform-equilibrium target at each fixed table. For the sure opening all deviations also absorb with the displayed punishment. Reversing the order of the two dates by itself merely shifts the same period. The new hazard of 0, followed eventually by the actual sure continuation, is what covers the intervening prices.

## Stability of the whole line

Fix \(D=8\) and let \(\theta=\sigma/(1+\sigma)\in[0,1]\). There is a neighborhood of the other original rewards, including the singletons, on which every real \(T\) still has a uniform-equilibrium payoff. In the perturbed calculation use odds \(x_0,x_1\) on \(A\) and \(x_2,x_3\) on \(B\); prescribe the additional player 0 probability \(\theta\) on \(B\).

For general nearby rewards define the two active values at \(A\) as the forced offers of 0 and 1 there, and the two active values at \(B\) as the forced offers of 2 and 3 there. Use these to compute the other four phase values by waiting on the other respective date. In particular, use *Wait* to calculate player 0's value on \(B\), independently of \(T\). Impose four equations stating indifference at the favored date of each player. All these equations are smooth and independent of \(T\); the fifth indifference uniquely sets \(T\), since both rival core hazards on \(B\) are positive. On the resulting curve the actual prescribed value at \(B\) also equals this calculated Wait value for player 0. For the other three owners the silent action guards have strict margins along the compact unperturbed curve.

For an explicit transversality check, at the unperturbed table use the following positive row scalings of the four equations. Write \(D_B=(1+x_2)(1+x_3)\), \(U=49/6\), and let \(W_2,W_3\) be the two core owners' waiting values on \(A\). The four left sides are
\[
\begin{aligned}
 E_0&=-2x_2+3x_3+7x_2x_3-x_1D_B,\\
 E_1&=(1-\theta)(3x_2-2x_3+2x_2x_3)+\theta(-1+Ux_2+5x_3/3)-x_0D_B,\\
 E_2&=(1-\theta)(-3x_3+W_2)+\theta(1-2x_3),\\
 E_3&=(1-\theta)(-3x_2+W_3)+\theta(2-8x_2).
\end{aligned}
\]
At \(x=(1,1,z,1/2)\), write the columns of the Jacobian in groups \((x_1,x_3)\) and \((x_0,x_2)\), and the rows in groups \((E_0,E_2)\) and \((E_1,E_3)\). The top-right block vanishes; the two diagonal determinants are
\[
 7/2+3z/2+\theta(-1/2+3z/2),\qquad
 (3/2)(1+z)(3+5\theta)-(5/4)(1-\theta)(5/2+25\theta/6).
\]
For the first determinant \(z\ge1/4\) gives a strict lower bound of three. For the second, replacing \(1+z\) by \(5/4\) and \(1-\theta\) by one gives a lower bound of \(5/2\). The compact uniform implicit function theorem therefore gives a continuous positive curve of the four favored-date indifferences on every sufficiently nearby table. The fifth pricing equality defines a continuous \(T(\theta)\). Its endpoints stay strictly ordered; every price between them is attained. At \(T\le T(0)\) the first calendar still satisfies all comparisons since player 0 remains quiet on \(B\).

At \(T\ge T(1)\) start directly at \(B\) with player 0 sure. All other players face a sure rival, so their comparisons from the curve are actual first-date comparisons. Only 0 needs a refusal tail. Write \(J=Z_0(01)\) at the perturbed table. The calculated post-blank value on \(A\) is \(q_1^A J\). If \(J\le0\), a sure 1 on the next date caps 0 at \(\max(G_{01},J)=J\le q_1^A J\), since \(G_{01}<J\) nearby. If \(J>0\), there is a diffuse solo-1 refusal punishment with limiting cap at most zero, strictly below \(q_1^A J\). Indeed a joining collision at a pulse of mesh \(\epsilon\) pays at most \(\epsilon |J|\), while all earlier passive receipts are negative. Player 1 can be prescribed to quit almost surely on the finite block. All unilateral replacements thus face eventual absorption. Raising \(T\) only increases 0's present sure quitting offer, as needed. The strict pure-vertex losses established above persist in a small common neighborhood throughout the price line because those deviations are independent of \(T\).

## Testing the uncovered cases

For an arbitrary table, a simple comparison of fixed split and sure thresholds is insufficient. Even the present example can reverse the two thresholds by an arbitrarily large amount. A sufficient test for the intervening prices is a connected set of physical favored-date roots through \(0\le\theta\le1\), with the three silent comparisons, both rival core hazards positive, and the endpoint's actual punishment cap bounded by its priced continuation. A general counterexample need not provide this curve. Raw tables can change the signs of the scheduled-pair preferences, break a silent player's inequality, or select a different pure best response in the core subgame after 0 is sure. None of these follows from the 12 strict singleton signs. In particular the endpoint mixed response against sure 0 requires opposing signs of the pure joining differences for each core player against 0 with and without its core partner. The participant and passive pair/triple entries governing those comparisons are free on the full class.

## A robust entire price line at every hard singleton matrix in the class

Now fix **any** hard singleton matrix of witness 14, allowing all twelve magnitudes to vary independently subject to the necessary singleton conditions. Write its rows as
\[
 (0,-a,-b,c),\quad (-d,0,e,-f),\quad (g,h,0,-i),\quad (j,k,-l,0)
\]
with positive letters. There is an open subset of the remaining 43 centered higher coordinates such that the **entire** coordinate line \(T=Z_0(023)\) has a uniform-equilibrium payoff. One can choose the open set so that all pure nonempty first-quitter coalitions fail throughout. Only this last section uses the letters \(i,j\) as positive parameters. The other higher coordinates in the open set are genuine neighborhood variables; arbitrary values for all 43 at once remain open.

The off-diagonal leaf Schur entry
\[
 -a-bk/l+ch/i>0
\]
follows from the reciprocal-core calculation above. Fix \(s>0\), put
\[
 w=(hc-ai)/[i(a+c)]>0,\qquad t=cw/[a(1+w)] .
\]
In particular \(iw(1+t)=ht\). Choose \(z_0>0\) sufficiently small as specified below, then \(D>j/z_0\). The price-line calendars have odds \((s,t,0,0)\) on \(A\) and \((\sigma,0,z,w)\) on \(B\), where
\[
 z=(l z_0+j\sigma)/(l+D\sigma),\qquad T=c(1+1/z).
\]
As before the auxiliary left root uses \(\sigma=0\) for lower prices, and the right sure opening uses \(z=j/D\). Their threshold difference is \(c(D/j-1/z_0)>0\), with no finite upper bound as \(D\) varies.

Take all internal scheduled-pair participating rewards zero and set the opposite-pair passive rewards to
\[
\begin{aligned}
 K_0&=c+b/w,\\
 K_1&=[ds(1+z_0)(1+w)-ez_0+fw]/(z_0w),\\
 K_2&=[iw(1+s)(1+t)-gs-ht]/(st),\\
 K_3&=[l z_0(1+s)(1+t)-js-kt]/(st).
\end{aligned}
\]
Let \(L=(fw+ds(1+w))/z_0>0\). Set
\[
 Z_2(03)=-g/w,\quad Z_3(02)=-D,\quad Z_1(023)=0,\quad
 wZ_1(03)=d+ds(1+w)-Lj/l,\quad Z_1(02)=ds(1+w)+LD/l .
\]
The proposed phase values are
\[
 V^A=(0,0,iw,lz_0),\qquad V^B=(at,ds,0,0).
\]
Indeed the two occupied leaf equalities on \(A\) follow from \(G_{01}=-a,G_{10}=-d\), and the two core waiting values there follow from \(K_2,K_3\). On \(B\), player 0's Wait numerator is \(at(1+z)(1+w)\), which equals the Quit numerator \(Tzw\). Player 1's Wait-minus-\(ds\) numerator is
\[
 L(z-z_0)+\sigma(L/l)(Dz-j)=0.
\]
The two core indifferences on \(B\) reduce to \(-iw+iw+\sigma(g-g)=0\) and \(l z_0-l z+\sigma(j-Dz)=0\). To this point all unlisted higher rewards are zero.

One can keep all three silent guards strict and spoil every pure vertex. At \(012\) give 2 a participating reward strictly between \(K_2\) and \(iw(1+s)(1+t)/(st)\); the interval is nonempty since \(gs+ht>0\). Against \(23\) let player 1 join at \(K_1+1\), and against either single core set \(Z_1(12)=Z_1(13)=-N\) with \(N>0\) sufficiently large. When 0 is absent on \(B\) its Quit numerator is \(-N(z+w)+(K_1+1)zw\), strictly below its positive waiting value times the denominator for all \(j/D\le z\le z_0\). When 0 is present at \(B\) let \(Z_1(0123)\) be strictly between zero and \(ds\); all of 1's lower participating rewards against a set containing 0 are zero. Its Quit value on that event is therefore also strictly below \(ds\). Impose \(Z_0(123)=1,\ Z_0(012)=Z_0(013)=-1,\ Z_2(123)=-1\). The original quiet core offers on \(A\) are strictly below \(iw,lz_0\) by the chosen interval on 2 and the zero offer on 3. These changes leave all active equalities intact. The same pure losses listed for the literal example apply: the negative scheduled mate defeats a singleton, each cross pair has a member preferring its positive singleton, 2 joins \(01\), 1 joins \(23\) and \(023\), 0 withdraws at \(012,013,I\), and 2 withdraws at \(123\). At the sure opening the one-player refusal punishment is unchanged. In particular this production works at arbitrary original own levels.

For stability write \(\theta=\sigma/(1+\sigma)\), use the same four favored-date equations as above, and evaluate at the displayed exact curve. The derivative of 2's waiting value \(W_2\) on \(A\) with respect to its first leaf \(x_0\) is
\[
 [iw(1+t)-ht]/[s(1+s)(1+t)]=0 .
\]
Write
\[
 B_2=\partial_{x_1}W_2=[iw(1+s)-gs]/[t(1+s)(1+t)],\qquad
 B_3=\partial_{x_0}W_3=[l z_0(1+t)-kt]/[s(1+s)(1+t)] .
\]
The same row and column order gives a zero top-right block: row 0 has zero \(x_2\)-derivative by the choice of \(t,K_0\). For \(C(z)=c/(1+w)+[c/(1+w)+b/w]z\) the two diagonal determinants are
\[
\begin{aligned}
 D_1={}&a(1+z)(1+w)[(1-\theta)i+\theta g/w]-(1-\theta)B_2 C(z),\\
 D_2={}&d(1+z)(1+w)[(1-\theta)l+\theta D]
       -(1-\theta) B_3 L[(1-\theta)+\theta D/l].
\end{aligned}
\]
For \(D_1\) at \(z=0,\theta=0\), use \(B_2\le iw/[t(1+t)]\) and \(c/(1+w)=at/w\). The determinant is at least \(ai[(1+w)-1/(1+t)]>0\). At \(z=0,\theta=1\) it is also positive; its dependence on \(\theta\) is affine. Compactness gives \(D_1>0\) on \(0\le z\le z_0,\ 0\le\theta\le1\) for all sufficiently small \(z_0\). Further decrease \(z_0\) so \(B_3<0\). Then \(D_2>0\) on the same rectangle. Choose \(D\) after this choice of \(z_0\). The four roots, their three strict silent guards and the jointly continuous price function persist under arbitrary sufficiently small independent changes of the other rewards. The proof at \(\theta=1\) uses the true refusal cap at the sure opening exactly as in the literal example. Thus this is an open set of complete price lines at the chosen singleton matrix. If instead the necessary singleton conditions fail, the existing singleton exits already settle all completions.

## What mutually forced sure leaves imply

Here is a finite test on arbitrary higher rewards. Assume that in every three-player Nash response to a sure 0 at the first date, player 1 is sure, and conversely that every response against sure 1 makes player 0 sure. The two-player responder game of 2 and 3 against both sure leaves is a single common game. If it has a unique Nash response, that response passes both actual leaf comparisons, hence there is a genuine equilibrium on this first date. Each owner faces a sure rival. If \(c_0,c_1>0\) and the common core has a Nash response with neither core joining, the pure pair \(01\) itself equilibrates.

For generic strict payoff comparisons, failure therefore requires two strict anti-coordination core responses, accompanied by their one mixed response. Indeed a binary two-player game with several regular equilibria has two antipodal pure responses and one mixed one. The pure responses cannot include the quiet pair by the preceding argument. Further, the two leaves must each accept a different pure core response and both must reject the mixed response. To see this, fix one sure leaf. In the three-player responder game every equilibrium has the other leaf sure. Strictness of that leaf's one-coordinate comparison means its local index is exactly the index of the core response. The two pure indices are \(+1\), the mixed index is \(-1\), and the total is one by the index theorem for a finite nondegenerate game (equivalently by degree of the projected best-response gains on the cube). Thus the subset of core equilibria where that leaf accepts has sum one. A core equilibrium accepted by both leaves immediately solves the original game. Disjoint subsets of these three roots each of sum one must be the two different pure roots.

This opposite-pure case is physically realizable at **every** witness-14 matrix, even with no sure opening for *any* of the four owners. Specify joining increments
\(\Delta_i(S)=Z_i(S+i)-Z_i(S)\) for each nonempty rival subset. These increments on all nonempty faces are independent raw data once one also chooses the passive higher entries. If the other leaf is sure, prescribe the multilinear gain fields of 0 and 1, respectively, as
\[
 \Delta_0=1+q_3-7q_2,\qquad \Delta_1=1+q_2-4q_3 .
\]
If the other leaf is absent, prescribe the pure gains of 0 on rival sets \(2,3,23\) as \((-1,2,-5)\), and those of 1 on the same sets as \((M,M,M)\), \(M=100\). For each core owner give a positive gain \(\lambda_i\) against every nonempty subset of the leaves when the other core member is absent. When the other core member is present, use the following gains in units of \(\lambda_i\), indexed by the four possible leaf subsets:
\[
 \begin{array}{c|rrrr}
     &\varnothing&0&1&01\\ \hline
   2&1&1&-1&-1\\
   3&1&-3&1&-3
 \end{array}
\]
Choose \(\lambda_i\) at least the magnitude of its negative singleton from the other core player. All four same-partner joining advantages are strictly positive. One can make every participating reward of 3 nonnegative: its singleton-rival entries already are, and each higher passive entry can first be chosen at least \(\max(0,-\Delta_3(S))\).

With 0 sure and \(u=q_1\), the core gains in their own positive units are \(1-2u q_3,\ 1-4q_2\). The response of 2 alone is always a core equilibrium and makes 1 strictly prefer joining. The extra responses, when \(u\ge1/2\), select 3 alone or mix with \(q_2=1/4,\ q_3=1/(2u)\); player 1 strictly prefers waiting there. At \(u=1/2\) the additional segment \(q_3=1,\ 0\le q_2\le1/4\) also makes 1 strictly prefer waiting. Thus the unique three-player response has \(u=1\) and just 2 joining. Leaf 0 strictly withdraws. With 1 sure and \(v=q_0\), the core gains become \(1-2q_3,\ 1-4v q_2\). The always-present response is 3 alone, at which 0 joins. For \(v\ge1/4\) the extra responses have 2 alone or \(q_3=1/2,\ q_2=1/(4v)\). These, and the boundary segment \(q_2=1,\ 0\le q_3\le1/2\), make 0 strictly prefer waiting. Thus the unique three-player response has 0 sure and just 3 joining, at which 1 strictly withdraws.

With 2 sure, 0 strictly waits for all mixtures. Consequently 3 strictly joins and then 1 strictly joins, making 2's gain negative. With 3 sure the gain signs for its three respondents are those of
\[
 2-7q_2,\qquad (1-q_0)M+q_0(q_2-3),\qquad 1-2q_1 .
\]
If \(q_2\) were 0, then \(q_0=1,\ q_1=0\), forcing \(q_2=1\); the other endpoint likewise forces the opposite endpoint. Hence the unique response has \(q_1=1/2,\ q_2=2/7,\ q_0=7M/(7M+19)\). Against this row the joining advantage of sure 3 versus refusal followed by a guaranteed native zero on a blank equals \(\lambda_3(9-11q_0)/14<0\). The guarantee is available by quitting at the next date because all this player's participating rewards are nonnegative. The four sure-opening failures are therefore genuine and include arbitrary private refusal continuations.

One can choose the free passive levels simultaneously so this example has a proper full stationary equilibrium. Prescribe \(q_0=\delta,\ q_1=q_2=1-\delta,\ q_3=1/2\) for sufficiently small \(\delta>0\). Let \(P_i\) be the current passive contribution, \(H_i\) the rival blank probability and \(D_i\) the expected nonblank joining increment. In native units the forced offer is \(P_i+D_i\), giving stationary indifference precisely at \(P_i=(1-H_i)D_i/H_i\). For 3 the right side grows to positive infinity since \(D_3\to\lambda_3\). From the finite lower bounds on its passive entries, raise \(Z_3(12)\), with its joining partner raised equally, to meet the equation. For each other owner choose any one higher passive entry with positive probability and adjust it and its joining partner equally to meet that owner's equation. All increments, all original singleton rewards and 3's nonnegative-participation guarantee survive. This is an equilibrium example, not a static or dynamic counterexample. It isolates the obstruction to replacing the proper intermediate-phase analysis by a sure-response argument. The stationary equations can change when the remaining passive prices vary while the whole finite sure-response picture stays fixed.

## Actual stationary children and the degree lost at the origin

On the same arbitrary singleton class, both children obtained by deleting a core owner have a stationary Nash on the version with all original own levels one. In \(012\) row 0 sees only negative donors, and in \(013\) the same holds for row 1. In either child its homogeneous complementary system is \(R_0\): nonnegative feasibility forces both other coordinates of that negative row to vanish, and its singleton column has a negative recipient. The child degree is zero since the all-ones positive target is infeasible and bounded target homotopies cannot escape to infinity by \(R_0\).

For details let \(F_i(q)=P_i(q)-(1-H_i(q))Q_i(q)\), using the native passive nonempty contribution, rival blank probability and forced quit offer, respectively. At a nonblank stationary equilibrium, Wait requires \(F_i\ge0\) and Quit requires \(F_i\le0\). These comparisons apply also to the case of one lone positive hazard: its own \(F_i=0\), its raised singleton is one and its literal Never pays zero, while all others face actual geometric absorption. In the defined continuous cube system the all-blank root is artificial. The full projected-gain fixed-point degree is one, by a homotopy to a constant point in the cube using the projection (in an open neighborhood of the closed cube all fixed points stay in the cube). The field near zero is \(F(q)=Gq+O(\|q\|^2)\), so that the local projected-gain degree at zero is the homogeneous minimum-map degree. For each of the two children it is zero. Hence the nonzero child roots have total degree one and form a compact set separated from zero.

In the opposite-pure responder case above, every such child root has its one included core owner active. Otherwise the two leaves would supply the nonblank stationary root of their pair. Since \(c_0,c_1>0\) and \(G_{01},G_{10}<0\), neither can mix properly against a positive proper mate: the passive stationary singleton is strictly below either a nonnegative immediate offer or the discounted negative offer \(q_{\rm mate}\Pi_i\), because \(\Pi_i>G_{i,\rm mate}\). A lone leaf cannot stand since its mate strictly prefers joining even if its hazard is sure, and a pair with one sure opponent has a strict joining comparison. Thus the two leaves would have to be sure together. Both core players want to join a quiet partner at \(01\) in the anti-coordination case, contradicting stationarity with the included core quiet. If the full table lacks a uniform equilibrium, every one of these real stationary children must give its missing core owner a strict preference to join immediately over literal Never. This follows by extending the child with the Never law; only the new owner could then improve, and its stationary offers are interpolations of precisely those two endpoints. At a fixed table the difference has a uniform strictly positive floor over each of the two compact child-root sets.

These child degrees do not give a nonzero degree for a common stationary root away from blank. Exogenously fix the omitted core \(h\)'s hazard at \(t>0\) and let \(t\downarrow0\). Write \(C=I-h\). At child-constrained roots shrinking to blank, \(q_C=O(t)\). Otherwise normalization by \(\|q_C\|\) and the field expansion would give a nonzero homogeneous child complementarity solution. The limiting rescaled \(y=q_C/t\) satisfies
\[
 y\ge0,\quad G_{CC}y+G_{Ch}\ge0,\quad
 y_i(G_{CC}y+G_{Ch})_i=0 .
\]
Its solution set is compact by child \(R_0\). Put \(s(y)=G_{hC}y\). Full \(R_0\) excludes zero \(s\), since \((y,1)\) would be a nonzero full homogeneous complementary vector. The two parts have well-defined degrees for this partial minimum map. The \(s>0\) part has degree \(+1\). Indeed full positive axis roots \(\min(x,Gx-e_h)=0\) have \(x_h>0\), since \(x_h=0\) would first force the homogeneous child to vanish. Write \(x_C=z y,\ x_h=z>0\). The child map becomes \(z\min(y,G_{CC}y+G_{Ch})\), and near its full zeros the remaining row is \(z s(y)-1\). Every positive-\(s\) partial root gives exactly one positive \(z=1/s(y)\). The change of variables preserves orientation; so does multiplication by \(z\) in the child. On an isolating neighborhood of the positive-\(s\) part the last equation has strictly positive slope in \(z\) and can be homotoped to \(z-z_*\) on a common compact positive interval containing all these zeros, preserving the vertical boundary signs. Thus the local product degree equals the full positive-axis degree, one. The total partial degree is the degree-zero homogeneous child degree by bounded target homotopy. The \(s<0\) part therefore has degree \(-1\). Both degrees persist at sufficiently small \(t\) in the actual constrained stationary equations, by their uniform expansion on bounded rescaled neighborhoods. At those roots the sign of the omitted owner's \(F_h\) is the sign of \(s\).

Thus the invading nonzero child roots of total index \(+1\) have \(F_h<0\), the same sign as a shrinking group of index \(-1\). Their indices can cancel. The other shrinking group has \(F_h>0\) and index \(+1\). Connecting a signed total degree to the sure face alone therefore does not prove a nonblank full stationary root.

Fixing both core rates near zero exhibits the same local issue directly. With rescaled core hazards \(u,v>0\), the two leaf right-hand constants are \(b_0=-bu+cv,\ b_1=eu-fv\). The wedge \(b_0,b_1>0\) is nonempty: summing the positive inverse columns at the leaves gives a strictly positive vector with positive outputs at both leaves. Its core coordinates satisfy both cross-block inequalities, hence \(ce>bf\). Inside the wedge the two partial leaf roots are \(0\), of index \(+1\), and \((b_1/d,b_0/a)\), of index \(-1\). Outside the closed wedge there are none. At \(b_0=0<b_1\) the full interval \(\{(y_0,0):0\le y_0\le b_1/d\}\) links the two sheet limits; the other bounding ray has the reversed interval. These computations use no higher rewards. They identify the exact local contribution which prevents ordinary relative degree from matching the two actual invading children. Actual stationary nonexistence under the additional mutually forced sure-response hypothesis, and exclusion of the arbitrary full class by a nonstationary bypass, are separate open questions here.
