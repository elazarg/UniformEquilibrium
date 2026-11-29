# Preserving a crossed-pair probability can break exact rival obedience

The [price-maximum theorem](CODEX_CLASS_ATTACK__ONE_DEBTOR_AT_A_CROSSED_PAIR_PRICE_MAXIMUM.md) permits a maximizing debtor replacement that preserves the probability of a marked crossed pair. In a four-player game of the same strict class, such a replacement can break a rival's obedience at every positive mixture fraction, even on a fixed opponent calendar where the debtor's original law is globally optimal subject to keeping the rivals obedient.

Take positive mates $01$ and $23$. The native singleton comparisons are $3$ toward the mate and $-1$ toward the two crossed owners of each row. All nonsingleton rewards are zero except
$$ Z_0(23)=-1,\qquad Z_1(23)=1,\qquad Z_2(03)=-2,\qquad Z_3(02)=-3. $$
The debtor is 0 and the mark is $02$. Player 0 chooses date 2 or 3 equally, player 1 stops at date 4, player 2 stops at date 2, and player 3 chooses dates 2 and 4 equally. Randomizations are independent. All four clocks are finite and remain absorbing after any one removal, so any signed row levels can be restored.

For owner 0 the native offers at dates 1, 2 and all later dates, including Never, are respectively $0,0,-1$. Its prescription pays $-1/2$. For owner 2 the same three ranges give $0,0,0$ at dates 1, 2, 3, while waiting through date 3 gives $-1/4$. Indeed its passive contribution from date 2 is $(-1+3-2)/4=0$ and, if its opponents all survived date 2, owner 0 stops on date 3. For owner 3 both the date-2 offer and the late offer are zero, since the latter averages $3$ and $-3$ equally; the date-1 offer is zero as well. For owner 1 the four equally likely outcomes at date 2 pay $-1,0,1,0$ from waiting, while its immediate offers at dates 1 and 2 are both zero. Thus the three rivals are exactly obedient.

Keep these same rival clocks and allow an arbitrary private law for 0. If it assigns probability $a$ to date 1, then owner 2's prescribed date 2 pays $-a$ while its date 1 always pays zero. Consequently exact obedience requires $a=0$. Now if $b$ is owner 0's probability of date 2, owner 3 receives zero from date 2 and $3-6b$ from its later date. Both dates have positive prescribed mass, so exact obedience also forces $b=1/2$. Thus owner 0 cannot improve its $1/2$ native regret on this rival calendar subject to the three obedience constraints.

Instead have 0 mix equally between dates 1 and 2. This is an optimal replacement at monetary gain $1/2$. The prescribed and replacement probabilities of the physical crossed pair $02$ are both $1/4$. Mixing any positive fraction $\lambda$ toward this replacement leaves that probability unchanged and gives owner 2 gain $\lambda/2$ by moving to date 1. Varying only $Z_0(02)=J$ even gives the exact fixed-rival constrained gap $1/2+|J|/4$ from the two forced probabilities and the new date-2 offer $J/2$.

The pure grand opening is an equilibrium at every $J$, since the grand and all four passive triple rewards are zero. Thus the example tests the proposed fixed-rival compensation step. It does not realize a positive global price maximum or preclude a coordinated change of rival clocks.

## Two isolated, fully mixed rival laws at a positive restricted price maximum

There is also a strict matching table on which the entire collection of properly mixed two-date profiles with a prescribed fair debtor and three obedient rivals consists of just two opponent calendars. Both are regular isolated roots of the opponents' indifference equations. Their lower envelope has an interior positive maximum with the two opposite strict price directions, although both put every possible first coalition on the same date. This tests the proposed connection of two minimizing opponent laws through a common fully supported opening.

Again $01,23$ are mates with singleton rewards $3$ toward the mate and $-1$ toward each crossed owner, and zero own and perpetual rewards. Owner 0 chooses each of dates 1 and 2 with probability $1/2$. Each rival chooses the same two dates with its own strictly positive finite odds $y_i$ of choosing date 1 over date 2. All individual replacements remain unrestricted. Write the following three bilinear polynomials in the other two rival odds:
$$
 f_1=y_2-y_3,\qquad f_2=y_1-y_3,\qquad
 f_3=(y_1-1/2)(y_2-2).
$$
For $i\in\{1,2,3\}$ let the other two rival labels in increasing order be $j,k$ and write $f_i=a+b y_j+c y_k+d y_jy_k$. Assign row $i$ its four higher rewards
$$
 Z_i(\{i,0\})=G_{i0}+a,\quad Z_i(\{i,j\})=G_{ij}+b,\quad
 Z_i(\{i,k\})=G_{ik}+c,\quad Z_i(\{i,j,k\})=d,
$$
and put all its other higher entries at zero. In row 0 put $Z_0(02)=J$, $Z_0(012)=1$, and all remaining higher entries zero.

For each owner the payoff from any deadline later than date 1 is the same. Conditional on no opponent stopping at date 1, all three stop at date 2 and both the grand and passive triple rewards for that owner are zero. The difference between row $i$'s date-1 and late payoffs, multiplied by $2(1+y_j)(1+y_k)$, is $f_i$. This follows by separating the events of a single quitting rival with or without 0 and the event that both other named rivals quit without 0. The odds of 0 are one. Thus all three rivals are obedient precisely at the common zeros of $f_1,f_2,f_3$. The first two equations give $y_1=y_2=y_3=r$, and the third gives $r=1/2$ or $r=2$. The first two gradients are independent and the third polynomial restricted to their common line has a simple root at each value. In particular there is no additional continuum of properly mixed obedient rival profiles between these two.

At these two laws, owner 0's early minus late payoff is
$$
 \Delta_r(J)=\frac{r(J+r-1)}{(1+r)^3}.
$$
Indeed its early offer receives the participating pair price on the event that precisely rival 2 quits, and its $012$ premium on the event that precisely 1 and 2 quit. Its late offer receives the three singleton rewards, whose sum is one. The prescription is an equal mixture of the early and late payoffs, so its gap is $|\Delta_r(J)|/2$. The minimum over the full properly mixed, fair-debtor, rival-obedient two-date domain is exactly
$$
 F_{\rm restricted}(J)=\min\left(\frac{2}{27}|J-1/2|,\ \frac{1}{27}|J+1|\right).
$$
On the bounded positive component $(-1,1/2)$ it has a unique maximum $1/27$ at $J=0$. The optimizing deadlines on the $r=1/2$ calendar are all late, and decrease the pair-$02$ probability by $2/27$. On the $r=2$ calendar the unique maximizing deadline 1 increases it by $1/27$. All fifteen first coalitions have probability at least $1/54$ on date 1 on both calendars, since 0 is fair and each other owner's two action probabilities are at least $1/3$. The two rival odds are separated even though both equilibria are regular and have identical date supports. In the unrestricted table everyone quitting on date 1 is an exact equilibrium for every $J$, since every row's grand and passive triple rewards are zero. The example therefore distinguishes extremality over these prescribed clocks from the unrestricted conditional minimum in the price-maximum theorem.
