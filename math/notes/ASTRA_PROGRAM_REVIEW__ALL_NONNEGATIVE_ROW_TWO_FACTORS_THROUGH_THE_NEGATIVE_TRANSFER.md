# All nonnegative row-two multipliers through the negative transfer

Astra Program Review. Ordinary proof for review. This extends the
[explicit signed return](ASTRA_INTERMEDIATE_EXISTENCE__A_RETURN_THROUGH_THE_NEGATIVE_TRANSFER.md)
to an unbounded range of original prices. The new feature is that two
appearances of the same arbitrary joining offer cancel in a small-scale
limit. The bound on player 2's prescribed value at the solo block needs
a separate estimate.

Use the original signed four-player table in that note, centered on
own singleton levels on **nonempty** coalitions. The levels are
arbitrary and finite. Live and Never rewards are zero. Passive rewards
are additive over the rival columns of
$$
 G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.
$$
Write $P_i=(Gq)_i$ for the unconditional passive numerator, $Q_i$ for
the centered offer on quitting, and $H_i$ for rival blank probability.
Waiting with continuation x pays $P_i+H_i x_i$. Require
$Q_i=\alpha_i P_i$ for $i=0,1$ with arbitrary $\alpha_i<1$, and
$Q_3=P_3/2$. In row 2 allow arbitrary finite centered joining rewards
subject to just
$$
 Q_2(vu,0,u,5u/4)\ge0\quad(0\le v\le7/12,\ 0<u\le.028),\qquad
 Q_2(r,2r,0,r)\le2r\quad(0<r\le.08).
$$
The first test divides by u to be multiaffine on a rectangle, so check its four corners. The second test divides by r to give a quadratic inequality on a
closed interval. In particular $Q_2=-\kappa P_2$ works for **every**
$\kappa\ge0$. Alternatively, all six nonsingleton joining receipts
of 2 other than $Z_2(12)$ may be chosen independently subject to the
first test on just three of them. After fixing those six, take $Z_2(12)$
sufficiently negative, since its coefficient after division by r is
$2(1-r)^2$. These conditions give a uniform-equilibrium payoff against
every behavioral deviation.

## The curve of returns to coordinate 3

In reverse chronological order use triple 013, triple 023, then solo 0.
Let $0\le v\le7/12$, $d=7/12-v$, $0<r\le.08$,
$L=(1-r)^2(1-2r)$. Choose u uniquely by
$$
 (2+v/2)u=.7r(1-vu)(1-u),\qquad 0<u<.35r .
$$
This follows by opposite monotonicities. For fixed v, u increases
strictly with r and $u/r$ decreases to the right from $.7/(2+v/2)$.
Set
$$
 w=\frac{.7r}{(1-r)(1-2r)},\qquad
 A=\frac{(2+7/12-v/2)u}{r(1+du)}-w/r .
$$
For fixed v this is strictly decreasing in r. At $r=.08$ even
$(2+7/12).35-.7/(.92\cdot.84)<0$. As $r\to0$ the limit is
$.7d/(2+v/2)$, positive except at the last v. Thus a unique continuous
$r=r(v)$ solves $A=0$, with $r(7/12)=0$ by continuous extension.
For $v=0$ it exceeds $.06$ by substitution using
$u=.35r/(1+.35r)$.

## Returning coordinate 2

Use $0\le v<7/12$ on this curve. Write
$$
 T=Q_2(vu,0,u,5u/4),\qquad
 z=\frac{T+du}{1+du},\qquad H=(1-vu)(1-5u/4).
$$
Starting at $x=(0,0,z,w)$, the first hazards $(r,2r,0,r)$ give
$(0,0,2r+Lz,-.7r)$. The next hazards $(vu,0,u,5u/4)$ give
$P_0=0$, $P_1=6du$, $P_2=(v-25/4)u$, $P_3=(v+4)u$.
The active ties for 0,1,3 on the first date and 0,3 on the second
follow directly. On the second date 1 waits since $\alpha_1<1$.
The remaining tie for 2 requires
$$
 B=2+Lz/r-\frac{T+(25/4-v)u}{rH}=0 .
$$

At $v=0$ one has $T=1.25u Z_2(23)\ge0$ with nonpositive coefficient
$[L/(1+du)-1/H]/r$ in B. Since $u<.028$, $H>.965$,
$u/(rH)=.35(1-u)/(1-1.25u)\ge.35$, and $r>.06$,
$$
 B\le 2+.94^2\cdot.88\cdot(7/12)\cdot.35
      -6.25\cdot.35<0 .
$$
At $v\to7/12$ the coefficient of $T/r$ tends to zero, while $T/r$
is bounded for the fixed table since $T=O(u)$. Hence the limiting B
is
$$
 2-\frac{17}{3}\frac{.7}{2+7/24}>0 .
$$
Fix a zero in the open interval. Now $T\ge0$ by the first test and $z>0$ since $d>0$. Thus player 2 waits on the first triple by the second test.

The second output is $(0,6du,T,(2+v/2)u)$. A solo 0 block of aggregate
odds $du$ sends it exactly to x by the definitions of z and A.

For play repeat the solo block, 023 and 013. Split solo 0 into n
equal hazards $1-(1+du)^{-1/n}$. Its output and input are both
nonnegative, so every waiting annotation within the block is
nonnegative. The owner is indifferent, while an immediate offer to
any observer is at most a fixed table bound times the split hazard.
All other comparisons are exact. A deterministic deadline thus gains
at most that split error once, and Never is covered by taking limits.
Every behavioral change mixes deadlines on the unique surviving
history. Fixed positive rival absorption in every period makes the
tail geometric uniformly over unilateral changes. Therefore for each
n the finite-horizon averages converge uniformly to the terminal
values. The fixed target is x plus the original signed own levels.
Taking n sufficiently large for each accuracy proves the assertion.
This uses the terminal comparison and quantifiers of
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
No Lean checks ran.
