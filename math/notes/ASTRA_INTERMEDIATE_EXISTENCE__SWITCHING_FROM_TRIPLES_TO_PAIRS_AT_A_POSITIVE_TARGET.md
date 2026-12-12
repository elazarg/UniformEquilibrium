# Switching from triples to pairs at a positive target

**Ordinary proof for review.** The entire [mixed sector where two continuations stop](ASTRA_FINITE_RETURN__SIGNED_CORE_CONTINUATIONS_NEAR_THE_NONMATCHING_ADDITIVE_GAME.md#where-the-triple-sequence-and-a-change-to-pair-13-both-stop) has an original uniform-equilibrium payoff, including $a=b=.01,c=.00001$. The key is to retain a very small **positive** target in coordinate 0 and let the switch date depend on the initial preparation. The limiting pair tail does not have zero core target.

## Data and preparation

Four players use independent behavioral play at a single live state, with running payoff zero and signed own singleton levels $\ell_i$. At an exit set $S$, subtract $\ell_i$ from player $i$'s reward. Use $g=6/5$ and
$$
 G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-g&4&0\end{pmatrix}.
$$
The centered receipt is the sum of row $i$ over $S$ for a nonparticipant and minus that sum for a participant. Override exactly
$$
 Z_0(03)=-4+a,\quad Z_1(13)=-6-b,\quad Z_3(13)=g+c,
 \qquad 0<a\le b\le.1,\quad 0<c\le b/1000.
$$
For $0<p\le.09$, $0\le z\le.001p$ start from $(z,0,T,0)$ with $T=5p/(1-p)$. All steps **prepend** dates, so the physical order reverses construction. Prepend solo 3 of probability $p$, solo 2 of probability $u/(5+u)$ where $u=4p+(1-p)z$, and solo 0 of probability $l$ below. Their output is $(0,0,l,d_0)$ with
$$
 l=\frac{30p-4u}{30+30p+2u},\qquad d_0=\frac{30p+20u}{30+30p+2u}.
$$
Indeed the successive steps cancel coordinates 2,0,1 respectively. At each step the acting owner has continuation zero and all endpoints are nonnegative. In particular $l>.41p$, $d_0<3.668p$ and $d_0<.297$.

## Continuous choice between supports

Write the current continuation as $(A,-B,U,d)$, initially $(0,0,l,d_0)$. Denote by $x,y,r$ the next prepended hazards of $0,1,3$, with 2 quiet. To test the pair $13$ set
$$
 R=B/(12+b),\quad Y=d/(2g+c),\quad
 H=A+(8-a)R-4Y+4RY .
$$
At $x=0$ the two ties prescribe odds $R$ for 3 and $Y$ for 1. Multiplying 0's Wait minus Quit by $(1+R)(1+Y)$ gives exactly $H$. Whenever $H\ge0$ take this pair. Otherwise take the triple ties
$$
 4y=8r+(1-y)((1-r)A-ar),\quad
 12(r-x)=(1-x)((1-r)B-br),\quad
 (1-x)(1-y)d=2(gy-x)+c(1-x)y.
$$
The first two determine $y,x$ in terms of $r$. Use $r$ between $R/(1+R)$ and $.14$. During the triple part we will have $0\le A\le B\le .012$ and $0<d\le.3$. At the lower endpoint $x=0$ and the first tie gives $y<Y/(1+Y)$ since the corresponding pair had negative $H$. Thus the last residual, right minus left, is negative. For increasing $r$ write $J=((1-r)A-ar)/4$, $K=((1-r)B-br)/12$, giving
$$
 y=(2r+J)/(1+J),\qquad x=(r-K)/(1-K).
$$
Both increase, with derivatives $1.9<y_r<2.1$ and $.98<x_r<1.02$, directly by $|J|\le.0035, |K|\le.0012$, $|J_r|\le.028, |K_r|\le.01$. The last residual increases strictly since $gy_r-x_r>1$ and $c\le.0001$. Also $y\ge1.975r$ and $x\le1.009r$ by the first two ties. At $.14$ the right side exceeds $.3$. This proves unique proper solutions within the bracket, with continuous extension to the pair at $H=0$.

The triple output obeys
$$
 2A'=(1-y)((1-r)A+ar),\qquad
 2B'=(1-x)((1-r)B+br),\qquad
 2d'=(1-x)((1-y)d+cy).
$$
In particular $A'\le B'$ since $y>x$ and $a\le b$. Writing $m=gy-x$ gives $m\ge1.361r$, $r\le.368d$, and $y\le(d/2+x)/g\le.727d$. Hence $B'\le(B+.1r)/2\le.012$ and $0<d'\le.501d$, as required.

## The first pair and all subsequent guards

Let $j$ count completed triple steps. While using triples,
$$
 \frac{B'}{d'}\le\frac{B/d+.0368}{1-y}.
$$
Here $\sum d\le.3/.499$, and $-\log(1-y)\le y/(1-y)\le.94d$. Thus $B/d\le .0368j\exp(.94\cdot.3/.499)<.066j$ for $j>0$. A switch requires
$$
 4d/2.401\le A+(8+4Y)R\le B+8.5B/12,
$$
so $B/d>.97$ there and at least fifteen triples precede it. Conversely before a switch $H<0$ gives $B/d<4(12.1)/(2.4\cdot7.9)<2.56$, hence at the first switch $B/d<3.4$.

The switch must occur. Subtract $B/d$ from the exact update to obtain
$$
 \frac{B'}{d'}-\frac Bd
 =\frac{(y-r)B+br-cyB/d}{(1-y)d+cy}.
$$
During triples $B/d<2.56$ and $y\le 2r+B/4$. Also $B\le(12+b)r/(1-r)\le15r$ by the second tie. Thus $y\le6r$, and the third tie gives $d\le25r$ using $x<.16,y<.3$. The increase is at least $.98b/(25+.0006)>b/27$. This also bounds the number of triple steps independently of $p,z$ at fixed $b$.

Write $d_*$ for $d$ at the switch. We have $d_*\le.501^{15}d_0<.000032d_0$. With $L=1/((1+R)(1+Y))$, $\alpha=(6+b)/(12+b)$, $\nu=(g+c)/(2g+c)$ the pair recursion is
$$
 A'=L(A+4R-2Y+2RY),\quad R'=\alpha R/(1+R),\quad Y'=\nu Y/(1+Y).
$$
Both factors are below $.505$, and $\alpha>\nu$. Throughout the pair tail $\sum R<.6d_*$, $\sum Y<.85d_*$ by the switch estimates. The initial $R/Y$ exceeds $.97(2.4)/12.1>.19$, so the ratio at every step exceeds $.19\exp(-.6d_*)>.18$ by the two recursions.

Compute
$$
 H'/L-H=[4-(8-a)(1-\alpha)]R+(2-4\nu)Y
   +[-2+(8-a)\alpha-4\nu+4\alpha\nu]RY .
$$
The first coefficient is at least $4b/(12+b)>.33b$, the second at least $-c/g$, and the last positive. Hence the difference is strictly positive. The guard persists and all steps after the first pair are pairs. This is the feature missing from a zero-target pair tail. In fact the product of the $L$'s is positive, so the limiting $H$ and limiting $A$ coincide and are strictly positive. From the recursion and the sums,
$$
 0<A_\infty\le 3.4d_*+4\sum R<6d_*<.001p .
$$
All pair rows are proper and all finite updates are continuous, including a switch at equality. At fixed parameters the limits are continuous on each compact $p$ interval away from zero by the uniform bound on triple count and geometric pair tails.

## Quiet owner 2 and the crossing

On triples the quiet passive numerator is $P=x+3y-5r=2.5m+3.5x-5r>0$ by $y\ge1.975r$. Its immediate offer is $-P$, so any nonnegative successor pays. Write sums in this paragraph over just the triples. The updates give $\sum A\le a\sum r$, $\sum B\le b\sum r$. Since $x\ge r-B/12$ and $y\le2r+A/4$,
$$
 1.361\sum r\le\sum m\le(1.4+.3a+b/12)\sum r<1.44\sum r.
$$
Consequently
$$
 1.37\sum m\le\sum P\le1.49\sum m .
$$
For the lower bound use $\sum P\ge2.5\sum m-(1.5+3.5b/12)\sum r$; for the upper bound use $3.5x-5r\le-1.4685r$. Since $d'= (1-x)(1-y)d-m$, we get $\sum m\le d_0$ and $\sum m=d_0-d_*-O(p^2)$, uniformly in z. The quiet update is $U'=P+(1-x)(1-y)(1-r)U$. The cumulative reduction from attenuation on triples is $O(p^2)$ since $U=O(p)$ and $\sum d=O(p)$.

At the start of the pair tail the quiet value is at least $l\prod (1-x)(1-y)(1-r)$ over triples. Each of the three hazards is at most $.727d$, and the preceding logarithm bound gives a product at least $\exp(-3\cdot.94\cdot.3/.499)>.18$. On pairs the passive numerator is $3y-5r$, possibly negative. But $|U|\le5$ by interpolation of actual receipts and the starting value. Each change is at most $10(R+Y)$, so the total change is below $15d_*$ and each immediate offer at most $5(R+Y)$. Thus $U>.18(.41)p-15d_*$ throughout and each waiting comparison holds. The return $U_\infty$ is continuous by the same tail estimate.

We have proved
$$
 l+1.37(d_0-d_*)-15d_*-O(p^2)\le U_\infty
 \le l+1.49d_0+15d_* .
$$
Uniformly for $0\le z\le .001p$ the left side exceeds $T$ for sufficiently small p since $(13.996+1.37\cdot110-16.37\cdot.000032\cdot110.02)/30>5$. At $p=.09$ the right side is below $T$, since $(14+(1.49+15\cdot.000032)110.02)/(30+38\cdot.09)<5/.91$. Fix a sufficiently small positive lower endpoint for p. On the rectangle of p and $z/p\in[0,.001]$ use Brouwer with first update the projection of $p+U_\infty-T$ to its interval and second update $A_\infty/p$. Thus some $U_\infty=T$, $A_\infty=z$ simultaneously.

## Physical play

Fix this solution before choosing accuracy. Truncate after a growing finite number of reverse steps, play those rows in reverse order followed by the three solo blocks 0,2,3, and repeat independently. Split each solo aggregate into many equal small hazard trials preserving total survival. Its mover stays indifferent at zero. Waiting players have nonnegative values by interpolation and immediate offers at most a table constant times the largest split hazard. Each triple and pair has exact ties and quiet comparisons, even when player 1 has negative centered continuation. The assigned values at the seam differ by a quantity tending to zero because the limiting return is exactly the starting vector. Under any unilateral change the rival survival per period is bounded away from one by the fixed solo probabilities. Iterating the value equations to a deadline charges at most one split-date offer error and a geometric sum of seam errors. The same argument by limits covers Never, and private behavioral changes mix the deadlines on the unique continuing history. The prescribed value converges to $(z,0,T,0)$ in centered units. Uniform geometric tails for each fixed period imply uniform convergence of finite-horizon payoffs over those changes. Restoring own levels therefore gives the fixed original target $\ell+(z,0,T,0)$.

The game-level endpoint inspected was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`). No Lean checks ran. A next issue is whether the switch survives independent perturbations of all higher participating entries.
