# Review of all-scale W1 spectator joins

I checked [the proof](../notes/ASTRA_INTERMEDIATE_EXISTENCE__SIX_NONPOSITIVE_JOINS_AT_EVERY_FINITE_SCALE.md)
including the final open-neighborhood section, at SHA-256
`7e7a3897debfaa6d03df4ccc188153844bb22fe893cfbb0784b0cb7b5080544f`.
I find the existence argument correct, including zero joins and the order of
quantifiers. The exclusion argument also checks out on its specified smaller
subfamily, using the cited [named-pair criterion](../notes/CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair)
for the step from pair tests to arbitrary calendars. This review checks its
application and does not reprove that criterion. This is ordinary mathematics.

## Calibration and prices

The cycle in rows $1,2,3$ favors $3,1,2$ respectively and the observer
favors $3$. The printed matrix has determinant $7$ and sends the all-ones
vector to $e_0$. On the strict exclusion subfamily the positive rival masks
are $(8,10,12,14),(1,8),(1,8),(2,4)$ as in word 153551907.
The unrestricted existence family also allows ties and arbitrary signs
on the two reserved joins of row 3. It need not stay in one strict word.

There are six independent spectator passives with their participating
receipts shifting alongside them at fixed increments. In row 3 the two
passive and two participating receipts are independent, since each pair
enters as $(P,R-P)$ for freely chosen $(P,R)$. These are the ten monetary
coordinates in addition to the six nonpositive increments.

When $h$ is sure, the other spectator can wait even when all reserved
increments vanish. Its joins containing $h$ are weakly losing. Against
that waiting response the two indifference numerators are $10(y-1)$
and $30-t$. In the opening comparison for $h$, dividing by the blank
probability leaves $30+d_h(3)-33=L_h$. After a blank, prescribing $D$
sure gives the refusing owner exactly $P_h(D)$ as its best continuation.
Equality with the budget works. This argument covers all rival deviations
because the sure owner ends play on the opening row against them.

## Uniform estimates before the free choices

In the other branch the spectator polynomials have leading coefficients
$VC_h$ with $C_h\ge5,10$ respectively, even with all six increments zero.
Replacing the three free passive receipts by their budget gives the stated
strict lower estimates $4t-.8$ and $8+14t$ for the linear coefficients.
The constants are $(10t^2-21t+10)/50$ and $(t^2-10)/5$.
Thus $l,r=(21\mp\sqrt{41})/20$. For any of the two equations
$Az^2+Dz+B=0$ the nonnegative solution is
$$
 z=\frac{-2B}{D+\sqrt{D^2-4AB}}\le -B/D.
$$
It remains continuous at $B=0$. On the entire strip at the base data
$-B_1\le41/2000$ and $-B_2\le2$. The bounds $D_1>2.08$ and $D_2>18$
give ample room below one. At the right end $2/(8+14\cdot1.36)<.075$.

The four free row-3 entries are multiplied by monomials containing $b$.
At each end $b=0$ exactly. Expanding the remaining field gives constant
$t(t-1)$, linear coefficient $2t^2-1.5t-1$, and quadratic coefficient
$-(1+t)(30-t)$. At the left end all three are negative. On the right
the constant exceeds $.4896$, the linear coefficient is positive and
the negative quadratic costs at most $2.38\cdot30\cdot.075^2=.401625$.

For the neighborhood, use the continuous *lower estimates* on $D$ in
the ratio bounds. These involve only the prior data, including the
two updated budgets, because the free spectator weights sum to $W$
and every free increment contributes nonnegatively to $C_h$.
Hence compactness applies on the moving strip parametrized by $v$,
without taking a compact set of free receipts. Row 3 uses only those
bounded endpoint intervals for $a$ at $b=0$. Row 0 uses the full unit
square. Its derivative at $y=1$ simplifies to
$-3-12(a+b)-13ab-20q^2$, giving uniform face signs on a sufficiently
narrow rectangle. The projected map points strictly inwards in each
relevant coordinate, so every fixed point solves both equations in
the interior. Continuity after the free assignment is only required
separately for each finite assignment. No uniform lower bound on the
interior odds or on the magnitude of a reserved loss is needed.

## Exclusions and semantics

On the strict subfamily a sure spectator forces the other to wait.
The two opposing response thresholds force the unique mixed response,
and the refusing owner's Never value is at least $-1$ since all its
passive receipts and the perpetual outcome satisfy that bound. Both
budgets are strictly lower. Sure 3 forces sure 0 and then strictly
loses by joining. Sure 0 forces 3 to wait. With 0 sure the remaining
spectator responses are the two asymmetric pure profiles and the
mixed odds $1/\delta$ each. In the mixed case the owner's divided
budget is $-10(2/\delta+1/\delta^2)$, and in either pure case the
owner loses by joining. Nearby, each mixed odd remains above $1/2$
by the perturbed positive numerator divided by $\delta\le1$.
All relevant passive floors for 0 and the spectators persist with
a small loss. No bound on row 3's free receipts is used. At a fixed
finite table the rival opening best-response inequalities pass to
limits because the putative sure owner waits with probability going
to zero. The owner's refusal test uses its uniform passive floor
on a rival blank. Thus the exclusions also apply to near-sure limits.

The five sign mismatches in the pair test are as stated. For 03 the
spectator fields at odds one are $-.02,-1.8$. For solo 2 the incompatible
odds bounds are $1/5$ and $1/15$. The three other solos each have
the specified hostile positive-join invader. These are strict tests
with no dependence on the six reserved increments. Strict negativity
does matter for the sure-face exclusions, unlike existence.

For the semantic target I consulted `quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`). In the stationary
branch each rival-blank probability $\beta_j$ is strictly below one.
After any unilateral replacement, survival to date $n+1$ is bounded by
$\beta_j^n$. With absolute original rewards bounded by $M$, the average
payoff differs from the terminal payoff by at most
$2M/[N(1-\beta_j)]$, including a possible one-stage delay. Thus the
Bellman equalities give one fixed target for unrestricted behavioral
replacements. The two-date branch has the corresponding bounded delay.
No Lean verification of this W1 argument is claimed.

## Separate audit of the extension to every hard W1 and W15 magnitude

The all-magnitude extension in SHA-256
`5efddfcb2f4f764c97e6278aa18e1fbb2348b11a299b2fa67ecaacb04395528d`
had a factor-of-two error. I corrected that section in the source and
checked the resulting proof at SHA-256
`285af2183ffd9a4ebf3196687e2fed4e47dc81e2812ef6edb7391b73e7986e3d`.
A separate reader can check my repair. The printed W1 argument above
was unchanged.

At $y=1$ the spectator field with no opposite spectator is
$$
 B_h=P_h(i)-u_h+[P_h(o)+P_h(io)-2u_h+c_h]t+2c_ht^2.
$$
The factor two comes from $W=1+2t$. Changing $P_h(io)$ can never
change it. With the earlier $c_n=u_n=m/2$ even setting the requested
linear coefficient gave $c_n(1-2.1t+2t^2)$, which has no real roots.
I kept $u_n=m/2$, set $c_n=m/4$, required $0<c_p<1/8$ in place of
$1/4$ as the upper bound, and used $2c_h$ for the quadratic terms
in both displayed polynomials. One can take
$P_n(io)=2u_n-5.2c_n-P_n(o)$ and $P_p(io)=2u_p-c_p-P_p(o)$.
The resulting $B_n$ is $2c_n$ times the monic polynomial from the
printed proof, while $B_p<P_p(i)-1+1.38^2/4<0$ on the strip.

I checked the roles against `WITNESSES` in
[`FIN4_SINGLETON_SIGN_CLASSES.py`](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).
In W15 the extra favorable observer donor is $p$. Neither $P_o(p)$
nor $P_o(n)$ needs a sign because $P_o(iH)=2g-P_o(H)$.
At $y=1$ the observer derivative is
$-g+\sum_H(P_o(iH)-3g-R)z_H-2Rq^2$, negative with the stated
choice of $R$. The observer's passive floor is also strictly above
$-R$ when own levels are one.

Both corrected $c_h$ are strictly positive, so $R_h$ can make each
actual sure budget as negative as required. After $R_n,D_n$ choose
$R_p$ large enough for the solo inequality as well as the budget.
The linear lower estimate contains $WD_h$ with $W\ge1$, so now
$D_p$ can reduce both endpoint bounds on $a$ arbitrarily. At $b=0$
the field of $i$ ignores $R_p$ and the four free entries. Its value
at $a=0$ is $tP_i(o)(1-t)$, of opposite strict signs at $l,r$.
All bounds therefore hold with strict margins before the sixteen
coordinates. The preceding compact-strip proof applies to the
corrected constants at each fixed matrix.

For exclusions, the three hostile positive-join invaders of $o,n,i$
are $n,i,p$ respectively. The solo $p$ requires odds at least
$-P_n(p)/D_n$ and at most $P_i(p)/R_p$, impossible by construction.
Pairs $on,op,np,ni,pi$ have mismatches in rows $n,p,p,i,p$.
At $oi$ odds one the negative values of both corrected $B_h$ exclude
that pair. With $o$ sure, $i$ waits strictly and the asymmetric pure
or positive mixed responses give the same budget obstruction as in
the printed proof. With $i$ sure, $o$ joins and $i$ loses strictly.
With a spectator sure the opposing spectator waits strictly and
the two thresholds give $(R_h,1)$ uniquely. All these exclusions
have the same local scope and named-pair dependency as above.
