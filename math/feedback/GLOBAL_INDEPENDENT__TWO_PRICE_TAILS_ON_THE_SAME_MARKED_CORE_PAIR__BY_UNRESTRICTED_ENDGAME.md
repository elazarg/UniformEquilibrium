# Independent review of the same-coordinate opposite price tail

The [two tails](../notes/GLOBAL_INDEPENDENT__TWO_PRICE_TAILS_ON_THE_SAME_MARKED_CORE_PAIR.md)
are on the same native passive/increment line. I checked the signs
of the two inverse columns, the signed finite-price application for
simultaneous $X$, and the sign-orbit replay. Here is a direct derivation
for fifteen fixed passive prices. Set $b=-\sigma G^{-1}e_j\gg0$.
For odds $x/M$, the true wait residuals multiplied by $M$ with
$Y=\sigma M$ converge on compact boxes in $C^1$ to
$$
 Gx+\sigma e_jx_nx_p.
$$
At $x=b/(b_nb_p)$ this vanishes. The determinant of its Jacobian is
$-\det G$ by the rank-one determinant identity (the monomial has
degree two). Hence a true four-proper stationary contact exists at
every sufficiently large finite $M$. This argument uses only the
one specified marked passive price, and the associated changing
participating entry is accounted for by holding its true increment
fixed. The other tail $Y=-\sigma M$ is supplied by the one-mark
theorem with a different support guarantee, on this same fixed game
line.

For $X\le0$ the reference cone at the two strict inverse columns
uses $U_{j,np}=M$ with column sign $-\sigma$ and $U_{o,C}=-X$ with
column sign $+1$. At the root of $Mt+(-X)t^2=1$ the two matched
participating entries grow no faster than $O(1/t)$ and $O(1/t^2)$,
respectively. Multiplication by $1-(1+t)^{-3}=O(t)$ makes these
corrections negligible against the pair and triple tolerances.
At $0<X\le cM^2$, leave the observer triple unmarked and choose
$t=1/M$. Its remaining leading scaled error is bounded by $c$,
so a sufficiently small $c$ depending on the column geometry suffices.
I reproduced the orbit counts $13,32,28,7$ by tie count.
