# Independent check of the W8 return with a nonpositive forced quit offer

**Scope.** I checked the sections “Bounded remaining prices on the whole
nonpositive diagonal” and “A broader nonnegative-slope region at every
passive price” in the [W8 return](../notes/ASTRA_ARBITRARY_RECIPIENT__A_RETURN_WITH_SIGN_CHANGING_PASSIVE_RECEIPTS.md).
I used its displayed singleton matrix and additive retained rows and the
already reviewed earlier constructions. Both new claims hold with the
stated arbitrary entries of player 3 and arbitrary signed own levels.
This is a mathematical review. No Lean check was run.

## The adaptive return at large positive $u$

Writing $\alpha=u+2v$, $\beta=v+z$, the stationary inequality at $r=1/4$
gives $(5/64)(\alpha+\beta)>-7/20$ on the surviving strip, hence
$\alpha+\beta>-112/25$. Their nonpositivity then bounds each. The pure
pair comparison is exactly $k\ge z$ for the omitted recipient, with the
three additive rows obedient. This bounds $u$ below on the remaining strip
using $u=2(z-\beta)+\alpha$. Only the large positive arm needs the new
schedule.

On the proposed joint date the two core forced offers are $0,w$, the erased
forced offer is $Q(r)+(w/6)[u+2(\beta-\alpha)r]$, and the quiet player's
passive numerator is $2r+w/6$. Expanding over the two active core rivals
gives the erased passive numerator $-7r/5+w/6+2\delta xr$. These are
literal offers on independent original hazards. The erased zero and the
second core tie give the displayed $w(r),I(r),D(r)$. The trim has
$l=(W-I)/(6+W)$ and changes $Z$ to
$[6Z+W+(Z-1)I]/(6+W)$, giving precisely the scalar equation in the note.

At $\theta=0$ the extra term in $D(r)$ is nonnegative and increasing across
the compact parameter range. Its first summand has derivative at least
$7/5$ and at $47/100$ exceeds $8/7$. The rational functions have no
vanishing denominator on the compact box at $\theta=0$, so the strict
margins persist uniformly; $I(0)=0$ gives $I(r)\le r/2$ from the uniform
derivative estimate. Thus the root exists uniquely, including $r=0$ at
$W=Z=0$. At the initial and later inputs respectively $Z=8W/7$ and
$Z=0$, which ensure $r\le4W/3$, $I\le2W/3$, $w\le W/3$.
Consequently every trim is feasible and every later selected row obeys
the same input bounds. All passive quiet values interpolate between
nonnegative endpoints on the trims, so diffuse subdivision costs at most
the vanishing one-deadline tie error for any replacement.

In the small-$p$ expansion,
$\sum w/6+\sum l=7\tau/3+O(p^2)$ and
$\sum r=275\tau/21+O(p^2)$ follow from the two core and erased
telescopes. Therefore $R/\tau\to599/21>25$. The geometric convergence
of $W$ controls the sum of the discarded hazards and gives continuity;
the upper endpoint uses $R\le4$. The resulting positive $p$ gives two
distinct solo anchors, bounding every one-player-deleted survival per
period below one. The arbitrarily many solo trims and the seven free
higher rewards involving player 2 in the erased row create only the
single stopping-date tie error for each deterministic deviation. The
verified conclusion bounds four coordinates conditional on these additive
retained rows and $Q\le0$. The three retained rows are still prescribed.

## The larger nonnegative-slope sector

At $b=3/14$, the endpoint sign of $Q(b)/b$ is the sign of
$4\alpha+3\beta$. The quiet-player update has equilibrium level
$2/(4-5h+2h^2)$, which increases on this interval, with maximum
$M=49/74$. The chosen upper endpoint gives $T=M$ there and
$d\le2695/7216<21/55=(7/5)b/(1-b)$. Since
$\delta<7/5$, the true passive numerator gives
$-P(b)/H(b)\ge(7/5)b/(1-b)$. This supplies the strict upper bracket for
the erased indifference equation without requiring the entire original
diagonal to have nonnegative quit offers. The lower bracket, continuity,
contraction and small-$p$ slope in the earlier proof apply on this
shorter interval. Equality $R=T$ at the upper endpoint already gives the
positive physical return required there.
