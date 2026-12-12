# Two leaf-price exteriors from the nonzero child roots

Take the reciprocal-core hypotheses of the [one-passive-price theorem](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md). Use the same labeling and let $P=Z_1(03)$ be any fixed finite value. Suppose additionally $G_{30}>0$, $d_3(0)<0$ and $G_{32}<0$. Write $Q=Z_3(01)$ and retain the seven joining increments in row 3 as $Q$ varies, so its participating receipt on 013 varies too.

* For every sufficiently large positive $Q$ the original signed game has a uniform-equilibrium payoff. The threshold is independent of all higher receipts in row 0. In W9 a leaf satisfying these extra signs can always be selected in a residual word with $d_1(03)<0$. Otherwise both leaves gain by joining each other, and 03 itself is a pure sink, since both core players prefer waiting there.
* If also $G_{03}>0$ and $d_0(3)<0$, then every sufficiently large **negative** $Q$ gives an original signed uniform-equilibrium payoff at the fixed other entries. Thus all possible failures lie in a bounded interval of $Q$, for each fixed $P$. The proof accounts for extra material tangent roots at the negative exterior; their combined index is zero.

The first result can use a different threshold from the second. Only the first is uniform in the other leaf's full higher row. A joint version of the second at the end allows the other passive price $R=Z_0(13)$ also to grow. These are ordinary mathematics; no assertion of an entire solved word or of a bounded rectangle uniform in $P$ is made.

## The positive exterior

Use physical odds $w=x_2$, $y=x_1$, $u=x_0$, $v=x_3$ and the four residuals $F_i$ of the one-price theorem. On $w=0$ one has

$$
 F_3 = u[G_{30}-d_3(0)u]+Quy+yD(u,y),
$$

where $D$ is a polynomial independent of $Q$. Row 2's zero set uniformly bounds $u,v,y$ by a finite $M$, since every rival-sure face has strictly positive physical wait residual for row 2. At $w=0$, $F_1$ depends only on $u,v$. Its linear term is $G_{10}u+G_{13}v<0$ off the origin in the nonnegative cone, and on either positive leaf axis it is $x[G_{1j}-xd_1(j)]<0$. Consequently the compact set of nonzero candidates at $w=0$ where $F_1\ge0$ and $F_2=0$ has $u,v\ge\delta>0$. Indeed the first-order test first excludes all sufficiently small $u+v>0$, and the axis tests then exclude a neighborhood of the rest of either axis. The origin in $u,v$ forces $y=0$ by the row-2 equation. If the compact set is empty the original proof already applies.

On this nonzero set $u[G_{30}-d_3(0)u]>0$. For $Q$ so large that $Q\delta>\max|D|$, the displayed formula gives $F_3>0$ uniformly. Both leaves have positive odds there. A sequence of material three-child roots approaching $w=0$ therefore cannot limit to one of these nonzero points. Its only possible limit is the origin. The linear estimates in the one-price proof imply $u+v,y=O(w)$ there, recovering its compact normalized homotopy without the bound on $P$. Its tangent indices, physical exits and signed payoff construction apply verbatim. None of this comparison used the observer's higher row.

## The negative exterior

Fix the other receipts first, including the other leaf. Choose $M$ sufficiently large that $F_2>0$ whenever either leaf has odds at least $M$, uniformly over all other rival odds. This follows from strict positivity on rival-sure faces in probability coordinates; increasing $M$ also bounds $y$ on the row-2 zero set. Fix small $\delta>0$ such that $F_1(u,0,v)<0$ on each lower side of $D_0=[\delta,M]^2$ in the $(u,v)$ plane. Here the arguments of $F_1$ are the odds $(u,w,v)$. Such a choice follows from the axis tests above, using the negative linear estimate uniformly close to the origin. Choose $\delta$ smaller still, if needed, so every nonzero $w=0$ escape with $F_1\ge0,F_2=0$ belongs to the interior of $D_0$. All constants through this choice are independent of $Q$.

Throughout $D_0$, for every sufficiently negative $Q$ the $w=0$ equation $F_3=0$ has exactly one root $0<y_Q(u)<M+1$ among all $0\le y\le M+1$. The derivative $Qu+\partial_y(yD)$ is uniformly negative, the value at zero is strictly positive, and the value at $M+1$ is negative. The selected root is $O(1/|Q|)$ uniformly in $u$. At this root $F_0$ tends uniformly to $v[G_{03}-d_0(3)v]>0$ on $D_0$. Here a fixed $R=Z_0(13)$ is important. For a fixed such negative $Q$, all these strict properties persist for small $w>0$, with a continuous positive root $y_Q(u,w)$. Row 3's equation does not depend on $v$. The lower-side negativity of $F_1$ persists as well. On this box both leaves and player 1 act, and the normalized core-surface equations are ordinary equalities.

For fixed sufficiently small $w>0$, the *total* degree of all these nonzero-region roots is zero. After eliminating the simple row-3 root it is, up to an overall sign, the degree on $D_0$ of

$$
 (u,v)\longmapsto \big(F_2(u,y_Q(u,w),v), F_1(u,w,v)\big).
$$

The first component is strictly positive on both upper sides of $D_0$ and the second strictly negative on both lower sides. The straight-line homotopy to $(1,-1)$ has no boundary zero, so its degree is zero. This elimination also works at nonisolated zeros. For instance, use $(u,v,F_3)$ as local coordinates on a uniform tube around the compact simple graph, which is legitimate because its $y$ derivative is strictly negative. Homotope the first two fields in the tube to their values on the central graph; the third coordinate excludes zeros off that graph. The product-degree formula gives the stated degree up to sign. In the original $(e,t,\theta)$ chart, $u,v,y$ are smooth coordinates on this interior tube at fixed $w>0$, with Jacobian of constant nonzero sign. Near its zeros the second and third clipped residuals equal $J_1$ and $-J_3$, respectively, since $t>0$ and $0<\theta<1$. Thus the zero degree also holds for the precise field of the one-price theorem.

For clarity consider the small-$w$ slice of that field restricted to its zeros with $J_0=F_0/w>0$. Assuming no uniform payoff, no material zero has $J_0=0$ and none with $J_0>0$ can meet $e=0$ or $\theta=0$, since those are already solved physical exits. Every such slice for fixed $w>0$ is compact by the row-2 bound. As $w\downarrow0$, any sequence of zeros either tends in physical odds to the origin or has nonzero limit inside the just-analyzed box. In the first case $a=O(w)$ and $y=O(w)$ by the local linear estimates of the one-price theorem. Its only normalized limits are the two known tangents; $J_0$ is positive at the interior tangent of degree $-1$ and negative at the other tangent. In small disjoint neighborhoods of these tangents their degrees and observer signs persist. In the second case the root lies in the interior graph tube for all sufficiently small $w$, and $F_0>0$ there. Compactness excludes any remaining roots at arbitrarily small $w$. The total positive-observer degree on a small material slice is therefore $-1+0=-1$. On $[w,W]$ under the no-payoff assumption the positive-observer root set is compact and avoids the physical exits and $J_0=0$. Its degree is constant by the same slice-excision argument as in the original theorem. At the upper slice there are no roots because $F_1<0$. This contradiction proves the negative exterior. For a material solution with more than one active player, deletion leaves a geometric hazard. The solo endpoint uses the hostile-donor signed completion. These give the original fixed-payoff conclusion.

## Two diverging passive prices

With $P$ and the other data fixed, let $Q\to-\infty$ and $R/Q\to c\in\mathbb R$. Along the row-3 graph at $w=0$, uniformly on $D_0$,

$$
 |Q|y_Q(u)\longrightarrow G_{30}-d_3(0)u,
 \qquad
 F_0/v\longrightarrow G_{03}-d_0(3)v-c[G_{30}-d_3(0)u].
$$

Define $K$ to be the compact set of nonzero points with $F_1(u,0,v)=0$ and $F_2(u,0,v)=0$ at $y=w=0$. Every nonzero graph-tube root limits into this set as $Q\to-\infty$, because $y_Q>0$ enforces the row-1 equality. If the last displayed linear expression is strictly positive throughout $K$, all nonzero-region roots have positive observer residual and their combined degree is zero. If it is strictly negative there, none belongs to the positive-observer slice, giving the same contradiction. If $K$ is empty there are no nonzero-region roots at all. By compactness these statements hold eventually along the original price sequence; for each fixed price point then take the small $w>0$ slice, in this order. Thus any infinite sequence of failures in this regime needs $K\ne\varnothing$ and its limiting ratio inside the closed range between the extreme values of $(G_{03}-d_0(3)v)/(G_{30}-d_3(0)u)$ on $K$. Different points of $K$ can have different ratios. This last condition alone does not imply equilibrium at ratios inside that interval.

## A slope interval with nonpositive child index

Suppose both leaves have positive reciprocal singleton rewards and strictly negative reciprocal joining increments. Put $A=-G_{20}, B=-G_{23}, l=-d_2(0), m=-d_2(3), n=-d_2(03)$, all positive. Write $U=A/l$, $V=B/m$, $f=G_{03}>0$, $g=G_{30}>0$, $b=-d_0(3)>0$, $d=-d_3(0)>0$. For arbitrary fixed $P$, the negative-price conclusion extends to every sequence $Q\to-\infty$, $R/Q\to c$ with
$$
 c_-:=\frac{f}{g+dU}<c<\frac{f+bV}{g}=:c_+ .
$$
The previous constant-sign test did not cover a ratio merely because it lies *between* these two axis values.

To see this, parametrize $u=t a$, $v=(1-t)a$. At $y=w=0$, dividing $F_2$ by $a$ gives precisely the refuser polynomial in the [proper-child theorem](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md#a-positive-tail-from-a-fully-proper-three-player-child). It has one simple positive root $a(t)$ for every $0\le t\le1$, with positive radial derivative there. At $t=0$ it gives $v=V$ and at $t=1$ it gives $u=U$. The limiting observer sign on this arc is that of $L=f+bv-c(g+du)$. It starts positive and ends negative. Its only zero is simple.

Here is the uniqueness and derivative check. On $L=0$ the leaves lie on the positive-slope line $v=ku+h$, with $k=cd/b>0$. If $h\ge0$, then $h<V$ since $c<c_+$. With $P_2=Z_2(03)$ the condition $F_2=0$ on the positive part of the line reads $P_2=P_{\rm crit}(u)$, where
$$
 P_{\rm crit}=(A-lu)/v+(B-mv)/u
               -(l+n)u-(m+n)v-nuv-l-m .
$$
Substitution gives $(A+lh/k)/v+(B-mh)/u$ plus a constant and the strictly decreasing polynomial $-(l+n)u-(m+n)v-nuv$. Both reciprocal coefficients are strictly positive. Thus $F_2$ crosses its zero simply from negative to positive along the line. If $h<0$, interchange $u,v$ in this calculation: the nonnegative intercept $-h/k$ is less than $U$ because $c>c_-$. The same strict derivative applies. With $h=0$ there is also no issue at the omitted origin. The two plane zero curves therefore cross transversely. The already known opposite endpoint signs establish the claimed unique downward crossing of $L$ on the refuser arc.

Restrict the refuser arc to $t\in[t_0,t_1]\subset(0,1)$ so that at its endpoints $F_1<0$, every possible nonzero limiting common $F_1,F_2$ zero is interior, and the unique $L$ crossing is interior. Such endpoints can be taken close to 0 and 1 because $F_1<0$ at the nonzero points on both axes. On this compact part, the simple graph $y_Q(u)$ has $y_Q=O(|Q|^{-1})$ and $|Q|y_Q\to g+du$ in $C^1$. Indeed set $z=|Q|y$ in the row-3 equation; at $1/|Q|=0$ the derivative in $z$ equals $-u$, bounded away from zero. The row-2 radial root now persists as a unique $C^1$ graph near this entire part, with positive radial derivative, and all far common zeros are on it by compactness. The rescaled observer comparison $F_0/v$ converges there in $C^1$ to $L$. For all sufficiently large negative $Q$ along the stated sequence its unique zero is still a simple downward crossing. For each fixed such table, these strict properties and the common-root localization persist on sufficiently small positive $w$ slices. All limits in the prices are taken before choosing this last $w$.

On this material graph $F_0>0$ holds on an initial interval starting at $t_0$. At that left endpoint $F_1<0$. At the other endpoint either $F_1\ne0$, or both residuals vanish and the game already has its stationary solution. The total far index on the initial interval is **minus** the scalar degree of $F_1$ along it. To check the orientation, the change from $(e,t_{\rm core},\theta)$ to $(u,v,y)$ has positive determinant at $w>0$: $(u,v)$ are a positive radius times the two complementary angle coordinates, while $y=w t_{\rm core}$. The clipped third residual near a far zero is $-F_3/w$ and $F_{3,y}<0$, so eliminating $y$ keeps the sign of the degree of $(F_2,F_1)$ in $(u,v)$. The change $(t,a)\mapsto(u,v)$ also has positive determinant $a$. Eliminating the first equation $F_2=0$ in the *second* variable $a$ reverses orientation since $F_{2,a}>0$. These reductions hold on whole root tubes by the same product-degree argument as above. The scalar degree of $F_1$ is zero or $+1$, by its negative left endpoint. Hence the far contribution is zero or $-1$. It cannot cancel the $-1$ from the interior empty-edge tangent. Slice homotopy to $W$ again proves uniform equilibrium.

## A bounded two-price slice

In W9 with both reciprocal leaf joining increments negative, assume also
$$
 Z_2(03)\ \ge\ \max\{B/U,A/V\}-l-m .
$$
With everything except $Q,R$ fixed, all possible failures now lie in a bounded subset of the entire $(Q,R)$ plane. This allows the two passive prices, and their linked participating receipts, to diverge together at arbitrary relative rates. It is a conditional result inside the strict words.

Indeed the refuser arc lies strictly inside $0<u<U$, $0<v<V$ except at the two axis endpoints. When $u\ge U$, the sum $-Au+lu^2$ is nonnegative. In the remaining terms of $F_2$ the possibly negative $-Bv$ is paid by $uv[Z_2(03)+l+m]$, and the term $mv^2$ gives strictness when $v>0$. Interchange the leaves for $v\ge V$. Thus the ratio $(f+bv)/(g+du)$ is strictly between $c_-$ and $c_+$ at every point of the compact nonzero intersection set $K$ from the preceding section. For finite limiting $R/Q$ outside the open slope interval, including its endpoints, the constant-sign proof applies. Inside the slope interval the oriented argument just proved applies. If one price diverges positively, the positive exterior applies independently of the other price; both leaves satisfy its singleton hypotheses in W9. In a sequence escaping every bounded box with both prices bounded above, choose the more negative price as $Q$ on a subsequence and relabel the leaves if necessary. Both orientations obey the same refuser bound, and $R/Q$ then has a finite subsequential limit. The two negative-exterior arguments exhaust these cases. The box may depend on all the fixed data, including $P$.
