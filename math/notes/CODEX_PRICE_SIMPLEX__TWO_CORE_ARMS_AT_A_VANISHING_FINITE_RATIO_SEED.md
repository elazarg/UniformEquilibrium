# Two core arms at a vanishing finite-ratio seed on W8

**Ordinary-mathematical theorem submitted for review.** In the fixed W8 singleton matrix and three retained recipient rows of the [arbitrary-receiver model](ASTRA_ARM_SEAM__THE_WEAK_PASSIVE_RESONANCE_ON_WITNESS_EIGHT.md#data-and-the-pair-of-canonical-nodes), suppose $m=-k-1/5\to\infty$, $L/m$ stays in a compact subinterval of $(0,\infty)$, and $m\rho\to0$ on upward sign-changing diagonals $Q=Lr(r-\rho)$. Every sufficiently late game has an original uniform-equilibrium payoff. In particular this includes the previously surviving $u\to0$, $\liminf L/m\ge94/5$ branch. All other seven higher rewards of recipient 3 and the four signed own levels remain arbitrary. The positive finite limits of $m\rho$, bounded four-price quadruples and arbitrary retained rows are separate cases. No Lean command was run.

Indeed a sequence of failing tables would have $u\to0$ by the [reviewed floating-first theorem](ASTRA_ARM_SEAM__THE_WEAK_PASSIVE_RESONANCE_ON_WITNESS_EIGHT.md#floating-the-first-date-at-a-finite-curvature-to-price-ratio). Extract $L/m\to\lambda>0$. Then $v=(-L\rho-u)/2\to0$. We use two $01$ arms separated by a block of genuine $013$ dates and followed by the usual solo 2 and solo 3. The initial arm is infinite in reverse order and ends at a freely chosen, small pair of *positive* core stocks. The terminal arm has one fixed finite length on each constructed rectangle. This lets its core-1 stock grow to the value needed at the two closing solos.

## A scalar with an isolated change of sign

Let $a=7/5$, $J=68/55$, $c=7/55$ and define
\[
 F(D)=(1+2/\lambda)D+a\sqrt{D/\lambda},\qquad h=F^{-1}.
\]
The inverse has $h(D)=\lambda R(D)^2$ with
\[
 R(D)=\frac{2D}{a+\sqrt{a^2+4(\lambda+2)D}}.
\]
It is real analytic at all $D\ge0$ and $h(D)=(\lambda/a^2)D^2[1+O(D)]$ near zero. Define the scalar
\[
 H(D)=2\sum_{i=0}^\infty R(h^i(D))-JD.
\]
It is real analytic on $(0,\infty)$. Indeed $h^i(D)\to0$, since $h(D)\le D/(1+2/\lambda)$. On a small complex disc around zero $|h(z)|\le C|z|^2$ and $|R(z)|\le C|z|$. Iterates starting in a smaller fixed disc therefore give a uniformly convergent holomorphic series. Each positive $D$ has a neighborhood carried into that disc by a finite iterate using the analytic branches along its real trajectory. The scalar is positive near zero because $H(D)=(2/a-J)D+O(D^2)$. It is negative at all sufficiently large $D$ since $R(h^iD)=\sqrt{h^{i+1}D/\lambda}$, whose sum is $O(\sqrt D)$. Choose an isolated zero with positive values immediately on its left and negative values immediately on its right.

For $D$ near that zero the limit
\[
 \psi(D)=\lim_{n\to\infty}2^{-n}\log(1/h^n(D))
\]
exists, is continuous, and is strictly positive. After a common number of iterates all arguments are in a fixed small real interval where $\log(1/h(y))=2\log(1/y)+O(1)$. The scaled recurrence increments form a uniformly summable geometric series. Uniform positivity follows by first iterating until $\log(1/y)$ exceeds the absolute recurrence-error bound by at least one. Thus choose two nearby points $D_-<D_+$ on the respective strict sides, so that $\psi(D_+)/\psi(D_-)>3/4$. Put $z_-=h^n(D_-)$, $z_+=h^n(D_+)$ for a large integer $n$. Both decay doubly exponentially. Let
\[
 N=\left\lceil \tfrac54\log_2(1/z_-)\right\rceil,qquad K_1=N-n.
\]
For large $n$, $K_1>0$, $2^n 2^{-N}=o(z_-)$ and $(4/3)^N z_+=o(1)$, the last since $(5/4)\log_2(4/3)<3/4$. Polynomial or fixed-exponential factors in $n$ multiplying the first two doubly exponential smallness comparisons below are harmless. The choices $n,N$ made from this limiting map will be fixed before the table index tends to infinity.

## The two adjustable stocks and the real $013$ dates

Use parameters $z\in[z_-,z_+]$ and $\beta=qF^n(z)$, where $q\in[c-\eta,c+\eta]$ and $\eta>0$ will be sufficiently small. At the end of the initial arm choose the physical core stocks, in the normalization of the [two-core identities](ASTRA_RECIPIENT_CONTINUUM__THE_NONPOSITIVE_DIAGONAL_ON_WITNESS_EIGHT.md#two-exact-changes-of-coordinates), to be $a_0=A_0/m$, $b_0=B_0/m$ with
\[
 A_0=5z/6,\qquad B_0=2^{-N}\beta.
\]
This notation assigns payoffs $2a_0,6b_0$ to the first two recipients. The infinite $01$ arm's physical starting stocks and assigned erased value are zero. Its required erased value at the end is exactly $Z_0=6a_0/5-b_0-Ka_0b_0$, where $K=(k-13/5)/5=-(m+14/5)/5$. Thus the limiting scaled demand $D_0=mZ_0$ is $z-B_0+A_0B_0/5$. It equals $z(1+o(1))$ uniformly as $n$ grows. Each initial arm date has $y_l$ at least a constant times $x_l(A_0/B_0)$, by the two geometric factors $3/4$ and $1/2$. Its forced-minus-Wait offer is exactly
\[
 (u+1)x_l+(v-18/5)y_l+(L/2+3K)x_ly_l.
\]
Throughout the rectangle $B_0/A_0\to0$ and $mx_l\le B_0$ in the successive limits. Hence the strict sign is negative uniformly relative to $y_l>0$, since $u,v\to0$ and $L/m$ stays bounded. Both original core equalities and passive-2 obedience hold on this initial arm for finite tables.

Run $n$ actual $013$ dates forwards from these required stocks. At each date set $x=r+b_i$, $y=2r+a_i/3$ and solve $ux+vy+(L/2)xy=Z_i$ using the positive root. The next core stocks are $a_{i+1}=4a_i/[3(1-y)(1-r)]$, $b_{i+1}=2b_i/[(1-x)(1-r)]$. The next erased requirement is $Z_{i+1}=[Z_i-x+6y/5+mxy]/[(1-x)(1-y)]$. These impose exactly the three active players' comparisons. At the fixed limiting ratio let $A_i=ma_i,B_i=mb_i,D_i=mZ_i,R_i=mr_i$ denote the limiting scaled variables at a fixed finite number of dates. The recursion becomes
\[
 A_i=(4/3)^iA_0,\quad B_i=2^iB_0,\quad
 \lambda(R_i+B_i)(R_i+A_i/6)=D_i,
\qquad
 D_{i+1}=(1+2/\lambda)D_i+aR_i+(2/5)A_i-B_i.
\]
The simplification uses $(R_i+B_i)(2R_i+A_i/3)=2D_i/\lambda$. In particular $|R_i-\sqrt{D_i/\lambda}|\le B_i+A_i/6$ whenever the positive root exists.

Uniformly on the rectangles, $D_i/F^i(z)\to1$ for $0\le i\le n$ as $n\to\infty$. Here are details also proving positivity. The initial relative error is $O(B_0/z)=o(1)$. While $D_i\ge z/2$, one has $A_iB_i=o(z)$ since $A_i\le (4/3)^n(5/6)z$ and $B_i\le 2^n2^{-N}(c+\eta)D_+$. Thus the required root exists and is positive. The absolute error $|D_{i+1}-F(D_i)|$ is at most $C_1(A_i+B_i)$. Dividing by $F(D_i)\ge c_1\sqrt z$ gives an upper bound $\omega_n=O((4/3)^n\sqrt{z_+}+2^n2^{-N}/\sqrt{z_-})$, with $n\omega_n\to0$. The positive map $F$ has logarithmic derivative $D F'(D)/F(D)\le1$. Induction bounds the absolute logarithmic ratio to the exact full iterates by $o(1)+O(n\omega_n)$, closing the condition $D_i\ge z/2$. The sum of the $R_i$ similarly differs by $o(1)$ from $\sum_{i<n}\sqrt{F^i(z)/\lambda}$: the relative demand error is uniform, the canonical sum is bounded by $D_+/a$ by the positive increments, and $\sum_{i<n}(A_i+B_i)=o(1)$. At either endpoint $z=z_\pm$ this sum of full roots tends to $\sum_{i\ge0}R(h^i D_\pm)$ by the convergent series above. For each fixed large $n,N$ the limiting positive roots are simple on the compact parameter rectangle, so the actual finite-table recursions exist continuously and converge uniformly to these scaled recursions. In particular all real hazards are proper for all sufficiently late indices.

## Closing both original payoff equations

After the $n$ joint dates append $K_1=N-n$ ordinary $01$ dates in physical order. From stocks $a_i,b_i$ put $x_i=b_i$, $y_i=a_i/3$ and continue with the same core recursion at $r=0$. Write $a_e,b_e$ for the terminal stocks. At fixed $n,N$ the scaled terminal limits are $A_e=(4/3)^N A_0=o(1)$ as $n$ grows, and $B_e=2^NB_0=\beta$. The two closing solos 2 and 3 have aggregate probabilities $s_2=(6/7)(2b_e-a_e)$ and $p=(b_e+2s_2/3)/(1-s_2)$ in chronological order, and native target $T=5p/(1-p)$ on 2 and zero elsewhere. All these probabilities are proper and strictly positive for the finite tables, since $\beta$ is bounded above and bounded away from zero. Immediately before these solos the erased and passive-2 values are $4s_2,0$.

Use the erased value inherited backwards from this closing, $Z_{\rm close}$, at the head of the finite $01$ arm. The exact identities there give
\[
 Z_{\rm close}+b_n-6a_n/5+Ka_nb_n=
 \frac{(1+a_n)(1+b_n)}{(1+a_e)(1+b_e)}[4s_2+b_e-6a_e/5+Ka_e b_e].
\]
In the successive limits (first the table index at a fixed $n$, then $n\to\infty$), therefore,
\[
 m Z_{\rm close}= (55/7)\beta+o(1),\qquad mZ_n=F^n(z)+o(1).
\]
Here and below the errors are uniform for the indicated parameter ranges, by boundedness of $\beta$ and $A_e=o(1)$. On the two $q$ faces, the true erased discrepancy $m(Z_{\rm close}-Z_n)$ thus has opposite strict signs for any fixed small $\eta>0$. The backwards erased assignment on every date of the finite closing arm is positive of order $F^n(z)/m$: apply the same transformed identity to the suffix beginning at that date. In scaled units its value is $(55/7)\beta-B_i+o(1)$, with $B_i\le\beta$ and $A_i\le A_e=o(1)$. Its scaled forced offer tends uniformly to zero in the successive limits, since it is bounded above by $|u|B_i+|v|A_i/3+(L/m)B_i A_i/6$ up to the convergence to the scaled stocks at fixed $n,N$. This verifies the true quiet guard on the whole finite arm.

Transport player 2's actual payoff backwards from the terminal solos. In scaled units the terminal-arm contribution at its head tends to $\beta+o(1)$ in the same limits by the exact passive coordinate $U+b+3a+14ab/5$. The target scales to $(75/7)\beta+o(1)$. The $n$ active dates add $2\sum_{i<n}R_i+o(1)$, since their extra contributions $B_i+A_i$ sum to $o(1)$; the finitely many passive survival coefficients tend to one as the table index tends to infinity at fixed $n,N$. The same coordinate on the initial infinite arm introduces only $o(1)$ after scaling, with $A_0,B_0$ tending to zero. Thus at $z=z_\pm$ the scaled passive head surplus is
\[
 2\sum_{i\ge0}R(h^i D_\pm)-(68/7)qD_\pm+o(1)
 =H(D_\pm)-(68/7)(q-c)D_\pm+o(1).
\]
Choose $\eta$ strictly positive small enough to preserve the two opposite signs at these endpoints for every $q$ in its band. Then fix one sufficiently large $n$ (and its $N$) to retain both the erased and passive strict face signs in the limiting rectangle. Uniform finite-table convergence preserves them for every sufficiently late table of this subsequence. The two-dimensional intermediate value theorem for a rectangle gives a simultaneous zero of the continuous erased discrepancy and passive surplus. Equivalently project a small signed multiple of these two functions, added to their respective coordinates, onto the rectangle and take a Brouwer fixed point; the strict face signs force an interior zero. All guards have been verified using the true chosen hazards. At the zero the two halves deliver exactly the same erased payoff and both core values across their junction.

As in the [closing-arm verification](ASTRA_ARM_SEAM__THE_WEAK_PASSIVE_RESONANCE_ON_WITNESS_EIGHT.md#original-uniform-payoff-and-remaining-cases), select the resulting target before varying accuracy, truncate the initial backwards-growing $01$ tail, and subdivide the two terminal solos on common physical dates. The head errors on truncation tend to zero by geometric decay of the core stocks. All passive-2 values before the terminal solos are nonnegative and the forced offer is the negative of the passive numerator at each of the earlier dates. The terminal solo endpoints satisfy the original comparisons by their formulas. Two distinct positive terminal solo aggregates bound all rival survivals strictly below one on the fixed table, including after every unilateral replacement. Repeating the word bounds the accumulated errors geometrically and restores the signed original levels without changing regrets. The target selection is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). This contradicts the assumed failing subsequence.
