# Successive proper heads using both hostile pairs on strict W14

**Ordinary-mathematical local result submitted for review.** At every hard W14 singleton matrix and with all centered participating rebates zero, every sufficiently small positive price on the two-core face is the initial price of an infinite exact sequence of one-date Nash heads, alternating the two hostile pairs. There is no restriction on the passive pair or triple awards. The prices and hazards decay geometrically in physical time. In particular this sequence has positive probability of perpetual survival. It supplies a local one-date selector and its successive actual comparisons; substitution of an arbitrary original signed terminal game at its zero limiting price requires additional control. The result also works on an open set of cross-pair joining entries, with every higher-order award arbitrary, on a projective neighborhood of a specified strictly positive direction.

Use the W14 labels of the [Schur calculation](ASTRA_SUSTAINABLE_OPENINGS__NEGATIVE_RECIPROCAL_SINGLETON_CONTINUATIONS.md#two-diffuse-tails-at-every-positive-payoff-ratio-on-the-same-pair), $P=\{A,B\}$, $O=\{a,m\}$. All four within-pair singleton comparisons are strictly negative, and both $O$ owners like both $P$ singletons. Write $G$ for the centered singleton matrix and $J_{ij}=Z_i(ij)$ for the centered award for $i$ joining $j$. On the hard branch the cited result gives
\[
 H=-G_{OO}^{-1}G_{OP}>0,\qquad D=G_{PP}+G_{PO}H,
 \quad D^{-1}>0,\quad\det D<0.
\]
Assume initially all participating awards are zero. If just the two $P$ owners mix with positive odds $x=(x_A,x_B)$, they are indifferent exactly at the incoming $P$ prices $-G_{PP}x$ and they receive zero. Indeed for $i$ the head offer is zero and the Wait sign is that of the incoming price plus $G_{ij}x_j$. Take incoming prices zero on $O$. Its output $w_O(x)$ has components
\[
 w_i(x)=\frac{G_{iA}x_A+G_{iB}x_B+Z_i(AB)x_Ax_B}{(1+x_A)(1+x_B)}.
\]
The strict positive leading singleton receipts give $w_O(x)\gg0$ at every sufficiently small $0\ne x\ge0$, so both outsiders strictly wait. Next prepend an analogous $O$ head with odds $y=(-G_{OO})^{-1}w_O(x)=Hx+O(|x|^2)$. It pays zero on $O$ and has output $w_P(y)$ given by the same passive formula with the pairs exchanged. In this reverse construction $P$ first, then $O$, the exact two-head price map in the $P$-odds coordinates is
\[
 \Phi(x)=(-G_{PP})^{-1}w_P(y(x)),\qquad
 M=\Phi'(0)=(-G_{PP})^{-1}G_{PO}H.
\]
Let $B=D^{-1}(-G_{PP})$. It is entrywise strictly positive and has positive determinant since both $D$ and $-G_{PP}$ have negative determinant. From $(M-I)^{-1}=B$ one obtains
\[
 M^{-1}=(I+B)^{-1}B
       =\frac{B+\det(B)I}{1+\operatorname{tr}B+\det B}>0.
\]
The eigenvalues of $B$ are $\nu>\mu>0$, because its determinant is positive and its strictly positive off-diagonal product gives two distinct real roots. Thus $M^{-1}$ has spectral radius $\nu/(1+\nu)<1$, with strictly positive Perron vector $p$. The inverse function theorem gives a genuine smooth inverse $K$ of $\Phi$ near zero. In the norm $\max_i|x_i|/p_i$, $M^{-1}$ has operator norm equal to that spectral radius. On a small convex ball the inverse is a strict contraction and has entrywise positive derivative. The actual $K(x)$ is consequently strictly positive for every nonnegative nonzero $x$ in the ball, and successive inverse iterates stay in the ball with a geometric norm bound.

In physical time start at the $P$-face price $(-G_{PP}x,0)$ with $x\gg0$ small. The first $O$ date and the following $P$ date use odds $y(K(x))$ and $K(x)$ respectively. They meet the given price exactly and leave a continuation $(-G_{PP}K(x),0)$. Repeat with further iterates. At the $O$ head both $P$ outsiders indeed wait: their actual heads pay the strictly positive prescribed coordinates of $-G_{PP}x$, and their forced offers vanish. Both positive-mixing owners on either head are indifferent. All expected assignments, allowed head comparisons and prices refer to these actual products. The sum of all hazards is finite along the inverse orbit; its product survival is strictly positive. In centered units with perpetual payoff zero the vanishing tail prices give the assigned payoff and deadline caps by telescoping. At general signed own levels the finite-exit centering has a separate perpetual-play term, so this last conclusion does not supply the user’s full class.

A sufficient relaxation leaves the four within-pair participating awards $J_{AB},J_{BA},J_{am},J_{ma}$ at zero. Write $J_{OP},J_{PO}$ for the two cross-pair arrays. If
\[
 (G_{OP}-J_{OP})p\gg0,\qquad (G_{PO}-J_{PO})Hp\gg0,
\]
then the same inverse orbit works in an open cone about the Perron direction, with every triple and grand award completely arbitrary. At the unperturbed $J=0$ the second inequality follows from $G_{PO}Hp=(1+1/\nu)(-G_{PP})p\gg0$. For the claimed cone, on a sufficiently narrow interval of projective directions around $p$ the linear map $M^{-1}$ sends the closed interval strictly inside itself: in the eigenbasis the ratio of transverse to Perron coordinate is multiplied by $(\mu/(1+\mu))/(\nu/(1+\nu))<1$. This persists for $K$ on a sufficiently small ball because its Taylor error is $O(|x|^2)$. The outsider's true leading Wait-minus-Quit signs on the two heads are the two displayed vectors, with errors $O(|x|^2)$ uniformly on that cone. The three-body joining price thus enters only at second order, and the retained four within-pair zeros preserve the analytic price map exactly. Strictly negative cross-pair awards, for example, satisfy these conditions. The convergence and positive survival are the same as before.

This analysis uses only the actual small-head odds and does not identify any of these prices with a positive full-debt minimum. The existing [positive physical-hull criterion](ASTRA_ORDERED_DEBT__A_NASH_HEAD_ON_THE_POSITIVE_PHYSICAL_PAYOFF_HULL.md) instead requires a suitable head at every strictly positive price in the whole prescribed hull or at the relevant minimizer. No Lean command was run.
