# Eight passive prices and two participation prices after two negative joins

**Ordinary proof, awaiting review.** In the [odds-ten W1 calibration](../feedback/CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR__BY_ASTRA_FINITE_RETURN.md) the grand prices need no lower bounds once two spectator joins are sufficiently negative. The result allows arbitrary signed own singleton levels. On the indicated open part with own levels near one, every sure opening and every two-owner limiting source fails. It leaves the region of moderate joins open. The next question is whether one can also free the observer's passive prices after those same join choices.

## Native inputs

For an owner $h$ and nonempty rival set $S$, let $P_h(S)$ be the receipt when $S$ quits minus the owner's own singleton level, and $d_h(S)$ the increment from joining $S$. Thus the centered participating receipt is $P_h(S)+d_h(S)$. Use distinct roles $o,i,n,p$. For $h=n,p$ write $k$ for the other spectator. Reserve the three sets
$$
\mathcal D_h=\{ik,ok,iok\}.
$$
Concatenation denotes a set. Reserve also $np,onp$ in row $i$. Assign all other data first.

* Assume $x=P_o(i)/d_o(i)>0$ and $t_0=P_i(o)/d_i(o)>0$ with nonzero denominators. At odds $x,t$ for $i,o$ define
$$
 B_h(t)=P_h(i)x+P_h(o)t+P_h(io)xt
 -(x+t+xt)(d_h(i)x+d_h(o)t+d_h(io)xt).
$$
Both $B_h(t_0)<0$. Fix $0<t_L<t_0<t_R$ with at least one $B_h>0$ at each outer endpoint.
* For each sure $h$, assume a rival Nash response with $k$ waiting and $i,o$ at finite odds $X_h,U_h$. Require that the same response works for all the reserved choices below. Concretely one checks the two actors' best replies on the sure face, where $k$ waits so neither uses a reserved comparison. For $k$ require $d_k(h)\le0$ and all three reserved joins in row $k$ nonpositive. These suffice for waiting. Write
$$
 L_h=d_h(i)X_h+d_h(o)U_h+d_h(io)X_h U_h .
$$

There exists a finite $M>0$ depending only on these prior inputs such that the following **entire region** has an original uniform-equilibrium payoff.

1. For each spectator choose $d_h(D)\le0$ on $\mathcal D_h$ with $\sum_{D\in\mathcal D_h} -d_h(D)\ge M$. Choose the six $P_h(D)$ arbitrarily and independently.
2. Choose both passive and participating receipts of $i$ on each of $np,onp$ arbitrarily and independently.

Thus at fixed spectator joins the eight passive prices and two further joining increments are wholly unrestricted. The six spectator prices move their participating counterparts in parallel. There is also a raw-coordinate version below.

## Proof

If any reserved spectator price satisfies $P_h(D)\le L_h$, use the specified sure response and prescribe precisely $D$ sure next after a blank. The refusing owner receives at most $P_h(D)$ then, since $d_h(D)\le0$. Multiplying the opening Quit advantage by $(1+X_h)(1+U_h)$ gives at least $L_h-P_h(D)$. All rival deviations face immediate absorption. The actual opening payoff works uniformly since absorption takes at most two dates even after deviation.

Otherwise put
$$
 a_h=\left(\sum_{D\in\mathcal D_h}
       (P_h(D)-L_h-d_h(D))\right)^{-1},\quad
 s_{hD}=a_h(P_h(D)-L_h),\quad r_{hD}=-a_hd_h(D).
$$
The six weights of each row are nonnegative and sum to one. Independently $0<a_h\le1/M$. Use actual odds $z_i=y,z_o=t,z_p=a_n u_n,z_n=a_p u_p$.

Write $W_j=\sum_{\emptyset\ne S\subseteq -j} z_S$, where $z_S$ is the product of the indicated odds and $-j$ denotes all rivals. Write $N_j,J_j$ for the same sums weighted by $P_j,d_j$. The stationary wait-minus-quit field is $F_j=N_j-W_jJ_j$. In row $h$ the reserved terms contribute exactly
$$
 u_h\sum_{D\in\mathcal D_h} z_{D\setminus\{k\}}
 (s_{hD}+a_h L_h+W_h r_{hD}).
$$
This identity is polynomial even for signed auxiliary $u$. At $a_n=a_p=0$, row $o$ is $y(P_o(i)-yd_o(i))$ with simple root $x$. At that root the spectator equations become
$$
 B_h(t)+u_h C_h(t)=0,\qquad
 C_h(t)=\sum_D z_{D\setminus\{k\}}
      [s_{hD}+(x+t+xt) r_{hD}].
$$
Every weight has a strictly positive multiplier uniformly on $[t_L,t_R]$ since the three monomials are $x,t,xt$. Hence $C_h$ is bounded above and away from zero on the full closed product of weight simplices. The Jacobian in $(y,u_n,u_p)$ is triangular with nonzero diagonal $-P_o(i),C_n,C_p$.

The implicit function theorem and compactness give a continuous branch of the three exact equations on the entire interval for both scales sufficiently small independently. Indeed local solutions agree in a uniform tube about the limiting graph by local uniqueness and compactness. Their distances from the limiting graph tend uniformly to zero. In particular $y>0$, both amplitudes are positive throughout a fixed neighborhood of $t_0$, and some amplitude is strictly negative at each outer endpoint. At both ends of the connected positive interval containing $t_0$ one amplitude vanishes, the other is nonnegative, and both dates stay uniformly away from $t_0$.

At these actual endpoints $z_nz_p=0$. Every reserved term of row $i$ therefore vanishes identically, including those multiplied by $W_i$. The remaining field tends uniformly there to $t(P_i(o)-td_i(o))$, with strict opposite signs on the separated endpoint ranges. Choose $M$ to preserve these signs and all preceding margins. No reserved input enters that choice. For every finite assignment continuity gives a zero strictly inside the interval. All four odds are then finite and positive.

In centered units waiting forever against stationary rivals gives $N_j/W_j$ and quitting immediately gives $(N_j+J_j)/(1+W_j)$. The equations equate them. With this continuation value either action preserves it after every blank. Independent stationary draws by the rivals bound survival geometrically under every unilateral behavioral change, so iteration gives the same terminal value against all changes. The same tail gives uniform convergence of average finite-horizon payoffs, restoring own singleton levels. This supplies one fixed payoff per table.

## Example beyond sure and two-owner sources

Use the printed W1 singleton rows with diagonal zero
$$
\begin{pmatrix}
0&-1&-1&3\\
-1&0&-1&2\\
-1&2&0&-1\\
-1&-1&2&0
\end{pmatrix}
$$
and $(o,i,n,p)=(0,3,1,2)$. Take the [odds-ten table](CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR.md#a-residual-w1-word-where-the-construction-needs-four-proper-actors-or-a-different-mechanism), overriding precisely the reserved entries. Thus $P_1(03)=P_2(03)=-6$ and the remaining unreserved higher passives are zero. Choose $d_1(23),d_2(13)\le-M$, keeping the other four reserved spectator joins at $-1$. The eight free passives are
$$
 P_1(02),P_1(23),P_1(023),P_2(01),P_2(13),P_2(013),P_3(12),P_3(012).
$$
The two independent additional receipts are player 3's at $123,0123$. The spectator responses still have odds ten because the other spectator waits. Both budgets are $-280$. The bracket is unchanged at $1/10,1,17/10$.

For the exclusion subfamily keep $d_3(12)=d_3(012)=-1$, own levels one and the first six displayed passives nonnegative. Both remaining prices are arbitrary. The [face calculations](../feedback/CONSTRUCTIVE_FIN4__A_WHOLE_PRICE_AXIS_BETWEEN_TWO_BOUNDARIES_OF_A_NATIVE_PAIR__BY_ASTRA_FINITE_RETURN.md) are unchanged. Indeed the modified spectator joins have stayed negative and never enter the prescribed mixing equations on any sure face, and the spectator passive floors remain at least $-6$. All singleton joins are unchanged, as are the two quiet fields on pair $03$. Thus no limiting sure opening or absorbing two-owner source exists, by the same three tests. The negative joins can have arbitrarily different magnitudes. No claim excludes triple calendars.

## Independent raw receipts

For the printed example fix $d_3(12)=10,d_3(012)=-1$. Choose for each reserved spectator set a centered participating receipt $Q_h(D)\le -280$, requiring at least one per row to satisfy $Q_h(D)\le -280-M$. Now all six **raw passive** receipts are unrestricted even with these participation receipts fixed. Both $P_3(12),P_3(012)$ remain unrestricted at those fixed joins.

If all passive spectator prices exceed $-280$ then $d_h(D)=Q_h(D)-P_h(D)$ qualifies directly. Otherwise say row $h$ has a low price. The sure argument still works if the opposite spectator $k$ weakly prefers waiting against sure $h$ with 0 and 3 at odds ten, because both receipts on the low set are at most $-280$. If $k$ strictly prefers joining, at least one of its reserved joins must be positive since $d_k(h)=-1$. Thus $k$ also has a low price. Apply the same argument with roles exchanged.

If both strictly prefer joining, prescribe **both spectators sure** with 0 and 3 at odds ten. Each spectator faces exactly the comparison just tested. For 0 the relevant joins are $d_0(12)=-10,d_0(123)=1$, for 3 they are $d_3(12)=10,d_3(012)=-1$. Both actors are indifferent. All deviations terminate immediately. This proves the simultaneous assertion.

## Source boundary

The target inspected was `quittingUniformEquilibriumPayoffConjecture` (`UniformEquilibrium/Quitting/Conjecture/Basic.lean`) and the semantic bridge was `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`). The proof here uses direct geometric or bounded tails. No Lean check or strategy-class completeness claim is made.

## Calibration at every W1 and W15 singleton magnitude

The fixed-join result admits the same strict exclusions at **any** singleton magnitude with $o$ favorable to $i$, the core hostile to $o$, and the favorable core cycle $n$ likes $i$, $p$ likes $n$, $i$ likes $p$ with reverse edges hostile. There is no restriction on the other two observer comparisons. For the exclusions take own levels one and a hard strict singleton matrix as in the named-pair test. For existence own levels are arbitrary.

Set $d_o(i)=P_o(i)$ and $d_i(o)=P_i(o)$, so $x=t_0=1$. For each spectator take $d_h(o)=1,d_h(io)=-3$, and $d_n(i)=P_n(i)/2,d_p(i)=1$. Choose $P_h(io)$ making $B_h(1)=-1$. Then $B_n(0)>0$ and the leading quadratic coefficient is four, giving both outer witnesses. Take $d_h(k)=d_h(ok)=d_h(iok)=-1$. For both spectators set
$$
 d_o(h)=-R,\quad d_o(ih)=1,\quad d_i(h)=R,\quad d_i(oh)=-1.
$$
Take $d_o(np)=-R,d_o(inp)=1,d_i(np)=d_i(onp)=-1$. Set remaining unreserved higher passive prices to zero. For sufficiently large fixed $R$, choose $d_h(ik)\le-M$ after all these choices. Apply the theorem for all eight prices.

When all six reserved spectator prices are nonnegative, each sure spectator faces the unique response at odds $R,R$ with the other waiting. Its budget $R(1+d_h(i))-3R^2$ falls below every possible passive receipt including perpetual waiting for large $R$. Sure $o$ again forces $i$ out, and in the mixed response its budget $-3R$ falls below its passive floor. The two pure responses fail by negative joins. Sure $i$ forces $o$ in and hence loses. Pairs $oh$ fail in row $h$, $np$ in row $p$, $in$ in row $i$, $ip$ in row $p$, and $oi$ in both quiet rows. Solos $o,i,n$ fail respectively in rows $n,p,i$. Solo $p$ needs odds at least $-P_n(p)>0$ and at most $P_i(p)/R$, impossible for large $R$. The pair classification therefore gives the same nonredundancy in the hard strict classes. The choice of $R$ precedes the cutoff and depends on the singleton magnitudes.

## Checks and limits

By hand I checked the stationary polynomial identity, compact simplex boundaries, finite endpoint zeros, the odds-ten face comparisons and the singleton and pair tests, with the latter exclusions relying on the cited classification. The raw version has a separate low-price fallback. Changing the joins in that version can change the sure-0 response, so the fixed-join exclusion is not asserted across the raw family. I ran `python3 scripts/check_docs.py` successfully. No numerical search, full build or Lean command was used. The theorem does not supply a numerical cutoff or settle moderate joins. A useful next test is whether finite moderate negative joins suffice when all six spectator prices exceed their sure budgets, even just on the odds-ten calibration.
