# The positive grand perturbation and its earlier payoff tests

I checked “A positive grand receipt outside every ordered anchor” of
the [signed-energy note](../notes/FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md)
at fixed finite $\lambda$ on the $L=3$ family. The perturbation size may
depend on $\lambda$. The comparison of all products is over the stated
physical child box and covers every possible continuation arising in
the proof. The earlier coefficient-gap and minimizing-source reductions
are used as in the source; this review concerns the perturbation.

For $\delta\le1/10$, every native payoff or cap of a complete child is
coordinatewise bounded by $1/10+\max_S |Z_i(S)|$ including zero, by
boundedness of the entire payoff stream under every unilateral replacement.
For any physical product the changed grand and exact-$23$ probabilities
are at most $H=q_2q_3$; hence the expectation error has sup norm at most
$2\delta H$. Forcing a player to quit changes its offer only at the grand
coalition, by $\delta\prod_{j\ne i}q_j$. A volunteer forcing Quit cannot
make exact $23$ occur, and if either $23$ participant forces Quit its own
receipt at $23$ is unchanged. Since $|X_i|\le C_\lambda q_i$, the weighted
forced-offer change is bounded by $4C_\lambda\delta H$ without dividing
by zero on a face.

Writing $e=r+l$, expansion with the symmetric inverse gives the remainder
$2cw^\top G^{-1}e+e^\top G^{-1}e$ after expressing the main part as
$c^2 E(w)+2X^\top\widetilde v-X^\top GX$. Boundedness on the fixed
box pays this remainder by $C(\delta H+\sum l_i)$. For positive $X_i$
one uses $q_i(\widetilde v_i-\widetilde Q_i)\le l_i$; negative $X_i$ can
only decrease this upper bound. At $q_1>.99$ row 0 of the baseline is
independent of $\lambda$, with child bound below 6; its baseline
Quit-minus-Wait gap is at most $-3(.99)(1-2h)+2h+.01(6)<-2$.
Changing two action offers can alter their difference by at most
$2\delta$, keeping loss greater than one on Quit. This pays the price
correction as in the one-price proof while retaining the negative $23$
term. On the compact product of the fixed box with sure faces the
baseline stage loss has positive minimum, since a zero would give a
sure Nash row at that continuation. Continuity gives the same positive
lower bound up to a fixed factor on a neighborhood of the sure faces
for all sufficiently small perturbations. On its complement
$a_2a_3=H(1-q_2)(1-q_3)\ge (1-\rho)^2H$ pays the perturbation. These
are uniform constants in dates, products, and children in the fixed
box. The singleton and participating pair data used by the signed
quadratic gap did not change. The resulting one-date bound telescopes
at the actual clocks as stated.

At the grand coalition every nonempty first marked block has strictly
positive weighted participating receipts for any positive weights, so
every ordered partition and marked subset fails the ordered-anchor
criterion. At the full support the four positive forced-Quit receipts
persist near the all-sure product, violating product lowness. At proper
subset $T=23$ in the full support, the participating receipts for the
two missing volunteers are both zero (the two outsider virtual weights
vanish and their own diagonal singleton entry is zero). Their new passive
receipts are $-\eta_i$, giving $L_I(23)=\eta_0+\eta_1$. If this is
positive the full-support boxed-charge alternative also fails, so the
preceding supportwise low-or-charge theorem does not apply. This last
obstruction was not asserted for $\eta_0=\eta_1=0$. Sources checked
were the [ordered-anchor packet](../exports/ORDERED_NONPOSITIVE_ANCHOR_BLOCKS_UNIFORM_EQUILIBRIUM.md)
and the [supportwise low-or-charge packet](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md).
At any fixed signed shift with positive maximum, the earlier positive
stationary regret floor persists by the two-payoff sup-norm bound. These
exclusions leave other nonstationary producers outside the review.
