# One joining cone before every hard singleton matrix

**Ordinary corollary awaiting review.** Choose the roles $(o,i,n,p)=(1,3,0,2)$ in printed labels, independently of all singleton entries. Use the signs of word 101516340 and the notation and inequalities of the [direction test](ASTRA_INTERMEDIATE_EXISTENCE__ALL_SIXTEEN_PRICES_BY_A_LOWER_BOUND_ON_ONE_HAZARD.md#a-direction-test-before-even-the-w15-singleton-magnitudes), including the entire line before (3). Require also
$$
 Dr\ge -L_p .
$$
Choose **any** such joining direction first. Then choose any singleton matrix $G$ with at least one weakly adverse foreign donor for $n$, i.e. $G_{nj}\le0$ for some $j\ne n$. This includes every hard singleton matrix in any placement, even with ties, since the [singleton screens](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md) require a weak blocker in each row. Independently choose any four positive row factors multiplying the joins, all sixteen finite higher passive receipts and all four signed own levels. Every resulting game has an original uniform-equilibrium payoff. This works under simultaneous permutation of the roles and joining data, with the weak-donor assumption on the corresponding $n$. No relabeling of the joins depending on the singleton matrix is required. The assertion restricts joining ratios and does not cover every magnitude in the word.

The direction set has nonempty interior. In the [printed W15 example](ASTRA_INTERMEDIATE_EXISTENCE__ALL_SIXTEEN_PRICES_BY_A_LOWER_BOUND_ON_ONE_HAZARD.md#a-printed-witness-with-no-near-sure-or-two-owner-source) replace $d_p(n)$ by $-3$ and $d_p(in),d_p(on)$ by $-2$ each. The budgets remain $L_o=-1.1$, $L_p=-2$. Now $D=3$, $u=v=2$, $e=f=1$, $r=1$, $h=1/80$, $B=4$, $C=1$, and $Br+L_o-Cr/(1+r)=2.4$. All the inequalities are strict. The new inequality is homogeneous in row $p$ and the two odds $r,h$ do not change under independent positive row factors.

## Proof

Use actual scaled joining increments. Apply the exact-coalition sure screens for $o,p$ to **all** their nonempty rival sets, including singletons. If neither screen pays, the strict bounds
$$
 G_{on},G_{oi}>L_o,\qquad G_{pn}>L_p
$$
hold since the three joins $d_o(n),d_o(i),d_p(n)$ are negative. In particular $G_{on}>-Br$. The proof of the direction test uses no sign of $G_{oi}$ or $G_{on}$ beyond the resulting positive first constant and passive mean estimate. Indeed the two singleton terms exceed $L_o$, and $P_o(in)>L_o-C$ still holds. Even if $L_o\ge0$, the conditional passive mean strictly exceeds $L_o-Ca/(1+a)$ for $a>0$ and finite $y\ge0$. No assumption that $L_o$ is negative is needed in the estimates.

If $G_{in}\le r d_i(n)$, the second quadratic in that proof has constant $a(G_{in}-ad_i(n))<0$ for every $a>r$. Its leading coefficient is strictly positive also at $a=r$ since $r>h$. At the boundary the constant is nonpositive. The nonnegative *larger* quadratic root there is the limit from $a>r$ by the quadratic formula, including a possible double zero. Since the stationary field for $i$ at $(a,t)=(r,t_*)$ is strictly positive after the stationary refusal screen, that larger root is strictly below $t_*>0$. Indeed a quadratic with positive leading coefficient and nonpositive constant is nonpositive between zero and its larger root. This checks the only new endpoint issue. In particular $G_{in}=0$ gives strict negative constant even at $r$ because $d_i(n)>0$. The rest of the three-proper crossing uses exactly the same estimates and produces the same geometric signed equilibrium.

Alternatively if $G_{in}\ge r d_i(n)$ use a solo clock for $n$ at odds $r$. The three waiting tests hold since
$$
 G_{on}>L_o\ge -Br=r d_o(n),\quad
 G_{pn}>L_p\ge-Dr=r d_p(n),\quad
 G_{in}\ge r d_i(n).
$$
For each outsider $j$ these inequalities compare its immediate offer $r(G_{jn}+d_j(n))/(1+r)$ with the receipt $G_{jn}$ from waiting. Every deadline and Never obey the same cap by geometric survival.

For signed levels truncate this solo prescription after $N$ dates. Following a blank through that prefix let a weakly adverse donor for $n$ draw a uniform date among the next $N$ dates and quit there, with $n$ sure one date after the block if still live. Against any deviation by $n$, the centered payoff on its own solo is zero and on the donor's solo is nonpositive. A tie with that independent uniform clock has probability at most $1/N$, as seen by drawing the deviator's intended deadline along the blank history. For each outsider the modification changes any test and the prescribed payoff by at most twice the largest absolute reward times $(1+r)^{-N}$. Every unilateral deviation terminates within $2N+1$ dates. The prescribed payoff tends to the original singleton vector of $n$, so the finite-horizon averages give that one fixed target at all accuracies. Equality at $G_{in}=r d_i(n)$ is covered by both arguments.

This proof uses the same signed geometric semantics and sources as the linked direction test. No Lean check was run. The remaining question is whether other orders of the sure screens and the three proper actors remove the restrictions on joining ratios.
