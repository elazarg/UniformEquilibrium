# Stationary subregions in every joining word

Fix any strict joining word, any singleton reward table, and any three designated players. There is a nonempty open set of completions on which precisely these three players mix at every live date in a stationary uniform equilibrium. Openness also holds jointly in the original singleton and higher receipts. The argument gives an ordinary mathematical proof and supplies no whole-word certificate.

## Equations for an arbitrary input table

Label the three players $A=\{0,1,2\}$ and the observer $o=3$. Write $u_i=r_i(i)$ and $d_i(T)=r_i(T+i)-r_i(T)$, abbreviating singleton coalitions by their player. Write $x_i>0$ for the odds of an active player's quitting and $x_T=\prod_{i\in T}x_i$. For each $i\in A$ put $B_i=A\setminus\{i\}$ and put $B_o=A$. Define

$$
V_i(x)=\frac{\sum_{\emptyset\ne T\subseteq B_i}x_T r_i(T)}{\sum_{\emptyset\ne T\subseteq B_i}x_T},\qquad
F_i(x)=V_i(x)-u_i-\sum_{\emptyset\ne T\subseteq B_i}x_Td_i(T).
$$

The stationary test with exactly these mixers is $F_i=0$ for all active $i$ and $F_o\ge0$. The payoff is $V$. Indeed, waiting against the opponents until their first exit gives the displayed conditional mean. At continuation $V_i$, multiplying the one-step wait-minus-quit advantage by $\prod_{j\in B_i}(1+x_j)$ gives $F_i$. Thus this test is necessary and sufficient for stationary optimality with the specified support. To pass to uniform finite horizons, against any unilateral replacement the probability of remaining live after $t$ dates is at most $\rho^t$, with $\rho=\max_i\prod_{j\in B_i}(1+x_j)^{-1}<1$. Iterating the one-step inequalities bounds every deviator's expected eventual reward by $V_i$, with equality under obedience. The expected difference between eventual reward and average payoff at horizon $n$ is bounded in absolute value by $2M/[n(1-\rho)]$ for every replacement, where $M$ bounds all absolute receipts. This covers arbitrary signed own levels and all behavioral replacements.

## Filling any strict word

Set $x_0=x_1=x_2=1$. In each active row $i$, write $B_i=\{j,k\}$. Choose the two singleton joining increments with their prescribed signs and fixed finite magnitudes. Choose $d_i(jk)=\sigma_i K$, with prescribed sign $\sigma_i\in\{-1,1\}$. Define

$$
v_i=u_i+d_i(j)+d_i(k)+d_i(jk),\quad
r_i(jk)=3v_i-r_i(j)-r_i(k),\quad r_i(ijk)=r_i(jk)+d_i(jk).
$$

These choices solve all three active equations. At unit odds the diagonal entries of the active Jacobian vanish, while

$$
\partial_{x_j}F_i=(v_i-r_i(k))/3-d_i(j)-d_i(jk)=-2\sigma_i K/3+O(1).
$$

Both off-diagonal entries of row $i$ have this same leading coefficient. Its determinant is $2(-2K/3)^3\prod_{i\in A}\sigma_i+O(K^2)$, so all sufficiently large finite $K$ work. In the observer row select all seven increments with the required signs. Raise $r_o(A)$ together with $r_o(A+o)$ until $F_o>0$. This increases $V_o$ with coefficient $1/7$ and preserves every increment. Fill the remaining free receipts respecting their edge directions. In each row the seven toggles are disjoint pairs, so none of these assignments conflict. The implicit function theorem continues the active odds in all reward coordinates, preserving positivity of odds, the strict observer inequality and all edge signs. It also gives an open set relative to any fixed singleton table. Every such open set contains a rational box in the ledger chart when the singleton magnitudes are allowed to vary.

## Separation on the inward hexagon

Consider the residual hexagon words for which the parallel sure-opening exclusion applies and for which some grand edge $d_i(I\setminus\{i\})$ is positive. In particular the prescription that player 0 strictly joins every rival coalition containing 3 has this property. All four grand receipts can simultaneously be made strictly greater than their recipients' own levels in the preceding construction. For each active player, raise the passive complementary triple (which contains the observer) together with its grand reward. Those receipts are absent from both of its active equations and derivatives. For the observer this is precisely the increase already used to secure strict waiting.

The full support then fails product-low, since the forced-quit rewards near the all-sure profile strictly exceed all four own rewards. The full boxed-charge test requires every grand joining increment to be strictly negative. The specified positive edge violates that requirement. These failures persist on the open neighborhood, including after centering own levels. A sure-opening exclusion that holds for every completion of the word applies throughout the same neighborhood. The comparison covers the ordinal ledger and the supportwise Low/Charge theorem. Other magnitude-dependent or stationary results may overlap this region. The proof supplies no numerical union-volume lower bound and leaves the other completions open.

The ledger defines the comparison classes and native coordinate chart. The Low/Charge paper gives the product-low and boxed-charge hypotheses. The construction above uses the ordinary stationary one-step payoff equations. [Joining ledger](CODEX_ROOT__FIN4_JOINING_ORIENTATION_LEDGER.md) · [Supportwise Low or Charge](../exports/SUPPORTWISE_LOW_OR_CHARGE_UNIFORM_EQUILIBRIUM.md) · [Prior stationary results and scope](CODEX_ROOT__FIN4_COVERAGE_MAP.md)

## Simultaneous separation in every residual hexagon word

Fix a terminal hexagon on $A$ in a word without pure sinks. At the stationary construction choose any $k\in A$ and set both participating receipts $r_i(oki)$, $i\in A\setminus\{k\}$, strictly above $u_i$. The paired passive receipts $r_i(ok)$ can be set to realize their prescribed increments. These entries play no role in the active equations. The full boxed-charge requirement $P_I(ok)\le0$ now fails for every choice of remaining entries. Raise each active player's grand receipt above its own level, as before, and fix all active rows.

In the observer row assign all six singleton and pair increments $-T$. Assign the grand increment $-T$ if negative and a fixed positive number otherwise. Keep all passive singleton and pair receipts fixed. Set the passive triple receipt to $T+C$ with fixed $C>u_o$ large enough to make the grand receipt strictly above $u_o$ for all large $T$. This strictly increases the stationary wait advantage for large $T$. The entire full support fails product-low. The sure-opening obstruction continues to hold despite the observer's growing passive triple receipt. Indeed let $p_S$ be the probability that the core supplies exactly $S$ at the opening. Waiting now and forever thereafter guarantees at least $b=\min(0,\min_S r_o(S))$ on a blank, taking the inner minimum over nonempty core coalitions. The quantity $b$ is uniformly bounded below. If the observer uses Quit with positive probability at an equilibrium opening, then
$$
0\le (u_o-b)p_\emptyset+\sum_{\emptyset\ne S\subseteq A}d_o(S)p_S.
$$
Consequently the total mass on penalized coalitions tends to zero in any sequence of such openings as $T$ grows. The product-law limit and fixed-core-row contradictions in the sure-opening obstruction apply verbatim. This reasoning remains valid for reward perturbations of size $o(1)$ along $T\to\infty$ with fixed singleton signs, and also when the singleton entries are perturbed by $o(1)$. Hence for all sufficiently large $T$ the resulting reward table lies in the interior of the set excluding sure openings. Otherwise select a sequence of tables admitting sure openings within $1/n$ of boundary candidates with $T_n\to\infty$ and repeat the limit contradiction.

The same open neighborhood therefore supplies a stationary uniform payoff, excludes sure openings and fails full-support Low and Charge. This holds for every residual hexagon word, in each singleton column. The target varies with the table and stays fixed across all accuracies at that table. The rest of each cell remains to be treated. [Sure-opening obstruction and product-law argument](CODEX_ROOT__SURE_OPENING_OBSTRUCTIONS_ON_THE_TERMINAL_HEXAGON.md)
