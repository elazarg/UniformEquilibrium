# Three responding clocks at arbitrary pair prices

Fix any four-player singleton table, with signed own levels, and name any player $h$. All twelve participating pair rewards, all four grand rewards and all four passive triple rewards can be prescribed arbitrarily. The remaining entries of $h$'s row are free as well. There are choices of the other eighteen entries such that, **after the three other recipients' full rows are fixed**, every possible choice of all fifteen rewards of $h$ gives an original uniform equilibrium. The three other owners use the same two-phase proper clocks throughout this entire family. Player $h$ chooses its deadline at the original prices. Each of date one, date two and Never can be its uniquely best choice. These are ordinary mathematical results without independent review. All higher rewards varying independently on a whole strict singleton class remain outside the construction.

## Preparing the three other rows

Use centered rewards $Z_i(T)=r_i(T)-r_i(i)$ on nonempty coalitions. Give the three fixed players odds one on phase $a$, and respective odds $2,3,4$ on phase $b$. Alternate these two vectors forever. The construction below works for any two strictly positive odds vectors such that all odds increase and each pair increases by different factors.

Fix a recipient $i\ne h$ and write $j,k$ for its two fixed rivals. In phase $t$ put
$$
 M_t=x_j^t x_k^t,\qquad D_t=(1+x_j^t)(1+x_k^t),\qquad
 L_t=Z_i(ij)x_j^t+Z_i(ik)x_k^t,\qquad
 G_t=Z_i(j)x_j^t+Z_i(k)x_k^t.
$$
While $h$ waits, the forced Quit offer is $V_t=(L_t+A M_t)/D_t$, where $A=Z_i(ijk)$. Set $C=Z_i(jk)$. To make waiting with child $V_{t'}$ equally good, where $t'$ is the other phase, require
$$
 M_t(A-C)-(M_{t'}/D_{t'})A=G_t-L_t+L_{t'}/D_{t'} .
$$
The determinant in $(A-C,A)$ is $M_b^2/D_b-M_a^2/D_a>0$, since $x^2/(1+x)$ strictly increases for $x>0$. This fixes the two entries and both $V_t$.

When $h$ quits, immediate absorption must give the same expected $V_t$ under either action of $i$. For waiting, solve
$$
 Z_i(hj)x_j^t+Z_i(hk)x_k^t=D_tV_t-Z_i(h)-M_t Z_i(hjk)
$$
at the two phases. For quitting, use the same two equations with $i$ added to every reward on both sides, keeping $V_t$ unchanged. Each system's determinant is $x_j^a x_k^b-x_j^b x_k^a\ne0$. In particular $Z_i(ih)$ and $Z_i(ihjk)$ retain their prescribed values in the quitting equations. The three passive pair entries and three participating triple entries assigned in this row are all distinct. The three recipients' systems use disjoint unknowns.

For any clock of $h$, conditional on the surviving physical history, both actions of $i$ give exactly $V_t$ with the indicated continuation. This follows by conditioning on $h$'s action and using independence. Even if $i$ replaces its entire strategy, the other two fixed rivals give geometric absorption with a shared two-date bound. Iterating shows that every such replacement has the same centered terminal payoff as the prescription. Finiteness after replacement also restores signed own levels by adding the corresponding row constants.

## Selecting the fourth player's original target

Against the three given calendars, let $v_a,v_b$ be $h$'s two conditional Never values and $Q_a,Q_b$ its forced Quit offers. Both are computed at the given original row. If $H_a,H_b\in(0,1)$ are the survival probabilities of the three fixed rivals, the advantage of a deadline in phase $t$ relative to Never is its reach probability times $Q_t-v_t$. Thus the maximum centered gain over Never is
$$
 \max\{0,\ Q_a-v_a,\ H_a(Q_b-v_b)\}.
$$
Every later occurrence multiplies the corresponding term by a further power of $H_aH_b$. Choose a maximizing action from Never, date one and date two. Any randomization over deadlines earns at most that maximum. This produces an exact terminal Nash equilibrium with initial centered payoffs $V_a$ in each fixed row and $v_a$ plus the maximum in the fourth row. The rivals of every unilateral replacement absorb geometrically, so the same profile and its fixed original target satisfy the uniform Cesàro comparisons. The terminal-to-uniform declaration inspected was `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_tendsto` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

Even holding $h$'s singleton table and participating pair prices fixed, all three strict choices can be realized. Use two passive pair entries of $h$ to set its unconditioned passive offers to zero at both phases. In odds numerators their coefficients at $a$ are one, and their coefficients at $b$ can be chosen distinct. Then $v_a=v_b=0$. Use two participating triple entries with distinct phase-$b$ pair products to prescribe $Q_a,Q_b$ independently. Pairs of quit offers $(1,-1),(-1,1),(-1,-1)$ produce respectively the strict optimum at date one, date two or Never. Thus the original row can genuinely change which physical target this construction selects.

## An open set in the three controlled rows, uniform over the entire fourth row

For a second construction retain the same prescribed singleton, participating pair, grand and passive triple data. Suppose for each $i\ne h$ that
$$
 2\kappa_i=[Z_i(I)-Z_i(I-i)]-[Z_i(ih)-Z_i(h)]\ne0.
$$
There is a choice of the same eighteen entries and a full-dimensional open neighborhood of the resulting three rows throughout which **every** fourth row has an exact original stationary equilibrium. Each controlled player mixes with hazard close to one half. The neighborhood in the controlled rows is independent of the unrestricted magnitude of $h$'s rewards. The three inequalities only exclude hyperplanes in the arbitrarily prescribed data.

Fix $i\ne h$. Set the other two controlled hazards $q_j=q_k=1/2$. Conditional on $h$ waiting, write $Q^0$ for $i$'s forced Quit offer, $P^0$ for the unconditioned passive receipt on a rival exit, and $H=(1-q_j)(1-q_k)$. Conditional on $h$ quitting write $Q^1,P^1$ for the offers of Quit and Wait. Choose a real $V=V_i$ of large modulus with the sign of $\kappa_i$. Set $Z_i(ijk)$ so $Q^0=V$ and $Z_i(jk)$ so $P^0=3V/4$ at the half hazards. The two free entries each have coefficient $1/4$. In each of the two bilinear functions $Q^1,P^1$, both diagonal endpoint values at $(0,0)$ and $(1,1)$ have already been prescribed. Set the two remaining vertex rewards equal and choose their common value to make the function equal $V$ at $(1/2,1/2)$. This assigns precisely the four remaining free entries of this recipient.

Now prescribe hazard $p\in[0,1]$ to $h$. With the other stationary rivals of $i$ proper, the stationary Quit advantage has the sign of
$$
 E_i=[1-(1-p)H]\big[(1-p)Q^0+pQ^1\big]-
          \big[(1-p)P^0+pP^1\big].
$$
Indeed the passive return from waiting forever divides the last bracket by the positive rival exit probability. At half hazards $E_i=0$ for every $p$.

For each of the two rival-coordinate derivatives at that point,
$$
 \partial Q^0=2V+O(1),\qquad \partial P^0=3V/2+O(1).
$$
For example the only entry in $Q^0$ that varies with $V$ is $Z_i(ijk)=4V+O(1)$, multiplying $q_jq_k$. In $Q^1,P^1$ the two middle vertex rewards are equal. Thus each derivative at the half hazards is half the difference of the two fixed diagonal endpoint values. In particular $\partial Q^1$ and $\partial P^1$ are bounded independently of $V$, with $\partial(Q^1-P^1)=\kappa_i$. Substituting $H=1/4$ and $\partial H=-1/2$ yields
$$
 \partial E_i=(1-p)[1-(1-p)/2]V +p\kappa_i + O(1-p).
$$
The implicit constant is independent of $V,p$. Choosing $|V|$ sufficiently large makes both off-diagonal derivatives strictly of sign $\kappa_i$, throughout $[0,1]$. The diagonal derivative in the three-respondent Jacobian is zero. Its determinant is the sum of two products, each of sign $\prod_{i\ne h}\kappa_i$, so the Jacobian is invertible uniformly over $p$.

For all sufficiently small perturbations of the three complete rows there is now a continuous solution $q_{-h}(p)$ of the three stationary contacts, uniformly close to the three half hazards. This is the implicit function theorem with compact parameter interval. Equivalently the base inverse Jacobians are continuous and uniformly bounded, so a common small ball at the half hazards admits the contraction obtained by multiplying the perturbed equations by the corresponding base inverse at $p$. The local solutions agree by uniqueness there. These three equations do not use any reward of $h$.

Finally compute $h$'s stationary Quit advantage $E_h(p)$ on these original responding hazards, with the same exit-normalized formula. It is continuous and every tester faces uniform geometric rival absorption. Choose $p=0$ if $E_h(0)\le0$, choose $p=1$ if $E_h(1)\ge0$, and otherwise take an interior zero by continuity. This supplies the required fourth comparison at its own original payoffs. Geometric absorption gives the original fixed uniform target exactly as above.

The open conclusion actually holds unless **all six** endpoint increments $Z_i(ih)-Z_i(h)$ and $Z_i(I)-Z_i(I-i)$ vanish for $i\ne h$. The following argument also allows opposite endpoint signs and vanishing increments in either of the other two rows.

Choose one common hazard $0<\alpha<1$ for the three responders. Write $d_0,d_1$ for the two fixed endpoint increments in a given row and set
$$
 R_i=-d_0(1-\alpha)/\alpha +d_1\alpha/(1-\alpha).
$$
Choose $\alpha$ so at least one $R_i$ is nonzero. This is possible since at least one of the three numerator polynomials is nonzero. Orient the three responders in a directed cycle, designating its outgoing edge in each row as the preferred derivative coordinate. Put $\epsilon_i=\operatorname{sgn}(R_i)$ when $R_i\ne0$ and $\epsilon_i=1$ otherwise. Take $V_i=\epsilon_i M$ with common large $M$. At $(\alpha,\alpha)$ calibrate $Q^0=V_i$, $P^0=(1-H)V_i$ and $Q^1=P^1=V_i$ as above. Keep the two middle vertex rewards equal in $Q^1$. In $P^1$ their sum is fixed by its value at $(\alpha,\alpha)$, but their difference is free.

When $p=1$, the two derivatives of $Q^1-P^1$ sum to $R_i$. Indeed this is the derivative along the diagonal of the quadratic with endpoint values $d_0,d_1$ and value zero at $\alpha$. The difference of the two partial derivatives of a bilinear function at a diagonal point equals the difference of its two middle vertex values. Choose the remaining freedom in $P^1$ so the two derivatives of $\epsilon_i(Q^1-P^1)$ in preferred and other order are $(a_i,b_i)=(|R_i|,0)$ if $R_i\ne0$, and $(1,-1)$ otherwise.

At the calibrated hazards the signed derivatives of $E_i$ in those two coordinates are respectively
$$
 (1-p)c_\alpha(p)M+p a_i+O(1-p),\qquad
 (1-p)c_\alpha(p)M+p b_i+O(1-p),\qquad
 c_\alpha(p)=(1-\alpha)[1+p/(2\alpha)].
$$
For the expansion, $\partial Q^0=V_i/\alpha+O(1)$ and $\partial P^0=(1-H)V_i/\alpha+O(1)$. The two equal-middle derivatives of $Q^1$ have coefficient $(1-2\alpha)/(2\alpha(1-\alpha))$ on $V_i$. The derivatives of $Q^1-P^1$ were fixed independently of $M$. Substitution into $E_i$, using $\partial H=-(1-\alpha)$, gives the displayed coefficients and errors uniform over $p,M$.

If the responder Jacobian could be singular for arbitrarily large $M$, pass along such a sequence and put $\tau=(1-p)c_\alpha(p)M$. When $\tau\to\infty$ all six signed derivatives are positive eventually. Otherwise pass to a finite limit $\tau\ge0$, so $p\to1$. The two signed derivatives in each row tend to $\tau+a_i$ and $\tau+b_i$. The first is positive and at least the absolute value of the second, strictly so in a row with $R_i\ne0$. The positive preferred-cycle product then strictly dominates the absolute value of the other cycle product. Both cases contradict singularity. The same uniform implicit function and fourth-player selection complete the proof. In the six-equality case the exact two-date construction still applies. It is the open-neighborhood conclusion above that uses the nonvanishing assumption.

Both constructions leave unrestricted intermediate values at every participating pair. The open construction calibrates the three recipients' passive pairs and participating triples, and the determinant argument gives no way to move those entries across the full original fiber.

## Recovering a reward row from finite rival clocks

Fix a recipient in a finite quitting game. Its original and transformed reward rows have identical strict singleton comparisons, including one positive comparison and one negative comparison. Center each row at its own singleton. Suppose that for every choice of independent rival clocks with bounded finite support, every exact optimal response on the transformed table is optimal on the original table against those same rivals. Then the two entire centered rows coincide. This applies separately to every row in each of the 21 remaining strict four-player classes. The proof uses only pure deadlines as tests. Every behavioral response is a mixture of their offers, and all rivals are finite, including after a replacement.

This ordinary-mathematical result has not received independent review. It tests a pointwise one-way transfer. A construction selecting one full equilibrium or changing opponents' clocks has weaker obligations.

### Measuring a positive continuation value

Fix a bounded finite schedule of the rivals, with optimal values $v,v'$ in the two rows. After centering, a date where the recipient quits alone pays zero. Add an empty first date, followed by a block of $L$ dates. With probability $p$ a single negative donor quits at a uniformly chosen date of this block, and otherwise uses its original schedule after the block. All other rivals use that schedule after the block. These remain independent finite clocks. Write $-b<0$ for this donor's singleton reward. Every pure deadline inside the initial block earns at most $O(1/L)$ in either table. Its early passive receipts are nonpositive, its own singleton is zero, and its tie probability is at most $1/L$. The initial empty date gives exactly zero. The maximal payoff from a deadline after the block is exactly $-pb+(1-p)v$, and respectively $-pb+(1-p)v'$.

If $v_+\ne v'_+$, choose $p\in(0,1)$ so the two late values have strictly opposite signs. For large $L$, all optimal deadlines are late on one table and early on the other. This contradicts the one-way inclusion in either ordering. Hence $v_+=v'_+$ for every bounded finite rival schedule.

Every continuation value $u$ between zero and the positive donor's singleton reward $a$ can be approximated simultaneously on both tables. Let that donor quit with probability $u/a$ uniformly in a long block, and otherwise place its deadline after a later negative donor. Include one empty date after the positive block. Then let the negative donor quit surely and uniformly in a new long block, with the remaining clocks later. Quitting on the empty date earns $u$. Any pure deadline has payoff at most $u+O(1/L)$, as tie probabilities with either active rival are at most $1/L$ and late receipts from the negative donor are nonpositive.

### Recovering both sides of each joining comparison

For a product row of rival hazards $q_j\in(0,1)$ let $H=\prod_j(1-q_j)$, let $P(q)$ denote the passive receipt weighted by probabilities of nonempty rival sets, and let $Q(q)$ denote the forced Quit offer. At continuation value $u$ the two offers are $P(q)+Hu$ and $Q(q)$. For any fixed $u\in(0,a)$, put that row directly before the preceding calibrating schedules. For $q$ sufficiently near zero, both tables strictly prefer waiting and have positive value. Their positive values agree on every finite approximation by the preceding argument. Passing to the limit gives $P(q)=P'(q)$ there. Polynomial identity gives equality on the whole cube. Evaluation at its vertices recovers each nonempty passive reward.

Write $x_j=q_j/(1-q_j)$ and
$$
D(x)=\frac{Q(q)-P(q)}H
 =\sum_{\varnothing\ne T\subseteq I-i}
    [Z_i(T+i)-Z_i(T)]\prod_{j\in T}x_j .
$$
Waiting strictly beats quitting when $u>D(x)$, and quitting strictly beats waiting when $u<D(x)$. If the transformed polynomial $D'$ takes a strictly positive value, the open set where $0<D'(x)<a$ is nonempty by continuity and $D'(0)=0$. At any point of this set, test continuation values just below and just above $D'(x)$. Any strict disagreement on the original table gives opposite first actions for sufficiently accurate finite approximations. Thus $D=D'$ on an open set and hence identically.

In the remaining case $D'\le0$ throughout the positive orthant. Testing all $u\in(0,a)$ shows $D\le0$ there as well. Both tables now admit the same negative continuation values. For $t\in(0,1)$ let just the negative donor quit at the first date with probability $t$, pass an empty date, and otherwise quit surely on the third date. Put the other rivals strictly later. At the third date waiting yields $-b$, and joining yields at most $-b$ by $D,D'\le0$ and continuity at the single-rival face. The empty date therefore has value zero and the first date has value $-tb$ on both tables. If $D'$ takes a negative value, use the nonempty open set $-b<D'(x)<0$ and test on both sides as before. If $D'$ vanishes identically, use the zero-valued empty date followed by the sure negative donor. Both first actions are then exactly optimal on the transformed row at every $q$. The inclusion forces equality of the two original offers too. Thus every joining increment and every participating reward is recovered in all cases.

The implication remains valid when only the strict singleton signs were initially fixed, up to a positive row scale and a row constant. First rescale to match a chosen negative singleton. Equality of positive caps and the diffuse sure-positive-donor test recover every positive singleton magnitude. Using this fixed positive schedule after each alternate negative donor's initial block then pins the negative donor's magnitude by the same switch threshold as the diffuse positive block tends to its singleton value. The preceding proof applies. Conversely, affine row changes with positive slope preserve all the comparisons here because every rival schedule absorbs under every replacement.

The unrestricted uniform target requires terminal equilibria for every positive error. Its declaration is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean check was run. The remaining question is whether a transformation can select particular joint equilibria whose rivals avoid the distinguishing calendars. The proof above imposes no incentives on the rival clocks.
