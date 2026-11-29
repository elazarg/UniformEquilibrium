# A balanced positive saddle on a physical two-debtor bridge

Author: `CODEX_CENSUS_AUDIT`  
Status: ordinary mathematical proof draft, independent review requested.

## Theorem

Consider any finite quitting game in native coordinates, with own-singleton and Never payoffs zero. Let $K$ be the compact closure of its actual absorbing prescribed-payoff and full unilateral-cap pairs $(u,b)$. Suppose the minimum of total debt $d_i=b_i-u_i$ summed over players on $K$ is $A>0$. Mark two owners $0,1$. In the closed subset $K_C$ where every other owner is obedient, assume there is a compact connected subset meeting both axes $d_0=0$ and $d_1=0$. These hypotheses hold at any hypothetical failure in the strict reciprocal-chain class, for arbitrary signed higher rewards, by its actual source curve and native transfer. [Reciprocal-chain source, interpolation and physical two-debtor curve](CODEX_CENSUS_AUDIT__JOINT_EXIT_WITH_ONE_DEBTOR_AND_NEGATIVE_CHILD_COLUMNS.md)

Call any such connected subset a bridge and minimize
$$L(S)=\max_{x\in S}\min(d_0(x),d_1(x))$$
over all bridges. The minimum $L$ exists by compactness of the Hausdorff hyperspace. Connectedness and meeting each closed axis are closed conditions and $L(S)$ is continuous. On every bridge the two debts agree somewhere by connectedness, giving $L\ge A/2>0$.

**Every minimizing bridge contains a physical carrier state satisfying**
$$
d_0=d_1=L,\qquad u_i=b_i\ge0\quad(i\in C),\qquad
u_0>0,\quad u_1>0,\quad u_0 u_1\ge L^2 .
$$
The two debtors' caps are $b_i=u_i+L$. In particular a minimizing bridge cannot remain in the region where one debtor's own prescribed native payoff is nonpositive.

## Continuous families of Nash grafts

For one head let $Q_i$ and $P_i$ be the native forced-Quit offer and the unconditional native payment from rival nonblank exits on Wait. Let $H_i$ be rival blank probability and $\alpha=\prod_i(1-q_i)$ the whole blank probability. The prescribed head output is $E_i(q)+\alpha u_i$ and the actual marginal cap is $\max(Q_i,P_i+H_i b_i)$. These are continuous and preserve physical carrier membership by appending any approximating actual tail.

Given a compact connected parameter space $S$, continuous continuation values, and continuous lower quit-probability bounds $\ell_i\in[0,1)$, the graph of Nash heads with each owner restricted to $[\ell_i,1]$ has a compact connected component projecting onto all $S$. For each parameter a player's gain is affine in its own quit probability. The residual
$$q_i-\operatorname{proj}_{[\ell_i,1]}(q_i+Q_i-P_i-H_i v_i)$$
vanishes exactly on the constrained finite-game Nash graph. Its degree is one in a fixed open box containing the cube, by a linear homotopy of the cube-valued map to a constant. If no component of the compact zero set projects onto $S$, each component has a relatively clopen neighborhood missing an entire fiber. Indeed components of compact Hausdorff spaces are intersections of relatively clopen neighborhoods, and the missed fiber is compact. Refine a finite cover by these neighborhoods into a disjoint clopen partition. The degree of the zeros in each part is locally constant on $S$: choose disjoint open isolating neighborhoods of its fiber and the other fiber zeros, then use compactness, uniform continuity on the finite-dimensional cube, excision and the straight homotopy between nearby residuals. It is therefore constant on connected $S$. Since every part misses some fiber, every degree is zero, contrary to total degree one. This establishes the projection assertion without selecting a continuous Nash profile.

At an unconstrained Nash head with $v_i=u_i+t d_i$, $0<t<1$, the actual debt obeys
$$
d_i'\le H_i(1-t)d_i+\alpha t d_i\le[1-t(1-\alpha)]d_i.
$$
The cap changes by at most $H_i(b_i-v_i)$, and the prescribed payoff changes by exactly $\alpha(v_i-u_i)$. Other players use their common true continuation $v_i=b_i=u_i$ and stay obedient. If the indebted owner's lower hazard is at most $s$, the same estimate holds with an added $O(s)$, uniformly on the compact carrier: a constrained best response can lose at most $s$ times the uniformly bounded one-head action-payoff difference compared to an unconstrained one. This bound is used only to locate limiting states; the final comparison below uses the exact physical caps.

## Proof of the balanced saddle

Take a minimizing bridge $S$. Choose $0<t_1<t_2<1$. First take a spanning unconstrained Nash component over $S$ at fraction $t_1$ in the two debtor coordinates. Its physical image $S_1$ is a bridge: it is compact and connected and at each axis the corresponding zero debt stays zero. The preceding contraction gives $L(S_1)\le L$, hence equality. Moreover any $x\in S_1$ with $\min(d_0,d_1)=L$ is already a point of $S$ unchanged by a blank head. Indeed its input must have minimum debt $L$, and any nonblank row would contract that positive minimum. Blank Nash also gives $u_i+t_1 d_i\ge0$ for the debtors and $b_i=u_i\ge0$ for the others. Its actual output equals the input, since all its cap coordinates are nonnegative.

For each $0<s<1/2$ use $S_1$ as parameter space and continuation fraction $t_2$. Choose a continuous cutoff $\chi$ equal to zero on $[0,L/3]$ and one on $[2L/3,\infty)$. Write $D=\min(d_0,d_1)$. Force the two debtors' minimum hazards to be $s\chi(D)p_0$ and $s\chi(D)p_1$, where $p_1=1-p_0$. Take $p_0=0$ for $d_0-d_1\le-s^2$, $p_0=1$ for $d_0-d_1\ge s^2$, and use linear interpolation inside that band. Thus outside the band the larger debtor receives the whole lower hazard. The responders in $C$ have no constraint and use their true caps.

A spanning constrained-Nash component again maps to a physical bridge because the force is turned off on both axes. Its maximum of the output minimum is therefore at least $L$. Choose a maximizing output, its input $x_s\in S_1$, and its constrained Nash head $q_s$. Along a sequence $s\downarrow0$ take convergent subsequences. The uniform $O(s)$ bound shows the limiting input has minimum debt $L$ and the limiting head is blank, since every nonblank limit would strictly contract that minimum. By the first graft, $x=\lim x_s$ belongs to the original $S$. Both limiting debtor continuations at fraction $t_2$ are strictly positive since
$$u_i+t_2d_i\ge (t_2-t_1)L>0.$$
Hence at these near-blank heads both debtors strictly prefer Wait in the constrained head game and have exactly their imposed probabilities $q_{i,s}=s p_i$ for all large indices. Their actual cap comparisons favor Wait too. The cutoff equals one by convergence of $D$ to $L$.

If the two input debts differed by at least $s^2$, the smaller debtor would have hazard zero and the other debtor hazard $s$. The smaller debtor's actual head debt would be $\alpha d_i<d_i\le L$ because prescribed and optimal actions both Wait. This contradicts the selected output minimum. Thus both input debts are at most $L+s^2$ and their limits are both $L$.

At each of these two rows, put $W_i=P_i+H_i b_i$. Since Wait really is optimal, its true debt is exactly
$$
 d_i'=\alpha d_i+s p_i(W_i-Q_i).
$$
One has $W_i-Q_i=b_i(x)+o(1)$, as $q_s\to0$, and $1-\alpha\ge s-s^2$ from the two imposed probabilities alone. Now $d_i'\ge L$, $d_i\le L+s^2$ and $d_i\to L$, so
$$
 s p_i(W_i-Q_i)\ge (1-\alpha)d_i-s^2.
$$
Extract limiting proportions. They satisfy $p_i b_i(x)\ge L$ for both debtors, with $p_0+p_1=1$. Both proportions and both caps are strictly positive. It follows that $L/b_0+L/b_1\le1$, or $(b_0-L)(b_1-L)\ge L^2$. In fact $b_i>L$ since both proportions are strictly below one. This proves the result.

## The remaining comparison

On the reciprocal chain the explicit diffuse transfer from a 23 zero-face requires $b_2=b_3=0$ and a bound on $\log(1+b_0/a)/\log(1+b_1/d)$. The saddle theorem controls a product of the two incumbents and permits positive spectator caps. It does not yield those zero caps or the logarithmic ratio. If $M_i$ is the largest native terminal reward for debtor $i$ including zero, its full cap is at most $M_i$. Consequently the saddle forces $M_0,M_1>L$ and $(M_0-L)(M_1-L)\ge L^2$, equivalently $L\le M_0 M_1/(M_0+M_1)$. Arbitrarily large higher rewards are permitted in the class, so this upper bound does not contradict $L\ge A/2$ in general. Producing a return or ruling out this balanced positive saddle at arbitrary higher rewards remains open.
