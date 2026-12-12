# Review of the cycle-to-regret estimate

**Pass** for the [square-root argument](../notes/ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE.md)
through both the multiple-owner and single-owner cases. Ordinary review only.
The question is whether an arbitrary cycle of ratio R implies the true
terminal exploitability infimum satisfies $\eta^2\le(5\eta+4M)R$
under normality.

1. Rotation after a maximum gives all prefix inequalities including
   repetitions. Corrections have no physical tests, so a correction
   interposed before a stage only increases C and leaves Z unchanged.
2. For (1) the difference between the annotated and actual one-stage
   prescribed values using their respective children is bounded by
   $g_t C_{t+1}$. Dropping all rivals except i in j's forced offer
   costs at most $2M Z_{ti}$. Comparing actual prescription to i's
   singleton costs the same again. The isolated-owner prescription
   uses normality on its refusal branch, with outsiders reaching
   that branch with negligible probability. The zero-hazard case
   uses a limit of positive hazards.
3. In the repeated profile the error of a common residual is multiplied
   by the difference of two reaches, bounded by rival survival. The
   unilateral excess residual is paid at most once with that same
   weight. Thus the single D bound suffices. The separate telescoping
   after weighting (1) uses $q_{t-1,i}$, whose unweighted sum would
   not give the same cancellation against the prescribed survival.
4. The last algebra indeed gives $(\eta-R)D_i\le4R(\eta+M)$
   for maximizing i. With only one active identity periodic C itself
   telescopes, without dividing by zero rival absorption.

One strengthening for fixed tables is available. Define the least
nonnegative upper bound on outsiders' gains after optimizing the solo
identity and its hazard,
$$
 k=\min_{i,0\le h\le1}\max\big(0,\max_{j\ne i}
 [s_j+h(r_j(ij)-s_j)-r_j(i)]\big).
$$
If k vanishes normality already gives UE by the solo argument.
Otherwise the direct outsider comparison in (1) bounds k by its
right side, before implementing any strategy. Substitute k for the
left side there and in (3). With at least two movers and $R\le k/2$
this gives $D_i\le8R(1+M/k)$ for **every** i at the chosen rotation.
With one mover the same summation gives $k\le R$, excluding that case.
This yields a linear bound on an actual profile away from the zero
solo margin. It leaves uniformity as the table varies a separate issue.
