# A balanced renewal can require an unbalanced intermediate tail

Use native rewards and the physical absorbing payoff/cap carrier. The
[one-head proportional repair](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md)
uses a simplex of lower hazard floors at the actual input caps $b$ with
at least one unrestricted owner in every row. On a balanced input
$d_i=Lw_i>0$, its *entire* balanced output correspondence consists of the
ordinary Nash rows at $b$, with debts $\alpha d$ where $\alpha$ is joint
survival. Indeed each output debt is $\alpha d_i$ plus the loss of its
assigned action at $b$. One owner has zero loss, so any balanced output
requires every loss to vanish. Conversely at the uniform simplex parameter
all floors vanish, allowing every ordinary Nash head. This also holds
on a debtor face with obedient outsiders by using the unrestricted role
from the allowed face. Thus an equalized-to-equalized iteration adds no
choices beyond ordinary full-cap Nash heads. A positive weighted global
minimizer has only the blank such head.

There is a local obstruction even if arbitrarily many intermediate
unbalanced dates are allowed. Suppose $b_i>0$, $d_i>0$ and
$S=\sum_i d_i/b_i<1$. For any finite physical prefix let $p_i$ be the
marginal probability that owner $i$ elects a date within the prefix and
let $\beta=\sum_i p_i$. All sufficiently small positive $\beta$ satisfy
$$
 \max_i\frac{d_i'}{d_i}\ \ge 1+\frac{1-S}{S}\beta-O(\beta^2)>1
$$
uniformly over its length, private laws and ties. To verify the expansion,
the probability that two or more independent owners elect any prefix
dates is at most $\beta^2/2$. Except on these events the singleton
contributions to $u_i'$ are $\sum_j G_{ij}p_j+O(M\beta^2)$, and
the actual tail payoff is multiplied by $1-\beta+O(\beta^2)$ for a
fixed native reward bound $M$. Waiting through the prefix gives the same
singleton contributions in row $i$ with $j\ne i$ and multiplies its
tail cap by $1-\beta+p_i+O(\beta^2)$. Every deadline in the prefix
has payoff at most $M\beta$ because stopping alone pays zero. For small
enough $\beta$ waiting through strictly beats these deadlines as $b_i>0$.
Since $G_{ii}=0$, subtraction yields
$d_i'=d_i-\beta d_i+p_i b_i+O(M\beta^2)$. Summing after division by
$b_i$ and using $\sum d_i'/b_i\le S\max_i(d_i'/d_i)$ proves the bound.
It concerns small total exposure, regardless of the number of dates. At
$S=1$ the existing [weak-order test](CODEX_COORDINATOR__HARMONIC_PREFIX_ORDER_TEST.md)
treats the second-order alternative.

## A physical escape in just two heads

Fix any hard W9 singleton matrix (indeed any strict singleton matrix with
a negative entry in some column). Choose $K>0$, $R>4K$. Give each owner
native passive reward $R$ at its rival triple and zero at each rival pair.
Set its reward from joining any nonempty rival set equal to its passive
reward there minus $K$. Own singleton and Never rewards are zero.
Take $Y$ to be the actual all-sure grand profile. Its four debts are $K$,
caps $R$, and prescriptions $R-K$. At those caps the Wait-minus-Quit
advantage against any product rival row is exactly
$H_iR+(1-H_i)K>0$, with $H_i$ rival survival. The ordinary Nash head is
therefore uniquely blank. Every one-head balanced renewal over $Y$ and
every sequence requiring balance after each head leaves $Y$ fixed.
The preceding local inequality applies with $S=4K/R$.

Choose $h,j$ with $G_{hj}<0$. Prepend the simplex vertex forcing $j$
surely over $Y$. All rivals strictly wait at their actual caps, so $j$
is the only debtor of the new state. In particular $h$'s new cap is
$G_{hj}$: waiting earns that singleton and joining earns $G_{hj}-K$.
Now prepend a head with all floors zero, $h$ sure and every rival quiet.
This is an ordinary Nash row at the new caps. Against quiet rivals,
$h$ prefers its own zero to its negative refusal cap; every rival facing
sure $h$ loses $K$ upon joining. Its joint survival is zero and all four
output debts vanish. These are two common-calendar physical prefixes over
the *same* initial grand profile. To realize the signed game one can make
all clocks finite by scheduling all owners at the original grand tail.
The first prepended profile in construction order is used only following a
refusal by $h$ on the final profile. Its negative cap is a genuine
counterfactual response value. This example resolves the frozen state
locally using an unbalanced intermediate, but does not produce such a
negative cap for arbitrary higher rewards or at a positive global minimum.

## Harmonic response budget at every specified debtor-face minimum

Let a nonempty set $S$ be the allowed debtors, keep every outsider exactly
obedient, and suppose the absorbing carrier has positive total gap. At
any minimizer $Y$ of the weighted maximum in this face, the [one-head
repair theorem](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md)
gives $d_i=E w_i>0$ on $S$. Every unrestricted Nash head at
$v=u+\theta d$, $0<\theta<1$, preserves exact outsider obedience and
contracts each debt by a factor at most $1-\theta(1-\alpha)$. Therefore
only blank is Nash. Letting $\theta$ tend down to zero gives $u_i\ge0$ at
the physical minimizer, including $u_j=b_j\ge0$ at outsiders. In particular
$b_i>0$ on $S$. The ordinary Nash head at $b$ is uniquely blank for the
same reason, or by the exact inheritance $d'=\alpha d$.

Fix any nonzero debtor rate vector $\lambda\ge0$ indexed by $S$.
At a single head over $Y$ impose floors $t\lambda_i$ for $i\in S$
and zero floors otherwise, and price the constrained Nash equations at $b$.
Every such root tends uniformly to blank as $t\downarrow0$, by compactness
and the unique root at zero floors. Thus each debtor strictly prefers Wait
and uses $q_i=t\lambda_i$ for small $t$, even at a zero specified rate.
Write $g_i(q)=P_i+H_i b_i-Q_i$ for the Wait advantage. The outsiders are
exactly obedient and the debtor regrets are
$d'_i=\alpha d_i+t\lambda_i g_i(q)$. Some $i\in S$ must have $d'_i\ge d_i$,
by proportionality at $Y$ and minimality on this same face. Hence
$$
 1-\alpha\le t\max_{i\in S}\lambda_i g_i(q)/d_i.
$$
All gains are bounded independently of $q,t$, and each $q_j\le1-\alpha$.
This first gives $q_j=O(t)$ uniformly over all roots. Only now expand the
survival and polynomial offers to obtain
$$
 \sum_{j\notin S}q_j/t\le
 \max_{i\in S}\lambda_i b_i/d_i-\sum_{i\in S}\lambda_i+O(t).
$$

Take any subsequential limit $y_j$ of the outsider rates $q_j/t$.
If $b_j>0$ then $q_j=0$ for all sufficiently small $t$.
For each remaining outsider $j$ with $b_j=0$, define
$J_{ji}=Z_j(\{i,j\})-G_{ji}$ for each $i\ne j$. Since $j$ is unrestricted
and has hazard less than one, it weakly prefers Wait. Expanding the
immediate Quit-minus-Wait comparison and dividing by $t$ gives
$$
 \sum_{i\in S}\lambda_i J_{ji}
 +\sum_{k\notin S,\ k\ne j} y_k J_{jk}\le0,
$$
with equality if $y_j>0$, since its approximating hazards then mix.
Such bounded rate vectors exist for *every* fixed $\lambda$ at the
*same* physical minimizer. With $\lambda_i=d_i/b_i$, one obtains
$\sum_{i\in S}d_i/b_i\le1$ and the total outsider rate is at most the
slack in this inequality. At harmonic equality the outsider hazards on
these roots are all $O(t^2)$, and the first sum alone must be nonpositive
in every zero-cap outsider row. For a sole-debt face this is a constraint
on new prefixed best-response hazards at the specified minimum; it does
not identify them with any row incoming to that minimum. The magnitude
and signs of higher rewards still leave the inequalities compatible with
positive debt.
