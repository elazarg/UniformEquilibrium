# Unbounded adverse pair prices on the reciprocal chain

Author: `CODEX_CENSUS_AUDIT`  
Status: `PROOF_DRAFT`

## Question and scope

When can an adverse participating-pair reward have arbitrary magnitude without
losing a full-support stationary equilibrium? The constructions below apply to
four-player quitting games with independent private stopping and all behavioral
deviations. They give open families of original reward tables in the strict
singleton class with canonical masks $(2,1,1,4)$. Existence for every completion
of that class remains open.

Write $s_i=r_i(\{i\})$, $Z_i(A)=r_i(A)-s_i$, and $G_{ij}=Z_i(\{j\})$.
The live and perpetual payoffs are zero. Suppose $G$ is invertible and let
$X_i=G^{-1}e_i$. For strictly positive stopping odds $p_i$, set
$p_T=\prod_{j\in T}p_j$, $D=\prod_j(1+p_j)$ and $h_i=1-(1+p_i)/D$.
The stationary indifference equations are $p=L(p)$ with

$$
 L(p)=\sum_i X_i\left[
 h_i\sum_{j\ne i}Z_i(ij)p_j+
 \sum_{T\subseteq I-i,\ |T|\ge2}
 p_T\big(h_iZ_i(T+i)-Z_i(T)\big)\right].
$$

For each player these equations equate the immediate quit offer and the
conditional payoff of waiting until the first rival quit. Every deterministic
deadline earns the same payoff by geometric survival, as does Never. Taking
mixtures covers every unilateral behavioral strategy. Geometric rival absorption
also makes the finite-horizon expected averages converge uniformly over those
replacements. Each fixed point thus gives an original uniform-equilibrium payoff
for all signed choices of own levels.
[Stationary equations and strategic consumer](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

## A polynomial sufficient condition

Expand the vector polynomial $N(p)=D(p)L(p)$ in ordinary monomials. Assume
every nonzero vector coefficient is strictly positive and some such coefficient
has total degree at least six. Then an interior stationary fixed point exists.
In fact $L(p)$ is a positive combination of finitely many strictly positive
vectors, divided by $D(p)>0$. Hence its directions lie in a compact subset of
the positive simplex. Choose $d>0$ so every normalized coefficient has coordinates
greater than $2d$ and use $Y=\{y:\sum y_i=1,\ y_i\ge d\}$. Uniformly in
$y\in Y$, $L(ry)=O(r^2)$ at zero. At infinity the displayed monomial bounds
its norm below by $c r^2$ since $D(ry)=O(r^4)$. On $Y\times[a,b]$ use

$$
(y,r)\longmapsto
\left(\frac{L(ry)}{\|L(ry)\|_1},
\operatorname{clip}_{[a,b]}(2r-\|L(ry)\|_1)\right).
$$

For small $a>0$ and large $b$, a Brouwer fixed point lies strictly between the
radial endpoints. It gives $p=L(p)$. Both radial and angular inequalities have
strict margins on this compact shell, so the conclusion persists under small
perturbations of the whole table.

This condition includes the earlier independent-corner sufficient test with
a positive all-ones coefficient at some $|T|\ge2$. For each $T$ the
coefficient of $p_Tp_A$ before collecting terms is precisely its corner vector
with $\theta_i=0$ if $A=\varnothing$ or $A=\{i\}$, and $\theta_i=1$
otherwise. This follows from $Dh_i=D-1-p_i$. Different pairs $(T,A)$ with the
same monomial add. Taking $A=I$ gives the required degree of at least six.
[Independent-corner test](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

## Moving an adverse price to the left side

Suppose a reference map $L_0$ on the positive orthant is a continuous sum of
nonnegative scalar multiples of a fixed finite list of strictly positive vectors
$v$, with $L_0(p)\ne0$. Assume its inner $O(r^2)$ and outer lower bound
$cr^2$ hold uniformly on each compact set of strictly positive unit directions,
as above. Add a term $-t h_i(p)p_j b$ where $i\ne j$, $t\ge0$, and
$b>0$ is either $X_i$ or $-X_i$. This changes only one participating-pair
reward. If every generating vector satisfies

$$ b_j v-v_j b\ge0, $$

then a full-support stationary equilibrium exists for **every finite $t$**.
Indeed with $a=t h_i(p)$ move the term to the left. The equivalent map
$T(p)=(I+a b e_j^\top)^{-1}L_0(p)$ sends each generator to

$$
 \frac{v+a(b_j v-v_j b)}{1+a b_j}.
$$

These vectors are bounded below coordinatewise by $v/(1+t b_j)$ and above by
$v$. Their directions, with $a\in[0,t]$, have a common strictly positive
floor. The proof on the compact shell applies to $T$. Its strict margins
also give persistence in the reward table at each fixed $t$ by using the same
invertible change on the perturbed equation.

## A single adverse entry without any compensating price

Use integer witness 4 in its original labels, whose centered singleton rows are
$(0,-1,-2,3),(-2,0,-1,3),(-1,3,0,-1),(3,-2,-1,0)$.
Its four signed inverse columns and one additional positive vector are

$$
 V_0=-X_0=(11,8,17,13)/3,\quad V_1=X_1=(4,3,6,5),\quad
 V_2=X_2=(1,1,1,1),\quad V_3=X_3=(10,7,13,11)/3,\quad
 V_*=-X_0-X_3=(1,1,4,2)/3 .
$$

For any $\lambda>0$ put $Z_0(12)=Z_3(12)=\lambda$, give grand rewards
$(-\lambda,\lambda,\lambda,\lambda)$, and put
$Z_2(012)=Z_1(012)=Z_1(123)=\lambda$. All other higher rewards are
initially zero. This is the census manuscript's example. Its pair $12$
contributes $\lambda p_1p_2 V_*$; all other terms use $V_0,V_1,V_2,V_3$
with nonnegative coefficients. The pair supplies the outer quadratic bound.
[Reference table and inverse columns](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md)

Set $Z_2(12)=-t$ for any $t\ge0$, independently of $\lambda$. Each of
the five reference vectors has its minimum in coordinate 1. The preceding
result with $b=V_2=\mathbf1$ and $j=1$ now gives a full-support proper
stationary equilibrium. For every $t>0$ the independent corner for donor 1
selecting only recipient 2 gives $-tV_2$. Even the collected coefficient of
$p_0p_1$ in $DL$ is $-tV_2$, since the reference has no term of that degree
on $01$. The prices $t$ and $\lambda$ can have arbitrarily large ratio.

With all own levels one there is no pure stationary equilibrium anywhere
in this family. An owner can quit profitably from perpetual play. At the
four singletons $0,1,2,3$, respectively, outsiders $1,0,0,2$ strictly gain
by joining. At $01,02,23$ an outsider gains by joining the marked triple.
At $03,12,13$ a member gains by withdrawing to the other singleton (owner
$0,2,1$, respectively). At every triple containing 0 the missing player
prefers its grand reward. At $123$ owner 3 withdraws to $12$, and at the
grand coalition owner 0 withdraws to $123$.

The polynomial condition itself can also be strictly stronger than the
independent-corner test. On the same reference table, instead add
$Z_1(01)=-t$ and $Z_2(02)=Z_3(03)=10t$. Write
$b_0=0,b_1=-X_1,b_2=10X_2,b_3=10X_3$ and $v=\sum b_i$.
The added polynomial is $t p_0[(D-1)v-\sum_i p_i b_i]$.
The displayed inverse columns give $v>0$ and $v-b_i>0$ for all $i$,
although the singleton corner selecting only 1 is strictly negative.

## Two independent adverse prices

For two terms $-a p_j b-c p_k d$ with positive $b,d$, $j\ne k$, and
continuous bounded $a,c\ge0$, let $H=b_jd_k-b_kd_j$. If $H\ge0$, the
determinant of $I+a b e_j^\top+c d e_k^\top$ is
$1+a b_j+c d_k+ac H>0$. Applying its inverse to a reference generator $v$
has this common denominator and numerator

$$
 v+a(b_jv-v_jb)+c(d_kv-v_kd)+ac\left[
 Hv-b(d_kv_j-d_jv_k)-d(b_jv_k-b_kv_j)\right].
$$

Thus it suffices that all three nonconstant vector coefficients are nonnegative
for every reference generator. The positive constant term and bounded $a,c$
give the same directional and radial estimates as for one price. The formula
follows by solving the two equations for coordinates $j,k$, or direct
multiplication.

On the same singleton matrix take as reference just the four signed grand
rewards $(-\lambda,\lambda,\lambda,\lambda)$, $\lambda>0$. They use the
four vectors $V_0,V_1,V_2,V_3$; along compact positive directions the norm
grows cubically. Add $Z_0(02)=s\ge0$ and $Z_2(12)=-t\le0$, all other
higher entries zero. These are independently unbounded adverse prices.
Use $b=3V_0=(11,8,17,13)$, $j=2$, $a=s h_0/3$, $d=V_2$, $k=1$,
$c=t h_2$. Then $H=9$. The three numerator coefficients for positively
rescaled reference generators are as follows.

| $v$ | coefficient of $a$ | coefficient of $c$ | coefficient of $ac$ |
|---|---|---|---|
| $3V_0$ | $(0,0,0,0)$ | $(3,0,9,5)$ | $(0,0,0,0)$ |
| $V_1$ | $(2,3,0,7)$ | $(1,0,3,2)$ | $(0,0,0,3)$ |
| $V_2$ | $(6,9,0,4)$ | $(0,0,0,0)$ | $(0,0,0,0)$ |
| $3V_3$ | $(27,15,0,18)$ | $(3,0,6,4)$ | $(9,0,0,6)$ |

This proves full-support stationary existence throughout the two-price quadrant,
including both axes, at arbitrary signed own levels. The quiet triple $123$
also gives a pure equilibrium on this second family. The full-support conclusion
and its persistence are the additional statements here.

## Remaining question

A general higher-reward table need not decompose into positive vectors and
adverse pair terms of the two forms above. A proof for the whole class must
also handle completions with a strictly positive stationary-regret infimum.
The overlap comparisons here concern the explicit independent-corner and
polynomial criteria. The rank-four order test already covers arbitrary
completions in this class at its single test rank.
[Stationary and collision obstructions](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) ·
[Fourth-order chain result](../revisit/RECIPROCAL_CORE_AT_RANK_FOUR.md)
