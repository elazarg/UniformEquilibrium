# Actual response caps and four quitting dates

Fix any four-player singleton comparison matrix, all four signed own singleton levels and all 28 gains from joining a nonempty rival coalition. Four stationary private calendars suffice to prescribe all sixteen of their unrestricted best-response caps independently by choosing the remaining sixteen rewards. On the same reward coordinates there is a unique completion that makes any prescribed cyclic order of the four calendars an exact equilibrium. Branching sequences can also be realized, with the compatibility condition below. The converse for a supplied reward table fails even when all periods are allowed. These are internal ordinary-mathematical results. No whole singleton sign class is closed.

## Four independent observations per recipient

Write $I=\{0,1,2,3\}$, $R_i=I\setminus\{i\}$, $s_i=r_i(\{i\})$ and $Z_i(S)=r_i(S)-s_i$ on nonempty exits. The own singleton in native units is zero, and $G_{ij}=Z_i(\{j\})$. For each nonempty $T\subseteq R_i$, let $D_i(T)=Z_i(T\cup\{i\})-Z_i(T)$. Set $D_i(\varnothing)=0$. Together with the singletons these 28 real increments leave four independent passive rewards per row, on the three rival pairs and the rival triple. Once the passive entries are given, the increments recover every participating entry.

For a totally mixed product row $q$, write $\pi_i(T)$ for the probability of exact rival set $T$, $H_i=\pi_i(\varnothing)$, and

$$
P_i=\sum_{T\ne\varnothing}\pi_i(T)Z_i(T),\qquad
K_i=\sum_T\pi_i(T)D_i(T),\qquad Q_i=P_i+K_i.
$$

Here $P_i$ is the one-date contribution from rival exits on waiting and $Q_i$ is the offer on quitting. Fix four proper rows $q^a$, $0\le a<4$. In each row put $x^a_j=(1-q^a_j)/q^a_j$. Require that for each $i$ the four three-vectors $x^a_{R_i}$ are affinely independent. One fixed choice, valid for every game, has $q^a_a=1/3$ and $q^a_j=1/2$ for $j\ne a$. Deleting coordinate $i$ then gives the all-ones three-vector at $a=i$ and its three translates by the coordinate unit vectors.

For each recipient $i$, four arbitrary prescribed numbers $P^a_i$ determine its passive rewards uniquely. Indeed, on dividing by the strictly positive probability $\pi^a_i(R_i)$, the equation is

$$
\frac{P^a_i}{\pi_i^a(R_i)}-
\sum_{j\in R_i}G_{ij}\prod_{k\in R_i\setminus\{j\}}x^a_k
= Z_i(R_i)+\sum_{j\in R_i}x^a_j Z_i(R_i\setminus\{j\}).
$$

The coefficient matrix is the affine evaluation matrix just assumed invertible. In the fixed example call the left side $L^a_i$. Then $Z_i(R_i\setminus\{j\})=L^j_i-L^i_i$ for $j\ne i$. Substitution in the $a=i$ equation gives the triple.

## Arbitrary actual caps at four stationary continuations

When opponents repeat row $q^a$, the pure offer on a deadline after $n$ waits is

$$
(1-H_i^n)\frac{P_i}{1-H_i}+H_i^n Q_i.
$$

Never attains $P_i/(1-H_i)$. The full cap is the maximum of this number and $Q_i$. All opponents' clocks are individually finite almost surely, including against the tested player's Never. Each signed row shift therefore adds $s_i$ to every offer. For any desired native cap $b_i^a$ choose

$$
P_i^a=(1-H_i^a)b_i^a-[K_i^a-H_i^ab_i^a]_+.
$$

If the positive part vanishes, Never attains the cap. Otherwise quitting immediately attains it. This formula is the unique passive receipt giving that cap: below the switch the slope of the receipt as a function of $b$ is one, and above it the slope is $1-H_i^a>0$. Thus the four true caps are independent coordinates for the four passive rewards. In particular the correspondence is a global piecewise affine homeomorphism in each row, for these fixed hazards and fixed increments.

Prepend any product opening $p$ to the actual stationary continuation. For recipient $i$ the difference between quitting now and waiting now followed by a full best response is the multilinear interpolation of $D_i(T)$ at nonempty rival vertices and $-b_i^a$ at the empty vertex. Consequently every list of four binary games with arbitrary common nonempty edge gains and independently specified empty edge gains occurs as actual best-response comparisons at the four tails, within one fixed singleton fiber. At the tail itself put $d_i^a=K_i^a-H_i^ab_i^a$ and $S^a=\prod_j(1-q^a_j)$. The native full debt is

$$
\frac{(1-q_i^a)[d_i^a]_++q_i^a[-d_i^a]_+}{1-S^a}.
$$

To verify it, mix Quit and Wait at the true cap and then replace the post-blank cap by the prescribed value. The latter replacement multiplies their difference by $S^a$. In particular taking $b_i^a=K_i^a/H_i^a$ at one of the four test rows makes it an exact stationary equilibrium of the original game, while the cap requests on the other three rows stay arbitrary. Thus conditioning on actual attainability is insufficient to infer an orientation of the one-date comparison from the singleton signs alone.

## A prescribed cycle with all joining increments free

Use the four rows in any specified cyclic order; indices in this paragraph follow that order. Define $A_i^a=K_i^a/H_i^a$. In a totally mixed equilibrium the successor value after date $a$ must be $A_i^a$, by the equality of the current Quit and Wait offers. Use the independent passive interpolation with

$$
P_i^a=A_i^{a-1}-K_i^a.
$$

At date $a$ both the Quit offer $P_i^a+K_i^a$ and the Wait offer $P_i^a+H_i^a A_i^a$ now equal $A_i^{a-1}$. Prescribing $q^a$ yields the same value. Every player faces strictly positive rival absorption at each of the four dates. Iterating these equalities gives each arbitrarily timed unilateral behavioral replacement exactly the same terminal payoff as the prescription. Each signed own level adds the same constant to every outcome. The initial target is $s+A^{a-1}$ when date $a$ starts the calendar. Against every replacement the probability of still being live after $n$ dates is bounded by $\max_{a,i}(H_i^a)^n$. This gives uniform convergence of finite expected averages to the terminal comparisons and hence the original fixed-target contract. The interpolation is unique for these fully mixed hazards with the singleton rewards and increments fixed.

One can also use fewer than four rows with linearly independent projected evaluations. Each such row gives one linear condition per recipient. Alternatively the same four rows can be partitioned into several cycles and $a-1$ interpreted within each cycle, producing all their equilibria on one table.

## Branching with distinct continuation values

On the four fixed rows allow the transitions $0\to1,0\to2,1\to3,2\to0,3\to0$. For **arbitrary** native vectors $u,w,v$, every infinite allowed word starting at 0 can have payoff $u$ on one and the same table. Its continuation payoffs at states $0,1,2,3$ are respectively $u,w,w,v$. The singleton rewards and all twelve pair-participant rewards may first be fixed arbitrarily.

To see this, write $U=(u,w,w,v)$ and $A=(w,v,u,u)$, so $A^a=U^b$ at every edge $a\to b$. Fix the singleton rival increments $D_i(\{j\})$ from the twelve specified participating pairs. The four other increments per row are on the three rival pairs and the rival triple. Impose $K_i^a=H_i^a A_i^a$ on the four rows. The same affine evaluation matrix, after division by $\pi_i^a(R_i)$ and subtraction of the known singleton terms, uniquely determines those four increments. Then impose $P_i^a=U_i^a-K_i^a$ using exactly the four passive unknowns. Each outgoing edge gives the true two action values $U_i^a$ by the previous calculation. Rival absorption is bounded uniformly over all words. Every predetermined infinite concatenation of $0,2$ and $0,1,3$, including nonperiodic concatenations, consequently gives an exact terminal equilibrium with the claimed signed starting target $s+u$. Agents know the chosen calendar and randomize privately at its dates. No joint draw over the words is used.

## An obstruction to inversion, at every period

Suppose $G$ is invertible and $G^{-1}e_h>0$ entrywise. Choose all nonempty increments zero, center all passive higher rewards at zero off recipient $h$ and give $h$ strictly positive passive higher rewards. Grand quitting on the first date is an exact equilibrium at all signed own levels, as each player faces three sure rivals and is indifferent to joining them. But an exact equilibrium on this table cannot have even two successive totally mixed product rows on a history with positive reach. In fact, at any such row $t$ both actions must be optimal against the prescribed continuation and $K_i^t=0$, so $H_i^t>0$ implies that the signed successor payoff equals $s_i$. This assertion is valid even when a later suffix can fail to absorb: on a current rival exit the two signed row shifts cancel, and on a blank the comparison between immediate singleton and signed continuation gives exactly $H_i^t(s_i-V_i^{t+1})$. Applying this to both rows makes the signed value at the second date and at its successor equal to $s$. Its row thus satisfies $P_i=0$ in native units. For its strictly positive odds $y_j=q_j/(1-q_j)$ those equations give

$$Gy=-ce_h,\qquad c=\sum_{T\subseteq R_h,\ |T|\ge2} Z_h(T)\prod_{j\in T}y_j>0.$$

Consequently $y=-cG^{-1}e_h<0$, a contradiction. Exact Nash optimality at every positive-reach history follows by unilaterally switching there. The calculation permits arbitrary private behavior after the two dates. It excludes consecutive exact full-indifference rows in this example, including arbitrarily long periodic proposals. It supplies no lower bound on the regret of profiles with vanishingly small trembles around a pure opening.

The open inverse problem is to select reachable supports and conditional values on an *input* table throughout a singleton sign class. The four-date producer chooses the passive rewards, and the branching producer chooses both the passive rewards and sixteen of the increments. Relevant declarations inspected were `finFourUniformPayoff_iff_strictClasses` in [FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean), `sSup_range_quittingTerminalPayoff_update_eq_pureTime` in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean), and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean or Lake command was run.
