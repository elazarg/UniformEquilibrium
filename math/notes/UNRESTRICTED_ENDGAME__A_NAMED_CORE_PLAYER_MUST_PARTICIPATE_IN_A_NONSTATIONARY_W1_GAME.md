# A named core player must participate in a nonstationary W1 game

Here every sufficiently accurate calendar at a fixed signed W1 game
assigns a positive probability to **player 3 actually quitting at
the first exit**. The game has a uniform-equilibrium payoff, fails
the stationary test, and fails the three-player canonical solo test.
The comparison uses all private calendars, including programs in
which a silent player would threaten to quit after an earlier
player's refusal.

Use the printed W1 singleton matrix, core cycle $123$, observer
$0$, all own levels one. Write $P_h(S)$ for centered passive
receipts of $h$ and $d_h(S)$ for the increment from joining $S$.
For the adverse and favorable core donors $a,f$ choose
$$
 M_1=M_2=1,\quad M_3=1.001,\qquad
 d_1(f)=d_3(f)=-.1,\quad d_2(f)=-B,\quad d_h(af)=-.1 .
$$
All three $P_h(af)=1$ and all three $d_h(0)=.99$.
The other three higher passive receipts are zero in core rows 1,2
and $-20$ in core row 3. The associated observer-containing
multiple-rival joining increments are one in rows 1,2 and $20$
in row 3. Observer higher passive receipts are zero and every
observer join is $-L$. Choose $B\ge40$ sufficiently large as
in the stationary test below, and then $L$ sufficiently large at
that fixed $B$.

At any actual calendar the first-date Quit of either 1 or 3
guarantees centered $-.01$. Each of the finitely many possible
participating receipts is at least this amount. Player 2's literal
Never guarantees original zero, since all its passive receipts
including its own-level shift are nonnegative. Its centered
guarantee is therefore $-1$. Thus at maximum terminal regret
$e$ the expected centered payoff with weights
$(w_1,w_2,w_3)=(3,.1,1)$ is at least $-.14-4.1e$. Centering
subtracts one from the original payoff on all outcomes, including
Never, so these comparisons apply even if a calendar need not absorb.

If 3 does not belong to the first coalition, the weighted payoff is
at most $-.8$. The singletons $0,1,2$ give $-4.1,-.8,-1$.
The pair $12$ gives $1+.1(2-B)$. On any coalition containing $0$
but not $3$ with at least two players, row 3 receives $-20$ and
the other two rows contribute at most $3.1$. Never gives $-4.1$.
On a coalition containing $3$ the upper bound $8.1$ follows
from the centered ceilings $2,2,1.9$ in rows $1,2,3$ for such
outcomes. Therefore every private calendar satisfies
$$
       \Pr(3\text{ participates at the first exit})
                       \ge (.66-4.1e)/8.9 .
$$
The same argument applies at any reached restart with $e$ replaced
by $e$ divided by its actual reach, by prefix imitation. No
restriction on supports or on deviations was used.

To check $K<1$ for all sufficiently large $B$, use the three
positive root functions of the
[stationary test](UNRESTRICTED_ENDGAME__ALL_THREE_CORE_GAINS_AND_THE_ENTIRE_OBSERVER_ROW_WITH_NO_SURE_OPENING.md#an-exact-stationary-test-at-arbitrary-core-prices-in-the-same-strict-word).
Their outputs are uniformly bounded as $B\to\infty$, using the
bound $(M_hx+1)/(b_h+.1x)$ and $b_2=B\ge1$. If proper roots
persisted for $B\to\infty$, bounded input at row 2 forces its
output to zero. The other two fixed continuous responses extend
to zero with value zero, so the whole root would vanish. In a
single sufficiently small interval all three responses are at most
$.6x$, using the derivative $k_h/f_h=1/2$ and, in row 2, the
upper comparison with its response at $B=1$ (increasing $B$
decreases the unique positive root). The supposed fixed point
cannot lie in this interval. This proves the asserted finite
choice of $B$, and the full positive stationary regret gap at large
$L$ follows from the cited criterion. The first baseline phase has
$V_1=-3/7$ and $M_3>1$, excluding the canonical tour and, by
[the collision criterion](CONSTRUCTIVE_FIN4__ONLY_THE_CYCLIC_CHILD_CAN_HAVE_VANISHING_COLLISIONS.md),
all collision-vanishing approximations.

For original payoff existence use the first negative-phase
[observer pulse](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#the-given-singleton-matrix-and-all-sixteen-higher-passive-receipts).
Its proof needs the actual two positive local denominators and
the first-step divided margin at the single supplied $m=M_3-1$,
which can be checked directly here. At $m=.001$ the limits satisfy
$Q_o=.1Q_1$, $Q_3=.99Q_1$ and $Q_1+Q_3=3/7$. Thus the three
odds are positive and the Jacobian is nonsingular. The denominators
at zero perturbation are $.1$ and $1-.99=.01$. Its observer step
lower bound leaves divided margin
$1+.001\cdot .99/.01-.001^2\cdot .99/(.01\cdot .1)=1.09801$.
The other two observer phases start strictly positive, and the
other adverse gains equal their singleton loss, so they need no
such pulse. The freely fixed $B$ changes only bounded core
coefficients and favorable quiet guards; in particular it can
only reduce that recipient's forced solo offer. The physical
renewal and finite subdivision proof at all sufficiently large $L$
therefore gives the signed uniform payoff at this very table.
Both the material-collision conclusion and the named-player
participation bound apply to it; the weighted bound by itself
does not assert that player 3 is a member of the particular
collision coalition.
