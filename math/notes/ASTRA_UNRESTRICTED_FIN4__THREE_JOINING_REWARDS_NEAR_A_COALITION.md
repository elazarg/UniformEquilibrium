# Three joining rewards near a coalition

Fix any finite four-player quitting table and a coalition \(T\) of
size three or four. Choose \(h\in T\). Suppose each player \(i\ne h\)
strictly prefers its designated action at \(T\), when the other three
actions realize that coalition: members prefer joining to withdrawal
and outsiders prefer waiting to entering. There is no assumption about
\(h\)'s preference at \(T\), its own level, or the singleton signs.

For each \(j\ne h\) independently increase the raw payoff to \(h\) on
the coalition \(T\mathbin{\triangle}\{j\}\). For every sufficiently
large choice of **all three** increases, in unrestricted ratios, the
actual resulting game has a stationary uniform-equilibrium payoff.
All 41 other nonsingleton entries can be fixed in advance arbitrarily
subject to the three displayed strict preferences. The original signed
own levels and all singleton entries remain fixed. When \(T\) is the
grand coalition the three changes are all participating triple rewards
of \(h\). For a triple \(T\) they are two participating pair rewards
and its grand reward.

There is also a finite sufficient test at a **given** original table,
without taking a price limit. Let \(A\) be the other three owners,
\(x^*_i=1\) for \(i\in T-h\), and \(x^*_i=0\) otherwise.
Take a closed box \(K\) of rival hazards with one endpoint at
\(x^*\); its opposite coordinate endpoints \(a_i\) are all strictly
between zero and one. Write \(Q_i\) for the one-date expected reward
from quitting, \(P_i\) for the one-date passive contribution on
nonempty rival exits when waiting, and \(H_i\) for the rival blank
probability, using centered finite rewards. It suffices that:

* Against sure \(h\), at every rival array in \(K\), player \(i\in A\)
  strictly prefers its designated action whenever \(x_i=a_i\). This
  is a multiaffine comparison on the other two coordinates, so their
  four endpoint combinations suffice.
* Whenever \(x_i=a_i\) for any \(i\in A\), the focal player strictly
  prefers quitting against the stationary rivals, i.e.
  \((1-H_h)Q_h>P_h\).

The second set of inequalities consists of three polynomial sign
tests on rectangles. Neither test uses what an \(A\)-player receives
at any outcome where \(h\) is absent. Those 21 nonempty-outcome
entries, including the three owners' own singletons, are completely
unrestricted at fixed \(K\) and fixed raw receipts where \(h\)
participates. Centering in the tests cancels the row's constant.

Indeed on \(K\times[0,1]\) every individual player faces a rival
hazard bounded below positively, because \(T-h\) has at least two
members. Let \(D_i=Q_i-P_i/(1-H_i)\), the immediate Quit advantage
over Never against stationary rivals. Project each \(q_i+D_i(q)\)
to its allowed coordinate interval. Brouwer gives a fixed point of
this continuous box map. If any artificial endpoint \(x_i=a_i\) is
reached, the second test forces \(h\) to quit surely there, and the
first then prevents the binding artificial endpoint for that player.
Thus the point satisfies the four original stationary comparisons on
the full hazard cube, including possible genuine endpoints 0 or 1.
Finite deadlines are geometric interpolations of the two endpoint
offers. All unilateral behavioral replacements obey, and geometric
rival absorption gives uniform finite-horizon convergence with the
stationary payoff as fixed target.

For the asymptotic assertion choose \(K\) sufficiently close to
\(x^*\) for the first tests to hold by strictness at the corner
against sure \(h\). On the face \(x_j=a_j\), the exact rival set
\((T-h)\mathbin{\triangle}\{j\}\) has probability uniformly bounded
below: \(j\) takes its opposite action with positive probability and
every other rival takes its corner action with probability bounded
below. If only player \(h\)'s three stated raw receipts are raised,
its passive Never offer stays fixed and its Quit offer on this face
acquires at least that positive probability times the corresponding
increase. The remaining two increases are nonnegative. This verifies
the second set of tests for all sufficiently high prices.

This theorem uses actual stationary continuations on the original
reward table. The earlier reciprocal exteriors permit other price
directions under matrix conditions; neither their continuation
equations nor the assumption of a hard singleton matrix is used here.
The theorem leaves the intermediate prices and general higher
completions open. This is ordinary mathematics.
