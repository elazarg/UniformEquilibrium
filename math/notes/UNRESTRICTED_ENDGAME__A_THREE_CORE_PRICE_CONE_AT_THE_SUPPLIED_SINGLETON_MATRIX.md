# A three-core price cone at the supplied singleton matrix

Fix a labeled signed singleton matrix $G$. Pick any observer $o$ with a
positive foreign singleton entry and nonsingular $3\times3$ principal
submatrix $G_C$ on its three rivals $C$. These are the only assumptions.
There is a compact box $S$ of three signed ratios with nonempty interior
and a constant $c>0$, depending **only on $G,o$**, with the following
property. Fix arbitrary joining magnitudes at all 28 entries, including
any signs or ties, all own singleton levels and all twelve unmarked higher
passive receipts. For some $M_0$ and **every** $M\ge M_0$, every
$s\in S$, and every $X\ge-cM^2$, the three centered core prices
$P_h(C\setminus h)=Ms_h$ and the observer triple price $P_o(C)=X$
give a signed uniform-equilibrium payoff. The three owners in $C$ are
strictly proper and the observer always waits. The entire $G$, including
its labels, precedes all choices of joining signs and magnitudes.

At every fixed strict singleton matrix which can support an actual
counterexample such an $o$ exists. Indeed the
[necessary singleton conditions and positive-column theorem](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force)
give $\det G>0$ and some strictly positive inverse column $o$. Thus
$\det G_C=(\det G)(G^{-1})_{oo}>0$, including at a strict $G$ with
other vanishing principal minors. Row $o$ has a positive foreign donor,
since $G(G^{-1}e_o)=e_o$ and the diagonal is zero. For any remaining
strict $G$ with no eligible observer, the necessary conditions already
give a uniform payoff on every completion. That last inference carries
no stationary-support claim. At other, even singular, input matrices
the direct theorem applies whenever the displayed two native tests hold.

## The nonzero root and its exact expenditure on observer receipts

Choose $v\gg0$ on the three core coordinates with $G_{oC}v>0$.
Take it off the three proper hyperplanes $(G_Cv)_h=0$ (each core row
is nonzero since $G_C$ is nonsingular), and put
$$
 s_h^*=-\frac{(G_Cv)_h}{v_n v_p},\qquad \{n,p\}=C\setminus h .
$$
The mixed signs of the $s_h$ are permitted. For actual odds $u_h=b_h/M$
and $u_o=0$, multiply the core contact $E_h=J_hW_h-N_h$ by $M$
and divide by $b_n b_p$. As $M\to\infty$ the true residual converges
uniformly with first derivatives near $b=v$ to
$$
 -G_{hn}/b_p-G_{hp}/b_n-s_h .
$$
Indeed $J_h,W_h$ are both $O(1/M)$ on compact $b$ boxes, while the
pair's marked passive contribution to $M N_h$ is exactly $s_h b_n b_p$.
At $b=v,s=s^*$ all three residuals vanish. In the three variables
$1/b_h$ the coefficient matrix is the negative of $G_C$ with the two
off-diagonal entries in each row interchanged. Its determinant is
$-\det G_C\ne0$ since the two cyclic permutation products are
interchanged. Select a compact neighborhood $S$ of $s^*$ on which
the explicit limiting solution $b(s)$ stays in a fixed positive box
with $G_{oC}b(s)>0$. Uniform implicit continuation gives a nearby
true core contact $b_M(s)$ for every sufficiently large $M$.
The core cutoff uses only the nine core joining increments on nonempty
subsets of the other two core owners; each such finite triple determines
$J_h$, and the only passive coefficients there are $G$ and the marked
price. Neither $X$ nor any of the other twelve prices enters the contact.

In the observer row $M(N_o-J_oW_o)$ at this exact contact equals
$$
 G_{oC}b_M+(X/M^2)\prod_{h\in C}b_{M,h}+O(1/M).
$$
The error is independent of $X$. Indeed the only other higher passive
terms after multiplication are the three observer pair terms divided
by $M$; $M J_oW_o=O(1/M)$ for fixed joining increments. Choose
$c>0$ with $G_{oC}b(s)>2c\prod b(s)$ on the compact box. For
every $X\ge-cM^2$ this wait comparison is strictly positive eventually
uniformly over $s$. Every unilateral deviation leaves two or three
proper geometric rivals. Therefore the stationary indifferences and wait
guard certify its fixed absorbing payoff uniformly on long horizons
with the original signed rewards.

The nine unmarked passive core receipts involving the observer and the
twelve core joining entries involving it can be set arbitrarily even
**after** the cutoff and actual $M,X,s$. They are absent from the
prescribed payoff vector and from each deviator’s own payoff. The other three unmarked
passive prices (the observer pairs) and seven observer joining increments
affect only the last guard. At the true $b=b_M(s)$ this guard permits
their simultaneous variation at any rate whenever
$$
 G_{oC}b+\frac1M\sum_{\{n,p\}\subset C}P_o(np)b_nb_p+
 \frac X{M^2}\prod_{h\in C}b_h
 \ \ge\ M J_o(b/M)W_o(b/M).
$$
For example all three observer pair receipts may increase without bound
after the base cutoff and its seven joining increments may decrease
without bound. The equilibrium uses the same core profile after any
such changes.

## The opposite singleton signs and the two tails of a price

At every strict hard $G$, put $\operatorname{sgn}d_h(j)=
-\operatorname{sgn}G_{hj}$ for all $h\ne j$. Every positive donor-only
crossing $d_i(j)y=G_{ij}$ is then impossible even after changing every
role. This defeats both the
[two-endpoint four-proper producer](CONSTRUCTIVE_FIN4__EVERY_JOINING_DIRECTION_AT_A_SIGNED_CORE_PRICE_SECTOR.md)
and the [stationary volunteer price curve](FIN4_ORIGINAL_SOURCE__A_STATIONARY_CHILD_CURVE_THROUGH_EVERY_VOLUNTEER_PRICE.md).
In the latter the auxiliary second join test holds, but the required
first ratio $G_{BA}/d_B(A)>0$ fails. Against any lone proper actor there
is a hostile singleton recipient who strictly prefers to join, because
the hard column contains a negative entry, and neither member of a
proper pair can be indifferent against its sole rival. The three-core
root above uses arbitrary magnitudes in this entire sign slice; it
has no finite donor-only endpoint.

There is a conditional extension to **all $X$** in the same cone.
If the observer has a Nash product of rivals conditional on its sure
Quit with positive probability of a rival blank, a refusal after a
blank can be met with the certain core triple. Its best centered
receipt is $X+\max(0,d_o(C))$. At every sufficiently low $X$ this
pays the sure observer, independently of the three growing core prices.
As $M$ grows the two ranges overlap. Alternatively any $h\in C$
with $s_h<0$ throughout $S$ and such a positive-blank rival response
can use its own increasingly negative marked price to pay its refusal,
for every $X$. Rivals who unilaterally deviate from a sure opening
end play immediately; a deviating sure owner who refuses is stopped
by the fixed certain coalition on the next date. The latter extensions
need actual rival responses. The three-proper half-plane uses none.

## A fixed W19 family requiring three actors when the observer stays quiet

At printed W19 set every singleton joining sign opposite its singleton
comparison. Exactly 33,025 strict labeled completions of these twelve
bits remain outside the 597-mask baseline. For each such word there are
fixed joining magnitudes, and a threshold $K$, such that all
$P_0(13)\ge K$ with the other higher passive receipts initially zero
have a signed uniform-equilibrium payoff, no arbitrarily accurate
sure opening, and a positive terminal regret gap for stationary profiles
with at most two positive quitting probabilities. One may additionally
raise any or all four higher passive prices in row 2 after the threshold.
The joins remain fixed, so an increase changes the corresponding
participating receipt by the same amount. The exclusion bounds may
depend on the individual completed table.

Indeed choose own singleton levels one and first set every higher
passive price to zero in centered units. Choose the strict joining
direction and finite common scale from the
[complete sure-obstruction theorem](FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md).
Its first-date product tests depend only on the joins. After a refusal
and a blank the deviating sure owner can always choose Never. Increasing
the indicated prices cannot lower its worst original passive receipt
or the zero perpetual default. Thus the same sure-face argument and
compactness exclude every limiting sure opening on each enlarged
table. Apply the [one-mark theorem at fixed W19](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md),
$o=2,j=0$, for sufficiently large positive $P_0(13)$ while the four
higher row-2 prices are free.

For the two-actor assertion, a nonblank profile with finite positive
odds for both actors cannot have indifference in either active row,
because against a lone rival the stationary equality requires a
strictly positive ratio $G_{ij}/d_i(j)$. A lone actor is invaded by
some hostile singleton recipient, at every positive finite odds. For
a sequence of stationary profiles with at most two positive hazards and
vanishing regret, rule out limiting sure hazards by the preceding
paragraph. If the limit has at least two proper actors, the geometric
absorption comparison passes to its limit. At a sole proper actor a
hostile recipient has a strict limiting profitable deviation: its
prescribed limiting reward is the passive singleton while its forced
Quit offer at date zero is strictly higher, irrespective of its own
vanishing probability. At the blank limit pass to fixed possible
sender identities and limiting relative rates. If both rates have
positive shares, each active owner's prescribed reward tends to a
strict convex combination of its singleton and the partner's singleton
receipt. Its better decision (quit now or always wait) has a strictly
larger limiting value, since the singleton comparison is nonzero.
If only one rate has a positive share, the prescribed terminal vector
converges to the corresponding singleton and some hostile recipient
strictly gains in the limit by quitting immediately. Literal blank
throughout has reward zero and is beaten by an immediate singleton.
This proves the stated strictly positive tablewise infimum. A
three-actor nonstationary exclusion is not needed here.

For the count the singleton edge from $2^j$ to $2^j+2^i$ points
upwards exactly when $G_{ij}<0$. With all sixteen other bits free
this leaves $2^{16}$ strict words. Reproduce the baseline subtraction:

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=math/experiments python3 - <<'PY'
from FIN4_MATCHED_CHORD_PARTIAL_WORDS import cube, face_events, fan_events, tree_events, pack_events, masks
from FIN4_SINGLETON_SIGN_CLASSES import WITNESSES, EDGES
edges = cube(4)
base = {masks(x) for x in face_events(4, edges, True)}
base.update(masks(x) for x in fan_events(4, edges))
base.update((m,v) for _,_,_,m,v in tree_events(edges))
base.update(x for _,x in pack_events(edges, True))
g = dict(zip(EDGES,WITNESSES[18]))
fixed = sum(1 << bit for bit,(lo,hi) in enumerate(edges) if lo.bit_count() == 1)
v = sum(1 << bit for bit,(lo,hi) in enumerate(edges) if lo.bit_count() == 1
        and g[(hi^lo).bit_length()-1,lo.bit_length()-1] < 0)
free = [bit for bit in range(28) if not (fixed >> bit & 1)]
possible = [(m,b) for m,b in base if not ((b^v)&m&fixed)]
k = 0
for s in range(1<<len(free)):
    w = v | sum(1<<bit for t,bit in enumerate(free) if s>>t&1)
    k += all((w^b)&m for m,b in possible)
assert k == 33025
PY
```
