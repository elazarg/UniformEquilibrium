# Changing early odds to compare complete orders of assigned draws

**Ordinary mathematics.** A positive four-debt Pareto minimum satisfies a
scalar comparison on its own private early stopping times. One may replace
all four conditional date laws throughout a short initial interval and
then adjust their four occurrence probabilities. The adjustment keeps the
four debt numerators fixed. Larger total absorption then strictly improves
all four native debts. As a consequence, whenever one chronological weak
order strictly minimizes every two-draw cost, the minimizing clocks must
realize that order on every pair of early draws. The bound holds for
arbitrarily unequal early probabilities, arbitrary simultaneous dates
and arbitrary later laws. In particular, on each hard strict class there
is an open cone given by twelve pair rewards on which every positive
minimum has either just one early owner or only one shared early date.
The other thirty-two nonsingleton rewards are free. Existence on arbitrary
completions of a strict class remains open.

## The common survival factor

Use original independent private clocks with native centered finite rewards
$Z_i(S)$, zero own singleton and zero Never, bounded by $M\ge1$. Let
$u,b$ be the actual prescribed payoff and full unilateral cap, $d=b-u$.
Assume $b_i\ge\beta>0$ and $d_i>0$. Choose an early finite interval,
or an ordered time-law prefix as in the
[physical retiming theorem](ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM.md).
Let $p_i$ be the unconditional probability of drawing in this prefix,
$z_i=p_i/(1-p_i)$, $a=\sum_i z_i$, and $S(z)=\prod_i(1+z_i)^{-1}$.
Take $a$ sufficiently small depending only on $M,\beta$. Keep the
conditional private laws beyond the cut fixed, with true tail data
$u^+,b^+,d^+$. If the root absorbs then so does this actual tail.
Every root cap is realized as a supremum of tests passing the prefix.
This remains true for arbitrary new conditional early dates and total
early odds at most $2a$: the largest early offer has magnitude at most
$2Ma$, while a late test near the old cap can lose at most $6Ma$ by
coupling the before/after events and keeping the same tail. In particular
$b_i^+\ge\beta/2$ after decreasing the permitted $a$.

For an early law $L$ and a nonempty set $T$ of rivals of $i$ put
$h_i^L(T)$ equal to the expected payoff from deleting owner $i$ minus
the prescribed payoff, conditional on exactly owners $T+i$ drawing in
the prefix. The positions are independent conditional draws from the
specified laws. Since $T$ is nonempty the deletion still produces an
early exit; ties are paid from the original table. Write

$$ E_i^L(z)=\sum_{\varnothing\ne T\subseteq -i}
                \left(\prod_{j\in T}z_j\right) h_i^L(T). $$

This does not depend on $z_i$. The complete root debt is exactly

$$ d_i=S(z)\left[d_i^+ + z_i\big(b_i^++E_i^L(z)\big)\right].       \tag{1} $$

Indeed conditional on no early draw the expected debt is $d_i^+$.
Only $i$ drawing gives $b_i^+$, since its own singleton is zero. If
other owners draw but $i$ does not, both its test and assigned law see
the same original early reward. The other cases give the displayed
coefficients. Formula (1) specializes the
[exact small-head odds formula](CODEX_COORDINATOR__HARMONIC_PREFIX_ORDER_TEST.md)
to arbitrary privately assigned dates throughout one short interval.

Set $k_i=z_i(b_i^++E_i^L(z))$, and fix any alternative family $L'$ of
conditional early date laws. Owners with $z_i=0$ keep zero odds. For
the others solve

$$ y_i=\frac{k_i}{b_i^++E_i^{L'}(y)}.                              \tag{2} $$

There is a solution with $z_i/2\le y_i\le2z_i$. To see this,
$|h_i^L|\le2M$, so $|E_i^L|\le C_M a$ on the box and all its first
partial derivatives are bounded by $C_M$, for every choice of $L$
and small enough $a$. The denominator in (2) is at least $\beta/4$
and its ratio to the old denominator is $1+O_{M,\beta}(a)$. The map
preserves the box. Its $i,j$ derivative is bounded by
$C_{M,\beta} z_i$, so it contracts in the sum norm for small $a$.
This yields the solution, uniformly without lower bounds on the ratios
between positive $z_i$. The resulting physical calendar has exactly

$$ d'_i=d_i S(y)/S(z)\qquad(i=0,1,2,3).                            \tag{3} $$

Consequently a positive Pareto minimum must maximize $\prod_i(1+z_i)$
under all these comparisons over the same tail. For a physical limit
tail, a strict inequality in the product transfers to actual calendars.
This changes the laws on the original table and requires no common
selection among equilibria of auxiliary games.

## An exact order on every early pair

For a pair $j,k$ define the costs of its three possible relations, at
the fixed common tail caps, by

$$
 c(j<k)=G_{jk}/b_j^+,\qquad c(k<j)=G_{kj}/b_k^+,\qquad
 c(j=k)=(G_{jk}-J_{jk})/b_j^++(G_{kj}-J_{kj})/b_k^+,
$$

where $G_{jk}=Z_j(k)$ and $J_{jk}=Z_j(jk)$. These are the sums of
the two conditional debt coefficients divided by their owners' tail
caps. Suppose there is one deterministic weak order $\omega$ on the
positive-mass owners such that for each pair its relation in $\omega$
has cost lower by at least $\eta>0$ than those of the other two
relations. For small enough $a$, depending only on $M,\beta,\eta$,
either the conditional position of every drawn pair agrees almost surely
with $\omega$, or an original calendar strictly lowers all four debts.
One may instead impose a strict gap at the observable root caps $b$:
the uniform bounds $|b_i-b_i^+|\le2Ma$ preserve a slightly smaller
gap at the tail for sufficiently small $a$.

Take $L'$ giving each owner a sure conditional position in its own
$\omega$-block. This is physically possible on at most four early dates.
Let $t_{jk}$ be the probability that the two independent conditional
draws of $j,k$ under $L$ violate their desired relation, and write
$V=\sum_{j<k}z_jz_k t_{jk}$. For a set $A$ of at least three early
owners, the conditional weak order of the whole set is the desired one
unless some pair in $A$ violates its relation. Therefore for each active
$i$ and $T\ne\varnothing$ of rivals,

$$
 |h_i^L(T)-h_i^{L'}(T)|
 \le 4M\sum_{\{j,k\}\subset T+i}t_{jk}.
$$

This coupling uses actual independent conditional positions, and includes
three- and four-owner simultaneous exits. If all relevant pair relations
agree then the prescribed exit and exit after deleting $i$ are the same
in both schedules. Summing the bound after multiplication by the complete
monomial $z_i\prod_{j\in T}z_j$ gives

$$ \sum_i z_i|E_i^L(z)-E_i^{L'}(z)|\le C_M V . $$

The part with at least three distinct factors is bounded by $C_M aV$:
each pair monomial in the sum has at least one extra factor. At quadratic
order, each violating relation costs at least $\eta$. Hence

$$
 \sum_i \frac{z_i}{b_i^+}(E_i^L(z)-E_i^{L'}(z))
      \ge (\eta-C_{M,\beta}a)V .                               \tag{4}
$$

In (2) subtract the old odds. The part from replacing $E_i^L(z)$ by
$E_i^{L'}(z)$ has sum norm at most $C_{M,\beta}V$, and the change of
the argument from $z$ to $y$ has sum norm at most
$C_{M,\beta}a\|y-z\|_1$. Thus $\|y-z\|_1\le C_{M,\beta}V$.
Replacing the denominators of the same formula by $b_i^+$ costs
$O_{M,\beta}(aV)$ after summation. The change in log product consequently
satisfies

$$
 \log\frac{\prod_i(1+y_i)}{\prod_i(1+z_i)}
  =\sum_i\frac{z_i}{b_i^+}(E_i^L(z)-E_i^{L'}(z))
       +O_{M,\beta}(aV) .
$$

Here $\log(1+y_i)-\log(1+z_i)=(y_i-z_i)+O(a|y_i-z_i|)$.
By (4) the log product increases by at least $\eta V/2$ when
$a$ is sufficiently small. If $V>0$, (3) strictly reduces every debt.
This proof bounds the error relative to the *actual violation mass*,
including when one owner's early probability is arbitrarily smaller
than the others'. In particular if $E(p)=\max d_i(p)/w_i$ and $m_*>0$
is its minimum, then $m_*\le e^{-\eta V/2}E(p)$ yields
$V\le(2/\eta)\log(E(p)/m_*)$ on every eligible near-minimizer.

### Two active owners need no common strict minimizer of the three costs

If only $j,k$ have positive mass in the entire prefix then every relation
costing strictly more than another relation is forbidden at a positive
minimum when the early odds are sufficiently small relative to that gap.
In particular the two remaining relations can have equal costs. To see
this, replace just the probability $v$ of the more costly relation by
the cheaper one, preserving the third probability exactly. Every
distribution on the three outcomes is achieved independently by fixing
one owner's conditional draw and assigning the other's before, on, or
after that date. No three-owner early event exists. The bound used in
(4) now holds with $V=z_jz_k v$ and $\eta$ the difference between the
chosen two costs; the sum-norm and log-product estimates are identical.
The old law cannot have $v>0$. This compares the two strict orders
even if the third, tied, order is cheaper than either of them.

For example, suppose a positive Pareto source begins with a real interval
on which only two owners ever draw, each with positive probability before
every positive time and with no atom at zero. Its observable caps must
satisfy $G_{jk}/b_j=G_{kj}/b_k$. Otherwise every sufficiently short
cut has the same strictly more costly direction, since $b_i^+\to b_i$.
Its two conditional clocks would have a weak temporal precedence almost
surely: $D_j\le D_k$ on the event both draw there, or the reverse.
This is incompatible with independent laws of the stated kind. For
example, if $D_j\le D_k$ almost surely on that event, then a conditional
$D_j$ supported at some strictly positive times has positive probability
of exceeding a fixed $t>0$, while $D_k<t$ also has positive probability.
The two events are independent under the separate conditionings. Thus
this timing exclusion applies even to two mutually singular, arbitrarily
interleaved clock laws and arbitrary joining or other coalition rewards.

### A unique optimum of the sum over all weak orders

Comparisons also allow an order that sacrifices some individual pairs.
Put $r_i=z_i/a$ on the $k\ge2$ positive-mass owners. For each weak
order $\omega$ on them let

$$ C(\omega)=\sum_{j<k} r_jr_k\,c(\text{relation of }j,k\text{ in }\omega). $$

Assume one order $\omega_*$ minimizes this finite list with gap
$\eta>0$ to every other order. For small enough $a$ depending on
$M,\beta,\eta$, a true positive minimum must realize $\omega_*$
almost surely on the joint conditional positions. The proof also gives
quantitative strict descent for any original input violating that order.
Draw an independent conditional position for each owner in advance,
whether or not its early flag is on; their joint order is $\Omega$.
Take the replacement with fixed order $\omega_*$. The normalized
quadratic difference in (4) is now exactly

$$ a^2\,\mathbb E[C(\Omega)-C(\omega_*)]
         \ge \eta a^2\Pr(\Omega\ne\omega_*). $$

For every subset, if $\Omega=\omega_*$ the payoff and every deleted
payoff agree with the replacement. Consequently the total error of all
terms of degree at least three is
$O_{M,\beta}(a^3\Pr(\Omega\ne\omega_*))$ and the sum norm of the
odds adjustment is $O_{M,\beta}(a^2\Pr(\Omega\ne\omega_*))$.
The preceding log-product argument proves the assertion. The gap is
for the *weighted sum* on the common finite list, so this need not be a
pairwise-optimal order.

Here is a finite test on clocks accumulating at a common initial time.
Suppose precisely a set $A$ of at least two owners can draw in a
neighborhood of zero, no owner has an atom at zero, and every owner in
$A$ has positive mass arbitrarily near zero. Along any sequence of
shrinking cuts take a limiting vector of their relative odds $r$.
With the root caps $b$ substituted for $b^+$, the finite order costs
at these limiting proportions cannot have a unique minimizer at a
positive Pareto source. Otherwise the strict gap persists on those
cuts, yet the resulting fixed weak order for all the independent
conditional draws would impose an impossible weak temporal precedence
on any two members of $A$, by the preceding argument. The list has
three, thirteen or seventy-five weak orders for two, three or four
owners. Vanishing relative odds can produce coincident order costs,
and the result does not rule out such a boundary.

### Comparable cumulative masses without common densities or limiting rates

There is a stronger restriction when cumulative masses remain comparable,
even for mutually singular clocks. Suppose the owners able to draw on
an initial interval form $A$, $|A|\ge2$, with no atom at zero and
$F(t)=\sum_{i\in A}F_i(t)>0$ at every positive $t$. Here $F_i$ are
the unconditional private cumulative probabilities. Suppose
$F_i(t)\ge\rho F(t)$ for every $i\in A$ and sufficiently small $t$,
with fixed $\rho>0$. Allow atoms provided there is a fixed $\kappa>0$
with $F_i(t-)\ge\kappa F_i(t)$ at each sufficiently early date. For
atomless clocks this holds with $\kappa=1$. The latter condition only
excludes a date swallowing asymptotically all of its owner's prior
cumulative mass. The fractions $F_i(t)/F(t)$ need not converge.

Then at a positive Pareto minimum the observable root caps satisfy,
for every $j,k\in A$,

$$
 G_{jk}/b_j=G_{kj}/b_k
  \ \le\ (G_{jk}-J_{jk})/b_j+(G_{kj}-J_{kj})/b_k.             \tag{5}
$$

In particular a single opposed-sign pair rules out such comparable
cumulative masses whenever all the owners in $A$ obey the stated
conditions. This applies sign-wide when $A$ consists of all four and
the class is any of the twenty strict classes other than W9. It also
applies with $A$ of size two or three. On W9 a four-owner source in
this branch would have to be diagonally symmetric under the explicit
weights $1/b_i$.

For the proof fix any ordered list of distinct owners $(j_1,\ldots,j_s)$
in $A$. The probability of
$D_{j_1}<\cdots<D_{j_s}\le h$ is at least $c_sF(h)^s$ for small $h$,
with $c_s>0$ depending only on $\rho,\kappa,s$. Start with $c_1=\rho$.
For the induction integrate the bound for the shorter list strictly
before $t$ against $dF_{j_s}(t)$, using its left limit. We have
$F(t-)\ge F_{j_s}(t-)\ge\kappa F_{j_s}(t)$ and
$\int_{[0,h]} F_{j_s}(t)^{s-1}\,dF_{j_s}(t)\ge F_{j_s}(h)^s/s$.
The last inequality follows either by the increasing integrand on
each probability-coordinate jump interval, or by sampling $s$
independent copies and using that any one can be a last draw with
probability at least $1/s$ conditional on all drawing by $h$. Thus
$c_s=c_{s-1}\kappa^{s-1}\rho^s/s$ suffices. Dividing by the product
of individual prefix probabilities proves that *every strict permutation*
has conditional probability bounded below, uniformly in shrinking cuts.
The relative odds $r_i$ there are also bounded away from zero.

If the two root strict-order costs of some pair differ, two permutations
which interchange this adjacent pair differ in $C$ by
$r_jr_k|G_{jk}/b_j^+-G_{kj}/b_k^+|$, uniformly bounded below for all
small cuts. At least one therefore has cost uniformly above the minimum
over all weak orders. If the strict costs instead agree on every pair
but the tie is strictly cheaper on one, compare a strict permutation
making the pair adjacent with the weak order obtained by tying that
pair alone. The limiting root gap again persists at the tail caps.
In either case
$\mathbb E C(\Omega)-\min_\omega C(\omega)$ is bounded below by
a fixed positive number, since the relevant strict order has uniformly
positive probability. Replace the conditional laws by any minimizing
order and apply (2). The quadratic product gain is at least a fixed
constant times $a^2$, while all higher terms and odds-adjustment
errors together are $O_{M,\beta}(a^3)$. This is a genuine strict
four-debt improvement, regardless of how fast the proportions oscillate.
It proves (5).

## A shared date instead of two irregular early clocks

Suppose for each two owners the raw participating pair rewards satisfy

$$ J_{jk}>\max(0,G_{jk})\qquad(j\ne k). $$

The tie then strictly minimizes the cost of each pair, whatever positive
$b_i^+$ are supplied. Indeed its conditional debt at both owners is
strictly less than the corresponding coordinate of either strict order.
The gap has a positive lower bound from the fixed table and the upper
bound $M$ for tail caps. Choose the all-tied order. On a positive
minimizing calendar, whenever two different owners have positive total
probability of drawing in the short block, their two independent
conditional draws must agree almost surely. Independent draws with this
property have the same point mass as their common law. It follows that
**all positive early draws are on one shared date**. Alternatively, if
only one owner draws in the block its conditional private law is free.
In that case its occurrence can be concentrated on a single date too,
preserving all eight root payoff and cap coordinates, since every test
waits through the block. This is a condition on every minimizing source's
actual ordering in the multi-owner case, stronger than choosing one
compressed representative with the same values.

These twelve strict inequalities describe a nonempty open region at
every hard singleton magnitude. They leave all passive pair, triple and
grand rewards unrestricted. The conclusion strengthens the
[nonatomic pair comparison](ASTRA_ORDERED_DEBT__A_STATIONARY_RATE_INTERVAL_AT_THE_TRUE_DEBT_MINIMUM.md#which-reciprocal-pairs-can-remain-diffuse)
by controlling noncoincident draws at distinct material dates as well.
The existence of the shared date by itself gives no equilibrium comparison
for a later continuation. In particular a large first date may already
cross the small-exposure threshold. No Lean commands ran.

### Strict attraction on every pair with every physical sure opening excluded

Here is a calibration at *every* hard singleton magnitude. The twelve
strict pair inequalities can hold with every nonsingleton participating
reward positive, an exact full-support stationary equilibrium, and no
Nash head containing any sure owner anywhere at a physical cap
continuation. Thus the shared date forced by the order theorem cannot
automatically be used as a sure equilibrium opening.

Write $C_i(T)=Z_i(T+i)-Z_i(T)$ for nonempty rival sets. Set $C_i(T)$
equal to $K$ times the table below. In each row the three singleton
columns and the three pair columns list the possible rival sets in
increasing lexicographic order.

| Owner | Single-rival increments | Two-rival increments | Three-rival increment |
|---|---|---|---|
| 0 | 17, 33, 44 | 19, −16, −20 | −2 |
| 1 | 45, 13, 18 | 2, −21, 41 | −11 |
| 2 | 8, 26, 29 | 39, 37, 44 | −42 |
| 3 | 12, 4, 5 | −43, 30, −40 | 9 |

The actual singleton entries are arbitrary fixed $G$. Set each
participating triple reward to one. Row by row let $s_i,t_i,v_i$ be
the sums in the three table columns respectively, before scaling.
For a common small positive odds $x$ set

$$ Z_i(0123)=x^{-3}\Big[
  (1+x)^3 K(s_i x+t_ix^2+v_i x^3)
      -x\sum_{j\ne i}(G_{ij}+C_i(\{j\}))-3x^2\Big]. $$

Here the singleton term is just $G_{ij}+C_i(\{j\})$, the actual
participating pair reward. All passive nonsingleton rewards are chosen
using the specified increments. The coefficients $3s_i+t_i$ of $Kx^2$
in the grand numerator are $265,250,309,10$, respectively. Thus taking
$x>0$ sufficiently small and then $K>0$ sufficiently large makes all
grand rewards strictly positive and all $J_{ij}>\max(0,G_{ij})$.
At odds $x$ for each owner, let $H=(1+x)^{-3}$ be rival survival,
$Q_i$ its forced Quit offer and $P_i$ its unconditional passive receipt.
The increment table gives
$(Q_i-P_i)/H=K(s_ix+t_ix^2+v_ix^3)$, which equals $Q_i$ by the grand
choice. Thus $P_i+H Q_i=Q_i$ for every owner. Deleting any owner still
gives geometric absorption, so this is an exact original stationary
equilibrium for arbitrary own levels.

It remains to exclude sure heads. All physical native caps are nonnegative
since immediate Quit guarantees zero or a positive participating reward.
If a Nash head has a sure owner, lowering its continuation to zero favors
its prescribed Quit and changes no rival's comparison. It suffices to
exclude all sure heads at zero. Each row's unnormalized Quit-minus-Wait
comparison uses only the seven displayed increments (the common positive
factor $K$ is irrelevant). The following small support enumeration records
the exact checks.

* No pure coalition works. A singleton has profitable joiners. For pairs
  in order $01,02,03,12,13,23$, violating owners are $2,1,2,0,2,1$.
  For triples $012,013,023,123$ and the grand coalition they are
  $3,0,0,3,0$ respectively. One mixed owner beside a nonempty set of
  sure owners would have to be indifferent at a nonzero pure increment.
* If $j,k$ are sure and the remaining two owners $a,b$ both mix at
  positive odds, their equations are
  $C_a(jk)+C_a(jkb)y_b=C_b(jk)+C_b(jka)y_a=0$.
  The only pairs permitting both positive odds are $01$ and $12$.
  In increasing outsider order their odds are respectively
  $(43/9,13/14)$ and $(40/9,19/2)$. The unnormalized gains of the
  two sure owners, after division by $K$, are
  $(1765/21,-866/63)$ and $(-955/18,-1156)$.
* With one sure owner $j$ and precisely two proper rivals $a,b$, their
  equations are $C_a(j)+C_a(jb)y_b=C_b(j)+C_b(ja)y_a=0$. The only
  choices with positive odds are $(j;ab)=(0;13),(1;03),(3;01)$.
  Each leaves a quiet owner with positive normalized gain, respectively
  $21989/301,12423/172,579/7$.
* With one sure owner $j$ and three proper rivals $a,b,c$ in increasing
  order, write $t=y_a$. Eliminate $y_b$ using row $c$ as
  $-(C_c(j)+C_c(ja)t)/(C_c(jb)+C_c(jab)t)$, and similarly $y_c$
  from row $b$. In each case a numerator and its own denominator have
  distinct roots. Substitution in $a$'s equality yields these quadratic
  coefficients in increasing powers of $t$.

  | Sure owner | Constant, linear, quadratic | Discriminant |
  |---|---|---|
  | 0 | 53046, −12807, 5196 | −938488815 |
  | 1 | −50112, 55140, −31770 | −3327813360 |
  | 2 | −68545, 4312, 3243 | 907759084 |
  | 3 | 113196, −111610, 33010 | −2489607740 |

  For $j=2$ the sole positive root has $39/10<t<4$ by substitution.
  Its other odds are $y=(-5-30t)/(-40+9t)>24$ and
  $z=(-13-2t)/(41-11t)>6$. The would-be sure owner's gain divided
  by $Ktyz$ is
  $8/(yz)+26/(tz)+29/(ty)+39/z+37/y+44/t-42<0$ by these bounds.

The sure faces are compact, so exclusion at zero persists under
sufficiently small perturbations of the increments, with the positive
participating rewards still guaranteeing nonnegative physical caps.
The full-support stationary equilibrium above is asserted for the
specified realization. This calibration uses strictly attractive joining
against *every* single rival. The [directed-cycle no-sure example](ASTRA_ARM_SEAM__AN_EXACT_SHORT_PREFIX_AT_A_POSITIVE_PHYSICAL_MINIMUM.md#sharp-local-optimality-with-no-possible-sure-opening)
has a unique willing follower of each singleton and a different
positive local minimum.
