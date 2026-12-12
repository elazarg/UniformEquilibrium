# Independent audit of the common-exponent sure-opening obstruction

The counting result uses one vector of actual joining magnitudes per labeled word, shared by all physical supports on that table. For each of the 55,534,288 strict words outside the face, fan, tree and packed-corner union, singleton data, signed own levels and the sixteen higher passive receipts may be prescribed first. An extension then excludes arbitrarily accurate sure openings even with an arbitrary behavioral continuation after refusal. This is a restriction on proof strategies and leaves existence by nonsure openings open. The positive side of a classification retains the singleton and punishment hypotheses of its four original producers.

**Finite magnitudes.** Write the joining increments as signs times powers of a common base. A sure set with zero mixers is inadmissible by the pure-face mask, including when its only sure owner's empty corner has zero normalized advantage. With one mixer its nonempty rival set is deterministic and its strictly signed join prevents indifference. With two mixers the two binomials fix both log odds and require opposite signs. With three mixers each bilinear has four corners. At a positive zero its largest summand in modulus must have an opposite summand within a factor of three. Along a sequence of bases increasing to infinity fix these chosen pairs on a subsequence. Their three linear equations in base-log odds have residual tending to zero. This is impossible for an inconsistent system since its linear image is closed, even if the odds are unbounded. The checker rejects every direction admitting a consistent singular selection. In particular a zero determinant with some nonzero replaced-column determinant is inconsistent. For an invertible selection the odds exponents converge to its Cramer solution, the selected pairs are leading, and the checked strict dominance at each fixed row determines its sign for all sufficiently large bases. The necessary sign pattern is precisely inward for every fixed row and opposite for every selected pair. Thus failure of every enumerated candidate excludes every opening at zero normalized blank advantage for all sufficiently large finite bases. Empty corners are omitted only at the sole sure owner's comparison. There are only finitely many support choices.

**Refusal and limits.** Fix such a finite base. Divide all joining increments after multiplication by a common scale by that scale. Against a sure rival the normalized Quit-minus-Wait difference is exactly the nonempty-corner product average. The sole sure owner must weakly prefer quitting even when it can decline and play Never: on a blank this deviation has a lower bound depending only on the given passive payoffs and the no-exit payoff. The surcharge to the normalized sure-owner inequality is therefore bounded by a fixed constant divided by the scale. A sequence of scales tending to infinity with feasible openings would have a convergent product subsequence on the closed sure surface. Its limiting zero-blank inequalities are continuous, and contradict the exclusion just proved. It follows that one finite scale suffices. For fixed actual magnitudes, first-row probabilities approaching the sure surface and regret tending to zero obey the same necessary inequalities there: for nonsure players the other sure owner absorbs with probability tending to one, and for the sole sure owner following its near-sure recommendation differs from immediate Quit by a vanishing probability times a fixed game payoff bound. Declining and playing Never supplies the same passive lower bound uniformly over continuation laws, including their Never masses. Passing to long finite horizons preserves the inequalities by the bounded first-period error. Compactness also excludes such sequences after sufficiently small perturbations of a fixed strict witness. No uniform magnitude bound across all prescribed tables is required.

**Reproduction.** Run `python3 math/experiments/FIN4_ALL_SURE_COMPLETENESS.py`. I independently replayed the initial integer enumeration, compared all 597 generated baseline masks to the inputs, and independently intersected the survivors under the 24 relabelings using the subset map on both endpoints of each cube edge. The initial 512 accepted common directions leave 1,385,216 labeled survivors; the relabeling intersection leaves 24,548 in 1,056 orbits. Replaying the 82 further integer vectors on representatives removes all 1,056. Each removed orbit needs just one permuted representative to fail on one vector, since the inverse permutation transports that vector and the prescribed singleton/passive table may be permuted too. Additional integer entries have absolute value at most 33,306,999,817; determinant matrices have entries in {-1,0,1}, and replaced-column determinants and all subsequent score sums are well inside signed 64-bit range. All comparisons and the final census use integer operations. The certifying replay is independent of any solver used to propose directions. This is an ordinary mathematical audit and exhaustive executable enumeration, without a Lean formalization of the enumeration.

## Fourteen joining ties suffice at every singleton matrix

Orient each strict joining edge toward the endpoint preferred by its changing
player. There are fifteen nonempty endpoints. Fourteen or fewer strict edges
leave at least one endpoint with no outgoing strict edge. If it has two or
more owners, their simultaneous sure exits and the other players' waiting
are obedient. For a singleton endpoint on the hard branch, use a hostile donor
for its owner's refusal as in the singleton sink producer. For arbitrary
singleton matrices, one can first apply generic singleton density while
keeping all joins fixed: change the singleton receipts and shift every
corresponding joined receipt by precisely the change of its passive endpoint.
This preserves every joining difference, including ties. A generic failed
table must be in a hard class, where every row has a hostile donor. Reward
closure gives the arbitrary-matrix conclusion. Thus every signed game with
at least fourteen ties has a uniform equilibrium payoff.

The threshold is sharp for coverage by strict refinements in the four
baseline mask lists. In the ordering of `cube(4)`, require positive edges
0,4,10,16 and negative edges 1,2,3,5,6,7,9,12,14,15,18. Each baseline mask
contradicts a fixed edge, so every one of the 8192 refinements is residual.
Reproduce from the repository root:

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, tree_events)
edges = cube(4)
fixed = {i: 1 for i in (0,4,10,16)}
fixed.update({i: 0 for i in (1,2,3,5,6,7,9,12,14,15,18)})
baseline = [masks(e) for e in face_events(4,edges,True)]
baseline += [masks(e) for e in fan_events(4,edges)]
baseline += [(m,v) for _,_,_,m,v in tree_events(edges)]
baseline += [e for _,e in pack_events(edges,True)]
assert all(any((m>>k)&1 and (v>>k)&1 != b for k,b in fixed.items()) for m,v in baseline)
PY
```

A tied table on that face may still have a uniform payoff or even a sure
opening. The computation concerns completions of its partial sign word.

### Actual sure openings on the thirteen-tie face

Use the preceding strict signs with their other thirteen entries set to zero.
Let d_i(S) be the signed joining increment. In row 3 the only positive
entry is at singleton 2 and all six other entries are negative. In row 2
the entry at singleton 1 is positive, those at singletons 0 and 3 and at
pair 01 are negative, and all others vanish. Rows 0 and 1 each have two
nonzero entries: row 0 is positive at 3 and negative at 1, and row 1 is
positive at 0 and negative at 2.

With two sure owners, 03 and 13 are impossible because row 3 strictly
prefers waiting at every corresponding corner. Pair 02 requires sure 3,
since row 2 is negative at both 0 and 01 and zero at the other corners.
Pair 12 requires sure 0 or 3 by row 1 at 2. Pair 23 likewise requires 0
or 1 by row 2 at 3. Pair 01 requires 2 or 3 by row 0 at 1. Thus every
multi-sure case is impossible. If 0 alone is sure, 1 strictly gains by
quitting. If 3 alone is sure, 0 strictly gains by quitting. If 1 alone
is sure, 0 strictly waits, after which 2 strictly gains by quitting.
These comparisons only involve a player who faces a sure rival.

With 2 alone sure, 1 strictly waits, and 0 is indifferent. Write x,w for
the odds of 0 and 3. Row 3 requires x at least
X=d_3(2)/(-d_3(02)), with equality when w>0. Let s be 2's own singleton
payoff and B its best-response payoff after it refuses and the others all
wait. Multiplication by the rival blank denominator gives exactly

    s - B + x d_2(0) + w d_2(3) ≥ 0.

The coefficient at 03 vanishes. Hence the cheapest admissible opening has
x=X, w=0. For full terminal regret let v be the infimum over rival private
stopping laws of the supremum of 2's original terminal payoff over every
own deadline including Never. Any realizing approximation to this infimum
can be used following a refusal; the prescribed opening absorbs surely.
For finite-horizon uniform implementation one can use the stationary
punishment equality (equivalently a stationary approximation to the uniform
security value) at the blank. Then the boundary s−v=X(−d_2(0)) suffices
with arbitrarily small slack loss. A simpler exact sufficient choice is a
certain donor h after the blank, with cap
s+G_2h+max(0,d_2(h)). This two-date implementation allows all behavioral
deviations; only the second date is affected by refusal and every path
absorbs by then.

There are completions defeating even approximate sure openings, with every
singleton and passive receipt fixed first. Let L be the minimum of zero and
all passive receipts of owner 2. Its literal Never guarantees at least L at
every blank, irrespective of rival actions; Never itself pays zero if no
rival exits. Increase d_3(2) alone until X(−d_2(0))>s−L. If vanishing full
terminal regret could approach a sure initial probability, compactness gives
a limiting sure product. Each player's first-action comparisons against a
sure rival pass to the limit since payoffs are bounded. For the remaining
sole-sure owner, refusing and using Never after the blank still guarantees
L. The displayed strict inequality excludes this last case. This is an
obstruction to sure openings on the actual tied table.

The nonsure branch contains an explicit family with an original payoff.
Suppose G_03>0>G_30. Let only 0 and 3 mix with stationary odds
u=G_30/d_3(0) and v=G_03/d_0(3), respectively. Both are positive and each
active owner is indifferent: against one geometric rival its passive
conditional mean is its singleton receipt, and its odds-weighted joining
sum is precisely the corresponding centered singleton receipt. For each quiet
owner i=1,2 independently put S=u+v+uv and
D_i=u d_i(0)+v d_i(3)+uv d_i(03). Its exact stationary waiting test is

    uv Z_i(03) ≥ S D_i − u G_i0 − v G_i3.

Indeed the conditional centered passive mean is
(uG_i0+vG_i3+uvZ_i(03))/S, and it must dominate the joining sum D_i.
Against any deviation, a geometric rival still quits, so infinite-deadline
optimality gives the uniform long-horizon payoff for the fixed signed game.
The two displayed thresholds are finite and independent of d_3(2); fourteen
other higher passive receipts are arbitrary. After all passive receipts
and the other joining magnitudes are fixed, all sufficiently large d_3(2)
give this equilibrium and the preceding sure-opening exclusion simultaneously.

### Activating player 2 when the stationary pair fails its waiting test

Write a=−d_2(0), b=−d_2(3), c=−d_3(0), K=d_3(2), and center all
receipts at the row's own singleton. First, at any finite K, if au+bv≥aX
one may drop the passive price test in row 2 entirely. When this test fails,
its passive conditional mean W is less than its joining sum D=−au−bv. Its
quit offer (SW+D)/(1+S) is also below D. The stationary pair 03 can
therefore punish the sole-sure owner 2 at the previously computed odds X.
Only the quiet price test in row 1 remains.

For unbounded K, fix every other joining increment and all passive receipts.
The following continuation goes in the opposite direction from the punishment.
Let the odds of 0,2,3 be x,t/K,z, with player 1 waiting. For row i write
P for the sum of centered passive receipts times rival odds monomials, D
for the analogous joining sum, and S for the sum of the nonempty rival
monomials. Its stationary residual is P−SD. On substituting t/K and writing
e=1/K, the residuals are polynomials in x,t,z,e: only the singleton term
K(t/K)=t in row 3 needs cancellation. At e=0 the three equations, ordered
by rows 0,2,3, respectively, become
```
z(G_03−z d_0(3))=0,
f(x,z)=G_20 x+G_23 z+Z_2(03)xz+(x+z+xz)(ax+bz)=0,
x(G_30+cx−t)=0.
```
Put v=G_03/d_0(3)>0 and u=−G_30/c>0. If f(u,v)<0,
the polynomial in x has positive leading coefficient a(1+v), and its
upper root x_* is simple and strictly larger than u. The triangular
Jacobian in z,x,t is nonsingular: its diagonal entries are −G_03,
the strictly positive derivative f_x(x_*,v), and −x_*. Furthermore
t_*=G_30+cx_*>0. The implicit function theorem supplies exact positive
finite odds for every sufficiently large K. If the previously displayed
quiet-1 inequality is strict at x_*,v, it persists by continuity, since
K occurs only in row 3. This gives an absorbing stationary equilibrium of
the signed game. When f(u,v)≥0 the earlier pair remains a solution provided
the quiet-1 test holds at u,v; there it can be weak. Thus any real Z_2(03)
is permitted before taking a finite upper-tail threshold on Z_1(03).
The other fourteen higher passive receipts may be specified arbitrarily
before the scale threshold. In particular this extends the no-sure family
to arbitrarily low Z_2(03) on precisely the side where the old pair makes
2 strictly prefer quitting.
