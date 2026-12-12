# An additive wait field to stress the global test

**Exploratory handover, not a counterexample.** Use the
[nonmatching singleton G and centered stage notation](ASTRA_PROGRAM_REVIEW__A_NO_SURE_GAME_WITH_A_PATH_FROM_CONTACT_TO_STRICT_POSITIVITY.md#raw-table).
Set own levels one, $D=Gq$ and, for hazards $(a,b,c,d)$, set
$$
 Q_0=A bd,\quad Q_1=B ad,\quad Q_2=0,\quad Q_3=C ab
$$
with $A>0$ large and $0<B,C<1/10$. Passive numerators are $D_i+Q_i$.
As before this means evaluating the polynomials at each pure rival
corner to assign the actual rewards. No sure root exists at nonnegative
continuations by the same sure-face argument. All Nash outputs are
nonnegative and all centered punishments are zero by hostile donors
and nonnegative offers.

Here is the possible leverage. On a nonnegative input an active
proper player has $D_i\le0$. The [support calculation](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md#row-algebra-and-bounded-exposure)
therefore leaves only solos, pair 01 and triple 013 for nonblank
products. Pair 01 outputs have zeros at 0 and 1, strictly positive 2
and strictly positive 3 since $C>0$. Solos cannot move there. The
only possible nonblank continuation in prepend order is then a triple
$(r,2r,0,r)$, resetting 0,1,3 to $(2Ar^2,Br^2,2Cr^2)$ and keeping
2 positive. From this reset test whether a further pair or triple is
even possible. The pair uses $a=Br^2/(6+Br^2)$,
$b=2Ar^2/(2+2Ar^2)$ and needs $a-1.2b+L_3(2Cr^2)\ge0$.
A triple must have $b\ge2d$ and $a\le d+Br^2/6$ while
$1.2b-a\le2Cr^2$. Also $b=(4d+2Ar^2(1-d))/(2+2Ar^2(1-d))$.
These are incompatible for sufficiently large A uniformly in
$0<r<1/2$ since $b\ge Ar^2/(1+Ar^2)$.
On any run of triples row 2 has positive output since the same support
constraints imply $a+3b-5d>0$ from $b\ge2d$. Other outputs are
strictly positive, blocking solos. Consecutive triple hazards satisfy
$1.2b-a\le C a_{old} b_{old}$ and
$a\le d+(B/6)a_{old} d_{old}$, so
$.7 b\le C a_{old} b_{old}+(B/6)a_{old}d_{old}$.
Thus such runs contract geometrically. These observations apply to
literal exact rows and do not control approximate packets.

**First falsification test.** Can a sequence of shrinking triple or
pair rows release a new solo at the limit, or can a small row near the
double contact allow a macroscopic continuation by changing just one
input? Check existing singleton-flow, pair and triple return results
before making a novelty claim. In particular examine the output when
an infinite reverse sequence accumulates at the two-contact face and
$3$ approaches zero. A lack of exact infinite discrete paths by itself
does not exclude a uniform equilibrium. No bounds on the global graph
or uniform equilibrium conclusion are asserted. No Lean checks ran.
