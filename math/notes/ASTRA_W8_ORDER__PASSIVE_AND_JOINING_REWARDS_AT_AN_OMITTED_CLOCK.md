# Raising passive and joining rewards together at an omitted clock

**Ordinary mathematics.** In the W8 role labeling of
[the two-core return](ASTRA_INTERPOSED_PAIR__RESETTING_TWO_NONADDITIVE_CORE_ROWS_ON_WITNESS_EIGHT.md),
take child 012 and observer 3. At every hard singleton magnitude, fix the
child's twelve higher rewards and an arbitrary base row of eleven higher
observer rewards. There is a finite threshold for original uniform equilibrium
even when four of the observer's joining receipts grow arbitrarily positive.
The twenty-one higher receipts of the three child owners on coalitions
containing 3 are unrestricted. All own singleton levels are arbitrary signed
reals. This extends a finite named-omission threshold along additional price
directions. It leaves the full W8 class open.

## The exact order for deadline comparisons with Never

Hold all singleton receipts fixed. For a nonempty subset D of the three
rivals let A(D) be the change in the observer's payoff on D and B(D) the
change on D plus the observer. Thus A on singletons is zero. The following
are necessary and sufficient for every deterministic deadline's gain over
literal Never to weakly decrease, on every private rival law:

    A(D) ≥ 0,       B(D) ≤ A(D)       for every nonempty D.

Couple the deadlines to the same rival clocks. When the first rival draw
is before the deadline, the gain increment is zero. When it occurs at the
deadline in coalition D the increment is B(D)−A(D). When it occurs
strictly later in D the increment is −A(D), since a solo quit pays the
unchanged singleton. If no rival draws, that increment is zero. To see
necessity choose independent deterministic rivals with the designated
set quitting simultaneously at date two, all others at Never, and test
the first and second deadlines. Randomizing the deadline preserves the
inequality.

At a fixed baseline table let absorbing private calendars have vanishing
full regrets and vanishing participation of the observer in the first exit.
After any fixed finite change in the displayed cone, the same calendars
have those properties. Indeed, replacing the observer's assignment by
Never changes its *increment* in payoff only on paths where it participated
in the first exit. The discrepancy is bounded by twice the maximum absolute
increment times that participation probability. The deadline argument
therefore bounds the change in its regret from above by this same vanishing
quantity. The other three rows remain unchanged. This proves exact transfer
of named omission, including when a rare observer clock acts after other
players' refusals. It makes no assertion of necessity for transferring
equilibria. Literal Never was used to characterize universal deadline
comparisons, a stronger property.

The absorbing-regret use of this result is in native units, subtracting each
own singleton on every finite exit. For original signed levels use the
four-finite completion for the hard table, with vanishing change in first-exit
law, or start with four-finite witnesses. In the latter case the four own
levels add constants to all prescribed and deviating terminal rewards.
Payoff selection gives a fixed original target from a convergent subsequence
of the new prescribed payoffs. In general its observer coordinate changes.
The endpoint is
`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
See also [finite-clock completion](../exports/FOUR_FINITE_CLOCKS_AT_ORIGINAL_MINIMA.md).

## A finite threshold at the W8 child

Rows 0 and 1 of the child have strictly negative singleton comparisons
against each other and against 2. Their average is strictly negative on
all three child columns. Let η>0 be the smallest absolute entry of that
average. Take M≥1 bounding the child's absolute native receipts, and
M₃≥1 bounding the eleven base observer entries and all its native singleton
receipts. Set c=η/(M+η) and fix any t≥2M₃/c. Impose on the observer's
increments from its fixed base only

    B({j}) ≤ −t                             (each rival singleton),
    A(D) ≥ t,   A(D)−B(D) ≥ 2t              (each rival pair or triple).

All four passive increments and their four paired joining increments may
then increase without upper bound. The twenty-one unrestricted child-row
entries may vary independently at every finite table. To prove the claim,
apply the [finite observer threshold](CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED.md#a-finite-observer-threshold-on-32-external-reward-coordinates)
to the auxiliary changes +t on the four passive higher receipts and −t on
the seven joining receipts. The child satisfies its strict separating-weight
condition with weights (1/2,1/2,0). From this auxiliary finite-price table
the additional changes satisfy exactly the order above, separately for every
choice of the twenty-one other entries. In particular taking A(D)=t+L
and B(D)=L−t for all four higher rival sets and B({j})=−t works for
every finite L≥0 on the same original base. The earlier coordinatewise
favorable extension from this base only allowed B(D)≤−t. A fixed original
target for each L follows by terminal selection; arbitrary L does not
produce a common target.

The child proof uses
`quittingGame_exists_uniformEquilibriumPayoff_threePlayer` in
[Existence.lean](../../UniformEquilibrium/Quitting/Classification/ThreePlayer/Existence.lean)
and absorbing finite-pivot repair. No Lean checks were performed here.

This order alone cannot transfer every table from a uniformly favorable
omission threshold. At all zero native higher receipts as the reference,
take strictly positive joining pair receipts in all recipient rows.
Every observer then fails all three singleton-increment requirements. An
auxiliary reference can change those increments, but its own bound M₃
also changes. Even allowing such a reference cannot produce positive
final singleton-joining receipts by this threshold since t≥2M₃/c. This
is an obstruction to this sufficient test, without a nonexistence claim.
The remaining question is whether arbitrary participating pair rewards
admit a return through a clock which acts with positive probability.

## A return with twelve strictly positive pair-joining receipts

At every hard W8 magnitude a different construction enters the region
where **all twelve directed pair-joining receipts are positive**. It
permits two of these receipts to be arbitrarily large independently and
twenty-one higher entries to be arbitrary independently. The proof adapts
the [signed W19 physical pulse](ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE.md#signed-prices-at-a-physical-three-owner-pulse).
The different W8 signs can require a different physical cleanup player.

Swap 0 and 1 in the W8 labeling above, giving singleton rows
(0,−a,−b,c), (−d,0,e,f), (g,h,0,−i), (−j,k,l,0), with
**e<0** and all other named magnitudes positive. On the potentially
unsolved branch det G>0 and w=G⁻¹e₂>0 by the cited two-core and
[fourteen-class return](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md).
Use centered entries. The controlled higher rewards are as follows.

* Rows 0 and 1 have additive passive receipts on their other two rivals
  within 013. Their three participating higher receipts within 013 are
  independently sufficiently small in absolute value.
* Row 3 has additive passive receipt on 01. Set D=Z₃(03), L=Z₃(13),
  E=Z₃(013)−D−L. For K=cd/(af) assume S=D+KL>0 and E≥0.
* The four passive higher receipts of 2 are additive. Each of its seven
  participating higher receipts need only be bounded above by a
  sufficiently small **strictly positive** constant.
* The other twenty-one higher receipts and all four signed own levels are
  arbitrary. Fee thresholds may depend on the singleton matrix and D,L,E.

There is an original uniform-equilibrium payoff at every such table.
For example fix any two finite D,L>0 independently, choose E=0, and
take all participating pair receipts in the two small-fee rows and the
upper-bounded observing row strictly positive within their bounds. Any
remaining unrestricted pair-joining receipts may be chosen positive.
The target may vary with these data.

Write H=d/f, A=j−kK, C=g+hK−iH, R=min(c/b,f/(−e)).
The principal determinant on 013 is afA>0 by the positive diagonal
cofactor selected by w₂, hence A>0. For
X(r)=(f+er)/d and Y(r)=(c−br)/a the affine expression
D₀(r)=jX(r)−kY(r)−lr is positive at zero and vanishes at
r=w₂/w₃ in (0,R), by the 0,1,3 rows of Gw=e₂. Thus D₀(R)<0.

Start backwards at the desired entrance (0,0,it/(1−t),0), with
0<t<1. Prepend diffuse solo 3 of probability t and solo 2 of
probability s=Rt/(1+Rt). Their resulting value vector is
(b₀,b₁,0,ls), where b₀=t(c−bR)/(1+Rt), b₁=t(f+eR)/(1+Rt).
If b₀=0<b₁ prepend diffuse solo 0 of odds b₁/d, giving values
(0,0,g b₁/(d+b₁), B) with B=(ls−jb₁/d)/(1+b₁/d)>0 by D₀(R)<0.
If b₁=0<b₀ instead prepend diffuse solo 1 of odds b₀/a, giving
(0,0,h b₀/(a+b₀),B), B=(ls+kb₀/a)/(1+b₀/a)>0.
If both vanish, no cleanup is needed and B=ls>0. Denote the resulting
quiet-2 seed by W₀. Every mover is indifferent on its diffuse block,
and quiet values throughout interpolate between nonnegative endpoints.
In all three cases B(t) increases as a constant times t/(1+constant·t).

At zero small fees prepend successive 013 dates, in reverse physical
order, with hazards (p,Kp,Hp) on 013. The two core passive means vanish.
The actual 3 offer is Q(p)=Sp+KEp², its passive mean is −Ap, and its
next input w and new input obey
w=F(p)=(Q(p)+Ap)/[(1−p)(1−Kp)] and w_new=Q(p).
Thus F is strictly increasing, Q/F is strictly between zero and one
uniformly on every compact proper part including its limit at zero,
and the quiet-2 scalar update is Cp+blank·W. This is exactly the
backward physical field of the signed pulse, initialized with the
actual W8 seeds W₀(t),B(t).

For completeness the first-order masses per unit t on 013 are
(1,K,H)B′(0)/A, since F′(0)=S+A and the limiting input ratio is
S/(S+A). Add the physical first-order solo masses just prescribed.
The resulting m is strictly positive; the three rows 0,1,3 of Gm
vanish by the zero initial and limiting final core values to first
order. For instance the total 3 payment of the pulse equals −B′(0)
and cancels the seed. Thus Gm=λe₂ with λ>0 since w>0. Its row 2
is the derivative of W_entrance−it/(1−t), so the difference is
positive at a sufficiently small low cut. If the ray stays proper
until t=1, boundedness gives a strict negative high cut. Otherwise
its first possible saturation is Hp=1 on the last physical triple,
since F diverges as p or Kp approaches one and the other reverse
inputs are smaller. When C≤0, the saturated date resets W to Cp≤0,
and all earlier reverse updates keep it nonpositive. A proper strict
negative high cut exists just before saturation. When C>0, that
saturated date itself gives a sure-3 opening. The proper 0,1 hazards
persist under small independent signed fees by the two independent
nonzero passive slopes at zero fee. Quiet 2's passive receipt Cp>0
at the baseline strictly exceeds all sufficiently small upper bounds
on its joining offers. The sure owner's offer Q(p)>0 beats its passive
contribution −Ap and the vanishing refusal premium against a diffuse
solo 0, since G₃₀=−j<0. Every unilateral replacement then absorbs.

In the proper branch, fix a compact interval of strict cuts as above.
The implicit backward-inverse and contracting-cone proof of the
signed-pulse manuscript applies with these W8 seeds: at zero small
fees the two active equations are independent and the third scalar
has F′>0; the two perturbed core outputs are bounded in absolute value
by a constant times fee norm times the current positive input w;
and the third output stays between r₀w and r₁w with 0<r₀≤r₁<1.
All estimates are uniform on the proper compact interval, including
at w=0 by the nondegenerate linearization. Thus the true scalar macro
has a root between the same cuts at each sufficiently small fixed
fee vector.

At such a root, if C<0, all triple passive contributions are
negative for sufficiently small fees and the strictly positive entrance
value it/(1−t) bounds every quiet-2 value from below. For C≥0 and
W₀>0, the seed times the full product of triple blank probabilities
gives a uniform positive floor up to an error O(fee norm) from summing
the geometrically decaying passive-mean errors. Both the seed and the
product have positive minima on the compact cuts. At the double-zero
cleanup boundary W₀=0, the first-order macro difference instead yields
C B′(0)/A−i=λ>0, so necessarily C>0. The last triple now supplies a
positive seed itself: Cp_last is bounded below on the compact cuts,
p_last=F⁻¹(B(t))>0. Its small-fee perturbation and the remaining
blank product preserve a strict positive floor. This handles the
equality c/b=f/(−e) directly without perturbing the singleton data.
The value immediately *after* that last triple can be zero; on the
following solo blocks the observer's other-player joining comparisons
are controlled by subdivision, and the observer as solo mover is
indifferent. Taking its seven upper bounds smaller than the triple
floor checks its full one-date offers on all the pulses.

Truncate the backward accumulation and subdivide the solo blocks
as in the signed-pulse proof. Even without cleanup, owners 2 and 3
each have a fixed positive solo probability each period, so every
unilateral replacement faces geometric absorption per period.
The truncation error is bounded by the geometric input tail. Quiet
joining offers on individual solo subdates exceed zero by at most
the fixed reward bound times the maximal subhazard. The limiting
annotations satisfy all wait recursions and indifferences, so the
unilateral gain from a deterministic stopping test is bounded by its
one stopping-comparison error and the splice error summed through
geometric survival. Mixtures and Never obey the same limiting bound.
The prescribed first-exit laws converge at the selected macro root;
their original signed rewards give a single target before accuracy is
chosen. Geometric absorption on each retained finite-period law gives
the original sufficiently-long finite-horizon inequalities.

The unrestricted W8 positive-pair region still allows independent large
fees in the two core rows, large positive observer-2 joining offers,
and negative E. These are live restrictions in this construction.

## One positive-pair neighborhood rules out every named omission

Use the pulse labeling and the concrete W8 singleton matrix

    G = [  0   −6  −4   6 ]
        [ −2    0  −5   4 ]
        [  3    1   0  −5 ]
        [ −6/5  1   4   0 ].

Its inverse is 1/74 times the matrix with rows (205,380,550,680),
(110,240,324,410), (34,54,84,120), (145,276,380,490), as direct
multiplication checks. Fix every higher passive receipt at −1 and every
higher participating receipt at zero. The sure grand coalition is strict
against each withdrawal, so gives exact equilibrium at every choice of
the signed own levels. On the other hand, **every** sufficiently accurate
absorbing native calendar gives each of the four players probability at
least some fixed δ>0 of participating in the first exit.

Suppose otherwise and pass to an omitted owner h and a convergent limit
of the fifteen first-coalition probabilities. Native immediate Quit
always pays zero, so the vector U of limiting assigned values is
coordinatewise nonnegative. Let w be row h of the inverse. Then w>0,
and the weighted singleton values are zero except on singleton h.
Every higher coalition D missing h contributes at most −w_h since all
passive rewards are −1 and all participating rewards are zero. No
coalition containing h has any mass in the limit. Thus wU≥0 forces all
higher-coalition masses zero and wU=0. Strict positivity gives U=0.
Writing z for the singleton mass vector gives Gz=0, contradicting
invertibility and the mass of one. This also proves uniform persistence
in some full neighborhood by the same subsequence argument, or by the
twice-payoff-distance regret estimate. Sure grand remains an equilibrium
on that neighborhood. Its intersection with the twelve strict positive
pair-joining inequalities is nonempty and open, and throughout that
intersection the minimum absorbing rank is exactly four.

The rank exclusion concerns absorbing native witnesses, the criterion
used by all four named-omission routes. With strictly positive signed
own levels a low-regret original profile at this base also has vanishing
joint Never probability: finite deadlines have the same prescribed
own-level shift, and total debt on the raised game is native debt plus
the sum of own levels times joint Never probability. For arbitrary
signed levels the sure grand still supplies the fixed-target equilibrium.
The argument places no restriction on the minimum rank of nonabsorbing
zero-regret profiles at negative own levels.

## The physical return can require all four first quitters and defeat every pure opening

Use the concrete W8 matrix in pulse labeling above. Set D=L=1/10000
and E=0. Keep all passive receipts within 013 and all passive receipts
of 2 additive, exactly as required by the physical return. Assign the
remaining passive higher receipts (coalitions containing 2, recipient
outside them) the value −10, except for Z₃(012), initially zero.
All participating higher receipts outside the specified three entries
of row 3 start at zero.

On this centered table every absorbing sequence of private calendars
with vanishing full regret must give each player first-exit participation
bounded away from zero. The strict quantitative conclusion persists on
a full neighborhood by the twice-payoff-distance bound. Consequently one
may now set Z₃(012) strictly positive and set every other formerly zero
participating pair receipt strictly positive and sufficiently small.
Keep the additive entries and the required triple relation of the pulse
producer. These finite original tables admit the physical return with
all signed own levels and have minimum absorbing rank four. Every pure
proper opening omits some identity and would yield a smaller absorbing
rank if it could be supported. Pure grand fails because 3 strictly
prefers the new positive passive triple to its unchanged zero grand
receipt. A mixed sure or proper stationary equilibrium is not excluded
by this argument.

Here is a conditional test establishing the rank assertion. At the
baseline suppose a sequence of vanishing-regret absorbing native
profiles has an omitted player h, meaning its probability of
participating in the first exit tends to zero. The following table
gives a second player p forced to be omitted and a signed weight v.
The seven scores are v times the actual four-vector on the singletons,
pairs and triple in the three-member complement of h, with the subsets
of each size in lexicographic order.

| h | p | v | Scores |
|---|---|---|---|
| 0 | 3 | (−14,−1,−18,1) | 67, 65, 2, 130, 720001/10000, 150, 140 |
| 1 | 0 | (1,−17,−18,−18) | 8/5, 9, 28, 350, 9991/5000, 160, 170 |
| 2 | 1 | (−90,140,−1,−240) | 5, 299, 25, 44, 35247/125, 497/125, 119/125 |
| 3 | 2 | (−18,−18,1,−18) | 303/5, 91, 90, 38/5, 360, 360, 0 |

All participating receipts are nonnegative. At any reached conditional
suffix each owner's immediate Quit thus pays at least zero. With reach
at least α>0, each conditional assigned payoff is at least −o(1)/α by
pasting, and conditional h participation is at most o(1)/α. For the
first three rows all seven scores are strictly positive. Uniformly on
these suffixes the conditional expected score is at least their
minimum minus o(1)/α. Since p alone has positive coefficient, its
conditional assigned value exceeds its immediate Quit offer by a
fixed positive amount. Indeed for h=0 its coefficient is one, the
minimum score two and its forced offer at most 2/10000. For h=1,2
the forced offers of the respective players 0,1 are identically zero.

For h=3 the sole zero score is pure 012. No conditional subsequence
of the above kind can place mass tending to one there. Otherwise the
three independent clocks put mass tending to one on one common date.
To see this, the probability of all three coinciding is at most
the largest atom of the first clock; as that atom tends to one, each
other clock must coincide with it with probability tending to one.
The fourth clock stops strictly later with probability tending to one
since the prescribed first coalition itself tends to 012. Player 2
then improves by Never, receiving 4 on the nearly certain 01 instead
of its zero on 012. Conditional regrets tend to zero by pasting, a
contradiction. Thus for fixed α, probability outside that triple is
bounded below on all retained suffixes of the sequence. In fact the
bound can be independent of α with the sequence cut dependent on α:
the preceding contradiction applies to arbitrary conditional laws
whose regret and omitted incidence tend to zero. On the remaining
child coalitions the scores are strictly positive. Hence player 2
again has a strictly positive conditional margin over its zero forced
offer.

To use the margin, sample p's original private clock. If its assigned
stop occurs on a date of reach at least α, replace that action by Wait
and thereafter use the original conditional suffix. A mixture of such
private stopping rules is an admissible unilateral replacement. The
conditional Wait value exceeds the Quit offer by at least the assigned
value minus the same offer, because the assignment mixes only these
two choices. Earlier passive outcomes cancel. The gain therefore
bounds the total actual probability that p participates on retained
dates times a strictly positive constant. Vanishing regret makes
that participation tend to zero. The entire probability of any
first exit on later dates is at most α. Taking α down to zero proves
that p is also omitted. Iterating the cycle 0→3→2→1→0 would omit
every player, impossible under absorption. This proves the rank
exclusion prior to perturbation and completes the example.

## Both core joining receipts can instead range over the entire plane

At every hard W8 magnitude in pulse labeling take J₀=Z₀(01),
J₁=Z₁(01), P₂=Z₂(01) and P₃=Z₃(01) to be arbitrary independent
reals. The following **nine** upper bounds on actual higher entries
suffice, using Jᵢⱼ=Zᵢ(ij):

    J₂₀, J₂₁, Z₂(012), J₃₁, Z₃(013) ≤ 0,       J₃₀ ≤ −j,
    J₀₃, J₁₃, J₂₃ ≤ 0.

All other 35 higher entries, including the four just named, and all
signed own levels are unrestricted at each fixed finite table. This
uses an alternative suggested by Astra Clock Retuning in the
[W19 right-strip proof](ASTRA_CLOCK_RETUNING__A_FINITE_HOSTILE_JOINING_PRICE_AT_EVERY_W19_MAGNITUDE.md#an-actual-three-solo-side-when-the-two-01-joining-fees-have-arbitrary-signs).
It adds the possibility that x vanishes first and removes all three
solo-2 joining caps owing to e<0.

For J₀≤−a use a sure 1, and for J₁≤−d a sure 0. Their three
comparisons are exactly those in the W19 proof, since 2 values both
core singletons positively and 3 values singleton 0 at −j and
singleton 1 at k>0. On a refused solo these owners can be punished
by a diffuse clock of the other, a hostile rival.

Otherwise use the [fourteen-class fields](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md#which-classes-support-the-period)
with original signed fees and 0≤r≤R=min(c/b,f/(−e)).
Each scalar odds function z times [1+(J/γ)(1−α/(1+z))]
has positive derivative for z≥0 when J>−γ and 0≤α≤1, so the
actual nonnegative x,y exist uniquely. At the bottom their linear
coefficients are X,Y as defined above, and the simple root r* of
D₀(r) gives strictly negative F₂/t by Gw=e₂. The high cut F₂>0
still follows from it/(1−t) and bounded x,y. At the left exit one
can still use the actual three-owner boundary root when F₃=0,
F₂≤0, as in the right-strip proof. The prescribed quiet offers at
the joint mark are bounded by the six displayed A-date comparisons.

If x(R,t)=0, the entire right side has F₃=−ky−ls<0; no extension
is needed. This includes the double-zero case. If y(R,t)=0 and
x(R,t)>0, attach an extra rectangle of fixed s=Rt/(1+Rt), y=0
and x moving continuously from x(R,t) to zero. The right edge has
F₃=−ls<0 and the added bottom has no zero by D₀(R)<0.
The original winding argument gives a root or an actual left boundary
exit. On the strip use 0 alone at A followed by solo 2 and solo 3.
Its omitted 1 satisfies the real A-date inequality because the
difference between Wait and Quit has the sign of
es+(1−s)tf−(d+J₁)x+(1−s)(1−t)J₁x/(1+x),
nonnegative for 0≤x≤x(R,t) by strict monotonicity of the original
odds expression. All other active equations and A guards are the
uncorrected physical equations on that strip. This proof of the
right boundary also works with an independently negative e.

On the joint and left words W₀(B)=(a+J₀)y and W₁(B)=(d+J₁)x are
nonnegative. On the new strip W₀(B)=0 and the quiet A comparison
gives W₁(B)≥(d+J₁)x. Consequently
W₀(C)=[W₀(B)+bs]/(1−s) and W₁(C)=[W₁(B)−es]/(1−s) are nonnegative
on all words; the latter uses the negative W8 sign of e. Quiet
3 on B interpolates from ls to zero. Subdivide only B, the solo-2
date: its active owner is indifferent when s>0 and every quiet
owner's waiting value interpolates between these nonnegative B and C
endpoints. A finite positive fee for joining 2 then costs at most
that fee times the maximum subhazard, which tends to zero. If s=0
there is no B mover or need for subdivision. At the remaining
material solo-3 date the three prescribed quiet values are nonnegative,
including for omitted 2 on the left; hence the three C caps suffice.
Every word has at least two active identities, giving rival absorption
geometrically per period. The same aggregate first-exit law and one
fixed original signed payoff survive subdivision. The nine comparisons
do not decide W8 with arbitrary higher rewards.

## A common obstruction to omission, sure openings and stationarity

There are W8 tables with **all twelve directed pair-joining receipts
strictly positive** which have a fixed original uniform-equilibrium
payoff, require all four first-quitter identities on absorbing
approximations, admit no sure opening even with a refusal punishment,
and have strictly positive stationary regret infimum whenever at least
one signed own level is positive. The exclusions hold on an open
neighborhood. Existence on the new positive-pair examples uses the
pulse theorem above, not a claim of openness of existence. The
rank-four conclusion for native absorbing calendars is independent of
own levels. With at least one positive own level it also applies to
all sufficiently accurate original terminal calendars. When all own
levels are nonpositive, AllNever gives an original stationary
equilibrium and the native absorbing rank is a different statement.

Use the same rational G in pulse labeling, but now take **every**
passive receipt additive and initially every participating higher
receipt zero. Write (x,y,z,v) for the four hazards q. At these native
receipts the immediate Quit offer is zero and the one-date passive
contribution is exactly P=Gq. With two or more positive stationary
hazards, every unilateral replacement faces almost-sure rival
absorption. A necessary stationary condition is Pᵢ≤0 when active,
Pᵢ=0 when proper, and Pᵢ≥0 when absent. A true sure first row obeys
the same conditions: a sure quitter can refuse and force Quit on
the next date for at least its own level if the rivals all waited.
Every other tester faces sure absorption this date. This argument also
holds for limiting sure comparisons at the original punishment vector.

There is no nonzero q satisfying these signs. A singleton has a
hostile outsider. Both members of an active pair must see each other
negatively, leaving only 01, both sure; 3 then has passive −1/5.
The active triples 012 and 123 have strictly positive passive terms
for 2 and 3 respectively. On 013 row 1 requires v≤x/2<1, making
row 3 proper so y=6x/5. Now x<1, hence row 0 is proper and v=y,
a contradiction. On 023 row 0 gives v≤2z/3<1. Row 3 being proper
gives z=3x/10<1, and row 2 being proper gives v=3x/5, again
impossible. On full support all four components of Gq would be
nonpositive, while the strictly positive row vector 1ᵀG⁻¹ gives
their weighted sum 1ᵀq>0.

For the stationary gap assume some positive own level. An identically
blank stationary law fails. Any limit of nonblank hazards with at
least two positive coordinates would satisfy the excluded stationary
conditions by geometric rival absorption. With one positive limiting
coordinate, a hostile outsider receives a strictly negative limiting
native singleton comparison, and its immediate native offer is zero.
If the hazards themselves tend to zero, normalize by their sum and
take a limiting simplex direction d. Native assigned values tend
to Gd and immediate Quit pays zero. For 0<dᵢ<1 the native Never
offer converges to (Gd)ᵢ/(1−dᵢ) since the stationary rivals then
have positive total hazard. An eventual signed row translation
cancels on both actions for each such player. For positive dᵢ this
forces (Gd)ᵢ=0, while every player needs (Gd)ᵢ≥0 by immediate Quit.
The unit-vector case has a hostile outsider. If Gd≠0, positivity
of G⁻¹ forces every dᵢ>0, hence Gd=0 by the same complementarity;
invertibility then contradicts positive mass. The exclusions are
uniform under sufficiently small reward changes at the fixed own
levels by the payoff-distance bound. The no-sure assertion is open
by compactness of the first-row cube and the uniform perturbation
bound on each sole refuser's punishment cap.

For native absorbing rank, every singleton interval fails from its
hostile outsider and zero joining receipt. The [complete named-pair
test](CODEX_PRICE_SIMPLEX__A_THIRD_FIRST_QUITTER_AT_A_STRADDLING_HOSTILE_PAIR.md#the-complete-test-on-any-named-pair)
now excludes each pair via the no-sure and proper-stationary
calculations. Suppose some h can be omitted. The
[quiet-clock erasure](CODEX_PRICE_SIMPLEX__THE_TWENTY_ONE_UNSEEN_REWARDS_WHEN_ONE_FIRST_QUITTER_IS_OMITTED.md#removing-the-fourth-clock-from-an-original-near-equilibrium)
then gives actual approximations with h literally Never and each
of its three rivals individually finite. Any further omission on
this law contradicts the named-pair test.

* For h=0, player 3's Never against the remaining 1 and 2 earns
  at least one on every reached suffix: their nonempty rival sets
  pay 1,4,5 and both private clocks are finite. For h=3, player 2's
  corresponding receipts against 0 and 1 are 3,1,4. Their own
  immediate Quit always pays zero. Thus the assigned continuation
  of the designated player is at least 1−o(1) uniformly above
  each fixed positive survival floor. The wait-on-the-assigned-stop
  deviation proved above forces that identity also to be omitted.
* For h=1 take v=(1,−17,−18,−18). On the three remaining
  singletons its scores are 8/5,9,28. On pairs 02,03,23 they
  are 343/5,2,19, and on 023 the score is 51. For h=2 use
  v=(−90,140,−1,−240): the three singleton scores are 5,299,25,
  the pair scores on 01,03,13 are 44,282,4, and the triple score
  is 1. Since all assigned values are conditionally nonnegative
  up to the pasted regret, the unique positively weighted player
  (0 or 1) has a positive conditional margin over its zero Quit
  offer. The same deviation again gives the excluded second omission.

These rank exclusions persist under small changes in all higher
receipts because an absorbing witness retains its coalition law on
the baseline and its regrets change uniformly by twice the reward
distance. More explicitly a contrary sequence approaching the baseline,
with original regrets and some fixed incidence tending to zero, would
give the just excluded baseline omission. For comparison on signed
tables write ν for the joint Never probability and sᵢ for the own
level. Every finite deadline increases by sᵢ after row translation,
and their supremum on a native law dominates the native Never offer
by approximation with late deadlines. The signed regret is therefore
at least native regret plus sᵢν, with equality when sᵢ≥0. At least
one strictly positive sᵢ forces ν→0 on originally vanishing-regret
laws; the bound then also gives native regret tending to zero in all
rows. Quiet-clock erasure and the named-pair test permit vanishing
perpetual survival, or one can first move the smallest individual
Never mass to a finite deadline. This changes payoffs and caps
uniformly by a vanishing amount by coupling. Thus the identity
exclusion has the stated original-signed interpretation.

To obtain actual solved positive-pair examples, stay in this open
exclusion neighborhood, choose sufficiently small finite D,L>0,
E=0, keep **all** passive receipts additive, and then take the other
directed pair-joining receipts strictly positive and small enough
for the pulse theorem at this fixed D,L. All remaining participating
receipts may be zero except for the prescribed Z₃(013)=D+L.
The construction proves existence for every signed own level. The
limits as D,L go to zero are needed only for choosing the exclusion
neighborhood; the producer uses one fixed original table.

## A whole hostile-partner price line on an arbitrary singleton matrix

The [W11 change of opening](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#changing-the-real-opening-on-the-same-w11-price-line)
has a version that needs only Gⱼᵢ≤0 on a four-player matrix. Use it,
for example, on the mutually negative pair of every W8 matrix.
Write a,b for the other two players. Fix the reverse joining price
Gⱼᵢ≤Jⱼᵢ≤0. Require each outsider's passive reward on ij to be at
least its receipt for joining ij. Apart from these requirements,
all singleton magnitudes and all higher receipts except the eight
calibrations below are free. For suitable values of those eight,
the same table outside Jᵢⱼ gives an original uniform payoff for
every Jᵢⱼ on the whole real line.

Use a joint date A with i,a,b mixing independently with probability
one half and j waiting; follow by a solo j of fixed probability
t in (0,1), then a solo i of fixed probability s in (0,1).
Specify the intended value w at A by wᵢ=0 and
wⱼ=−sGⱼᵢ/(1−s). The two other coordinates of w may be chosen
independently as large positive constants. Backward from w, the
last solo i mixes at zero. The waiting value there of j is exactly
zero, which dominates sJⱼᵢ. At the preceding solo j, j therefore
mixes at zero. Player i receives tGᵢⱼ by waiting and tJᵢⱼ by
quitting. This last guard holds exactly on Jᵢⱼ≤Gᵢⱼ. Each of a,b
receives its w coordinate times at least (1−t)(1−s) plus a bounded
singleton contribution on either date, so both their true quiet
guards pass even at arbitrary preassigned finite joining fees.

At A calibrate the passive reward of each active owner on its two
active rivals to make Wait pay its w coordinate, and its participating
receipt on iab to make Quit also pay it. These six entries enter with
coefficient 1/4; arbitrary preset other terms, including the actual
two-solo continuation, are evaluated first. Independently calibrate
j's passive iab receipt to make Wait pay wⱼ and choose its grand
receipt low enough to obey the forced-Quit guard. Both coefficients
are 1/8. None of these choices depends on Jᵢⱼ or consumes a cell of
the outsiders' ij comparisons. This proves the whole lower half-line
with an actual fixed-profile, fixed-law period. At Jᵢⱼ≥Gᵢⱼ use the
sure pair ij; both members prefer it to withdrawal and both quiet
guards were imposed. Both original laws face rival absorption after
every unilateral replacement and yield fixed signed targets. This
produces a full finite-price line after eight choices, and supplies
no justification for replacing arbitrary values of those eight cells.

### Eliminating the eight tuned entries on an open set of all transverse rewards

Assume Gᵢⱼ≠0 and Gⱼᵢ<0. At any fixed such matrix, including the
W8 pair 01, **some open set of all 43 other higher entries supports
the entire Jᵢⱼ line**. The lower-side word uses actual hazards varying
with those entries, and the upper-side sure pair continues to work.
This is stronger than holding eight exact reward identities. The
following elimination also supplies a two-variable test on any given
table. It exposes an obstruction to extending this particular word
to arbitrary entries.

Write u,x,y for i,a,b's independent hazards within the joint date.
Let Qₖ be its actual forced Quit offer, Pₖ its passive contribution,
with zero at a rival blank, and Hₖ its rival blank probability.
Throughout the lower word wᵢ=Qᵢ=0, so

    Qᵢ(x,y)=Jᵢₐ x(1−y)+Jᵢᵦ (1−x)y+Zᵢ(iab)xy=0.

Whenever its y derivative is nonzero, solve this linear equation
as y=Y(x). The true i waiting comparison at A and the assigned
value of the quiet j there now determine both solo hazards:

    t=−Pᵢ/(HᵢGᵢⱼ),       s=Pⱼ/(Pⱼ−Gⱼᵢ).

Indeed i receives tGᵢⱼ at the following solo j, and j receives
zero there; at A j's waiting value must equal −sGⱼᵢ/(1−s).
Filter to 0<s,t<1. For k=a,b the only remaining equalities on
(u,x) are

    [1−Hₖ(1−t)(1−s)]Qₖ −Pₖ −Hₖ[tGₖⱼ+(1−t)sGₖᵢ]=0.

Explicitly test the quiet j at A, quiet a,b on both solos and
the other one-date comparisons as in the preceding construction.
A root with these tests is an actual original-game return for the
whole lower half-line. On the entire region Jᵢₐ,Jᵢᵦ>0 and
Zᵢ(iab)≥0, the first equation has no proper root. Merely varying
the five original hazards cannot eliminate this restriction, even
on the W8 positive-pair cell.

To prove the open-set result start at u=x=y=s=t=1/2. Give i the
first equation Qᵢ=x+y−4xy, so Y′(1/2)=−1 and the y derivative is
nonzero. Keep Jⱼᵢ strictly between Gⱼᵢ and zero. Choose strict
pure-pair outsider guards, and choose the two wₖ large enough for
strict outsider comparisons at both solo dates, initially taking
their joining receipts on i and j zero. Set the designated passive
entries as above so the two scalar hazards equal 1/2 and the
remaining two equalities hold. Set the quiet j's grand receipt to
give a strict A guard.

For each k=a,b, the three participating higher entries in its active
joint offer control its value and both gradient components independently
at this interior point. Indeed the Bernstein basis x′(1−y′),
(1−x′)y′,x′y′ spans x′,y′,x′y′, whose value/gradient map has
nonzero determinant for x′y′≠0. Vary these gradients while keeping
Qₖ=wₖ fixed, so all equalities at the point remain valid. Neither
t nor s uses these entries; the prefactor of Qₖ in each remaining
equation is strictly positive. Row a has independent inputs (u,Y(x))
and row b has (u,x); since Y′(1/2)≠0 their two gradients in (u,x)
can be set independently and arbitrarily. Consequently the determinant
of the two remaining equalities' derivative is a nonzero polynomial
in these available gradient variations. An arbitrarily small variation
makes it nonzero, preserving all strict guards. In particular,
the small changes to fees of a,b for joining a solo i do not compromise
the chosen strict margins.

The implicit function theorem now gives a proper root at each
neighboring choice of **all 43 transverse entries**, independently,
with the same inequalities. No transverse receipts need be fitted
at a supplied table within this open set. Jᵢⱼ enters solely in its
solo-j comparison, and the explicit divider Gᵢⱼ is unchanged across
that whole neighborhood at fixed singleton data. The unresolved
problem is whether arbitrary transverse entries outside such
neighborhoods admit a different root or a different opening.

### An interior fold and an equilibrium at every point of the resulting price plane

At the rational W8 singleton matrix above use i=0, j=1, a=2,
b=3. In the following table a subscript denotes the recipient, a
digit string denotes the first coalition, and all unlisted native
higher payoffs are zero. The two independent real parameters are
J=Z₀(01) and δ.

| Recipient | Nonzero or variable higher receipts |
|---|---|
| 0 | Z₀(01)=J, Z₀(02)=−1/10, Z₀(023)=9/10, Z₀(23)=36 |
| 1 | Z₁(01)=−1, Z₁(03)=22, Z₁(23)=49, Z₁(02)=Z₁(023)=2/5 |
| 2 | Z₂(03)=53+δ, Z₂(23)=30, Z₂(023)=90 |
| 3 | Z₃(02)=43/5, Z₃(03)=−6/5, Z₃(23)=3, Z₃(023)=48/5, Z₃(13)=−1 |

Every (J,δ) in the real plane admits a fixed original uniform
payoff, for all signed own levels. Fixing J<−6 makes the proper
lower-price construction lose two physical solutions at an interior
fold at δ=0. Every other hazard is strictly interior there, and the
quiet action comparisons at this proper fold are strict. The same
original table on the other side has a different equilibrium with
player 2 sure. This example shows why searching only for a proper
root that reaches a hazard face would miss the actual change.

For J≥−6 use the sure pair 01 at the first date. Its two quitting
receipts dominate their opposite singleton rewards, and the outsiders
receive zero either way. Below that threshold write u,x,y for the
hazards of 0,2,3 on the joint mark. Use the same solo 1, solo 0
chronological suffix as above. The true immediate offer of 0 equals
x(y−1/10). Thus y=1/10 on every proper solution. On this sheet
P₀=6(1−x)/10 and P₁=2/5 independently of u,x. For example at the
four (u,x) vertices, the 1-passive means are all 2/5 by the four
listed passive entries. The two solo hazard formulas give t=1/9
for owner 1, s=1/6 for owner 0. At x=1 take the same t; 0's Wait
offer already equals zero because a rival is certain to act.

For k=2,3 write
Dₖ=tGₖ₁+(1−t)sGₖ₀ and d=(1−t)(1−s)=20/27. Let
Fₖ=(1−dHₖ)Qₖ−Pₖ−HₖDₖ, the difference between Quit and Wait
at the joint mark when its assigned value is the forced Quit
offer. The actual row-2 quantities are Q₂=3+6u, D₂=5/9,
H₂=(1−u)9/10 and P₂=−1/2+(17/2+δ/10)u. Hence

    F₂=4(u−1/2)²−δu/10.

For row 3 the quantities are D₃=−1/15, H₃=(1−u)(1−x) and

    Q₃=−(6/5)u(1−x)+3(1−u)x+(48/5)ux,
    P₃=−(6/5)u(1−x)+4(1−u)x+(43/5)ux.

Substitution gives F₃(u,1)=2u−1 and
F₃(1/2,x)=(23/9)(x−1/10)(x−1).
For 0≤u<1/2 the unique x₀ with Q₃=0 is
x₀=2u/(5+13u), and

    F₃(u,x₀)=(49u²−24u+5)/(15(13u+5))>0.

Strict positivity follows from the negative quadratic discriminant.
For every δ>0 there is a root of F₂ at 0<u<1/2; the signs at the
endpoints are positive and negative respectively. At this u the
two x boundaries for F₃ have opposite signs, so a proper root
x₀<x<1 exists with Q₃>0. At δ=0 take u=1/2 and x=1/10.
For small δ>0 there is also a second nearby proper root with
u>1/2 by the simple x derivative at x=1/10; both converge to
the same strictly proper double root. For δ<0, F₂ is strictly
positive at every proper u. Since the 0 equation and the two
solo constraints forced the preceding sheet on every proper
solution, there is none in this entire five-hazard word. Instead
take u=1/2, x=1. The 3 equation still holds and F₂≥0 is exactly
the needed sure-2 comparison. The same sure sheet works at zero.

Finally the joint assignment of 1 pays 2/5 and its immediate
offer is nonpositive; at solo 0 its value zero exceeds the join
offer −s. At solo 1, quiet 0 receives −6t against tJ. Both waiting
values of 2 at the solo dates are positive by Q₂>0 and its two
positive singleton receipts, and its joining fees there are zero.
At solo 0, quiet 3 earns (1−s)Q₃−(6/5)s≥−(6/5)s, its actual immediate
offer. At solo 1 its waiting value is at least D₃=−1/15>−t, its
immediate offer. The chosen roots have Q₃>0, including the sure
root where Q₃=63/10. Thus all tested values are genuine original
calendars; rival survival decays geometrically in all branches.
The construction checks every unilateral deadline and Never and
gives the ordinary fixed-target finite-horizon conclusion separately
at each price pair. It places no requirement to use the same
target as prices cross the fold.

### A whole-plane test on the actual transverse data

There is a reward test that prevents a positive-gap component *anywhere*
in a two-price plane without traversing a curve of regular roots.
Use the arbitrary-matrix ordered-pair construction above. Hold all
higher entries except J=Jᵢⱼ and R=Zₐ(ib) fixed. Require the two
outsider comparisons and Jⱼᵢ≥Gⱼᵢ for the pure ij opening. Choose a
strip 0≤u≤U<1, ℓ(u)≤x≤r(u), with continuous boundaries strictly
in (0,1). Solve Qᵢ=0 for a continuous y=Y(x) strictly in (0,1)
on its x projection. Require the preceding t,s formulas to be
defined and strictly in (0,1) throughout the strip. On the sheet
use the assigned Qₐ,Qᵦ to test the waiting guards of a,b on the
solos, j at A, and j on solo i exactly as above; require all of
these guards. The solo-j guard of i reads just J≤Gᵢⱼ and is kept
out of this test.

Let Fₐ⁰ denote Fₐ at R=0, so the actual expression is
Fₐ⁰−Ruy. Suppose for a scalar R₀ that

* Fᵦ>0 on x=ℓ(u) and Fᵦ<0 on x=r(u);
* Fₐ⁰>0 on u=0 and Fₐ⁰−R₀Uy<0 on u=U.

Then for each R≥R₀ the two physical equalities have a joint
interior solution. Indeed parameterize x affinely between ℓ(u)
and r(u); the continuous pair of fields has opposite signs on
the two respective pairs of sides. The rectangular intermediate
value theorem (Poincaré–Miranda) gives a simultaneous zero. All
signs are strict at each boundary; no numerical root tracing,
simplicity or continuation of a particular physical root is assumed.

On the lower side use a possibly unrelated product at which a
is sure and j quiet, and i,b use proper best responses to each
other with a sure. Their tests are affine in the other player's
hazard. The actual j test is its passive-versus-joining comparison
with a already sure. The sufficient a test at R₀ is Qₐ≥Pₐ(R₀).
More generally its true refusal adds Hₐ times a's native punishment
value on a rival blank, which may be used instead. On the strict
hard singleton matrices a has a hostile rival, whose diffuse solo
clock caps the native punishment at zero. This last step remains
valid for arbitrary own levels: that rival can draw uniformly
over sufficiently many finite dates, making any tie premium
arbitrarily small, while solo or earlier forced Quit by a pays
its own level. Rounding the punishment to the requested accuracy
leaves the sure prescribed first-date payoff fixed. The coefficient
of R in Pₐ is uy>0 since i,b both use proper hazards at this
sure head. Hence its comparison at R₀ works throughout R≤R₀.
This sure check contains no J: a acts surely, so i's comparison
cannot encounter its exact pair ij with j quiet; the row changed
by J cannot affect any rival's payoff. The product thus works for
all J at these R. Between this sure test, the proper strip on
J≤Gᵢⱼ and the pure ij on J≥Gᵢⱼ, every original price pair has
a fixed uniform payoff. These are hypotheses on the other 42
actual rewards, not a consequence of singleton signs.

At the displayed W8 example use δ as the translated R and choose
δ₀=1, U=9/20. On u=0 the first field is 1 independently of δ;
on u=U it is 1/100−9δ/200. The lower-side F₃ sign at x₀(u)
has a strict compact margin, while F₃(u,1)=2u−1≤−1/10. Thus
ℓ(u)=x₀(u)+η and r(u)=1−η work for sufficiently small fixed
η>0. They leave all the true quiet comparisons strict, including
Q₃>0 on this smaller compact strip. The potentially equal
solo-j guard is exactly J≤−6 on *every* transverse perturbation.
In the sure product take (u,x,y)=(1/2,1,1/10). Against a sure 2,
the affine difference between Quit and Wait for 0 is 39/10−39y
and that for 3 is 2u−1. These nonzero slopes keep the two proper
hazards and exact indifferences under transverse changes. The
true 1 guard is strict. For the sure owner 2 the forced receipt
is 6 while its passive contribution is 15/4+δ/20. Thus the same
sure product passes its cheap-punishment test strictly at δ=1;
in the displayed game it passes up to δ=45, far beyond the
proper-word fold. Give each of 2,3 a small strictly positive
passive receipt at 01 to make both pure-pair outsider tests strict
(they were ties). These two entries occur in neither the strip
nor the sure-2 comparisons, and neither is a price.

The modified example consequently has an open neighborhood in
all **42** transverse higher receipts, **one neighborhood for the
entire unbounded plane**. To check this uniformity, the zero of
Q₀ in y is simple throughout the smaller compact strip since
x≥η; positivity of the odds denominators and all strict margins
persist there. At u=0 the δ coefficient is identically zero.
At u=U its coefficient is strictly negative throughout, so one
checks the finite value δ=1 and no norm bound on all δ≥1.
At the sure head the δ coefficient is negative in its Quit-minus-
refusal guard, bounded away from zero on the perturbed products.
Again only δ=1 is tested. J enters only the single solo comparison
and the pure-partner comparison and its divider is fixed by the
unchanged singleton comparison. No Lipschitz estimate over a bounded
price box is being extrapolated to infinity.

A failure of this criterion cannot in general be replaced simply by a
different labeling of the same two words. In the common-obstruction
example above one may take **every** participating higher receipt
strictly positive and sufficiently small, with D,L positive and
Z₃(013)=D+L. The signed pulse accepts those actual choices. Every
labeling then has Qᵢ>0 at every proper competing triple and all
sure openings are excluded by the proved open obstruction.
Consequently neither arm of the whole-plane test on the lower
side applies to that table, even though the signed pulse gives
its uniform equilibrium. The remaining all-positive tables with
arbitrary passive and participating magnitudes need a new producer
or a proof that an existing producer must apply.

## A solved W8 positive-premium game with no exact equilibrium at any period or beyond

Fix the rational W8 matrix above and keep **all passive rewards
additive**. There is τ₀>0 such that whenever all 28 native
participating higher receipts lie in (0,τ₀], the following hold for
any signed own-level vector with at least one positive entry.

1. No actual infinite private calendar is an exact terminal Nash
   equilibrium, including arbitrary nonperiodic calendars.
2. For each fixed positive integer K, all periodic private calendars
   of period at most K have a strictly positive terminal regret
   infimum. The bound may depend on K and the fixed game.
3. Some of these very same finite tables have an ordinary uniform-
   equilibrium payoff. Choose any sufficiently small fixed D,L>0
   with D+L≤τ₀. Put Z₃(03)=D, Z₃(13)=L and Z₃(013)=D+L.
   After fixing D,L, take the remaining participating receipts strictly
   positive and sufficiently small both for the signed W8 pulse and
   for the common bound τ₀. The actual pulse theorem supplies one
   fixed target at that table before accuracy is selected, for
   arbitrary signed own levels. This construction does not assert
   that all twenty-eight receipts can be one common number. With
   all own levels nonpositive AllNever is an exact signed profile.

Here the reached-reward estimate comes from the
[positive W1 no-exact proof](CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE.md#no-exact-terminal-equilibrium-on-the-positive-printed-benchmark).
The W8 ordering of unavoidable activity and the closing inequalities
are different. In fact the two exclusions apply at **every hard W8
magnitude with no sure opening at the zero-participation/additive
baseline**, in the pulse labeling. The latter premise is a finite
original table test: there must be no q with some sure coordinate,
(Gq)ᵢ=0 for proper owners, (Gq)ᵢ≤0 for sure owners and (Gq)ᵢ≥0
for absent owners. On a hard singleton column a hostile rival's
diffuse punishment makes zero an attainable limiting native cap
when all participating receipts vanish. Thus this product test
also gives a supported sure opening if it succeeds. The rational
benchmark passes the exclusion by the explicit support proof above.

For a contradiction, consider exact signed equilibria on tables
with positive fees bounded by τ tending down to zero. The signed
translation estimate already proved forces zero joint Never probability
and zero native regret. Every reached live continuation therefore
has zero native regret and nonnegative values: immediate Quit
has a nonnegative native offer on every rival coalition. Uniformly
over every reached date of every such equilibrium, the hazards are
bounded by 1−γ for some γ>0. Otherwise take a first-row limit with a
sure owner and bounded native child values. A proper owner facing a
sure rival must tie at that date in the limit; an absent owner facing
that sure rival must weakly prefer Wait. A sure owner can refuse and
force Quit at the next date, receiving at least zero on rival
survival. Thus its passive contribution is nonpositive. The limit
would be the excluded zero-fee sure opening. Exactness and positive
reach let the same argument apply after each finite cut.

No nonblank date can be solo. A proper solitary mover i has zero
immediate offer, hence its next continuation is zero by mixing.
At the next date even one positive rival hazard would give i a
strictly positive Quit offer; otherwise only i can move and its
zero value propagates to the following date. By induction no rival
ever acts on that suffix. Absorption then pays a hostile outsider
its negative singleton receipt even though it can quit for a
nonnegative payoff. Blank dates can be suppressed.

Let q=(x,y,z,v), T be its coordinate sum, λ the original survival
to that date, N=ΣλT and Eₖ=Σ_{qₖ=0}λT. Here and below sums are over
all physical dates. Absorption gives 1≤N≤4. Write M=max|Gᵢⱼ|.
Additivity gives P=Gq. Proper hazards and exact obedience give
Vₖ=Pₖ+HₖVₖ' for all owners. At an active date
0≤Vₖ=Qₖ≤τ(1−Hₖ)≤τT. For clarity, the W1 bound in these variables is

    Σλ |Pₖ| ≤ C(τN+Eₖ),

with C depending only on M and γ. On inactive dates bound the absolute
contribution by M Eₖ. At each active date λ|Pₖ|≤λτT+λ_next Vₖ'/γ.
Sum by telescoping from the next date through its possibly empty
inactive run: there λHₖ=λ_next, so its entrance reach times value
is at most M times that run's weighted mass plus the reach times
τT at its next active endpoint. These runs and their active endpoints
are disjoint. At an infinite final run the endpoint term vanishes
by bounded payoffs and λ→0. Likewise the *signed* sum on all
inactive dates obeys Σ_{qₖ=0} λPₖ≥−τN: each such run begins with
nonnegative value and ends at a distinct active endpoint of value
at most τT, or at vanishing reach.

Every nonblank date has 0 active for all small τ. Indeed a pair
excluding 0 has a member with strictly positive singleton receipt
from the other, and its Wait value dominates that receipt times the
other hazard whereas its own Quit offer is at most τ times the other
hazard. On triple 123, player 3 has two positive donors, and the
same inequality with their summed hazards excludes active 3 there.
Solitary dates have already been ruled out. Therefore E₀=0.
Use the two W1 estimates in this specific W8 order:

* On v=0 dates, |P₀|=a y+b z. Their weighted y and z masses are
  O(τN). The inactive-3 sum of P₃=−j x+k y+l z is at least −τN,
  giving the same bound on their x mass. Thus E₃=O(τN).
* On y=0 dates the total weighted errors in v=(bz+P₀)/c and
  x=(lz−P₃)/j are O(τN), since rows 0 and 3 now have the absolute
  bound. Consequently the sum over those dates of λP₁ equals
  (e+fb/c−dl/j)Σλz+O(τN). The coefficient is strictly negative:
  D₀(c/b)<0 since the affine D₀ has positive value at zero and
  its unique root lies strictly inside (0,min(c/b,f/(−e))).
  The inactive-1 lower bound gives Σλz=O(τN), and then the
  formulas give E₁=O(τN).
* On z=0 dates the residuals of rows 0,1,3 are their invertible
  principal 013 block applied to (x,y,v). Its determinant is afA>0.
  Integrating its inverse bound gives E₂=O(τN).

Thus all four absolute residual sums are O(τN). Invertibility of G
gives N≤C′τN, impossible for all sufficiently small τ. This proves
the absence of every exact profile, with no restriction on its
period, date order or rate changes.

For the period claim take a fixed K and pass to a subsequence with
a common period and limiting hazards on its finitely many phases.
If two distinct owners have positive hazard somewhere in the limiting
period, every unilateral replacement faces geometrically decaying
rival survival uniformly along the subsequence. Prescription and
every finite deadline and Never payoff then converge, giving an
excluded exact equilibrium at the fixed positive-premium game.
If only one owner has positive limiting hazard somewhere, a hostile
outsider's assigned native payoff approaches its strictly negative
singleton receipt, while its immediate offer is nonnegative. In the
remaining case all the hazards tend to zero throughout the fixed
period. Discard identically blank laws, since some own level is
positive. Divide each player's total hazard in one period by the
sum over the entire period and pass to a limiting simplex direction
d. Within a fixed period all first-order exit masses are then
singleton and their relative masses tend to d (the total collision
and multiple-trial corrections are quadratic). Repetition normalizes
by the one-period exit probability. Hence prescribed native payoffs
tend to Gd, and where 0<dᵢ<1, waiting forever gives native limit
(Gd)ᵢ/(1−dᵢ). Immediate Quit offers converge to zero, so near
obedience gives Gd≥0 and equality on the positive components of d.
The unit-direction case has a hostile outsider. This contradicts the
hard R₀ property; at the rational benchmark it also follows directly
from its strictly positive inverse. Signed translation, or the fact
that every tested player with dᵢ<1 has an absorbing rival clock,
gives the same comparisons at the actual signed table. All limits
are on one fixed game. This proves a positive infimum for each K
without claiming any lower bound uniform over K.
