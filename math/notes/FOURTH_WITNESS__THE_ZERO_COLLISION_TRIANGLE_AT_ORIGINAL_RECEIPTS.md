# A zero-collision triangle on printed W4

Fix any hard W4 singleton matrix in printed labels. The triangle with chronological solo phases 0,1,3 admits a direct nine-entry test on the supplied payoff table. Its omitted player 2 has strictly positive native remaining receipts everywhere in every lap, at every hard magnitude. The test leaves 35 higher receipts arbitrary. On a three-increment sign region there is also a **complete** finite decision of existence of arbitrary behavioral profiles whose regret and collision mass both tend to zero. Feasibility there gives an original fixed-target ordinary uniform equilibrium; rejection forces a collision floor on one true date and leaves existence with collisions open.

## The three phases and the nine receipts

Write the centered singleton matrix
$$
G=\begin{pmatrix}0&-a&-b&c\\-d&0&-e&f\\-g&h&0&-i\\j&-k&-l&0\end{pmatrix},
$$
all letters positive. Put v=j/k, t=d/f, w=av/c, and ρ=w/t. The hard W4 inverse columns or the [reciprocal-chain calculation](CODEX_CENSUS_AUDIT__GLOBAL_RECIPROCAL_CHAIN_RESPONDER_CONTINUATION.md#the-single-positive-target-source) give D=ct−av>0 and E=−g+hv−it>0. Thus 0<ρ<1. Prescribe first-exit masses (1,v,w) in chronological order 0,1,3 in the first lap, scaled by ρ in each following lap and finally normalized to add to one. Each physical hazard is its assigned mass divided by mass still remaining. In row 0 the two foreign payments between own runs cancel since −av+cw=0. Row 1 has fw−dρ=0 and row 3 has j−kv=0. Hence each active owner has native unnormalized remaining payoff zero throughout its phase. Write m₀=1,m₁=v,m₃=w before global normalization.

The omitted row receives, at the three phase starts, respectively
$$
 B_0=(-g+hv-iw)/(1-ρ),\qquad B_1=B_0+g,\qquad B_3=ρ B_0-iw=ρ E/(1-ρ).
$$
All three are strictly positive. Across each phase its remaining payoff is affine, and at the end of phase 3 it is ρ B₀>0. Thus the linear functions Cⱼ(u)=Bⱼ/mⱼ−uG₂ⱼ are strictly positive on [0,1]. Here u is the fraction of this phase's mass already spent.

At phase j let N be the next and P the preceding owner among cyclic order 013. Their scaled remaining payoffs at u are G_Nj(1−u) and −G_Pj u, respectively, by contact at the adjacent boundaries. For Jₖⱼ=Zₖ({k,j}) impose the nine inequalities
$$
 J_{Nj}\le G_{Nj},\qquad J_{Pj}\le0,\qquad J_{2j}\le B_j/m_j \quad(j=0,1,3).                         \tag{1}
$$
One pulse per phase is then an exact original equilibrium at the signed target given by its first-exit distribution. Indeed a deadline on a pulse of phase fraction ℓ pays the quiet owner its joining receipt multiplied by the unconditional pulse mass, in addition to earlier unaltered receipts. The honest unnormalized value there bounds that offer. On its own phases the mixer is indifferent between both actions at its assigned continuation. Iterating the date comparisons therefore handles every deadline and Never, and mixtures give every behavioral replacement. Rival absorption is geometric in full laps for every deletion. Signed row shifts thus transfer exactly and the horizon averages converge uniformly in each replacement to the terminal values. The target is independent of accuracy. Higher receipts other than those nine never enter any unilateral calculation.

At every hard magnitude the open strict version of (1) contains tables outside every singleton test. Take J₂₀ and J₂₃ strictly between zero and their respective positive bounds, and take G₀₁<J₀₁<0. These forbid singleton volunteers 0,3,1 respectively. One additional inequality J₀₂>G₀₂ forbids volunteer 2. Thus 34 further higher entries can remain independently arbitrary while every singleton route is excluded. For mere existence the nine comparisons leave all 35 unmentioned entries free. In the stronger three-increment region below all three joining increments at singleton 2 are positive; this too is compatible with the present strict open example.

The Lean theorem exists_labeledCycle_uniformPayoff_of_strictInverse_passiveRows ([StrictInversePassiveRowCycle.lean](../../UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/StrictInversePassiveRowCycle.lean)) requires a strictly positive inverse for the child and a literal passive-row factorization. Here the 013 principal determinant is fkD>0, but its inverse entry on the player-1 diagonal is −cj/(fkD)<0. Neither this inverse hypothesis nor literal factorization is supplied by (1). General periodic-profile consumers such as isUniformEquilibriumPayoff_of_punishmentAdmissibleCycle ([CompletedCycle.lean](../../UniformEquilibrium/Quitting/Punishment/CompletedCycle.lean)) check supplied data; the displayed masses and guards produce the data in ordinary mathematics. No Lean change or check is claimed.

## Exact finite phase test

A more general test allows finitely many pulses in each phase. For a phase j select a partition 0=u₀<u₁<⋯<u_n=1 and use ℓ=uₖ₊₁−uₖ on each step starting at u=uₖ. Test
$$
 \ell J_{Nj}\le G_{Nj}(1-u),\qquad
 \ell J_{Pj}\le-G_{Pj}u,\qquad \ell J_{2j}\le C_j(u).               \tag{2}
$$
A finite set of linear programs suffices (zero steps can be deleted when permitted). The following explicit bounds also show that a limiting infinite subdivision, whenever forced by a behavioral sequence, adds no affirmative cases.

* At 0 the next owner is 1 with G₁₀<0, and the previous owner is 3 with G₃₀>0. Necessarily J₁₀≤G₁₀ and J₃₀≤0. If J₃₀=0 only a single step can be used. Otherwise set A=G₁₀/J₁₀>0 and B=G₃₀/(−J₃₀)>0. Each step has ℓ≥max(A(1−u),Bu)≥AB/(A+B). Search at most ⌈(A+B)/(AB)⌉+1 steps.
* At 1 the next owner 3 is hostile and the preceding owner 0 has G₀₁<0. Necessarily J₃₁≤G₃₁ and J₀₁≤0, since a material initial pulse is forced and the initial previous-owner value is zero. Put A=G₃₁/J₃₁ and δ=min(1/2,min C₁/(1+|J₂₁|))>0. Before u=1−δ each step has ℓ≥Aδ. From any u≥1−δ the entire rest satisfies (2). It suffices to search at most ⌈1/(Aδ)⌉+2 steps.
* At 3 the preceding owner's value is −fu, and the next owner's value is c(1−u). Necessarily J₁₃≤0, and the material last pulse forced near 1 requires J₀₃≤c. For J₁₃=0 only one whole pulse is possible. Otherwise set B=f/(−J₁₃)>0 and δ=min(1/2,min C₃/(1+|J₂₃|))>0. Every fraction up to δ is reachable from 0 in a single step. Retain the step crossing δ and replace any prefix before its start by a single step (of zero length if unnecessary). Thereafter each step has ℓ≥Bδ. Search at most ⌈1/(Bδ)⌉+3 steps.

The minima of C are minima on [0,1] and occur at endpoints. The bounds are table dependent. If the necessary sign tests fail, return rejection of this triangle. Otherwise repeat any feasible finite subdivisions with the prescribed lap scalings. The argument following (1) proves original equilibrium without error.

## An exact behavioral test on a three-increment region

In addition suppose
$$
 J_{k2}>G_{k2}\quad(k=0,1,3).                       \tag{3}
$$
Assume some original own level is positive for necessity. At this fixed table there are behavioral profiles with vanishing total simultaneous first-exit probability and vanishing maximal terminal regret **if and only if** either (2) passes in each phase or one of the four singleton intervals is nonempty, meaning there are a player b and θ∈(0,1] with θ Jᵢᵦ≤Gᵢᵦ for all i≠b. A nonempty singleton interval gives a fixed original target by the hostile-rival finite cutoff construction; the W4 signs give a hostile rival in every row. If neither test passes, sufficiently accurate equilibria must have a collision probability bounded below on one actual date. These statements allow independently arbitrary values of every other higher reward. If all own levels are nonpositive, perpetual waiting already solves the table.

Here are details for necessity. By the [serialization theorem](../revisit/VANISHING_COLLISIONS_AND_SOLO_CALENDARS.md), the [signed contact estimates](../exports/FINITE_TESTS_FOR_SOLO_EQUILIBRIA_AND_COMPULSORY_SIMULTANEOUS_QUITTING.md) and the [mass-interval argument](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md#compactness-on-the-first-exit-mass-interval), a putative sequence has a limiting colored first-exit mass interval [0,1]. The positive own level forces vanishing joint Never mass. With a the limiting color densities, W(z)=G∫𝓏¹a is continuous, equals zero in coordinate h throughout the support of color h, and at a limiting pulse of color j, size m and start u satisfies Wₖ(u)≥mJₖⱼ for every k≠j. A strictly negative coordinate anywhere forces local finiteness of physical pulse starts around that point, since a small physical pulse would give its owner or that observer a deadline offer too close to zero. Hence there are material first or last physical pulses on the appropriate side of a color change with a negative coordinate. The constructions use the actual unconditional physical mass, not a conditional hazard interchange.

For z<1 the four coordinates cannot vanish together since G is invertible. Near a point with at most two zeros only their colors can occur; one zero coordinate has one-signed derivative when only those two colors occur, giving locally finitely many maximal pure runs. At a triple zero only those three colors can occur nearby. A second triple zero in that neighborhood would put a nonzero intervening color mass in the kernel of the same principal triple. All four principal triples are nonsingular here: their determinants are det(G)(G⁻¹)ₕₕ, and on this hard printed branch inverse column 0 is strictly negative while columns 1,2,3 are strictly positive. Hence changes are locally finite on either punctured side of any isolated triple zero. A final run would imply a passing singleton interval: a hostile observer's negative initial value forces a material initial pulse, and all observers' initial guards for that pulse give θ equal to its fraction of the final run's total mass. Exclude that alternative below.

The first conclusion is that color 2 occurs on no maximal positive-length run. At the right endpoint of such a run [a,b] of mass M, there must be another color k with Wₖ(b)=0. At b=1 this is true of all colors. At an interior endpoint, in every right neighborhood some color other than 2 has positive mass, or the run was not maximal. By finiteness of the colors some one of their closed supports contains b. This argument does not require an immediate successor, so applies even if switches accumulate just to the right. Throughout the run the only singleton payment in row k comes from 2; hence Wₖ(a)=MGₖ₂<0. Local pulse finiteness at a supplies a genuine first physical 2 pulse of size h≤M. The strict increment in (3) gives hJₖ₂>MGₖ₂, contradicting the deadline guard. If a=0 the same reasoning uses the initial pulse. The local at-most-two and isolated-triple description above shows the limiting coloring is pure on runs almost everywhere: three-zero points are discrete in [0,1), and away from them the local pure runs cover each neighborhood up to their boundaries. Thus the entire color-2 mass vanishes.

For z<1 all three 013 coordinates cannot now vanish together, because W₀₁₃ is the invertible principal block times a nonnegative remaining color vector of total mass 1−z. The same two-color argument within this triple gives local finiteness of runs on all of [0,1), including 0. There is no final run when singleton intervals fail. Thus there is an infinite terminal run chain over 013. Between two occurrences of any owner both other colors must appear: the owner's zero contacts require its foreign singleton payments to balance, and the two foreign signs are opposite and strict. No owner can repeat within the next two positions. Hence successive runs cycle in one of the two orders. In order 013 the three gap equations give masses proportional to (1,v,w) in each complete lap and the successive lap factor ρ<1. In reverse order the same three pair balances with temporal indexing reversed give the reciprocal lap factor 1/ρ>1. The latter contradicts finite total mass on the infinite terminal chain. Thus its order is 013 with the stated geometric masses. No additional restriction on J₀₁ or the order of its signs is used.

In each complete terminal lap at positive reach, normalize the mass of its j phase to one. The actual remaining payoffs are then precisely the three affine functions in (2), including Cⱼ because the geometric tail has no residual mass at 1. For phase 0 the next and previous values are respectively negative on [0,1) and (0,1], giving true pulses covering the entire phase with no accumulation. For phase 1 the next value is negative before its end, giving the genuine first pulse and finite subdivisions on compact initial portions; a possibly accumulating suffix can be replaced by the final permitted step as described above. At phase 3 the previous value is negative after its start, giving finite subdivisions away from the beginning and a true last pulse. If J₁₃>0 not even a pulse there could start on the nonpositive previous-owner value. A possibly accumulating initial portion for J₁₃<0 is compressed by the small-step reachability from 0. For J₁₃=0 no pulse can start in the strict interior. At every retained pulse the physical deadline tests pass to the limit, giving (2) exactly. This supplies a finite accepting partition in all cases. The transfer from a failed test to an individual collision date follows from C≤6√(u/a)+a for the total collision C, maximal individual-date collision u, and any 0<a<1, as in the signed solo tests above.

### Two ways to exclude a run even when one rival permits it

The same finite behavioral decision holds beyond (3) in the following two regions, each at arbitrary values of the unmentioned entries:
* J₀₂>G₀₂ and J₃₂>G₃₂, with both J₁₂ and J₂₁ arbitrary.
* J₁₂>G₁₂, J₃₂>G₃₂, and J₀₃>0, with J₀₂ arbitrary.

Suppose a positive-length 2 run ends at b. Every rival l satisfying Jₗ₂>Gₗ₂ must have **strictly positive** Wₗ(b), since if Wₗ(b)≤0 its initial value would be at most MGₗ₂ and the material first 2 pulse would violate its deadline. This also excludes b=1. If just one rival k is allowed to have nonpositive W at b, that rival must be the next run. Indeed its support must meet b, by the closure argument above, while the other two coordinates stay separated from zero. Near b there are at most two possible colors 2,k, hence locally finite runs. Both owners have zero coordinate at the switch.

In the first region that k can only be 1. At its start W₀,W₃ are strictly positive and W₂=0. During positive mass of 1, W₀,W₃ strictly increase since G₀₁,G₃₁<0, while W₂ becomes strictly negative since G₂₁>0. At the end of that run none of 0,2,3 can have zero contact. This excludes any interior end by the closed-support argument; the positive W₀ also precludes an end at 1. Thus every 2 run was impossible independently of J₂₁.

In the second region k can only be 0. At its start W₁,W₃ are strictly positive and W₂=0. Throughout a positive mass of 0 both W₁ and W₂ strictly increase because G₁₀,G₂₀<0. At the end of the 0 run, therefore, a different color on its right must be 3. The run cannot end at 1 because its final W₁ would be positive. Only 0 and 3 are locally available at this boundary, so a 3 run begins there. W₀ starts at zero, becomes negative under 3, and contradicts J₀₃>0 by the same genuine-pulse test. This too excludes every 2 run, and the nonsingular three-row proof applies.

For example at every hard magnitude the second region has a strict open overlap with the affirmative one-pulse construction, with 0<J₀₃<c and J₀₂<G₀₂, so it includes tables excluded by (3). Both regions keep original payoffs; they do not assert UE on the compulsory-collision side of their decision.

## Two original four-owner returns when the triangle is invaded

At every hard singleton magnitude there exist positive geometric solo return laws on **each** of the cyclic orders 0312 and 0231. Each gives an exact original uniform equilibrium when its twelve physical joining receipts pass the elementary one-pulse comparisons below. The other 32 higher receipts are freely independent. Both orders have open successful families at every hard magnitude on which no singleton interval passes and no subdivision of the 013 triangle can work. The two families can be made disjoint by the unique permitted successor of 2, in the precise hostile-singleton sense above.

For any order, balanced masses m>0 with lap factor λ solve, for each i,
$$
 \sum_{j\text{ after }i}G_{ij}m_j+\lambda\sum_{j\text{ before }i}G_{ij}m_j=0.
$$
These are the zero-payoff balances between consecutive runs of i. A solution with λ>1, read in **reverse order** using the same four masses, solves the reversed equations with lap factor 1/λ, giving an actual summable first-exit schedule.

For 0312 consider the opposite order 0213. Put m₁=1,m₂=x,m₀=v(x)=(k+lx)/j and m₃=w(x)=(a+bx)/c. The rows of 0 and 3 balance automatically. The two other rows give
$$
 \lambda_1(x)=\frac{fw(x)}{dv(x)+ex},\qquad
 \lambda_2(x)=\frac{h-iw(x)}{gv(x)}.
$$
At zero λ₁=ρ<1 and λ₂>1, the latter by E>0 and w(0)<(d/f)v(0). As x grows, the numerator of λ₂ decreases strictly to zero, giving a first x₁>0 with λ₂=1. At x₁ the positive mass vector has all rows of Gm zero except 1. Since G⁻¹e₁ is strictly positive, G₁m must be strictly positive. This is fw(x₁)>dv(x₁)+ex₁, hence λ₁(x₁)>1. A crossing between 0 and x₁ has λ₁=λ₂>1. Its reversed law gives cyclic order 0312.

For 0231 start with opposite order 0132, keep m₁=1, m₂=x, m₃=w(x) as above, and set m₀=u(x)=(h-iw(x))/g. The rows of 0 and 2 balance automatically. At zero u(0)>k/j as above. Vary x up to the first x̄ with u(x̄)=k/j>0. The remaining equations require
$$
 \lambda_1(x)=\frac{fw(x)-ex}{du(x)},\qquad
 \lambda_3(x)=\frac{lx}{ju(x)-k}.
$$
The second increases from zero to infinity on this interval. Where λ₃ first equals one, Gm is again supported only on row 1 and must be strictly positive there by the positive inverse column. Thus λ₁>1 there, whereas λ₁ stays bounded up to x̄. A later crossing gives λ₁=λ₃>1 and hence the desired reverse law. Neither construction uses higher receipts to choose the masses.

For either reversed summable law let j be a phase, N its next owner, O the next after N, and P its preceding owner. Write t for the ratio of the unconditional mass at the very next N phase to the current j mass, including the lap factor across a seam. The exact one-pulse tests are
$$
 J_{Nj}\le G_{Nj},\qquad J_{Pj}\le0,\qquad J_{Oj}\le G_{Oj}+t G_{ON}.
$$
Indeed the three native unnormalized remaining payoffs divided by the j mass are respectively the singleton paid before N is next at contact, the boundary zero of the preceding mixer, and the sum of the two singleton receipts until O next mixes. The original fixed-target conclusion follows by geometric deletion absorption and deadline recursion as in (1).

For 0312 require the following five receipts to exceed their corresponding foreign singletons: J₁₀,J₃₁,J₁₂,J₃₂,J₂₃. Each has a **strictly larger** upper bound in the one-pulse tests: at 0 row 1's opposite term includes G₁₃>0; at 1 row 3 previously mixed; at 2 row 1 previously mixed and row 3's opposite term includes G₃₀>0; at 3 the opposite row 2 term includes G₂₁>0. Each named foreign singleton is negative. Choose all five in the open intervals between singleton and upper bound and all other seven receipts strictly below their bounds. Row 0 has J₀₂<G₀₂ since it follows 2, so 0 is precisely the only permitted successor of 2. The named receipts exclude all four scalar singleton volunteers. The first two already exclude every subdivision of the 013 triangle by its necessary material-pulse bounds at 0 and 1.

For 0231 take instead the five comparisons J₁₀,J₃₁,J₀₂,J₁₂,J₂₃ strictly above their respective negative foreign singletons. At phases 0,1 the indicated observers 1,3 previously mixed; at 2 row 0 previously mixed and opposite row 1 gets the favorable contribution G₁₃; at 3 row 2 previously mixed. Thus all five bounds leave strict room, independently of the singleton magnitudes. With the other seven below their bounds, only 3 is a permitted successor of 2 now, and the same four singleton exclusions and both triangle obstructions hold. These examples work at arbitrary signed own levels and unrestricted simultaneous-exit receipts other than the twelve physical joins.
